/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.nparser.builder;

import java.util.ArrayList;
import java.util.List;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.nparser.JavaKeYLexer;
import de.uka.ilkd.key.nparser.JavaKeYParser;

import org.key_project.logic.op.Function;

import edu.kit.kastel.formal.mixfix.ADTList;
import edu.kit.kastel.formal.mixfix.Matcher;
import edu.kit.kastel.formal.mixfix.MixFixException;
import edu.kit.kastel.formal.mixfix.MixFixParser;
import edu.kit.kastel.formal.mixfix.MixFixRule;
import edu.kit.kastel.formal.mixfix.MixFixRuleCollection;
import edu.kit.kastel.formal.mixfix.ParseContext;
import edu.kit.kastel.formal.mixfix.SequenceRule;
import org.antlr.v4.runtime.ParserRuleContext;
import org.antlr.v4.runtime.Token;
import org.antlr.v4.runtime.tree.ParseTree;
import org.antlr.v4.runtime.tree.TerminalNode;
import org.jspecify.annotations.NonNull;

/**
 * Builds a mixfix syntax tree for KeY expressions. The built-in rules mirror the precedence and
 * associativity of {@code KeYTermParser.g4}; user-defined operators are added from {@code \syntax}
 * clauses.
 */
public class MixFixResolver {

    private static final Matcher<Token> LPAREN = t -> t.getType() == JavaKeYLexer.LPAREN;
    private static final Matcher<Token> RPAREN = t -> t.getType() == JavaKeYLexer.RPAREN;
    private static final Matcher<Token> COMMA = t -> t.getType() == JavaKeYLexer.COMMA;

    /**
     * Binding used for operands of atom-prefix constructs (casts, updates, substitutions, unary
     * minus). They bind stronger than every built-in operator and all user-defined rules with
     * usual low precedence values.
     */
    private static final int ATOM_BINDING = 10000;
    private static final int POSTFIX_BINDING = 100000;

    private final MixFixRuleCollection<MixFixAst, Token> ruleCollection =
        new MixFixRuleCollection<>();
    private final Services services;

    public MixFixResolver(Services services) {
        this.services = services;

        // Primary expressions.
        ruleCollection.addRule(new LiteralRule());
        ruleCollection.addRule(new AccessTermRule());
        ruleCollection.addRule(new ParenthesesRule());
        ruleCollection.addRule(new TildeRule());
        ruleCollection.addRule(new LocsetRule());

        // Unary operators. NOT binds looser than equality but tighter than AND.
        ruleCollection.addRule(new PrefixRule(JavaKeYLexer.NOT, 6));
        ruleCollection.addRule(new PrefixRule(JavaKeYLexer.MINUS, ATOM_BINDING));

        // Composite constructs are parsed as a whole so they can participate in surrounding
        // operator expressions.
        ruleCollection.addRule(new ModalityRule());
        ruleCollection.addRule(new QuantifierRule());
        ruleCollection.addRule(new IfThenElseRule());
        ruleCollection.addRule(new IfExThenElseRule());
        ruleCollection.addRule(new SubstitutionRule());
        ruleCollection.addRule(new UpdateTermRule());
        ruleCollection.addRule(new CastRule());
        ruleCollection.addRule(new AbbreviationRule());

        // Postfix constructs: labels, attributes and bracket accesses.
        ruleCollection.addRule(new LabelPostfixRule());
        ruleCollection.addRule(new AttributePostfixRule());
        ruleCollection.addRule(new BracketPostfixRule());

        // Binary operators, from weakest to strongest. The numbering deliberately leaves room for
        // user-defined \syntax precedences (for example 30, 40, 100 in the examples).
        addInfix(JavaKeYLexer.PARALLEL, 1, 1);
        addInfix(JavaKeYLexer.ASSIGN, 2, 2);
        addInfix(JavaKeYLexer.EQV, 3, 3);
        addInfix(JavaKeYLexer.IMP, 4, 3); // right associative
        addInfix(JavaKeYLexer.OR, 5, 5);
        addInfix(JavaKeYLexer.AND, 6, 6);
        addInfix(JavaKeYLexer.EQUALS, 7, 7);
        addInfix(JavaKeYLexer.NOT_EQUALS, 7, 7);
        addInfix(JavaKeYLexer.LESS, 8, 8);
        addInfix(JavaKeYLexer.LESSEQUAL, 8, 8);
        addInfix(JavaKeYLexer.GREATER, 8, 8);
        addInfix(JavaKeYLexer.GREATEREQUAL, 8, 8);
        // The lexer splits ">=" into GREATER_CONTD + EQUALS.
        ruleCollection.addRule(new InfixRule(JavaKeYLexer.GREATER_CONTD, 8, 8,
            JavaKeYLexer.GREATER_CONTD, JavaKeYLexer.EQUALS));
        addInfix(JavaKeYLexer.UTF_PRECEDES, 8, 8);
        addInfix(JavaKeYLexer.UTF_SUBSET_EQ, 8, 8);
        addInfix(JavaKeYLexer.UTF_SUBSEQ, 8, 8);
        addInfix(JavaKeYLexer.UTF_IN, 8, 8);
        addInfix(JavaKeYLexer.PLUS, 9, 9);
        addInfix(JavaKeYLexer.MINUS, 9, 9);
        addInfix(JavaKeYLexer.UTF_UNION, 9, 9);
        addInfix(JavaKeYLexer.UTF_INTERSECT, 9, 9);
        addInfix(JavaKeYLexer.UTF_SETMINUS, 9, 9);
        addInfix(JavaKeYLexer.STAR, 10, 10);
        addInfix(JavaKeYLexer.SLASH, 11, 11);
        addInfix(JavaKeYLexer.PERCENT, 11, 11);
    }

    private void addInfix(int tokenType, int leftBinding, int rightBinding) {
        ruleCollection.addRule(new InfixRule(tokenType, leftBinding, rightBinding));
    }

    /**
     * Parses a complete token list (without enclosing {@code ~}) into a mixfix syntax tree.
     *
     * @param tokens tokens on the default channel, without EOF
     * @return the syntax tree
     * @throws MixFixException if the tokens cannot be parsed unambiguously
     */
    public MixFixAst parseExpression(List<Token> tokens) throws MixFixException {
        MixFixParser<MixFixAst, Token> parser = new MixFixParser<>(ruleCollection);
        return parser.parseExpression(tokens);
    }

    /**
     * Parses the content of a {@code ~ ... ~} mixfix term from an ANTLR parse tree.
     */
    public List<Token> extractMixfixTokens(JavaKeYParser.MixfixContext ctx) {
        List<Token> tokens = extractTokens(ctx);
        // Strip the two delimiting tildes.
        tokens.remove(0);
        tokens.remove(tokens.size() - 1);
        return tokens;
    }

    public static List<Token> extractTokens(ParserRuleContext ctx) {
        List<Token> result = new ArrayList<>(1024);
        extractTokens(result, ctx);
        return result;
    }

    private static void extractTokens(List<Token> tokens, ParserRuleContext ctx) {
        for (ParseTree child : ctx.children) {
            if (child instanceof TerminalNode tn) {
                tokens.add(tn.getSymbol());
            } else {
                extractTokens(tokens, (ParserRuleContext) child);
            }
        }
    }

    public void addMixFixRule(Function functionSymbol, List<Token> mixfix) {
        Matcher<Token>[] matchers = newMatcherArray(mixfix.size());
        int left = extractPrecedence(mixfix.get(0));
        int right = extractPrecedence(mixfix.get(mixfix.size() - 1));
        for (int i = 0; i < matchers.length; i++) {
            Token token = mixfix.get(i);
            if (token != null && token.getType() != JavaKeYLexer.MIXFIX_HOLE
                    && !token.getText().equals("_")) {
                matchers[i] =
                    t -> t.getText().equals(token.getText()) && t.getType() == token.getType();
            }
        }
        ruleCollection.addRule(new KeYRule(functionSymbol, matchers, left, right));
    }

    @SuppressWarnings("unchecked")
    private static Matcher<Token>[] newMatcherArray(int size) {
        return (Matcher<Token>[]) new Matcher<?>[size];
    }

    private int extractPrecedence(Token token) {
        if (token.getType() == JavaKeYLexer.MIXFIX_HOLE) {
            String num = token.getText().substring(2);
            return Integer.parseInt(num);
        } else {
            return 0;
        }
    }

    private static Matcher<Token> type(int tokenType) {
        return t -> t.getType() == tokenType;
    }

    private static class LiteralRule implements MixFixRule<MixFixAst, Token> {
        @Override
        public boolean isLeftRecursive() {
            return false;
        }

        @Override
        public ADTList<ParseContext<MixFixAst, Token>> parse(
                ParseContext<MixFixAst, Token> context, int minBinding) {
            Token token = context.getCurrentToken();
            switch (token.getType()) {
                case JavaKeYLexer.INT_LITERAL, JavaKeYLexer.HEX_LITERAL,
                        JavaKeYLexer.BIN_LITERAL, JavaKeYLexer.FLOAT_LITERAL,
                        JavaKeYLexer.DOUBLE_LITERAL, JavaKeYLexer.REAL_LITERAL,
                        JavaKeYLexer.TRUE, JavaKeYLexer.FALSE, JavaKeYLexer.STRING_LITERAL,
                        JavaKeYLexer.CHAR_LITERAL, JavaKeYLexer.UTF_EMPTY -> {
                    int start = context.getCurrentPosition();
                    ParseContext<MixFixAst, Token> result = context.consumeToken();
                    return ADTList.singleton(
                        result.setResult(MixFixAst.literal(token, start, start + 1)));
                }
                default -> {
                    return ADTList.nil();
                }
            }
        }
    }

    private static class ParenthesesRule extends SequenceRule<MixFixAst, Token> {
        ParenthesesRule() {
            super(newMatcherArray(LPAREN, null, RPAREN), 0, 0);
        }

        @Override
        protected MixFixAst makeResult(@NonNull ADTList<MixFixAst> results) {
            assert results.size() == 1;
            return results.hd();
        }
    }

    private static class PrefixRule implements MixFixRule<MixFixAst, Token> {
        private final int tokenType;
        private final int rightBinding;

        PrefixRule(int tokenType, int rightBinding) {
            this.tokenType = tokenType;
            this.rightBinding = rightBinding;
        }

        @Override
        public boolean isLeftRecursive() {
            return false;
        }

        @Override
        public ADTList<ParseContext<MixFixAst, Token>> parse(
                ParseContext<MixFixAst, Token> context, int minBinding) {
            if (context.getCurrentToken().getType() != tokenType) {
                return ADTList.nil();
            }
            Token operator = context.getCurrentToken();
            int start = context.getCurrentPosition();
            ADTList<ParseContext<MixFixAst, Token>> result = ADTList.nil();
            for (ParseContext<MixFixAst, Token> operand : onlyMaxPosition(
                context.consumeToken().parseExpression(rightBinding + 1))) {
                int end = operand.getCurrentPosition();
                result = result.cons(operand.setResult(
                    MixFixAst.unary(operator, operand.getResult(), start, end)));
            }
            return result;
        }
    }

    private static class InfixRule extends SequenceRule<MixFixAst, Token> {
        private final int operatorType;

        InfixRule(int operatorType, int leftBinding, int rightBinding) {
            super(newMatcherArray(null, type(operatorType), null), leftBinding, rightBinding);
            this.operatorType = operatorType;
        }

        InfixRule(int operatorType, int leftBinding, int rightBinding,
                int... operatorTokens) {
            super(infixMatchers(operatorTokens), leftBinding, rightBinding);
            this.operatorType = operatorType;
        }

        private static Matcher<Token>[] infixMatchers(int... operatorTokens) {
            Matcher<Token>[] result = newMatcherArray(operatorTokens.length + 2);
            for (int i = 0; i < operatorTokens.length; i++) {
                result[i + 1] = type(operatorTokens[i]);
            }
            return result;
        }

        @Override
        protected MixFixAst makeResult(@NonNull ADTList<MixFixAst> results) {
            List<MixFixAst> list = results.toList();
            assert list.size() == 2;
            return MixFixAst.binary(operatorType, list.get(0), list.get(1));
        }
    }

    private record SeqState(ParseContext<MixFixAst, Token> ctx, List<MixFixAst> children) {
    }

    private static List<SeqState> seqStart(ParseContext<MixFixAst, Token> context) {
        return List.of(new SeqState(context, List.of()));
    }

    private static List<SeqState> seqConsume(List<SeqState> states, int tokenType) {
        List<SeqState> result = new ArrayList<>();
        for (SeqState state : states) {
            if (!state.ctx.hasFinished()
                    && state.ctx.getCurrentToken().getType() == tokenType) {
                result.add(new SeqState(state.ctx.consumeToken(), state.children));
            }
        }
        return result;
    }

    private static List<SeqState> seqConsumeIdent(List<SeqState> states) {
        List<SeqState> result = new ArrayList<>();
        for (SeqState state : states) {
            if (!state.ctx.hasFinished()
                    && isSimpleIdentToken(state.ctx.getCurrentToken())) {
                result.add(new SeqState(state.ctx.consumeToken(), state.children));
            }
        }
        return result;
    }

    private static List<SeqState> seqConsumeUntil(List<SeqState> states, int tokenType) {
        List<SeqState> result = new ArrayList<>();
        for (SeqState state : states) {
            ParseContext<MixFixAst, Token> cur = state.ctx;
            while (!cur.hasFinished() && cur.getCurrentToken().getType() != tokenType) {
                cur = cur.consumeToken();
            }
            if (!cur.hasFinished()) {
                result.add(new SeqState(cur.consumeToken(), state.children));
            }
        }
        return result;
    }

    private static List<SeqState> seqParse(List<SeqState> states, int minBinding) {
        List<SeqState> result = new ArrayList<>();
        for (SeqState state : states) {
            if (state.ctx.hasFinished()) {
                continue;
            }
            for (ParseContext<MixFixAst, Token> parsed : state.ctx.parseExpression(minBinding)) {
                List<MixFixAst> children = new ArrayList<>(state.children);
                children.add(parsed.getResult());
                result.add(new SeqState(parsed, children));
            }
        }
        return result;
    }

    private interface NodeFactory {
        MixFixAst create(List<MixFixAst> children, int end);
    }

    private static ADTList<ParseContext<MixFixAst, Token>> seqFinish(List<SeqState> states,
            int start, NodeFactory factory) {
        int maxPosition = -1;
        for (SeqState state : states) {
            maxPosition = Math.max(maxPosition, state.ctx.getCurrentPosition());
        }
        ADTList<ParseContext<MixFixAst, Token>> result = ADTList.nil();
        for (SeqState state : states) {
            if (state.ctx.getCurrentPosition() != maxPosition) {
                continue;
            }
            result = result.cons(state.ctx
                    .setResult(factory.create(state.children, maxPosition)));
        }
        return result;
    }

    private static List<SeqState> withChild(List<SeqState> states, MixFixAst child) {
        List<SeqState> result = new ArrayList<>();
        for (SeqState state : states) {
            List<MixFixAst> children = new ArrayList<>(state.children);
            children.add(child);
            result.add(new SeqState(state.ctx, children));
        }
        return result;
    }

    private static boolean isSimpleIdentToken(Token token) {
        return token.getType() == JavaKeYLexer.IDENT
                || token.getType() == JavaKeYLexer.MATCH_IDENT;
    }

    private static boolean isSortToken(Token token) {
        return switch (token.getType()) {
            case JavaKeYLexer.IDENT, JavaKeYLexer.MATCH_IDENT, JavaKeYLexer.DOT,
                    JavaKeYLexer.EMPTYBRACKETS, JavaKeYLexer.LESS, JavaKeYLexer.GREATER,
                    JavaKeYLexer.GREATER_CONTD, JavaKeYLexer.COMMA ->
                true;
            default -> false;
        };
    }

    private static List<ParseContext<MixFixAst, Token>> onlyMaxPosition(
            ADTList<ParseContext<MixFixAst, Token>> contexts) {
        int max = -1;
        for (ParseContext<MixFixAst, Token> context : contexts) {
            max = Math.max(max, context.getCurrentPosition());
        }
        List<ParseContext<MixFixAst, Token>> result = new ArrayList<>();
        for (ParseContext<MixFixAst, Token> context : contexts) {
            if (context.getCurrentPosition() == max) {
                result.add(context);
            }
        }
        return result;
    }

    private static List<ParseContext<MixFixAst, Token>> parseUntil(
            ParseContext<MixFixAst, Token> context, int minBinding, int... stopTokens) {
        List<ParseContext<MixFixAst, Token>> result = new ArrayList<>();
        for (ParseContext<MixFixAst, Token> parsed : context.parseExpression(minBinding)) {
            if (parsed.hasFinished()) {
                continue;
            }
            int type = parsed.getCurrentToken().getType();
            for (int stop : stopTokens) {
                if (type == stop) {
                    result.add(parsed);
                    break;
                }
            }
        }
        return result;
    }

    private record ArgBranch(ParseContext<MixFixAst, Token> ctx, List<MixFixAst> args) {
    }

    private static List<ArgBranch> parseArgumentList(ParseContext<MixFixAst, Token> context) {
        List<ArgBranch> result = new ArrayList<>();
        if (context.hasFinished()) {
            return result;
        }
        if (context.getCurrentToken().getType() == JavaKeYLexer.RPAREN) {
            result.add(new ArgBranch(context.consumeToken(), List.of()));
            return result;
        }
        for (ParseContext<MixFixAst, Token> term : context.parseExpression(0)) {
            if (term.hasFinished()) {
                continue;
            }
            int next = term.getCurrentToken().getType();
            if (next == JavaKeYLexer.RPAREN) {
                result.add(new ArgBranch(term.consumeToken(), List.of(term.getResult())));
            } else if (next == JavaKeYLexer.COMMA) {
                for (ArgBranch rest : parseArgumentList(term.consumeToken())) {
                    List<MixFixAst> args = new ArrayList<>();
                    args.add(term.getResult());
                    args.addAll(rest.args);
                    result.add(new ArgBranch(rest.ctx, args));
                }
            }
        }
        return result;
    }

    private record NodeState(ParseContext<MixFixAst, Token> ctx, MixFixAst node) {
    }

    private static List<NodeState> parseCallTail(ParseContext<MixFixAst, Token> context,
            Token token) {
        int start = context.getCurrentPosition();
        ParseContext<MixFixAst, Token> cur = context;
        List<MixFixAst> prefix = new ArrayList<>();
        int flags = 0;
        if (!cur.hasFinished() && cur.getCurrentToken().getType() == JavaKeYLexer.LBRACE) {
            cur = cur.consumeToken();
            int boundStart = cur.getCurrentPosition();
            ParseContext<MixFixAst, Token> scan = cur;
            while (!scan.hasFinished() && scan.getCurrentToken().getType() != JavaKeYLexer.SEMI) {
                scan = scan.consumeToken();
            }
            if (scan.hasFinished()) {
                return List.of();
            }
            int semiPos = scan.getCurrentPosition();
            scan = scan.consumeToken();
            if (scan.hasFinished()
                    || scan.getCurrentToken().getType() != JavaKeYLexer.RBRACE) {
                return List.of();
            }
            scan = scan.consumeToken();
            prefix.add(MixFixAst.boundVariables(token, boundStart, semiPos));
            flags |= MixFixAst.CALL_BOUND_VARS;
            cur = scan;
        }
        if (cur.hasFinished() || cur.getCurrentToken().getType() != JavaKeYLexer.LPAREN) {
            return List.of();
        }
        List<NodeState> result = new ArrayList<>();
        for (ArgBranch branch : parseArgumentList(cur.consumeToken())) {
            List<MixFixAst> children = new ArrayList<>(prefix);
            children.addAll(branch.args);
            int end = branch.ctx.getCurrentPosition();
            result.add(new NodeState(branch.ctx,
                MixFixAst.of(MixFixAst.Kind.CALL_TAIL, token, flags, children, start, end)));
        }
        return result;
    }

    private record AttrDraft(ParseContext<MixFixAst, Token> ctx, List<MixFixAst> children,
            int flags) {
    }

    private static List<AttrDraft> withOptionalAttrCall(List<AttrDraft> drafts) {
        List<AttrDraft> result = new ArrayList<>();
        for (AttrDraft draft : drafts) {
            if (!draft.ctx.hasFinished() && (draft.ctx.getCurrentToken()
                    .getType() == JavaKeYLexer.LBRACE
                    || draft.ctx.getCurrentToken().getType() == JavaKeYLexer.LPAREN)) {
                List<NodeState> calls = parseCallTail(draft.ctx, null);
                if (calls.isEmpty()) {
                    continue;
                }
                for (NodeState call : calls) {
                    List<MixFixAst> children = new ArrayList<>(draft.children);
                    children.add(call.node);
                    result.add(new AttrDraft(call.ctx, children,
                        draft.flags | MixFixAst.ATTR_CALL));
                }
            } else {
                result.add(draft);
            }
        }
        return result;
    }

    private static List<AttrDraft> withOptionalAttrHeap(List<AttrDraft> drafts) {
        List<AttrDraft> result = new ArrayList<>();
        for (AttrDraft draft : drafts) {
            if (!draft.ctx.hasFinished()
                    && draft.ctx.getCurrentToken().getType() == JavaKeYLexer.AT) {
                ParseContext<MixFixAst, Token> p = draft.ctx.consumeToken();
                if (p.hasFinished()) {
                    continue;
                }
                for (ParseContext<MixFixAst, Token> parsed : onlyMaxPosition(
                    p.parseExpression(POSTFIX_BINDING))) {
                    MixFixAst heap = parsed.getResult();
                    if (heap == null) {
                        continue;
                    }
                    List<MixFixAst> children = new ArrayList<>(draft.children);
                    children.add(heap);
                    result.add(new AttrDraft(parsed, children,
                        draft.flags | MixFixAst.ATTR_HEAP));
                }
            } else {
                result.add(draft);
            }
        }
        return result;
    }

    private static List<NodeState> parseAttribute(ParseContext<MixFixAst, Token> context) {
        if (context.hasFinished()
                || context.getCurrentToken().getType() != JavaKeYLexer.DOT) {
            return List.of();
        }
        int attrStart = context.getCurrentPosition();
        ParseContext<MixFixAst, Token> cur = context.consumeToken();
        if (cur.hasFinished()) {
            return List.of();
        }
        Token current = cur.getCurrentToken();
        if (current.getType() == JavaKeYLexer.STAR) {
            ParseContext<MixFixAst, Token> after = cur.consumeToken();
            return List.of(new NodeState(after,
                MixFixAst.of(MixFixAst.Kind.ATTRIBUTE, current, MixFixAst.ATTR_STAR,
                    List.of(), attrStart, after.getCurrentPosition())));
        }
        if (current.getType() == JavaKeYLexer.LPAREN) {
            ParseContext<MixFixAst, Token> p = cur.consumeToken();
            if (p.hasFinished()) {
                return List.of();
            }
            Token sortFirst = p.getCurrentToken();
            int sortStart = p.getCurrentPosition();
            while (!p.hasFinished()
                    && p.getCurrentToken().getType() != JavaKeYLexer.DOUBLECOLON) {
                if (!isSortToken(p.getCurrentToken())) {
                    return List.of();
                }
                p = p.consumeToken();
            }
            if (p.hasFinished()) {
                return List.of();
            }
            int sortEnd = p.getCurrentPosition();
            if (sortStart == sortEnd) {
                return List.of();
            }
            p = p.consumeToken(); // consume ::
            if (p.hasFinished() || !isSimpleIdentToken(p.getCurrentToken())) {
                return List.of();
            }
            Token idToken = p.getCurrentToken();
            p = p.consumeToken();
            if (p.hasFinished() || p.getCurrentToken().getType() != JavaKeYLexer.RPAREN) {
                return List.of();
            }
            p = p.consumeToken(); // consume )
            List<AttrDraft> drafts = List.of(new AttrDraft(p,
                List.of(MixFixAst.tokenRange(MixFixAst.Kind.SORT, sortFirst, sortStart, sortEnd)),
                MixFixAst.ATTR_COMPLEX));
            drafts = withOptionalAttrCall(drafts);
            drafts = withOptionalAttrHeap(drafts);
            return finishAttributes(drafts, idToken, attrStart);
        }
        if (isSimpleIdentToken(current)) {
            Token idToken = current;
            ParseContext<MixFixAst, Token> p = cur.consumeToken();
            List<AttrDraft> drafts = List.of(new AttrDraft(p, List.of(), 0));
            drafts = withOptionalAttrCall(drafts);
            drafts = withOptionalAttrHeap(drafts);
            return finishAttributes(drafts, idToken, attrStart);
        }
        return List.of();
    }

    private static List<NodeState> finishAttributes(List<AttrDraft> drafts, Token token,
            int attrStart) {
        List<NodeState> result = new ArrayList<>();
        for (AttrDraft draft : drafts) {
            int end = draft.ctx.getCurrentPosition();
            result.add(new NodeState(draft.ctx, MixFixAst.of(MixFixAst.Kind.ATTRIBUTE, token,
                draft.flags, draft.children, attrStart, end)));
        }
        return result;
    }

    private record QualifierScan(ParseContext<MixFixAst, Token> afterColon, int end) {
    }

    private static QualifierScan scanQualifier(ParseContext<MixFixAst, Token> context) {
        ParseContext<MixFixAst, Token> scan = context.consumeToken();
        if (!scan.hasFinished()
                && scan.getCurrentToken().getType() == JavaKeYLexer.DOUBLECOLON) {
            return new QualifierScan(scan.consumeToken(), scan.getCurrentPosition());
        }
        while (!scan.hasFinished() && scan.getCurrentToken().getType() == JavaKeYLexer.DOT) {
            ParseContext<MixFixAst, Token> afterDot = scan.consumeToken();
            if (afterDot.hasFinished() || !isSimpleIdentToken(afterDot.getCurrentToken())) {
                return null;
            }
            ParseContext<MixFixAst, Token> afterId = afterDot.consumeToken();
            if (!afterId.hasFinished()
                    && afterId.getCurrentToken().getType() == JavaKeYLexer.DOUBLECOLON) {
                return new QualifierScan(afterId.consumeToken(), afterId.getCurrentPosition());
            }
            scan = afterId;
        }
        return null;
    }

    private record SortArgsScan(ParseContext<MixFixAst, Token> ctx, int start, int end) {
    }

    private static SortArgsScan scanSortArgs(ParseContext<MixFixAst, Token> context) {
        if (context.hasFinished() || context.getCurrentToken().getType() != JavaKeYLexer.LESS) {
            return null;
        }
        int start = context.getCurrentPosition();
        ParseContext<MixFixAst, Token> p = context.consumeToken();
        int depth = 1;
        int end = start;
        while (!p.hasFinished() && depth > 0) {
            Token t = p.getCurrentToken();
            int type = t.getType();
            if (type == JavaKeYLexer.LESS) {
                depth++;
                p = p.consumeToken();
                end = p.getCurrentPosition();
            } else if (type == JavaKeYLexer.GREATER || type == JavaKeYLexer.GREATER_CONTD) {
                depth--;
                p = p.consumeToken();
                end = p.getCurrentPosition();
            } else if (isSortToken(t)) {
                p = p.consumeToken();
                end = p.getCurrentPosition();
            } else {
                return null;
            }
        }
        if (depth != 0) {
            return null;
        }
        if (!p.hasFinished()) {
            Token next = p.getCurrentToken();
            switch (next.getType()) {
                case JavaKeYLexer.IDENT, JavaKeYLexer.MATCH_IDENT, JavaKeYLexer.INT_LITERAL,
                        JavaKeYLexer.HEX_LITERAL, JavaKeYLexer.BIN_LITERAL,
                        JavaKeYLexer.TRUE, JavaKeYLexer.FALSE, JavaKeYLexer.STRING_LITERAL,
                        JavaKeYLexer.CHAR_LITERAL -> {
                    return null;
                }
                default -> {
                }
            }
        }
        return new SortArgsScan(p, start, end);
    }

    private record SuffixDraft(ParseContext<MixFixAst, Token> ctx, MixFixAst.Kind kind,
            Token token, int flags, List<MixFixAst> extra) {
    }

    private static List<SuffixDraft> parseBracketSuffix(
            ParseContext<MixFixAst, Token> context) {
        if (context.hasFinished()
                || context.getCurrentToken().getType() != JavaKeYLexer.LBRACKET) {
            return List.of();
        }
        ParseContext<MixFixAst, Token> cur = context.consumeToken();
        if (cur.hasFinished()) {
            return List.of();
        }
        if (cur.getCurrentToken().getType() == JavaKeYLexer.STAR) {
            Token star = cur.getCurrentToken();
            ParseContext<MixFixAst, Token> afterStar = cur.consumeToken();
            if (!afterStar.hasFinished()
                    && afterStar.getCurrentToken().getType() == JavaKeYLexer.RBRACKET) {
                return List.of(new SuffixDraft(afterStar.consumeToken(),
                    MixFixAst.Kind.STAR_ACCESS, star, 0, List.of()));
            }
            return List.of();
        }
        List<SuffixDraft> heapUpdates = new ArrayList<>();
        for (ParseContext<MixFixAst, Token> target : parseUntil(cur, 3, JavaKeYLexer.ASSIGN)) {
            ParseContext<MixFixAst, Token> afterAssign = target.consumeToken();
            for (ParseContext<MixFixAst, Token> value : parseUntil(afterAssign, 0,
                JavaKeYLexer.RBRACKET)) {
                ParseContext<MixFixAst, Token> afterBracket = value.consumeToken();
                heapUpdates.add(new SuffixDraft(afterBracket, MixFixAst.Kind.HEAP_UPDATE, null,
                    0, List.of(target.getResult(), value.getResult())));
            }
        }
        if (!heapUpdates.isEmpty()) {
            return heapUpdates;
        }
        if (isSimpleIdentToken(cur.getCurrentToken())) {
            Token id = cur.getCurrentToken();
            ParseContext<MixFixAst, Token> afterId = cur.consumeToken();
            if (!afterId.hasFinished()
                    && afterId.getCurrentToken().getType() == JavaKeYLexer.LPAREN) {
                List<SuffixDraft> heapTerms = new ArrayList<>();
                for (ArgBranch branch : parseArgumentList(afterId.consumeToken())) {
                    if (!branch.ctx.hasFinished()
                            && branch.ctx.getCurrentToken().getType() == JavaKeYLexer.RBRACKET) {
                        heapTerms.add(new SuffixDraft(branch.ctx.consumeToken(),
                            MixFixAst.Kind.HEAP_TERM, id, 0, branch.args));
                    }
                }
                if (!heapTerms.isEmpty()) {
                    return heapTerms;
                }
            }
        }
        List<SuffixDraft> indexResults = new ArrayList<>();
        for (ParseContext<MixFixAst, Token> index : parseUntil(cur, 0, JavaKeYLexer.RBRACKET,
            JavaKeYLexer.DOTRANGE)) {
            if (index.getCurrentToken().getType() == JavaKeYLexer.DOTRANGE) {
                ParseContext<MixFixAst, Token> afterRange = index.consumeToken();
                for (ParseContext<MixFixAst, Token> range : parseUntil(afterRange, 0,
                    JavaKeYLexer.RBRACKET)) {
                    ParseContext<MixFixAst, Token> afterBracket = range.consumeToken();
                    indexResults.add(new SuffixDraft(afterBracket, MixFixAst.Kind.INDEX_ACCESS,
                        null, MixFixAst.BRACKET_HAS_RANGE,
                        List.of(index.getResult(), range.getResult())));
                }
            } else {
                ParseContext<MixFixAst, Token> afterBracket = index.consumeToken();
                indexResults.add(new SuffixDraft(afterBracket, MixFixAst.Kind.INDEX_ACCESS,
                    null, 0, List.of(index.getResult())));
            }
        }
        return indexResults;
    }

    private abstract static class PostfixRule implements MixFixRule<MixFixAst, Token> {
        @Override
        public boolean isLeftRecursive() {
            return true;
        }

        protected boolean applicable(ParseContext<MixFixAst, Token> context, int minBinding) {
            return POSTFIX_BINDING >= minBinding
                    && POSTFIX_BINDING <= context.getMaxBinding();
        }
    }

    private static class LabelPostfixRule extends PostfixRule {
        @Override
        public ADTList<ParseContext<MixFixAst, Token>> parse(
                ParseContext<MixFixAst, Token> context, int minBinding) {
            if (!applicable(context, minBinding)
                    || context.getCurrentToken().getType() != JavaKeYLexer.LGUILLEMETS) {
                return ADTList.nil();
            }
            MixFixAst left = context.getResult();
            Token first = context.getCurrentToken();
            ParseContext<MixFixAst, Token> cur = context.consumeToken();
            int labelsStart = cur.getCurrentPosition();
            int labelsEnd = -1;
            while (!cur.hasFinished()) {
                Token t = cur.getCurrentToken();
                if (t.getType() == JavaKeYLexer.RGUILLEMETS) {
                    labelsEnd = cur.getCurrentPosition();
                    cur = cur.consumeToken();
                    break;
                }
                if (t.getType() == JavaKeYLexer.GREATER_CONTD) {
                    ParseContext<MixFixAst, Token> afterFirst = cur.consumeToken();
                    if (!afterFirst.hasFinished()
                            && afterFirst.getCurrentToken().getType() == JavaKeYLexer.GREATER) {
                        labelsEnd = cur.getCurrentPosition();
                        cur = afterFirst.consumeToken();
                        break;
                    }
                    return ADTList.nil();
                }
                cur = cur.consumeToken();
            }
            if (labelsEnd < 0) {
                return ADTList.nil();
            }
            MixFixAst labels = MixFixAst.tokenRange(MixFixAst.Kind.LABELS, first, labelsStart,
                labelsEnd);
            MixFixAst labeled = MixFixAst.labeled(left, labels, left.getStart(),
                cur.getCurrentPosition());
            return ADTList.singleton(cur.setResult(labeled));
        }
    }

    private static class AttributePostfixRule extends PostfixRule {
        @Override
        public ADTList<ParseContext<MixFixAst, Token>> parse(
                ParseContext<MixFixAst, Token> context, int minBinding) {
            if (!applicable(context, minBinding)
                    || context.getCurrentToken().getType() != JavaKeYLexer.DOT) {
                return ADTList.nil();
            }
            MixFixAst left = context.getResult();
            ADTList<ParseContext<MixFixAst, Token>> result = ADTList.nil();
            for (NodeState attr : parseAttribute(context)) {
                List<MixFixAst> children = new ArrayList<>();
                children.add(left);
                children.addAll(attr.node.getChildren());
                MixFixAst applied = MixFixAst.of(MixFixAst.Kind.ATTRIBUTE, attr.node.getToken(),
                    attr.node.getOperatorType() | MixFixAst.ATTR_HAS_BASE, children,
                    left.getStart(), attr.ctx.getCurrentPosition());
                result = result.cons(attr.ctx.setResult(applied));
            }
            return result;
        }
    }

    private static class BracketPostfixRule extends PostfixRule {
        @Override
        public ADTList<ParseContext<MixFixAst, Token>> parse(
                ParseContext<MixFixAst, Token> context, int minBinding) {
            if (!applicable(context, minBinding)
                    || context.getCurrentToken().getType() != JavaKeYLexer.LBRACKET) {
                return ADTList.nil();
            }
            MixFixAst left = context.getResult();
            ADTList<ParseContext<MixFixAst, Token>> result = ADTList.nil();
            for (SuffixDraft draft : parseBracketSuffix(context)) {
                List<MixFixAst> children = new ArrayList<>();
                children.add(left);
                children.addAll(draft.extra);
                MixFixAst suffix = MixFixAst.of(draft.kind, draft.token, draft.flags, children,
                    left.getStart(), draft.ctx.getCurrentPosition());
                ParseContext<MixFixAst, Token> after = draft.ctx;
                if (!after.hasFinished()
                        && after.getCurrentToken().getType() == JavaKeYLexer.AT) {
                    ParseContext<MixFixAst, Token> heapStart = after.consumeToken();
                    if (heapStart.hasFinished()) {
                        continue;
                    }
                    for (ParseContext<MixFixAst, Token> parsed : onlyMaxPosition(
                        heapStart.parseExpression(POSTFIX_BINDING))) {
                        MixFixAst heap = parsed.getResult();
                        if (heap == null) {
                            continue;
                        }
                        MixFixAst replaced = MixFixAst.of(MixFixAst.Kind.HEAP_REPLACE, null, -1,
                            List.of(suffix, heap), left.getStart(),
                            parsed.getCurrentPosition());
                        result = result.cons(parsed.setResult(replaced));
                    }
                } else {
                    result = result.cons(after.setResult(suffix));
                }
            }
            return result;
        }
    }

    private static class TildeRule implements MixFixRule<MixFixAst, Token> {
        @Override
        public boolean isLeftRecursive() {
            return false;
        }

        @Override
        public ADTList<ParseContext<MixFixAst, Token>> parse(
                ParseContext<MixFixAst, Token> context, int minBinding) {
            if (context.getCurrentToken().getType() != JavaKeYLexer.TILDE) {
                return ADTList.nil();
            }
            List<SeqState> states = seqStart(context);
            states = seqConsume(states, JavaKeYLexer.TILDE);
            states = seqParse(states, 0);
            states = seqConsume(states, JavaKeYLexer.TILDE);
            ADTList<ParseContext<MixFixAst, Token>> result = ADTList.nil();
            int max = -1;
            for (SeqState state : states) {
                max = Math.max(max, state.ctx.getCurrentPosition());
            }
            for (SeqState state : states) {
                if (state.ctx.getCurrentPosition() == max && !state.children.isEmpty()) {
                    result = result.cons(state.ctx.setResult(state.children.get(0)));
                }
            }
            return result;
        }
    }

    private static class LocsetRule implements MixFixRule<MixFixAst, Token> {
        @Override
        public boolean isLeftRecursive() {
            return false;
        }

        @Override
        public ADTList<ParseContext<MixFixAst, Token>> parse(
                ParseContext<MixFixAst, Token> context, int minBinding) {
            if (context.getCurrentToken().getType() != JavaKeYLexer.LBRACE) {
                return ADTList.nil();
            }
            ParseContext<MixFixAst, Token> afterBrace = context.consumeToken();
            if (!afterBrace.hasFinished()
                    && afterBrace.getCurrentToken().getType() == JavaKeYLexer.SUBST) {
                return ADTList.nil();
            }
            Token first = context.getCurrentToken();
            int start = context.getCurrentPosition();
            if (afterBrace.hasFinished()) {
                return ADTList.nil();
            }
            if (afterBrace.getCurrentToken().getType() == JavaKeYLexer.RBRACE) {
                ParseContext<MixFixAst, Token> done = afterBrace.consumeToken();
                return ADTList.singleton(done.setResult(MixFixAst.of(MixFixAst.Kind.LOCSET,
                    first, -1, List.of(), start, done.getCurrentPosition())));
            }
            List<SeqState> states = List.of(new SeqState(afterBrace, List.of()));
            boolean firstLocation = true;
            while (true) {
                List<SeqState> locationStates = new ArrayList<>();
                for (SeqState state : states) {
                    if (state.ctx.hasFinished()) {
                        continue;
                    }
                    if (!firstLocation) {
                        if (state.ctx.getCurrentToken().getType() != JavaKeYLexer.LPAREN) {
                            continue;
                        }
                    } else {
                        if (state.ctx.getCurrentToken().getType() != JavaKeYLexer.LPAREN) {
                            continue;
                        }
                    }
                    ParseContext<MixFixAst, Token> afterParen = state.ctx.consumeToken();
                    for (ParseContext<MixFixAst, Token> obj : parseUntil(afterParen, 3,
                        JavaKeYLexer.COMMA)) {
                        ParseContext<MixFixAst, Token> afterComma = obj.consumeToken();
                        for (ParseContext<MixFixAst, Token> field : parseUntil(afterComma, 3,
                            JavaKeYLexer.RPAREN)) {
                            ParseContext<MixFixAst, Token> afterParen2 = field.consumeToken();
                            MixFixAst location = MixFixAst.location(obj.getResult(),
                                field.getResult());
                            List<MixFixAst> locs = new ArrayList<>(state.children);
                            locs.add(location);
                            locationStates.add(new SeqState(afterParen2, locs));
                        }
                    }
                }
                if (locationStates.isEmpty()) {
                    return ADTList.nil();
                }
                states = locationStates;
                firstLocation = false;
                List<SeqState> closed = new ArrayList<>();
                List<SeqState> next = new ArrayList<>();
                for (SeqState state : states) {
                    if (state.ctx.hasFinished()) {
                        continue;
                    }
                    int type = state.ctx.getCurrentToken().getType();
                    if (type == JavaKeYLexer.RBRACE) {
                        closed.add(state);
                    } else if (type == JavaKeYLexer.COMMA) {
                        next.add(new SeqState(state.ctx.consumeToken(), state.children));
                    }
                }
                if (!closed.isEmpty()) {
                    ADTList<ParseContext<MixFixAst, Token>> result = ADTList.nil();
                    for (SeqState state : closed) {
                        ParseContext<MixFixAst, Token> done = state.ctx.consumeToken();
                        result = result.cons(done.setResult(MixFixAst.of(MixFixAst.Kind.LOCSET,
                            first, -1, state.children, start, done.getCurrentPosition())));
                    }
                    return result;
                }
                if (next.isEmpty()) {
                    return ADTList.nil();
                }
                states = next;
            }
        }
    }

    private static class AccessTermRule implements MixFixRule<MixFixAst, Token> {
        @Override
        public boolean isLeftRecursive() {
            return false;
        }

        @Override
        public ADTList<ParseContext<MixFixAst, Token>> parse(
                ParseContext<MixFixAst, Token> context, int minBinding) {
            Token first = context.getCurrentToken();
            int start = context.getCurrentPosition();
            boolean simple = isSimpleIdentToken(first);
            boolean numeric = first.getType() == JavaKeYLexer.INT_LITERAL;
            if (!simple && !numeric) {
                return ADTList.nil();
            }
            Token firstName;
            ParseContext<MixFixAst, Token> afterName;
            int qualifierStart = -1;
            int qualifierEnd = -1;
            if (simple) {
                QualifierScan qualifier = scanQualifier(context);
                if (qualifier != null) {
                    qualifierStart = start;
                    qualifierEnd = qualifier.end;
                    ParseContext<MixFixAst, Token> qn = qualifier.afterColon;
                    if (qn.hasFinished() || !isSimpleIdentToken(qn.getCurrentToken())) {
                        return ADTList.nil();
                    }
                    firstName = qn.getCurrentToken();
                    afterName = qn.consumeToken();
                } else {
                    firstName = first;
                    afterName = context.consumeToken();
                }
            } else {
                ParseContext<MixFixAst, Token> p = context.consumeToken();
                if (p.hasFinished()
                        || p.getCurrentToken().getType() != JavaKeYLexer.LPAREN) {
                    return ADTList.nil();
                }
                firstName = first;
                afterName = p;
            }

            int flags = 0;
            List<MixFixAst> prefix = new ArrayList<>();
            if (qualifierStart >= 0) {
                prefix.add(MixFixAst.tokenRange(MixFixAst.Kind.TOKEN_RANGE, first,
                    qualifierStart, qualifierEnd));
                flags |= MixFixAst.ACCESS_QUALIFIER;
            }
            if (simple && !afterName.hasFinished()
                    && afterName.getCurrentToken().getType() == JavaKeYLexer.LESS) {
                SortArgsScan sortArgs = scanSortArgs(afterName);
                if (sortArgs != null) {
                    prefix.add(MixFixAst.tokenRange(MixFixAst.Kind.SORT_ARGS, first,
                        sortArgs.start, sortArgs.end));
                    flags |= MixFixAst.ACCESS_SORT_ARGS;
                    afterName = sortArgs.ctx;
                }
            }

            List<SeqState> states = new ArrayList<>();
            if (!afterName.hasFinished()
                    && (afterName.getCurrentToken().getType() == JavaKeYLexer.LBRACE
                            || afterName.getCurrentToken().getType() == JavaKeYLexer.LPAREN)) {
                List<NodeState> calls = parseCallTail(afterName, firstName);
                if (calls.isEmpty()) {
                    return ADTList.nil();
                }
                flags |= MixFixAst.ACCESS_CALL;
                for (NodeState call : calls) {
                    List<MixFixAst> children = new ArrayList<>(prefix);
                    children.add(call.node);
                    states.add(new SeqState(call.ctx, children));
                }
            } else {
                states.add(new SeqState(afterName, prefix));
            }

            while (true) {
                boolean anyDot = false;
                for (SeqState state : states) {
                    if (!state.ctx.hasFinished()
                            && state.ctx.getCurrentToken().getType() == JavaKeYLexer.DOT) {
                        anyDot = true;
                        break;
                    }
                }
                if (!anyDot) {
                    break;
                }
                List<SeqState> next = new ArrayList<>();
                for (SeqState state : states) {
                    if (state.ctx.hasFinished()
                            || state.ctx.getCurrentToken().getType() != JavaKeYLexer.DOT) {
                        next.add(state);
                        continue;
                    }
                    for (NodeState attr : parseAttribute(state.ctx)) {
                        List<MixFixAst> children = new ArrayList<>(state.children);
                        children.add(attr.node);
                        next.add(new SeqState(attr.ctx, children));
                    }
                }
                if (next.isEmpty()) {
                    return ADTList.nil();
                }
                states = next;
                if (!next.stream().anyMatch(s -> !s.ctx.hasFinished()
                        && s.ctx.getCurrentToken().getType() == JavaKeYLexer.DOT)) {
                    break;
                }
            }
            final int finalFlags = flags;
            final Token finalName = firstName;
            return seqFinish(states, start, (children, end) -> MixFixAst.of(
                MixFixAst.Kind.ACCESS, finalName, finalFlags, children, start, end));
        }
    }

    private abstract static class CompositeRule implements MixFixRule<MixFixAst, Token> {
        @Override
        public boolean isLeftRecursive() {
            return false;
        }

        protected static ADTList<ParseContext<MixFixAst, Token>> initial(
                ParseContext<MixFixAst, Token> context, int tokenType) {
            if (context.getCurrentToken().getType() != tokenType) {
                return ADTList.nil();
            }
            return ADTList.singleton(context);
        }
    }

    private static class ModalityRule extends CompositeRule {
        @Override
        public ADTList<ParseContext<MixFixAst, Token>> parse(
                ParseContext<MixFixAst, Token> context, int minBinding) {
            if (context.getCurrentToken().getType() != JavaKeYLexer.MODALITY) {
                return ADTList.nil();
            }
            Token first = context.getCurrentToken();
            int start = context.getCurrentPosition();
            List<SeqState> states = seqStart(context);
            states = seqConsume(states, JavaKeYLexer.MODALITY);
            states = seqParse(states, 7);
            return seqFinish(states, start,
                (children, end) -> MixFixAst.modality(first, children.get(0), start, end));
        }
    }

    private static class QuantifierRule extends CompositeRule {
        @Override
        public ADTList<ParseContext<MixFixAst, Token>> parse(
                ParseContext<MixFixAst, Token> context, int minBinding) {
            int type = context.getCurrentToken().getType();
            if (type != JavaKeYLexer.FORALL && type != JavaKeYLexer.EXISTS) {
                return ADTList.nil();
            }
            Token first = context.getCurrentToken();
            int start = context.getCurrentPosition();
            List<SeqState> states = seqStart(context);
            states = seqConsume(states, type);
            states = seqConsumeUntil(states, JavaKeYLexer.SEMI);
            if (states.isEmpty()) {
                return ADTList.nil();
            }
            int semiPos = states.get(0).ctx.getCurrentPosition() - 1;
            states = withChild(states, MixFixAst.boundVariables(first, start + 1, semiPos));
            states = seqParse(states, 7);
            return seqFinish(states, start,
                (children, end) -> MixFixAst.quantifier(first, children.get(0), children.get(1),
                    start, end));
        }
    }

    private static class IfThenElseRule extends CompositeRule {
        @Override
        public ADTList<ParseContext<MixFixAst, Token>> parse(
                ParseContext<MixFixAst, Token> context, int minBinding) {
            if (context.getCurrentToken().getType() != JavaKeYLexer.IF) {
                return ADTList.nil();
            }
            int start = context.getCurrentPosition();
            List<SeqState> states = seqStart(context);
            states = seqConsume(states, JavaKeYLexer.IF);
            states = seqConsume(states, JavaKeYLexer.LPAREN);
            states = seqParse(states, 0);
            states = seqConsume(states, JavaKeYLexer.RPAREN);
            states = seqConsume(states, JavaKeYLexer.THEN);
            states = seqConsume(states, JavaKeYLexer.LPAREN);
            states = seqParse(states, 0);
            states = seqConsume(states, JavaKeYLexer.RPAREN);
            states = seqConsume(states, JavaKeYLexer.ELSE);
            states = seqConsume(states, JavaKeYLexer.LPAREN);
            states = seqParse(states, 0);
            states = seqConsume(states, JavaKeYLexer.RPAREN);
            return seqFinish(states, start,
                (children, end) -> MixFixAst.ifThenElse(children.get(0), children.get(1),
                    children.get(2), start, end));
        }
    }

    private static class IfExThenElseRule extends CompositeRule {
        @Override
        public ADTList<ParseContext<MixFixAst, Token>> parse(
                ParseContext<MixFixAst, Token> context, int minBinding) {
            if (context.getCurrentToken().getType() != JavaKeYLexer.IFEX) {
                return ADTList.nil();
            }
            Token first = context.getCurrentToken();
            int start = context.getCurrentPosition();
            List<SeqState> states = seqStart(context);
            states = seqConsume(states, JavaKeYLexer.IFEX);
            states = seqConsumeUntil(states, JavaKeYLexer.SEMI);
            if (states.isEmpty()) {
                return ADTList.nil();
            }
            int semiPos = states.get(0).ctx.getCurrentPosition() - 1;
            states = withChild(states, MixFixAst.boundVariables(first, start + 1, semiPos));
            states = seqConsume(states, JavaKeYLexer.LPAREN);
            states = seqParse(states, 0);
            states = seqConsume(states, JavaKeYLexer.RPAREN);
            states = seqConsume(states, JavaKeYLexer.THEN);
            states = seqConsume(states, JavaKeYLexer.LPAREN);
            states = seqParse(states, 0);
            states = seqConsume(states, JavaKeYLexer.RPAREN);
            states = seqConsume(states, JavaKeYLexer.ELSE);
            states = seqConsume(states, JavaKeYLexer.LPAREN);
            states = seqParse(states, 0);
            states = seqConsume(states, JavaKeYLexer.RPAREN);
            return seqFinish(states, start,
                (children, end) -> MixFixAst.of(MixFixAst.Kind.IF_EX_THEN_ELSE, null, -1,
                    children, start, end));
        }
    }

    private static class SubstitutionRule extends CompositeRule {
        @Override
        public ADTList<ParseContext<MixFixAst, Token>> parse(
                ParseContext<MixFixAst, Token> context, int minBinding) {
            if (context.getCurrentToken().getType() != JavaKeYLexer.LBRACE) {
                return ADTList.nil();
            }
            List<SeqState> states = seqStart(context);
            states = seqConsume(states, JavaKeYLexer.LBRACE);
            if (states.isEmpty() || states.get(0).ctx.hasFinished()
                    || states.get(0).ctx.getCurrentToken().getType() != JavaKeYLexer.SUBST) {
                return ADTList.nil();
            }
            Token first = context.getCurrentToken();
            int start = context.getCurrentPosition();
            states = seqConsume(states, JavaKeYLexer.SUBST);
            states = seqConsumeUntil(states, JavaKeYLexer.SEMI);
            if (states.isEmpty()) {
                return ADTList.nil();
            }
            int semiPos = states.get(0).ctx.getCurrentPosition() - 1;
            states = withChild(states, MixFixAst.boundVariables(first, start + 2, semiPos));
            states = seqParse(states, 0);
            states = seqConsume(states, JavaKeYLexer.RBRACE);
            states = seqParse(states, ATOM_BINDING);
            return seqFinish(states, start,
                (children, end) -> MixFixAst.substitution(children.get(0), children.get(1),
                    children.get(2), start, end));
        }
    }

    private static class UpdateTermRule extends CompositeRule {
        @Override
        public ADTList<ParseContext<MixFixAst, Token>> parse(
                ParseContext<MixFixAst, Token> context, int minBinding) {
            if (context.getCurrentToken().getType() != JavaKeYLexer.LBRACE) {
                return ADTList.nil();
            }
            // Substitutions also start with LBRACE and are handled by SubstitutionRule.
            ParseContext<MixFixAst, Token> afterBrace = context.consumeToken();
            if (!afterBrace.hasFinished()
                    && afterBrace.getCurrentToken().getType() == JavaKeYLexer.SUBST) {
                return ADTList.nil();
            }
            int start = context.getCurrentPosition();
            List<SeqState> states = seqStart(context);
            states = seqConsume(states, JavaKeYLexer.LBRACE);
            states = seqParse(states, 0);
            states = seqConsume(states, JavaKeYLexer.RBRACE);
            states = seqParse(states, ATOM_BINDING);
            return seqFinish(states, start,
                (children, end) -> MixFixAst.update(children.get(0), children.get(1), start,
                    end));
        }
    }

    private static class CastRule extends CompositeRule {
        @Override
        public ADTList<ParseContext<MixFixAst, Token>> parse(
                ParseContext<MixFixAst, Token> context, int minBinding) {
            if (context.getCurrentToken().getType() != JavaKeYLexer.LPAREN) {
                return ADTList.nil();
            }
            Token first = context.getCurrentToken();
            int start = context.getCurrentPosition();
            List<SeqState> states = seqStart(context);
            states = seqConsume(states, JavaKeYLexer.LPAREN);
            states = seqConsumeIdent(states);
            if (states.isEmpty()) {
                return ADTList.nil();
            }
            List<SeqState> advanced;
            do {
                advanced = advanceSortTokens(states);
                states = advanced.isEmpty() ? states : advanced;
            } while (!advanced.isEmpty());
            if (states.isEmpty()) {
                return ADTList.nil();
            }
            int rparenPos = states.get(0).ctx.getCurrentPosition();
            states = withChild(states, MixFixAst.sort(first, start + 1, rparenPos));
            states = seqConsume(states, JavaKeYLexer.RPAREN);
            states = seqParse(states, ATOM_BINDING);
            return seqFinish(states, start,
                (children, end) -> MixFixAst.cast(children.get(0), children.get(1), start, end));
        }

        private static List<SeqState> advanceSortTokens(List<SeqState> states) {
            int[] allowed = { JavaKeYLexer.IDENT, JavaKeYLexer.DOT, JavaKeYLexer.EMPTYBRACKETS,
                JavaKeYLexer.LESS, JavaKeYLexer.GREATER, JavaKeYLexer.GREATER_CONTD,
                JavaKeYLexer.COMMA };
            List<SeqState> result = new ArrayList<>();
            for (SeqState state : states) {
                if (state.ctx.hasFinished()) {
                    continue;
                }
                int type = state.ctx.getCurrentToken().getType();
                for (int candidate : allowed) {
                    if (type == candidate) {
                        result.add(new SeqState(state.ctx.consumeToken(), state.children));
                        break;
                    }
                }
            }
            return result;
        }
    }

    private static class AbbreviationRule extends CompositeRule {
        @Override
        public ADTList<ParseContext<MixFixAst, Token>> parse(
                ParseContext<MixFixAst, Token> context, int minBinding) {
            if (context.getCurrentToken().getType() != JavaKeYLexer.AT) {
                return ADTList.nil();
            }
            int start = context.getCurrentPosition();
            List<SeqState> states = seqStart(context);
            states = seqConsume(states, JavaKeYLexer.AT);
            if (states.isEmpty() || states.get(0).ctx.hasFinished()) {
                return ADTList.nil();
            }
            Token name = states.get(0).ctx.getCurrentToken();
            states = seqConsumeIdent(states);
            return seqFinish(states, start,
                (children, end) -> MixFixAst.abbreviation(name, start, end));
        }
    }

    private class KeYRule extends SequenceRule<MixFixAst, Token> {
        private final Function functionSymbol;

        protected KeYRule(Function function, Matcher<Token>[] sequence, int leftBinding,
                int rightBinding) {
            super(sequence, leftBinding, rightBinding);
            this.functionSymbol = function;
        }

        @Override
        protected MixFixAst makeResult(@NonNull ADTList<MixFixAst> results) {
            return MixFixAst.customCall(functionSymbol, results.toList());
        }
    }

    @SafeVarargs
    private static Matcher<Token>[] newMatcherArray(Matcher<Token>... matchers) {
        return matchers;
    }
}
