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

    private final MixFixRuleCollection<MixFixAst, Token> ruleCollection =
        new MixFixRuleCollection<>();
    private final Services services;

    public MixFixResolver(Services services) {
        this.services = services;

        // Primary expressions.
        ruleCollection.addRule(new LiteralRule());
        ruleCollection.addRule(new NegativeFloatingLiteralRule());
        ruleCollection.addRule(new IdentifierRule());
        ruleCollection.addRule(new FunctionCallRule());
        ruleCollection.addRule(new ParenthesesRule());

        // Unary operators. NOT binds looser than equality but tighter than AND.
        ruleCollection.addRule(new PrefixRule(JavaKeYLexer.NOT, 6));
        ruleCollection.addRule(new PrefixRule(JavaKeYLexer.MINUS, ATOM_BINDING));

        // Composite constructs. Their translation delegates the token slice to the existing
        // expression builder, but the parser has to know their extent to combine them with the
        // surrounding operators.
        ruleCollection.addRule(new ModalityRule());
        ruleCollection.addRule(new QuantifierRule());
        ruleCollection.addRule(new IfThenElseRule());
        ruleCollection.addRule(new IfExThenElseRule());
        ruleCollection.addRule(new SubstitutionRule());
        ruleCollection.addRule(new UpdateTermRule());
        ruleCollection.addRule(new CastRule());
        ruleCollection.addRule(new AbbreviationRule());
        ruleCollection.addRule(new BinderCallRule());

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
        addInfix(JavaKeYLexer.GREATER_CONTD, 8, 8);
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
                        JavaKeYLexer.UTF_EMPTY -> {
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

    private static class NegativeFloatingLiteralRule implements MixFixRule<MixFixAst, Token> {
        @Override
        public boolean isLeftRecursive() {
            return false;
        }

        @Override
        public ADTList<ParseContext<MixFixAst, Token>> parse(
                ParseContext<MixFixAst, Token> context, int minBinding) {
            if (context.getCurrentToken().getType() != JavaKeYLexer.MINUS) {
                return ADTList.nil();
            }
            int start = context.getCurrentPosition();
            ParseContext<MixFixAst, Token> afterMinus = context.consumeToken();
            if (afterMinus.hasFinished()) {
                return ADTList.nil();
            }
            Token literal = afterMinus.getCurrentToken();
            int type = literal.getType();
            if (type == JavaKeYLexer.FLOAT_LITERAL || type == JavaKeYLexer.DOUBLE_LITERAL
                    || type == JavaKeYLexer.REAL_LITERAL) {
                ParseContext<MixFixAst, Token> result = afterMinus.consumeToken();
                return ADTList.singleton(
                    result.setResult(MixFixAst.literal(context.getCurrentToken(), start,
                        start + 2)));
            }
            return ADTList.nil();
        }
    }

    private static class IdentifierRule implements MixFixRule<MixFixAst, Token> {
        @Override
        public boolean isLeftRecursive() {
            return false;
        }

        @Override
        public ADTList<ParseContext<MixFixAst, Token>> parse(
                ParseContext<MixFixAst, Token> context, int minBinding) {
            Token token = context.getCurrentToken();
            if (token.getType() == JavaKeYLexer.IDENT) {
                int start = context.getCurrentPosition();
                ParseContext<MixFixAst, Token> result = context.consumeToken();
                return ADTList.singleton(
                    result.setResult(MixFixAst.identifier(token, start, start + 1)));
            }
            return ADTList.nil();
        }
    }

    private static class FunctionCallRule implements MixFixRule<MixFixAst, Token> {
        @Override
        public boolean isLeftRecursive() {
            return false;
        }

        @Override
        public ADTList<ParseContext<MixFixAst, Token>> parse(
                ParseContext<MixFixAst, Token> context, int minBinding) {
            Token name = context.getCurrentToken();
            int start = context.getCurrentPosition();
            if (name.getType() != JavaKeYLexer.IDENT
                    && name.getType() != JavaKeYLexer.INT_LITERAL) {
                return ADTList.nil();
            }
            ParseContext<MixFixAst, Token> afterName = context.consumeToken();
            if (afterName.hasFinished()
                    || afterName.getCurrentToken().getType() != JavaKeYLexer.LPAREN) {
                return ADTList.nil();
            }
            return parseArguments(afterName.consumeToken(), name, start, new ArrayList<>());
        }

        private ADTList<ParseContext<MixFixAst, Token>> parseArguments(
                ParseContext<MixFixAst, Token> context, Token name, int start,
                List<MixFixAst> arguments) {
            if (context.hasFinished()) {
                return ADTList.nil();
            }
            if (context.getCurrentToken().getType() == JavaKeYLexer.RPAREN) {
                int end = context.getCurrentPosition() + 1;
                ParseContext<MixFixAst, Token> result = context.consumeToken();
                return ADTList.singleton(
                    result.setResult(MixFixAst.call(name, arguments, start, end)));
            }
            ADTList<ParseContext<MixFixAst, Token>> result = ADTList.nil();
            for (ParseContext<MixFixAst, Token> argument : context.parseExpression(0)) {
                if (argument.hasFinished()) {
                    continue;
                }
                int next = argument.getCurrentToken().getType();
                if (next == JavaKeYLexer.RPAREN) {
                    List<MixFixAst> completed = new ArrayList<>(arguments);
                    completed.add(argument.getResult());
                    int end = argument.getCurrentPosition() + 1;
                    ParseContext<MixFixAst, Token> finalCtx = argument.consumeToken();
                    result = result.cons(
                        finalCtx.setResult(MixFixAst.call(name, completed, start, end)));
                } else if (next == JavaKeYLexer.COMMA) {
                    List<MixFixAst> completed = new ArrayList<>(arguments);
                    completed.add(argument.getResult());
                    ADTList<ParseContext<MixFixAst, Token>> rest =
                        parseArguments(argument.consumeToken(), name, start, completed);
                    for (ParseContext<MixFixAst, Token> r : rest) {
                        result = result.cons(r);
                    }
                }
            }
            return result;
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
            for (ParseContext<MixFixAst, Token> operand : context.consumeToken()
                    .parseExpression(rightBinding + 1)) {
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

        @Override
        protected MixFixAst makeResult(@NonNull ADTList<MixFixAst> results) {
            List<MixFixAst> list = results.toList();
            assert list.size() == 2;
            return MixFixAst.binary(operatorType, list.get(0), list.get(1));
        }
    }

    private static ADTList<ParseContext<MixFixAst, Token>> consumeToken(
            ADTList<ParseContext<MixFixAst, Token>> states, int tokenType) {
        ADTList<ParseContext<MixFixAst, Token>> result = ADTList.nil();
        for (ParseContext<MixFixAst, Token> state : states) {
            if (!state.hasFinished() && state.getCurrentToken().getType() == tokenType) {
                result = result.cons(state.consumeToken());
            }
        }
        return result;
    }

    private static ADTList<ParseContext<MixFixAst, Token>> consumeUntil(
            ADTList<ParseContext<MixFixAst, Token>> states, int tokenType) {
        ADTList<ParseContext<MixFixAst, Token>> result = ADTList.nil();
        for (ParseContext<MixFixAst, Token> state : states) {
            ParseContext<MixFixAst, Token> cur = state;
            while (!cur.hasFinished() && cur.getCurrentToken().getType() != tokenType) {
                cur = cur.consumeToken();
            }
            if (!cur.hasFinished()) {
                result = result.cons(cur.consumeToken());
            }
        }
        return result;
    }

    private static ADTList<ParseContext<MixFixAst, Token>> parseTerm(
            ADTList<ParseContext<MixFixAst, Token>> states, int minBinding) {
        ADTList<ParseContext<MixFixAst, Token>> result = ADTList.nil();
        for (ParseContext<MixFixAst, Token> state : states) {
            for (ParseContext<MixFixAst, Token> parsed : state.parseExpression(minBinding)) {
                result = result.cons(parsed);
            }
        }
        return result;
    }

    private static ADTList<ParseContext<MixFixAst, Token>> finishFallback(
            ADTList<ParseContext<MixFixAst, Token>> states, Token first, int start) {
        int maxPosition = -1;
        for (ParseContext<MixFixAst, Token> state : states) {
            maxPosition = Math.max(maxPosition, state.getCurrentPosition());
        }
        ADTList<ParseContext<MixFixAst, Token>> result = ADTList.nil();
        for (ParseContext<MixFixAst, Token> state : states) {
            if (state.getCurrentPosition() != maxPosition) {
                continue;
            }
            result = result.cons(
                state.setResult(MixFixAst.fallback(first, start, state.getCurrentPosition())));
        }
        return result;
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
            ADTList<ParseContext<MixFixAst, Token>> states = ADTList.singleton(context);
            states = consumeToken(states, JavaKeYLexer.IFEX);
            states = consumeUntil(states, JavaKeYLexer.LPAREN);
            states = parseTerm(states, 0);
            states = consumeToken(states, JavaKeYLexer.RPAREN);
            states = consumeToken(states, JavaKeYLexer.THEN);
            states = consumeToken(states, JavaKeYLexer.LPAREN);
            states = parseTerm(states, 0);
            states = consumeToken(states, JavaKeYLexer.RPAREN);
            states = consumeToken(states, JavaKeYLexer.ELSE);
            states = consumeToken(states, JavaKeYLexer.LPAREN);
            states = parseTerm(states, 0);
            states = consumeToken(states, JavaKeYLexer.RPAREN);
            return finishFallback(states, first, start);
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
            states = seqConsume(states, JavaKeYLexer.IDENT);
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
            states = seqConsume(states, JavaKeYLexer.IDENT);
            return seqFinish(states, start,
                (children, end) -> MixFixAst.abbreviation(name, start, end));
        }
    }

    private static class BinderCallRule extends CompositeRule {
        @Override
        public ADTList<ParseContext<MixFixAst, Token>> parse(
                ParseContext<MixFixAst, Token> context, int minBinding) {
            Token first = context.getCurrentToken();
            if (first.getType() != JavaKeYLexer.IDENT) {
                return ADTList.nil();
            }
            ParseContext<MixFixAst, Token> afterName = context.consumeToken();
            if (afterName.hasFinished()
                    || afterName.getCurrentToken().getType() != JavaKeYLexer.LBRACE) {
                return ADTList.nil();
            }
            int start = context.getCurrentPosition();
            ADTList<ParseContext<MixFixAst, Token>> states = ADTList.singleton(context);
            states = consumeToken(states, JavaKeYLexer.IDENT);
            states = consumeToken(states, JavaKeYLexer.LBRACE);
            states = consumeUntil(states, JavaKeYLexer.SEMI);
            states = consumeToken(states, JavaKeYLexer.RBRACE);
            states = consumeToken(states, JavaKeYLexer.LPAREN);
            states = consumeArguments(states);
            return finishFallback(states, first, start);
        }

        private static ADTList<ParseContext<MixFixAst, Token>> consumeArguments(
                ADTList<ParseContext<MixFixAst, Token>> states) {
            ADTList<ParseContext<MixFixAst, Token>> result = ADTList.nil();
            for (ParseContext<MixFixAst, Token> state : states) {
                if (state.hasFinished()) {
                    continue;
                }
                if (state.getCurrentToken().getType() == JavaKeYLexer.RPAREN) {
                    result = result.cons(state.consumeToken());
                } else {
                    ADTList<ParseContext<MixFixAst, Token>> args = parseTerm(
                        ADTList.singleton(state), 0);
                    for (ParseContext<MixFixAst, Token> arg : args) {
                        if (arg.hasFinished()) {
                            continue;
                        }
                        if (arg.getCurrentToken().getType() == JavaKeYLexer.RPAREN) {
                            result = result.cons(arg.consumeToken());
                        } else if (arg.getCurrentToken().getType() == JavaKeYLexer.COMMA) {
                            ADTList<ParseContext<MixFixAst, Token>> rest =
                                consumeArguments(ADTList.singleton(arg.consumeToken()));
                            for (ParseContext<MixFixAst, Token> r : rest) {
                                result = result.cons(r);
                            }
                        }
                    }
                }
            }
            return result;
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
