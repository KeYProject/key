/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.nparser;

import java.io.IOException;
import java.lang.reflect.Field;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.Locale;

import edu.kit.kastel.formal.mixfix.ADTList;
import edu.kit.kastel.formal.mixfix.Matcher;
import edu.kit.kastel.formal.mixfix.MixFixException;
import edu.kit.kastel.formal.mixfix.MixFixParser;
import edu.kit.kastel.formal.mixfix.MixFixRule;
import edu.kit.kastel.formal.mixfix.MixFixRuleCollection;
import edu.kit.kastel.formal.mixfix.ParseContext;
import edu.kit.kastel.formal.mixfix.SequenceRule;
import org.antlr.v4.runtime.CharStreams;
import org.antlr.v4.runtime.CommonTokenStream;
import org.antlr.v4.runtime.ListTokenSource;
import org.antlr.v4.runtime.Token;
import org.antlr.v4.runtime.tree.ParseTree;
import org.jspecify.annotations.NonNull;
import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

class MixfixRealTermsBenchmark {
    private static final Path RULES_DIR =
        Path.of("src/main/resources/de/uka/ilkd/key/proof/rules");

    private static final List<Path> CORPUS_FILES = List.of(
        RULES_DIR.resolve("integer/intDiv.key"),
        RULES_DIR.resolve("booleanRules.key"),
        RULES_DIR.resolve("classicalLogic/firstOrderRules.key"),
        RULES_DIR.resolve("integer/intPow.key"),
        RULES_DIR.resolve("integer/integerSimplificationRules.key"));

    private static final boolean VERBOSE = Boolean.getBoolean("mixfix.bench.verbose");

    @Test
    void benchmarkRealTerms() throws Exception {
        Field debug = Class.forName("edu.kit.kastel.formal.mixfix.DebugLog")
                .getDeclaredField("DEBUG");
        debug.setAccessible(true);
        debug.setBoolean(null, false);

        List<String> terms = new ArrayList<>();
        for (Path file : CORPUS_FILES) {
            List<String> fileTerms = collectTerms(file);
            System.out.println("Collected " + fileTerms.size() + " terms from " + file);
            terms.addAll(fileTerms);
        }
        System.out.println("Total collected terms: " + terms.size());

        MixFixRuleCollection<Object, Token> rules = createRules();
        MixFixParser<Object, Token> mixfixParser = new MixFixParser<>(rules);

        List<String> supportedTerms = new ArrayList<>();
        List<String> unsupported = new ArrayList<>();
        for (String term : terms) {
            try {
                parseWithMixfix(mixfixParser, lex(term));
                supportedTerms.add(term);
            } catch (Exception e) {
                unsupported.add(term + "  // " + e.getMessage());
            }
        }
        System.out.println("Terms supported by mixfix rules: " + supportedTerms.size()
            + ", unsupported: " + unsupported.size());
        if (VERBOSE || !unsupported.isEmpty()) {
            unsupported.stream().limit(30).forEach(s -> System.out.println("  UNSUPPORTED: "
                + s.replace('\n', ' ').replaceAll("\\s+", " ")));
        }
        assertTrue(!supportedTerms.isEmpty(), "no terms parsed");

        // Sanity check that both paths accept every term in the corpus.
        for (String term : supportedTerms) {
            parseWithAntlrRaw(term);
            assertNotNull(parseWithMixfix(mixfixParser, lex(term)));
        }

        long totalTokens = 0;
        int maxTokens = 0;
        int minTokens = Integer.MAX_VALUE;
        for (String term : supportedTerms) {
            int n = lex(term).size();
            totalTokens += n;
            maxTokens = Math.max(maxTokens, n);
            minTokens = Math.min(minTokens, n);
        }
        double avgTokens = (double) totalTokens / supportedTerms.size();
        System.out.printf(Locale.ROOT,
            "Corpus: %d terms, %d tokens (avg %.1f, min %d, max %d)%n",
            supportedTerms.size(), totalTokens, avgTokens, minTokens, maxTokens);

        // Pre-tokenize to separate lexing from parsing.
        List<List<Token>> preTokenized = new ArrayList<>(supportedTerms.size());
        for (String term : supportedTerms) {
            preTokenized.add(lex(term));
        }

        // Global pre-warm of both parser stacks so the first measured scenario is stable.
        long prewarmEnd = System.nanoTime() + 2_000_000_000L;
        while (System.nanoTime() < prewarmEnd) {
            for (String term : supportedTerms) {
                parseWithAntlrRaw(term);
                try {
                    parseWithMixfix(mixfixParser, lex(term));
                } catch (MixFixException e) {
                    throw new RuntimeException(e);
                }
            }
            for (List<Token> tokens : preTokenized) {
                parseWithAntlrTokens(tokens);
                try {
                    parseWithMixfix(mixfixParser, tokens);
                } catch (MixFixException e) {
                    throw new RuntimeException(e);
                }
            }
        }

        List<Result> results = new ArrayList<>();
        results.add(measure("real terms: ANTLR lex+parse", () -> {
            for (String term : supportedTerms) {
                parseWithAntlrRaw(term);
            }
            return Boolean.TRUE;
        }));
        results.add(measure("real terms: ANTLR parse only (pre-tokenized)", () -> {
            for (List<Token> tokens : preTokenized) {
                parseWithAntlrTokens(tokens);
            }
            return Boolean.TRUE;
        }));
        results.add(measure("real terms: mixfix lex+parse", () -> {
            for (String term : supportedTerms) {
                try {
                    parseWithMixfix(mixfixParser, lex(term));
                } catch (MixFixException e) {
                    throw new RuntimeException(e);
                }
            }
            return Boolean.TRUE;
        }));
        results.add(measure("real terms: mixfix parse only (pre-tokenized)", () -> {
            for (List<Token> tokens : preTokenized) {
                try {
                    parseWithMixfix(mixfixParser, tokens);
                } catch (MixFixException e) {
                    throw new RuntimeException(e);
                }
            }
            return Boolean.TRUE;
        }));

        System.out.println("=== MIXFIX vs ANTLR ON REAL KeY TERMS ===");
        results.forEach(r -> System.out.println(r));
        System.out.println("sink=" + sink);

        profileSlowestTerms(supportedTerms, preTokenized, mixfixParser);
    }

    private record TermTiming(String term, int tokens, double mixNs, double antlrNs) {
    }

    private static void profileSlowestTerms(List<String> terms, List<List<Token>> preTokenized,
            MixFixParser<Object, Token> mixfixParser) throws MixFixException {
        int repeats = 50;
        List<TermTiming> timings = new ArrayList<>();
        for (int i = 0; i < terms.size(); i++) {
            List<Token> tokens = preTokenized.get(i);
            for (int w = 0; w < 5; w++) {
                parseWithAntlrTokens(tokens);
                parseWithMixfix(mixfixParser, tokens);
            }
            long t0 = System.nanoTime();
            for (int r = 0; r < repeats; r++) {
                parseWithMixfix(mixfixParser, tokens);
            }
            long t1 = System.nanoTime();
            for (int r = 0; r < repeats; r++) {
                parseWithAntlrTokens(tokens);
            }
            long t2 = System.nanoTime();
            timings.add(new TermTiming(terms.get(i), tokens.size(),
                (double) (t1 - t0) / repeats, (double) (t2 - t1) / repeats));
        }
        timings.sort((a, b) -> Double.compare(b.mixNs(), a.mixNs()));
        timings.stream().limit(10).forEach(t -> System.out.printf(Locale.ROOT,
            "SLOW %8.0f ns (mix) %8.0f ns (ANTLR) %3d tok: %s%n",
            t.mixNs(), t.antlrNs(), t.tokens(),
            t.term().replace('\n', ' ').replaceAll("\\s+", " ")));
    }

    private static void parseWithAntlrRaw(String term) {
        ParsingFacade.parseExpression(CharStreams.fromString(term));
    }

    private static void parseWithAntlrTokens(List<Token> tokens) {
        JavaKeYParser parser = new JavaKeYParser(
            new CommonTokenStream(new ListTokenSource(tokens)));
        parser.termEOF();
    }

    private static Object parseWithMixfix(MixFixParser<Object, Token> parser,
            List<Token> tokens) throws MixFixException {
        return parser.parseExpression(tokens);
    }

    private static List<Token> lex(String term) {
        JavaKeYLexer lexer = ParsingFacade.createLexer(CharStreams.fromString(term));
        CommonTokenStream stream = new CommonTokenStream(lexer);
        stream.fill();
        List<Token> result = new ArrayList<>();
        for (Token t : stream.getTokens()) {
            if (t.getChannel() == Token.DEFAULT_CHANNEL && t.getType() != Token.EOF) {
                result.add(t);
            }
        }
        return result;
    }

    private static List<String> collectTerms(Path file) throws IOException {
        String source = Files.readString(file);
        KeyAst.File ast = ParsingFacade.parseFile(CharStreams.fromString(source));
        List<String> terms = new ArrayList<>();
        collectTerms(ParsingFacade.getParseRuleContext(ast), source, terms);
        return terms;
    }

    private static void collectTerms(ParseTree node, String source, List<String> terms) {
        if (node instanceof JavaKeYParser.TermContext ctx) {
            Token start = ctx.getStart();
            Token stop = ctx.getStop();
            if (start != null && stop != null) {
                terms.add(source.substring(start.getStartIndex(), stop.getStopIndex() + 1));
            }
            return;
        }
        for (int i = 0; i < node.getChildCount(); i++) {
            collectTerms(node.getChild(i), source, terms);
        }
    }

    private record Result(String scenario, double nsPerOp, double opsPerSec, double stddevPct) {
        @Override
        public String toString() {
            return String.format(Locale.ROOT,
                "%-46s %12.1f ns/corpus  %10.2f corpus/s  (sd %4.1f%%)",
                scenario, nsPerOp, opsPerSec, stddevPct);
        }
    }

    private static Result measure(String name, java.util.function.Supplier<?> op) {
        final long warmupNs = 1_000_000_000L;
        final long roundNs = 400_000_000L;
        final int rounds = 7;

        long warmupEnd = System.nanoTime() + warmupNs;
        while (System.nanoTime() < warmupEnd) {
            runChunk(op);
        }

        double[] nsPerOp = new double[rounds];
        double[] opsPerSec = new double[rounds];
        for (int r = 0; r < rounds; r++) {
            long start = System.nanoTime();
            long deadline = start + roundNs;
            long count = 0;
            while (System.nanoTime() < deadline) {
                count += runChunk(op);
            }
            long elapsed = System.nanoTime() - start;
            nsPerOp[r] = (double) elapsed / count;
            opsPerSec[r] = count * 1_000_000_000.0 / elapsed;
        }

        double[] sorted = nsPerOp.clone();
        Arrays.sort(sorted);
        double median = sorted[rounds / 2];
        double mean = Arrays.stream(nsPerOp).average().orElseThrow();
        double variance = Arrays.stream(nsPerOp).map(v -> (v - mean) * (v - mean)).sum()
                / rounds;
        double stddevPct = Math.sqrt(variance) / mean * 100.0;
        return new Result(name, median, 1_000_000_000.0 / median, stddevPct);
    }

    private static long runChunk(java.util.function.Supplier<?> op) {
        final int chunk = 4;
        long acc = 0;
        for (int i = 0; i < chunk; i++) {
            Object result = op.get();
            assertNotNull(result);
            acc += System.identityHashCode(result);
        }
        sink += (int) acc;
        return chunk;
    }

    private static volatile int sink;

    // ---------------------------------------------------------------------
    // Mixfix grammar for the subset of KeY terms in the corpus.
    // ---------------------------------------------------------------------

    private static MixFixRuleCollection<Object, Token> createRules() {
        MixFixRuleCollection<Object, Token> c = new MixFixRuleCollection<>();
        c.addRule(new LiteralRule());
        c.addRule(new IdentifierRule());
        c.addRule(new ParenthesesRule());
        c.addRule(new IntegerFunctionApplicationRule());
        c.addRule(new BinderApplicationRule());
        c.addRule(new AnyFunctionApplicationRule());
        c.addRule(new QuantifierRule());
        c.addRule(new IfThenElseRule());
        c.addRule(new SubstitutionRule());
        c.addRule(new PrefixRule(JavaKeYLexer.NOT, 400));
        c.addRule(new PrefixRule(JavaKeYLexer.MINUS, 900));
        addInfix(c, JavaKeYLexer.STAR, 800);
        addInfix(c, JavaKeYLexer.SLASH, 800);
        addInfix(c, JavaKeYLexer.PERCENT, 800);
        addInfix(c, JavaKeYLexer.PLUS, 700);
        addInfix(c, JavaKeYLexer.MINUS, 700);
        addInfix(c, JavaKeYLexer.LESS, 600);
        addInfix(c, JavaKeYLexer.LESSEQUAL, 600);
        addInfix(c, JavaKeYLexer.GREATER, 600);
        addInfix(c, JavaKeYLexer.GREATEREQUAL, 600);
        // The lexer splits ">=" into GREATER_CONTD + EQUALS.
        c.addRule(new GreaterEqualRule(600));
        addInfix(c, JavaKeYLexer.EQUALS, 500);
        addInfix(c, JavaKeYLexer.NOT_EQUALS, 500);
        addInfix(c, JavaKeYLexer.AND, 400);
        addInfix(c, JavaKeYLexer.OR, 300);
        addInfix(c, JavaKeYLexer.IMP, 200);
        addInfix(c, JavaKeYLexer.EQV, 100);
        return c;
    }

    private static void addInfix(MixFixRuleCollection<Object, Token> c, int tokenType,
            int binding) {
        c.addRule(new InfixRule(tokenType, binding));
    }

    private static Matcher<Token> type(int tokenType) {
        return t -> t.getType() == tokenType;
    }

    private static Matcher<Token> binderNameMatcher() {
        return t -> t.getType() == JavaKeYLexer.IDENT
                && (t.getText().equals("bsum") || t.getText().equals("bprod"));
    }

    private static class LiteralRule implements MixFixRule<Object, Token> {
        @Override
        public boolean isLeftRecursive() {
            return false;
        }

        @Override
        public ADTList<ParseContext<Object, Token>> parse(ParseContext<Object, Token> context,
                int minBinding) {
            int type = context.getCurrentToken().getType();
            if (type == JavaKeYLexer.INT_LITERAL || type == JavaKeYLexer.TRUE
                    || type == JavaKeYLexer.FALSE) {
                return ADTList.singleton(context.consumeToken().setResult(Boolean.TRUE));
            }
            return ADTList.nil();
        }
    }

    private static class IdentifierRule implements MixFixRule<Object, Token> {
        @Override
        public boolean isLeftRecursive() {
            return false;
        }

        @Override
        public ADTList<ParseContext<Object, Token>> parse(ParseContext<Object, Token> context,
                int minBinding) {
            if (context.getCurrentToken().getType() == JavaKeYLexer.IDENT) {
                return ADTList.singleton(context.consumeToken().setResult(Boolean.TRUE));
            }
            return ADTList.nil();
        }
    }

    private static class ParenthesesRule extends SequenceRule<Object, Token> {
        ParenthesesRule() {
            super(new Matcher[] { type(JavaKeYLexer.LPAREN), null,
                type(JavaKeYLexer.RPAREN) }, 0, 0);
        }

        @Override
        protected Object makeResult(@NonNull ADTList<Object> results) {
            return Boolean.TRUE;
        }
    }

    private static class IntegerFunctionApplicationRule extends SequenceRule<Object, Token> {
        IntegerFunctionApplicationRule() {
            super(new Matcher[] { type(JavaKeYLexer.INT_LITERAL),
                type(JavaKeYLexer.LPAREN), null, type(JavaKeYLexer.RPAREN) }, 0, 0);
        }

        @Override
        protected Object makeResult(@NonNull ADTList<Object> results) {
            return Boolean.TRUE;
        }
    }

    private static class BinderApplicationRule extends SequenceRule<Object, Token> {
        BinderApplicationRule() {
            super(new Matcher[] {
                binderNameMatcher(),
                type(JavaKeYLexer.LBRACE), type(JavaKeYLexer.IDENT),
                type(JavaKeYLexer.SEMI), type(JavaKeYLexer.RBRACE),
                type(JavaKeYLexer.LPAREN), null, type(JavaKeYLexer.COMMA), null,
                type(JavaKeYLexer.COMMA), null, type(JavaKeYLexer.RPAREN) }, 0, 0);
        }

        @Override
        protected Object makeResult(@NonNull ADTList<Object> results) {
            return Boolean.TRUE;
        }
    }

    private static class AnyFunctionApplicationRule implements MixFixRule<Object, Token> {
        @Override
        public boolean isLeftRecursive() {
            return false;
        }

        @Override
        public ADTList<ParseContext<Object, Token>> parse(ParseContext<Object, Token> context,
                int minBinding) {
            if (context.getCurrentToken().getType() != JavaKeYLexer.IDENT) {
                return ADTList.nil();
            }
            ParseContext<Object, Token> afterName = context.consumeToken();
            if (afterName.hasFinished()
                    || afterName.getCurrentToken().getType() != JavaKeYLexer.LPAREN) {
                return ADTList.nil();
            }
            return parseArguments(afterName.consumeToken());
        }

        private ADTList<ParseContext<Object, Token>> parseArguments(
                ParseContext<Object, Token> context) {
            if (context.hasFinished()) {
                return ADTList.nil();
            }
            if (context.getCurrentToken().getType() == JavaKeYLexer.RPAREN) {
                return ADTList.singleton(context.consumeToken().setResult(Boolean.TRUE));
            }
            ADTList<ParseContext<Object, Token>> result = ADTList.nil();
            for (ParseContext<Object, Token> arg : context.parseExpression(0)) {
                if (arg.hasFinished()) {
                    continue;
                }
                int next = arg.getCurrentToken().getType();
                if (next == JavaKeYLexer.RPAREN) {
                    result = result.cons(
                        arg.consumeToken().setResult(Boolean.TRUE));
                } else if (next == JavaKeYLexer.COMMA) {
                    ParseContext<Object, Token> afterComma = arg.consumeToken();
                    ADTList<ParseContext<Object, Token>> rest = parseArguments(afterComma);
                    for (ParseContext<Object, Token> r : rest) {
                        result = result.cons(r);
                    }
                }
            }
            return result;
        }
    }

    private static class IfThenElseRule extends SequenceRule<Object, Token> {
        IfThenElseRule() {
            super(new Matcher[] {
                type(JavaKeYLexer.IF), type(JavaKeYLexer.LPAREN), null,
                type(JavaKeYLexer.RPAREN), type(JavaKeYLexer.THEN),
                type(JavaKeYLexer.LPAREN), null, type(JavaKeYLexer.RPAREN),
                type(JavaKeYLexer.ELSE), type(JavaKeYLexer.LPAREN), null,
                type(JavaKeYLexer.RPAREN) }, 0, 0);
        }

        @Override
        protected Object makeResult(@NonNull ADTList<Object> results) {
            return Boolean.TRUE;
        }
    }

    private static class PrefixRule extends SequenceRule<Object, Token> {
        PrefixRule(int tokenType, int rightBinding) {
            super(new Matcher[] { type(tokenType), null }, 0, rightBinding);
        }

        @Override
        protected Object makeResult(@NonNull ADTList<Object> results) {
            return Boolean.TRUE;
        }
    }

    private static class InfixRule extends SequenceRule<Object, Token> {
        InfixRule(int tokenType, int binding) {
            super(new Matcher[] { null, type(tokenType), null }, binding, binding);
        }

        @Override
        protected Object makeResult(@NonNull ADTList<Object> results) {
            return Boolean.TRUE;
        }
    }

    private static class GreaterEqualRule extends SequenceRule<Object, Token> {
        GreaterEqualRule(int binding) {
            super(new Matcher[] { null, type(JavaKeYLexer.GREATER_CONTD),
                type(JavaKeYLexer.EQUALS), null }, binding, binding);
        }

        @Override
        protected Object makeResult(@NonNull ADTList<Object> results) {
            return Boolean.TRUE;
        }
    }

    private static class SubstitutionRule extends SequenceRule<Object, Token> {
        SubstitutionRule() {
            super(new Matcher[] {
                type(JavaKeYLexer.LBRACE), type(JavaKeYLexer.SUBST),
                type(JavaKeYLexer.IDENT), type(JavaKeYLexer.SEMI), null,
                type(JavaKeYLexer.RBRACE), null }, 0, 400);
        }

        @Override
        protected Object makeResult(@NonNull ADTList<Object> results) {
            return Boolean.TRUE;
        }
    }

    private static class QuantifierRule implements MixFixRule<Object, Token> {
        @Override
        public boolean isLeftRecursive() {
            return false;
        }

        @Override
        public ADTList<ParseContext<Object, Token>> parse(ParseContext<Object, Token> context,
                int minBinding) {
            int type = context.getCurrentToken().getType();
            if (type != JavaKeYLexer.FORALL && type != JavaKeYLexer.EXISTS) {
                return ADTList.nil();
            }
            ParseContext<Object, Token> ctx = context.consumeToken();
            // consume bound variable declarations up to ';'
            boolean sawSemi = false;
            while (!ctx.hasFinished()) {
                int t = ctx.getCurrentToken().getType();
                if (t == JavaKeYLexer.SEMI) {
                    sawSemi = true;
                    ctx = ctx.consumeToken();
                    break;
                }
                if (t == JavaKeYLexer.IDENT || t == JavaKeYLexer.COMMA) {
                    ctx = ctx.consumeToken();
                } else {
                    return ADTList.nil();
                }
            }
            if (!sawSemi || ctx.hasFinished()) {
                return ADTList.nil();
            }
            ADTList<ParseContext<Object, Token>> bodies = ctx.parseExpression(401);
            int maxPos = -1;
            for (ParseContext<Object, Token> body : bodies) {
                maxPos = Math.max(maxPos, body.getCurrentPosition());
            }
            ADTList<ParseContext<Object, Token>> result = ADTList.nil();
            for (ParseContext<Object, Token> body : bodies) {
                if (body.getCurrentPosition() == maxPos) {
                    result = result.cons(body.setResult(Boolean.TRUE));
                }
            }
            return result;
        }
    }
}
