/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.nparser;

import java.io.IOException;
import java.io.InputStream;
import java.net.URL;
import java.nio.charset.StandardCharsets;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.Locale;
import java.util.function.Supplier;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.equality.RenamingTermProperty;
import de.uka.ilkd.key.proof.init.JavaProfile;
import de.uka.ilkd.key.util.parsing.BuildingException;

import org.antlr.v4.runtime.CharStreams;
import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Microbenchmark comparing the mixfix-based KeyIO expression path against the ANTLR-based
 * reference path.
 */
class MixfixPerformanceBenchmark {
    private static final String DECLS = """
            \\functions {
               int myExp(int, int) \\syntax _/30 !! _/30;
               int myadd(int, int) \\syntax _/40 ++ _/40;
               int mySeqGet(Seq, int) \\syntax _/100 --> _ <--;
            }
            \\problem { true }
            """;
    private static final String MIXFIX_CUSTOM =
        "3 ++ 3 !! 4 ++ ( seqEmpty --> 3 <-- ) > 0";
    private static final String ANTLR_EQUIVALENT =
        "myExp(myadd(3, 3), myadd(4, mySeqGet(seqEmpty, 3))) > 0";

    private static volatile int sink;

    private record Result(String scenario, double nsPerOp, double opsPerSec, double stddevPct) {
        @Override
        public String toString() {
            return String.format(Locale.ROOT, "%-54s %12.1f ns/op  %10.2f ops/s  (sd %4.1f%%)",
                scenario, nsPerOp, opsPerSec, stddevPct);
        }
    }

    @Test
    void benchmark() throws Exception {
        Services services = new Services(new JavaProfile());
        services.activateJava(null);
        URL url = getClass().getResource("/de/uka/ilkd/key/proof/rules/ldt.key");
        KeyIO io = new KeyIO(services);
        io.load(url).parseFile().loadDeclarations().loadSndDegreeDeclarations();
        io.load(DECLS).parseFile().loadDeclarations().loadSndDegreeDeclarations();
        NamespaceBuilder nssb = new NamespaceBuilder(services.getNamespaces());
        nssb.addVariable("aa", "int").addVariable("bb", "int").addVariable("cc", "int")
                .addProgramVariable("int", "x");
        services.getTypeConverter().init();

        JTerm customMixfix = io.parseExpressionWithMixFix(MIXFIX_CUSTOM);
        JTerm customAntlr = io.parseExpressionWithAntlr(ANTLR_EQUIVALENT);
        assertNotNull(customMixfix);
        assertNotNull(customAntlr);
        assertTrue(RenamingTermProperty.RENAMING_TERM_PROPERTY.equalsModThisProperty(
            customAntlr, customMixfix));

        List<String> corpus = readExpressionCorpus(io);

        // Pre-warm the less frequent translation branches (quantifiers, modalities, ...) so the
        // corpus scenario does not measure JIT compilation of the mixfix path.
        long prewarmEnd = System.nanoTime() + 2_000_000_000L;
        while (System.nanoTime() < prewarmEnd) {
            for (String expr : corpus) {
                io.parseExpressionWithAntlr(expr);
                try {
                    io.parseExpressionWithMixFix(expr);
                } catch (Exception e) {
                    throw new RuntimeException(e);
                }
            }
        }

        List<Result> results = new ArrayList<>();

        results.add(measure("custom syntax: KeyIO ANTLR end-to-end",
            () -> io.parseExpressionWithAntlr(ANTLR_EQUIVALENT)));
        results.add(measure("custom syntax: KeyIO MixFix end-to-end",
            () -> mixfix(io, MIXFIX_CUSTOM)));
        results.add(measure("custom syntax: MixFix parse only (AST)",
            () -> parseMixFixAst(io, MIXFIX_CUSTOM)));
        results.add(measure("custom syntax: ANTLR raw parse tree",
            () -> ParsingFacade.parseExpression(CharStreams.fromString(ANTLR_EQUIVALENT))));

        for (int n : new int[] { 1, 5, 10, 20, 50 }) {
            String input = arithmeticChain(n);
            assertNotNull(io.parseExpressionWithAntlr(input));
            assertNotNull(io.parseExpressionWithMixFix(input));
            results.add(measure("chain n=" + n + ": KeyIO ANTLR end-to-end",
                () -> io.parseExpressionWithAntlr(input)));
            results.add(measure("chain n=" + n + ": KeyIO MixFix end-to-end",
                () -> mixfix(io, input)));
        }

        if (!corpus.isEmpty()) {
            String label = "exprs.txt corpus (" + corpus.size() + " terms)";
            Supplier<?> antlrCorpus = () -> {
                for (String expr : corpus) {
                    io.parseExpressionWithAntlr(expr);
                }
                return Boolean.TRUE;
            };
            Supplier<?> mixfixCorpus = () -> {
                for (String expr : corpus) {
                    try {
                        io.parseExpressionWithMixFix(expr);
                    } catch (Exception e) {
                        throw new RuntimeException(e);
                    }
                }
                return Boolean.TRUE;
            };
            PairResult pair = measurePair(label + ": KeyIO ANTLR end-to-end", antlrCorpus,
                label + ": KeyIO MixFix end-to-end", mixfixCorpus);
            results.add(pair.antlr());
            results.add(pair.mixfix());
        }

        System.out.println("=== KeyIO MIXFIX vs ANTLR BENCHMARK ===");
        results.forEach(System.out::println);
        System.out.println("sink=" + sink);
        if (Boolean.getBoolean("key.mixfix.bench.profile") && !corpus.isEmpty()) {
            System.out.println("=== PER-TERM PROFILE (exprs.txt) ===");
            int repeats = 200;
            List<String> lines = new ArrayList<>();
            for (String expr : corpus) {
                for (int w = 0; w < 5; w++) {
                    io.parseExpressionWithAntlr(expr);
                    try {
                        io.parseExpressionWithMixFix(expr);
                    } catch (Exception e) {
                        throw new RuntimeException(e);
                    }
                }
                long t0 = System.nanoTime();
                for (int r = 0; r < repeats; r++) {
                    io.parseExpressionWithAntlr(expr);
                }
                long t1 = System.nanoTime();
                for (int r = 0; r < repeats; r++) {
                    try {
                        io.parseExpressionWithMixFix(expr);
                    } catch (Exception e) {
                        throw new RuntimeException(e);
                    }
                }
                long t2 = System.nanoTime();
                lines.add(String.format(Locale.ROOT,
                    "PROFILE %10.0f ns ANTLR %10.0f ns MixFix  %s",
                    (double) (t1 - t0) / repeats, (double) (t2 - t1) / repeats,
                    expr.replace('\n', ' ')));
            }
            lines.forEach(System.out::println);
        }
        System.out.flush();
    }

    private static JTerm mixfix(KeyIO io, String expr) {
        try {
            return io.parseExpressionWithMixFix(expr);
        } catch (Exception e) {
            throw new RuntimeException(e);
        }
    }

    private static Object parseMixFixAst(KeyIO io, String expr) {
        List<org.antlr.v4.runtime.Token> tokens = ParsingFacade.lexTokens(
            CharStreams.fromString(expr));
        try {
            return io.getServices().mixFixResolver.parseExpression(tokens);
        } catch (Exception e) {
            throw new RuntimeException(e);
        }
    }

    private static List<String> readExpressionCorpus(KeyIO io) throws IOException {
        List<String> corpus = new ArrayList<>();
        try (InputStream in = MixfixPerformanceBenchmark.class
                .getResourceAsStream("/de/uka/ilkd/key/nparser/exprs.txt")) {
            if (in == null) {
                return corpus;
            }
            String content = new String(in.readAllBytes(), StandardCharsets.UTF_8);
            for (String line : content.split("\\R")) {
                if (line.isBlank() || line.startsWith("#")) {
                    continue;
                }
                String expr = line.split("\\^", -1)[0];
                try {
                    JTerm expected = io.parseExpressionWithAntlr(expr);
                    JTerm actual;
                    try {
                        actual = io.parseExpressionWithMixFix(expr);
                    } catch (Exception e) {
                        continue;
                    }
                    if (RenamingTermProperty.RENAMING_TERM_PROPERTY.equalsModThisProperty(expected,
                        actual)) {
                        corpus.add(expr);
                    }
                } catch (BuildingException e) {
                    // The corpus contains deliberately invalid expressions.
                }
            }
        }
        return corpus;
    }

    private static String arithmeticChain(int n) {
        StringBuilder sb = new StringBuilder();
        for (int i = 0; i < n; i++) {
            if (i > 0) {
                sb.append(" + ");
            }
            sb.append("3");
        }
        return sb.append(" > 0").toString();
    }

    private record PairResult(Result antlr, Result mixfix) {
    }

    private static PairResult measurePair(String antlrName, Supplier<?> antlrOp,
            String mixfixName, Supplier<?> mixfixOp) {
        final long warmupNs = 1_000_000_000L;
        final long roundNs = 400_000_000L;
        final int rounds = 7;
        warmup(antlrOp, warmupNs);
        warmup(mixfixOp, warmupNs);
        double[] antlrSamples = new double[rounds];
        double[] mixfixSamples = new double[rounds];
        for (int r = 0; r < rounds; r++) {
            if (r % 2 == 0) {
                antlrSamples[r] = measureRound(antlrOp, roundNs);
                mixfixSamples[r] = measureRound(mixfixOp, roundNs);
            } else {
                mixfixSamples[r] = measureRound(mixfixOp, roundNs);
                antlrSamples[r] = measureRound(antlrOp, roundNs);
            }
        }
        return new PairResult(toResult(antlrName, antlrSamples),
            toResult(mixfixName, mixfixSamples));
    }

    private static void warmup(Supplier<?> op, long warmupNs) {
        long end = System.nanoTime() + warmupNs;
        while (System.nanoTime() < end) {
            runChunk(op);
        }
    }

    private static double measureRound(Supplier<?> op, long roundNs) {
        long start = System.nanoTime();
        long deadline = start + roundNs;
        long count = 0;
        while (System.nanoTime() < deadline) {
            count += runChunk(op);
        }
        long elapsed = System.nanoTime() - start;
        return (double) elapsed / count;
    }

    private static Result toResult(String name, double[] samples) {
        double[] sorted = samples.clone();
        Arrays.sort(sorted);
        double median = sorted[sorted.length / 2];
        double mean = Arrays.stream(samples).average().orElseThrow();
        double variance = Arrays.stream(samples).map(v -> (v - mean) * (v - mean)).sum()
                / samples.length;
        double stddevPct = Math.sqrt(variance) / mean * 100.0;
        return new Result(name, median, 1_000_000_000.0 / median, stddevPct);
    }

    private static Result measure(String name, Supplier<?> op) {
        final long warmupNs = 2_000_000_000L;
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

    private static long runChunk(Supplier<?> op) {
        final int chunk = 16;
        long acc = 0;
        for (int i = 0; i < chunk; i++) {
            Object result = op.get();
            assertNotNull(result);
            acc += System.identityHashCode(result);
        }
        sink += (int) acc;
        return chunk;
    }

}
