/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.nparser;

import java.io.OutputStream;
import java.io.PrintStream;
import java.lang.reflect.Field;
import java.net.URL;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.Locale;
import java.util.function.Supplier;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.proof.init.JavaProfile;

import org.antlr.v4.runtime.CharStreams;
import org.antlr.v4.runtime.tree.ParseTree;
import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNotNull;

/**
 * Temporary microbenchmark comparing the mixfix path against the regular ANTLR-based parser.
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
    private static final String MIXFIX = "~ 3 ++ 3 !! 4 ++ ( seqEmpty --> 3 <-- ) ~ > 0";
    private static final String ANTLR = "myExp(myadd(3, 3), myadd(4, mySeqGet(seqEmpty, 3))) > 0";

    private static volatile int sink;

    private record Result(String scenario, double nsPerOp, double opsPerSec, double stddevPct) {
        @Override
        public String toString() {
            return String.format(Locale.ROOT, "%-46s %10.1f ns/op  %12.0f ops/s  (sd %4.1f%%)",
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
        services.getTypeConverter().init();

        disableDebugLog();
        JTerm mix = io.parseExpression(MIXFIX);
        JTerm antlr = io.parseExpression(ANTLR);
        assertNotNull(mix);
        assertNotNull(antlr);
        assertEquals(antlr, mix);

        List<Result> results = new ArrayList<>();
        PrintStream realOut = System.out;

        KeyAst.Term mixAst = ParsingFacade.parseExpression(CharStreams.fromString(MIXFIX));
        JavaKeYParser.MixfixContext mixCtx =
            findMixfix(ParsingFacade.getParseRuleContext(mixAst));
        assertNotNull(mixCtx);

        // Normal production-like behaviour: DebugLog.DEBUG = false.
        results.add(measure("example: mixfix end-to-end (debug off)",
            () -> io.parseExpression(MIXFIX)));
        results.add(measure("example: ANTLR end-to-end (debug off)",
            () -> io.parseExpression(ANTLR)));
        results.add(measure("example: ANTLR raw parse tree (ANTLR syntax)",
            () -> ParsingFacade.parseExpression(CharStreams.fromString(ANTLR))));
        results.add(measure("example: ANTLR raw parse tree (mixfix syntax)",
            () -> ParsingFacade.parseExpression(CharStreams.fromString(MIXFIX))));
        results.add(measure("example: MixFixResolver.resolve only (debug off)",
            () -> {
                try {
                    return services.mixFixResolver.resolve(mixCtx);
                } catch (Exception e) {
                    throw new RuntimeException(e);
                }
            }));

        for (int n : new int[] { 1, 5, 10, 20, 50 }) {
            String mixInput = mixfixChain(n);
            String antlrInput = antlrChain(n);
            // Parse once to validate both inputs before timing.
            assertNotNull(io.parseExpression(mixInput));
            assertNotNull(io.parseExpression(antlrInput));
            results.add(measure("chain n=" + n + ": mixfix (debug off)",
                () -> io.parseExpression(mixInput)));
            results.add(measure("chain n=" + n + ": ANTLR (debug off)",
                () -> io.parseExpression(antlrInput)));
        }

        // Branch state as submitted: DebugLog.DEBUG = true, but stdout discarded.
        enableDebugLog();
        System.setOut(new PrintStream(OutputStream.nullOutputStream()));
        try {
            results.add(measure("example: mixfix end-to-end (debug ON, stdout /dev/null)",
                () -> io.parseExpression(MIXFIX)));
        } finally {
            System.setOut(realOut);
        }

        realOut.println("=== MIXFIX vs ANTLR PARSER BENCHMARK ===");
        results.forEach(r -> realOut.println(r));
        realOut.println("sink=" + sink);
    }

    private static String mixfixChain(int n) {
        StringBuilder sb = new StringBuilder("~ ");
        for (int i = 0; i < n; i++) {
            if (i > 0) {
                sb.append(" ++ ");
            }
            sb.append("3");
        }
        return sb.append(" ~ > 0").toString();
    }

    private static String antlrChain(int n) {
        StringBuilder sb = new StringBuilder();
        for (int i = 0; i < n; i++) {
            if (i > 0) {
                sb.append(" + ");
            }
            sb.append("3");
        }
        return sb.append(" > 0").toString();
    }

    private static Result measure(String name, Supplier<?> op) {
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

    private static JavaKeYParser.MixfixContext findMixfix(ParseTree tree) {
        if (tree instanceof JavaKeYParser.MixfixContext ctx) {
            return ctx;
        }
        for (int i = 0; i < tree.getChildCount(); i++) {
            JavaKeYParser.MixfixContext found = findMixfix(tree.getChild(i));
            if (found != null) {
                return found;
            }
        }
        return null;
    }

    private static void disableDebugLog() throws Exception {
        setDebugLog(false);
    }

    private static void enableDebugLog() throws Exception {
        setDebugLog(true);
    }

    private static void setDebugLog(boolean value) throws Exception {
        Class<?> clazz = Class.forName("edu.kit.kastel.formal.mixfix.DebugLog");
        Field debug = clazz.getDeclaredField("DEBUG");
        debug.setAccessible(true);
        debug.setBoolean(null, value);
    }
}
