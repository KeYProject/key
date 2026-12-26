/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package org.key_project.key.cli.replay;

import java.io.PrintStream;
import java.io.PrintWriter;
import java.io.StringWriter;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Collections;
import java.util.Deque;
import java.util.HashSet;
import java.util.List;
import java.util.Set;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.label.TermLabel;
import de.uka.ilkd.key.logic.op.JFunction;
import de.uka.ilkd.key.logic.op.JModality;
import de.uka.ilkd.key.pp.LogicPrinter;
import de.uka.ilkd.key.pp.NotationInfo;
import de.uka.ilkd.key.pp.PosTableLayouter;
import de.uka.ilkd.key.proof.Node;
import de.uka.ilkd.key.proof.NodeInfo;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.proof.io.AbstractProblemLoader;
import de.uka.ilkd.key.proof.io.ProofSaver;
import de.uka.ilkd.key.rule.TacletApp;

import org.key_project.key.cli.Log;
import org.key_project.key.cli.Verbosity;
import org.key_project.logic.Name;
import org.key_project.logic.Term;
import org.key_project.logic.op.QuantifiableVariable;
import org.key_project.logic.op.sv.SchemaVariable;
import org.key_project.logic.sort.AbstractSort;
import org.key_project.logic.sort.Sort;
import org.key_project.prover.rules.RuleApp;
import org.key_project.prover.rules.instantiation.InstantiationEntry;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.prover.sequent.Sequent;
import org.key_project.prover.sequent.SequentFormula;
import org.key_project.util.collection.ImmutableList;
import org.key_project.util.collection.ImmutableMapEntry;
import org.key_project.util.collection.ImmutableSet;

import org.jspecify.annotations.Nullable;

/**
 * Replays a saved KeY proof file and dumps its proof steps either as the historical diagnostic
 * JSON of interactive rule applications or as an executable KeY proof script.
 * <p>
 * The script format is the line-oriented KeY proof-script language understood by
 * {@code de.uka.ilkd.key.scripts.ProofScriptEngine} (for example through a problem's
 * {@code \proofscript} entry). Each selected proof step becomes a {@code rule "..."} command
 * carrying:
 * <ul>
 * <li>{@code matches: "<regex>"}: a whitespace-tolerant regular expression matching the printed
 * sequent formula the rule was applied to;</li>
 * <li>{@code on: "<term>"}: for non-top-level applications, the printed target subterm with free
 * bound variables and Java modalities generalized to {@code ?} holes so that the term remains
 * parseable outside the quantifier scope and Java block context;</li>
 * <li>{@code inst_<schema-variable>: (<term>)}: the interesting term instantiations recorded in
 * the proof (non-term instantiations such as new program-variable names are reported in a trailing
 * comment because the script language's {@code rule} command cannot express them).</li>
 * </ul>
 * Steps marked {@code (userinteraction)} in the proof are annotated with a trailing
 * {@code // userinteraction} comment. With {@code --steps interactive} only these steps are
 * emitted; the resulting script is a fragment of the full proof script because the omitted
 * automatic steps are still required to reach the interactive proof states.
 * <p>
 * Usage:
 *
 * <pre>
 * java -cp key-cli.jar org.key_project.key.cli.replay.ProofReplayDump \
 *     [--format json|script] [--steps all|interactive] [--output FILE] PROOF
 * </pre>
 *
 * The positional form {@code ProofReplayDump PROOF [OUTPUT-FILE]} is also accepted. Without
 * {@code --format} / {@code --steps}, an all-steps KeY proof script is emitted (to stdout unless
 * an output file is given). {@code --format json} keeps the legacy diagnostic JSON format, which
 * always lists the interactive steps. The exit codes match the previous standalone tool: 0 on
 * success, 1 on an unexpected failure, 2 if the file contains no proof, 3 if replay failed, and 4
 * if the result cannot be written.
 */
public final class ProofReplayDump {

    private ProofReplayDump() {
    }

    /** Output format of the dump. */
    public enum Format {
        /** Executable KeY proof script commands. */
        SCRIPT,
        /** Legacy diagnostic JSON of interactive rule applications. */
        JSON
    }

    /** Which proof steps to include in a script dump. */
    public enum StepFilter {
        /** Every rule application in depth-first proof order. */
        ALL,
        /** Only nodes marked as interactive rule applications. */
        INTERACTIVE
    }

    private static final String USAGE = String.join(System.lineSeparator(),
        "Usage: ProofReplayDump [--format json|script] [--steps all|interactive] "
            + "[--output FILE] PROOF [OUTPUT-FILE]",
        "  --format json|script   output format (default: script)",
        "  --steps all|interactive  script steps to emit (default: all)",
        "  --output FILE          write the result to FILE instead of stdout",
        "  --help                 show this help");

    static String jsonStr(@Nullable String s) {
        if (s == null) {
            return "null";
        }
        StringBuilder b = new StringBuilder("\"");
        for (int i = 0; i < s.length(); i++) {
            char c = s.charAt(i);
            switch (c) {
                case '"':
                    b.append("\\\"");
                    break;
                case '\\':
                    b.append("\\\\");
                    break;
                case '\b':
                    b.append("\\b");
                    break;
                case '\f':
                    b.append("\\f");
                    break;
                case '\n':
                    b.append("\\n");
                    break;
                case '\r':
                    b.append("\\r");
                    break;
                case '\t':
                    b.append("\\t");
                    break;
                default:
                    if (c < 0x20) {
                        b.append(String.format("\\u%04x", (int) c));
                    } else {
                        b.append(c);
                    }
            }
        }
        return b.append('"').toString();
    }

    static @Nullable String trimTrailingNewlines(@Nullable String s) {
        return s == null ? null : s.trim();
    }

    private static final class Found {
        @Nullable
        Integer formulaNumber;
        boolean inAntec;
        boolean exactParentMatch;
    }

    static Found findInSequent(Sequent seq, Term formula, @Nullable Boolean hintAntec) {
        Found f = new Found();
        f.inAntec = hintAntec != null ? hintAntec : true;
        int antecSize = seq.antecedent().size();
        // Search the hinted side first.
        if (hintAntec == null || hintAntec) {
            int i = 0;
            for (SequentFormula sf : seq.antecedent()) {
                if (sf.formula().equals(formula)) {
                    f.formulaNumber = i + 1;
                    f.inAntec = true;
                    f.exactParentMatch = true;
                    return f;
                }
                i++;
            }
        }
        if (hintAntec == null || !hintAntec) {
            int i = 0;
            for (SequentFormula sf : seq.succedent()) {
                if (sf.formula().equals(formula)) {
                    f.formulaNumber = antecSize + i + 1;
                    f.inAntec = false;
                    f.exactParentMatch = true;
                    return f;
                }
                i++;
            }
        }
        // Fallback: search the other side (in case of a hint mismatch).
        if (hintAntec != null && hintAntec) {
            int i = 0;
            for (SequentFormula sf : seq.succedent()) {
                if (sf.formula().equals(formula)) {
                    f.formulaNumber = antecSize + i + 1;
                    f.inAntec = false;
                    f.exactParentMatch = true;
                    return f;
                }
                i++;
            }
        } else {
            int i = 0;
            for (SequentFormula sf : seq.antecedent()) {
                if (sf.formula().equals(formula)) {
                    f.formulaNumber = i + 1;
                    f.inAntec = true;
                    f.exactParentMatch = true;
                    return f;
                }
                i++;
            }
        }
        return f;
    }

    /**
     * Dumps all interactive rule applications of the proof as JSON (legacy diagnostic format).
     *
     * @param proof the loaded and replayed proof
     * @return the JSON document
     */
    public static String dump(Proof proof) {
        Services services = proof.getServices();
        StringBuilder b = new StringBuilder();
        List<String> stepJsons = new ArrayList<>();
        Deque<Node> stack = new ArrayDeque<>();
        // Depth-first pre-order over the proof tree, preserving child order.
        // Include the root as well in case it carries an applied rule app.
        stack.push(proof.root());
        int interactive = 0;
        int totalNodes = 0;
        while (!stack.isEmpty()) {
            Node n = stack.pop();
            totalNodes++;
            RuleApp app = n.getAppliedRuleApp();
            NodeInfo info = n.getNodeInfo();
            boolean isUi = info != null && info.getInteractiveRuleApplication() && app != null;
            if (isUi) {
                interactive++;
                String ruleName = app.rule() == null ? "" : app.rule().name().toString();
                PosInOccurrence pio = null;
                try {
                    pio = app.posInOccurrence();
                } catch (Throwable ignored) {
                    // Some rule apps have no usable position; emit the step without target info.
                }
                StringBuilder sb = new StringBuilder();
                sb.append('{');
                sb.append("\"index\":").append(interactive);
                sb.append(",\"node_serial\":").append(n.serialNr());
                Node parent = n.parent();
                sb.append(",\"parent_serial\":")
                        .append(parent == null ? "null" : parent.serialNr());
                sb.append(",\"rule\":").append(jsonStr(ruleName));
                sb.append(",\"rule_display\":")
                        .append(jsonStr(app.rule() == null ? null : app.rule().displayName()));
                sb.append(",\"app_class\":").append(jsonStr(app.getClass().getSimpleName()));

                String printedFormula = null;
                String printedTerm = null;
                String polarity = null;
                Integer formulaNumber = null;
                Boolean exactMatch = null;
                String internalPos = null;
                Boolean pioAntec = null;
                if (pio != null) {
                    SequentFormula sf = pio.sequentFormula();
                    Term formula = sf == null ? null : sf.formula();
                    Term sub = null;
                    try {
                        sub = pio.subTerm();
                    } catch (Throwable t) {
                        // Fall through with null subterm.
                    }
                    pioAntec = pio.isInAntec();
                    internalPos = pio.posInTerm() == null ? null : pio.posInTerm().toString();
                    if (formula != null) {
                        printedFormula = trimTrailingNewlines(
                            LogicPrinter.quickPrintTerm((JTerm) formula, services));
                        // Node.sequent() is the pre-state sequent on which the node's
                        // appliedRuleApp is applied (the children carry the resulting
                        // sequents). Search this sequent to recover the exact 1-based formula
                        // number and polarity.
                        Sequent ownSeq = n.sequent();
                        if (ownSeq != null) {
                            Found f = findInSequent(ownSeq, formula, pioAntec);
                            formulaNumber = f.formulaNumber;
                            exactMatch = f.exactParentMatch;
                            polarity = f.inAntec ? "antecedent" : "succedent";
                            if (f.exactParentMatch) {
                                pioAntec = f.inAntec;
                            }
                        } else {
                            polarity = pioAntec ? "antecedent" : "succedent";
                        }
                    }
                    if (sub != null) {
                        printedTerm = trimTrailingNewlines(
                            LogicPrinter.quickPrintTerm((JTerm) sub, services));
                    }
                }
                sb.append(",\"formula_number\":")
                        .append(formulaNumber == null ? "null" : formulaNumber);
                sb.append(",\"formula_match_sequent\":")
                        .append(exactMatch == null ? "null" : exactMatch);
                sb.append(",\"in_antecedent\":")
                        .append(pioAntec == null ? "null" : pioAntec);
                sb.append(",\"polarity\":").append(jsonStr(polarity));
                sb.append(",\"pos_in_term_internal\":").append(jsonStr(internalPos));
                sb.append(",\"printed_formula\":").append(jsonStr(printedFormula));
                sb.append(",\"printed_term\":").append(jsonStr(printedTerm));
                sb.append('}');
                stepJsons.add(sb.toString());
            }
            for (int i = n.childrenCount() - 1; i >= 0; i--) {
                stack.push(n.child(i));
            }
        }
        b.append('{');
        b.append("\"ok\":true");
        b.append(",\"closed\":").append(proof.closed());
        b.append(",\"open_goals\":").append(proof.openGoals().size());
        b.append(",\"node_count\":").append(proof.root().countNodes());
        b.append(",\"traversed_nodes\":").append(totalNodes);
        b.append(",\"interactive\":").append(interactive);
        b.append(",\"steps\":[");
        for (int i = 0; i < stepJsons.size(); i++) {
            if (i > 0) {
                b.append(',');
            }
            b.append(stepJsons.get(i));
        }
        b.append("]}");
        return b.toString();
    }

    /**
     * Dumps the proof as executable KeY proof-script rules.
     *
     * @param proof the loaded and replayed proof
     * @param filter which steps to emit
     * @return the generated script (LF line endings, trailing newline)
     */
    public static String dumpScript(Proof proof, StepFilter filter) {
        ScriptGenerator generator = new ScriptGenerator(proof.getServices());
        Deque<Node> stack = new ArrayDeque<>();
        stack.push(proof.root());
        List<String> commands = new ArrayList<>();
        int emitted = 0;
        int totalSteps = 0;
        while (!stack.isEmpty()) {
            Node n = stack.pop();
            RuleApp app = n.getAppliedRuleApp();
            if (app != null) {
                totalSteps++;
                NodeInfo info = n.getNodeInfo();
                boolean interactive = info != null && info.getInteractiveRuleApplication();
                if (filter == StepFilter.ALL || interactive) {
                    emitted++;
                    commands.add(generator.command(n, app, interactive));
                }
            }
            for (int i = n.childrenCount() - 1; i >= 0; i--) {
                stack.push(n.child(i));
            }
        }
        StringBuilder out = new StringBuilder();
        out.append("// KeY proof script generated by ProofReplayDump (steps: ")
                .append(filter == StepFilter.ALL ? "all" : "interactive").append(")\n");
        out.append("// proof closed: ").append(proof.closed())
                .append(", open goals: ").append(proof.openGoals().size())
                .append(", steps emitted: ").append(emitted).append('/')
                .append(totalSteps).append('\n');
        for (String command : commands) {
            out.append(command).append('\n');
        }
        return out.toString();
    }

    /**
     * Generates KeY proof-script {@code rule} commands for individual proof nodes.
     */
    private static final class ScriptGenerator {
        private final Services services;
        private final JFunction holeFunction;
        private final JTerm holeTerm;

        ScriptGenerator(Services services) {
            this.services = services;
            this.holeFunction = new JFunction(new Name("?"), new NothingSort(services));
            this.holeTerm = services.getTermFactory().createTerm(holeFunction);
        }

        String command(Node node, RuleApp app, boolean interactive) {
            String ruleName = app.rule() == null ? "" : app.rule().name().toString();
            List<String> omittedInstantiations = new ArrayList<>();
            if ("cut".equals(ruleName) && app instanceof TacletApp cutApp) {
                String cutFormula = cutFormula(cutApp);
                if (cutFormula != null) {
                    StringBuilder cutLine = new StringBuilder("cut ")
                            .append(quoteRaw(cutFormula)).append(';');
                    appendComments(cutLine, interactive, omittedInstantiations);
                    return cutLine.toString();
                }
            }
            StringBuilder line = new StringBuilder("rule ").append(quoteRaw(ruleName));
            PosInOccurrence pio;
            try {
                pio = app.posInOccurrence();
            } catch (Throwable t) {
                pio = null;
            }
            if (pio != null) {
                SequentFormula sf = pio.sequentFormula();
                JTerm formula = sf == null ? null : (JTerm) sf.formula();
                if (formula != null) {
                    String printed = LogicPrinter.quickPrintTerm(formula, services)
                            .replace("\n", " ")
                            .replace(" +", " ");
                    line.append(" matches: ").append(quoteRaw(regexForPrinted(printed)));
                    JTerm sub = null;
                    try {
                        sub = (JTerm) pio.subTerm();
                    } catch (Throwable t) {
                        // No subterm position available; rely on the formula matcher.
                    }
                    if (sub != null && !sub.equals(formula)) {
                        String pattern = printPlain(transformToPattern(sub, new HashSet<>()));
                        line.append(" on: ").append(quoteRaw(pattern));
                    }
                }
            }
            if (app instanceof TacletApp ta) {
                List<String> insts = new ArrayList<>();
                for (ImmutableMapEntry<SchemaVariable, InstantiationEntry<?>> entry : ta
                        .instantiations().interesting()) {
                    Object value = entry.value().getInstantiation();
                    String name = entry.key().name().toString();
                    if (value instanceof JTerm jTerm) {
                        insts.add("inst_" + name + ": (" + printPlain(jTerm) + ")");
                    } else {
                        String printedValue = ProofSaver.printAnything(value, services, false);
                        omittedInstantiations.add(
                            name + "=" + normalizeWhitespace(String.valueOf(printedValue)));
                    }
                }
                Collections.sort(insts);
                Collections.sort(omittedInstantiations);
                for (String inst : insts) {
                    line.append(' ').append(inst);
                }
            }
            line.append(';');
            appendComments(line, interactive, omittedInstantiations);
            return line.toString();
        }

        private @Nullable String cutFormula(TacletApp app) {
            for (ImmutableMapEntry<SchemaVariable, InstantiationEntry<?>> entry : app
                    .instantiations().interesting()) {
                if ("cutFormula".equals(entry.key().name().toString())
                        && entry.value().getInstantiation() instanceof JTerm formula) {
                    return printPlain(formula);
                }
            }
            return null;
        }

        private static void appendComments(StringBuilder line, boolean interactive,
                List<String> omittedInstantiations) {
            List<String> comments = new ArrayList<>();
            if (interactive) {
                comments.add("userinteraction");
            }
            if (!omittedInstantiations.isEmpty()) {
                comments.add("omitted non-term instantiations: "
                    + String.join(", ", omittedInstantiations));
            }
            if (!comments.isEmpty()) {
                line.append(" // ").append(String.join("; ", comments));
            }
        }

        private JTerm transformToPattern(JTerm term, Set<QuantifiableVariable> bound) {
            if (term.op() instanceof QuantifiableVariable variable) {
                return bound.contains(variable) ? term : holeTerm;
            }
            if (term.op() instanceof JModality) {
                // Printed Java blocks (notably method-frame) are not parseable back from a
                // standalone script term; generalize the whole modality to a hole.
                return holeTerm;
            }
            if (term.arity() == 0) {
                return term;
            }
            List<JTerm> subs = new ArrayList<>(term.arity());
            for (int i = 0; i < term.arity(); i++) {
                Set<QuantifiableVariable> innerBound = new HashSet<>(bound);
                for (QuantifiableVariable variable : term.varsBoundHere(i)) {
                    innerBound.add(variable);
                }
                subs.add(transformToPattern(term.sub(i), innerBound));
            }
            return services.getTermFactory().createTerm(term.op(),
                ImmutableList.fromList(subs), term.boundVars(), ImmutableList.<TermLabel>nil());
        }

        String printPlain(JTerm term) {
            NotationInfo notation = new NotationInfo();
            notation.refresh(services, false, false, false);
            LogicPrinter printer = new LogicPrinter(notation, services, PosTableLayouter.pure()) {
                @Override
                protected ImmutableList<TermLabel> getVisibleTermLabels(JTerm t) {
                    return ImmutableList.nil();
                }
            };
            printer.layouter().beginC();
            printer.printTerm(term);
            printer.layouter().end();
            return normalizeWhitespace(printer.result());
        }

        /**
         * Builds a regular expression that matches the string {@code RuleCommand} sees after
         * {@code formatTermString}: the printed formula with newlines replaced by spaces and
         * literal {@code " +"} pairs replaced by a space.
         */
        private static String regexForPrinted(String printed) {
            String normalized = printed.trim();
            if (normalized.isEmpty()) {
                return "";
            }
            String[] tokens = normalized.split("\\s+");
            StringBuilder regex = new StringBuilder();
            for (int i = 0; i < tokens.length; i++) {
                if (i > 0) {
                    regex.append("\\s+");
                }
                for (int j = 0; j < tokens[i].length(); j++) {
                    char c = tokens[i].charAt(j);
                    if ("\\.[]{}()*+?^$|".indexOf(c) >= 0) {
                        regex.append('\\');
                    }
                    regex.append(c);
                }
            }
            return regex.toString();
        }

        private static String normalizeWhitespace(String text) {
            return text.trim().replaceAll("\\s+", " ");
        }

        private static String quoteRaw(String text) {
            return "\"" + text.replace("\"", "\\\"") + "\"";
        }
    }

    /**
     * Bottom sort used for {@code ?} placeholders, mirroring the sort installed by KeY's
     * {@code TermWithHoles} parser for proof-script terms.
     */
    private static final class NothingSort extends AbstractSort {
        private final Services services;

        NothingSort(Services services) {
            super(new Name("Nothing"), true);
            this.services = services;
        }

        @Override
        public ImmutableSet<Sort> extendsSorts() {
            return ImmutableSet.from(services.getNamespaces().sorts().allElements()).remove(this);
        }

        @Override
        public boolean extendsTrans(Sort s) {
            return true;
        }

        @Override
        public boolean containsGenericSort() {
            return false;
        }
    }

    /**
     * Runs the dump with command-line arguments and returns the process exit code.
     *
     * @param args command-line arguments
     * @param out stream for normal output
     * @param err stream for diagnostics
     * @return 0 on success, 1 on an unexpected failure, 2 if no proof was loaded, 3 on replay or
     *         input errors, 4 if the result cannot be written
     */
    public static int run(String[] args, PrintStream out, PrintStream err) {
        Log.configureLogging(Verbosity.ERROR);
        Format format = Format.SCRIPT;
        StepFilter filter = StepFilter.ALL;
        @Nullable
        String outputFile = null;
        @Nullable
        String proofFile = null;
        for (int i = 0; i < args.length; i++) {
            String arg = args[i];
            switch (arg) {
                case "--help", "-h" -> {
                    out.println(USAGE);
                    return 0;
                }
                case "--format" -> {
                    if (i + 1 >= args.length) {
                        err.println("missing value for --format");
                        err.println(USAGE);
                        return 3;
                    }
                    String value = args[++i];
                    if ("json".equalsIgnoreCase(value)) {
                        format = Format.JSON;
                    } else if ("script".equalsIgnoreCase(value)) {
                        format = Format.SCRIPT;
                    } else {
                        err.println("unknown format: " + value);
                        return 3;
                    }
                }
                case "--steps" -> {
                    if (i + 1 >= args.length) {
                        err.println("missing value for --steps");
                        err.println(USAGE);
                        return 3;
                    }
                    String value = args[++i];
                    if ("all".equalsIgnoreCase(value)) {
                        filter = StepFilter.ALL;
                    } else if ("interactive".equalsIgnoreCase(value)
                            || "userinteraction".equalsIgnoreCase(value)
                            || "ui".equalsIgnoreCase(value)) {
                        filter = StepFilter.INTERACTIVE;
                    } else {
                        err.println("unknown steps filter: " + value);
                        return 3;
                    }
                }
                case "--output", "-o" -> {
                    if (i + 1 >= args.length) {
                        err.println("missing value for --output");
                        err.println(USAGE);
                        return 3;
                    }
                    outputFile = args[++i];
                }
                default -> {
                    if (arg.startsWith("--format=")) {
                        String value = arg.substring("--format=".length());
                        if ("json".equalsIgnoreCase(value)) {
                            format = Format.JSON;
                        } else if ("script".equalsIgnoreCase(value)) {
                            format = Format.SCRIPT;
                        } else {
                            err.println("unknown format: " + value);
                            return 3;
                        }
                    } else if (arg.startsWith("--steps=")) {
                        String value = arg.substring("--steps=".length());
                        if ("all".equalsIgnoreCase(value)) {
                            filter = StepFilter.ALL;
                        } else if ("interactive".equalsIgnoreCase(value)
                                || "userinteraction".equalsIgnoreCase(value)
                                || "ui".equalsIgnoreCase(value)) {
                            filter = StepFilter.INTERACTIVE;
                        } else {
                            err.println("unknown steps filter: " + value);
                            return 3;
                        }
                    } else if (arg.startsWith("--output=")) {
                        outputFile = arg.substring("--output=".length());
                    } else if (arg.startsWith("-")) {
                        err.println("unknown option: " + arg);
                        err.println(USAGE);
                        return 3;
                    } else if (proofFile == null) {
                        proofFile = arg;
                    } else if (outputFile == null) {
                        outputFile = arg;
                    } else {
                        err.println("too many positional arguments");
                        err.println(USAGE);
                        return 3;
                    }
                }
            }
        }
        if (proofFile == null) {
            err.println("missing proof file");
            err.println(USAGE);
            return 3;
        }

        String result;
        int exit = 0;
        try {
            result = dumpProofFile(Paths.get(proofFile), format, filter);
            if (result == null) {
                // Replay/no-proof error JSON was already built as a normal result below.
                result = "{\"ok\":false,\"error\":\"no proof loaded\"}";
                exit = 2;
            }
        } catch (ReplayFailure failure) {
            result = failure.json();
            exit = 3;
        } catch (Throwable t) {
            StringWriter sw = new StringWriter();
            t.printStackTrace(new PrintWriter(sw));
            result = "{\"ok\":false,\"error\":" + jsonStr(t.toString())
                + ",\"stack\":" + jsonStr(sw.toString()) + "}";
            exit = 1;
        }
        try {
            if (outputFile != null) {
                Files.write(Paths.get(outputFile), result.getBytes(StandardCharsets.UTF_8));
            } else {
                out.print(result);
                if (!result.endsWith("\n")) {
                    out.println();
                }
            }
        } catch (Throwable t) {
            err.println("cannot write result: " + t);
            return 4;
        }
        return exit;
    }

    /**
     * Loads and dumps a proof file. Replay failures are represented by {@link ReplayFailure} so
     * callers can still write the diagnostic JSON payload.
     */
    private static @Nullable String dumpProofFile(Path proofFile, Format format, StepFilter filter)
            throws Exception {
        @Nullable
        Proof proof;
        AbstractProblemLoader.@Nullable ReplayResult replayResult;
        try (KeYEnvironment<?> environment = KeYEnvironment.load(proofFile)) {
            proof = environment.getLoadedProof();
            replayResult = environment.getReplayResult();
            if (proof == null) {
                return null;
            }
            List<Throwable> errors = replayResult == null ? null : replayResult.getErrorList();
            if (errors != null && !errors.isEmpty()) {
                StringBuilder errorText = new StringBuilder();
                for (Throwable t : errors) {
                    if (errorText.length() > 0) {
                        errorText.append("; ");
                    }
                    errorText.append(t.getClass().getName()).append(": ")
                            .append(String.valueOf(t.getMessage()));
                }
                String payload = format == Format.SCRIPT ? dumpScript(proof, filter) : dump(proof);
                throw new ReplayFailure(errorText.toString(),
                    format == Format.SCRIPT ? jsonStr(payload) : payload);
            }
            return format == Format.SCRIPT ? dumpScript(proof, filter) : dump(proof);
        }
    }

    /**
     * Internal signal that replaying the proof failed while the diagnostic payload is available.
     */
    private static final class ReplayFailure extends Exception {
        private final String partialPayloadJson;

        ReplayFailure(String message, String partialPayloadJson) {
            super(message);
            this.partialPayloadJson = partialPayloadJson;
        }

        String json() {
            return "{\"ok\":false,\"error\":" + jsonStr(getMessage())
                + ",\"partial\":" + partialPayloadJson + "}";
        }
    }

    public static void main(String[] args) {
        int code = run(args, System.out, System.err);
        if (code != 0) {
            System.exit(code);
        }
    }
}
