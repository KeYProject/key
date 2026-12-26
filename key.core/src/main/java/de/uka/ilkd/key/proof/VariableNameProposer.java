/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof;

import java.util.Objects;
import java.util.regex.Matcher;
import java.util.regex.Pattern;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.ProgramElement;
import de.uka.ilkd.key.java.ast.StatementBlock;
import de.uka.ilkd.key.java.visitor.LabelCollector;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.NamespaceSet;
import de.uka.ilkd.key.logic.ProgramElementName;
import de.uka.ilkd.key.logic.TermServices;
import de.uka.ilkd.key.logic.op.ProgramSV;
import de.uka.ilkd.key.logic.op.SkolemTermSV;
import de.uka.ilkd.key.logic.op.VariableSV;
import de.uka.ilkd.key.logic.sort.ProgramSVSort;
import de.uka.ilkd.key.rule.TacletApp;

import org.key_project.logic.Name;
import org.key_project.logic.op.sv.SchemaVariable;
import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * Proposes names for variables (except program variables).
 */
@NullMarked
public class VariableNameProposer implements InstantiationProposer {

    /**
     * An instance of VariableNameProposer.
     */
    public static final VariableNameProposer DEFAULT = new VariableNameProposer();

    private static final String SKOLEMTERM_VARIABLE_NAME_POSTFIX = "_";
    private static final String LABEL_NAME_PREFIX = "_label";

    // private static final String SKOLEMTERMVARCOUNTER_PREFIX = "DepVarCnt";


    /**
     * Returns an instantiation proposal for the schema variable var. Currently supports names for
     * skolemterm SVs, variable SVs, and labels.
     */
    @Override
    public @Nullable String getProposal(TacletApp app, SchemaVariable var, Services services,
            Node undoAnchor, @Nullable ImmutableList<String> previousProposals) {
        if (var instanceof SkolemTermSV) {
            return getNameProposalForSkolemTermVariable(app, var, services, undoAnchor,
                previousProposals);
        } else if (var instanceof VariableSV) {
            return getNameProposalForVariableSV(app, var, services, previousProposals);
        } else if (var instanceof ProgramSV psv && psv.sort() == ProgramSVSort.LABEL) {
            return getNameProposalForLabel(app, var, services, undoAnchor, previousProposals);
        } else {
            return null;
        }
    }


    /**
     * Warning: this method is buggy. It causes problems with proof reloading. Use the method
     * TermBuilder.newName instead.
     */
    public Name getNewName(Services services, Name baseName) {
        NamespaceSet namespaces = services.getNamespaces();

        Name name = services.getNameRecorder().getProposal();
        if (name == null || namespaces.lookup(name) != null) {
            // Search from 0 against the passed namespaces. Callers on the proving path hand in
            // the goal-local overlay, so the result is a pure function of the branch state:
            // deterministic under any worker scheduling and free of cross-branch leakage
            // (sibling branches deliberately reuse the same names, see #3851/#3848). This holds
            // for the multi-core prover too: goals are owned by one worker at a time, the shared
            // namespace base is immutable during an MT run and fresh symbols are registered
            // branch-locally, so no cross-worker race on this search exists.
            int i = 0;
            do {
                name = new Name(baseName + "_" + i++);
            } while (namespaces.lookup(name) != null);
        }

        return name;
    }

    /**
     * Generates a proposal for the instantiation of the given term schema variable, which is
     * declared as skolem term SV.
     */
    private String getNameProposalForSkolemTermVariable(TacletApp p_app, SchemaVariable p_var,
            Services services, Node undoAnchor,
            @Nullable ImmutableList<String> previousProposals) {
        return getNameProposalForSkolemTermVariable(
            createBaseNameProposalBasedOnCorrespondence(p_app, p_var, services), services,
            undoAnchor, previousProposals);
    }


    /**
     * Find a name for the variable <code>p_var</code>, based on the result of
     * <code>Taclet.getNameCorrespondent</code>
     */
    protected static String createBaseNameProposalBasedOnCorrespondence(TacletApp p_app,
            SchemaVariable p_var, Services services) {
        final String result;
        final @Nullable SchemaVariable v = p_app.taclet().getNameCorrespondent(p_var, services);
        if (v != null && p_app.instantiations().isInstantiated(v)) {

            final Object inst = p_app.instantiations().getInstantiation(v);

            if (inst instanceof JTerm) {
                result = ((JTerm) inst).op().name().toString();
            } else {
                result = String.valueOf(inst);
            }
        } else {
            // ... otherwise use the name of the SkolemTermSV
            result = String.valueOf(p_var.name());
        }

        // remove characters that should better not turn up in identifiers
        // more or less a HACK
        final Pattern pattern = Pattern.compile("[^_a-zA-Z0-9]");
        final Matcher matcher = pattern.matcher(result);

        final Pattern doubledUnderScores = Pattern.compile("__");

        return doubledUnderScores.matcher(matcher.replaceAll("_")).replaceAll("");
    }


    private String getNameProposalForSkolemTermVariable(String name, Services services,
            Node undoAnchor, @Nullable ImmutableList<String> previousProposals) {

        Objects.requireNonNull(previousProposals,
            "skolem name proposals need the previous proposals of this application");
        final NamespaceSet nss = services.getNamespaces();
        Name l_name;
        final String basename = name + SKOLEMTERM_VARIABLE_NAME_POSTFIX;
        // Branch-state-derived: automode instantiates against the goal-local namespace overlay,
        // so the smallest free index is a pure function of the branch -- identical no matter
        // which worker (or how many) runs the goal, and never influenced by sibling branches.
        // (Previously the multi-core prover minted here via a per-worker allocator, which made
        // names scheduling-dependent -- the last source of MT proof-shape wobble, #3851.)
        int cnt = 0;
        do {
            name = basename + cnt;
            l_name = new Name(name);
            cnt++;
        } while (nss.lookup(l_name) != null || previousProposals.contains(name));

        return name;
    }


    /// The {@code undoAnchor} is not used by this proposal; all callers pass {@code null}.
    public String getNameProposal(String basename, Services services, @Nullable Node undoAnchor) {
        final NamespaceSet nss = services.getNamespaces();
        final String base = basename.length() > 0 ? basename : "gen";
        // Pick the smallest free index against the current namespace rather than drawing from a
        // proof-global counter: the proposed name is then a function of the goal's namespace
        // occupancy alone, so it is reproducible across prune-and-redo and reload (#3851). The bare
        // base name is tried first, then base0, base1, ... (This feeds ObtainCommand, whose Skolem
        // constant enters the proof, so the name has to be reproducible.)
        String name = base;
        for (int i = 0; nss.lookup(new Name(name)) != null; i++) {
            name = base + i;
        }
        return name;
    }


    /**
     * Generates a proposal for the instantiation of the given schema variable, which is a variable
     * SV.
     *
     * The returned name is not necessarily globally unique, but that is not necessary for bound
     * variables.
     */
    private String getNameProposalForVariableSV(TacletApp app, SchemaVariable var,
            TermServices services, @Nullable ImmutableList<String> previousProposals) {

        String baseName = var.name().toString();
        if (previousProposals == null || !previousProposals.contains(baseName)) {
            return baseName;
        }

        for (int i = 1; i < Integer.MAX_VALUE; i++) {
            String name = baseName + "_" + i;
            if (!previousProposals.contains(name)) {
                return name;
            }
        }

        throw new Error("name proposer for " + baseName + " has run into infinite loop");

    }


    /**
     * Generates a proposal for the instantiation of the given schema variable, which is of sort
     * label.
     *
     * @param previousProposals
     */
    private String getNameProposalForLabel(TacletApp app, SchemaVariable var, Services services,
            Node undoAnchor, @Nullable ImmutableList<String> previousProposals) {

        Objects.requireNonNull(previousProposals,
            "label name proposals need the previous proposals of this application");
        var contextInstantiation =
            app.matchConditions().getInstantiations().getContextInstantiation();
        ProgramElement contextProgram =
            app.matchConditions().getInstantiations().getContextInstantiation().program();

        if (contextProgram == null) {
            contextProgram = new StatementBlock();
        }

        final LabelCollector lc = new LabelCollector(contextProgram, services);

        lc.start();
        // Smallest free index among the labels of the context program (and this application's
        // previous proposals): a pure function of the matched program, replacing the
        // proof-global counter whose value depended on unrelated earlier label mints (#3851).
        String proposal;
        int cnt = 0;
        do {
            proposal = LABEL_NAME_PREFIX + cnt;
            cnt++;
        } while (lc.contains(new ProgramElementName(proposal))
                || previousProposals.contains(proposal));

        return proposal;
    }
}
