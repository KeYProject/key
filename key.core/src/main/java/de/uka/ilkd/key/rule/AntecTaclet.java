/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule;

import java.util.Objects;

import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.rule.executor.javadl.AntecTacletExecutor;

import org.key_project.logic.ChoiceExpr;
import org.key_project.logic.Name;
import org.key_project.logic.op.sv.SchemaVariable;
import org.key_project.prover.rules.*;
import org.key_project.prover.rules.TacletPrefix;
import org.key_project.prover.rules.tacletbuilder.TacletGoalTemplate;
import org.key_project.prover.sequent.Sequent;
import org.key_project.util.collection.ImmutableList;
import org.key_project.util.collection.ImmutableMap;
import org.key_project.util.collection.ImmutableSet;

import org.checkerframework.checker.nullness.qual.EnsuresNonNull;
import org.jspecify.annotations.NullMarked;


/**
 * An AntecTaclet represents a taclet whose find part has to match a top level formula in the
 * antecedent of the sequent.
 */
@SuppressWarnings({ "override.receiver.invalid", "rawtypes", "unchecked" }) // inherits the
                                                                            // deliberately raw
                                                                            // getExecutor(), see
// Taclet
@NullMarked
public class AntecTaclet extends FindTaclet {
    /**
     * creates a Schematic Theory Specific Rule (Taclet) with the given parameters.
     *
     * @param name the name of the Taclet
     * @param applPart contains the application part of an Taclet that is the if-sequent, the
     *        variable conditions
     * @param goalTemplates a list of goal descriptions.
     * @param heuristics a list of heuristics for the Taclet
     * @param attrs attributes for the Taclet; these are boolean values indicating a non-interactive
     *        or recursive use of the Taclet.
     * @param find the find sequent of the Taclet
     * @param prefixMap a ImmutableMap that contains the prefix for each
     *        SchemaVariable in the Taclet
     */
    public AntecTaclet(Name name, TacletApplPart applPart,
            ImmutableList<TacletGoalTemplate> goalTemplates, ImmutableList<RuleSet> heuristics,
            TacletAttributes attrs, Sequent find,
            ImmutableMap<SchemaVariable, TacletPrefix> prefixMap,
            ChoiceExpr choices,
            ImmutableSet<TacletAnnotation> tacletAnnotations) {
        super(name, applPart, goalTemplates, heuristics, attrs, find, prefixMap, choices,
            tacletAnnotations);
    }

    @Override
    public JTerm find() {
        return (JTerm) ((Sequent) Objects.requireNonNull(find, "antec taclet has no find part"))
                .antecedent().getFirst().formula();
    }

    /** toString for the find part */
    @Override
    protected StringBuffer toStringFind(StringBuffer sb) {
        return sb.append("\\find(").append(find().toString()).append("==>)\n");
    }


    @Override
    @EnsuresNonNull("executor")
    protected void createAndInitializeExecutor() {
        executor = new AntecTacletExecutor(this);
    }

    @Override
    public AntecTaclet setName(String s) {
        final TacletApplPart applPart =
            new TacletApplPart(assumesSequent(),
                Objects.requireNonNull(applicationRestriction(),
                    "antec taclets require an application restriction"),
                varsNew(), varsNotFreeIn(),
                varsNewDependingOn(), getVariableConditions());
        final TacletAttributes attrs = new TacletAttributes(displayName(), trigger);

        return new AntecTaclet(new Name(s), applPart, goalTemplates(), getRuleSets(), attrs,
            Objects.requireNonNull((Sequent) find, "antec taclet has no find part"), prefixMap,
            choices, tacletAnnotations);
    }
}
