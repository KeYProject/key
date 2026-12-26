/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.scripts;

import java.util.HashSet;
import java.util.Objects;
import java.util.Set;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.proof.RuleAppIndex;
import de.uka.ilkd.key.rule.NoPosTacletApp;
import de.uka.ilkd.key.scripts.meta.Argument;
import de.uka.ilkd.key.scripts.meta.Documentation;

import org.key_project.logic.Term;
import org.key_project.logic.op.sv.SchemaVariable;
import org.key_project.prover.proof.rulefilter.TacletFilter;
import org.key_project.prover.rules.Taclet;
import org.key_project.prover.sequent.Sequent;
import org.key_project.util.collection.ImmutableList;

import org.checkerframework.checker.nullness.qual.MonotonicNonNull;

/**
 * Proof script command to insert formulas hidden earlier in the proof.
 *
 * Usage:
 *
 * <pre>
 *     unhide "f1, f2 ==> f3, f4"
 * </pre>
 *
 * All formulas in the parameter sequent are re-added to the sequent.
 *
 * @author Mattias Ulbrich
 */
public class UnhideCommand extends AbstractCommand {

    public static final String INSERT_HIDDEN_PATTERN = "insert_hidden_taclet_[0-9]+";

    private static final TacletFilter FILTER = new TacletFilter() {
        @Override
        protected boolean filter(Taclet taclet) {
            return taclet.name().toString().matches(INSERT_HIDDEN_PATTERN);
        }
    };

    public UnhideCommand() {
        super(Parameters.class);
    }

    @Override
    public void execute(ScriptCommandAst arguments) throws ScriptException, InterruptedException {
        var args = state().getValueInjector().inject(new Parameters(), arguments);
        Goal goal = state().getFirstOpenAutomaticGoal();
        Services services = Objects.requireNonNull(service, "proof services are not set");
        Sequent sequent = Objects.requireNonNull(args.sequent, "sequent must be given");

        Set<Term> antes = new HashSet<>();
        sequent.antecedent().forEach(sf -> antes.add(sf.formula()));

        Set<Term> succs = new HashSet<>();
        sequent.succedent().forEach(sf -> succs.add(sf.formula()));

        RuleAppIndex index = goal.ruleAppIndex();
        ImmutableList<NoPosTacletApp> apps = index.getNoFindTaclet(FILTER, services);

        for (NoPosTacletApp app : apps) {
            SchemaVariable b = app.instantiations().svIterator().next();
            Object bInst = app.instantiations().getInstantiation(b);
            boolean succApp = app.taclet().goalTemplates().head().sequent().antecedent().isEmpty();
            if (bInst == null) {
                continue;
            }
            if (succApp) {
                if (succs.contains(bInst)) {
                    goal.apply(app);
                }
            } else {
                if (antes.contains(bInst)) {
                    goal.apply(app);
                }
            }
        }
    }

    @Override
    public String getName() {
        return "unhide";
    }

    @Documentation(category = "Control",
        value = """
                The unhide command re-inserts formulas that have been hidden earlier in the proof using the hide command.
                It takes a sequent as parameter and re-inserts all formulas in this sequent that have been hidden earlier.
                """)
    public static class Parameters {
        @Documentation("The sequent containing the formulas to be re-inserted. Placeholders are allowed.")
        @Argument
        public @MonotonicNonNull Sequent sequent;
    }

}
