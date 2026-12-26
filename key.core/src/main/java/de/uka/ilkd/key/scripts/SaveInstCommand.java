/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.scripts;

import java.util.Map;

import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.pp.AbbrevMap;
import de.uka.ilkd.key.rule.TacletApp;
import de.uka.ilkd.key.scripts.meta.Documentation;

import org.key_project.logic.Name;
import org.key_project.logic.op.Function;
import org.key_project.logic.op.sv.SchemaVariable;
import org.key_project.prover.rules.RuleApp;

import org.jspecify.annotations.NonNull;

/**
 * Special "Let" usually to be applied immediately after a manual rule application. Saves the
 * instantiation of a {@link SchemaVariable} by the last {@link TacletApp} into an abbreviation for
 * later use. A nice use case is a manual loop invariant rule application, where the newly
 * introduced anonymizing Skolem constants can be saved for later interactive instantiations. As for
 * the {@link LetCommand}, it is not allowed to call this command multiple times with the same name
 * argument (all names used for remembering instantiations are "final").
 *
 * @author Dominic Steinhoefel
 */
@Documentation(category = "Internal",
    value = """
            Saves the instantiation of a schema variable by the last taclet application into an abbreviation for later use.
            A nice use case is a manual loop invariant rule application, where the newly introduced anonymizing Skolem constants can be saved for later interactive instantiations.
            As for the let command, it is not allowed to call this command multiple times with the same name argument (all names used for remembering instantiations are "final").
            """)
public class SaveInstCommand extends AbstractCommand {
    public SaveInstCommand() {
        super(null);
    }

    @Override
    public void execute(ScriptCommandAst args) throws ScriptException, InterruptedException {

        AbbrevMap abbrMap = state().getAbbreviations();
        for (Map.Entry<String, Object> entry : args.namedArgs().entrySet()) {
            String key = entry.getKey();
            final var value = entry.getValue();
            if ("#1".equals(key)) {
                continue;
            }
            if ("#literal".equals(key)) {
                continue;
            }
            if (!key.startsWith("@")) {
                throw new ScriptException("Unexpected parameter to let, only @var allowed: " + key);
            }

            // get rid of @
            key = key.substring(1);

            if (abbrMap.containsAbbreviation(key)) {
                throw new ScriptException(key + " is already fixed in this script");
            }

            try {
                var parentNode = state().getFirstOpenAutomaticGoal().node().parent();
                if (parentNode != null) {
                    final RuleApp ruleApp = parentNode.getAppliedRuleApp();
                    if (ruleApp instanceof TacletApp tacletApp) {
                        final Object inst = tacletApp.matchConditions().getInstantiations()
                                .lookupValue(new Name(value.toString()));
                        if (inst != null && ((JTerm) inst).op() instanceof Function) {
                            abbrMap.put((JTerm) inst, key, true);
                        } else {
                            throw new ScriptException(String.format(
                                "Tried to remember instantiation of schema variable %s "
                                    + "as \"%s\", but instantiation is \"%s\" and not a function",
                                value, key, inst == null ? "null" : inst.toString()));
                        }
                    }
                }
            } catch (Exception e) {
                throw new ScriptException(e);
            }
        }

    }

    @Override
    public @NonNull String getName() {
        return "saveInst";
    }
}
