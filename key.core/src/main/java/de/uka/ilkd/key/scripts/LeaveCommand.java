/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.scripts;

import de.uka.ilkd.key.control.AbstractUserInterfaceControl;
import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.scripts.meta.Documentation;

import org.jspecify.annotations.NonNull;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

@Documentation(category = "Control",
    value = """
            Leave the current goal as it is. Technically, this
            marks the current goal to be 'interactive' that is ignored by script commands or calls to automation.""")
public class LeaveCommand extends NoArgumentCommand {
    private static final Logger LOGGER = LoggerFactory.getLogger(LeaveCommand.class.getName());

    @Override
    public @NonNull String getName() {
        return "leave";
    }

    @Override
    public @NonNull String getDocumentation() {
        return "Marks the current goal to be ignored by the macros.";
    }

    @Override
    public void execute(AbstractUserInterfaceControl uiControl, ScriptCommandAst args,
            EngineState state)
            throws ScriptException, InterruptedException {
        Goal goal = state.getFirstOpenAutomaticGoal();
        LOGGER.info("Deactivating " + goal.node().serialNr());
        goal.setEnabled(false);
    }
}
