/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.scripts;


import de.uka.ilkd.key.control.AbstractUserInterfaceControl;
import de.uka.ilkd.key.scripts.meta.Documentation;

import org.jspecify.annotations.NonNull;

/// Terminates script execution immediately by throwing an InterruptedException.
/// Can be used to conditionally abort script processing based on proof state.
///
/// @author Mattias Ulbrich
@Documentation(category = "Control", value = """
        Terminates script execution immediately by throwing an InterruptedException.
        Can be used to conditionally abort script processing based on proof state.
        (In the future, there may try-catch blocks to react to this).
        """)
public class ExitCommand extends NoArgumentCommand {
    @Override
    public void execute(AbstractUserInterfaceControl uiControl, ScriptCommandAst args,
            EngineState stateMap)
            throws ScriptException, InterruptedException {
        throw new InterruptedException("Interruption requested from within script");
    }

    @Override
    public @NonNull String getName() {
        return "exit";
    }
}
