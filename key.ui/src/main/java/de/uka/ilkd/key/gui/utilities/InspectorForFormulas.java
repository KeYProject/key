/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.gui.utilities;

import de.uka.ilkd.key.gui.utilities.CheckedUserInput.CheckedUserInputInspector;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.ldt.JavaDLTheory;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.nparser.KeyIO;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * Inspects whether a given string can be translated into a formula.
 */
@NullMarked
public class InspectorForFormulas implements CheckedUserInputInspector {

    private final Services services;



    public InspectorForFormulas(Services services) {
        super();
        this.services = services;
    }



    @Override
    public @Nullable String check(String toBeChecked) {
        if (toBeChecked.isEmpty()) {
            return NO_USER_INPUT;
        }
        JTerm term = translate(services, toBeChecked);

        if (term == null) {
            return NO_USER_INPUT;
        }

        if (term.sort() != JavaDLTheory.FORMULA) {
            return "Not a formula.";
        }
        return null;

    }

    public static @Nullable JTerm translate(Services services, String toBeChecked) {
        try {
            return new KeyIO(services).parseExpression(toBeChecked);
        } catch (Throwable e) {
            return null;
        }
    }

}
