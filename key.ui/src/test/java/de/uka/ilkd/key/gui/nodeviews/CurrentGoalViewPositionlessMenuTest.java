/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.gui.nodeviews;

import java.lang.reflect.Field;
import java.lang.reflect.Method;
import java.nio.file.Path;
import java.util.Objects;
import javax.swing.JMenu;

import de.uka.ilkd.key.control.DefaultUserInterfaceControl;
import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.core.KeYMediator;
import de.uka.ilkd.key.pp.PosInSequent;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.ui.ConsoleUserInterfaceControl;

import org.key_project.util.helper.FindResources;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertInstanceOf;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Documents that clicking on a whole sequent position, which has no {@code PosInOccurrence}, still
 * builds the macro menu instead of silently dropping it.
 */
class CurrentGoalViewPositionlessMenuTest {

    private static final Path EXAMPLE_DIR =
        Objects.requireNonNull(FindResources.getExampleDirectory());
    private static final String EXAMPLE = "standard_key/BookExamples/10UsingKeY/andCommutes.key";

    @Test
    void positionlessMenuStillAddsMacroMenu() throws Exception {
        PosInSequent sequentPos = PosInSequent.createSequentPos();
        assertNull(sequentPos.getPosInOccurrence());

        try (KeYEnvironment<DefaultUserInterfaceControl> env =
            KeYEnvironment.load(EXAMPLE_DIR.resolve(EXAMPLE))) {
            Proof proof = Objects.requireNonNull(env.getLoadedProof(), "loaded proof");
            KeYMediator mediator = new ConsoleUserInterfaceControl(false).getMediator();
            mediator.getSelectionModel().setSelectedProof(proof);

            CurrentGoalViewMenu menu = new CurrentGoalViewMenu();
            setField(SequentViewMenu.class, menu, "pos", sequentPos);
            setField(CurrentGoalViewMenu.class, menu, "mediator", mediator);

            Method addMacroMenu = CurrentGoalViewMenu.class.getDeclaredMethod("addMacroMenu");
            addMacroMenu.setAccessible(true);
            addMacroMenu.invoke(menu);

            assertTrue(menu.getMenuComponentCount() > 0);
            JMenu macroMenu = assertInstanceOf(JMenu.class, menu.getMenuComponent(0));
            assertEquals("Strategy Macros", macroMenu.getText());
        }
    }

    private static void setField(Class<?> declaringClass, Object target, String name, Object value)
            throws Exception {
        Field field = declaringClass.getDeclaredField(name);
        field.setAccessible(true);
        field.set(target, value);
    }
}
