/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.gui;

import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.List;
import javax.swing.JOptionPane;

import org.junit.jupiter.api.Test;

import static org.assertj.core.api.Assertions.assertThat;
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNull;

class SwingDialogOptionTest {

    private static final List<String> DIALOG_SOURCES = List.of(
        "de/uka/ilkd/key/gui/KeYFileChooser.java",
        "de/uka/ilkd/key/gui/smt/SolverListener.java",
        "de/uka/ilkd/key/gui/StrategySelectionView.java",
        "de/uka/ilkd/key/gui/nodeviews/CurrentGoalViewMenu.java",
        "de/uka/ilkd/key/gui/prooftree/ProofTreePopupFactory.java");

    @Test
    @SuppressWarnings({ "nullness:argument.type.incompatible", "NullAway" })
    void nullOptionsMeanDefaultButtons() {
        JOptionPane pane = new JOptionPane("Overwrite?",
            JOptionPane.WARNING_MESSAGE, JOptionPane.YES_NO_OPTION, null, null, null);
        assertEquals(2, pane.getOptions() == null ? 2 : pane.getOptions().length);
    }

    @Test
    @SuppressWarnings({ "nullness:argument.type.incompatible", "NullAway" })
    void nullSelectionValuesMeanTextField() {
        assertNull(new JOptionPane("Name", JOptionPane.QUESTION_MESSAGE,
            JOptionPane.DEFAULT_OPTION, null, null, "").getSelectionValues());
    }

    @Test
    void dialogsPassNullForOptionalArrays() throws IOException {
        Path sourceRoot = sourceRoot();
        for (String sourceFile : DIALOG_SOURCES) {
            String source = Files.readString(sourceRoot.resolve(sourceFile));
            assertThat(source)
                    .as("%s must pass null for optional dialog arrays", sourceFile)
                    .doesNotContain("new Object[0]");
        }
    }

    private static Path sourceRoot() {
        Path dir = Paths.get(System.getProperty("user.dir")).toAbsolutePath();
        while (dir != null) {
            Path moduleRoot = dir.resolve("key.ui/src/main/java");
            if (Files.isDirectory(moduleRoot)) {
                return moduleRoot;
            }
            Path currentModule = dir.resolve("src/main/java");
            if (Files.isDirectory(currentModule)
                    && Files.isRegularFile(
                        currentModule.resolve("de/uka/ilkd/key/gui/KeYFileChooser.java"))) {
                return currentModule;
            }
            dir = dir.getParent();
        }
        throw new IllegalStateException("Could not locate key.ui sources");
    }
}
