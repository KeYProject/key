/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package org.key_project.proofmanagement.check;

import java.lang.reflect.InvocationTargetException;
import java.lang.reflect.Method;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Objects;

import de.uka.ilkd.key.settings.ProofSettings;

import org.key_project.proofmanagement.io.LogLevel;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertFalse;

/**
 * Tests that {@link SettingsChecker} handles differing choice key sets without throwing.
 */
public class SettingsCheckerChoiceTest {

    @Test
    public void missingChoiceKeyIsReportedAsInconsistent() throws Exception {
        ProofSettings reference = new ProofSettings(ProofSettings.DEFAULT_SETTINGS);
        Map<String, String> referenceChoices = new HashMap<>();
        referenceChoices.put("foo", "bar");
        reference.getChoiceSettings().setDefaultChoices(referenceChoices);

        ProofSettings other = new ProofSettings(ProofSettings.DEFAULT_SETTINGS);
        other.getChoiceSettings().setDefaultChoices(new HashMap<>());

        assertFalse(consistent(List.of(reference, other)),
            "Missing choice key should make settings inconsistent");
    }

    private static boolean consistent(List<ProofSettings> settings) throws Exception {
        Method method = SettingsChecker.class.getDeclaredMethod("consistent", List.class,
            CheckerData.class);
        method.setAccessible(true);
        CheckerData data = new CheckerData(LogLevel.DEBUG);
        try {
            Boolean result = (Boolean) method.invoke(SettingsChecker.class, settings, data);
            return Objects.requireNonNull(result, "consistent must return a value");
        } catch (InvocationTargetException e) {
            Throwable cause = e.getCause();
            if (cause instanceof Exception exception) {
                throw exception;
            }
            throw new AssertionError(cause);
        }
    }
}
