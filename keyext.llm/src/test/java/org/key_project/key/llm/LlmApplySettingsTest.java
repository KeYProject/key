/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package org.key_project.key.llm;

import java.lang.reflect.Field;
import java.lang.reflect.Method;
import java.util.ArrayList;
import java.util.List;
import java.util.Set;
import java.util.TreeSet;
import javax.swing.JCheckBox;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Applying the LLM settings dialog must copy <em>every</em> setting back to the live settings
 * object, including the background-tool permissions of the Tools panel. These tests iterate the
 * property entries reflectively so a newly added setting cannot silently be forgotten again.
 */
class LlmApplySettingsTest {

    @Test
    void applyFromCopiesEverySetting() throws Exception {
        var source = new LlmSettings(LlmSettings.INSTANCE);
        // change every property to a value different from its current one
        for (var field : LlmSettings.class.getDeclaredFields()) {
            Object entry = get(field, source);
            if (!(entry instanceof de.uka.ilkd.key.settings.AbstractPropertiesSettings.PropertyEntry<?> pe)) {
                continue;
            }
            Object current = pe.get();
            Object changed = changedValue(current);
            if (changed == null) {
                continue;
            }
            String setterName = "set" + capitalize(field.getName());
            Method setter = findSetter(LlmSettings.class, setterName, changed);
            setter.invoke(source, changed);
        }

        // sanity: at least the previously missing fields were actually changed
        assertFalse(source.getAskLlmEnabled());
        assertTrue(source.getUnrestrictedExecute());
        assertNotEquals(LlmSettings.INSTANCE.getWebSearchEndpoint(),
            source.getWebSearchEndpoint());

        var target = new LlmSettings();
        target.applyFrom(source);

        for (var field : LlmSettings.class.getDeclaredFields()) {
            Object sourceEntry = get(field, source);
            if (!(sourceEntry instanceof de.uka.ilkd.key.settings.AbstractPropertiesSettings.PropertyEntry<?> sourcePe)) {
                continue;
            }
            Object targetEntry = get(field, target);
            var targetPe =
                (de.uka.ilkd.key.settings.AbstractPropertiesSettings.PropertyEntry<?>) targetEntry;
            assertEquals(sourcePe.get(), targetPe.get(),
                "setting not copied: " + field.getName());
        }
    }

    @Test
    void applyToolSettingsFromCopiesBackgroundPermissions() {
        var source = new LlmSettings(LlmSettings.INSTANCE);
        source.setToolsDisabled(new TreeSet<>(Set.of("t1")));
        source.setAllowedToolsWithApproval(new TreeSet<>(Set.of("t2")));
        source.setAllowedToolsWithoutApproval(new TreeSet<>(Set.of("t3")));
        source.setBackgroundToolsEnabled(new TreeSet<>(Set.of("t4")));
        source.setBackgroundToolsDisabled(new TreeSet<>(Set.of("t5")));
        source.setMcpExportedTools(new TreeSet<>(Set.of("t6")));
        source.setMcpNotExportedTools(new TreeSet<>(Set.of("t7")));
        source.setAskLlmEnabled(false);

        var target = new LlmSettings();
        target.applyToolSettingsFrom(source);

        assertEquals(Set.of("t1"), target.getToolsDisabled());
        assertEquals(Set.of("t2"), target.getAllowedToolsWithApproval());
        assertEquals(Set.of("t3"), target.getAllowedToolsWithoutApproval());
        assertEquals(Set.of("t4"), target.getBackgroundToolsEnabled(),
            "background-tool permissions must be copied");
        assertEquals(Set.of("t5"), target.getBackgroundToolsDisabled(),
            "background-tool permissions must be copied");
        assertEquals(Set.of("t6"), target.getMcpExportedTools());
        assertEquals(Set.of("t7"), target.getMcpNotExportedTools());
        assertTrue(target.getAskLlmEnabled(),
            "the Tools panel must not overwrite non-tool settings");
    }

    @Test
    void settingsDialogOffersSubagentSwitch() throws Exception {
        LlmSettings.INSTANCE.setSubagentsEnabled(false);
        var panel = new LlmSettingsUI(new LlmSettings(LlmSettings.INSTANCE));
        JCheckBox box = findCheckBox(panel, "sub-agent");
        assertTrue(box != null, "the LLM settings dialog must offer a switch for sub-agents");
        box.doClick();
        Field modelField = LlmSettingsUI.class.getDeclaredField("model");
        modelField.setAccessible(true);
        var model = (LlmSettings) modelField.get(panel);
        assertTrue(model.getSubagentsEnabled(), "the checkbox must toggle subagentsEnabled");
    }

    private static JCheckBox findCheckBox(java.awt.Container container, String textNeedle) {
        for (var c : container.getComponents()) {
            if (c instanceof JCheckBox box && box.getText() != null
                    && box.getText().toLowerCase().contains(textNeedle)) {
                return box;
            }
            if (c instanceof java.awt.Container nested) {
                var found = findCheckBox(nested, textNeedle);
                if (found != null) {
                    return found;
                }
            }
        }
        return null;
    }

    private static Object get(Field field, LlmSettings settings) throws Exception {
        field.setAccessible(true);
        return field.get(settings);
    }

    private static String capitalize(String name) {
        return Character.toUpperCase(name.charAt(0)) + name.substring(1);
    }

    private static Method findSetter(Class<?> clazz, String name, Object value) throws Exception {
        for (Method m : clazz.getMethods()) {
            if (m.getName().equals(name) && m.getParameterCount() == 1) {
                return m;
            }
        }
        throw new NoSuchMethodException(clazz + "." + name + "(" + value.getClass() + ")");
    }

    @SuppressWarnings("unchecked")
    private static Object changedValue(Object current) {
        if (current instanceof Boolean b) {
            return !b;
        }
        if (current instanceof Integer i) {
            return i + 1;
        }
        if (current instanceof Long l) {
            return l + 1;
        }
        if (current instanceof Double d) {
            return d + 0.5;
        }
        if (current instanceof String s) {
            return s + "-changed";
        }
        if (current instanceof List<?> list) {
            var copy = new ArrayList<Object>(list);
            copy.add("changed-entry");
            return copy;
        }
        if (current instanceof Set<?> set) {
            var copy = new TreeSet<Object>((Set<Object>) set);
            copy.add("changed-entry");
            return copy;
        }
        return null;
    }
}
