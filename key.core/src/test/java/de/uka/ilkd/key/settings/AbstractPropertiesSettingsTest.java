/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.settings;

import java.util.Set;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertEquals;

/**
 * Regression tests for {@link AbstractPropertiesSettings} numeric properties: a stored value may
 * deserialize as {@link Integer} or {@link Long} depending on its magnitude and the settings
 * format,
 * and reading it back must not depend on which boxed type it happens to be (it used to crash KeY on
 * startup with a {@code ClassCastException}).
 */
public class AbstractPropertiesSettingsTest {

    private static final class TestSettings extends AbstractPropertiesSettings {
        final PropertyEntry<Integer> intProp;
        final PropertyEntry<String> stringProp;
        final PropertyEntry<Set<String>> setProp;

        TestSettings() {
            super("TestCat");
            intProp = createIntegerProperty("myInt", 7);
            stringProp = createStringProperty("myString", "default");
            setProp = createStringSetProperty("mySet", "a,b");
        }
    }

    @Test
    public void readsIntegerPropertyStoredAsInteger() {
        Configuration cfg = new Configuration();
        cfg.getOrCreateSection("TestCat").set("myInt", 42); // stored as Integer
        TestSettings settings = new TestSettings();
        settings.readSettings(cfg);
        assertEquals(42, settings.intProp.get());
    }

    @Test
    public void readsIntegerPropertyStoredAsLong() {
        Configuration cfg = new Configuration();
        cfg.getOrCreateSection("TestCat").set("myInt", Long.valueOf(42)); // stored as Long
        TestSettings settings = new TestSettings();
        settings.readSettings(cfg);
        assertEquals(42, settings.intProp.get());
    }

    /**
     * A settings file written by an older version lacks the properties added since. They keep
     * their defaults and the stored properties are still read.
     */
    @Test
    public void propertiesWithoutStoredValueKeepTheirDefault() {
        Configuration cfg = new Configuration();
        cfg.getOrCreateSection("TestCat").set("myString", "stored");
        TestSettings settings = new TestSettings();
        settings.readSettings(cfg);
        assertEquals(7, settings.intProp.get());
        assertEquals("stored", settings.stringProp.get());
        assertEquals(Set.of("a", "b"), settings.setProp.get());
    }
}
