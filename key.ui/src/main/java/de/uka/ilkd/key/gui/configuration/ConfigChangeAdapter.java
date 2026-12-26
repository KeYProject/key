/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.gui.configuration;

import javax.swing.JComponent;

import org.jspecify.annotations.NonNull;


public class ConfigChangeAdapter implements ConfigChangeListener {

    private final @NonNull JComponent compRef;

    public ConfigChangeAdapter(@NonNull JComponent comp) {
        assert comp != null;
        compRef = comp;
    }

    public void configChanged(ConfigChangeEvent e) {
        compRef.updateUI();
    }
}
