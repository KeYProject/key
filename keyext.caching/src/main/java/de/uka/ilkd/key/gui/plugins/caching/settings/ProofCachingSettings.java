/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.gui.plugins.caching.settings;

import de.uka.ilkd.key.settings.AbstractPropertiesSettings;

import org.jspecify.annotations.NonNull;

/**
 * Settings for the proof caching functionality.
 *
 * @author Arne Keller
 */
public class ProofCachingSettings extends AbstractPropertiesSettings {
    public static final String DISPOSE_COPY = "Copy steps into new proof";
    public static final String DISPOSE_REOPEN = "Reopen proof";
    public static final String PRUNE_COPY = "Copy steps just before prune";
    public static final String PRUNE_REOPEN = "Reopen cached goal(s)";

    /**
     * Key ID for {@link #enabled}.
     */
    private static final String ENABLED_KEY = "Enabled";
    /**
     * Key ID for {@link #active}.
     */
    private static final String ACTIVE_KEY = "Active";
    /**
     * Key ID for {@link #dispose}.
     */
    private static final String DISPOSE_KEY = "Dispose";
    /**
     * Key ID for {@link #prune}.
     */
    private static final String PRUNE_KEY = "Prune";


    /**
     * Whether proof caching is enabled.
     */
    // createBooleanProperty is overridable; invoked before subclasses finish initializing
    private final AbstractPropertiesSettings.PropertyEntry<Boolean> enabled =
        createBooleanProperty(ENABLED_KEY, true);
    /**
     * Whether proof caching is switched on in the toolbar and the options menu.
     */
    private final AbstractPropertiesSettings.PropertyEntry<Boolean> active =
        createBooleanProperty(ACTIVE_KEY, true);
    /**
     * Behaviour when disposing a proof that is referenced elsewhere.
     */
    // createStringProperty is overridable; invoked before subclasses finish initializing
    private final AbstractPropertiesSettings.PropertyEntry<String> dispose =
        createStringProperty(DISPOSE_KEY, DISPOSE_COPY);
    /**
     * Behaviour when pruning a proof that is referenced elsewhere.
     */
    // createStringProperty is overridable; invoked before subclasses finish initializing
    private final AbstractPropertiesSettings.PropertyEntry<String> prune =
        createStringProperty(PRUNE_KEY, PRUNE_COPY);

    public ProofCachingSettings() {
        super("ProofCaching");
    }

    public boolean getEnabled() {
        return enabled.get();
    }

    /**
     * Set whether proof caching is enabled.
     *
     * @param enabled value
     */
    public void setEnabled(boolean enabled) {
        this.enabled.set(enabled);
    }

    /**
     * @return whether proof caching is switched on in the toolbar and the options menu
     */
    public boolean isActive() {
        return active.get();
    }

    /**
     * Set whether proof caching is switched on in the toolbar and the options menu.
     *
     * @param active value
     */
    public void setActive(boolean active) {
        this.active.set(active);
    }

    public String getDispose() {
        return dispose.get();
    }

    /**
     * Set the operation to be done when disposing a referenced proof.
     * Allowed operations: {@link #DISPOSE_COPY}, {@link #DISPOSE_REOPEN}.
     *
     * @param operation the operation
     */
    public void setDispose(@NonNull String operation) {
        dispose.set(operation);
    }

    /**
     * Returns the current setting for behaviour when pruning into referenced branches.
     *
     * @return either an empty string, {@link #PRUNE_REOPEN} or {@link #PRUNE_COPY}
     */
    public @NonNull String getPrune() {
        return prune.get();
    }

    /**
     * Set the operation to be done when a referenced proof is pruned.
     * Allowed operations: {@link #PRUNE_REOPEN}, {@link #PRUNE_COPY}.
     *
     * @param operation the operation
     */
    public void setPrune(@NonNull String operation) {
        prune.set(operation);
    }
}
