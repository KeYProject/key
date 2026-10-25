/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.gui.plugins.caching.settings;

import de.uka.ilkd.key.settings.AbstractPropertiesSettings;

import org.jspecify.annotations.NullMarked;

/**
 * Settings for the proof caching functionality.
 *
 * @author Arne Keller
 */
@NullMarked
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

    /**
     * The {@code createXProperty} calls below are made on {@code this} while the receiver is
     * still under initialization (EISOP initialization check); safe here since no subclass state
     * is involved in these superclass factory methods, suppressed with a scoped key.
     */
    @SuppressWarnings("nullness:method.invocation.invalid")
    public ProofCachingSettings() {
        super("ProofCaching");
        this.enabled = createBooleanProperty(ENABLED_KEY, true);
        this.dispose = createStringProperty(DISPOSE_KEY, DISPOSE_COPY);
        this.prune = createStringProperty(PRUNE_KEY, PRUNE_COPY);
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

    public String getDispose() {
        return dispose.get();
    }

    /**
     * Set the operation to be done when disposing a referenced proof.
     * Allowed operations: {@link #DISPOSE_COPY}, {@link #DISPOSE_REOPEN}.
     *
     * @param operation the operation
     */
    public void setDispose(String operation) {
        dispose.set(operation);
    }

    /**
     * Returns the current setting for behaviour when pruning into referenced branches.
     *
     * @return either an empty string, {@link #PRUNE_REOPEN} or {@link #PRUNE_COPY}
     */
    public String getPrune() {
        return prune.get();
    }

    /**
     * Set the operation to be done when a referenced proof is pruned.
     * Allowed operations: {@link #PRUNE_REOPEN}, {@link #PRUNE_COPY}.
     *
     * @param operation the operation
     */
    public void setPrune(String operation) {
        prune.set(operation);
    }
}
