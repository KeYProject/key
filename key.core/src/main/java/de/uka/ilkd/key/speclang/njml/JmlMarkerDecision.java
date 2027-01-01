/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.njml;

import java.util.Collection;
import java.util.Collections;
import java.util.HashSet;
import java.util.Set;
import java.util.stream.Collectors;

import de.uka.ilkd.key.settings.ProofIndependentSettings;

import org.jspecify.annotations.NonNull;

/**
 * Externalize algorithm to decide whether a JML comment is active given a set of enabled keys.
 *
 * @author Alexander Weigl
 * @version 1 (9/24/21)
 */
public class JmlMarkerDecision {
    private Set<String> enabledKeys = new HashSet<>();

    /**
     * Initialize this class with default {@code enabledKeys} of {@code "key"}.
     */
    public JmlMarkerDecision() {
        setEnabledKeys(
            ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings().getJmlEnabledKeys());
    }

    /**
     * Sets the enabled keys for the recognition of active JML comments. Keys are treated
     * case-insensitive.
     *
     * @param markers a collection of keys without prefix ([+-])
     */
    public void setEnabledKeys(@NonNull Collection<String> markers) {
        this.enabledKeys = markers.stream().map(String::toLowerCase).collect(Collectors.toSet());
    }

    public Collection<String> getEnabledKeys() {
        return Collections.unmodifiableCollection(enabledKeys);
    }

    /**
     * Given a string of conditions of a JML comment, that method decides whether the conditions are
     * met.
     *
     * @param foundKeys a string of conditions, e.g., {@code "+key+esc-float"}. Should not contain
     *        whitespaces.
     * @return true whether the given conditions are met and the comment should be considered as
     *         active.
     */
    public boolean isActiveJmlSpec(String foundKeys) {
        if (foundKeys.isEmpty()) {
            // a JML annotation with no keys is always included,
            return true;
        }

        String[] keys = foundKeys.split("(?=[+-])");

        // a JML annotation with at least one positive-key is only included
        boolean plusKeyFound = false;
        // if at least one of these positive keys is enabled
        boolean enabledPlusKeyFound = false;

        // a JML annotation with an enabled negative-key is ignored (even if there are enabled
        // positive-keys).
        boolean enabledNegativeKeyFound = false;

        for (String marker : keys) {
            plusKeyFound = plusKeyFound || isPositive(marker);
            enabledPlusKeyFound = enabledPlusKeyFound || isPositive(marker) && isEnabled(marker);
            enabledNegativeKeyFound =
                enabledNegativeKeyFound || isNegative(marker) && isEnabled(marker);
            if ("-".equals(marker) || "+".equals(marker)) {
                return false;
            }
        }

        return (!plusKeyFound || enabledPlusKeyFound) && !enabledNegativeKeyFound;
    }

    private boolean isNegative(String marker) {
        return marker.charAt(0) == '-';
    }

    private boolean isEnabled(String marker) {
        // remove [+-] prefix
        return enabledKeys.contains(marker.substring(1).toLowerCase());
    }

    private boolean isPositive(String marker) {
        return marker.charAt(0) == '+';
    }
}
