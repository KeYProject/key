/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.settings;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

public class ProofDependentSMTSettingsTest {

    /**
     * The user edits the settings of a proof. Its other values come from a problem file and must
     * not reach the default settings.
     */
    @Test
    void onlyEditedValuesAreTransferred() {
        final ProofDependentSMTSettings defaults =
            ProofDependentSMTSettings.getDefaultSettingsData();
        final boolean invariantForall = defaults.isInvariantForall();
        defaults.setMinInteger(-5);
        final ProofDependentSMTSettings ofProof = defaults.clone();
        ofProof.setMaxInteger(4711);
        ofProof.setInvariantForall(!invariantForall);

        final ProofDependentSMTSettings edited = ofProof.clone();
        edited.setMaxGenericSorts(7);
        edited.setUseExplicitTypeHierarchy(true);
        defaults.copyChanges(ofProof, edited);

        assertEquals(7, defaults.getMaxGenericSorts());
        assertTrue(defaults.isUseExplicitTypeHierarchy());
        assertEquals(-5, defaults.getMinInteger());
        assertEquals(ProofDependentSMTSettings.getDefaultSettingsData().getMaxInteger(),
            defaults.getMaxInteger());
        assertEquals(invariantForall, defaults.isInvariantForall());
    }

    @Test
    void nothingIsTransferredWithoutAnEdit() {
        final ProofDependentSMTSettings defaults =
            ProofDependentSMTSettings.getDefaultSettingsData();
        final ProofDependentSMTSettings ofProof = defaults.clone();
        ofProof.setUseExplicitTypeHierarchy(true);
        ofProof.setMaxGenericSorts(7);

        defaults.copyChanges(ofProof, ofProof.clone());

        assertEquals(2, defaults.getMaxGenericSorts());
        assertFalse(defaults.isUseExplicitTypeHierarchy());
    }
}
