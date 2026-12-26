/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule;


import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

@NullMarked
public class OneStepSimplifierRuleApp extends DefaultBuiltInRuleApp<BuiltInRule> {

    /**
     * @see #shouldRestrictAssumeInsts()
     */
    private boolean restrictedIfInsts = false;
    private OneStepSimplifier.@Nullable Protocol protocol;

    protected OneStepSimplifierRuleApp(BuiltInRule builtInRule, @Nullable PosInOccurrence pio) {
        super(builtInRule, pio);
    }

    /**
     * @return the protocol, may be <code>null</code>
     */
    public OneStepSimplifier.@Nullable Protocol getProtocol() {
        return protocol;
    }

    /**
     * @param protocol the protocol to set
     */
    public void setProtocol(OneStepSimplifier.Protocol protocol) {
        this.protocol = protocol;
    }

    /**
     * Whether the assumption instantiations of this rule application have been specified
     * correctly. May be false when loading old proofs or creating a new OSS step.
     */
    public boolean shouldRestrictAssumeInsts() {
        return restrictedIfInsts;
    }

    /**
     * Restrict the assume instantions usable in this rule application.
     *
     * @param assumeInsts available formulas for \assume instantiations
     */
    public void restrictAssumeInsts(
            ImmutableList<PosInOccurrence> assumeInsts) {
        this.restrictedIfInsts = true;
        setAssumesInsts(assumeInsts);
    }
}
