/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.informationflow;

import de.uka.ilkd.key.InfFlowUseOperationContractRule;
import de.uka.ilkd.key.informationflow.rule.InfFlowBlockContractInternalRule;
import de.uka.ilkd.key.informationflow.rule.InfFlowWhileInvariantRule;
import de.uka.ilkd.key.proof.init.JavaProfile;
import de.uka.ilkd.key.rule.*;

import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.NullMarked;

/**
 * This profile sets up KeY for verification of JavaCard programs.
 */
@SuppressWarnings("unchecked") // AbstractProfile's concrete overrides of Profile's generic
                               // goal-chooser-builder methods are flagged as unchecked here
public class JavaInfFlowProfile extends JavaProfile {
    public static final String NAME = "Java InfFlow Profile";
    public static final String PROFILE_ID = "java-infflow";

    @Override
    public boolean supportsParallelAutomode() {
        // Information-flow proofs use side-proof machinery that is not thread-safe: keep
        // single-core.
        return false;
    }

    @Override
    public String ident() {
        return PROFILE_ID;
    }

    @Override
    public String displayName() {
        return NAME;
    }

    @Override
    public String description() {
        return "Profile with Built-In rules for Information Flow proofs. " +
            "Required for 'non-inference' proof obligations.";
    }

    @Override
    public UseOperationContractRule getUseOperationContractRule() {
        return InfFlowUseOperationContractRule.INSTANCE;
    }

    @Override
    protected ImmutableList<BuiltInRule> initBuiltInRules() {
        var rules = super.initBuiltInRules();
        return rules.map(it -> {
            if (it == BlockContractInternalRule.INSTANCE) {
                return InfFlowBlockContractInternalRule.INSTANCE;
            }
            if (it instanceof UseOperationContractRule) {
                return InfFlowUseOperationContractRule.INSTANCE;
            }
            if (it instanceof WhileInvariantRule) {
                return InfFlowWhileInvariantRule.INSTANCE;
            }

            return it;
        })
                .filter(it -> it != BlockContractExternalRule.INSTANCE)
                .filter(it -> !(it instanceof LoopScopeInvariantRule))
                .filter(it -> !(it instanceof LoopContractExternalRule));
    }
}
