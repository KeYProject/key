/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule;

import de.uka.ilkd.key.java.ast.StatementBlock;
import de.uka.ilkd.key.java.ast.statement.While;
import de.uka.ilkd.key.java.visitor.ProgramElementReplacer;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.JavaBlock;
import de.uka.ilkd.key.logic.TermBuilder;
import de.uka.ilkd.key.logic.op.Transformer;
import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.rule.metaconstruct.ForToWhileTransformation;
import de.uka.ilkd.key.speclang.BlockContract;
import de.uka.ilkd.key.speclang.LoopContract;
import de.uka.ilkd.key.speclang.LoopContractImpl;

import org.key_project.logic.LogicServices;
import org.key_project.logic.Name;
import org.key_project.logic.op.Modality;
import org.key_project.prover.rules.RuleAbortException;
import org.key_project.prover.rules.RuleApp;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.prover.sequent.SequentFormula;
import org.key_project.util.collection.ImmutableList;
import org.key_project.util.collection.ImmutableSet;

import org.jspecify.annotations.NonNull;
import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * <p>
 * This rule transforms a block that starts with a for loop into one that starts with a while loop.
 * </p>
 *
 * <p>
 * This is necessary because the rules for loop contracts (subclasses of
 * {@link AbstractLoopContractRule}) can only be applied on blocks that start with a while loop.
 * </p>
 *
 * <p>
 * The transformation is equivalent to the {@link ForToWhileTransformation}, the only difference
 * being that we transform the whole block containing the loop instead of just the loop itself. This
 * is implemented as a built-in rule because the opening brace of the block on which it is applied
 * belongs to the non-active prefix and thus cannot be matched by the taclet language.
 * </p>
 *
 * <p>
 * Note that the actual transformation is performed in the constructor of {@link LoopContractImpl}.
 * </p>
 *
 * @author lanzinger
 */
@NullMarked
public class LoopApplyHeadRule implements BuiltInRule {

    /**
     * The only instance of this class.
     */
    public static final LoopApplyHeadRule INSTANCE = new LoopApplyHeadRule();

    /**
     * The rule name.
     */
    public static final Name NAME = new Name("Loop Apply Head");

    @Override
    public @NonNull ImmutableList<Goal> apply(Goal goal, RuleApp application)
            throws RuleAbortException {
        assert application instanceof LoopApplyHeadBuiltInRuleApp;
        LoopApplyHeadBuiltInRuleApp ruleApp = (LoopApplyHeadBuiltInRuleApp) application;

        ImmutableSet<LoopContract> contracts = ruleApp.contracts;
        LoopContract someContract = contracts.iterator().next();

        StatementBlock block = new StatementBlock(
            new While(someContract.getGuard(), someContract.getBody()), someContract.getTail());
        StatementBlock headAndBlock = new StatementBlock(someContract.getHead(), block);
        var services = goal.getOverlayServices();
        TermBuilder tb = services.getTermBuilder();
        AbstractLoopContractRule.Instantiation instantiation = ruleApp.instantiation;
        Modality modality = instantiation.modality();
        JTerm update = instantiation.update();
        JTerm target = instantiation.formula();

        JavaBlock newJavaBlock;
        newJavaBlock = JavaBlock.createJavaBlock(
            (StatementBlock) new ProgramElementReplacer(target.javaBlock().program(), services)
                    .replace(instantiation.statement(), headAndBlock));

        for (LoopContract c : contracts) {
            LoopContract newContract = c.replaceEnhancedForVariables(block, services);

            var specs = services.getSpecificationStore();
            if (c.isOnBlock()) {
                specs.removeLoopContract(c.getBlock(), c);
            } else {
                specs.removeLoopContract(c.getLoop(), c);
            }
            specs.addLoopContract(block, newContract);
            BlockContract blockContract = c.toBlockContract().setBlock(headAndBlock);
            specs.addBlockContract(blockContract.getBlock(), blockContract);
        }

        Goal result = goal.split(1).head();
        result.changeFormula(
            new SequentFormula(
                tb.apply(update, tb.prog(modality.kind(), newJavaBlock, target.sub(0)))),
            ruleApp.pio);
        return ImmutableList.<Goal>nil().append(goal);
    }

    @Override
    public Name name() {
        return NAME;
    }

    @Override
    public String displayName() {
        return name().toString();
    }

    @Override
    public String toString() {
        return displayName();
    }

    @Override
    public IBuiltInRuleApp createApp(@Nullable PosInOccurrence pos, LogicServices services) {
        return new LoopApplyHeadBuiltInRuleApp(this, pos);
    }

    @Override
    public boolean isApplicable(Goal goal, @Nullable PosInOccurrence pio) {
        if (pio == null || !pio.isTopLevel() || pio.isInAntec()) {
            return false;
        }

        // abort if inside of transformer
        if (Transformer.inTransformer(pio)) {
            return false;
        }

        final var lcir = LoopContractInternalRule.INSTANCE;
        final AbstractLoopContractRule.Instantiation instantiation =
            lcir.new Instantiator((JTerm) pio.subTerm(), goal).instantiate();

        if (instantiation == null) {
            return false;
        }

        final ImmutableSet<LoopContract> contracts = lcir
                .getApplicableContracts(instantiation, goal, goal.proof().getServices());

        for (LoopContract contract : contracts) {
            if (contract.getHead() != null) {
                return true;
            }
        }

        return false;
    }

    @Override
    public boolean isApplicableOnSubTerms() {
        return false;
    }
}
