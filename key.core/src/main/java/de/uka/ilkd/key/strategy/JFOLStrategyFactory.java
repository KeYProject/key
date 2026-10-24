/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.strategy;

import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.strategy.definition.AbstractStrategyPropertyDefinition;
import de.uka.ilkd.key.strategy.definition.OneOfStrategyPropertyDefinition;
import de.uka.ilkd.key.strategy.definition.StrategyPropertyValueDefinition;
import de.uka.ilkd.key.strategy.definition.StrategySettingsDefinition;

import org.key_project.logic.Name;
import org.key_project.prover.strategy.FOLStrategy;

import org.jspecify.annotations.NullMarked;

/// Factory for [JFOLStrategy]. Additionally, handles all strategy settings
/// relevant to it.
@NullMarked
public class JFOLStrategyFactory implements StrategyFactory {
    public static final String TOOL_TIP_QUANTIFIER_NONE =
        "<html>Do not instantiate quantified formulas automatically</html>";
    public static final String TOOL_TIP_QUANTIFIER_NO_SPLITS = """
            <html>\
            Instantiate quantified formulas automatically<br>\
            with terms that occur in a sequent, but only if<br>\
            this does not cause proof splitting. Further, quantified<br>\
            formulas that contain queries are not instantiated<br>automatically.</html>""";
    public static final String TOOL_TIP_QUANTIFIER_NO_SPLITS_WITH_PROGS = """
            <html>Instantiate quantified formulas automatically<br>\
            with terms that occur in a sequent, but if the<br>\
            sequent contains programs then only perform<br>\
            instantiations that do not cause proof splitting.<br>\
            Further, quantified formulas that contain queries<br>\
            are not instantiated automatically.</html>""";
    public static final String TOOL_TIP_QUANTIFIER_FREE = """
            <html>Instantiate quantified formulas automatically<br>\
            with terms that occur in a sequent, also if this<br>\
            might cause proof splitting.</html>""";

    public static final String TOOL_TIP_TRIGGERS_BEST =
        "<html>"
            + "Uses advanced knowledge about heap theory (in particular arrays) to find good instantiations."
            + "Can deal with reads over different heaps (e.g., anon)<br>"
            + "Slightly slower per proof step on very large proofs.</html>";
    public static final String TOOL_TIP_TRIGGERS_GOOD =
        "<html>Similar to Best but does not consider different heaps.<br>"
            + "Slightly faster per proof step on very large proofs.</html>";
    public static final String TOOL_TIP_TRIGGERS_CLASSIC =
        "<html>Instantiate quantified formulas without the knowledge about arrays and the heap, and"
            + " without ordering the instances.<br>"
            + "The previous behaviour; use only if a proof was tuned to it.</html>";

    @Override
    public org.key_project.prover.strategy.Strategy<Goal> create(Proof proof,
            StrategyProperties strategyProperties) {
        var tf = new JavaArithTermFeatures(proof.getServices().getTypeConverter().getIntegerLDT());
        var ff = new FormulaTermFeatures(tf);
        return new JFOLStrategy(tf, ff, proof, strategyProperties);
    }

    private static OneOfStrategyPropertyDefinition getQuantifierTreatment() {
        return new OneOfStrategyPropertyDefinition(StrategyProperties.QUANTIFIERS_OPTIONS_KEY,
            "Quantifier treatment", null, 2,
            new AbstractStrategyPropertyDefinition[] { getTheorySupport() },
            new StrategyPropertyValueDefinition(StrategyProperties.QUANTIFIERS_NONE, "None",
                TOOL_TIP_QUANTIFIER_NONE, 2, 4),
            new StrategyPropertyValueDefinition(StrategyProperties.QUANTIFIERS_NON_SPLITTING,
                "No Splits", TOOL_TIP_QUANTIFIER_NO_SPLITS, 6, 2),
            new StrategyPropertyValueDefinition(
                StrategyProperties.QUANTIFIERS_NON_SPLITTING_WITH_PROGS, "No Splits with Progs",
                TOOL_TIP_QUANTIFIER_NO_SPLITS_WITH_PROGS, 2, 4),
            new StrategyPropertyValueDefinition(StrategyProperties.QUANTIFIERS_INSTANTIATE, "Free",
                TOOL_TIP_QUANTIFIER_FREE, 6, 2));
    }

    private static OneOfStrategyPropertyDefinition getTheorySupport() {
        return new OneOfStrategyPropertyDefinition(StrategyProperties.TRIGGERS_OPTIONS_KEY,
            "Theory support:",
            new StrategyPropertyValueDefinition(StrategyProperties.TRIGGERS_BEST, "Best",
                TOOL_TIP_TRIGGERS_BEST),
            new StrategyPropertyValueDefinition(StrategyProperties.TRIGGERS_GOOD, "Good",
                TOOL_TIP_TRIGGERS_GOOD),
            new StrategyPropertyValueDefinition(StrategyProperties.TRIGGERS_CLASSIC, "Classic",
                TOOL_TIP_TRIGGERS_CLASSIC));
    }

    @Override
    public StrategySettingsDefinition getSettingsDefinition() {
        final OneOfStrategyPropertyDefinition quantifierTreatment = getQuantifierTreatment();
        return new StrategySettingsDefinition("FOL Options", quantifierTreatment);
    }

    @Override
    public Name name() {
        return FOLStrategy.NAME;
    }
}
