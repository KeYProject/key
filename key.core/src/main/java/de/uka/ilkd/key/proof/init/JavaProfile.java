/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.init;

import de.uka.ilkd.key.logic.label.OriginTermLabel;
import de.uka.ilkd.key.logic.label.OriginTermLabelFactory;
import de.uka.ilkd.key.logic.label.ParameterlessTermLabel;
import de.uka.ilkd.key.logic.label.SingletonLabelFactory;
import de.uka.ilkd.key.logic.label.TermLabelManager.TermLabelConfiguration;
import de.uka.ilkd.key.proof.mgt.ComplexRuleJustification;
import de.uka.ilkd.key.proof.mgt.ComplexRuleJustificationBySpec;
import de.uka.ilkd.key.proof.mgt.RuleJustification;
import de.uka.ilkd.key.proof.rules.ComplexJustificationable;
import de.uka.ilkd.key.prover.impl.DepthFirstGoalChooserFactory;
import de.uka.ilkd.key.rule.*;
import de.uka.ilkd.key.rule.label.OriginTermLabelPolicy;
import de.uka.ilkd.key.rule.label.OriginTermLabelRefactoring;
import de.uka.ilkd.key.rule.label.TermLabelPolicy;
import de.uka.ilkd.key.rule.label.TermLabelRefactoring;
import de.uka.ilkd.key.rule.merge.MergeRule;
import de.uka.ilkd.key.smt.newsmt2.DefinedSymbolsHandler;
import de.uka.ilkd.key.strategy.ModularJavaDLStrategyFactory;
import de.uka.ilkd.key.strategy.StrategyFactory;

import org.key_project.prover.rules.RuleApp;
import org.key_project.util.collection.ImmutableList;
import org.key_project.util.collection.ImmutableSet;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * This profile sets up KeY for verification of JavaCard programs.
 *
 */
@SuppressWarnings("unchecked") // inherits the specialized goal-chooser builders, see
                               // AbstractProfile
@NullMarked
public class JavaProfile extends AbstractProfile {
    public static final String PROFILE_ID = "Java Profile";
    public static final String NAME_WITH_PERMISSIONS = "Java with Permissions Profile";

    /**
     * the name of the profile
     *
     * @return the name
     */
    @Override
    public String ident() {
        return permissions ? NAME_WITH_PERMISSIONS : PROFILE_ID;
    }

    /**
     * The standard Java DL profile is the one validated for concurrent goal processing, so it opts
     * into the multi-core prover. Specialised subprofiles override this back to {@code false}.
     */
    @Override
    public boolean supportsParallelAutomode() {
        return true;
    }

    @Override
    public String displayName() {
        return permissions ? NAME_WITH_PERMISSIONS : (PROFILE_ID + " (Default)");
    }

    @Override
    public String description() {
        return permissions
                ? "Java programs with support for permissions"
                : "The default for Java programs";
    }

    /**
     * <p>
     * The default instance of this class.
     * </p>
     * <p>
     * It is typically used in the {@link Thread} of the user interface. Other instances of this
     * class are typically only required to use them in different {@link Thread}s (not the UI
     * {@link Thread}).
     * </p>
     */
    public static @Nullable JavaProfile defaultInstance;
    public static @Nullable JavaProfile defaultInstancePermissions;

    /**
     * The default strategy factory to be used if no other strategy factory is
     * specified.
     *
     * Caution: This used to be constructed at class load time, but cyclic reference between
     * clauses made the field be read while the class was not yet fully initialized leading to
     * null pointer exceptions. So we now use lazy initialization.
     *
     * (solution suggested by AW)
     */
    private static @Nullable StrategyFactory DEFAULT;

    public static StrategyFactory getDefault() {
        if (DEFAULT == null) {
            DEFAULT = new ModularJavaDLStrategyFactory();
        }
        return DEFAULT;
    }

    private boolean permissions = false;

    private @Nullable OneStepSimplifier oneStepSimpilifier;

    /**
     * The {@link #setSelectedGoalChooserBuilder} call operates on {@code this} while the
     * receiver is still under initialization (EISOP initialization check); safe here because it
     * only selects among the factories set up by {@code super(...)}, suppressed with a scoped
     * key.
     */
    @SuppressWarnings("method.invocation.invalid")
    protected JavaProfile(String standardRules) {
        super(standardRules);
        setSelectedGoalChooserBuilder(DepthFirstGoalChooserFactory.NAME);
    }

    public JavaProfile() {
        this("standardRules.key");
    }

    private JavaProfile(boolean perms) {
        this();
        this.permissions = perms;
    }

    /**
     * {@inheritDoc}
     */
    @Override
    protected ImmutableList<TermLabelConfiguration> computeTermLabelConfiguration() {
        ImmutableList<TermLabelPolicy> originTermLabelPolicyList =
            ImmutableList.<TermLabelPolicy>nil().append(new OriginTermLabelPolicy());
        ImmutableList<TermLabelRefactoring> originTermLabelRefactorings =
            ImmutableList.<TermLabelRefactoring>nil().append(new OriginTermLabelRefactoring());

        ImmutableList<TermLabelConfiguration> result = ImmutableList.nil();
        result =
            result.prepend(new TermLabelConfiguration(ParameterlessTermLabel.ANON_HEAP_LABEL_NAME,
                new SingletonLabelFactory<>(ParameterlessTermLabel.ANON_HEAP_LABEL)));
        result = result.prepend(new TermLabelConfiguration(
            ParameterlessTermLabel.LOOP_SCOPE_INDEX_LABEL_NAME,
            new SingletonLabelFactory<>(ParameterlessTermLabel.LOOP_SCOPE_INDEX_LABEL)));
        result = result.prepend(
            new TermLabelConfiguration(ParameterlessTermLabel.SELECT_SKOLEM_LABEL_NAME,
                new SingletonLabelFactory<>(ParameterlessTermLabel.SELECT_SKOLEM_LABEL)));
        result = result.prepend(
            new TermLabelConfiguration(ParameterlessTermLabel.IMPLICIT_SPECIFICATION_LABEL_NAME,
                new SingletonLabelFactory<>(
                    ParameterlessTermLabel.IMPLICIT_SPECIFICATION_LABEL)));
        result = result.prepend(
            new TermLabelConfiguration(ParameterlessTermLabel.SHORTCUT_EVALUATION_LABEL_NAME,
                new SingletonLabelFactory<>(
                    ParameterlessTermLabel.SHORTCUT_EVALUATION_LABEL)));
        result = result.prepend(new TermLabelConfiguration(
            ParameterlessTermLabel.UNDEFINED_VALUE_LABEL_NAME,
            new SingletonLabelFactory<>(ParameterlessTermLabel.UNDEFINED_VALUE_LABEL)));
        result = result.prepend(new TermLabelConfiguration(
            ParameterlessTermLabel.SELF_COMPOSITION_LABEL_NAME,
            new SingletonLabelFactory<>(ParameterlessTermLabel.SELF_COMPOSITION_LABEL)));
        result = result.prepend(
            new TermLabelConfiguration(ParameterlessTermLabel.POST_CONDITION_LABEL_NAME,
                new SingletonLabelFactory<>(ParameterlessTermLabel.POST_CONDITION_LABEL)));
        result = result.prepend(new TermLabelConfiguration(OriginTermLabel.NAME,
            new OriginTermLabelFactory(), originTermLabelPolicyList,
            null, null,
            null, null,
            originTermLabelRefactorings, null));

        result =
            result.prepend(new TermLabelConfiguration(DefinedSymbolsHandler.TRIGGER_LABEL.name(),
                new SingletonLabelFactory<>(DefinedSymbolsHandler.TRIGGER_LABEL)));

        return result;
    }

    @Override
    protected ImmutableSet<StrategyFactory> getStrategyFactories() {
        ImmutableSet<StrategyFactory> set = super.getStrategyFactories();
        set = set.add(getDefault());
        return set;
    }


    @Override
    protected ImmutableList<BuiltInRule> initBuiltInRules() {
        ImmutableList<BuiltInRule> builtInRules = super.initBuiltInRules();

        builtInRules = builtInRules.prepend(WhileInvariantRule.INSTANCE)
                .prepend(LoopScopeInvariantRule.INSTANCE)
                .prepend(BlockContractInternalRule.INSTANCE)
                .prepend(BlockContractExternalRule.INSTANCE)
                .prepend(LoopContractInternalRule.INSTANCE)
                .prepend(LoopContractExternalRule.INSTANCE)
                .prepend(UseDependencyContractRule.INSTANCE).prepend(getOneStepSimpilifier())
                .prepend(QueryExpand.INSTANCE).prepend(MergeRule.INSTANCE)
                .prepend(LoopApplyHeadRule.INSTANCE).prepend(JmlAssertRule.ASSERT_INSTANCE)
                .prepend(JmlAssertRule.ASSUME_INSTANCE)
                .prepend(SetStatementRule.INSTANCE)
                .prepend(ObserverToUpdateRule.INSTANCE);

        // contract insertion rule, ATTENTION: ProofMgt relies on the fact
        // that Contract insertion rule is the FIRST element of this list!
        builtInRules = builtInRules.prepend(UseOperationContractRule.INSTANCE);

        return builtInRules;
    }

    /**
     * <p>
     * Returns the {@link OneStepSimplifier} instance which should be used in this
     * {@link JavaProfile}. It is added to the build in rules via {@link #initBuiltInRules()}.
     * </p>
     * <p>
     * Sub profiles may exchange the {@link OneStepSimplifier} instance, for instance for site
     * proofs used in the symbolic execution tree extraction.
     * </p>
     *
     * @return The {@link OneStepSimplifier} instance to use.
     */
    public OneStepSimplifier getOneStepSimpilifier() {
        synchronized (this) {
            if (oneStepSimpilifier == null) {
                oneStepSimpilifier = new OneStepSimplifier();
            }
            return oneStepSimpilifier;
        }
    }

    /**
     * determines the justification of rule <code>r</code>. For a method contract rule it returns a
     * new instance of a {@link ComplexRuleJustification} otherwise the rule justification
     * determined by the super class is returned
     *
     * @param r the rule described above
     * @return justification for the given rule
     */
    @Override
    public RuleJustification getJustification(Rule r) {
        if (r instanceof ComplexJustificationable) {
            return new ComplexRuleJustificationBySpec();
        } else {
            return super.getJustification(r);
        }
    }


    /**
     * the default strategy factory to be used
     *
     * @return the default strategy factory
     */
    @Override
    public @Nullable StrategyFactory getDefaultStrategyFactory() {
        return DEFAULT;
    }

    /**
     * <p>
     * Returns the default instance of this class.
     * </p>
     * <p>
     * It is typically used in the {@link Thread} of the user interface. Other instances of this
     * class are typically only required to use them in different {@link Thread}s (not the UI
     * {@link Thread}).
     * </p>
     *
     * @param perms boolean to decide whether we use permissions
     * @return The default instance for usage in the {@link Thread} of the user interface.
     */
    public static synchronized JavaProfile getDefaultInstance(boolean perms) {
        if (!perms) {
            if (defaultInstance == null) {
                defaultInstance = new JavaProfile();
            }
            return defaultInstance;
        } else {
            if (defaultInstancePermissions == null) {
                defaultInstancePermissions = new JavaProfile(true);
            }
            return defaultInstancePermissions;
        }
    }

    public static synchronized JavaProfile getDefaultInstance() {
        return getDefaultInstance(false);
    }

    public boolean withPermissions() {
        return permissions;
    }

    /**
     * {@inheritDoc}
     */
    @Override
    public boolean isSpecificationInvolvedInRuleApp(RuleApp app) {
        return app instanceof LoopInvariantBuiltInRuleApp || app instanceof AbstractContractRuleApp
                || app instanceof AbstractAuxiliaryContractBuiltInRuleApp;
    }
}
