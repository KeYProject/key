/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.init;

import de.uka.ilkd.key.logic.label.TermLabelManager;
import de.uka.ilkd.key.logic.label.TermLabelManager.TermLabelConfiguration;
import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.proof.io.RuleSourceFactory;
import de.uka.ilkd.key.proof.mgt.AxiomJustification;
import de.uka.ilkd.key.proof.mgt.RuleJustification;
import de.uka.ilkd.key.prover.impl.DefaultGoalChooserFactory;
import de.uka.ilkd.key.prover.impl.DepthFirstGoalChooserFactory;
import de.uka.ilkd.key.rule.BuiltInRule;
import de.uka.ilkd.key.rule.Rule;
import de.uka.ilkd.key.rule.Taclet;
import de.uka.ilkd.key.strategy.StrategyFactory;

import org.key_project.logic.Name;
import org.key_project.prover.engine.GoalChooserFactory;
import org.key_project.util.collection.DefaultImmutableSet;
import org.key_project.util.collection.ImmutableList;
import org.key_project.util.collection.ImmutableSet;

import org.jspecify.annotations.NonNull;
import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

// AbstractProfile specializes Profile's generically-declared goal-chooser builders to
// Proof/Goal; the resulting unchecked-override warnings cannot be suppressed on the methods
// (see the analogous note on Taclet), hence the class-level suppression.
@SuppressWarnings("unchecked")
@NullMarked
public abstract class AbstractProfile implements Profile {
    /**
     * The default profile which is used if no profile is defined in custom problem files (loaded
     * via {@link KeYUserProblemFile}).
     */
    private static Profile defaultProfile = JavaProfile.getDefaultInstance();

    private final RuleCollection standardRules;

    private final ImmutableSet<StrategyFactory> strategies;

    private final ImmutableSet<String> supportedGC;
    private final ImmutableSet<GoalChooserFactory<Goal>> supportedGCB;

    private GoalChooserFactory<Goal> prototype;

    private TermLabelManager termLabelManager;

    private static ImmutableSet<String> extractNames(
            ImmutableSet<GoalChooserFactory<Goal>> supportedGCB) {

        ImmutableSet<String> result = DefaultImmutableSet.nil();

        for (var goalChooserBuilder : supportedGCB) {
            result = result.add(goalChooserBuilder.name());
        }

        return result;
    }

    /**
     * The label manager is configured via {@code initTermLabelManager()} at the end of the
     * constructor, but the possibly-overridden helper call cannot be verified by the initialization
     * check; the difference is suppressed with a scoped key.
     * <p>
     * The rule/strategy/goal-chooser initialization calls ({@link #initBuiltInRules()}, {@link
     * #getStrategyFactories()}, {@link #computeSupportedGoalChooserBuilder()}, {@link
     * #getDefaultGoalChooserBuilder()}, {@link #initTermLabelManager()}) operate on {@code this}
     * while the receiver is still under initialization (EISOP initialization check); safe here
     * because each result is only assigned to its final field, suppressed with a scoped key.
     */
    @SuppressWarnings({ "NullAway", "initialization.fields.uninitialized",
        "method.invocation.invalid" })
    protected AbstractProfile(String standardRuleFilename) {
        final var ruleSource = RuleSourceFactory.fromDefaultLocation(standardRuleFilename);
        standardRules = new RuleCollection(ImmutableList.of(ruleSource), initBuiltInRules());
        strategies = getStrategyFactories();
        // NPEs in tests revealed that strategies could contain null elements
        assert !strategies.contains(null);
        this.supportedGCB = computeSupportedGoalChooserBuilder();
        this.supportedGC = extractNames(supportedGCB);
        this.prototype = getDefaultGoalChooserBuilder();
        assert (this.prototype != null);
        initTermLabelManager();
    }

    protected ImmutableSet<GoalChooserFactory<Goal>> computeSupportedGoalChooserBuilder() {
        return DefaultImmutableSet.<GoalChooserFactory<Goal>>nil()
                .add(new DefaultGoalChooserFactory())
                .add(new DepthFirstGoalChooserFactory());
    }

    /**
     * Initializes the {@link TermLabelManager}.
     */
    protected void initTermLabelManager() {
        this.termLabelManager = new TermLabelManager(computeTermLabelConfiguration());
    }

    /**
     * Computes the {@link TermLabelConfiguration} to use in this {@link Profile}.
     *
     * @return The {@link TermLabelConfiguration} to use in this {@link Profile}.
     */
    protected abstract ImmutableList<TermLabelConfiguration> computeTermLabelConfiguration();

    @Override
    public RuleCollection getStandardRules() {
        return standardRules;
    }

    protected ImmutableSet<StrategyFactory> getStrategyFactories() {
        return DefaultImmutableSet.nil();
    }

    protected ImmutableList<BuiltInRule> initBuiltInRules() {
        return ImmutableList.nil();
    }


    @Override
    public ImmutableSet<StrategyFactory> supportedStrategies() {
        return strategies;
    }

    @Override
    public boolean supportsStrategyFactory(Name strategy) {
        return getStrategyFactory(strategy) != null;
    }

    @Override
    public @Nullable StrategyFactory getStrategyFactory(Name n) {
        for (StrategyFactory sf : getStrategyFactories()) {
            if (sf.name().equals(n)) {
                return sf;
            }
        }
        return null;
    }

    /**
     * returns the names of the supported goal chooser builders
     */
    @Override
    public ImmutableSet<String> supportedGoalChoosers() {
        return supportedGC;
    }

    /**
     * returns the default builder for a goal chooser
     *
     * @return this implementation returns a new instance of {@link DefaultGoalChooserFactory}
     */
    @Override
    public GoalChooserFactory<@NonNull Goal> getDefaultGoalChooserBuilder() {
        return new DefaultGoalChooserFactory();
    }

    /**
     * sets the user selected goal chooser builder to be used as prototype
     *
     * @throws IllegalArgumentException if a goal chooser of the given name is not supported
     */
    @Override
    public void setSelectedGoalChooserBuilder(String name) {
        final GoalChooserFactory<Goal> builder = lookupGC(name);

        if (builder == null) {
            throw new IllegalArgumentException(
                "Goal chooser:" + name + " is not supported by this profile.");
        }

        this.prototype = builder;
    }

    /**
     * looks up the demanded goal chooser is supported and returns a new instance if possible
     * otherwise <code>null</code> is returned
     *
     * @param name the String with the goal choosers name
     * @return a new instance of the builder or <code>null</code> if the demanded chooser is not
     *         supported
     */
    // null means "not applicable" here
    @SuppressWarnings({ "NullAway", "return.type.incompatible" })
    public GoalChooserFactory<Goal> lookupGC(String name) {
        for (var supprotedGCB : supportedGCB) {
            if (supprotedGCB.name().equals(name)) {
                return supprotedGCB.copy();
            }
        }
        return null;
    }

    /**
     * returns a copy of the selected goal chooser builder
     */
    @Override
    public GoalChooserFactory<@NonNull Goal> getSelectedGoalChooserBuilder() {
        return prototype.copy();
    }

    /**
     * any standard rule has is by default justified by an axiom rule justification
     *
     * @return the justification for the standard rules
     */
    @Override
    public RuleJustification getJustification(Rule r) {
        if (r instanceof Taclet) {
            return ((Taclet) r).getRuleJustification();
        } else {
            return AxiomJustification.INSTANCE;
        }
    }


    @Override
    public String getInternalClassDirectory() {
        return "";
    }


    @Override
    public String getInternalClasslistFilename() {
        return "JAVALANG.TXT";
    }

    /**
     * Returns the default profile which is used if no profile is defined in custom problem files
     * (loaded via {@link KeYUserProblemFile}).
     *
     * @return The default profile which is used if no profile is defined in custom problem files
     *         (loaded via {@link KeYUserProblemFile}).
     */
    public static Profile getDefaultProfile() {
        return defaultProfile;
    }

    /**
     * Sets the default profile which is used if no profile is defined in custom problem files
     * (loaded via {@link KeYUserProblemFile}).
     *
     * @param defaultProfile The default profile which is used if no profile is defined in custom
     *        problem files (loaded via {@link KeYUserProblemFile}).
     */
    public static void setDefaultProfile(Profile defaultProfile) {
        assert defaultProfile != null;
        AbstractProfile.defaultProfile = defaultProfile;
    }

    @Override
    public TermLabelManager getTermLabelManager() {
        return termLabelManager;
    }
}
