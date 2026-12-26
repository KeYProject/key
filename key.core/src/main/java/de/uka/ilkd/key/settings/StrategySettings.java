/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.settings;

import java.util.Objects;
import java.util.Properties;

import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.prover.impl.ApplyStrategy;
import de.uka.ilkd.key.strategy.JavaCardDLStrategyFactory;
import de.uka.ilkd.key.strategy.StrategyProperties;

import org.key_project.logic.Name;
import org.key_project.prover.engine.GoalChooser;
import org.key_project.prover.engine.StopCondition;
import org.key_project.prover.engine.impl.AppliedRuleStopCondition;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;


@NullMarked
public class StrategySettings extends AbstractSettings {
    public static final Logger LOGGER = LoggerFactory.getLogger(StrategySettings.class);

    public static final String CATEGORY = "Strategy";

    public static final String STRATEGY_KEY = "ActiveStrategy";
    public static final String STEPS_KEY = "MaximumNumberOfAutomaticApplications";
    public static final String TIMEOUT_KEY = "Timeout";
    private static final String PROP_STRATEGY_PROPERTIES = "strategyProperties";


    private static final int DEFAULT_MAX_STEPS = 10000;

    private @Nullable Name activeStrategy;

    /**
     * maximal number of automatic rule applications before an interaction is required
     */
    private int maxSteps = DEFAULT_MAX_STEPS;

    /**
     * maximal time in ms after which automatic rule application is aborted
     */
    private long timeout = -1;

    private StrategyProperties strategyProperties = new StrategyProperties();

    /**
     * An optional customized {@link StopCondition} which is used in an {@link ApplyStrategy}
     * instance to determine after each applied rule if more rules should be applied or not.
     */
    private @Nullable StopCondition<Goal> customApplyStrategyStopCondition;

    /**
     * An optional customized {@link GoalChooser} which is used in an {@link ApplyStrategy} instance
     * to select the next {@link Goal} to apply a rule on. If no one is defined the default one of
     * the {@link ApplyStrategy}, which is defined by the user interface, is used.
     */
    private @Nullable GoalChooser<Goal> customApplyStrategyGoalChooser;

    /**
     * returns the maximal amount of heuristics steps before a user interaction is required
     *
     * @return the maximal amount of heuristics steps before a user interaction is required
     */
    public int getMaxSteps() {
        return maxSteps;
    }

    /**
     * sets the maximal amount of heuristic steps before a user interaction is required
     *
     * @param mSteps maximal amount of heuristic steps
     */
    public void setMaxSteps(int mSteps) {
        var old = maxSteps;
        maxSteps = mSteps;
        firePropertyChange(STEPS_KEY, old, maxSteps);
    }

    /**
     * Get the name of the active strategy
     *
     * @return the name of the active strategy
     */
    public @Nullable Name getStrategy() {
        return activeStrategy;
    }

    /**
     * Set the name of the active strategy
     *
     * @param name the name of teh strategy
     */
    public void setStrategy(Name name) {
        var old = this.activeStrategy;
        activeStrategy = name;
        firePropertyChange(STRATEGY_KEY, old, activeStrategy);
    }

    /*
     * (non-Javadoc)
     *
     * @see de.uka.ilkd.key.gui.Settings#readSettings(java.util.Properties)
     */
    // Legacy Properties-based Settings API: kept for loading .key/.props settings sections.
    public void readSettings(Properties props) {
        String numString = props.getProperty("[" + CATEGORY + "]" + STEPS_KEY);
        String strategyString = props.getProperty("[" + CATEGORY + "]" + STRATEGY_KEY);
        String timeoutString = props.getProperty("[" + CATEGORY + "]" + TIMEOUT_KEY);

        long localTimeout = -1;
        int numSteps = DEFAULT_MAX_STEPS;

        if (numString != null) {
            try {
                numSteps = Integer.parseInt(numString);
            } catch (NumberFormatException e) {
                LOGGER.debug("StrategySettings: failure while converting the string "
                    + "with the allowed steps of heuristics applications to int."
                    + "Use default value 1000 instead."
                    + "\nThe String that has been tried to convert was {}", numString);
            }
        }

        if (timeoutString != null) {
            try {
                localTimeout = Long.parseLong(timeoutString);
            } catch (NumberFormatException e) {
                LOGGER.debug("StrategySettings: failure while converting the string "
                    + "with rule application timeout. "
                    + "\nThe String that has been tried to convert was {}", timeoutString);
            }
        }

        // set active strategy
        if (strategyString != null) {
            activeStrategy = new Name(strategyString);
        }

        // set strategy options
        setStrategyProperties(StrategyProperties.read(props));

        // set max steps
        setMaxSteps(validMaxSteps(numSteps));

        // set time out
        setTimeout(localTimeout);
    }

    /**
     * @param steps a step limit read from stored settings
     * @return the step limit, or the default if the stored one is negative
     */
    private static int validMaxSteps(int steps) {
        return steps < 0 ? DEFAULT_MAX_STEPS : steps;
    }

    private void setStrategyProperties(StrategyProperties props) {
        var old = strategyProperties;
        strategyProperties = props;
        firePropertyChange(PROP_STRATEGY_PROPERTIES, old, strategyProperties);
    }

    /*
     * (non-Javadoc)
     *
     * @see de.uka.ilkd.key.gui.Settings#writeSettings(java.util.Properties)
     */
    // Legacy Properties-based Settings API: kept for loading .key/.props settings sections.
    public void writeSettings(Properties props) {
        Name strategy = getStrategy();
        if (strategy == null) {
            // It would be better to return the name of the default factory defined by the profile
            // used by the proof
            // in which this strategy settings is used or just not to save the strategy because it
            // is
            // not defined.
            strategy = JavaCardDLStrategyFactory.NAME;
            setStrategy(strategy);
        }
        if (maxSteps < 0) {
            setMaxSteps(DEFAULT_MAX_STEPS);
        }
        props.setProperty("[" + CATEGORY + "]" + STRATEGY_KEY, strategy.toString());
        props.setProperty("[" + CATEGORY + "]" + STEPS_KEY, String.valueOf(getMaxSteps()));
        props.setProperty("[" + CATEGORY + "]" + TIMEOUT_KEY, String.valueOf(getTimeout()));
        strategyProperties.write(props);
    }

    @Override
    public void readSettings(Configuration props) {
        // getSection may return null when the "Strategy" section is absent; assign the parameter
        // only after the null check, since the parameter itself must stay non-null.
        @Nullable
        Configuration section = props.getSection(CATEGORY);
        if (section == null) {
            return;
        }
        props = section;

        try {
            setMaxSteps(validMaxSteps(props.getInt(STEPS_KEY)));
        } catch (NumberFormatException | NullPointerException e) {
            LOGGER.debug("StrategySettings: failure while converting the string "
                + "with the allowed steps of heuristics applications to int."
                + "Use default value 1000 instead."
                + "\nThe String that has been tried to convert was {}",
                String.valueOf(props.get(STEPS_KEY)));
        }

        try {
            setTimeout(props.getInt(TIMEOUT_KEY));
        } catch (NumberFormatException | NullPointerException e) {
            LOGGER.debug("StrategySettings: failure while converting the string "
                + "with rule application timeout. "
                + "\nThe String that has been tried to convert was {}",
                String.valueOf(props.get(TIMEOUT_KEY)));
        }

        // set active strategy
        var strategy = props.getString(STRATEGY_KEY);
        if (strategy != null) {
            activeStrategy = new Name(strategy);
        }

        setStrategyProperties(StrategyProperties.read(props));
    }

    @Override
    public void writeSettings(Configuration props) {
        props = props.getOrCreateSection(CATEGORY);
        Name strategy = getStrategy();
        if (strategy == null) {
            strategy = JavaCardDLStrategyFactory.NAME;
            setStrategy(strategy);
        }
        if (maxSteps < 0) {
            setMaxSteps(DEFAULT_MAX_STEPS);
        }

        props.set(STRATEGY_KEY, strategy.toString());
        props.set(STEPS_KEY, getMaxSteps());
        props.set(TIMEOUT_KEY, getTimeout());

        strategyProperties.write(props);
    }

    /**
     * returns a shallow copy of the strategy properties
     */
    public StrategyProperties getActiveStrategyProperties() {
        return strategyProperties.clone();
    }

    /**
     * Reads a single active strategy property without copying the whole map. Cheap enough to call
     * from the cost path, unlike {@link #getActiveStrategyProperties()}.
     *
     * @param key a strategy property key
     * @return the active value for {@code key}, or {@code null} if unset
     */
    public @Nullable String getActiveStrategyProperty(String key) {
        return strategyProperties.getProperty(key);
    }

    /**
     * sets the strategy properties if different from current ones
     */
    public void setActiveStrategyProperties(StrategyProperties p) {
        var old = this.strategyProperties;
        this.strategyProperties = p.clone();
        firePropertyChange(PROP_STRATEGY_PROPERTIES, old, this.strategyProperties);
    }

    /**
     * retrieves the time in ms after which automatic rule application shall be aborted (-1 disables
     * timeout)
     *
     * @return time in ms after which automatic rule application shall be aborted
     */
    public long getTimeout() {
        return timeout;
    }

    /**
     * sets the time after which automatic rule application shall be aborted (-1 disables timeout)
     *
     * @param timeout a long specifying the timeout in ms
     */
    public void setTimeout(long timeout) {
        var old = this.timeout;
        this.timeout = timeout;
        firePropertyChange(TIMEOUT_KEY, old, timeout);
    }

    /**
     * <p>
     * Returns the {@link StopCondition} to use in an {@link ApplyStrategy} instance to determine
     * after each applied rule if more rules should be applied or not.
     * </p>
     * <p>
     * By default is an {@link AppliedRuleStopCondition} used which stops the auto mode if the given
     * maximal number of rule applications or a defined timeout is reached. If a customized
     * implementation is defined for the current proof via
     * {@link #setCustomApplyStrategyStopCondition(StopCondition)} this instance is returned
     * instead.
     * </p>
     *
     * @return The {@link StopCondition} to use in an {@link ApplyStrategy} instance.
     */
    public StopCondition<Goal> getApplyStrategyStopCondition() {
        return Objects.requireNonNullElseGet(customApplyStrategyStopCondition,
            AppliedRuleStopCondition::new);
    }

    /**
     * Returns a customized {@link StopCondition} which is used in an {@link ApplyStrategy} to
     * determine after each applied rule if more rules should be applied or not.
     *
     * @return The customized {@link StopCondition} or {@code null} if the default one should be
     *         used.
     */
    public @Nullable StopCondition<Goal> getCustomApplyStrategyStopCondition() {
        return customApplyStrategyStopCondition;
    }

    /**
     * Defines the {@link StopCondition} which is used in an {@link ApplyStrategy} to determine
     * after each applied rule if more rules should be applied or not.
     *
     * @param customApplyStrategyStopCondition The customized {@link StopCondition} to use or
     *        {@code null} to use the default one.
     */
    public void setCustomApplyStrategyStopCondition(
            @Nullable StopCondition<Goal> customApplyStrategyStopCondition) {
        this.customApplyStrategyStopCondition = customApplyStrategyStopCondition;
    }

    /**
     * Returns the customized {@link GoalChooser} which is used in an {@link ApplyStrategy} instance
     * to select the next {@link Goal} to apply a rule on. If no one is defined the default one of
     * the {@link ApplyStrategy}, which is defined by the user interface, is used.
     *
     * @return The customized {@link GoalChooser} to use or {@code null} to use the default one of
     *         the {@link ApplyStrategy}.
     */
    public @Nullable GoalChooser<Goal> getCustomApplyStrategyGoalChooser() {
        return customApplyStrategyGoalChooser;
    }

    /**
     * Sets the customized {@link GoalChooser} which is used in an {@link ApplyStrategy} instance to
     * select the next {@link Goal} to apply a rule on. If no one is defined the default one of the
     * {@link ApplyStrategy}, which is defined by the user interface, is used.
     *
     * @param customGoalChooser The customized {@link GoalChooser} to use or {@code null} to use the
     *        default one of the {@link ApplyStrategy}.
     */
    public void setCustomApplyStrategyGoalChooser(GoalChooser<Goal> customGoalChooser) {
        this.customApplyStrategyGoalChooser = customGoalChooser;
    }
}
