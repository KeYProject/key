/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.settings;


import java.util.Properties;

import de.uka.ilkd.key.taclettranslation.assumptions.SupportedTaclets;

import org.jspecify.annotations.NullMarked;


@NullMarked
public class ProofDependentSMTSettings extends AbstractSettings {
    public static final String CATEGORY = "SMTSettings";

    public static final String EXPLICIT_TYPE_HIERARCHY = "explicitTypeHierarchy";
    public static final String INSTANTIATE_NULL_PREDICATES =
        "instantiateHierarchyAssumptions";
    public static final String MAX_GENERIC_SORTS = "maxGenericSorts";
    public static final String TACLET_SELECTION = "SelectedTaclets";
    public static final String USE_BUILT_IN_UNIQUENESS = "UseBuiltUniqueness";
    public static final String USE_UNINTERPRETED_MULTIPLICATION =
        "useUninterpretedMultiplication";
    public static final String USE_CONSTANTS_FOR_BIGSMALL_INTEGERS =
        "useConstantsForBigOrSmallIntegers";
    public static final String INTEGERS_MAXIMUM = "integersMaximum";
    public static final String INTEGERS_MINIMUM = "integersMinimum";
    public static final String INVARIANT_FORALL = "invariantForall";

    public static final String PROP_LEGACY_TRANSLATION = "legacyTranslation";
    private static final String PROP_SUPPORTED_TACLETS = "supportedTaclets";

    private boolean useExplicitTypeHierarchy = false;
    private boolean useNullInstantiation = true;
    private boolean useBuiltInUniqueness = false;
    private boolean useUIMultiplication = true;
    private boolean useConstantsForIntegers = true;
    private boolean invariantForall = false;
    private int maxGenericSorts = 2;
    private int maxInteger = 2147483645;
    private int minInteger = -2147483645;
    private boolean useLegacyTranslation = false;


    private SupportedTaclets supportedTaclets = SupportedTaclets.REFERENCE;

    /**
     * The reference-taclet selection is assigned via the setter while the receiver is still
     * under initialization (EISOP initialization check); safe here because the field it writes
     * is only read after construction, suppressed with a scoped key.
     */
    @SuppressWarnings("method.invocation.invalid")
    private ProofDependentSMTSettings() {
        setSupportedTaclets(SupportedTaclets.REFERENCE);
    }

    /**
     * The state copy is applied via the delegate while the receiver is still under
     * initialization (EISOP initialization check); safe here because {@link #copy} only
     * assigns fields from the fully-constructed {@code data}, suppressed with a scoped key.
     */
    @SuppressWarnings("method.invocation.invalid")
    private ProofDependentSMTSettings(ProofDependentSMTSettings data) {
        copy(data);
    }

    public void copy(ProofDependentSMTSettings data) {
        setSupportedTaclets(
            new SupportedTaclets(data.supportedTaclets.getNamesOfSelectedTaclets()));
        setUseExplicitTypeHierarchy(data.useExplicitTypeHierarchy);
        setUseNullInstantiation(data.useNullInstantiation);
        setMaxGenericSorts(data.maxGenericSorts);
        setUseBuiltInUniqueness(data.useBuiltInUniqueness);
        setUseUIMultiplication(data.useUIMultiplication);
        setUseConstantsForIntegers(data.useConstantsForIntegers);
        setMaxInteger(data.maxInteger);
        setMinInteger(data.minInteger);
        setInvariantForall(data.invariantForall);
    }


    /**
     * Takes over the stored values in which {@code edited} differs from {@code original}. The
     * other values are kept.
     *
     * @param original the settings before they were edited
     * @param edited the settings after they were edited
     */
    public void copyChanges(ProofDependentSMTSettings original, ProofDependentSMTSettings edited) {
        final Configuration before = new Configuration();
        original.writeSettings(before);
        final Configuration after = new Configuration();
        edited.writeSettings(after);

        final Configuration changes = new Configuration();
        for (var entry : after.getOrCreateSection(CATEGORY).getEntries()) {
            final String key = entry.getKey();
            if (!entry.getValue().equals(before.getOrCreateSection(CATEGORY).get(key))) {
                changes.getOrCreateSection(CATEGORY).set(key, entry.getValue());
            }
        }
        readSettings(changes);
    }

    private static final ProofDependentSMTSettings DEFAULT_DATA = new ProofDependentSMTSettings();

    public static ProofDependentSMTSettings getDefaultSettingsData() {
        return DEFAULT_DATA.clone();
    }


    @Override
    public ProofDependentSMTSettings clone() {
        return new ProofDependentSMTSettings(this);
    }


    // Legacy Properties-based Settings API: kept for loading .key/.props settings sections.
    @Override
    public void readSettings(Properties props) {
        var prefix = "[" + CATEGORY + "]";
        setUseExplicitTypeHierarchy(
            SettingsConverter.read(props, prefix + EXPLICIT_TYPE_HIERARCHY,
                useExplicitTypeHierarchy));
        setUseNullInstantiation(
            SettingsConverter.read(props, prefix + INSTANTIATE_NULL_PREDICATES,
                useNullInstantiation));
        setUseBuiltInUniqueness(
            SettingsConverter.read(props, prefix + USE_BUILT_IN_UNIQUENESS, useBuiltInUniqueness));
        setMaxGenericSorts(
            SettingsConverter.read(props, prefix + MAX_GENERIC_SORTS, maxGenericSorts));
        setUseUIMultiplication(
            SettingsConverter.read(props, prefix + USE_UNINTERPRETED_MULTIPLICATION,
                useUIMultiplication));
        setUseConstantsForIntegers(
            SettingsConverter.read(props, prefix + USE_CONSTANTS_FOR_BIGSMALL_INTEGERS,
                useConstantsForIntegers));

        setMaxInteger(SettingsConverter.read(props, prefix + INTEGERS_MAXIMUM, maxInteger));
        setMinInteger(SettingsConverter.read(props, prefix + INTEGERS_MINIMUM, minInteger));
        setInvariantForall(
            SettingsConverter.read(props, prefix + INVARIANT_FORALL, invariantForall));
        supportedTaclets.selectTaclets(SettingsConverter.read(props, prefix + TACLET_SELECTION,
            supportedTaclets.getNamesOfSelectedTaclets()));
    }

    // Legacy Properties-based Settings API: kept for loading .key/.props settings sections.
    @Override
    public void writeSettings(Properties props) {
        var prefix = "[" + CATEGORY + "]";
        SettingsConverter.store(props, prefix + EXPLICIT_TYPE_HIERARCHY, useExplicitTypeHierarchy);
        SettingsConverter.store(props, prefix + INSTANTIATE_NULL_PREDICATES, useNullInstantiation);
        SettingsConverter.store(props, prefix + MAX_GENERIC_SORTS, maxGenericSorts);
        SettingsConverter.store(props, prefix + TACLET_SELECTION,
            supportedTaclets.getNamesOfSelectedTaclets());
        SettingsConverter.store(props, prefix + USE_BUILT_IN_UNIQUENESS, useBuiltInUniqueness);
        SettingsConverter.store(props, prefix + USE_UNINTERPRETED_MULTIPLICATION,
            useUIMultiplication);
        SettingsConverter.store(props, prefix + USE_CONSTANTS_FOR_BIGSMALL_INTEGERS,
            useConstantsForIntegers);
        SettingsConverter.store(props, prefix + INTEGERS_MAXIMUM, maxInteger);
        SettingsConverter.store(props, prefix + INTEGERS_MINIMUM, minInteger);
        SettingsConverter.store(props, prefix + INVARIANT_FORALL, invariantForall);
    }

    @Override
    public void readSettings(Configuration props) {
        var section = props.getSection(CATEGORY);

        if (section == null)
            return;

        setUseExplicitTypeHierarchy(
            section.getBool(EXPLICIT_TYPE_HIERARCHY, useExplicitTypeHierarchy));
        setUseNullInstantiation(section.getBool(INSTANTIATE_NULL_PREDICATES, useNullInstantiation));
        setUseBuiltInUniqueness(section.getBool(USE_BUILT_IN_UNIQUENESS, useBuiltInUniqueness));
        setMaxGenericSorts(section.getInt(MAX_GENERIC_SORTS, maxGenericSorts));
        setUseUIMultiplication(
            section.getBool(USE_UNINTERPRETED_MULTIPLICATION, useUIMultiplication));
        setUseConstantsForIntegers(
            section.getBool(USE_CONSTANTS_FOR_BIGSMALL_INTEGERS, useConstantsForIntegers));
        setMaxInteger(section.getInt(INTEGERS_MAXIMUM, maxInteger));
        setMinInteger(section.getInt(INTEGERS_MINIMUM, minInteger));
        setInvariantForall(section.getBool(INVARIANT_FORALL, invariantForall));
        supportedTaclets.selectTaclets(
            section.getStringArray(TACLET_SELECTION, supportedTaclets.getNamesOfSelectedTaclets()));

    }

    @Override
    public void writeSettings(Configuration props) {
        props = props.getOrCreateSection(CATEGORY);
        props.set(EXPLICIT_TYPE_HIERARCHY, useExplicitTypeHierarchy);
        props.set(INSTANTIATE_NULL_PREDICATES, useNullInstantiation);
        props.set(MAX_GENERIC_SORTS, maxGenericSorts);
        props.set(TACLET_SELECTION, supportedTaclets.getNamesOfSelectedTaclets());
        props.set(USE_BUILT_IN_UNIQUENESS, useBuiltInUniqueness);
        props.set(USE_UNINTERPRETED_MULTIPLICATION, useUIMultiplication);
        props.set(USE_CONSTANTS_FOR_BIGSMALL_INTEGERS, useConstantsForIntegers);
        props.set(INTEGERS_MAXIMUM, maxInteger);
        props.set(INTEGERS_MINIMUM, minInteger);
        props.set(INVARIANT_FORALL, invariantForall);
    }

    public boolean isUseExplicitTypeHierarchy() {
        return useExplicitTypeHierarchy;
    }

    public void setUseExplicitTypeHierarchy(boolean useExplicitTypeHierarchy) {
        var old = this.useExplicitTypeHierarchy;
        this.useExplicitTypeHierarchy = useExplicitTypeHierarchy;
        firePropertyChange(EXPLICIT_TYPE_HIERARCHY, old, this.useExplicitTypeHierarchy);
    }

    public boolean isUseNullInstantiation() {
        return useNullInstantiation;
    }

    public void setUseNullInstantiation(boolean useNullInstantiation) {
        var old = this.useNullInstantiation;
        this.useNullInstantiation = useNullInstantiation;
        firePropertyChange(INSTANTIATE_NULL_PREDICATES, old, this.useNullInstantiation);
    }

    public boolean isUseBuiltInUniqueness() {
        return useBuiltInUniqueness;
    }

    public void setUseBuiltInUniqueness(boolean useBuiltInUniqueness) {
        var old = this.useBuiltInUniqueness;
        this.useBuiltInUniqueness = useBuiltInUniqueness;
        firePropertyChange(USE_BUILT_IN_UNIQUENESS, old, useBuiltInUniqueness);
    }

    public boolean isUseUIMultiplication() {
        return useUIMultiplication;
    }

    public void setUseUIMultiplication(boolean useUIMultiplication) {
        var old = this.useUIMultiplication;
        this.useUIMultiplication = useUIMultiplication;
        firePropertyChange(USE_UNINTERPRETED_MULTIPLICATION, old, useUIMultiplication);
    }

    public boolean isUseConstantsForIntegers() {
        return useConstantsForIntegers;
    }

    public void setUseConstantsForIntegers(boolean useConstantsForIntegers) {
        var old = this.useConstantsForIntegers;
        this.useConstantsForIntegers = useConstantsForIntegers;
        firePropertyChange(USE_CONSTANTS_FOR_BIGSMALL_INTEGERS, old, useConstantsForIntegers);
    }

    public boolean isInvariantForall() {
        return invariantForall;
    }

    public void setInvariantForall(boolean invariantForall) {
        var old = this.invariantForall;
        this.invariantForall = invariantForall;
        firePropertyChange(INVARIANT_FORALL, old, invariantForall);
    }

    public int getMaxGenericSorts() {
        return maxGenericSorts;
    }

    public void setMaxGenericSorts(int maxGenericSorts) {
        var old = this.maxGenericSorts;
        this.maxGenericSorts = maxGenericSorts;
        firePropertyChange(MAX_GENERIC_SORTS, old, maxGenericSorts);
    }

    public long getMaxInteger() {
        return maxInteger;
    }

    public void setMaxInteger(long maxInteger) {
        var old = this.maxInteger;
        this.maxInteger = (int) maxInteger;
        firePropertyChange(INTEGERS_MAXIMUM, old, maxInteger);
    }

    public long getMinInteger() {
        return minInteger;
    }

    public void setMinInteger(long minInteger) {
        var old = this.minInteger;
        this.minInteger = (int) minInteger;
        firePropertyChange(INTEGERS_MINIMUM, old, minInteger);
    }

    public SupportedTaclets getSupportedTaclets() {
        return supportedTaclets;
    }

    public void setSupportedTaclets(SupportedTaclets supportedTaclets) {
        var old = this.supportedTaclets;
        this.supportedTaclets = supportedTaclets;
        firePropertyChange(PROP_SUPPORTED_TACLETS, old, supportedTaclets);
    }

    public boolean isUseLegacyTranslation() {
        return useLegacyTranslation;
    }

    public void setUseLegacyTranslation(boolean useLegacyTranslation) {
        var old = this.useLegacyTranslation;
        this.useLegacyTranslation = useLegacyTranslation;
        firePropertyChange(PROP_LEGACY_TRANSLATION, old, useLegacyTranslation);
    }
}
