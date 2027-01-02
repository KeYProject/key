/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.gui.smt.settings;

import java.awt.*;
import javax.swing.*;

import de.uka.ilkd.key.gui.MainWindow;
import de.uka.ilkd.key.gui.settings.SettingsManager;
import de.uka.ilkd.key.gui.settings.SettingsPanel;
import de.uka.ilkd.key.gui.settings.SettingsProvider;
import de.uka.ilkd.key.settings.ProofDependentSMTSettings;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * @author Alexander Weigl
 * @version 1 (08.04.19)
 */
@NullMarked
class TranslationOptions extends SettingsPanel implements SettingsProvider {
    private static final long serialVersionUID = 7299370317491756605L;
    private static final String infoUseExplicitTypeHierarchy =
        """
                If this option is selected, the transitive inheritance between classes is modeled by assumptions.

                Example: Let A, B and C  be classes such that C extends B and B extends A.
                If the option is not selected, the following assumptions are added:
                \\forall x; (type_of_C(x)->type_of_B(x))
                \\forall x; (type_of_B(x)->type_of_A(x))
                If the option is selected, the following assumption is additionally added to the assumptions above:
                \\forall x; (type_of_C(x)->type_of_A(x))
                """;
    private static final String infoUseNullInstantiation =
        """
                At the moment this option has only effect on hierarchy assumptions regarding the null object.
                Example: Let A and B be classes.
                If the option is not selected, the type null is treated as a normal class. Consequently, the following assumptions are added:
                \\forall x; (type_of_Null(x)->type_of_A(x))
                \\forall x; (type_of_Null(x)->type_of_B(x))
                If the option is selected, those assumptions are instantiated with a concrete null object:
                type_of_A(null)
                type_of_B(null)""";
    private static final String infoUseBuiltInUniqueness =
        "Some solvers support the uniqueness of functions by built-in mechanisms. If this option is selected "
            + "those mechanisms are used, otherwise some assumptions are added by using normal FOL.\n"
            + "Note: The uniqueness of functions is needed for translating attributes and arrays.";
    private static final String infoUseUIMultiplication =
        """
                Some solvers support only simple multiplications. For example Yices supports only multiplications of type a*b where a or b must be a number.
                In order to support more complex multiplications, this option can be activated: If the solver does not support a certain kind of multiplication, the occurence of this multiplication is translated into the uninterpreted function mult. Furthermore some typical assumptions are added:
                \\forall x; mult(x,0)=0
                \\forall x; mult(0,x)=0
                \\forall x; mult(x,1)=x
                \\forall x; mult(1,x)=x
                \\forall x; \\forall y; mult(x,y)=mult(y,x)
                \\forall x; \\forall y; \\forall z; mult(mult(x,y),z)=mult(x,mult(y,z))
                \\forall x; \\forall y; mult(x,y)=0 -> (x=0|y=0)
                \\forall x; \\forall y; mult(x,y)=1 -> (x=1&y=1)
                Note:
                1. If this option is not selected, an exception is thrown in the case that a unsupported multiplication occurs.
                2. The translation makes the uninterpreted function mult unique, so that there cannot be any clashes with functions that are introduced by the user.""";
    private static final String infoUseConstantsForIntegers =
        """
                Some solvers support only a certain interval of integers (e.g. Simplify). If this option is activated, numbers that are not supported by the used solver are translated into uninterpreted constants. Furthermore  an asumption is added that states that the introduced constant is greater than the maximum of the supported numbers.

                Example: Assume that a solver supports numbers less or equal 10:
                The number 11 is translated into the constant c_11 and the assumption c_11>10 is introduced.

                Note: If this option is not selected, an exception is thrown in the case that a not supported number occurs.
                """;
    private final JCheckBox useExplicitTypeHierachy;
    private final JCheckBox useNullInstantiation;
    private final JCheckBox useBuiltInUniqueness;
    private final JCheckBox useUIMultiplication;
    private final JCheckBox useConstantsForIntegers;
    private final JSpinner minField;
    private final JSpinner maxField;
    private @Nullable ProofDependentSMTSettings settings;

    /**
     * The panel configures its header, description, check boxes, separator and number fields
     * while the receiver is still under initialization (EISOP initialization check); the
     * effects only take place after construction completes, suppressed with a scoped key.
     */
    @SuppressWarnings("nullness:method.invocation.invalid")
    public TranslationOptions() {
        setHeaderText(getDescription());
        useExplicitTypeHierachy = createUseExplicitTypeHierachy();
        useNullInstantiation = createNullInstantiation();
        useBuiltInUniqueness = createBuiltInUniqueness();
        useUIMultiplication = createUIMultiplication();
        addSeparator("Use constants for too big or too small integers.");
        useConstantsForIntegers = createConstantsForIntegers();
        minField = createMinField();
        maxField = createMaxField();

    }

    public void setSmtSettings(@Nullable ProofDependentSMTSettings settings) {
        this.settings = settings;
        if (settings == null) {
            setEnabled(false);
        } else {
            setEnabled(true);
            useExplicitTypeHierachy.setSelected(settings.isUseExplicitTypeHierarchy());
            useNullInstantiation.setSelected(settings.isUseNullInstantiation());
            useBuiltInUniqueness.setSelected(settings.isUseBuiltInUniqueness());
            useConstantsForIntegers.setSelected(settings.isUseConstantsForIntegers());
            minField.setValue(settings.getMinInteger());
            maxField.setValue(settings.getMaxInteger());
        }
    }

    protected JCheckBox createUseExplicitTypeHierachy() {
        return addCheckBox("Use an explicit type hierarchy.", infoUseExplicitTypeHierarchy, false,
            e -> updateUseExplicitTypeHierarchy());
    }

    protected JCheckBox createNullInstantiation() {
        return addCheckBox("Instantiate hierarchy assumptions if possible (recommended).",
            infoUseNullInstantiation, false,
            e -> updateUseNullInstantiation());
    }

    protected JCheckBox createBuiltInUniqueness() {
        return addCheckBox("Use built-in mechanism for uniqueness if possible.",
            infoUseBuiltInUniqueness, false,
            e -> updateUseBuiltInUniqueness());
    }

    protected JCheckBox createUIMultiplication() {
        return addCheckBox("Use uninterpreted multiplication if necessary.",
            infoUseUIMultiplication, false,
            e -> updateUseUIMultiplication());
    }

    private void updateUseExplicitTypeHierarchy() {
        ProofDependentSMTSettings current = settings;
        if (current == null) {
            // the check boxes are only enabled while settings are available
            throw new NullPointerException("No SMT settings to update.");
        }
        current.setUseExplicitTypeHierarchy(useExplicitTypeHierachy.isSelected());
    }

    private void updateUseNullInstantiation() {
        ProofDependentSMTSettings current = settings;
        if (current == null) {
            // the check boxes are only enabled while settings are available
            throw new NullPointerException("No SMT settings to update.");
        }
        current.setUseNullInstantiation(useNullInstantiation.isSelected());
    }

    private void updateUseBuiltInUniqueness() {
        ProofDependentSMTSettings current = settings;
        if (current == null) {
            // the check boxes are only enabled while settings are available
            throw new NullPointerException("No SMT settings to update.");
        }
        current.setUseBuiltInUniqueness(useBuiltInUniqueness.isSelected());
    }

    private void updateUseUIMultiplication() {
        ProofDependentSMTSettings current = settings;
        if (current == null) {
            // the check boxes are only enabled while settings are available
            throw new NullPointerException("No SMT settings to update.");
        }
        current.setUseUIMultiplication(useUIMultiplication.isSelected());
    }

    protected JSpinner createMaxField() {
        JSpinner max = addNumberField("Maximum", Integer.MIN_VALUE, Integer.MAX_VALUE, 1, "", e -> {
            if (settings != null) {
                settings.setMaxInteger(e.longValue());
            }
            long result = 0;
            if (maxField == null) {
                return;
            }
            try {
                result = (long) maxField.getValue();
                maxField.setForeground(Color.BLACK);
            } catch (Throwable ex) {
                maxField.setForeground(Color.RED);
            }
            ProofDependentSMTSettings current = settings;
            if (current == null) {
                // the number fields are only enabled while settings are available
                throw new NullPointerException("No SMT settings to update.");
            }
            current.setMaxInteger(result);
        });
        max.setValue(Integer.MAX_VALUE);
        return max;
    }

    protected JSpinner createMinField() {
        return addNumberField("Minimum", Integer.MIN_VALUE, Integer.MAX_VALUE, 1, "",
            val -> {
                ProofDependentSMTSettings current = settings;
                if (current == null) {
                    // the number fields are only enabled while settings are available
                    throw new NullPointerException("No SMT settings to update.");
                }
                current.setMinInteger(val.longValue());
            });
    }

    protected JCheckBox createConstantsForIntegers() {
        return addCheckBox("Active", infoUseConstantsForIntegers, false, e -> {
            ProofDependentSMTSettings current = settings;
            if (current == null) {
                // the check boxes are only enabled while settings are available
                throw new NullPointerException("No SMT settings to update.");
            }
            current.setUseConstantsForIntegers(useConstantsForIntegers.isSelected());
            maxField.setEnabled(useConstantsForIntegers.isSelected());
            minField.setEnabled(useConstantsForIntegers.isSelected());
        });
    }

    @Override
    public String getDescription() {
        return "SMT Translation (Old)";
    }

    @Override
    public JPanel getPanel(MainWindow window) {
        setSmtSettings(SettingsManager.getSmtPdSettings(window).clone());
        return this;
    }

    @Override
    public void applySettings(MainWindow window) {
        ProofDependentSMTSettings toCopy = settings;
        if (toCopy == null) {
            // the settings are always loaded into the panel before they can be applied
            throw new NullPointerException("No SMT settings to apply.");
        }
        // this value is edited in the taclet translation options, which have been applied before
        toCopy.setMaxGenericSorts(
            SettingsManager.getSmtPdSettings(window).getMaxGenericSorts());
        SettingsManager.applySmtPdSettings(window, toCopy);
    }
}
