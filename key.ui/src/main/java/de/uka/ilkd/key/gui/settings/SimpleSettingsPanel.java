/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.gui.settings;

import java.awt.*;
import java.text.Format;
import java.util.Objects;
import javax.swing.*;
import javax.swing.event.ChangeEvent;
import javax.swing.event.ChangeListener;
import javax.swing.event.DocumentEvent;
import javax.swing.event.DocumentListener;
import javax.swing.text.JTextComponent;

import de.uka.ilkd.key.gui.colors.ColorSettings;
import de.uka.ilkd.key.gui.fonticons.FontAwesomeSolid;
import de.uka.ilkd.key.gui.fonticons.IconFontProvider;
import de.uka.ilkd.key.gui.fonticons.IconProvider;

import org.key_project.util.java.StringUtil;

import org.jspecify.annotations.NonNull;
import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

/**
 * A simple panel for using inside of the {@link SettingsUi}.
 * <p>
 * This panel provides a header and center pane.
 * <p>
 * The header already contains a two labels {@link #lblHead} and {@link #lblSubhead} with
 * appropriate fonts.
 * <p>
 * The {@link #pCenter} can be used to add create a settings dialog.
 * <p>
 * Holds various factory methods for creating input components which can be validated.
 *
 * @author weigl
 */
@NullMarked
public class SimpleSettingsPanel extends JPanel {

    private static final Logger LOGGER = LoggerFactory.getLogger(SimpleSettingsPanel.class);
    private static final ColorSettings.ColorProperty COLOR_ERROR =
        ColorSettings.define("SETTINGS_TEXTFIELD_ERROR",
            "Color for marking errornous textfields in settings dialog", new Color(200, 100, 100));
    public static final String SAVED_BACKGROUND_COLOR = "saved_background_color";
    private static final IconProvider HELP_ICON =
        new IconFontProvider(FontAwesomeSolid.QUESTION_CIRCLE, Color.black, Color.white);

    protected final Box pNorth = new Box(BoxLayout.Y_AXIS);
    protected final JPanel pCenter = new JPanel();
    protected final JLabel lblHead = new JLabel();
    protected final JLabel lblSubhead = new JLabel();

    protected SimpleSettingsPanel() {
        setLayout(new BorderLayout());

        pNorth.setBorder(BorderFactory.createEmptyBorder(5, 5, 5, 5));
        // pNorth.setBackground(Color.WHITE);
        pNorth.setOpaque(true);

        Font headFont = lblHead.getFont();
        if (headFont == null) {
            // a realized label always has a font
            throw new NullPointerException("No header font available.");
        }
        lblHead.setFont(headFont.deriveFont(16f).deriveFont(Font.BOLD));
        pNorth.add(lblHead);
        pNorth.add(lblSubhead);
        pNorth.add(new JSeparator());
        add(pNorth, BorderLayout.NORTH);
        JScrollPane scrollPane = new JScrollPane(pCenter);
        scrollPane.getHorizontalScrollBar().setUnitIncrement(10);
        scrollPane.getVerticalScrollBar().setUnitIncrement(10);
        add(scrollPane, BorderLayout.CENTER);
    }

    public void setHeaderText(String text) {
        lblHead.setText(text);
    }

    public void setSubHeaderText(String text) {
        lblSubhead.setText(text);
    }

    protected void demarkComponentAsErrornous(JComponent component) {
        Object col = component.getClientProperty(SAVED_BACKGROUND_COLOR);
        if (col instanceof Color) {
            component.setBackground((Color) col);
        }
    }

    protected void markComponentAsErrornous(JComponent component, @Nullable String error) {
        component.putClientProperty(SAVED_BACKGROUND_COLOR, component.getBackground());
        component.setBackground(COLOR_ERROR.get());
        if (error != null) {
            // a null message keeps any previously set tool tip; only the background marks the error
            component.setToolTipText(error);
        }
    }

    protected JCheckBox createCheckBox(String title, boolean value,
            final @Nullable Validator<Boolean> validator) {
        JCheckBox checkBox = new JCheckBox(title, value);
        checkBox.addActionListener(e -> {
            try {
                if (validator != null) {
                    validator.validate(checkBox.isSelected());
                }
                demarkComponentAsErrornous(checkBox);
            } catch (Exception ex) {
                markComponentAsErrornous(checkBox, ex.getMessage());
            }
        });
        return checkBox;
    }

    protected JScrollPane createTextArea(String text, @Nullable Validator<String> validator) {
        JTextArea area = new JTextArea(text);
        area.setRows(5);
        area.getDocument().addDocumentListener(new DocumentValidatorAdapter(area, validator));
        return new JScrollPane(area);
    }

    protected JTextArea createTextAreaWithoutScroll(String text,
            @Nullable Validator<String> validator) {
        JTextArea area = new JTextArea(text);
        area.setRows(5);
        area.getDocument().addDocumentListener(new DocumentValidatorAdapter(area, validator));
        return area;
    }

    protected JTextField createTextField(String text, final @Nullable Validator<String> validator) {
        JTextField field = new JTextField(text);
        field.getDocument().addDocumentListener(new DocumentValidatorAdapter(field, validator));
        return field;
    }

    protected JFormattedTextField createNumberFormattedTextField(Format format,
            final @Nullable Validator<String> validator) {
        JFormattedTextField field = new JFormattedTextField(format);
        field.getDocument().addDocumentListener(new DocumentValidatorAdapter(field, validator));
        return field;
    }

    /**
     * Create a new JSpinner for numbers in [min, max] using the given step size for its arrow
     * buttons. The min and max values have to be comparable and min will be set as the initial
     * value, so it has to be subclassing the Number class, in order to be handled correctly by the
     * SpinnerNumberModel. Note that min will also determine the Number class into which the
     * JSpinner's NumberFormatter will format entered Strings (see
     * {@link javax.swing.text.NumberFormatter#stringToValue(String)}). Entered values have to be
     * Numbers, otherwise the Number-Validator will fail.
     *
     * @param min
     *        the minimum value of the JSpinner
     * @param max
     *        the maximum value of the JSpinner
     * @param step
     *        the step size of the JSpinner
     * @param validator
     *        a validator used to check the entered values for additional restrictions
     * @return the created JSpinner
     * @param <T>
     *        the class of the minimum value
     */
    protected <T extends Number & Comparable<T>> JSpinner createNumberTextField(T min,
            Comparable<T> max, Number step, final @Nullable Validator<Number> validator) {
        SpinnerModel spinnerModel = new SpinnerNumberModel(min, min, max, step);
        return createNumberTextField(spinnerModel, validator);
    }

    protected JSpinner createNumberTextField(SpinnerModel model,
            final @Nullable Validator<Number> validator) {
        // create a new spinner that delegates background color changes/requests to its TextField
        JSpinner spinner = new JSpinner(model) {
            @Override
            // Swing resets the background to the look-and-feel default when {@code null} is
            // passed
            public void setBackground(@Nullable Color bg) {
                JSpinner.DefaultEditor editor = (JSpinner.DefaultEditor) getEditor();
                editor.getTextField().setBackground(bg);
            }

            @Override
            public Color getBackground() {
                JSpinner.DefaultEditor editor = (JSpinner.DefaultEditor) getEditor();
                return Objects.requireNonNull(editor.getTextField().getBackground(),
                    "text field background");
            }
        };
        // spinner.setBackground(Color.WHITE); // without this, the background would be gray ...
        spinner.addChangeListener(new ValidatorSpinnerAdapter<>(spinner, validator));
        return spinner;
    }

    public static JLabel createHelpLabel(@Nullable String s) {
        if (s == null || s.isEmpty()) {
            s = "";
        } else {
            s = createHtmlText(s);
        }

        JLabel infoButton = new JLabel(HELP_ICON.get(16f));
        infoButton.setToolTipText(s);
        return infoButton;
    }

    public static @NonNull String createHtmlText(String s) {
        String brokenLines = StringUtil.wrapLines(s);
        s = "<html>"
            + brokenLines.replace("<", "&lt;").replace(">", "&gt;").replace("\n", "<br>");
        return s;
    }

    public static JLabel createHelpTextLabel(@Nullable String s) {
        if (s == null || s.isEmpty()) {
            s = "";
        }
        if (s.contains("\n")) {
            s = s.substring(0, s.indexOf('\n'));
        }

        JLabel infoButton = new JLabel(s);
        Font infoFont = infoButton.getFont();
        if (infoFont == null) {
            // a newly created label is never realized without a font
            throw new NullPointerException("No label font available.");
        }
        infoButton.setFont(infoFont.deriveFont(10f));
        infoButton.setBackground(Color.orange);
        return infoButton;
    }

    public static JButton createHelpButton(Runnable callback) {
        var infoButton = new JButton(HELP_ICON.get(16f));
        infoButton.setToolTipText("Open online help...");
        infoButton.addActionListener(e -> callback.run());
        return infoButton;
    }

    @SuppressWarnings("unchecked")
    private class ValidatorSpinnerAdapter<T> implements ChangeListener {
        private final @Nullable Validator<T> validator;
        private final JSpinner model;

        public ValidatorSpinnerAdapter(JSpinner model, @Nullable Validator<T> validator) {
            this.model = model;
            this.validator = validator;
        }

        @Override
        public void stateChanged(ChangeEvent e) {
            Object current = model.getValue();
            try {
                if (validator != null) {
                    // This typecast will lead to an exception if the model's value is not of
                    // (a subclass of) class T.
                    validator.validate((T) current);
                }
                demarkComponentAsErrornous(model);
            } catch (Exception ex) {
                String message = ex.getMessage();
                if (message != null) {
                    LOGGER.error(message);
                }
                markComponentAsErrornous(model, message);
            }
        }
    }

    private class DocumentValidatorAdapter implements DocumentListener {
        private final JTextComponent field;
        private final @Nullable Validator<String> validator;

        private DocumentValidatorAdapter(JTextComponent field,
                @Nullable Validator<String> validator) {
            this.field = field;
            this.validator = validator;
        }

        @Override
        public void removeUpdate(DocumentEvent e) {
            update();
        }

        @Override
        public void insertUpdate(DocumentEvent e) {
            update();
        }

        @Override
        public void changedUpdate(DocumentEvent e) {
            update();
        }

        void update() {
            try {
                if (validator != null) {
                    validator.validate(field.getText());
                }
                demarkComponentAsErrornous(field);
            } catch (Exception ex) {
                markComponentAsErrornous(field, ex.getMessage());
            }
        }
    }
}
