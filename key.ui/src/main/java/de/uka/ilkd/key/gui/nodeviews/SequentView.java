/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.gui.nodeviews;

import java.awt.*;
import java.awt.event.MouseEvent;
import java.util.*;
import javax.swing.*;
import javax.swing.text.BadLocationException;
import javax.swing.text.DefaultHighlighter;
import javax.swing.text.DefaultHighlighter.DefaultHighlightPainter;
import javax.swing.text.Highlighter;
import javax.swing.text.Highlighter.HighlightPainter;
import javax.swing.text.JTextComponent;
import javax.swing.text.html.HTMLDocument;

import de.uka.ilkd.key.gui.MainWindow;
import de.uka.ilkd.key.gui.colors.ColorSettings;
import de.uka.ilkd.key.gui.configuration.Config;
import de.uka.ilkd.key.gui.configuration.ConfigChangeAdapter;
import de.uka.ilkd.key.gui.configuration.ConfigChangeListener;
import de.uka.ilkd.key.gui.extension.api.KeYGuiExtension;
import de.uka.ilkd.key.gui.extension.impl.KeYGuiExtensionFacade;
import de.uka.ilkd.key.gui.notification.events.GeneralFailureEvent;
import de.uka.ilkd.key.gui.utilities.Cached;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.pp.*;
import de.uka.ilkd.key.proof.Node;
import de.uka.ilkd.key.settings.ProofIndependentSettings;
import de.uka.ilkd.key.settings.ViewSettings;
import de.uka.ilkd.key.util.DoNothingCaret;

import org.key_project.logic.PosInTerm;
import org.key_project.prover.sequent.FormulaChangeInfo;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.prover.sequent.Sequent;
import org.key_project.prover.sequent.SequentFormula;
import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

/*
 * Parent class of CurrentGoalView and InnerNodeView.
 */
@NullMarked
public abstract class SequentView extends JEditorPane {
    private static final Logger LOGGER = LoggerFactory.getLogger(SequentView.class);

    public static final ColorSettings.ColorProperty PERMANENT_HIGHLIGHT_COLOR =
        ColorSettings.define("[currentGoal]permaHighlight",
            "",
            new Color(110, 85, 181, 76),
            new Color(210, 185, 201, 200));

    public static final ColorSettings.ColorProperty DEFAULT_HIGHLIGHT_COLOR =
        ColorSettings.define("[currentGoal]defaultHighlight", "",
            new Color(70, 100, 170, 76),
            new Color(140, 200, 255, 180));

    public static final ColorSettings.ColorProperty ADDITIONAL_HIGHLIGHT_COLOR =
        ColorSettings.define("[currentGoal]addtionalHighlight", "",
            new Color(0, 0, 0, 38),
            new Color(240, 220, 255, 180));

    public static final ColorSettings.ColorProperty UPDATE_HIGHLIGHT_COLOR =
        ColorSettings.define("[currentGoal]updateHighlight", "",
            new Color(0, 150, 130, 38),
            new Color(0, 150, 130, 255));

    public static final ColorSettings.ColorProperty DND_HIGHLIGHT_COLOR =
        ColorSettings.define("[currentGoal]dndHighlight", "", new Color(0, 150, 130, 255));

    public static final ColorSettings.ColorProperty HEATMAP_COLOR = ColorSettings.define(
        "[Heatmap]basecolor", "Base color of the heatmap. Other colors are derived from this one.",
        new Color(252, 202, 80));

    public static final ColorSettings.ColorProperty MOUSE_SELECTION_COLOR = ColorSettings.define(
        "[currentGoal]mouseSelectionColor", "Color of the mouse selection in the sequent view.",
        new Color(230, 230, 230, 255));

    protected static Color INACTIVE_BACKGROUND_COLOR = UIManager.getColor("Panel.background");

    private static final HighlightPainter MOUSE_SELECTION_PAINTER =
        new DefaultHighlightPainter(MOUSE_SELECTION_COLOR.get());

    // maximum opacity of heatmap color
    private static final float HEATMAP_DEFAULT_START_OPACITY = .7f;
    public static final String PROP_LAST_MOUSE_POSITION = "lastMousePosition";
    public static final Point OUTSIDE_MOUSE_POSITION = new Point(-1, -1);

    private final MainWindow mainWindow;

    private final Cached<String, @Nullable Void> setTextCache;

    public MainWindow getMainWindow() {
        return mainWindow;
    }

    /**
     * The current line width. Static declaration for this prevents constructors from using
     * lineWidth 0.
     */
    private static int lineWidth;

    public static void setLineWidth(int i) {
        if (i != 0) {
            lineWidth = i;
        }
    }

    public static int getLineWidth() {
        return lineWidth;
    }

    public VisibleTermLabels getVisibleTermLabels() {
        return mainWindow.getVisibleTermLabels();
    }

    private final ConfigChangeListener configChangeListener;
    protected SequentPrintFilter filter;
    private @Nullable SequentViewLogicPrinter printer;
    public boolean refreshHighlightning = true;

    // the default tag of the highlight
    private Object defaultHighlight;

    // the current tag of the highlight
    private Object currentHighlight;

    // an additional highlight to mark the first active java statement
    private Object additionalJavaHighlight;

    /*
     * Store highlights in a HashMap in order to prevent duplicate highlights.
     */
    private final HashMap<Color, HighlightPainter> color2Highlight = new LinkedHashMap<>();

    /**
     * The last observed mouse position for which a highlight was created.
     * <code>OUTSIDE_MOUSE_POSITION</code> means no highlight is applied.
     */
    private Point lastMousePosition = OUTSIDE_MOUSE_POSITION;

    private final SequentViewInputListener sequentViewInputListener;

    private @Nullable Object userSelectionHighlight = null;
    private @Nullable Range userSelectionHighlightRange = null;
    private @Nullable PosInSequent userSelectionHighlightPis = null;

    /**
     * The window configuration below operates on {@code this} while the receiver is still under
     * initialization (EISOP initialization check): the method calls and the {@code this}-passing
     * constructor arguments only take effect after construction completes or are deferred into
     * listeners, suppressed with scoped keys.
     */
    @SuppressWarnings({ "nullness:method.invocation.invalid",
        "nullness:argument.type.incompatible", "nullness:assignment.type.incompatible" })
    protected SequentView(MainWindow mainWindow) {
        this.mainWindow = mainWindow;

        filter = new IdentitySequentPrintFilter();
        setTextCache = new Cached<String, @Nullable Void>((String text) -> {
            setText(text);
            return null;
        });

        Services services = mainWindow.getMediator().getServices();
        if (services == null) {
            // KeY always registers services on its mediator during startup; a missing one is an
            // inconsistent state in which the previous code crashed with an NPE
            throw new NullPointerException("KeYMediator has no Services for the sequent view.");
        }
        printer = SequentViewLogicPrinter.positionPrinter(
            mainWindow.getMediator().getNotationInfo(), services,
            mainWindow.getVisibleTermLabels());

        setContentType("text/html");
        updateUI();

        configChangeListener = new ConfigChangeAdapter(this);
        Config.DEFAULT.addConfigChangeListener(configChangeListener);
        setEditable(false);
        setFont();

        sequentViewInputListener = new SequentViewInputListener(this);
        addMouseMotionListener(sequentViewInputListener);
        addMouseListener(sequentViewInputListener);

        // sets the painter for the highlighting
        setHighlighter(new DefaultHighlighter());
        additionalJavaHighlight = createColorHighlight(ADDITIONAL_HIGHLIGHT_COLOR.get());
        defaultHighlight = createColorHighlight(DEFAULT_HIGHLIGHT_COLOR.get());
        currentHighlight = defaultHighlight;

        // add a SeqViewChangeListener to this component
        SequentViewChangeListener changeListener = new SequentViewChangeListener(this);
        addComponentListener(changeListener);
        addPropertyChangeListener("font", changeListener);
        addHierarchyBoundsListener(changeListener);

        // Register tooltip
        setToolTipText("");

        KeYGuiExtensionFacade.installKeyboardShortcuts(getMainWindow().getMediator(), this,
            KeYGuiExtension.KeyboardShortcuts.SEQUENT_VIEW);

        // MU 2024: The (colourless) mouse selection would sometimes get in the way of the other
        // highlights. This disables the caret altogether.
        setCaret(DoNothingCaret.INSTANCE);
    }

    public final void setFont() {
        Font myFont = UIManager.getFont(Config.KEY_FONT_SEQUENT_VIEW);
        if (myFont != null) {
            putClientProperty(HONOR_DISPLAY_PROPERTIES, Boolean.TRUE);
            setFont(myFont);
        } else {
            LOGGER.debug("KEY_FONT_SEQUENT_VIEW not available. Use standard font.");
        }
    }

    public void unregisterListener() {
        Config.DEFAULT.removeConfigChangeListener(configChangeListener);
    }

    /**
     * {@code JComponent.getToolTipText(MouseEvent)} may legitimately return {@code null} per its
     * Javadoc contract; the annotated JDK shipped with the nullness checker declares a non-null
     * return type, so the {@code @Nullable} override needs a scoped suppression.
     */
    @SuppressWarnings("nullness:override.return.invalid")
    @Override
    public @Nullable String getToolTipText(MouseEvent event) {
        if (!ProofIndependentSettings.DEFAULT_INSTANCE.getViewSettings()
                .isShowSequentViewTooltips()) {
            return null;
        }

        PosInSequent pis = getPosInSequent(event.getPoint());

        String text = "";

        if (pis != null && !pis.isSequent()) {
            PosInOccurrence posInOccurrence = pis.getPosInOccurrence();
            if (posInOccurrence != null) {
                var term = posInOccurrence.subTerm();
                String operator = term.op().getClass().getSimpleName() + " (" + term.op() + ")";
                text += "<b>Operator:</b> " + operator;
                text += "<br><b>Sort</b>: " + term.sort();
            }
        }

        StringJoiner extensionStr = new StringJoiner("<hr>", "<hr>", "");
        extensionStr.setEmptyValue("");
        if (pis != null) {
            KeYGuiExtensionFacade.getTooltipStrings(getMainWindow(), pis).stream()
                    .filter(s -> !s.isEmpty()).forEach(extensionStr::add);
        }
        text += extensionStr;

        if (text.isEmpty()) {
            return null;
        } else {
            return "<html>" + text + "</html>";
        }
    }

    @Override
    public void addNotify() {
        super.addNotify();
        Config.DEFAULT.addConfigChangeListener(configChangeListener);
        updateUI();
    }

    @Override
    public void removeNotify() {
        super.removeNotify();
        unregisterListener();
    }

    /**
     * Dispose this SequentView.
     * Before calling this method, the view should be removed from the UI.
     */
    // GeneralFailureEvent remains in use here (its successor IssueDialog has a different API)
    @SuppressWarnings("deprecation")
    public void dispose() {
        try {
            unregisterListener();
            printer = null;
        } catch (Throwable e) {
            String message = e.getMessage();
            mainWindow.notify(new GeneralFailureEvent(message == null ? "Error" : message));
        }
    }

    public void removeHighlight(Object highlight) {
        getHighlighter().removeHighlight(highlight);
    }

    /**
     * highlights the elements in the given range using the specified highlighter
     *
     * @param range the Range to be highlighted
     * @param highlighter the Object painting the highlight
     */
    public void paintHighlight(@Nullable Range range, Object highlighter) {
        try {
            if (range != null) {
                getHighlighter().changeHighlight(highlighter, range.start(), range.end());
            } else {
                getHighlighter().changeHighlight(highlighter, 0, 0);
            }
        } catch (BadLocationException badLocation) {
            LOGGER.warn("SequentView tried to highlight an area that does not exist: {}",
                String.valueOf(range));
        }
    }

    /**
     * creates and registers a highlighter that marks the regions specified by the returned tag with
     * the given
     * color
     *
     * @param color the Color used to highlight regions of the sequent
     * @return the highlight for the specified color
     */
    public final Object createColorHighlight(Color color) {
        if (!color2Highlight.containsKey(color)) {
            // show highlights above each other
            // https://stackoverflow.com/questions/9083206/how-to-use-layeredhighlighter-one-highlight-on-top-of-another
            final HighlightPainter painter = new Highlighter.HighlightPainter() {
                final DefaultHighlightPainter helper =
                    new DefaultHighlighter.DefaultHighlightPainter(color);

                @Override
                public void paint(Graphics g, int p0, int p1, Shape bounds, JTextComponent c) {
                    helper.paint(g, p0, p1, bounds, c);
                }
            };
            color2Highlight.put(color, painter);
        }
        Highlighter.HighlightPainter hp = color2Highlight.get(color);
        if (hp == null) {
            // the painter is registered in the branch above whenever it was absent; an absent
            // entry here is an inconsistent state in which the previous code returned a null
            // highlight
            throw new NullPointerException("Highlight painter not registered for " + color);
        }
        try {
            return getHighlighter().addHighlight(0, 0, hp);
        } catch (BadLocationException e) {
            // a highlight on the offsets (0, 0) can never be out of range on the current
            // document; the previous code returned a null highlight here
            throw new IllegalStateException("Cannot create highlight at offset 0.", e);
        }
    }

    public abstract String getTitle();

    /*
     * (non-Javadoc)
     *
     * @see javax.swing.JEditorPane#getText()
     */

    /**
     * Returns the plain text of this sequent view.
     */
    @Override
    public String getText() {
        try {
            return getDocument().getText(0, getDocument().getLength());
        } catch (BadLocationException e) {
            return super.getText(); // shouldn't happen
        }
    }

    /**
     * Get the PosInSequent object for the last observed and highlighted mouse position.
     *
     * @return the position, or {@code null} if the last observed mouse position does not map to
     *         a position in the displayed sequent
     */
    public @Nullable PosInSequent getLastPosInSequent() {
        if (lastMousePosition.equals(OUTSIDE_MOUSE_POSITION)) {
            // point to toplevel if mouse was outside.
            return PosInSequent.createSequentPos();
        } else {
            return getPosInSequent(lastMousePosition);
        }
    }

    /**
     * @return the initial position table
     */
    protected @Nullable InitialPositionTable getInitialPositionTable() {
        return printer == null ? null : printer.layouter().getInitialPositionTable();
    }

    /**
     * Get a PosInSequent object for a given coordinate of the displayed sequent.
     */
    protected synchronized @Nullable PosInSequent getPosInSequent(@Nullable Point p) {
        String seqText = getText();
        if (seqText != null && !seqText.isEmpty()) {
            final InitialPositionTable initialPositionTable = getInitialPositionTable();
            if (p != null && initialPositionTable != null) {
                int characterIndex = correctedViewToModel(p);
                return initialPositionTable.getPosInSequent(characterIndex, getFilter());
            }
        }
        return null;
    }

    /**
     * Return used LogicPrinter.
     *
     * @return The LogicPrinter that is used.
     */
    public @Nullable SequentViewLogicPrinter getLogicPrinter() {
        return printer;
    }

    /**
     * Set the LogicPrinter to be used.
     *
     * @param p The LogicPrinter to be used
     */
    protected void setLogicPrinter(SequentViewLogicPrinter p) {
        if (p.layouter().isPure()) {
            throw new IllegalArgumentException(
                "Pure printer passed to sequent view which needs position table");
        }
        printer = p;
    }

    public String getHighlightedText(@Nullable PosInSequent pos) {
        if (pos == null) {
            return "";
        }
        String s = "";
        try {
            // NOTE (DS): The below addition of 1 to the beginning is a
            // quick-and-dirty fix for the problem that the copied text
            // was one position shifted to the left (occurred after the
            // change to HTML documents in the JEditorPane (previous JTextArea)). If
            // something concerning highlighting does not work in the future, here
            // could be a starting place to find the mistake.
            Range bounds = pos.getBounds();
            if (bounds != null) {
                s = getText(bounds.start() + 1, bounds.length());
            }
        } catch (BadLocationException e) {
            LOGGER.warn("Failed to get text", e);
        }
        return s;
    }

    public String getHighlightedText() {
        return getHighlightedText(getPosInSequent(getMousePosition()));
    }

    /**
     * Return the character index for a certain coordinate. The usual viewToModel is focused on
     * inter-character spaces, not characters, so it returns the correct index in the left half of
     * the glyph but one too many in the right half. Therefore, we get width of character before the
     * one given by viewToModel, subtract it from the given x value, and get the character at the
     * new position. That is the correct one.
     */
    // viewToModel() is deprecated, but its replacement viewToModel2 changes the return semantics
    // the code below relies on (see the note above about inter-character spaces).
    @SuppressWarnings("deprecation")
    public int correctedViewToModel(Point p) {
        String seqText = getText();
        int cursorPosition = viewToModel(p);
        cursorPosition -= (cursorPosition > 0 ? 1 : 0);
        cursorPosition =
            (cursorPosition >= seqText.length() ? seqText.length() - 1 : cursorPosition);
        cursorPosition = Math.max(cursorPosition, 0);
        int previousCharacterWidth = 0;
        Font font = getFont();
        if (font != null) {
            previousCharacterWidth =
                getFontMetrics(font).charWidth(seqText.charAt(cursorPosition));
        }
        int characterIndex =
            viewToModel(new Point((int) p.getX() - (previousCharacterWidth / 2), (int) p.getY()));

        // NOTE (DS): The below subtraction of 1 to the beginning is a
        // quick-and-dirty fix for the problem that the mouse pointer
        // has to point to the element one position left of the actual
        // element that should be highlighted (occurred after the
        // change to HTML documents in the JEditorPane (previous JTextArea)). If
        // something concerning highlighting does not work in the future, here
        // could be a starting place to find the mistake.

        return characterIndex - 1;
    }

    /**
     * removes highlight by setting it to position (0,0)
     */
    public void disableHighlight(Object highlight) {
        try {
            getHighlighter().changeHighlight(highlight, 0, 0);
        } catch (BadLocationException e) {
            LOGGER.debug("Invalid range for highlight", e);
        }
    }

    /**
     * removes the term and first statement highlighter by setting them to position (0,0)
     */
    public void disableHighlights() {
        disableHighlight(currentHighlight);
        disableHighlight(additionalJavaHighlight);
        setLastMousePosition(OUTSIDE_MOUSE_POSITION);
    }

    /**
     * sets the correct highlighter for the given color
     *
     * @param tag the Object used as tag for highlighting
     */
    public void setCurrentHighlight(Object tag) {
        currentHighlight = tag;
    }

    /**
     * returns the current tag used for highligthing
     *
     * @return the current tag used for highlighting
     */
    public Object getCurrentHighlight() {
        return currentHighlight;
    }

    /**
     * the startposition and endposition+1 of the string to be highlighted
     *
     * @param p the mouse pointer coordinates
     */
    public void paintHighlights(Point p) {
        // re-initialize highlights if needed
        if (!Arrays.asList(getHighlighter().getHighlights()).contains(additionalJavaHighlight)) {
            additionalJavaHighlight = createColorHighlight(ADDITIONAL_HIGHLIGHT_COLOR.get());
        }
        if (!Arrays.asList(getHighlighter().getHighlights()).contains(defaultHighlight)) {
            defaultHighlight = createColorHighlight(DEFAULT_HIGHLIGHT_COLOR.get());
        }

        // Change highlight for additional Java statement ...
        paintHighlight(getFirstStatementRange(p), additionalJavaHighlight);
        // Change Highlighter for currently selected sequent part
        paintHighlight(getHighlightRange(p), currentHighlight);
    }

    /**
     * Get the character range to be highlighted for the given coordinate in the displayed sequent.
     */
    synchronized @Nullable Range getHighlightRange(Point p) {
        String seqText = getText();
        if (seqText.length() > 0) {
            int characterIndex = correctedViewToModel(p);

            // NOTE (DS): The below addition of 1 to the beginning is a quick-and-dirty
            // fix for a shift of highlighted areas to the left that occurred after the
            // change to HTML documents in the JEditorPane (previous JTextArea). If
            // something concerning highlighting does not work in the future, here could
            // be a starting place to find the mistake.
            InitialPositionTable initialPositionTable = getInitialPositionTable();
            if (initialPositionTable == null) {
                return null;
            }
            Range result = initialPositionTable.rangeForIndex(characterIndex);
            // quick-and-dirty-fixception:
            // result.end() is sometimes -1 even though the text is nonempty
            // this really should not happen
            if (result.end() < 0) {
                // Let's write some debug info since we can't reproduce
                LOGGER.debug(
                    "SequentView::getHighlightRange rangeForIndex returned invalid range. "
                        + "Result was {}, character index {}, point {}.",
                    result, characterIndex, p);
                LOGGER.debug("Sequence text: {}", seqText);
                return null;
            }
            result = new Range(result.start() + 1, result.end() + 1);

            return result;
        } else {
            return null;
        }
    }

    /**
     * Get the character range to be highlighted for the first statement in a java block at the
     * given coordinate in the displayed sequent. Returns null if there is no java block there.
     */
    protected synchronized @Nullable Range getFirstStatementRange(Point p) {
        if (getDocument().getLength() > 0) {
            int characterIndex = correctedViewToModel(p);
            InitialPositionTable initialPositionTable = getInitialPositionTable();
            if (initialPositionTable == null) {
                return null;
            }
            Range result = initialPositionTable.firstStatementRangeForIndex(characterIndex);
            if (result == null) {
                return null;
            } else {
                return new Range(result.start() + 1, result.end() + 1);
            }
        } else {
            return null;
        }
    }

    /**
     * Updates the head map highlights.
     */
    protected void updateHeatMapHighlights() {
        ViewSettings vs = ProofIndependentSettings.DEFAULT_INSTANCE.getViewSettings();
        int max_age = vs.getMaxAgeForHeatmap();
        if (vs.isShowHeatmap()) {
            if (vs.isHeatmapSF()) {
                updateHeatmapSFHighlights(max_age, vs.isHeatmapNewest());
            } else {
                updateHeatmapTermHighlights(max_age, vs.isHeatmapNewest());
            }
        }
    }

    @Nullable
    Range getUserSelectionHighlightRange() {
        return userSelectionHighlightRange;
    }

    void recalculateUserSelectionRange() {
        if (userSelectionHighlight == null) {
            return;
        }

        InitialPositionTable posTable = getInitialPositionTable();
        PosInSequent pis = userSelectionHighlightPis;
        if (posTable == null || pis == null) {
            // without a position table and a stored position the selection cannot be re-mapped;
            // drop the stale highlight eagerly (the previous code crashed with an NPE)
            removeUserSelectionHighlight();
            return;
        }
        PosInOccurrence pio = pis.getPosInOccurrence();
        if (pio == null) {
            removeUserSelectionHighlight();
            return;
        }
        ImmutableList<Integer> path = posTable.pathForPosition(pio, filter);
        if (path == null) {
            // the stored position is no longer present in the filtered sequent; drop the stale
            // highlight eagerly
            removeUserSelectionHighlight();
            return;
        }
        Range range = posTable.rangeForPath(path);

        removeUserSelectionHighlight();

        try {
            userSelectionHighlightPis = pis;
            Range newRange = new Range(range.start() + 1, range.end() + 1);
            userSelectionHighlightRange = newRange;
            userSelectionHighlight = getHighlighter().addHighlight(
                newRange.start(), newRange.end(),
                new DefaultHighlightPainter(PERMANENT_HIGHLIGHT_COLOR.getCurrentColor()));

            sequentViewInputListener.highlightOriginInSourceView(pis);
        } catch (BadLocationException e) {
            LOGGER.debug("Error while setting permanent highlight", e);
        }
    }

    protected void setUserSelectionHighlight(Point point) {
        removeUserSelectionHighlight();

        PosInSequent pis = getPosInSequent(point);
        Range range = getHighlightRange(point);
        if (pis == null || range == null) {
            // without a position and a character range there is nothing to highlight; the
            // previous code crashed with an NPE dereferencing the range
            return;
        }

        try {
            userSelectionHighlightPis = pis;
            userSelectionHighlightRange = range;
            userSelectionHighlight = getHighlighter().addHighlight(
                range.start(), range.end(),
                new DefaultHighlightPainter(PERMANENT_HIGHLIGHT_COLOR.getCurrentColor()));

            sequentViewInputListener.highlightOriginInSourceView(pis);
        } catch (BadLocationException e) {
            LOGGER.debug("Error while setting permanent highlight", e);
        }
    }

    /**
     * Removes the user selection.
     *
     * @see #setUserSelectionHighlight(PosInSequent)
     * @see #setUserSelectionHighlight(Point)
     * @see #isInUserSelectionHighlight(Point)
     */
    protected void removeUserSelectionHighlight() {
        Object highlight = userSelectionHighlight;
        if (highlight != null) {
            getHighlighter().removeHighlight(highlight);
        }

        userSelectionHighlight = null;
        userSelectionHighlightPis = null;
        userSelectionHighlightRange = null;

        sequentViewInputListener.highlightOriginInSourceView(null);
    }

    /**
     * @param point a point, or {@code null} to ask whether no highlight is active.
     * @return {@code true} if and only if the argument points to the user selection.
     * @see #setUserSelectionHighlight(PosInSequent)
     * @see #setUserSelectionHighlight(Point)
     * @see #removeUserSelectionHighlight()
     */
    protected boolean isInUserSelectionHighlight(@Nullable Point point) {
        return point == null && userSelectionHighlightRange == null
                || point != null && userSelectionHighlightRange != null
                        && Objects.equals(userSelectionHighlightRange, getHighlightRange(point));
    }

    /**
     * Highlights the term at the specified position as the user's selection.
     *
     * @param pis the term to select.
     * @see #setUserSelectionHighlight(Point)
     * @see #removeUserSelectionHighlight()
     * @see #isInUserSelectionHighlight(Point)
     */
    protected void setUserSelectionHighlight(PosInSequent pis) {
        removeUserSelectionHighlight();

        Range bounds = pis.getBounds();
        if (bounds == null) {
            // a position without bounds is not renderable; drop the selection eagerly (the
            // previous code crashed with an NPE here)
            removeUserSelectionHighlight();
            return;
        }

        try {
            Range range = new Range(bounds.start(), bounds.end());
            userSelectionHighlightRange = range;
            userSelectionHighlight = getHighlighter().addHighlight(
                range.start(), range.end(),
                new DefaultHighlightPainter(PERMANENT_HIGHLIGHT_COLOR.getCurrentColor()));

            sequentViewInputListener.highlightOriginInSourceView(pis);
        } catch (BadLocationException e) {
            LOGGER.debug("Error while setting permanent highlight", e);
        }
    }

    public void highlight(Point p) {
        if (p == null) {
            throw new IllegalArgumentException("p is null");
        }

        setCurrentHighlight(defaultHighlight);
        repaint();
        paintHighlights(p);
        setLastMousePosition(p);
    }

    private void setLastMousePosition(Point p) {
        Point old = this.lastMousePosition;
        lastMousePosition = p;
        firePropertyChange(PROP_LAST_MOUSE_POSITION, old, p);
    }

    @Override
    public void updateUI() {
        super.updateUI();
        try {
            HTMLSyntaxHighlighter.addCSSRulesTo((HTMLDocument) getDocument());
        } catch (ClassCastException ignore) {
        }
        setFont();
        INACTIVE_BACKGROUND_COLOR = UIManager.getColor("Panel.background");
    }

    public static int computeLineWidthFor(JComponent c) {
        // assumes we have a uniform font width
        Font font = c.getFont();
        if (font == null) {
            // a component without a font has nothing to lay out; report an empty line (the
            // previous code crashed with an NPE here)
            return 0;
        }
        int maxChars =
            (int) (c.getVisibleRect().getWidth() / c.getFontMetrics(font).charWidth('W'));

        if (maxChars > 1) {
            maxChars -= 1;
        }
        return maxChars;
    }

    /**
     * computes the line width
     */
    public int computeLineWidth() {
        return computeLineWidthFor(this);
    }

    /**
     * Highlights sequent formulas according to their age (if newest is false), or the newest
     * sequent formulas.
     *
     * @param max_age maximum age up to which sf's are highlighted, or number of recent sf's to
     *        highlight.
     * @param newest Are newest sf's highlighted (true) or all up to max_age (false)?
     */
    protected void updateHeatmapSFHighlights(int max_age, boolean newest) {
        if (getLogicPrinter() == null) {
            return;
        }

        InitialPositionTable ipt = getInitialPositionTable();
        if (ipt == null) {
            // without a position table there is nothing to map ranges onto
            return;
        }

        int i = 0;

        // 5 "youngest" sequent formulas are highlighted.
        ImmutableList<SequentPrintFilterEntry> filteredAntec = filter.getFilteredAntec();
        ImmutableList<SequentPrintFilterEntry> filteredSucc = filter.getFilteredSucc();
        if (filteredAntec == null || filteredSucc == null) {
            // without the filtered formula lists there is nothing to highlight
            return;
        }
        ImmutableList<SequentPrintFilterEntry> entryList = filteredAntec.append(filteredSucc);
        if (newest) {
            SequentPrintFilterEntry[] sortedArray = new SequentPrintFilterEntry[entryList.size()];
            entryList.toArray(sortedArray);
            Arrays.sort(sortedArray, (o1, o2) -> {
                int o1age =
                    computeSeqFormulaAge(getMainWindow().getMediator().getSelectedNode(),
                        o1.getFilteredFormula(), 1000);
                int o2age =
                    computeSeqFormulaAge(getMainWindow().getMediator().getSelectedNode(),
                        o2.getFilteredFormula(), 1000);
                return o1age - o2age;
            });
            for (SequentPrintFilterEntry entry : entryList) {
                for (int j = 0; j < max_age && j < sortedArray.length; ++j) {
                    if (sortedArray[j].equals(entry)) {
                        Color color = computeColorForAge(max_age, j);
                        ImmutableList<Integer> list = ImmutableList.<Integer>nil().prepend(0)
                                .append(i);
                        Range r = ipt.rangeForPath(list);
                        // Off-by-one: siehe updateUpdateHighlights bzw in InnerNodeView.
                        // rangeForPath ist schuld
                        Range newR = new Range(r.start() + 1, r.end() + 1);
                        Object tag = createColorHighlight(color);
                        paintHighlight(newR, tag);
                    }
                }
                ++i;
            }
        } else { // all formulas below MAX_AGE_FOR_HEATMAP are highlighted.
            for (SequentPrintFilterEntry entry : entryList) {
                SequentFormula form = entry.getFilteredFormula();
                int age = computeSeqFormulaAge(getMainWindow().getMediator().getSelectedNode(),
                    form, max_age + 2);
                if (age < max_age) {
                    Color color = computeColorForAge(max_age, age);
                    ImmutableList<Integer> list = ImmutableList.<Integer>nil().prepend(0).append(i);
                    Range r = ipt.rangeForPath(list);
                    // Off-by-one: siehe updateUpdateHighlights bzw in InnerNodeView. rangeForPath
                    // ist schuld
                    Range newR = new Range(r.start() + 1, r.end() + 1);
                    Object tag = createColorHighlight(color);
                    paintHighlight(newR, tag);
                }
                ++i;
            }
        }
    }

    /**
     * Highlights terms according to their age (if newest is false), or the newest terms.
     *
     * @param max_age maximum age up to which terms are highlighted, or number of recent terms to
     *        highlight.
     * @param newest Are newest terms highlighted (true) or all up to max_age (false)?
     */
    protected void updateHeatmapTermHighlights(int max_age, boolean newest) {
        LinkedList<Node> nodeList = new LinkedList<>();
        Node node = getMainWindow().getMediator().getSelectedNode();
        if (node == null) {
            // the heatmap needs the currently selected node to walk the proof chain; the
            // previous code crashed with an NPE here
            return;
        }
        nodeList.add(node);
        // some sort of limit might make sense here for big sequents, but since
        // for the newest term heatmap duplicates will be removed,
        // this list has to be longer than max_age_for_heatmap.
        while (true) {
            Node parent = node.parent();
            if (parent == null) {
                break;
            }
            node = parent;
            nodeList.addFirst(node);
        }
        ArrayList<PIO_age> pio_age_list = new ArrayList<>();
        Iterator<Node> it = nodeList.iterator();
        int age = nodeList.size() - 1;

        // preparation of the list of terms
        while (it.hasNext()) {
            node = it.next();
            if (node.getNodeInfo().getSequentChangeInfo() != null) {
                ImmutableList<SequentFormula> added_ante =
                    node.getNodeInfo().getSequentChangeInfo().addedFormulas(true);
                ImmutableList<SequentFormula> added_succ =
                    node.getNodeInfo().getSequentChangeInfo().addedFormulas(false);
                for (final SequentFormula sf : added_ante) {
                    pio_age_list.add(
                        new PIO_age(new PosInOccurrence(sf, PosInTerm.getTopLevel(), true), age));
                }
                for (final SequentFormula sf : added_succ) {
                    pio_age_list.add(
                        new PIO_age(new PosInOccurrence(sf, PosInTerm.getTopLevel(), false), age));
                }
                ImmutableList<FormulaChangeInfo> modified =
                    node.getNodeInfo().getSequentChangeInfo().modifiedFormulas();
                for (FormulaChangeInfo fci : modified) {
                    PosInOccurrence positionOfMod =
                        fci.positionOfModification();
                    pio_age_list.add(new PIO_age(positionOfMod, age));
                    for (PIO_age pair : pio_age_list) {
                        if (pair.get_pio().sequentFormula().equals(fci.getOriginalFormula())) {
                            if (positionOfMod.posInTerm().isPrefixOf(pair.get_pio().posInTerm())) {
                                pair.active = false;
                            } else {
                                pair.set_pio(new PosInOccurrence(fci.newFormula(),
                                    pair.get_pio().posInTerm(), pair.get_pio().isInAntec()));
                            }
                        }
                    }
                }
                for (SequentFormula sf : node.getNodeInfo()
                        .getSequentChangeInfo()
                        .removedFormulas(true)) {
                    for (PIO_age pair : pio_age_list) {
                        if (pair.get_pio().sequentFormula().equals(sf)
                                && pair.get_pio().isInAntec()) {
                            pair.active = false;
                        }
                    }
                }
                for (SequentFormula sf : node.getNodeInfo()
                        .getSequentChangeInfo()
                        .removedFormulas(false)) {
                    for (PIO_age pair : pio_age_list) {
                        if (pair.get_pio().sequentFormula().equals(sf)
                                && !pair.get_pio().isInAntec()) {
                            pair.active = false;
                        }
                    }
                }

            }
            --age;
        }
        InitialPositionTable ipt = getInitialPositionTable();
        if (ipt == null) {
            // without a position table there is nothing to map ranges onto
            return;
        }

        pio_age_list.sort((o1, o2) -> o1.age >= o2.age ? 1 : -1);

        // actual highlighting
        if (newest) {
            for (int j = 0; j < pio_age_list.size() && j < max_age; ++j) {
                PIO_age pair = pio_age_list.get(j);
                if (!pair.active) {
                    continue;
                }

                while (j + 1 < pio_age_list.size()
                        && pio_age_list.get(j + 1).get_pio().equals(pair.get_pio())) {
                    pair = pio_age_list.get(j + 1);
                    pio_age_list.remove(j);
                }

                Color color = computeColorForAge(max_age, j);
                ImmutableList<Integer> pfp = ipt.pathForPosition(pair.get_pio(), filter);
                if (pfp != null) {
                    Range r = ipt.rangeForPath(pfp);
                    // Off-by-one: siehe updateUpdateHighlights bzw in InnerNodeView. rangeForPath
                    // ist schuld
                    Range newR = new Range(r.start() + 1, r.end() + 1);
                    Object tag = createColorHighlight(color);
                    paintHighlight(newR, tag);
                }
            }
        } else {
            for (PIO_age pair : pio_age_list) {
                if (!pair.active || pair.get_age() > max_age) {
                    continue;
                }
                PosInOccurrence pio = pair.get_pio();
                Color color = computeColorForAge(max_age, pair.get_age());
                ImmutableList<Integer> pfp = ipt.pathForPosition(pio, filter);
                if (pfp != null) {
                    Range r = ipt.rangeForPath(pfp);
                    // Off-by-one: siehe updateUpdateHighlights bzw in InnerNodeView. rangeForPath
                    // ist schuld
                    Range newR = new Range(r.start() + 1, r.end() + 1);
                    Object tag = createColorHighlight(color);
                    paintHighlight(newR, tag);
                }
            }
        }
    }

    /**
     * computes the appropriate color for a given age and maximum age. Implements linear
     * interpolation of the opacity of the color starting at default opacity.
     *
     * @param max_age the maximum age of a term / sf, specified in viewsettings
     * @param age the age of the given term / sf
     * @return the color, with interpolated opacity
     */
    private Color computeColorForAge(int max_age, int age) {
        float[] color = HEATMAP_COLOR.get().getRGBColorComponents(new float[3]);
        float alpha = HEATMAP_DEFAULT_START_OPACITY * (1 - (float) age / max_age);

        return new Color(color[0], color[1], color[2], alpha);
    }

    /**
     * computes the age of a given sequent formula, i.e., its distance to the root of the proof
     * tree. If the formula is older than max_age, we do not care, because this method is only used
     * for heatmap highlighting, and older formulas are not considered anyway.
     *
     * @param node the current node
     * @param form the given sf
     * @param max_age the maximum age, specified in viewSettings
     * @return the sf's age
     */
    private int computeSeqFormulaAge(@Nullable Node node, SequentFormula form,
            int max_age) {
        int age = -1;
        while (age < max_age && node != null && node.sequent().contains(form)) {
            age++;
            node = node.parent();
        }
        return age;
    }

    public abstract void printSequent();

    protected void updateSequent(Node node) {
        var start = System.nanoTime();
        SequentViewLogicPrinter logicPrinter = getLogicPrinter();
        if (logicPrinter == null) {
            // without a printer there is nothing to print; the previous code crashed here
            return;
        }
        logicPrinter.update(getFilter(), getLineWidth());
        String printed = logicPrinter.result();
        boolean html =
            ProofIndependentSettings.DEFAULT_INSTANCE.getViewSettings().isUseSyntaxHighlighting();
        var args = new HTMLSyntaxHighlighter.Args(node, printed, html);
        var print = System.nanoTime();
        String highlighted = mainWindow.getHighlightCache().get(args);
        var highlight = System.nanoTime();
        setTextCache.get(highlighted);
        var setText = System.nanoTime();
        LOGGER.trace("updateSequent " + (node != null ? node.serialNr() : -1) + ": print "
            + (print - start) / 1e6
            + "ms, highlight " + (highlight - print) / 1e6 + "ms, setText "
            + (setText - highlight) / 1e6 + "ms");
    }

    public void setFilter(SequentPrintFilter sequentPrintFilter, boolean forceUpdate) {
        this.filter = sequentPrintFilter;
        Sequent selectedSequent =
            getMainWindow().getMediator().getSelectionModel().getSelectedSequent();
        if (selectedSequent != null) {
            // bugfix #1458 (gitlab). The selected node may be null if no proof.
            this.filter.setSequent(selectedSequent);
        }
        if (forceUpdate) {
            printSequent();
        }

        Container parent = getParent();
        if (parent != null) {
            parent.revalidate();
        }
    }

    public SequentPrintFilter getFilter() {
        return filter;
    }

    /**
     * To update the enclosing components that might print a warning on hidden formulas, it suffices
     * to repaint them.
     */
    protected void updateHidingProperty() {
        updateUI();
        Container parent = getParent();
        if (parent != null) {
            parent.repaint();
        }
    }

    /**
     * Does this component hide formulas from the sequent due to the set search bar filter
     *
     * @return true iff at least one formula is not shown
     */
    public boolean isHiding() {
        if (filter == null) {
            return false;
        }

        Sequent originalSequent = filter.getOriginalSequent();
        if (originalSequent == null) {
            return false;
        }

        ImmutableList<SequentPrintFilterEntry> filteredAntec = filter.getFilteredAntec();
        ImmutableList<SequentPrintFilterEntry> filteredSucc = filter.getFilteredSucc();
        int filteredAntecSize = filteredAntec == null ? 0 : filteredAntec.size();
        int filteredSuccSize = filteredSucc == null ? 0 : filteredSucc.size();

        int orgSize = originalSequent.size();
        int newSize = filteredAntecSize + filteredSuccSize;
        return orgSize != newSize;
    }

    /**
     * @return {@code true} if this sequent view is supposed to be shown in the {@link MainFrame},
     *         {@code false} if it is only supposed to be shown in some other frame.
     */
    public boolean isMainSequentView() {
        return true;
    }

    /**
     * Utility class consisting of a pair of the PosInOccurrence of a term, and its age. Used for
     * term heatmap highlighting.
     *
     * @author jschiffl
     */
    static class PIO_age {
        PosInOccurrence pio;
        final int age;
        boolean active = true;

        public PIO_age(PosInOccurrence pio, int age) {
            this.pio = pio;
            this.age = age;
        }

        public PosInOccurrence get_pio() {
            return pio;
        }

        public int get_age() {
            return age;
        }

        public void set_pio(PosInOccurrence pio) {
            this.pio = pio;

        }

        @Override
        public String toString() {
            return "PIO_age [pio=" + pio + ", age=" + age + ", active=" + active + "]";
        }

        @Override
        public boolean equals(@Nullable Object o) {
            if (o instanceof PIO_age c) {
                return this.age == c.age && this.pio == c.pio;
            }
            return false;
        }

        @Override
        public int hashCode() {
            return Objects.hash(age, pio);
        }
    }
}
