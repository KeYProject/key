/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.gui.fx.sourceview;

import java.io.IOException;
import java.io.InputStream;
import java.net.URI;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collection;
import java.util.Collections;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import javafx.beans.property.SimpleStringProperty;
import javafx.beans.property.StringProperty;
import javafx.geometry.Insets;
import javafx.scene.Cursor;
import javafx.scene.control.Label;
import javafx.scene.control.Tab;
import javafx.scene.control.TabPane;
import javafx.scene.control.Tooltip;
import javafx.scene.input.MouseButton;
import javafx.scene.layout.BorderPane;
import javafx.scene.layout.StackPane;
import javafx.scene.text.Font;

import de.uka.ilkd.key.core.fx.KeYSelectionEvent;
import de.uka.ilkd.key.core.fx.KeYSelectionListener;
import de.uka.ilkd.key.core.fx.KeYSelectionModel;
import de.uka.ilkd.key.gui.fx.configuration.ConfigF;
import de.uka.ilkd.key.java.ast.NonTerminalProgramElement;
import de.uka.ilkd.key.java.ast.PositionInfo;
import de.uka.ilkd.key.java.ast.ProgramElement;
import de.uka.ilkd.key.java.ast.SourceElement;
import de.uka.ilkd.key.java.ast.Statement;
import de.uka.ilkd.key.java.ast.statement.Else;
import de.uka.ilkd.key.java.ast.statement.If;
import de.uka.ilkd.key.java.ast.statement.MethodBodyStatement;
import de.uka.ilkd.key.java.ast.statement.Then;
import de.uka.ilkd.key.java.visitor.JavaASTVisitor;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.label.OriginTermLabel;
import de.uka.ilkd.key.logic.label.OriginTermLabel.FileOrigin;
import de.uka.ilkd.key.logic.label.OriginTermLabel.Origin;
import de.uka.ilkd.key.logic.op.IProgramMethod;
import de.uka.ilkd.key.pp.PosInSequent;
import de.uka.ilkd.key.proof.Node;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.proof.ProofJavaSourceCollection;
import de.uka.ilkd.key.proof.io.consistency.FileRepo;
import de.uka.ilkd.key.settings.ProofIndependentSettings;

import org.key_project.logic.Visitor;
import org.key_project.util.java.IOUtil;
import org.key_project.util.javafx.FxUtil;

import org.fxmisc.richtext.Caret;
import org.fxmisc.richtext.LineNumberFactory;
import org.fxmisc.richtext.StyleClassedTextArea;
import org.fxmisc.richtext.model.StyleSpans;
import org.fxmisc.richtext.model.StyleSpansBuilder;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

/**
 * JavaFX source view — counterpart of {@code de.uka.ilkd.key.gui.sourceview.SourceView}:
 * multi-file tabs, syntax highlighting, symbolic-execution line highlighting with click-to-jump,
 * hover line highlight, branch path status bar and sequent-hover origin cross-highlighting.
 */
public class SourceViewF extends BorderPane {

    private static final Logger LOGGER = LoggerFactory.getLogger(SourceViewF.class);

    public static final String NO_SOURCE = "No source loaded";
    private static final String SOURCE_COULD_NOT_BE_LOADED = "[SOURCE COULD NOT BE LOADED]";
    private static final int TAB_SIZE = 4;
    private static final String HIGHLIGHTED_TOOLTIP =
        "Jump upwards to the most recent occurrence of this line in symbolic execution.";

    private static final String SYMBEX_LINE = "source-symbex-line";
    private static final String SYMBEX_RECENT = "source-symbex-recent";
    private static final String ORIGIN_LINE = "source-origin-line";
    private static final String SUBTERM_ORIGIN_LINE = "source-origin-subterm-line";
    private static final String HOVER_LINE = "source-hover-line";

    /** One tab per source file. */
    private static final class SourceTab {
        final Tab tab;
        final URI uri;
        final String title;
        final StyleClassedTextArea area;
        final String text;
        final SourceHighlighter.Result result;
        final int lineCount;
        final Map<Integer, String> symbexStyles = new HashMap<>();
        final Map<Integer, String> originStyles = new HashMap<>();
        int hoverLine = -1;

        SourceTab(URI uri, String title, String text, SourceHighlighter.Result result) {
            this.uri = uri;
            this.title = title;
            this.text = text;
            this.result = result;
            this.lineCount = text.isEmpty() ? 0 : text.split("\n", -1).length;
            this.area = new StyleClassedTextArea(false);
            area.getStyleClass().add("source-view");
            area.setEditable(false);
            area.setWrapText(false);
            area.getCaretSelectionBind().setShowCaret(Caret.CaretVisibility.OFF);
            area.paragraphGraphicFactoryProperty().set(LineNumberFactory.get(area));
            applyMonoFont(area);
            area.replaceText(text);
            if (result.spans() != null) {
                area.setStyleSpans(0, result.spans());
            }
            area.showParagraphAtTop(0);
            this.tab = new Tab(title, area);
            tab.setClosable(false);
        }
    }

    private final TabPane tabPane = new TabPane();
    private final Label placeholder = new Label(NO_SOURCE);
    private final Label branchStatus = new Label();
    private final Map<String, SourceTab> tabs = new LinkedHashMap<>();
    private final Tooltip sourceTooltip = new Tooltip();

    private KeYSelectionModel selectionModel;
    private Proof proof;
    private int generation;
    private volatile SourceHighlighter.Result applied = SourceHighlighter.Result.EMPTY;
    private volatile Path fallbackSourceFile;
    private Runnable onContentLoaded = () -> {
    };
    private List<SymbexLine> symbexLines = List.of();

    private final StringProperty headerText =
        new SimpleStringProperty(this, "headerText", NO_SOURCE);

    private record SymbexLine(Node node, PositionInfo position) {
    }

    private final KeYSelectionListener selectionListener = new KeYSelectionListener() {
        @Override
        public void selectedNodeChanged(KeYSelectionEvent<Node> event) {
            if (FxUtil.isFxThread()) {
                updateSymbexHighlights(event.getSource().getSelectedNode());
            } else {
                Node node = event.getSource().getSelectedNode();
                FxUtil.runLater(() -> updateSymbexHighlights(node));
            }
        }

        @Override
        public void selectedProofChanged(KeYSelectionEvent<Proof> event) {
            reload(event.getSource().getSelectedProof());
        }
    };

    public SourceViewF() {
        getStyleClass().add("source-view");
        placeholder.getStyleClass().add("source-placeholder");
        placeholder.setPadding(new Insets(12));
        branchStatus.getStyleClass().add("source-view-status");
        branchStatus.setMaxWidth(Double.MAX_VALUE);
        tabPane.getStyleClass().add("source-tab-pane");
        tabPane.getSelectionModel().selectedItemProperty()
                .addListener((obs, old, tab) -> tabSelected(tab));
        StackPane center = new StackPane(placeholder, tabPane);
        setCenter(center);
        setBottom(branchStatus);
        showPlaceholder(NO_SOURCE);
    }

    private static void applyMonoFont(StyleClassedTextArea area) {
        Font font = ConfigF.DEFAULT.monoFont();
        area.setStyle("-fx-font-family: \"" + font.getFamily() + "\"; -fx-font-size: "
            + font.getSize() + "px;");
    }

    public void attach(KeYSelectionModel model) {
        Objects.requireNonNull(model);
        if (selectionModel == model) {
            return;
        }
        if (selectionModel != null) {
            selectionModel.removeKeYSelectionListener(selectionListener);
        }
        selectionModel = model;
        model.addKeYSelectionListenerChecked(selectionListener);
        reload(model.getSelectedProof());
    }

    public void setFallbackSourceFile(Path file) {
        fallbackSourceFile = file;
    }

    public StringProperty headerTextProperty() {
        return headerText;
    }

    public void setOnContentLoaded(Runnable hook) {
        onContentLoaded = hook != null ? hook : () -> {
        };
    }

    private void reload(Proof newProof) {
        if (!FxUtil.isFxThread()) {
            FxUtil.runLater(() -> reload(newProof));
            return;
        }
        final int gen = ++generation;
        proof = newProof;
        if (newProof == null) {
            symbexLines = List.of();
            showPlaceholder(NO_SOURCE);
            return;
        }
        Set<URI> uris = ensureAndRelevantFiles(newProof);
        Path fallback = uris.isEmpty() ? fallbackSourceFile : null;
        if (uris.isEmpty() && fallback == null) {
            showPlaceholder(NO_SOURCE);
            return;
        }
        Thread loader = new Thread(() -> {
            List<LoadedFile> loaded = new ArrayList<>();
            for (URI uri : uris) {
                LoadedFile file = readRepoFile(newProof, uri);
                if (file != null) {
                    loaded.add(file);
                }
            }
            if (loaded.isEmpty() && fallback != null) {
                LoadedFile file = readLocalFile(fallback);
                if (file != null) {
                    loaded.add(file);
                }
            }
            List<LoadedFile> result = List.copyOf(loaded);
            FxUtil.runLater(() -> applyLoaded(gen, newProof, result));
        }, "fx-source-view-loader");
        loader.setDaemon(true);
        loader.start();
    }

    private static Set<URI> ensureAndRelevantFiles(Proof proof) {
        if (proof.lookup(ProofJavaSourceCollection.class) == null) {
            final var sources = new ProofJavaSourceCollection();
            proof.register(sources, ProofJavaSourceCollection.class);
            proof.root().sequent().forEach(formula -> {
                OriginTermLabel originLabel =
                    (OriginTermLabel) ((JTerm) formula.formula()).getLabel(OriginTermLabel.NAME);
                if (originLabel != null) {
                    if (originLabel.getOrigin() instanceof FileOrigin fileOrigin) {
                        fileOrigin.getFileName().ifPresent(sources::addRelevantFile);
                    }
                    originLabel.getSubtermOrigins().stream()
                            .filter(o -> o instanceof FileOrigin)
                            .map(o -> (FileOrigin) o)
                            .forEach(o -> o.getFileName().ifPresent(sources::addRelevantFile));
                }
            });
        }
        ProofJavaSourceCollection sources = proof.lookup(ProofJavaSourceCollection.class);
        Set<URI> result = new LinkedHashSet<>();
        if (sources != null) {
            for (URI uri : sources.getRelevantFiles()) {
                result.add(uri);
            }
        }
        return result;
    }

    private static LoadedFile readRepoFile(Proof proof, URI uri) {
        try {
            FileRepo repo = proof.getInitConfig().getFileRepo();
            try (InputStream is = repo.getInputStream(uri.toURL())) {
                if (is == null) {
                    LOGGER.debug("FileRepo has no stream for {}", uri);
                    return null;
                }
                return build(uri, simpleFileName(uri), IOUtil.readFrom(is));
            }
        } catch (IOException e) {
            LOGGER.debug("Could not read source file {}", uri, e);
            return null;
        }
    }

    private static LoadedFile readLocalFile(Path file) {
        try (InputStream is = Files.newInputStream(file)) {
            String title = file.getFileName().toString();
            return build(file.toUri(), title, IOUtil.readFrom(is));
        } catch (IOException e) {
            LOGGER.debug("Could not read fallback source file {}", file, e);
            return null;
        }
    }

    private static LoadedFile build(URI uri, String title, String rawText) {
        String cleaned = replaceTabs(rawText);
        if (cleaned.isBlank()) {
            return null;
        }
        SourceHighlighter.Result result = SourceHighlighter.highlight(cleaned);
        int lines = cleaned.split("\n", -1).length;
        return new LoadedFile(uri, title, cleaned, result, title + " · " + lines + " lines");
    }

    private void applyLoaded(int gen, Proof loadedProof, List<LoadedFile> files) {
        if (!FxUtil.isFxThread() || gen != generation || loadedProof != proof) {
            return;
        }
        tabPane.getTabs().clear();
        tabs.clear();
        if (files.isEmpty()) {
            showPlaceholder(NO_SOURCE);
            return;
        }
        for (LoadedFile file : files) {
            SourceTab sourceTab =
                new SourceTab(file.uri, file.title, file.text, file.result);
            sourceTab.tab.setUserData(sourceTab);
            installTabHandlers(sourceTab);
            tabs.put(file.uri != null ? file.uri.toString() : file.title, sourceTab);
            tabPane.getTabs().add(sourceTab.tab);
        }
        placeholder.setVisible(false);
        placeholder.setManaged(false);
        tabPane.setVisible(true);
        tabPane.setManaged(true);
        tabPane.getSelectionModel().select(0);
        applied = files.get(0).result;
        headerText.set(files.get(0).header);
        Node node = selectionModel != null ? selectionModel.getSelectedNode() : null;
        updateSymbexHighlights(node);
        if (loadedProof != null) {
            onContentLoaded.run();
        }
    }

    private void showPlaceholder(String text) {
        FxUtil.assertFxThread();
        tabPane.getTabs().clear();
        tabs.clear();
        applied = SourceHighlighter.Result.EMPTY;
        headerText.set(NO_SOURCE);
        branchStatus.setText("");
        tabPane.setVisible(false);
        tabPane.setManaged(false);
        placeholder.setText(text);
        placeholder.setVisible(true);
        placeholder.setManaged(true);
    }

    private void tabSelected(Tab tab) {
        if (tab != null && tab.getUserData() instanceof SourceTab sourceTab) {
            headerText.set(sourceTab.title + " · " + sourceTab.lineCount + " lines");
        }
    }

    // ------------------------------------------------------------------
    // symbolic execution highlights, click-to-jump and hover line
    // ------------------------------------------------------------------

    private void updateSymbexHighlights(Node node) {
        if (!FxUtil.isFxThread()) {
            Node n = node;
            FxUtil.runLater(() -> updateSymbexHighlights(n));
            return;
        }
        symbexLines = node == null ? List.of() : constructLinesSet(node);
        for (SourceTab tab : tabs.values()) {
            tab.symbexStyles.clear();
        }
        int mostRecentLine = -1;
        SourceTab mostRecentTab = null;
        for (int i = 0; i < symbexLines.size(); i++) {
            SymbexLine line = symbexLines.get(i);
            URI uri = line.position.getURI().orElse(null);
            if (uri == null) {
                continue;
            }
            SourceTab tab = findTab(uri);
            if (tab == null) {
                continue;
            }
            int lineNo = line.position.getStartPosition().line();
            if (lineNo <= 0 || lineNo > tab.lineCount) {
                continue;
            }
            int index = lineNo - 1;
            if (i == 0) {
                mostRecentLine = lineNo;
                mostRecentTab = tab;
                tab.symbexStyles.put(index, SYMBEX_RECENT);
            } else if (lineNo != mostRecentLine) {
                tab.symbexStyles.put(index, SYMBEX_LINE);
            }
        }
        for (SourceTab tab : tabs.values()) {
            applyParagraphStyles(tab);
            tab.tab.setText(tab.symbexStyles.isEmpty() ? tab.title : "● " + tab.title);
        }
        branchStatus.setText(node == null ? NO_SOURCE : collectPathInformation(node));
        if (mostRecentTab != null) {
            tabPane.getSelectionModel().select(mostRecentTab.tab);
            if (mostRecentLine > 0) {
                mostRecentTab.area.showParagraphAtCenter(mostRecentLine - 1);
            }
        }
    }

    private SourceTab findTab(URI uri) {
        URI normalized = uri.normalize();
        for (SourceTab tab : tabs.values()) {
            if (tab.uri != null && tab.uri.normalize().equals(normalized)) {
                return tab;
            }
        }
        return null;
    }

    private void applyParagraphStyles(SourceTab tab) {
        if (tab.result.spans() == null) {
            return;
        }
        StyleSpansBuilder<Collection<String>> builder = new StyleSpansBuilder<>();
        int pos = 0;
        int line = 0;
        String text = tab.text;
        while (pos < text.length()) {
            int newline = text.indexOf('\n', pos);
            int end = newline < 0 ? text.length() : newline + 1;
            List<String> classes = new ArrayList<>(3);
            if (tab.symbexStyles.containsKey(line)) {
                classes.add(tab.symbexStyles.get(line));
            }
            if (tab.originStyles.containsKey(line)) {
                classes.add(tab.originStyles.get(line));
            }
            if (tab.hoverLine == line) {
                classes.add(HOVER_LINE);
            }
            builder.add(classes, end - pos);
            pos = end;
            line++;
        }
        StyleSpans<Collection<String>> overlay = builder.create();
        tab.area.setStyleSpans(0, tab.result.spans().overlay(overlay, (syntax, extra) -> {
            if (extra.isEmpty()) {
                return syntax;
            }
            List<String> combined = new ArrayList<>(syntax.size() + extra.size());
            combined.addAll(syntax);
            combined.addAll(extra);
            return combined;
        }));
    }

    private void installTabHandlers(SourceTab tab) {
        tab.area.setOnMouseClicked(e -> {
            if (e.getButton() != MouseButton.PRIMARY) {
                return;
            }
            int line = tab.area.getCurrentParagraph() + 1;
            if (tab.symbexStyles.containsKey(line - 1)) {
                jumpToNode(tab, line);
            }
        });
        tab.area.setOnMouseMoved(e -> {
            int line = paragraphAt(tab.area, e.getSceneY());
            if (line != tab.hoverLine) {
                tab.hoverLine = line;
                applyParagraphStyles(tab);
            }
            boolean highlighted = line >= 0 && tab.symbexStyles.containsKey(line);
            tab.area.setCursor(highlighted ? Cursor.HAND : Cursor.DEFAULT);
            sourceTooltip.setText(highlighted
                    && ProofIndependentSettings.DEFAULT_INSTANCE.getViewSettings()
                            .isShowSourceViewTooltips() ? HIGHLIGHTED_TOOLTIP : "");
        });
        tab.area.setOnMouseExited(e -> {
            if (tab.hoverLine != -1) {
                tab.hoverLine = -1;
                applyParagraphStyles(tab);
            }
            tab.area.setCursor(Cursor.DEFAULT);
        });
        Tooltip.install(tab.area, sourceTooltip);
    }

    private int paragraphAt(StyleClassedTextArea area, double sceneY) {
        int count = area.getParagraphs().size();
        for (int i = 0; i < count; i++) {
            var bounds = area.getParagraphBoundsOnScreen(i);
            if (bounds.isPresent() && sceneY >= bounds.get().getMinY()
                    && sceneY <= bounds.get().getMaxY()) {
                return i;
            }
        }
        return -1;
    }

    private void jumpToNode(SourceTab tab, int lineNo) {
        if (selectionModel == null) {
            return;
        }
        for (SymbexLine line : symbexLines) {
            if (line.position.getStartPosition().line() == lineNo
                    && line.position.getURI().map(uri -> tab.uri != null
                            && uri.normalize().equals(tab.uri.normalize())).orElse(false)) {
                selectionModel.setSelectedNode(line.node);
                return;
            }
        }
    }

    private static List<SymbexLine> constructLinesSet(Node node) {
        if (node == null) {
            return List.of();
        }
        List<SymbexLine> list = new ArrayList<>();
        Node cur = node;
        do {
            SourceElement activeStatement = cur.getNodeInfo().getActiveStatement();
            if (activeStatement != null) {
                PositionInfo info = joinPositionsRec(activeStatement);
                if (info != null && !info.equals(PositionInfo.UNDEFINED) && info.startEndValid()
                        && info.getURI().isPresent()) {
                    list.add(new SymbexLine(cur, info));
                    ProofJavaSourceCollection sources =
                        node.proof().lookup(ProofJavaSourceCollection.class);
                    if (sources != null) {
                        sources.addRelevantFile(info.getURI().get());
                    }
                }
            }
            cur = cur.parent();
        } while (cur != null);
        if (list.isEmpty()) {
            addMethodBodySourceFiles(node);
        }
        return list;
    }

    private static PositionInfo joinPositionsRec(SourceElement se) {
        if (se instanceof NonTerminalProgramElement ntpe) {
            if (se instanceof If || se instanceof Then || se instanceof Else) {
                return PositionInfo.UNDEFINED;
            }
            PositionInfo pos = se.getPositionInfo();
            for (int i = 0; i < ntpe.getChildCount(); i++) {
                ProgramElement child = ntpe.getChildAt(i);
                pos = PositionInfo.join(pos, joinPositionsRec(child));
            }
            return pos;
        }
        return se.getPositionInfo();
    }

    private static void addMethodBodySourceFiles(Node node) {
        ProofJavaSourceCollection sources = node.proof().lookup(ProofJavaSourceCollection.class);
        if (sources == null) {
            return;
        }
        node.sequent().forEach(formula -> formula.formula()
                .execPostOrder(new Visitor<JTerm>() {
                    @Override
                    public boolean visitSubtree(JTerm visited) {
                        return visited.containsJavaBlockRecursive();
                    }

                    @Override
                    public void visit(JTerm visited) {
                    }

                    @Override
                    public void subtreeLeft(JTerm subtreeRoot) {
                    }

                    @Override
                    public void subtreeEntered(JTerm subtreeRoot) {
                        if (subtreeRoot.javaBlock() != null) {
                            JavaASTVisitor visitor = new JavaASTVisitor(
                                subtreeRoot.javaBlock().program(),
                                node.proof().getServices()) {
                                @Override
                                protected void doDefaultAction(SourceElement el) {
                                    if (el instanceof MethodBodyStatement mb) {
                                        Statement body = mb.getBody(services);
                                        PositionInfo posInf = body != null ? body.getPositionInfo()
                                                : null;
                                        if (posInf == null) {
                                            IProgramMethod pm = mb.getProgramMethod(services);
                                            if (pm != null) {
                                                posInf = pm.getPositionInfo();
                                            }
                                        }
                                        if (posInf != null) {
                                            if (posInf.getURI().isPresent()) {
                                                sources.addRelevantFile(
                                                    posInf.getURI().get());
                                            } else if (posInf.getParentClassURI() != null) {
                                                sources.addRelevantFile(
                                                    posInf.getParentClassURI());
                                            }
                                        }
                                    }
                                }
                            };
                            visitor.start();
                        }
                    }
                }));
    }

    private static String collectPathInformation(Node node) {
        while (node != null) {
            if (node.getNodeInfo() != null && node.getNodeInfo().getBranchLabel() != null) {
                String label = node.getNodeInfo().getBranchLabel();
                if (label.equals("Invariant Initially Valid")
                        || label.equals("Invariant Preserved and Used")
                        || label.equals("Body Preserves Invariant") || label.equals("Use Case")
                        || label.equals("Show Axiom Satisfiability") || label.startsWith("Pre (")
                        || label.startsWith("Exceptional Post (") || label.startsWith("Post (")
                        || label.contains("Normal Execution")
                        || label.contains("Null Reference")
                        || label.contains("Index Out of Bounds") || label.contains("Validity")
                        || label.contains("Precondition") || label.contains("Usage")) {
                    return label;
                }
            }
            node = node.parent();
        }
        return "Show Postcondition/Modifiable";
    }

    // ------------------------------------------------------------------
    // origin cross-highlight from the sequent hover
    // ------------------------------------------------------------------

    /**
     * Highlights the origin lines of the hovered sequent position (Swing
     * {@code SequentViewInputListener.highlightOriginInSourceView}).
     *
     * @param pos the hovered position, {@code null} clears the origin highlights
     */
    public void highlightOrigin(PosInSequent pos) {
        if (!FxUtil.isFxThread()) {
            PosInSequent p = pos;
            FxUtil.runLater(() -> highlightOrigin(p));
            return;
        }
        for (SourceTab tab : tabs.values()) {
            tab.originStyles.clear();
        }
        if (pos != null && pos.getPosInOccurrence() != null
                && ProofIndependentSettings.DEFAULT_INSTANCE.getViewSettings()
                        .isHighlightOrigin()) {
            FileOrigin origin = null;
            Set<FileOrigin> subtermOrigins = Collections.emptySet();
            if (pos.getPosInOccurrence().subTerm() instanceof JTerm term) {
                OriginTermLabel label =
                    (OriginTermLabel) term.getLabel(OriginTermLabel.NAME);
                if (label == null) {
                    Origin or = OriginTermLabel.getOrigin(pos);
                    origin = or instanceof FileOrigin fo ? fo : null;
                } else {
                    origin = label.getOrigin() instanceof FileOrigin fo ? fo : null;
                    subtermOrigins = new HashSet<>();
                    for (Origin o : label.getSubtermOrigins()) {
                        if (o instanceof FileOrigin fo) {
                            subtermOrigins.add(fo);
                        }
                    }
                }
            }
            if (origin != null) {
                addOriginHighlights(origin, ORIGIN_LINE, null);
            }
            for (FileOrigin subterm : subtermOrigins) {
                if (!subterm.equals(origin)) {
                    addOriginHighlights(subterm, SUBTERM_ORIGIN_LINE, origin);
                }
            }
        }
        for (SourceTab tab : tabs.values()) {
            applyParagraphStyles(tab);
        }
    }

    private void addOriginHighlights(FileOrigin origin, String styleClass, FileOrigin skip) {
        URI uri = origin.getFileName().orElse(null);
        if (uri == null) {
            return;
        }
        SourceTab tab = findTab(uri);
        if (tab == null) {
            return;
        }
        int firstLine = origin.getLine();
        if (firstLine <= 0) {
            return;
        }
        for (int line : jmlStatementLines(tab, firstLine)) {
            tab.originStyles.putIfAbsent(line - 1, styleClass);
        }
    }

    private static List<Integer> jmlStatementLines(SourceTab tab, int firstLine) {
        String[] lines = tab.text.split("\\R", -1);
        int lastLine = firstLine;
        if (firstLine <= lines.length && lines[firstLine - 1].trim().startsWith("@")) {
            int parens = 0;
            outer: for (int i = firstLine; i <= lines.length; ++i) {
                for (int j = 0; j < lines[i - 1].length(); ++j) {
                    char c = lines[i - 1].charAt(j);
                    if (c == '(') {
                        ++parens;
                    } else if (c == ')') {
                        --parens;
                    } else if (parens == 0 && c == ';') {
                        lastLine = i;
                        break outer;
                    }
                }
            }
        }
        List<Integer> result = new ArrayList<>();
        for (int i = firstLine; i <= lastLine; i++) {
            result.add(i);
        }
        return result;
    }

    // ------------------------------------------------------------------
    // self-test and helpers
    // ------------------------------------------------------------------

    public String verifySourceView() {
        SourceTab active = activeTab();
        SourceHighlighter.Result result = active != null ? active.result : applied;
        if (result == null || result.length() <= 0 || active == null
                || active.area.getLength() <= 0) {
            return "len=" + (result == null ? 0 : result.length()) + " textLen="
                + (active == null ? 0 : active.area.getLength())
                + " total=0 FAIL (no source loaded)";
        }
        boolean pass = result.length() == active.area.getLength() && result.total() > 0;
        return "tabs=" + tabs.size() + " len=" + result.length() + " textLen="
            + active.area.getLength() + " keywords=" + result.keywords() + " comments="
            + result.comments() + " strings=" + result.strings() + " annotations="
            + result.annotations() + " jmlKeywords=" + result.jmlKeywords() + " numbers="
            + result.numbers() + " total=" + result.total() + " "
            + (pass ? "PASS" : "FAIL");
    }

    /** @return number of open source tabs (verification) */
    public int tabCount() {
        return tabs.size();
    }

    /** @return number of tabs with symbolic-execution highlights (verification) */
    public int symbexTabCount() {
        int count = 0;
        for (SourceTab tab : tabs.values()) {
            if (!tab.symbexStyles.isEmpty()) {
                count++;
            }
        }
        return count;
    }

    private SourceTab activeTab() {
        if (tabPane.getSelectionModel().getSelectedItem() instanceof Tab selected) {
            for (SourceTab tab : tabs.values()) {
                if (tab.tab == selected) {
                    return tab;
                }
            }
        }
        return tabs.isEmpty() ? null : tabs.values().iterator().next();
    }

    private static String replaceTabs(String s) {
        char[] replacement = new char[TAB_SIZE];
        Arrays.fill(replacement, ' ');
        return s.replace("\t", new String(replacement));
    }

    private static String simpleFileName(URI uri) {
        String s = uri.toString();
        int index = s.lastIndexOf('/');
        return index < 0 ? s : s.substring(index + 1);
    }

    private record LoadedFile(URI uri, String title, String text,
            SourceHighlighter.Result result, String header) {
    }
}
