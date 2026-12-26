/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.gui.tacletmatch.classic;

import java.awt.*;
import java.awt.datatransfer.DataFlavor;
import java.awt.datatransfer.Transferable;
import java.awt.datatransfer.UnsupportedFlavorException;
import java.awt.dnd.*;
import java.awt.event.ActionEvent;
import java.awt.event.ActionListener;
import java.io.IOException;
import java.util.Map;
import java.util.Objects;
import javax.swing.*;
import javax.swing.border.EmptyBorder;
import javax.swing.border.TitledBorder;
import javax.swing.event.ChangeEvent;
import javax.swing.table.DefaultTableCellRenderer;
import javax.swing.table.TableCellRenderer;

import de.uka.ilkd.key.control.InstantiationFileHandler;
import de.uka.ilkd.key.control.instantiation_model.TacletInstantiationModel;
import de.uka.ilkd.key.core.KeYMediator;
import de.uka.ilkd.key.gui.IssueDialog;
import de.uka.ilkd.key.gui.MainWindow;
import de.uka.ilkd.key.gui.TableRowResizer;
import de.uka.ilkd.key.gui.nodeviews.PosInSequentTransferable;
import de.uka.ilkd.key.gui.utilities.BracketMatchingTextArea;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.ldt.LocSetLDT;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.label.TermLabelManager;
import de.uka.ilkd.key.logic.op.IObserverFunction;
import de.uka.ilkd.key.logic.op.IProgramMethod;
import de.uka.ilkd.key.pp.LogicPrinter;
import de.uka.ilkd.key.pp.Notation;
import de.uka.ilkd.key.pp.NotationInfo;
import de.uka.ilkd.key.pp.PosInSequent;
import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.proof.ModelChangeListener;
import de.uka.ilkd.key.proof.ModelEvent;
import de.uka.ilkd.key.proof.SVInstantiationExceptionWithPosition;
import de.uka.ilkd.key.rule.TacletApp;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

@NullMarked
public class TacletMatchCompletionDialog extends ApplyTacletDialog {
    private static final Logger LOGGER = LoggerFactory.getLogger(TacletMatchCompletionDialog.class);

    /**
     *
     */
    private static final long serialVersionUID = 5124050224007103908L;

    // the table showing the instantiations
    private final DataTable[] dataTable;

    // the current chosen model
    private int current = 0;

    // the gui component used to display the different instantiation
    // alternatives
    private JTabbedPane alternatives;

    /** the goal the application of the rule has to be performed */
    private final Goal goal;

    private JScrollPane tablePane;

    private final MainWindow mainWindow;

    /**
     * The dialog configures itself with title, layout, status, preference and visibility calls
     * while the receiver is still under initialization (EISOP initialization check) and passes
     * itself to {@link MainWindow#loadPreferences} as component; the effects only take place
     * after construction completes, suppressed with scoped keys. The {@code alternatives} and
     * {@code tablePane} fields are bound by the private layout methods.
     */
    @SuppressWarnings({ "nullness:initialization.fields.uninitialized",
        "nullness:method.invocation.invalid", "nullness:argument.type.incompatible", "NullAway" })
    public TacletMatchCompletionDialog(MainWindow parent, TacletInstantiationModel[] model,
            Goal goal, KeYMediator mediator) {
        super(parent, model, mediator);
        setName("tacletMatchDlg");
        this.mainWindow = parent;
        this.goal = goal;
        this.current = 0;
        dataTable = new DataTable[model.length];

        for (TacletInstantiationModel aModel : model) {
            aModel.prepareUnmatchedInstantiation();
        }

        setStatus();

        // layout dialog
        layoutDialog();
        pack();

        // reload previously set GUI
        mainWindow.loadPreferences(this);
        setLocationRelativeTo(parent);

        setVisible(true);

        this.focusFirstEditableCell();
    }

    private void focusFirstEditableCell() {
        for (int i = 0; i < model.length; i++) {
            if (model[i] != null) {
                var table = dataTable[i];
                for (int row = 0; row < table.getRowCount(); ++row) {
                    for (int column = 0; column < table.getColumnCount(); ++column) {
                        if (table.isCellEditable(row, column)) {
                            table.editCellAt(row, column);
                            table.changeSelection(row, column, false, false);
                            ((PositionSettable) table.getCellEditor(row, column)).requestFocus();
                            return;
                        }
                    }
                }
            }
        }
    }

    /**
     * update the status by the current model element.
     */
    public void setStatus() {
        setStatus(model[current].getStatusString());
    }

    private void layoutDialog() {

        JPanel tacletPanel = createTacletPanel();
        JPanel downPanel = new JPanel();
        downPanel.setLayout(new BoxLayout(downPanel, BoxLayout.Y_AXIS));
        downPanel.add(createInfoPanel());
        downPanel.add(createStatusPanel());
        downPanel.add(createButtonPanel(new ButtonListener()));

        JSplitPane splitPaneBot = new JSplitPane(JSplitPane.VERTICAL_SPLIT, tacletPanel, downPanel);
        // work around bug in com.togethersoft.util.ui.plaf.metal.OIMetalSplitPaneUI
        // {
        // public void setUI(javax.swing.plaf.SplitPaneUI ui) {
        // try{ super.setUI(ui); } catch(NullPointerException e)
        // { LOGGER.debug("Exception thrown by class TacletMatchCompletionDialog at setUI");}
        // }
        // };
        splitPaneBot.setResizeWeight(1);
        splitPaneBot.setName("tacletMatchDlg.splitBottom");

        JSplitPane splitPane =
            new JSplitPane(JSplitPane.VERTICAL_SPLIT, createTacletDisplay(), splitPaneBot);
        // {
        //
        // public void setUI(javax.swing.plaf.SplitPaneUI ui) {
        // try{ super.setUI(ui); } catch(NullPointerException e)
        // {LOGGER.debug("Exception thrown by class TacletMatchCompletionDialog at setUI"); }
        // }
        // };
        // work around bug in com.togethersoft.util.ui.plaf.metal.OIMetalSplitPaneUI
        splitPane.setName("tacletMatchDlg.split");

        getContentPane().add(splitPane);
        // add button listener
        updateDataModel();
    }

    private JPanel createTacletPanel() {
        // the tabbedPane contains different possible instantiations of
        // the applied Taclet
        JPanel panel = new JPanel(new GridLayout(1, 1));
        panel.setBorder(new TitledBorder("Variable Instantiations"));

        alternatives = new JTabbedPane();
        // some layout stuff
        EmptyBorder indents = new EmptyBorder(5, 5, 5, 5);

        for (int i = 0; i < model.length; i++) {
            JPanel tabContent = new JPanel();
            tabContent.setLayout(new BoxLayout(tabContent, BoxLayout.Y_AXIS));

            JPanel instPanel = createInstantiationDisplay(i);
            instPanel.setBorder(indents);
            tabContent.add(instPanel);

            if (!model[i].application().taclet().assumesSequent().isEmpty()) {

                TacletIfSelectionDialog ifSelection = new TacletIfSelectionDialog(model[i], this);
                dataTable[i].setIfSelectionPanel(ifSelection);
                tabContent.add(ifSelection);
            }
            alternatives.addTab("Alt " + i, tabContent);
            alternatives.setToolTipTextAt(i, "Instantiations Alternatives");
        }

        panel.add(alternatives);
        return panel;
    }

    /**
     * returns the current selected model
     *
     * @return the current selected model
     */
    protected int current() {
        return alternatives.getSelectedIndex();
    }

    protected void pushAllInputToModel() {
        pushAllInputToModel(current());
    }

    private void pushAllInputToModel(int i) {
        if (dataTable[i].hasIfSelectionPanel()) {
            TacletIfSelectionDialog ifSelection = dataTable[i].getIfSelectionPanel();
            if (ifSelection != null) {
                ifSelection.pushAllInputToModel();
            }
        }
        if (dataTable[i].isEditing()) {
            dataTable[i].getCellEditor().stopCellEditing();
        }
    }

    private JPanel createInstantiationDisplay(int i) {
        JPanel panel = new JPanel(new BorderLayout());
        // show instantiation
        dataTable[i] = new DataTable(this, i, mediator);
        dataTable[i].setRowHeight(48);
        tablePane = new JScrollPane(dataTable[i]);
        adaptSizes(dataTable[i]);
        panel.add(tablePane, BorderLayout.CENTER);
        return panel;
    }

    private void adaptSizes(DataTable dt) {
        int tableSize_x = dt.getTotalColumnWidth();
        int visible_rows = Math.min(dt.getRowCount(), 8);
        int tableSize_y = (visible_rows + 1) * 48;
        Dimension tableDim = new Dimension(tableSize_x, tableSize_y);
        // bugfix. march-09 m.u.:
        // removed calls to tablePane.setMinimumSize and setMaximumSize
        // because they prevented the scrollbar from appearing (esp. in
        // low screen resolution)
        tablePane.setPreferredSize(tableDim);
        validate();
    }

    private void setColumnName(int model, int col, String name) {
        dataTable[model].getColumn(dataTable[model].getColumnName(col)).setHeaderValue(name);
    }

    /** shows next instantiation suggestion */
    private void updateDataModel() {
        for (int i = 0; i < model.length; i++) {
            if (model[i] != null) {
                dataTable[i].setModel(model[i].tableModel());
                // sets column names
                setColumnName(i, 0, "Variable");
                setColumnName(i, 1, "Instantiation");
            }
        }
    }

    /**
     * save the preferences of this window prior to closing it.
     */
    @Override
    protected void closeDlg() {
        if (mainWindow != null) {
            mainWindow.savePreferences(this);
        }
        super.closeDlg();
    }

    class ButtonListener implements ActionListener {

        public ButtonListener() {
        }

        private void errorPositionKnown(@Nullable String errorMessage, int row, int col,
                boolean inIfSequent) {

            if (inIfSequent) {
                TacletIfSelectionDialog ifSelection = dataTable[current()].getIfSelectionPanel();
                if (ifSelection != null) {
                    ifSelection.requestFocusAt(row, col);
                }
            } else {
                // select table cell where the error occured
                // ALL THIS DOES NOT REALLY WORK!!! BUT WHY???
                final int tableCol = 1;
                dataTable[current()].editCellAt(row, tableCol);
                dataTable[current()].setEditingRow(row);
                dataTable[current()].setEditingColumn(tableCol);

                PositionSettable ed =
                    (PositionSettable) dataTable[current()].getCellEditor(row, tableCol);

                try {

                    ed.setCaretPosition(col - 1);

                } catch (IllegalArgumentException iae) {
                    LOGGER.debug("tacletmatchcompletiondialog:: something is "
                        + "wrong with the caret position calculation.");

                }
                ed.setVisible(true);
                ed.validate();
                ed.requestFocus();
            }
        }

        public void actionPerformed(ActionEvent e) {
            if (e.getSource() == cancelButton) {
                closeDialog();
            } else if (e.getSource() == applyButton) {
                try {
                    pushAllInputToModel();
                    TacletApp app = model[current()].createTacletApp();
                    if (app == null) {
                        JOptionPane.showMessageDialog(TacletMatchCompletionDialog.this,
                            "Could not apply rule", "Rule Application Failure",
                            JOptionPane.ERROR_MESSAGE);
                        return;
                    }
                    mediator().getUI().getProofControl().applyInteractive(app, goal);
                } catch (Exception exc) {
                    if (exc instanceof SVInstantiationExceptionWithPosition ex) {
                        errorPositionKnown(exc.getMessage(), ex.getPosition().line(),
                            ex.getPosition().column(), ex.inIfSequent());
                    }
                    LOGGER.error("", exc);
                    IssueDialog.showExceptionDialog(TacletMatchCompletionDialog.this, exc);
                    return;
                }
                InstantiationFileHandler.saveListFor(model[current()]);
                closeDialog();
            }
        }

        private void closeDialog() {
            closeDlg();
            setVisible(false);
            dispose();
        }

    }

    private static class DataTable extends JTable implements ModelChangeListener {

        private static final long serialVersionUID = 5988602390976062610L;

        final JTextArea inputArea = new BracketMatchingTextArea("Nothing", 3, 16);
        final InputEditor iEditor = new InputEditor(inputArea);
        final InputCellRenderer iRenderer = new InputCellRenderer();

        /** the number of the model the data table belongs to */
        private final int modelNr;

        /** the enclosing dialog */
        private final TacletMatchCompletionDialog owner;

        private final KeYMediator mediator;
        /**
         * the TacletIfSelectionPanel that shows the different possible instantiations of the
         * if-sequent or a manual entered instantiation. The value is null if and only if the taclet
         * has no if-sequent
         */
        private @Nullable TacletIfSelectionDialog ifSelectionPanel;

        /**
         * The table registers itself with the model, configures editors and installs the
         * drag-and-drop support while the receiver is still under initialization (EISOP
         * initialization check) and passes itself to the drop target, resizer and to
         * {@code addModelChangeListener}; the effects only take place after construction
         * completes, suppressed with scoped keys.
         */
        @SuppressWarnings({ "nullness:method.invocation.invalid",
            "nullness:argument.type.incompatible" })
        private DataTable(TacletMatchCompletionDialog owner, int modelNr, KeYMediator mediator) {

            super(owner.model[modelNr].tableModel());
            this.modelNr = modelNr;
            this.owner = owner;
            this.mediator = mediator;
            owner.model[modelNr].addModelChangeListener(this);
            setUpEditor();

            // And now the Drag'n'drop stuff ...
            DropTarget aDropTarget = new DropTarget(this, new DropTargetListener() {

                public void dragEnter(DropTargetDragEvent event) {}

                public void dragExit(DropTargetEvent event) {}

                public void dragOver(DropTargetDragEvent event) {}

                public void drop(DropTargetDropEvent event) {

                    String droppedString;

                    Point dropLocation = event.getLocation();
                    final DataTable dt = DataTable.this;
                    int row = dt.rowAtPoint(dropLocation);
                    int column = dt.columnAtPoint(dropLocation);

                    if ((row != -1) && (column == 1) && dt.isCellEditable(row, column)) {
                        // The point lies within the table and within the instantiation
                        // column ...

                        try {
                            Transferable transferable = event.getTransferable();
                            if (transferable.isDataFlavorSupported(
                                PosInSequentTransferable.POS_IN_SEQUENT_TRANSFER)) {

                                event.acceptDrop(DnDConstants.ACTION_MOVE);
                                PosInSequent pis = (PosInSequent) transferable.getTransferData(
                                    PosInSequentTransferable.POS_IN_SEQUENT_TRANSFER);

                                var pio = Objects.requireNonNull(pis.getPosInOccurrence(),
                                    "the dropped term has a position in the sequent");
                                JTerm term = (JTerm) pio.subTerm();

                                // Reactivate this when the parser is fully capable again.
                                // droppedString = LogicPrinter.quickPrintTerm(term,
                                // mediator.getServices(),
                                // mediator.getNotationInfo().isPrettySyntax(), false);
                                droppedString = printTerm(mediator, term);

                                if (droppedString != null) {

                                    DataTable.this.setValueAt(droppedString, row, column);
                                    DataTable.this.repaint();
                                }
                                event.getDropTargetContext().dropComplete(true);

                            } else if (transferable
                                    .isDataFlavorSupported(DataFlavor.stringFlavor)) {

                                event.acceptDrop(DnDConstants.ACTION_MOVE);
                                droppedString =
                                    (String) transferable.getTransferData(DataFlavor.stringFlavor);
                                // now set the new entry in the table ...

                                if (droppedString != null) {

                                    DataTable.this.setValueAt(droppedString, row, column);
                                    DataTable.this.repaint();
                                }
                                event.getDropTargetContext().dropComplete(true);
                            } else {
                                event.rejectDrop();
                            }
                        } catch (IOException | UnsupportedFlavorException exception) {
                            LOGGER.warn("Drop failed", exception);
                            event.rejectDrop();
                        }
                    } else {
                        event.rejectDrop();
                    }
                }

                public void dropActionChanged(DropTargetDragEvent dtde) {}
            });

            this.setDropTarget(aDropTarget);
            new TableRowResizer(this);

        } // end constructor

        /** Provide sane single-click editing in table */
        public javax.swing.table.TableCellEditor getCellEditor(int row, int col) {
            return iEditor;
        }

        public TableCellRenderer getCellRenderer(int row, int col) {
            return iRenderer;
        }

        public Object getValueAt(int x, int y) {
            Object value = super.getValueAt(x, y);
            if (value == null) {
                return "";
            }
            return value;
        }

        private void setUpEditor() {
            setDefaultEditor(String.class, iEditor);

        }

        /** sets the if selection panel */
        private void setIfSelectionPanel(TacletIfSelectionDialog ifSelectionPanel) {
            this.ifSelectionPanel = ifSelectionPanel;
        }

        /**
         * returns the if selection panel
         *
         * @return the if selection panel, null if not available
         */
        private @Nullable TacletIfSelectionDialog getIfSelectionPanel() {
            return ifSelectionPanel;
        }

        /**
         * returns true the model has a non empty if sequent and the ifSelectionPanel has been
         * created and set. So that the method getIfSelectionPanel will not return null
         *
         * @return true iff getIfSelectionPanel does not return null
         */
        private boolean hasIfSelectionPanel() {
            return getIfSelectionPanel() != null;
        }

        @Override
        public void modelChanged(ModelEvent me) {
            if (me.getSource() instanceof TacletInstantiationModel) {
                setModel(((TacletInstantiationModel) me.getSource()).tableModel());
                repaint();
            }
        }

        public int getTotalColumnWidth() {
            return getColumnModel().getTotalColumnWidth();
        }

        // public int getRowHeight(int row) {
        // if (rowHeights==null) return 48;
        // return rowHeights[row]*16;
        // }

        public void editingStopped(ChangeEvent e) {
            if (modelNr == owner.current()) {
                super.editingStopped(e);
                owner.pushAllInputToModel(modelNr);
                if (owner.checkAfterEachInput()) {
                    owner.setStatus(owner.model[modelNr].getStatusString());
                }
            }
        }

        class InputEditor extends DefaultCellEditor implements PositionSettable {

            private static final long serialVersionUID = 1547755822847646366L;
            final JPanel editPanel;
            final JTextArea textarea;

            /**
             * The editor configures itself with the click-count and drop-target calls while the
             * receiver is still under initialization (EISOP initialization check); the effects
             * only take place after construction completes, suppressed with a scoped key.
             */
            @SuppressWarnings("nullness:method.invocation.invalid")
            public InputEditor(JTextArea ta) {
                super(new JCheckBox()); // Unfortunately, the constructor
                // expects a check box, combo box,
                // or text field.
                textarea = ta;
                editPanel = new JPanel();
                editPanel.setLayout(new BoxLayout(editPanel, BoxLayout.X_AXIS));
                editPanel.add(
                    new JScrollPane(textarea, ScrollPaneConstants.VERTICAL_SCROLLBAR_AS_NEEDED,
                        ScrollPaneConstants.HORIZONTAL_SCROLLBAR_AS_NEEDED));
                // JPanel buttonPanel=new JPanel(new BorderLayout());
                Insets zeroIn = new Insets(0, 0, 0, 0);
                JButton less = new JButton("-");
                less.setMargin(zeroIn);
                JButton more = new JButton("+");
                more.setMargin(zeroIn);
                // Dimension small=new Dimension(20,9999);
                // buttonPanel.setMaximumSize(small);
                // buttonPanel.setPreferredSize(small);
                Dimension smallSq = new Dimension(20, 20);
                less.setMaximumSize(smallSq);
                less.setMinimumSize(smallSq);
                less.setPreferredSize(smallSq);
                more.setMaximumSize(smallSq);
                more.setMinimumSize(smallSq);
                more.setPreferredSize(smallSq);
                less.addActionListener(e -> {
                    if (textarea.getRows() > 3) {
                        textarea.setRows(textarea.getRows() - 1);
                        setRowHeight(getSelectedRow(), getRowHeight(getSelectedRow()) - 16);
                        setValueAt(textarea.getText(), getSelectedRow(), getSelectedColumn());
                    }
                });
                more.addActionListener(e -> {
                    textarea.setRows(textarea.getRows() + 1);
                    setRowHeight(getSelectedRow(), getRowHeight(getSelectedRow()) + 16);
                    setValueAt(textarea.getText(), getSelectedRow(), getSelectedColumn());
                });
                // buttonPanel.add(less, BorderLayout.SOUTH);
                // buttonPanel.add(more, BorderLayout.NORTH);
                // editPanel.add(buttonPanel);
                editorComponent = editPanel;
                setClickCountToStart(1);
                DropTarget aDropTarget = new DropTarget(ta, new DropTargetListener() {
                    public void dragEnter(DropTargetDragEvent event) {}

                    public void dragExit(DropTargetEvent event) {}

                    public void dragOver(DropTargetDragEvent event) {}

                    public void drop(DropTargetDropEvent event) {
                        Transferable transferable = event.getTransferable();
                        if (transferable.isDataFlavorSupported(
                            PosInSequentTransferable.POS_IN_SEQUENT_TRANSFER)) {

                            try {
                                event.acceptDrop(DnDConstants.ACTION_MOVE);
                                PosInSequent pis = (PosInSequent) transferable.getTransferData(
                                    PosInSequentTransferable.POS_IN_SEQUENT_TRANSFER);
                                var pio = Objects.requireNonNull(pis.getPosInOccurrence(),
                                    "the dropped term has a position in the sequent");
                                JTerm term = (JTerm) pio.subTerm();
                                // Reactivate this when the parser is fully capable again.
                                // String droppedString = LogicPrinter.quickPrintTerm(term,
                                // mediator.getServices(),
                                // mediator.getNotationInfo().isPrettySyntax(), false);
                                String droppedString = printTerm(mediator, term);

                                if (droppedString != null) {

                                    int pos = textarea.viewToModel2D(event.getLocation());
                                    textarea.insert(droppedString, pos);
                                }
                                event.getDropTargetContext().dropComplete(true);
                            } catch (Exception e) {
                                event.rejectDrop();
                            }

                        } else if (transferable.isDataFlavorSupported(DataFlavor.stringFlavor)) {
                            event.acceptDrop(DnDConstants.ACTION_MOVE);
                            try {
                                String droppedString =
                                    (String) transferable.getTransferData(DataFlavor.stringFlavor);
                                int pos = textarea.viewToModel2D(event.getLocation());
                                textarea.insert(droppedString, pos);
                                event.getDropTargetContext().dropComplete(true);
                            } catch (UnsupportedFlavorException | IOException e) {
                                LOGGER.warn("Drop failed", e);
                                event.rejectDrop();
                            }
                        } else {
                            event.rejectDrop();
                        }

                    }

                    public void dropActionChanged(DropTargetDragEvent dtde) {}
                });
                ta.setDropTarget(aDropTarget);
            }

            protected void fireEditingStopped() {
                super.fireEditingStopped();
            }

            public Object getCellEditorValue() {
                return textarea.getText();
            }

            public void setCaretPosition(int i) {
                textarea.setCaretPosition(i);
            }

            public void setVisible(boolean b) {
                textarea.setVisible(b);
            }

            public void validate() {
                textarea.validate();
            }

            public void requestFocus() {
                textarea.requestFocus();
            }

            public Component getTableCellEditorComponent(JTable table, Object value,
                    boolean isSelected, int row, int column) {
                if (value == null) {
                    value = "";
                }
                textarea.setText(value.toString());
                textarea.setRows(getRowHeight(row) / 16);
                return editorComponent;
            }

        }

        class InputCellRenderer extends DefaultTableCellRenderer {

            /**
             *
             */
            private static final long serialVersionUID = -7270236368657110379L;
            final JTextArea ta = new JTextArea("nothing");

            public Component getTableCellRendererComponent(JTable table, @Nullable Object obj,
                    boolean isSelected, boolean hasFocus, int row, int column) {
                if (obj == null) {
                    obj = "";
                }
                ta.setRows(getRowHeight(row) / 16);
                ta.setText(obj.toString());
                if (table.isCellEditable(row, column)) {
                    ta.setBackground(Color.white);
                    ta.setForeground(Color.black);
                } else {
                    ta.setBackground(new Color(215, 215, 215));
                    ta.setForeground(Color.black);
                }
                return ta;
            }
        }
    }

    private static String printTerm(KeYMediator mediator, JTerm term) {
        final NotationInfo ni = new NotationInfo();

        Services services = mediator.getServices();
        if (services == null) {
            // the term view is only printed while a proof is loaded
            throw new NullPointerException("No services available for printing.");
        }
        final JTerm t = TermLabelManager.removeIrrelevantLabels(term, services);
        LogicPrinter p = LogicPrinter.purePrinter(ni, services);
        boolean pretty = mediator.getNotationInfo().isPrettySyntax();
        ni.refresh(services, pretty, false, false);
        Map<Object, Notation> tbl = ni.getNotationTable();

        if (pretty) {
            // While the parser is not fully capable, deactivate a few things.
            // Some of them seem to be implemented by now: Commenting out. Recomment if necessary.
            final LocSetLDT setLDT = services.getTypeConverter().getLocSetLDT();
            tbl.remove(setLDT.getUnion());
            tbl.remove(setLDT.getIntersect());
            tbl.remove(setLDT.getSetMinus());
            tbl.remove(setLDT.getElementOf());
            tbl.remove(setLDT.getSubset());
            // tbl.remove(setLDT.getEmpty());
            // tbl.remove(setLDT.getAllFields());
            tbl.remove(IObserverFunction.class);
            tbl.remove(IProgramMethod.class);
        }

        p.printTerm(t);
        return p.result();
    }

    interface PositionSettable {
        void setCaretPosition(int i);

        void setVisible(boolean b);

        void validate();

        void requestFocus();
    }
}
