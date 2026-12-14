/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.gui;

import java.awt.*;
import java.awt.Dialog.ModalityType;
import java.net.URI;
import java.util.List;
import java.util.concurrent.CancellationException;
import java.util.function.Consumer;
import javax.swing.*;
import javax.swing.text.BadLocationException;
import javax.swing.text.Document;

import de.uka.ilkd.key.core.InterruptListener;
import de.uka.ilkd.key.core.KeYMediator;
import de.uka.ilkd.key.core.KeYSelectionModel;
import de.uka.ilkd.key.nparser.KeyAst;
import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.scripts.ProofScriptEngine;
import de.uka.ilkd.key.scripts.ScriptException;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

/**
 * Executes s given script.
 */
@NullMarked
public class ProofScriptWorker extends SwingWorker<@Nullable Object, ProofScriptEngine.Message>
        implements InterruptListener {
    private static final Logger LOGGER = LoggerFactory.getLogger(ProofScriptWorker.class);

    private final KeYMediator mediator;
    private final KeyAst.ProofScript script;

    /**
     * The initially selected goal.
     */
    private final @Nullable Goal initiallySelectedGoal;

    /**
     * The proof script engine.
     */
    private @Nullable ProofScriptEngine engine;

    private final JDialog monitor = new JDialog(MainWindow.getInstance(),
        "Running Script ...", ModalityType.MODELESS);
    private final JTextArea logArea = new JTextArea();

    /**
     * Forwards engine messages to the SwingWorker publish channel.
     *
     * <p>
     * The observer is only handed to the engine after construction (via
     * {@link ProofScriptEngine#setCommandMonitor(Consumer)} inside {@link #doInBackground()}), so
     * it never fires while the worker is still under initialization; the EISOP initialization
     * check nevertheless analyzes the field initializer's method reference under initialization,
     * suppressed with a scoped key.
     */
    @SuppressWarnings("nullness:methodref.receiver.bound.invalid")
    private final Consumer<ProofScriptEngine.Message> observer = this::publish;

    /**
     * Instantiates a new proof script worker.
     *
     * @param mediator the mediator
     * @param script the script
     */
    public ProofScriptWorker(KeYMediator mediator, KeyAst.ProofScript script) {
        this(mediator, script, null);
    }

    /**
     * Instantiates a new proof script worker.
     *
     * @param mediator the mediator
     * @param script the script
     * @param initiallySelectedGoal the initially selected goal
     */
    public ProofScriptWorker(KeYMediator mediator, KeyAst.ProofScript script,
            @Nullable Goal initiallySelectedGoal) {
        this.mediator = mediator;
        this.script = script;
        this.initiallySelectedGoal = initiallySelectedGoal;
    }

    @Override
    protected @Nullable Object doInBackground() throws Exception {
        try {
            Proof proof = mediator.getSelectedProof();
            if (proof == null) {
                // executing a script requires an open proof
                throw new NullPointerException("No proof selected.");
            }
            engine = new ProofScriptEngine(proof);
            engine.setInitiallySelectedGoal(initiallySelectedGoal);
            engine.setCommandMonitor(observer);
            engine.execute(mediator.getUI(), script);
        } catch (InterruptedException ex) {
            LOGGER.debug("Proof macro has been interrupted:", ex);
        }
        return null;
    }

    private void makeDialog() {
        URI uri = script.getStartLocation().getFileUri();
        Container cp = monitor.getContentPane();
        logArea.setFont(new Font(Font.MONOSPACED, Font.PLAIN, 12));
        logArea.setEditable(false);
        logArea.setText("Running script from URL '" + uri + "':\n");
        cp.add(new JScrollPane(logArea), BorderLayout.CENTER);

        JButton cancelButton = new JButton("Cancel");
        cancelButton.addActionListener(e -> interruptionPerformed());
        JPanel panel = new JPanel(new FlowLayout());
        panel.add(cancelButton);
        cp.add(panel, BorderLayout.SOUTH);

        monitor.setSize(750, 400);
        monitor.setLocationRelativeTo(MainWindow.getInstance());
    }

    /**
     * Appends the chunks produced by the script engine to the log area.
     *
     * <p>
     * Inserting without special attributes passes {@code null} as the attribute set, which the
     * document treats as "use the current attributes"; the JDK declares a non-null parameter, so
     * the deliberate {@code null} is suppressed with a scoped key.
     */
    @SuppressWarnings("nullness:argument.type.incompatible")
    @Override
    protected void process(List<ProofScriptEngine.Message> chunks) {
        Document doc = logArea.getDocument();
        for (ProofScriptEngine.Message info : chunks) {
            var message = new StringBuilder("\n---\n");
            if (info instanceof ProofScriptEngine.EchoMessage(String msg)) {
                message.append(msg);
            } else {
                var exec = (ProofScriptEngine.ExecuteInfo) info;
                if (exec.command().startsWith("'echo ")) {
                    continue;
                }
                // bind the location to a local: accessor calls are not refined by the checker
                var location = java.util.Objects.requireNonNull(exec.location());
                URI fileUri = location.getFileUri();
                if (fileUri != null) {
                    message.append(fileUri).append(":");
                }
                message.append(location.getPosition().line())
                        .append(": Executing on goal ").append(exec.nodeSerial()).append('\n')
                        .append(exec.command());
            }
            try {
                doc.insertString(doc.getLength(), message.toString(), null);
            } catch (BadLocationException e) {
                LOGGER.warn("Failed to insert string", e);
            }
        }
    }

    /*
     * initiate the GUI stuff and relay to superclass
     */
    public void init() {
        Proof proof = initiallySelectedGoal != null ? initiallySelectedGoal.proof()
                : mediator.getSelectedProof();
        if (proof == null) {
            // the auto mode requires the proof it is started on
            throw new NullPointerException("No proof selected.");
        }
        mediator.initiateAutoMode(proof, true);
        mediator.addInterruptedListener(this);
        makeDialog();
        monitor.setVisible(true);
    }

    /*
     * finalise the GUI stuff
     */
    @Override
    public void done() {
        monitor.setVisible(false);

        try {
            get();
        } catch (CancellationException ex) {
            LOGGER.info("Scripting was cancelled.");
        } catch (Throwable ex) {
            LOGGER.error("", ex);
            IssueDialog.showExceptionDialog(MainWindow.getInstance(), ex);
        }

        mediator.removeInterruptedListener(this);

        final Proof proof = initiallySelectedGoal != null ? initiallySelectedGoal.proof()
                : mediator.getSelectedProof();
        if (proof == null) {
            // the mode is finished on the proof it was started on
            throw new NullPointerException("No proof selected.");
        }
        mediator.finishAutoMode(proof, true, this::selectGoalOrNode);
    }

    private void selectGoalOrNode() {
        final KeYSelectionModel selectionModel = mediator.getSelectionModel();
        final Proof proof = mediator.getSelectedProof();
        if (proof != null && !proof.closed() && engine != null) {
            try {
                selectionModel
                        .setSelectedGoal(engine.getStateMap().getFirstOpenAutomaticGoal());
                return;
            } catch (ScriptException e) {
                LOGGER.warn("Script threw exception", e);
            } catch (Exception e) {
                LOGGER.warn("Unexpected exception", e);
            }
        }
        selectionModel.defaultSelection();
    }

    @Override
    public void interruptionPerformed() {
        // just notify the thread that the button has been pressed
        cancel(true);
    }

}
