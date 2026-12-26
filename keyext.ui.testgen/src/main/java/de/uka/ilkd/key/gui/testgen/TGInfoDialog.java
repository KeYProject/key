/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.gui.testgen;

import java.awt.*;
import java.awt.event.ActionEvent;
import javax.swing.*;
import javax.swing.text.DefaultCaret;

import de.uka.ilkd.key.gui.MainWindow;
import de.uka.ilkd.key.gui.actions.KeyAction;
import de.uka.ilkd.key.testgen.TGReporter;
import de.uka.ilkd.key.testgen.smt.testgen.TGPhase;
import de.uka.ilkd.key.testgen.smt.testgen.TestGenerationLifecycleListener;
import de.uka.ilkd.key.util.ThreadUtilities;

import org.jspecify.annotations.NonNull;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

public class TGInfoDialog extends JDialog {
    private static final Logger LOGGER = LoggerFactory.getLogger(TGInfoDialog.class);
    private final @NonNull JTextArea textArea;
    private final @NonNull JButton stopButton;
    private final @NonNull JButton exitButton;
    private final @NonNull JButton startButton;

    private transient TGWorker worker;

    private final KeyAction actionStop = new KeyAction() {
        {
            setName("Stop");
        }

        @Override
        public void actionPerformed(ActionEvent e) {
            // This method delegates the request only to the UserInterfaceControl
            // which implements the functionality. No functionality is allowed in this method body!
            new Thread(() -> {
                MainWindow.getInstance().getMediator().getUI().getProofControl()
                        .stopAndWaitAutoMode();
                ThreadUtilities.invokeOnEventQueue(() -> exitButton.setEnabled(true));
            }).start();
        }
    };

    private final AbstractAction actionExit = new KeyAction() {
        {
            setName("Exit");
        }

        @Override
        public void actionPerformed(ActionEvent e) {
            TGInfoDialog.this.dispose();
        }
    };

    private final KeyAction actionStart = new KeyAction() {
        {
            setName("Start");
        }

        @Override
        public void actionPerformed(ActionEvent e) {
            worker = new TGWorker(TGInfoDialog.this);
            worker.start();
        }
    };

    private final TestGenerationLifecycleListener logger = new TestGenerationLifecycleListener() {
        @Override
        public void writeln(Object sender, String message) {
            ThreadUtilities.invokeOnEventQueue(() -> textArea.append(message + "\n"));
        }

        @Override
        public void writeException(Object sender, Throwable throwable) {
            LOGGER.warn("Exception", throwable);
            ThreadUtilities
                    .invokeOnEventQueue(() -> textArea.append("Error: " + throwable.getMessage()));
        }

        @Override
        public void phase(Object sender, TGPhase phase) {

        }

        @Override
        public void finish(Object sender) {
            ThreadUtilities.invokeOnEventQueue(() -> exitButton.setEnabled(true));
        }
    };

    public TGInfoDialog(Window owner) {
        super(owner);

        // init members
        textArea = new JTextArea();
        stopButton = new JButton(actionStop);
        exitButton = new JButton(actionExit);
        startButton = new JButton(actionStart);

        // configure properties
        setModal(false);
        setTitle("Test Suite Generation");
        setSize(1000, 700);
        setDefaultCloseOperation(DISPOSE_ON_CLOSE);
        setLayout(new BorderLayout());

        final JScrollPane scrollpane = new JScrollPane(textArea);
        final DefaultCaret caret = (DefaultCaret) textArea.getCaret();
        final JPanel flowPanel = new JPanel(new FlowLayout());

        scrollpane.setHorizontalScrollBarPolicy(ScrollPaneConstants.HORIZONTAL_SCROLLBAR_AS_NEEDED);
        scrollpane.setVerticalScrollBarPolicy(ScrollPaneConstants.VERTICAL_SCROLLBAR_ALWAYS);
        caret.setUpdatePolicy(DefaultCaret.ALWAYS_UPDATE);
        exitButton.setEnabled(false);

        // build ui tree
        flowPanel.add(startButton);
        flowPanel.add(stopButton);
        flowPanel.add(exitButton);
        add(scrollpane, BorderLayout.CENTER);
        add(flowPanel, BorderLayout.SOUTH);
        add(new TestgenOptionsPanel(), BorderLayout.EAST);
    }

    public KeyAction getActionStop() {
        return actionStop;
    }

    public AbstractAction getActionExit() {
        return actionExit;
    }

    public KeyAction getActionStart() {
        return actionStart;
    }

    public TGReporter getLogger() {
        return new TGReporter(logger);
    }
}
