/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.gui.actions;

import java.awt.*;
import java.awt.BorderLayout;
import java.awt.Dimension;
import java.awt.event.ActionEvent;
import javax.swing.*;
import javax.swing.AbstractAction;
import javax.swing.JButton;
import javax.swing.JDialog;
import javax.swing.JTextArea;

import de.uka.ilkd.key.core.KeYMediator;
import de.uka.ilkd.key.gui.MainWindow;
import de.uka.ilkd.key.gui.ProofScriptWorker;
import de.uka.ilkd.key.nparser.ParsingFacade;

import org.jspecify.annotations.NonNull;

/**
 * The Class ProofScriptInputAction.
 *
 * @author lanzinger
 */
public class ProofScriptInputAction extends AbstractAction {

    private static final long serialVersionUID = -1193756128644859298L;

    /**
     * The mediator.
     */
    private final KeYMediator mediator;

    /**
     * Instantiates a new proof script input action.
     *
     * @param mediator the mediator
     */
    public ProofScriptInputAction(KeYMediator mediator) {
        super("Input proof script...");
        this.mediator = mediator;
    }

    @Override
    public void actionPerformed(ActionEvent e) {
        Window win = new Window(MainWindow.getInstance(), mediator);
        win.setVisible(true);
    }

    private static final class Window extends JDialog {

        private static final long serialVersionUID = -6219149431583804843L;

        private Window(@NonNull MainWindow mainWindow, @NonNull KeYMediator mediator) {
            super(mainWindow, "Enter proof script");

            JTextArea textArea = new JTextArea();
            JButton okButton = new JButton("OK");

            okButton.addActionListener(event -> {
                var script = ParsingFacade.parseScript(textArea.getText());
                ProofScriptWorker psw = new ProofScriptWorker(
                    mediator, script, mediator.getSelectedGoal());
                dispose();

                psw.init();
                psw.execute();
            });

            setLayout(new BorderLayout());
            add(textArea, BorderLayout.CENTER);
            add(okButton, BorderLayout.PAGE_END);

            setSize(new Dimension(mainWindow.getWidth() / 3, mainWindow.getHeight() / 2));
            setLocationRelativeTo(mainWindow);
        }
    }
}
