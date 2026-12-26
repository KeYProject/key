/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.gui.nodeviews;

import de.uka.ilkd.key.control.TermLabelVisibilityManager;
import de.uka.ilkd.key.core.KeYMediator;
import de.uka.ilkd.key.pp.NotationInfo;
import de.uka.ilkd.key.pp.SequentViewLogicPrinter;
import de.uka.ilkd.key.ui.ConsoleUserInterfaceControl;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNull;

/**
 * Documents the proof-less startup path of the sequent views: the mediator has no services before
 * a proof is selected, so building the position printer must accept absent services.
 */
class SequentViewNullServicesTest {

    @Test
    void positionPrinterAcceptsNoServices() {
        assertNotNull(SequentViewLogicPrinter.positionPrinter(new NotationInfo(), null,
            new TermLabelVisibilityManager()));
    }

    @Test
    void mediatorHasNoServicesBeforeProofSelection() {
        KeYMediator mediator = new ConsoleUserInterfaceControl(false).getMediator();

        assertNull(mediator.getServices());
    }
}
