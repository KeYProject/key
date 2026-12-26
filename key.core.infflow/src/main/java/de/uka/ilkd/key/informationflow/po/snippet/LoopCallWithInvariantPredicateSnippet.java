/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.informationflow.po.snippet;

import de.uka.ilkd.key.java.ast.StatementBlock;
import de.uka.ilkd.key.logic.op.IProgramMethod;
import de.uka.ilkd.key.speclang.LoopSpecification;
import de.uka.ilkd.key.util.MiscTools;

import org.jspecify.annotations.NonNull;

public class LoopCallWithInvariantPredicateSnippet extends TwoStateMethodPredicateSnippet {

    @Override
    @NonNull
    String generatePredicateName(@NonNull IProgramMethod pm, StatementBlock block,
            @NonNull LoopSpecification loopInv) {
        final String nameString = MiscTools.toValidTacletName(
            "EXECUTION_OF_LOOP_" + "at_line_" + loopInv.getLoop().getStartPosition().line()
                + "_in_" + pm.getUniqueName() + "_WITH_INV").toString();
        return nameString;
    }
}
