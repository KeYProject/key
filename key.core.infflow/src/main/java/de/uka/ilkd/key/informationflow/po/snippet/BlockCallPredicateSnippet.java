/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.informationflow.po.snippet;

import de.uka.ilkd.key.java.ast.StatementBlock;
import de.uka.ilkd.key.logic.op.IProgramMethod;
import de.uka.ilkd.key.speclang.LoopSpecification;
import de.uka.ilkd.key.util.MiscTools;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;


/**
 * Generate term "self != null".
 * <p/>
 *
 * @author christoph
 */
@NullMarked
class BlockCallPredicateSnippet extends TwoStateMethodPredicateSnippet {

    @Override
    String generatePredicateName(IProgramMethod pm, StatementBlock block,
            LoopSpecification loopInv) {
        final String nameString =
            MiscTools
                    .toValidTacletName("RELATED_BY_BLOCK_" + "at_line_"
                        + block.getStartPosition().line() + "_in_" + pm.getUniqueName())
                    .toString();
        return nameString;
    }
}
