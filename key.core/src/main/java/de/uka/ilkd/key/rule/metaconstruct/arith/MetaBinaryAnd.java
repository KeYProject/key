/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule.metaconstruct.arith;

import java.math.BigInteger;

import de.uka.ilkd.key.rule.metaconstruct.TransformerMeta;

import org.key_project.logic.Name;

/**
 * Metaoperator for the bitwise AND of two integer literals.
 */
@TransformerMeta(name = "#BinaryAnd")
public final class MetaBinaryAnd extends MetaArithBitMaskOp {

    public MetaBinaryAnd() {
        super(new Name("#BinaryAnd"));
    }


    @Override
    protected BigInteger bitmaskOp(BigInteger left, BigInteger right) {
        return left.and(right);
    }
}
