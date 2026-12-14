/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule.metaconstruct.arith;

import java.math.BigInteger;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.ldt.IntegerLDT;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.op.AbstractTermTransformer;
import de.uka.ilkd.key.rule.inst.SVInstantiations;

import org.key_project.logic.Name;

import org.jspecify.annotations.NullMarked;


@NullMarked
public abstract class MetaShift extends AbstractTermTransformer {

    public final static BigInteger INT_MIN_VALUE = BigInteger.valueOf(Integer.MIN_VALUE);
    public final static BigInteger INT_MAX_VALUE = BigInteger.valueOf(Integer.MAX_VALUE);


    protected MetaShift(Name name) {
        super(name, 2);
    }


    public JTerm transform(JTerm term, SVInstantiations svInst, Services services) {
        JTerm arg1 = term.sub(0);
        JTerm arg2 = term.sub(1);
        BigInteger left;
        BigInteger right;

        final IntegerLDT intLDT = services.getTypeConverter().getIntegerLDT();
        left = new BigInteger(intLDT.convertToDecimalString(arg1));
        right = new BigInteger(intLDT.convertToDecimalString(arg2));

        BigInteger result = left;
        do {

            BigInteger rightActual = right;

            if (rightActual.compareTo(INT_MIN_VALUE) <= 0) {
                rightActual = INT_MIN_VALUE;
            } else {
                if (rightActual.compareTo(INT_MAX_VALUE) >= 0) {
                    rightActual = INT_MAX_VALUE;
                }
            }

            result = shiftOp(result, rightActual);

            right = right.subtract(rightActual);

        } while (!right.equals(BigInteger.ZERO) && !result.equals(BigInteger.ZERO) // if the result
                                                                                   // is zero
                                                                                   // nothing
                                                                                   // changes
                                                                                   // anymore, so we
                                                                                   // can exit the
                                                                                   // loop
        );

        return services.getTermBuilder().zTerm(result.toString());
    }


    protected abstract BigInteger shiftOp(BigInteger result, BigInteger rightOp);
}
