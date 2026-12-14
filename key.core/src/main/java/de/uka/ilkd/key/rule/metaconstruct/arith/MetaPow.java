/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule.metaconstruct.arith;

import java.math.BigInteger;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.ldt.IntegerLDT;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.TermBuilder;
import de.uka.ilkd.key.logic.op.AbstractTermTransformer;
import de.uka.ilkd.key.rule.inst.SVInstantiations;
import de.uka.ilkd.key.rule.metaconstruct.TransformerMeta;

import org.key_project.logic.Name;

import org.jspecify.annotations.NullMarked;


/**
 * Computes the pow function for literals. Computation fails if second argument is negative or
 * exceeds Integer.MAX_VALUE (the latter due to restrictions of class BigInteger).
 *
 */
@TransformerMeta(name = "#pow")
@NullMarked
public final class MetaPow extends AbstractTermTransformer {

    public MetaPow() {
        super(new Name("#pow"), 2);
    }

    /** calculates the resulting term. */
    public JTerm transform(JTerm term, SVInstantiations svInst, Services services) {
        final JTerm arg1 = term.sub(0);
        final JTerm arg2 = term.sub(1);

        final IntegerLDT intLDT = services.getTypeConverter().getIntegerLDT();
        final BigInteger bigIntArg1 =
            new BigInteger(intLDT.convertToDecimalString(arg1));
        final BigInteger bigIntArg2 =
            new BigInteger(intLDT.convertToDecimalString(arg2));

        final TermBuilder tb = services.getTermBuilder();
        BigInteger result;
        try {
            result = bigIntArg1.pow(bigIntArg2.intValue());
        } catch (ArithmeticException ae) {
            /*
             * in this case the computation of the value fails and we need to ensure that it fails
             * gracefully, i.e. that it does not change the original term which is pow(arg1, arg2)
             * Attention: Do not return <code>term</code> as this has the {@link TermTransformer}
             * MetaPow (<code>#pow</code>) as top level operator which is supposed to only occur
             * in rules (and which has {@link AbstractTermTransformer#MetaSort} as sort and not
             * <code>int</code>.
             */
            return tb.func(services.getTypeConverter().getIntegerLDT().getPow(), arg1, arg2);
        }

        return services.getTermBuilder().zTerm(result.toString());
    }
}
