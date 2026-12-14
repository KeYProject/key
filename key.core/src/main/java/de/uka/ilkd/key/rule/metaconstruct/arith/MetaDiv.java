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
import de.uka.ilkd.key.logic.op.JFunction;
import de.uka.ilkd.key.rule.inst.SVInstantiations;
import de.uka.ilkd.key.rule.metaconstruct.TransformerMeta;
import de.uka.ilkd.key.util.Debug;

import org.key_project.logic.Name;
import org.key_project.logic.op.Function;
import org.key_project.logic.sort.Sort;

/**
 * Metaoperator for dividing two integer literals with Java integer division semantics, including
 * handling division by zero.
 */
@TransformerMeta(name = "#div")
public final class MetaDiv extends AbstractTermTransformer {

    public MetaDiv() {
        super(new Name("#div"), 2);
    }


    /**
     * checks whether the result is consistent with the axiom div_axiom
     */
    private boolean checkResult(BigInteger a, BigInteger b, BigInteger result) {

        // (gt(b,0) -> (leq(0,sub(a,mul(result,b))) & lt(sub(a,mul(result,b)),b)) )
        if (b.compareTo(BigInteger.ZERO) > 0) {
            return ((BigInteger.ZERO.compareTo(a.subtract(result.multiply(b))) <= 0)
                    && (a.subtract(result.multiply(b)).compareTo(b) < 0));
        }

        // ( lt(b,0) -> (leq(0,sub(a,mul(result,b))) & lt(sub(a,mul(result,b)),neg(b))) )
        if (b.compareTo(BigInteger.ZERO) < 0) {
            return ((BigInteger.ZERO.compareTo(a.subtract(result.multiply(b))) <= 0)
                    && (a.subtract(result.multiply(b)).compareTo(b.negate()) < 0));
        }

        return false;
    }


    /** calculates the resulting term. */
    public JTerm transform(JTerm term, SVInstantiations svInst, Services services) {
        JTerm arg1 = term.sub(0);
        JTerm arg2 = term.sub(1);
        BigInteger bigIntArg1;
        BigInteger bigIntArg2;

        final IntegerLDT intLDT = services.getTypeConverter().getIntegerLDT();
        bigIntArg1 = new BigInteger(intLDT.convertToDecimalString(arg1));
        bigIntArg2 = new BigInteger(intLDT.convertToDecimalString(arg2));
        if (bigIntArg2.compareTo(new BigInteger("0")) == 0) {
            Name undefName = new Name("undef(" + term + ")");
            Function undef = services.getNamespaces().functions().lookup(undefName);
            if (undef == null) {
                undef = new JFunction(undefName,
                    services.getTypeConverter().getIntegerLDT().targetSort(), new Sort[0]);
                services.getNamespaces().functions().add(undef);
            }
            return services.getTermBuilder().func(undef);
        }
        BigInteger remainder = bigIntArg1.remainder(bigIntArg2);
        BigInteger bigIntResult = bigIntArg1.divide(bigIntArg2);
        if (remainder.compareTo(BigInteger.ZERO) != 0) {
            if (bigIntArg1.compareTo(BigInteger.ZERO) < 0) {
                if (bigIntArg2.compareTo(BigInteger.ZERO) > 0) {
                    bigIntResult = bigIntResult.subtract(BigInteger.ONE);
                } else {
                    bigIntResult = bigIntResult.add(BigInteger.ONE);
                }
            }
        }
        Debug.assertTrue(checkResult(bigIntArg1, bigIntArg2, bigIntResult), bigIntArg1 + "/"
            + bigIntArg2 + "=" + bigIntResult + " is inconsistent with the taclet div_axiom");
        return services.getTermBuilder().zTerm(bigIntResult.toString());
    }
}
