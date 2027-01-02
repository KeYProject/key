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
import de.uka.ilkd.key.rule.metaconstruct.TransformerMeta;

import org.key_project.logic.Name;

/**
 * Metaoperator for checking whether the first integer literal is greater than the second.
 */
@TransformerMeta(name = "#greater")
public final class MetaGreater extends AbstractTermTransformer {


    public MetaGreater() {
        super(new Name("#greater"), 2);
    }


    public JTerm transform(JTerm term, SVInstantiations svInst, Services services) {
        JTerm arg1 = term.sub(0);
        JTerm arg2 = term.sub(1);
        BigInteger bigIntArg1;
        BigInteger bigIntArg2;

        final IntegerLDT intLDT = services.getTypeConverter().getIntegerLDT();
        bigIntArg1 = new BigInteger(intLDT.convertToDecimalString(arg1));
        bigIntArg2 = new BigInteger(intLDT.convertToDecimalString(arg2));

        boolean result = bigIntArg1.compareTo(bigIntArg2) > 0;

        if (result) {
            return services.getTermBuilder().tt();
        } else {
            return services.getTermBuilder().ff();
        }

    }
}
