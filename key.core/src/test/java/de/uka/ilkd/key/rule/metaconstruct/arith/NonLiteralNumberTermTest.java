/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule.metaconstruct.arith;

import java.math.BigInteger;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.ldt.IntegerLDT;
import de.uka.ilkd.key.logic.TermBuilder;
import de.uka.ilkd.key.logic.op.LogicVariable;
import de.uka.ilkd.key.rule.TacletForTests;

import org.key_project.logic.Name;
import org.key_project.prover.strategy.costbased.feature.helper.arith.Monomial;
import org.key_project.prover.strategy.costbased.feature.helper.arith.Polynomial;

import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Test;

import static org.assertj.core.api.Assertions.assertThat;
import static org.junit.jupiter.api.Assertions.assertThrows;

/**
 * The number symbol {@code Z} may be applied to a non-literal: the schema variables of a taclet
 * lemma obligation stay free variables of the number sort, so the obligation contains terms like
 * {@code Z(iz)}. The strategy analyses such goals with {@link JPolynomial} and {@link JMonomial},
 * which must treat a non-literal {@code Z}-term as an opaque atom instead of decoding it as a
 * numeral (see #4129, an {@link IndexOutOfBoundsException} from the digit-chain walk).
 */
class NonLiteralNumberTermTest {

    private Services services;
    private TermBuilder tb;
    private IntegerLDT intLDT;
    /** the term {@code Z(iz)} for a variable {@code iz} of the number sort. */
    private de.uka.ilkd.key.logic.JTerm zIz;

    @BeforeEach
    void setUp() {
        services = TacletForTests.services();
        tb = services.getTermBuilder();
        intLDT = services.getTypeConverter().getIntegerLDT();
        var iz = new LogicVariable(new Name("iz"), intLDT.getNumberSymbol().argSort(0));
        zIz = tb.func(intLDT.getNumberSymbol(), tb.var(iz));
    }

    /**
     * {@link IntegerLDT#convertToDecimalString} documents {@link NumberFormatException} for
     * non-literals; it must not crash with an {@link IndexOutOfBoundsException}.
     */
    @Test
    void convertToDecimalStringRejectsNonLiteralNumber() {
        assertThrows(NumberFormatException.class, () -> intLDT.convertToDecimalString(zIz));
    }

    /**
     * A polynomial analysis of {@code add(Z(iz), 3)} treats {@code Z(iz)} as an opaque atom with
     * coefficient one; the constant part is {@code 3}. The analysis must not throw, and the atom
     * must survive a round trip through {@link JMonomial#toTerm}.
     */
    @Test
    void polynomialTreatsNonLiteralNumberAsAtom() {
        Polynomial poly = JPolynomial.create(tb.add(zIz, tb.zTerm(3)), services);
        assertThat(poly.getConstantTerm()).isEqualTo(BigInteger.valueOf(3));
        assertThat(poly.getParts().size()).isEqualTo(1);
        assertThat(poly.getParts().head().getParts().head()).isEqualTo(zIz);
        assertThat(JMonomial.toTerm(poly.getParts().head(), services)).isEqualTo(zIz);
    }

    /** A monomial analysis of {@code Z(iz)} yields the atom itself with coefficient one. */
    @Test
    void monomialTreatsNonLiteralNumberAsPart() {
        Monomial mono = JMonomial.create(zIz, services);
        assertThat(mono.getCoefficient()).isEqualTo(BigInteger.ONE);
        assertThat(mono.getParts().size()).isEqualTo(1);
        assertThat(mono.getParts().head()).isEqualTo(zIz);
        assertThat(JMonomial.toTerm(mono, services)).isEqualTo(zIz);
    }

    /** A literal is still decoded: the constant part of {@code add(Z(3), 4)} is {@code 7}. */
    @Test
    void literalsAreStillDecoded() {
        Polynomial poly = JPolynomial.create(tb.add(tb.zTerm(3), tb.zTerm(4)), services);
        assertThat(poly.getConstantTerm()).isEqualTo(BigInteger.valueOf(7));
        assertThat(poly.getParts().isEmpty()).isTrue();
    }
}
