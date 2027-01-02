/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java;

import java.util.Collections;

import de.uka.ilkd.key.java.AutoboxingTypeUtils.ConditionalKind;
import de.uka.ilkd.key.java.AutoboxingTypeUtils.ConditionalType;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.abstraction.PrimitiveType;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.ast.expression.literal.BooleanLiteral;
import de.uka.ilkd.key.java.ast.expression.literal.IntLiteral;
import de.uka.ilkd.key.java.ast.expression.literal.LongLiteral;
import de.uka.ilkd.key.java.ast.expression.literal.StringLiteral;
import de.uka.ilkd.key.java.ast.expression.operator.Conditional;
import de.uka.ilkd.key.java.ast.reference.TypeRef;
import de.uka.ilkd.key.logic.ProgramElementName;
import de.uka.ilkd.key.logic.op.LocationVariable;
import de.uka.ilkd.key.nparser.NamespaceBuilder;
import de.uka.ilkd.key.proof.init.JavaProfile;

import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;

import static de.uka.ilkd.key.java.AutoboxingTypeUtils.boxingWrapper;
import static de.uka.ilkd.key.java.AutoboxingTypeUtils.conditionalType;
import static de.uka.ilkd.key.java.AutoboxingTypeUtils.isPrimitiveWidening;
import static de.uka.ilkd.key.java.AutoboxingTypeUtils.isUnboxingConversion;
import static de.uka.ilkd.key.java.AutoboxingTypeUtils.isValidBoxingTarget;
import static de.uka.ilkd.key.java.AutoboxingTypeUtils.numericPromotion;
import static de.uka.ilkd.key.java.AutoboxingTypeUtils.primitiveFor;
import static de.uka.ilkd.key.java.AutoboxingTypeUtils.wrapperFor;
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Tests the Java-type queries of {@link AutoboxingTypeUtils}.
 */
class AutoboxingTypeUtilsTest {
    private static Services services;
    private static JavaInfo javaInfo;

    @BeforeAll
    static void setUpJavaModel() {
        services = new Services(JavaProfile.getDefaultProfile());
        NamespaceBuilder nb = new NamespaceBuilder(services.getNamespaces());
        nb.addSort("boolean").addSort("int").addSort("Seq").addSort("LocSet").addSort("double")
                .addSort("float");
        services.activateJava(null, Collections.emptyList(), null).parseSpecialClasses();
        javaInfo = services.getJavaInfo();
    }

    private static KeYJavaType type(String fullName) {
        return javaInfo.getKeYJavaType(fullName);
    }

    @Test
    void mapsAllEightPrimitivesToTheirWrappersAndBack() {
        assertWrapper(PrimitiveType.JAVA_BOOLEAN, "java.lang.Boolean");
        assertWrapper(PrimitiveType.JAVA_BYTE, "java.lang.Byte");
        assertWrapper(PrimitiveType.JAVA_SHORT, "java.lang.Short");
        assertWrapper(PrimitiveType.JAVA_CHAR, "java.lang.Character");
        assertWrapper(PrimitiveType.JAVA_INT, "java.lang.Integer");
        assertWrapper(PrimitiveType.JAVA_LONG, "java.lang.Long");
        assertWrapper(PrimitiveType.JAVA_FLOAT, "java.lang.Float");
        assertWrapper(PrimitiveType.JAVA_DOUBLE, "java.lang.Double");
    }

    private static void assertWrapper(PrimitiveType primitive, String wrapperName) {
        KeYJavaType wrapper = type(wrapperName);
        assertEquals(wrapper, wrapperFor(primitive, javaInfo));
        assertEquals(primitive, primitiveFor(wrapper, javaInfo));
    }

    @Test
    void nonWrapperTypesHaveNoMapping() {
        assertNull(wrapperFor(PrimitiveType.JAVA_BIGINT, javaInfo));
        assertNull(primitiveFor(type("java.lang.Object"), javaInfo));
        assertNull(primitiveFor(type("java.lang.Number"), javaInfo));
    }

    @Test
    void boxingWrapperAllowsOwnWrapperAndSupertypesOnly() {
        KeYJavaType integer = type("java.lang.Integer");
        KeYJavaType intType = type("int");

        assertEquals(integer, boxingWrapper(intType, integer, javaInfo));
        assertEquals(integer, boxingWrapper(intType, type("java.lang.Object"), javaInfo));
        assertEquals(integer, boxingWrapper(intType, type("java.lang.Number"), javaInfo));
        assertNull(boxingWrapper(intType, type("java.lang.Long"), javaInfo));
    }

    @Test
    void unboxingIntegerWidensOnlyToNumericPrimitives() {
        KeYJavaType integer = type("java.lang.Integer");

        assertTrue(isUnboxingConversion(integer, type("int"), javaInfo));
        assertTrue(isUnboxingConversion(integer, type("long"), javaInfo));
        assertTrue(isUnboxingConversion(integer, type("float"), javaInfo));
        assertTrue(isUnboxingConversion(integer, type("double"), javaInfo));
        assertFalse(isUnboxingConversion(integer, type("byte"), javaInfo));
        assertFalse(isUnboxingConversion(integer, type("short"), javaInfo));
        assertFalse(isUnboxingConversion(integer, type("char"), javaInfo));
        assertFalse(isUnboxingConversion(integer, type("boolean"), javaInfo));
    }

    @Test
    void unboxingBooleanOnlyTargetsBoolean() {
        KeYJavaType boolWrapper = type("java.lang.Boolean");

        assertTrue(isUnboxingConversion(boolWrapper, type("boolean"), javaInfo));
        assertFalse(isUnboxingConversion(boolWrapper, type("byte"), javaInfo));
        assertFalse(isUnboxingConversion(boolWrapper, type("short"), javaInfo));
        assertFalse(isUnboxingConversion(boolWrapper, type("char"), javaInfo));
        assertFalse(isUnboxingConversion(boolWrapper, type("int"), javaInfo));
        assertFalse(isUnboxingConversion(boolWrapper, type("long"), javaInfo));
        assertFalse(isUnboxingConversion(boolWrapper, type("float"), javaInfo));
        assertFalse(isUnboxingConversion(boolWrapper, type("double"), javaInfo));
    }

    @Test
    void primitiveWideningFollowsJlsWideningConversions() {
        assertTrue(isPrimitiveWidening(PrimitiveType.JAVA_BYTE, PrimitiveType.JAVA_SHORT));
        assertTrue(isPrimitiveWidening(PrimitiveType.JAVA_CHAR, PrimitiveType.JAVA_INT));
        assertTrue(isPrimitiveWidening(PrimitiveType.JAVA_INT, PrimitiveType.JAVA_DOUBLE));
        assertTrue(isPrimitiveWidening(PrimitiveType.JAVA_BOOLEAN, PrimitiveType.JAVA_BOOLEAN));
        assertFalse(isPrimitiveWidening(PrimitiveType.JAVA_LONG, PrimitiveType.JAVA_INT));
        assertFalse(isPrimitiveWidening(PrimitiveType.JAVA_DOUBLE, PrimitiveType.JAVA_FLOAT));
        assertFalse(isPrimitiveWidening(PrimitiveType.JAVA_BOOLEAN, PrimitiveType.JAVA_INT));
        assertFalse(isPrimitiveWidening(PrimitiveType.JAVA_INT, PrimitiveType.JAVA_BOOLEAN));
    }

    @Test
    void numericPromotionUsesBinaryNumericPromotion() {
        assertEquals(PrimitiveType.JAVA_LONG,
            numericPromotion(PrimitiveType.JAVA_INT, PrimitiveType.JAVA_LONG));
        assertEquals(PrimitiveType.JAVA_INT,
            numericPromotion(PrimitiveType.JAVA_CHAR, PrimitiveType.JAVA_CHAR));
        assertNull(numericPromotion(PrimitiveType.JAVA_BOOLEAN, PrimitiveType.JAVA_BOOLEAN));
        assertNull(numericPromotion(PrimitiveType.JAVA_BOOLEAN, PrimitiveType.JAVA_INT));
    }

    @Test
    void validBoxingTargetAcceptsNarrowedConstantsForByteShortAndCharacter() {
        assertTrue(isValidBoxingTarget(new IntLiteral(1), type("java.lang.Byte"), services));
        assertTrue(isValidBoxingTarget(new IntLiteral(65), type("java.lang.Character"), services));
        assertTrue(isValidBoxingTarget(new IntLiteral(1), type("java.lang.Short"), services));
    }

    @Test
    void validBoxingTargetRejectsOutOfRangeLongAndMismatchedConstants() {
        assertFalse(isValidBoxingTarget(new IntLiteral(128), type("java.lang.Byte"), services));
        assertFalse(isValidBoxingTarget(new LongLiteral(1L), type("java.lang.Byte"), services));
        assertFalse(isValidBoxingTarget(new IntLiteral(1), type("java.lang.Long"), services));
    }

    @Test
    void validBoxingTargetAcceptsRegularBoxingAndReferenceSupertypes() {
        assertTrue(isValidBoxingTarget(new IntLiteral(1), type("java.lang.Integer"), services));
        assertTrue(isValidBoxingTarget(new IntLiteral(1), type("java.lang.Number"), services));
        assertTrue(isValidBoxingTarget(new IntLiteral(1), type("java.lang.Object"), services));
        assertFalse(isValidBoxingTarget(new IntLiteral(1), type("int"), services));
    }

    private static Expression variable(String name, KeYJavaType type) {
        return new LocationVariable(new ProgramElementName(name), new TypeRef(type));
    }

    private static void assertReferenceConditional(KeYJavaType expected, Expression thenExpr,
            Expression elseExpr) {
        ConditionalType result = conditionalType(thenExpr, elseExpr, services, null);
        assertEquals(new ConditionalType(ConditionalKind.REFERENCE, expected), result);
    }

    @Test
    void primitiveAndUnrelatedReferenceOperandUseCommonSupertype() {
        assertReferenceConditional(type("java.lang.Object"), new IntLiteral(42),
            new StringLiteral("s"));
        assertReferenceConditional(type("java.lang.Object"), new StringLiteral("s"),
            new IntLiteral(42));
        assertReferenceConditional(type("java.lang.Object"),
            variable("i", type("int")), variable("o", type("java.lang.Object")));
        assertReferenceConditional(type("java.lang.Number"),
            variable("i", type("int")), variable("n", type("java.lang.Number")));
    }

    @Test
    void wrapperAndUnrelatedReferenceOperandUseCommonSupertype() {
        assertReferenceConditional(type("java.lang.Object"),
            variable("i", type("java.lang.Integer")), new StringLiteral("s"));
        assertReferenceConditional(type("java.lang.Number"),
            variable("i", type("java.lang.Integer")), variable("n", type("java.lang.Number")));
        assertReferenceConditional(type("java.lang.Object"),
            variable("b", type("java.lang.Boolean")),
            variable("i", type("java.lang.Integer")));
    }

    @Test
    void unrelatedReferenceOperandsUseCommonSupertype() {
        assertReferenceConditional(type("java.lang.Object"),
            variable("s", type("java.lang.String")),
            variable("i", type("java.lang.Integer")));
        assertReferenceConditional(type("java.lang.Exception"),
            variable("i", type("java.lang.IllegalArgumentException")),
            variable("e", type("java.io.IOException")));
    }

    @Test
    void booleanAndNonBooleanOperandsFormReferenceConditional() {
        assertReferenceConditional(type("java.lang.Object"),
            variable("b", type("boolean")), variable("i", type("int")));
        assertReferenceConditional(type("java.lang.Object"),
            variable("b", type("boolean")), new StringLiteral("s"));
    }

    @Test
    void conditionalGetKeYJavaTypeUsesComputedReferenceType() {
        Conditional conditional = new Conditional(null, null, BooleanLiteral.TRUE,
            new IntLiteral(42), new StringLiteral("s"));
        assertEquals(type("java.lang.Object"), conditional.getKeYJavaType(services, null));
    }
}
