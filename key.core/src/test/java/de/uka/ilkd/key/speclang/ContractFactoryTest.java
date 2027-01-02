/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang;

import java.nio.file.Path;
import java.util.Objects;

import de.uka.ilkd.key.java.JavaInfo;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.abstraction.PrimitiveType;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.label.OriginTermLabelFactory;
import de.uka.ilkd.key.logic.label.TermLabelManager;
import de.uka.ilkd.key.logic.op.IProgramMethod;
import de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLConstruct;
import de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLSpecCase;
import de.uka.ilkd.key.speclang.jml.translation.JMLSpecFactory;
import de.uka.ilkd.key.speclang.njml.PreParser;
import de.uka.ilkd.key.speclang.translation.SLTranslationException;
import de.uka.ilkd.key.util.HelperClassForTests;

import org.key_project.util.collection.ImmutableList;
import org.key_project.util.collection.ImmutableSet;

import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertEquals;

/**
 * This class holds tests for the ContractFactory.
 *
 * @author Wolfram Pfeifer
 */
// JUnit creates the test state before the tests run; the Initialization Checker cannot
// see that lifecycle.
@SuppressWarnings("initialization.field.uninitialized")
public class ContractFactoryTest {
    /**
     * the filename of the key file which is needed to create Services and JavaInfo
     */
    private static final Path TEST_FILE = HelperClassForTests.TESTCASE_DIRECTORY
            .resolve("speclang").resolve("testFile.key");

    /** JavaInfo containing information about the available datatypes and methods */
    private JavaInfo javaInfo;

    /** services needed for translation */
    @SuppressWarnings("NullAway") // assigned in setUp() before any test reads it
    private Services services;

    /** service for JML translation */
    private PreParser preParser;

    /** context information needed for JmlIO/parser */
    @SuppressWarnings("NullAway") // assigned in setUp() before any test reads it
    private KeYJavaType testClassType;

    /**
     * Creates the JavaInfo, Services, and JmlIO.
     */
    @BeforeEach
    public synchronized void setUp() {
        if (javaInfo == null) {
            javaInfo = Objects
                    .requireNonNull(HelperClassForTests.parse(TEST_FILE).getFirstProof(),
                        "the test file must contain a proof")
                    .getJavaInfo();
            services = javaInfo.getServices();
            services.setOriginFactory(new OriginTermLabelFactory());
            testClassType = Objects
                    .requireNonNull(javaInfo.getKeYJavaType("testPackage.TestClass"),
                        "the test class type must exist");
        }
        preParser = new PreParser();
    }

    /**
     * Checks that two equal assignable clauses are combined correctly, i.e., without
     * if-expressions.
     *
     * @throws SLTranslationException
     *         is not thrown if the test succeeds
     */
    @Test
    public void testCombineEqualModifiable() throws SLTranslationException {
        String contract = """
                /*@ normal_behavior
                @  requires a != 5;
                @  ensures \\result == 3;
                @  assignable \\nothing;
                @
                @ also
                @
                @ exceptional_behavior
                @  requires a == 5;
                @  assignable \\nothing;
                @  signals (RuntimeException e) true;
                @  signals_only RuntimeException;
                @*/""";
        JTerm woLabels = calculateCombinedModifiableWOLabels(contract);
        assertEquals("empty<Pair<java.lang.Object,Field>>", woLabels.toString());
    }

    /**
     * Checks that two different assignable clauses are combined correctly: \nothing and
     * \strictly_nothing should be combined to empty (w/o if-then-else).
     *
     * @throws SLTranslationException
     *         is not thrown if test succeeds
     */
    @Test
    public void testCombineEmptyModifiable() throws SLTranslationException {
        String contract = """
                /*@ normal_behavior
                @  requires a != 5;
                @  ensures \\result == 3;
                @  assignable \\strictly_nothing;
                @
                @ also
                @
                @ exceptional_behavior
                @  requires a == 5;
                @  assignable \\nothing;
                @  signals (RuntimeException e) true;
                @  signals_only RuntimeException;
                @*/""";
        JTerm woLabels = calculateCombinedModifiableWOLabels(contract);
        assertEquals("empty<Pair<java.lang.Object,Field>><<impl>>", woLabels.toString());
    }

    /**
     * Checks that two different assignable clauses are combined correctly, i.e. using intersection
     * and if-expressions with preconditions of the original contracts in their conditions.
     *
     * @throws SLTranslationException
     *         is not thrown if test succeeds
     */
    @Test
    public void testCombineDifferentModifiable() throws SLTranslationException {
        String contract = """
                /*@ normal_behavior
                @  requires a != 5;
                @  ensures \\result == 3;
                @  assignable l;
                @
                @ also
                @
                @ exceptional_behavior
                @  requires a == 5;
                @  assignable \\nothing;
                @  signals (RuntimeException e) true;
                @  signals_only RuntimeException;
                @*/""";
        JTerm woLabels = calculateCombinedModifiableWOLabels(contract);
        assertEquals(
            "intersect<Pair<java.lang.Object,Field>>(if-then-else(equals(a,Z(5(#))),empty<Pair<java.lang.Object,Field>>,allLocs),"
                + "if-then-else(not(equals(a,Z(5(#)))),singleton<Pair<java.lang.Object,Field>>(pair<java.lang.Object,Field>(self,testPackage.TestClass::#l)),"
                + "allLocs))",
            woLabels.toString());
    }

    /**
     * Helper for the tests: Parses the given contracts (must always be two), combines them and
     * returns the modifiable term of the resulting combined contract (with origin labels removed).
     *
     * @param contractStr
     *        the string containing the contracts for method m
     * @return the combined modifiable term of the contracts in the input string, without origin
     *         labels
     * @throws SLTranslationException
     *         should not be thrown
     */
    private JTerm calculateCombinedModifiableWOLabels(String contractStr)
            throws SLTranslationException {
        JMLSpecFactory jsf = new JMLSpecFactory(services);
        ImmutableList<TextualJMLConstruct> constructs = preParser.parseClassLevel(contractStr);

        ImmutableList<KeYJavaType> signature = ImmutableList.nil();
        signature = signature.append(
            Objects.requireNonNull(javaInfo.getKeYJavaType(PrimitiveType.JAVA_INT),
                "the int type must exist"));
        IProgramMethod pm = Objects
                .requireNonNull(
                    javaInfo.getProgramMethod(testClassType, "m", signature, testClassType),
                    "the method must exist");

        ImmutableSet<Contract> contractSet = ImmutableSet.empty();
        for (TextualJMLConstruct c : constructs) {
            if (c instanceof TextualJMLSpecCase c1) {
                contractSet = contractSet.union(jsf.createJMLOperationContracts(pm, c1));
            }
        }
        assertEquals(2, contractSet.size());

        FunctionalOperationContract[] cs = new FunctionalOperationContract[contractSet.size()];
        int i = 0;
        for (Contract c : contractSet) {
            cs[i] = (FunctionalOperationContract) c;
            i++;
        }

        // combine exceptional with normal contract
        ContractFactory cf = new ContractFactory(services);
        FunctionalOperationContract singleContract =
            Objects.requireNonNull(cf.union(cs), "the contracts must be joinable");

        // remove origin labels
        JTerm combinedModifiable = singleContract.getModifiable();
        return TermLabelManager.removeIrrelevantLabels(combinedModifiable, services);
    }
}
