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
import de.uka.ilkd.key.java.ast.reference.TypeRef;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.ProgramElementName;
import de.uka.ilkd.key.logic.op.LocationVariable;
import de.uka.ilkd.key.logic.op.ProgramVariable;
import de.uka.ilkd.key.proof.io.ProblemLoaderException;
import de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLConstruct;
import de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLSetStatement;
import de.uka.ilkd.key.speclang.jml.translation.Context;
import de.uka.ilkd.key.speclang.jml.translation.JMLSpecFactory;
import de.uka.ilkd.key.speclang.njml.JmlIO;
import de.uka.ilkd.key.speclang.njml.JmlParser;
import de.uka.ilkd.key.util.HelperClassForTests;

import org.key_project.util.collection.ImmutableList;
import org.key_project.util.parsing.Position;

import org.jspecify.annotations.Nullable;
import org.junit.jupiter.api.Assertions;
import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.*;

/**
 * This class holds tests for the SetStatement.
 *
 * @author Julian Wiesler
 */
// JUnit creates the test state before the tests run; the Initialization Checker cannot
// see that lifecycle.
@SuppressWarnings("initialization.field.uninitialized")
public class SetStatementTest {
    /**
     * the filename of the key file which is needed to create Services and JavaInfo
     */
    private static final Path TEST_FILE = HelperClassForTests.TESTCASE_DIRECTORY
            .resolve("setStatements")
            .resolve("testFile.key");

    /**
     * JavaInfo containing information about the available datatypes and methods
     */
    private JavaInfo javaInfo;

    /**
     * services needed for translation
     */
    private @Nullable Services services;

    /**
     * service for JML translation
     */
    private JmlIO jmlIO;

    /**
     * context information needed for JmlIO/parser
     */
    private @Nullable KeYJavaType testClassType;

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
            testClassType = javaInfo.getKeYJavaType("testPackage.TestClass");
        }
        // the fields are set above for this instance; the local aliases narrow them to non-null
        final Services services = Objects.requireNonNull(this.services, "set in setUp");
        final KeYJavaType testClassType =
            Objects.requireNonNull(this.testClassType, "set in setUp");
        var selfVar = new LocationVariable(
            new ProgramElementName("self"), new TypeRef(testClassType));

        var normalLocal = new LocationVariable(new ProgramElementName("normalLocal"),
            new TypeRef(
                Objects.requireNonNull(javaInfo.getKeYJavaType(PrimitiveType.JAVA_INT),
                    "the int type must exist")));
        var ghostLocal = new LocationVariable(new ProgramElementName("ghostLocal"),
            new TypeRef(
                Objects.requireNonNull(javaInfo.getKeYJavaType(PrimitiveType.JAVA_INT),
                    "the int type must exist")),
            true, false);

        jmlIO = new JmlIO(services)
                .context(Context.inClass(testClassType, false, services.getTermBuilder()))
                .selfVar(selfVar)
                .parameters(
                    ImmutableList.of(ghostLocal, normalLocal));
    }

    @Test
    public void test() {
        testError("//@ set this.ghostArray[0] = 0;", "write to array");
        testError("//@ set this.normalField = 0;", "write to normal field");
        testNoError("//@ set this.ghostArray[0].ghostField = 0;", "write ghost field");
        testNoError("//@ set this.ghostField = 0;", "write to ghost field");
        testNoError("//@ set ghostLocal = 0;", "write to ghost local");
        testError("//@ set normalLocal = 0;", "write to normal local");
    }

    private void testError(String statement, String reason) {
        Objects.requireNonNull(parseAndCheck(statement),
            "'" + statement + "' should produce an error: " + reason);
    }

    private void testNoError(String statement, String reason) {
        assertNull(parseAndCheck(statement),
            "'" + statement + "' should not produce an error: " + reason);
    }

    private @Nullable String parseAndCheck(String statementText) {
        JMLSpecFactory jsf =
            new JMLSpecFactory(Objects.requireNonNull(services, "set in setUp"));
        ImmutableList<TextualJMLConstruct> constructs =
            new de.uka.ilkd.key.speclang.njml.PreParser().parseMethodLevel(statementText, null,
                Position.newOneBased(1, 1));
        assertEquals(1, constructs.size());
        assertInstanceOf(TextualJMLSetStatement.class, constructs.head());
        var statement = (TextualJMLSetStatement) constructs.head();
        JmlParser.Set_statementContext context = statement.getAssignment();
        JTerm assignee = jmlIO.translateTerm(context.assignee);
        return jsf.checkSetStatementAssignee(assignee);
    }



    @Test
    void preservationOfGhostFlag() throws ProblemLoaderException {
        var input = """
                class Foo {
                    //@ ghost int x;
                }
                """;
        var env = HelperClassForTests.createKeYEnvironment();
        var js = env.getServices().getJavaService();
        var cu = js.readCompilationUnit(input);
        var fields = cu.getDeclarations().get(0).getAllFields(env.getServices());
        var fieldX = fields.stream().filter(it -> "Foo::x".equals(it.getName())).findFirst().get();

        Assertions.assertTrue(((ProgramVariable) fieldX.getProgramVariable()).isGhost());
    }
}
