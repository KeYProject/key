/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang;

import java.nio.file.Path;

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
import de.uka.ilkd.key.speclang.jml.translation.Context;
import de.uka.ilkd.key.speclang.jml.translation.JMLSpecFactory;
import de.uka.ilkd.key.speclang.njml.JmlAst;
import de.uka.ilkd.key.speclang.njml.JmlIO;
import de.uka.ilkd.key.util.HelperClassForTests;

import org.key_project.util.collection.ImmutableList;

import com.github.javaparser.JavaParser;
import com.github.javaparser.ParserConfiguration;
import com.github.javaparser.ast.expr.AssignExpr;
import com.github.javaparser.ast.jml.stmt.JmlExpressionStmt;
import org.junit.jupiter.api.Assertions;
import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.*;

/**
 * This class holds tests for the SetStatement.
 *
 * @author Julian Wiesler
 */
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
    private Services services;

    /**
     * service for JML translation
     */
    private JmlIO jmlIO;

    /**
     * context information needed for JmlIO/parser
     */
    private KeYJavaType testClassType;

    /**
     * Creates the JavaInfo, Services, and JmlIO.
     */
    @BeforeEach
    public synchronized void setUp() {
        if (javaInfo == null) {
            javaInfo = HelperClassForTests.parse(TEST_FILE).getFirstProof().getJavaInfo();
            services = javaInfo.getServices();
            testClassType = javaInfo.getKeYJavaType("testPackage.TestClass");
        }
        var selfVar = new LocationVariable(
            new ProgramElementName("self"), new TypeRef(testClassType));

        var normalLocal = new LocationVariable(new ProgramElementName("normalLocal"),
            new TypeRef(javaInfo.getKeYJavaType(PrimitiveType.JAVA_INT)));
        var ghostLocal = new LocationVariable(new ProgramElementName("ghostLocal"),
            new TypeRef(javaInfo.getKeYJavaType(PrimitiveType.JAVA_INT)), true, false);

        jmlIO = new JmlIO(services)
                .context(Context.inClass(testClassType, false, services.getTermBuilder()))
                .selfVar(selfVar)
                .parameters(
                    ImmutableList.of(ghostLocal, normalLocal));
    }

    @Test
    public void test() {
        testError("set this.ghostArray[0] = 0;", "write to array");
        testError("set this.normalField = 0;", "write to normal field");
        testNoError("set this.ghostArray[0].ghostField = 0;", "write ghost field");
        testNoError("set this.ghostField = 0;", "write to ghost field");
        testNoError("set ghostLocal = 0;", "write to ghost local");
        testError("set normalLocal = 0;", "write to normal local");
    }

    private void testError(String statement, String reason) {
        assertNotNull(parseAndCheck(statement),
            "'" + statement + "' should produce an error: " + reason);
    }

    private void testNoError(String statement, String reason) {
        assertNull(parseAndCheck(statement),
            "'" + statement + "' should not produce an error: " + reason);
    }

    private String parseAndCheck(String statementText) {
        JMLSpecFactory jsf = new JMLSpecFactory(services);
        var result = new JavaParser(new ParserConfiguration().setProcessJml(true))
                .parse("class C { void m() { /*@ " + statementText + " @*/ } }");
        assertTrue(result.isSuccessful(), () -> result.getProblems().toString());
        JmlExpressionStmt stmt = result.getResult().get()
                .findAll(JmlExpressionStmt.class).get(0);
        AssignExpr assign = (AssignExpr) stmt.getExpression();
        JTerm assignee = jmlIO.translateTerm(new JmlAst(assign.getTarget()));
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
