/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java;

import java.util.List;
import java.util.Objects;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.logic.op.IProgramMethod;
import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.rule.UseOperationContractRule;
import de.uka.ilkd.key.util.HelperClassForTests;
import de.uka.ilkd.key.util.ProofStarter;

import org.key_project.logic.PosInTerm;
import org.key_project.prover.sequent.PosInOccurrence;
import org.key_project.util.collection.ImmutableList;

import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/// The access of constructors. The default constructor of a class has the access modifier of the
/// class, and package access if the class has no access modifier (JLS 8.8.9). Every constructor of
/// an enum class is private (JLS 8.9.2).
@SuppressWarnings("initialization.static.field.uninitialized")
public class ConstructorAccessTest {
    private static JavaInfo javaInfo;

    @BeforeAll
    static void setUp() {
        javaInfo = Objects
                .requireNonNull(HelperClassForTests
                        .parse(HelperClassForTests.TESTCASE_DIRECTORY
                                .resolve("constructorAccess/constructorAccess.key"))
                        .getFirstProof(),
                    "proof")
                .getServices().getJavaInfo();
    }

    private static IProgramMethod onlyConstructor(String type) {
        List<IProgramMethod> constructors = javaInfo.getConstructors(
            Objects.requireNonNull(javaInfo.getKeYJavaType(type), "type " + type));
        assertEquals(1, constructors.size(), "constructors of " + type);
        return constructors.get(0);
    }

    private static String access(IProgramMethod method) {
        return method.isPublic() ? "public"
                : method.isProtected() ? "protected" : method.isPrivate() ? "private" : "package";
    }

    @Test
    void defaultConstructorHasTheAccessOfItsClass() {
        assertEquals("public", access(onlyConstructor("A")));
        assertEquals("public", access(onlyConstructor("A.Pub")));
        assertEquals("protected", access(onlyConstructor("A.Prot")));
        assertEquals("package", access(onlyConstructor("A.Pack")));
        assertEquals("private", access(onlyConstructor("A.Priv")));
        assertEquals("private", access(onlyConstructor("A.Inner")));
        assertEquals("package", access(onlyConstructor("B")));
    }

    @Test
    void defaultConstructorOfAnEnumClassIsPrivate() {
        assertEquals("private", access(onlyConstructor("E")));
    }

    @Test
    void constructorOfAnEnumClassWithoutAccessModifierIsPrivate() {
        assertEquals("private", access(onlyConstructor("F")));
    }

    /// A private constructor is accessible in the whole top-level class that contains its
    /// declaration (JLS 6.6.1).
    @Test
    void privateConstructorIsFoundInTheTopLevelClass() {
        KeYJavaType priv =
            Objects.requireNonNull(javaInfo.getKeYJavaType("A.Priv"), "type A.Priv");
        for (String context : List.of("A", "A.Pub", "A.Priv")) {
            assertSame(onlyConstructor("A.Priv"),
                javaInfo.getConstructor(priv, ImmutableList.nil(),
                    Objects.requireNonNull(javaInfo.getKeYJavaType(context), "type " + context),
                    true),
                "constructor of A.Priv called in " + context);
        }
    }

    /// The program of a problem is code of a class in the unnamed package. The constructor of
    /// `pk.T` has package access, so a call of it is a compile-time error in Java (JLS 6.6.1).
    @Test
    void programOfAProblemDoesNotCallAConstructorOfPackageAccessInAnotherPackage()
            throws Exception {
        try (KeYEnvironment<?> env = KeYEnvironment
                .load(HelperClassForTests.TESTCASE_DIRECTORY
                        .resolve("constructorAccess/problemProgram.key"),
                    null, null, null)) {
            Proof loadedProof = Objects.requireNonNull(env.getLoadedProof(), "loaded proof");
            Goal goal = loadedProof.openGoals().head();
            PosInOccurrence program = new PosInOccurrence(
                goal.sequent().succedent().getFirst(), PosInTerm.getTopLevel(), false);
            assertFalse(UseOperationContractRule.INSTANCE.isApplicable(goal, program),
                "the contract of the constructor is not applicable");
            ProofStarter starter = new ProofStarter(false);
            starter.init(env.getLoadedProof());
            RuntimeException error = assertThrows(RuntimeException.class, starter::start);
            String message = Objects.requireNonNull(error.getMessage(), "error message");
            assertTrue(message.contains("No constructor of pk.T is applicable to the"
                + " argument types [] and accessible from the program of a problem, which is code of"
                + " a class in the unnamed package (JLS 15.9.3, 6.6.1)."),
                "the method expansion reports the constructor, but got " + error.getMessage());
        }
    }
}
