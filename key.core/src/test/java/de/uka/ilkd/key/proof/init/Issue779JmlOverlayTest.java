/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.init;

import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Objects;
import java.util.Properties;

import de.uka.ilkd.key.control.DefaultUserInterfaceControl;
import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.java.JavaInfo;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.PositionInfo;
import de.uka.ilkd.key.java.ast.abstraction.Field;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.declaration.FieldDeclaration;
import de.uka.ilkd.key.java.ast.declaration.MemberDeclaration;
import de.uka.ilkd.key.java.ast.declaration.Modifier;
import de.uka.ilkd.key.java.ast.declaration.TypeDeclaration;
import de.uka.ilkd.key.logic.op.IProgramMethod;
import de.uka.ilkd.key.logic.op.ProgramVariable;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.proof.io.AbstractProblemLoader;
import de.uka.ilkd.key.proof.io.ProblemLoaderException;
import de.uka.ilkd.key.proof.io.SingleThreadProblemLoader;
import de.uka.ilkd.key.speclang.Contract;
import de.uka.ilkd.key.speclang.jml.JMLInfoExtractor;

import org.key_project.util.collection.ImmutableList;
import org.key_project.util.parsing.HasLocation;
import org.key_project.util.parsing.Location;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Tests that {@code .jml} files are overlays on a Java declaration (issue #779): Java members are
 * kept and the JML is merged in. More than one JML file for the same class is rejected.
 */
class Issue779JmlOverlayTest {

    @Test
    void jmlOverlayKeepsJavaMembersAndAddsJmlSpecs() throws Exception {
        try (KeYEnvironment<?> env =
            KeYEnvironment.load(problem("jml-overlay"), null, null, null)) {
            KeYJavaType type = env.getJavaInfo().getKeYJavaType("b.B");
            assertNotNull(type, "class b.B must be loaded");
            TypeDeclaration declaration = (TypeDeclaration) type.getJavaType();
            assertNotNull(declaration, "class b.B must have a Java declaration");

            List<String> fields = fieldNames(env, declaration);
            assertTrue(fields.stream().anyMatch(it -> it.endsWith("::x")),
                "the Java field x must be kept, but got " + fields);
            assertTrue(fields.stream().anyMatch(it -> it.endsWith("::jmlField")),
                "the model field from B.jml must be merged in, but got " + fields);

            List<String> contracts = contractTexts(env, "getX");
            assertTrue(contracts.stream().anyMatch(it -> it.contains("42")),
                "the JML contract from B.jml must be merged in, but got " + contracts);
        }
    }

    @Test
    void jmlFileReplacesSpecificationsOfJavaFile() throws Exception {
        try (KeYEnvironment<?> env =
            KeYEnvironment.load(problem("jml-replaces-java"), null, null, null)) {
            List<String> contracts = contractTexts(env, "K::get");
            assertTrue(contracts.stream().anyMatch(it -> it.contains("= 2")),
                "the JML contract (result == 2) must be used, but got " + contracts);
            assertFalse(contracts.stream().anyMatch(it -> it.contains("= 1")),
                "the Java file's contract (result == 1) must be ignored, but got " + contracts);
        }
    }

    @Test
    void constructorWithJmlParameterNamedLikeAFieldLoads() throws Exception {
        try (KeYEnvironment<?> env =
            KeYEnvironment.load(problem("jml-param-field"), null, null, null)) {
            assertNotNull(env.getJavaInfo().getKeYJavaType("pk.R"), "class pk.R must be loaded");
        }
    }

    @Test
    void constructorWithJmlParameterNamedLikeALocalVariableLoads() throws Exception {
        try (KeYEnvironment<?> env =
            KeYEnvironment.load(problem("jml-param-local"), null, null, null)) {
            assertNotNull(env.getJavaInfo().getKeYJavaType("pk.L"), "class pk.L must be loaded");
        }
    }

    @Test
    void contractOfConstructorWithRenamedParameterBindsTheParameter() throws Exception {
        assertTrue(proves("jml-param-stmt"), "Q.jml requires v >= 0 and ensures this.x == v");
    }

    @Test
    void jmlParameterNameDoesNotCaptureFieldInMethodContract() throws Exception {
        assertTrue(proves("jml-param-name-of-field-method"),
            "W.jml ensures result == y + d with y the field, so w.add(1) is 11 if w.y is 10");
    }

    @Test
    void jmlParameterNameDoesNotCaptureFieldInConstructorContract() throws Exception {
        assertTrue(proves("jml-param-name-of-field-constructor"),
            "P.jml ensures x == v with x the field, so new P(5).x is 5");
    }

    @Test
    void classInvariantBeforeMethodWithRenamedParameterKeepsItsField() throws Exception {
        try (KeYEnvironment<?> env =
            KeYEnvironment.load(problem("jml-param-class-invariant"), null, null, null)) {
            KeYJavaType type =
                Objects.requireNonNull(env.getJavaInfo().getKeYJavaType("pk.V"), "type pk.V");
            List<String> invariants = env.getSpecificationRepository().getClassInvariants(type)
                    .stream().map(it -> it.getOriginalInv().toString()).toList();
            assertTrue(invariants.stream().anyMatch(it -> it.contains("pk.V::#y")),
                "the invariant y >= 0 of V.jml must constrain the field y, but got "
                    + invariants);

            Proof proof = Objects.requireNonNull(env.getLoadedProof(), "loaded proof");
            Objects.requireNonNull(env.getProofControl(), "proof control")
                    .startAndWaitForAutoMode(proof);
            assertTrue(proof.closed(),
                "V.jml ensures result == y with y the parameter, so v.f(7) is 7");
        }
    }

    @Test
    void nonNullPreconditionUsesJmlParameterName() throws Exception {
        try (KeYEnvironment<?> env =
            KeYEnvironment.load(problem("jml-param-non-null"), null, null, null)) {
            List<String> contracts = contractTexts(env, "pk.N::len");
            assertTrue(contracts.stream().anyMatch(it -> it.contains("!t = null")),
                "the precondition must require the parameter t of N.jml to be non-null, but got "
                    + contracts);

            Proof proof = Objects.requireNonNull(env.getLoadedProof(), "loaded proof");
            Objects.requireNonNull(env.getProofControl(), "proof control")
                    .startAndWaitForAutoMode(proof);
            assertTrue(proof.closed(), "N.jml ensures result == 1 for a non-null argument");
        }
    }

    @Test
    void errorInJmlFileIsReportedAtTheJmlFile() throws Exception {
        ProblemLoaderException exception = assertThrows(ProblemLoaderException.class,
            () -> KeYEnvironment.load(problem("jml-error-position"), null, null, null));
        String messages = messageChain(exception);
        assertTrue(messages.contains("E.jml:6:"),
            "expected the error at line 6 of E.jml, but got " + messages);
    }

    @Test
    void errorInNestedTypeOfJmlFileIsReportedAtTheJmlFile() throws Exception {
        ProblemLoaderException exception = assertThrows(ProblemLoaderException.class,
            () -> KeYEnvironment.load(problem("jml-error-position-nested"), null, null, null));
        String messages = messageChain(exception);
        assertTrue(messages.contains("O.jml:5:"),
            "expected the error at line 5 of O.jml, but got " + messages);
    }

    @Test
    void mergedMethodKeepsThePositionOfTheJavaDeclaration() throws Exception {
        try (KeYEnvironment<?> env =
            KeYEnvironment.load(problem("jml-member-position"), null, null, null)) {
            KeYJavaType type =
                Objects.requireNonNull(env.getJavaInfo().getKeYJavaType("pk.B"), "type pk.B");
            IProgramMethod getX = Objects.requireNonNull(env.getJavaInfo().getProgramMethod(type,
                "getX", List.<KeYJavaType>of(), type), "program method B.getX");
            PositionInfo position =
                Objects.requireNonNull(getX.getMethodDeclaration(), "method declaration")
                        .getPositionInfo();
            assertTrue(position.getURI().orElseThrow().toString().endsWith("B.java"),
                "expected the declaration in B.java, but got " + position);
            assertEquals(6, position.getStartPosition().line(),
                "getX is declared in line 6 of B.java, but got " + position);
        }
    }

    @Test
    void mergedFieldKeepsTheTypeOfTheJavaDeclaration() throws Exception {
        try (KeYEnvironment<?> env =
            KeYEnvironment.load(problem("jml-member-java-type"), null, null, null)) {
            KeYJavaType type =
                Objects.requireNonNull(env.getJavaInfo().getKeYJavaType("pk.U"), "type pk.U");
            ProgramVariable field =
                Objects.requireNonNull(env.getJavaInfo().getAttribute("f", type), "field f");
            KeYJavaType fieldType =
                Objects.requireNonNull(field.getKeYJavaType(), "field type");
            assertEquals("b.Box", fieldType.getFullName(),
                "U.java declares f as b.Box, but got " + fieldType);
        }
    }

    @Test
    void jmlTypeIsResolvedWithTheImportsOfTheJmlFile() throws Exception {
        String messages = loadFailure("jml-type-other-import");
        assertTrue(
            messages.contains(
                "Java declares 'public a.Box f', the .jml file declares 'public b.Box f'"),
            "V.java imports a.Box and V.jml imports b.Box, but got " + messages);
    }

    @Test
    void javaTypeIsResolvedWithTheImportsOfTheJavaFile() throws Exception {
        String messages = loadFailure("jml-type-shadowed-by-import");
        assertTrue(messages.contains(
            "Java declares 'public a.Outer.Inner e', the .jml file declares 'public pk.Outer.Inner e'"),
            "the import a.Outer of T.java shadows pk.Outer, but got " + messages);
    }

    @Test
    void jmlTypesOfAnotherPackageFailTheLoad() throws Exception {
        String messages = loadFailure("jml-type-other-package");
        assertTrue(
            messages.contains(
                "Java declares 'public a.Box f', the .jml file declares 'public b.Box f'"),
            "expected a field type mismatch, but got " + messages);
    }

    @Test
    void differentlyQualifiedNamesOfOneTypeMatch() throws Exception {
        try (KeYEnvironment<?> env =
            KeYEnvironment.load(problem("jml-type-qualified"), null, null, null)) {
            KeYJavaType type =
                Objects.requireNonNull(env.getJavaInfo().getKeYJavaType("pk.T"), "type pk.T");
            ProgramVariable field =
                Objects.requireNonNull(env.getJavaInfo().getAttribute("e", type), "field e");
            assertEquals("pk.Outer.Inner",
                Objects.requireNonNull(field.getKeYJavaType(), "field type").getFullName());
            List<String> contracts = contractTexts(env, "pk.T::m");
            assertTrue(contracts.stream().anyMatch(it -> it.contains("= 1")),
                "the contract of T.jml must be attached to m, but got " + contracts);
        }
    }

    @Test
    void unresolvableTypeInJmlFileFailsTheLoad() throws Exception {
        String messages = loadFailure("jml-type-unresolvable");
        assertTrue(messages.contains("method m(Unknwn (cannot be resolved))"),
            "expected an unresolvable type error, but got " + messages);
    }

    @Test
    void missingJavaMemberOfNestedClassNamesTheJavaFile() throws Exception {
        String messages = loadFailure("jml-nested-missing-member");
        assertTrue(messages.contains("field b in") && messages.contains("O.java'"),
            "the field b of O.jml has no Java declaration in O.java, but got " + messages);
    }

    @Test
    void jmlFileWithoutThePackageDeclarationOfItsJavaFileFailsTheLoad() throws Exception {
        // JML RM §17.2: the .jml file has the same package declaration as the .java file
        String messages = loadFailure("jml-no-package-declaration");
        assertTrue(messages.contains("F.jml' has no package declaration, its .java file '")
                && messages.contains("F.java' declares package pk"),
            "F.java declares package pk, F.jml has no package declaration, but got " + messages);
    }

    @Test
    void filesWithoutPackageDeclarationAreInThePackageOfTheirFolder() throws Exception {
        try (KeYEnvironment<?> env = KeYEnvironment.load(
            problem("jml-no-package-declaration-both"), null, null, null)) {
            List<String> contracts = contractTexts(env, "pk.F[pk.F::get(");
            assertTrue(contracts.stream().anyMatch(it -> it.contains("= 1")),
                "pk/F.java and pk/F.jml have no package declaration, F.jml specifies pk.F, but got "
                    + contracts);
        }
    }

    @Test
    void jmlFileInTheSourceRootIsInTheUnnamedPackage() throws Exception {
        try (KeYEnvironment<?> env =
            KeYEnvironment.load(problem("jml-default-package"), null, null, null)) {
            List<String> contracts = contractTexts(env, "D[D::get(");
            assertTrue(contracts.stream().anyMatch(it -> it.contains("= 1")),
                "D.jml specifies the class D of the unnamed package, but got " + contracts);
        }
    }

    @Test
    void ghostOnAJavaFieldFailsTheLoad() throws Exception {
        // javac compiles x as a field; a JML comment before it does not make it ghost
        String messages = loadFailure("jml-ghost-on-java-field");
        assertTrue(messages.contains(
            "The JML modifier ghost is not allowed on the Java declaration of field x"),
            "G.java marks the Java field x ghost, but got " + messages);
        assertTrue(messages.contains("G.java:4:"),
            "expected the error at line 4 of G.java, but got " + messages);
    }

    @Test
    void modelOnAJavaMethodFailsTheLoad() throws Exception {
        // javac compiles m as a method whose body runs; a JML comment before it does not make it
        // model
        String messages = loadFailure("jml-model-on-java-method");
        assertTrue(messages.contains(
            "The JML modifier model is not allowed on the Java declaration of method m"),
            "M.java marks the Java method m model, but got " + messages);
        assertTrue(messages.contains("M.java:6:"),
            "expected the error at line 6 of M.java, but got " + messages);
    }

    @Test
    void modelOnAJavaTypeFailsTheLoad() throws Exception {
        String messages = loadFailure("jml-model-on-java-type");
        assertTrue(messages.contains(
            "The JML modifier model is not allowed on the Java declaration of type T"),
            "T.java marks the Java type T model, but got " + messages);
        assertTrue(messages.contains("T.java:3:"),
            "expected the error at line 3 of T.java, but got " + messages);
    }

    @Test
    void ghostOnAJavaParameterFailsTheLoad() throws Exception {
        String messages = loadFailure("jml-ghost-on-java-parameter");
        assertTrue(messages.contains(
            "The JML modifier ghost is not allowed on the Java declaration of parameter p"),
            "P.java marks the Java parameter p ghost, but got " + messages);
        assertTrue(messages.contains("P.java:4:"),
            "expected the error at line 4 of P.java, but got " + messages);
    }

    @Test
    void recordHeaderOfJmlFileMustEqualTheJavaHeader() throws Exception {
        String names = loadFailure("jml-record-components");
        assertTrue(names.contains(
            "Java declares 'public record R(int x)', the .jml file declares 'public record R(long y, boolean z)'"),
            "R.jml declares the components y and z for the record R(int x), but got " + names);
        String annotation = loadFailure("jml-record-component-annotation");
        assertTrue(annotation.contains(
            "Java declares 'public record R(@java.lang.Deprecated int x)', the .jml file declares 'public record R(int x)'"),
            "R.jml leaves out the annotation of the component x, but got " + annotation);
    }

    @Test
    void jmlModifiersOfRecordComponentsComeFromTheJmlFile() throws Exception {
        List<String> inJml = recordFieldModifiers("jml-record-component-jml");
        assertTrue(inJml.contains("/*@spec_public*/"),
            "R.jml declares the component x spec_public, but got " + inJml);
        // JML RM §17.3: the JML of R.jml replaces the JML of R.java
        assertEquals(recordFieldModifiers("jml-record-plain-overlay"),
            recordFieldModifiers("jml-record-component-jml-java"),
            "R.java declares the component x spec_public, R.jml does not");
    }

    @Test
    void jmlFileSpecifiesTheImplicitlyDeclaredMembersOfARecord() throws Exception {
        // JML RM §5.1.2: the .jml file specifies the accessor method x() and the canonical
        // constructor that the record R declares implicitly (JLS 8.10.3, 8.10.4)
        try (KeYEnvironment<?> env =
            KeYEnvironment.load(problem("jml-record-implicit-members"), null, null, null)) {
            List<String> names = new ArrayList<>();
            for (Contract contract : env.getSpecificationRepository().getAllContracts()) {
                names.add(contract.getName());
            }
            assertTrue(names.contains("pk.R[pk.R::x()].JML normal_behavior operation contract.0"),
                "R.jml specifies the accessor method x(), but got " + names);
            List<String> constructor = contractTexts(env, "pk.R[pk.R::R(int)]");
            assertTrue(constructor.stream()
                    .anyMatch(it -> it.replaceAll("\\s+", " ").contains("self.x = y")),
                "R.jml specifies the canonical constructor with the parameter y, but got "
                    + constructor);
        }
    }

    @Test
    void implicitlyDeclaredRecordMembersHaveTheTypesAndAnnotationsOfTheirComponents()
            throws Exception {
        // JLS 8.10.1, 8.10.3, 8.10.4: the accessor of the variable arity component ys returns
        // int[]; the accessor of x has the annotation @M, which applies to methods, the canonical
        // constructor neither @M nor @F, which applies to fields
        try (KeYEnvironment<?> env =
            KeYEnvironment.load(problem("jml-record-implicit-annotations"), null, null, null)) {
            assertTrue(contractTexts(env, "pk.R[pk.R::x()]").stream()
                    .anyMatch(it -> it.contains("result_x = self.x")));
            assertTrue(contractTexts(env, "pk.R[pk.R::ys()]").stream()
                    .anyMatch(it -> it.contains("result_ys = self.ys")));
            assertTrue(contractTexts(env, "pk.R[pk.R::R(").stream()
                    .anyMatch(it -> it.contains("self.x = x")));
        }
        String messages = loadFailure("jml-record-implicit-annotation-omitted");
        assertTrue(messages.contains(
            "Java declares '@pk.M public int x()', the .jml file declares 'public int x()'"),
            "R.jml omits the annotation @M of the accessor x(), but got " + messages);
    }

    @Test
    void jmlFileSpecifiesTheCompactCanonicalConstructorOfARecord() throws Exception {
        try (KeYEnvironment<?> env =
            KeYEnvironment.load(problem("jml-record-compact-constructor"), null, null, null)) {
            List<String> constructor = contractTexts(env, "pk.R[pk.R::R(int)]");
            assertTrue(constructor.stream()
                    .anyMatch(it -> it.replaceAll("\\s+", " ").contains("self.x >= 0")),
                "R.jml specifies the canonical constructor, which R.java declares in compact "
                    + "form, but got " + constructor);
        }
    }

    @Test
    void implicitlyDeclaredAccessorMethodIsPublic() throws Exception {
        String messages = loadFailure("jml-record-accessor-private");
        assertTrue(messages.contains(
            "Java declares 'public int x()', the .jml file declares 'private int x()'"),
            "R.jml declares the accessor method x() private, but got " + messages);
    }

    @Test
    void jmlFileSpecifiesTheImplicitlyDeclaredEqualsHashCodeAndToStringOfARecord()
            throws Exception {
        // JLS 8.10.3: a record class declares public final equals, hashCode and toString
        // implicitly; the .jml file declares them as the JLS does
        try (KeYEnvironment<?> env = KeYEnvironment
                .load(problem("jml-record-equals-hashcode-tostring"), null, null, null)) {
            List<String> contracts = contractTexts(env, "pk.R[pk.R::hashCode()]");
            assertTrue(contracts.stream().anyMatch(it -> it.contains("result_hashCode = 7")),
                "R.jml specifies hashCode(), but got " + contracts);
            assertFalse(contractTexts(env, "pk.R[pk.R::toString()]").isEmpty(),
                "R.jml specifies toString()");
            assertFalse(contractTexts(env, "pk.R[pk.R::equals(java.lang.Object)]").isEmpty(),
                "R.jml specifies equals(Object)");
        }
    }

    @Test
    void parametersOfACompactConstructorOfAJmlFileHaveTheJmlOfTheRecordComponents()
            throws Exception {
        // JLS 8.10.4.2: the parameters of a compact constructor are the record components
        try (KeYEnvironment<?> env = KeYEnvironment
                .load(problem("jml-record-compact-jml-normal-java"), null, null, null)) {
            KeYJavaType type =
                Objects.requireNonNull(env.getJavaInfo().getKeYJavaType("pk.R"), "type pk.R");
            IProgramMethod constructor = Objects.requireNonNull(
                env.getJavaInfo().getConstructor(type,
                    ImmutableList.of(Objects.requireNonNull(
                        env.getJavaInfo().getKeYJavaType("java.lang.String"),
                        "type java.lang.String")),
                    type, true),
                "constructor R(String)");
            assertTrue(JMLInfoExtractor.parameterIsNullable(constructor, 0),
                "R.jml declares the record component s nullable");
        }
    }

    @Test
    void parameterJmlOfACanonicalConstructorThatJavaDeclaresInCompactFormFailsTheLoad()
            throws Exception {
        // JLS 8.10.4.2: the parameters of the compact constructor of R.java are its record
        // components, whose JML is that of the record components of R.jml
        String messages = loadFailure("jml-record-normal-jml-compact-java");
        assertTrue(messages.contains("The JML of the parameter s of the canonical constructor of R"
            + " differs from the JML of its record component"),
            "R.jml declares the parameter s nullable, but not the record component s, but got "
                + messages);
    }

    @Test
    void parameterJmlOfACanonicalConstructorThatDiffersFromItsRecordComponentFailsTheLoad()
            throws Exception {
        String messages = loadFailure("jml-record-parameter-jml-differs");
        assertTrue(messages.contains("The JML of the parameter s of the canonical constructor of R"
            + " differs from the JML of its record component"),
            "R.jml declares the parameter s non_null and the record component s nullable, but got "
                + messages);
    }

    @Test
    void parameterJmlOfACanonicalConstructorIsThatOfItsRecordComponent() throws Exception {
        try (KeYEnvironment<?> env = KeYEnvironment
                .load(problem("jml-record-parameter-jml-same"), null, null, null)) {
            KeYJavaType type =
                Objects.requireNonNull(env.getJavaInfo().getKeYJavaType("pk.R"), "type pk.R");
            IProgramMethod constructor = Objects.requireNonNull(
                env.getJavaInfo().getConstructor(type,
                    ImmutableList.of(Objects.requireNonNull(
                        env.getJavaInfo().getKeYJavaType("java.lang.String"),
                        "type java.lang.String")),
                    type, true),
                "constructor R(String)");
            assertTrue(JMLInfoExtractor.parameterIsNullable(constructor, 0),
                "R.jml declares the record component s nullable");
        }
    }

    @Test
    void jmlFileSpecifiesTheParametersOfImplicitlyDeclaredMethods() throws Exception {
        // JLS 8.10.3, 8.9.3: the record class R declares equals(Object) and the enum class E
        // declares valueOf(String) implicitly
        try (KeYEnvironment<?> env = KeYEnvironment
                .load(problem("jml-implicit-method-parameter-jml"), null, null, null)) {
            JavaInfo javaInfo = env.getJavaInfo();
            KeYJavaType record =
                Objects.requireNonNull(javaInfo.getKeYJavaType("pk.R"), "type pk.R");
            assertTrue(JMLInfoExtractor.parameterIsNullable(Objects.requireNonNull(
                javaInfo.getProgramMethod(record, "equals",
                    ImmutableList.of(javaInfo.getJavaLangObject()), record),
                "method R.equals"), 0),
                "R.jml declares the parameter of equals nullable");
            KeYJavaType enumType =
                Objects.requireNonNull(javaInfo.getKeYJavaType("pk.E"), "type pk.E");
            assertTrue(JMLInfoExtractor.parameterIsNullable(Objects.requireNonNull(
                javaInfo.getProgramMethod(enumType, "valueOf",
                    ImmutableList.of(Objects.requireNonNull(
                        javaInfo.getKeYJavaType("java.lang.String"), "type java.lang.String")),
                    enumType),
                "method E.valueOf"), 0),
                "E.jml declares the parameter of valueOf nullable");
        }
    }

    @Test
    void jmlModifiersBeforeFieldsThatTheJavaFileGroupsDifferentlyFailTheLoad() throws Exception {
        String messages = loadFailure("jml-modifiers-before-regrouped-fields");
        assertTrue(messages.contains("The JML modifiers before the .jml declaration of the fields a"
            + " would apply to the field declaration of the .java file, which declares a, b."),
            "F.jml writes spec_public before the field a only, but got " + messages);
    }

    @Test
    void classInvariantBeforeFieldsThatTheJavaFileGroupsDifferentlyLoads() throws Exception {
        try (KeYEnvironment<?> env = KeYEnvironment
                .load(problem("jml-invariant-before-regrouped-fields"), null, null, null)) {
            KeYJavaType type =
                Objects.requireNonNull(env.getJavaInfo().getKeYJavaType("pk.F"), "type pk.F");
            assertFalse(env.getSpecificationRepository().getClassInvariants(type).isEmpty(),
                "F.jml declares a class invariant before the field a");
        }
    }

    @Test
    void jmlFileSpecifiesTheDefaultConstructor() throws Exception {
        // JML RM §10.6.1: the .jml file specifies the default constructor that the class A
        // declares implicitly (JLS 8.8.9)
        try (KeYEnvironment<?> env =
            KeYEnvironment.load(problem("jml-default-constructor"), null, null, null)) {
            List<String> contracts = contractTexts(env, "pk.A[pk.A::A()]");
            assertTrue(contracts.stream().anyMatch(it -> it.contains("self.f = 0")),
                "A.jml specifies the default constructor of A, but got " + contracts);
        }
    }

    @Test
    void jmlFileSpecifiesTheDefaultConstructorOfAMemberClassOfAnInterface() throws Exception {
        // The class N is implicitly public (JLS 9.5), so is its default constructor (JLS 8.8.9)
        try (KeYEnvironment<?> env = KeYEnvironment
                .load(problem("jml-interface-member-default-constructor"), null, null, null)) {
            List<String> contracts = contractTexts(env, "pk.I.N[pk.I.N::N()]");
            assertTrue(contracts.stream().anyMatch(it -> it.contains("self.f = 1")),
                "I.jml specifies the default constructor of N, but got " + contracts);
        }
    }

    @Test
    void jmlDeclarationOfAMemberThatKeYAddsFailsTheLoad() throws Exception {
        // JML RM §17.2: $allocate is a method that KeY adds to A; Java declares no such method
        String messages = loadFailure("jml-key-member");
        assertTrue(messages.contains("The JML declaration of method $allocate() in")
                && messages.contains("has no corresponding Java declaration"),
            "A.jml declares the method $allocate(), but got " + messages);
    }

    @Test
    void jmlDeclarationWithoutJavaDeclarationInAnEnumFailsTheLoad() throws Exception {
        String messages = loadFailure("jml-enum-member-without-java");
        assertTrue(messages.contains("The JML declaration of method foo() in")
                && messages.contains("has no corresponding Java declaration"),
            "E.jml declares a method foo() that E.java does not declare, but got " + messages);
    }

    @Test
    void jmlFileSpecifiesTheDefaultConstructorOfAnEnum() throws Exception {
        // JML RM §10.6.1: the .jml file specifies the default constructor that the enum class E
        // declares implicitly, which is private (JLS 8.9.2)
        try (KeYEnvironment<?> env =
            KeYEnvironment.load(problem("jml-enum-default-constructor"), null, null, null)) {
            KeYJavaType type =
                Objects.requireNonNull(env.getJavaInfo().getKeYJavaType("pk.E"), "type pk.E");
            IProgramMethod constructor = Objects.requireNonNull(
                env.getJavaInfo().getConstructor(type, ImmutableList.nil(), type, true),
                "default constructor of E");
            assertTrue(JMLInfoExtractor.isHelper(constructor),
                "E.jml declares the default constructor of E helper");
        }
    }

    @Test
    void defaultConstructorOfAnEnumIsPrivateWithoutAccessModifier() throws Exception {
        // JLS 8.9.2: a constructor of an enum class without access modifier is private
        KeYEnvironment.load(problem("jml-enum-default-constructor-without-modifier"), null, null,
            null).dispose();
    }

    @Test
    void specificationAfterTheLastDeclarationOfAJmlFileDoesNotSpecifyTheDefaultConstructor()
            throws Exception {
        try (KeYEnvironment<?> env = KeYEnvironment
                .load(problem("jml-default-constructor-trailing-spec"), null, null, null)) {
            List<String> contracts = contractTexts(env, "pk.A[pk.A::A()]");
            assertEquals(1, contracts.size(),
                "A.jml specifies the default constructor of A once, but got " + contracts);
            assertTrue(contracts.getFirst().contains("self.f = 0"),
                "A.jml specifies the default constructor of A, but got " + contracts);
        }
    }

    @Test
    void jmlModifierBeforeANestedEnumModifiesTheEnum() throws Exception {
        // JML RM §4.3: a JML modifier is part of the declaration that follows it
        try (KeYEnvironment<?> env =
            KeYEnvironment.load(problem("jml-pure-before-nested-enum"), null, null, null)) {
            KeYJavaType outer =
                Objects.requireNonNull(env.getJavaInfo().getKeYJavaType("pk.O"), "type pk.O");
            KeYJavaType nested = Objects.requireNonNull(
                env.getJavaInfo().getKeYJavaType("pk.O.K"), "type pk.O.K");
            assertTrue(JMLInfoExtractor.isPureByDefault(nested),
                "O.java writes pure before the enum K");
            IProgramMethod inc = Objects.requireNonNull(env.getJavaInfo().getProgramMethod(outer,
                "inc", List.<KeYJavaType>of(), outer), "method O.inc");
            assertFalse(JMLInfoExtractor.isPure(inc),
                "O.java writes pure before the enum K, not before the method inc()");
        }
    }

    @Test
    void jmlDeclarationOfARecordWithoutJavaDeclarationIsReported() throws Exception {
        String messages = loadFailure("jml-record-member-without-java");
        assertTrue(messages.contains("does not correspond to its Java declaration"),
            "R.jml declares the canonical constructor of R without public (JLS 8.10.4), but got "
                + messages);
        assertTrue(messages.contains("The JML declaration of method foo(java.lang.String) in")
                && messages.contains("has no corresponding Java declaration"),
            "R.jml declares a method foo(String) that R.java does not declare, but got "
                + messages);
    }

    @Test
    void modifiersBeforeAnInitializerAreReportedAtTheirComment() throws Exception {
        String messages = loadFailure("jml-modifiers-before-initializer");
        assertTrue(messages.contains("Modifiers before node that cannot have modifiers"),
            "I.java writes the modifier helper before an initializer, but got " + messages);
        assertTrue(messages.contains("I.java:4:"),
            "expected the error at line 4 of I.java, but got " + messages);
    }

    @Test
    void modelOrGhostDeclarationOfAJavaMemberFailsTheLoad() throws Exception {
        String messages = loadFailure("jml-model-on-java-member");
        assertTrue(messages.contains(
            "The JML modifier ghost is not allowed on the Java declaration of field x"),
            "M.jml declares the Java field x ghost, but got " + messages);
        assertTrue(messages.contains("M.jml:4:"),
            "expected the error at line 4 of M.jml, but got " + messages);
    }

    @Test
    void javaModifierInAJmlAnnotationOnAJavaDeclarationFailsTheLoad() throws Exception {
        // JML RM §17.2: the .jml declaration of a Java field has the Java modifiers of the field
        String messages = loadFailure("jml-java-modifier-in-annotation");
        assertTrue(messages.contains("The Java modifier static is not allowed in a JML annotation"
            + " on the Java declaration of field f"),
            "S.jml declares the instance field f static, but got " + messages);
        assertTrue(messages.contains("S.jml:4:"),
            "expected the error at line 4 of S.jml, but got " + messages);
    }

    @Test
    void errorAboutAJavaModifierInAJmlAnnotationIsLocatedAtTheModifier() throws Exception {
        String messages = loadFailure("jml-java-modifier-after-jml-modifier");
        assertTrue(messages.contains("The Java modifier static is not allowed in a JML annotation")
                && messages.contains("D.java:3:9"),
            "expected the error at the modifier static in line 3, but got " + messages);
    }

    @Test
    void jmlModifierFinalOnAJavaFieldFailsTheLoad() throws Exception {
        // JML RM §9.1.1: final in JML forbids the assignment of the field outside its initializers
        // and constructors, which KeY does not check
        String messages = loadFailure("jml-final-on-java-field");
        assertTrue(messages.contains(
            "The JML modifier final is not supported on the Java declaration of field x"),
            "C.java declares the field x final in JML, but got " + messages);
        assertTrue(messages.contains("C.java:4:"),
            "expected the error at line 4 of C.java, but got " + messages);
    }

    @Test
    void jmlModifierInstanceOnAJavaFieldFailsTheLoad() throws Exception {
        // JML RM §9.1.7: instance designates a non-static JML field
        String messages = loadFailure("jml-instance-on-java-field");
        assertTrue(messages.contains(
            "The JML modifier instance is not allowed on the Java declaration of field X"),
            "I.jml declares the field X of an interface instance, but got " + messages);
        assertTrue(messages.contains("I.jml:4:"),
            "expected the error at line 4 of I.jml, but got " + messages);
    }

    @Test
    void modelBeforeTheTypeOfAJmlFileFailsTheLoad() throws Exception {
        String messages = loadFailure("jml-model-before-jml-type");
        assertTrue(messages.contains(
            "The JML modifier model is not allowed on the Java declaration of type A"),
            "A.jml marks the Java type A model, but got " + messages);
        assertTrue(messages.contains("A.jml:3:"),
            "expected the error at line 3 of A.jml, but got " + messages);
    }

    @Test
    void modelMemberOfAJmlFileWithoutJavaCounterpartFailsTheLoad() throws Exception {
        // a model method is declared inside a JML comment (JML RM §3.5)
        String messages = loadFailure("jml-model-without-java-member");
        assertTrue(messages.contains("method q() in")
                && messages.contains("has no corresponding Java declaration"),
            "Q.jml declares q() outside a JML comment, but got " + messages);
    }

    @Test
    void methodBodyInAClassPathJmlFileFailsTheLoad() throws Exception {
        // KeY removes the method bodies of class path files after the merge
        String messages = loadFailure("jml-classpath-method-body");
        assertTrue(messages.contains("The JML declaration of method get() has a body"),
            "P.jml in the class path declares a body for the Java method get, but got "
                + messages);
    }

    @Test
    void constructorBodyInJmlFileFailsTheLoad() throws Exception {
        String messages = loadFailure("jml-constructor-body");
        assertTrue(messages.contains("constructor P(int) has a body"),
            "P.jml declares a body for the Java constructor, but got " + messages);
    }

    @Test
    void otherExceptionsInJmlFileFailTheLoad() throws Exception {
        String messages = loadFailure("jml-throws");
        assertTrue(messages.contains(
            "Java declares 'public int get(int) throws java.io.IOException', the .jml file declares 'public int get(int) throws java.lang.Exception'"),
            "X.jml declares Exception for get, but got " + messages);
    }

    @Test
    void sameExceptionsInOtherOrderAndSpellingMatch() throws Exception {
        try (KeYEnvironment<?> env =
            KeYEnvironment.load(problem("jml-throws-same"), null, null, null)) {
            List<String> contracts = contractTexts(env, "pk.Y[pk.Y::put(");
            assertTrue(contracts.stream().anyMatch(it -> it.contains("= b")),
                "the contract of Y.jml must be attached to put, but got " + contracts);
        }
    }

    @Test
    void jmlDocumentsBeforeTypesInSeveralJavaFilesLoad() throws Exception {
        try (KeYEnvironment<?> env =
            KeYEnvironment.load(problem("jml-docs-before-types"), null, null, null)) {
            for (String type : List.of("pk.A", "pk.B")) {
                assertTrue(
                    JMLInfoExtractor
                            .isNullableByDefault(Objects.requireNonNull(
                                env.getJavaInfo().getKeYJavaType(type), "type " + type)),
                    "the JML comment before " + type + " declares it nullable_by_default");
            }
        }
    }

    @Test
    void jmlModifiersOfATypeComeFromTheJmlFile() throws Exception {
        try (KeYEnvironment<?> env =
            KeYEnvironment.load(problem("jml-type-modifiers"), null, null, null)) {
            for (String type : List.of("pk.N", "pk.N.In", "pk.E")) {
                assertTrue(
                    JMLInfoExtractor
                            .isNullableByDefault(Objects.requireNonNull(
                                env.getJavaInfo().getKeYJavaType(type), "type " + type)),
                    "the .jml file declares " + type + " nullable_by_default");
            }
        }
    }

    @Test
    void jmlModifiersOfATypeInTheJavaFileAreIgnored() throws Exception {
        try (KeYEnvironment<?> env =
            KeYEnvironment.load(problem("jml-type-modifiers"), null, null, null)) {
            for (String method : List.of("pk.D[pk.D::len(", "pk.F[pk.F::len(")) {
                List<String> contracts = contractTexts(env, method);
                assertTrue(contracts.stream().anyMatch(it -> it.contains("!x = null")),
                    "the .jml file of " + method + " does not declare the type "
                        + "nullable_by_default, but got " + contracts);
            }
        }
    }

    @Test
    void typeWithoutJavaDeclarationInAJmlFileOfAJavaTypeFailsTheLoad() throws Exception {
        String messages = loadFailure("jml-extra-type");
        assertTrue(messages.contains("Type 'pk.Extra'") && messages.contains("A.jml"),
            "A.jml declares the type Extra without Java declaration, but got " + messages);
    }

    @Test
    void jmlFileSupersedesTheJmlOfAllTypesOfItsJavaFile() throws Exception {
        try (KeYEnvironment<?> env =
            KeYEnvironment.load(problem("jml-other-type-of-java-file"), null, null, null)) {
            List<String> contracts = contractTexts(env, "pk.H[pk.H::h(");
            assertFalse(contracts.stream().anyMatch(it -> it.contains("= 5")),
                "U.jml supersedes the contract of H in U.java, but got " + contracts);
            List<String> specified = contractTexts(env, "pk.U[pk.U::u(");
            assertTrue(specified.stream().anyMatch(it -> it.contains("= 2")),
                "the contract of U.jml must be attached to u, but got " + specified);
        }
    }

    @Test
    void ghostFieldNamedLikeAJavaFieldFailsTheLoad() throws Exception {
        String inJava = loadFailure("jml-ghost-duplicate-java");
        assertTrue(inJava.contains("already declares a field x"),
            "G.java declares a ghost field x next to the field x, but got " + inJava);
        String inJml = loadFailure("jml-ghost-duplicate");
        assertTrue(inJml.contains("already declares a field x"),
            "G.jml declares a ghost field x next to the field x, but got " + inJml);
    }

    @Test
    void modelMethodWithTheSignatureOfAJavaMethodFailsTheLoad() throws Exception {
        String messages = loadFailure("jml-model-duplicate");
        assertTrue(messages.contains(
            "already declares a method m with the parameter types [java.lang.Object]"),
            "M.jml declares a model method m(java.lang.Object) next to m(Object), but got "
                + messages);
    }

    @Test
    void modelMethodWithAJmlParameterTypeOverloadsAJavaMethod() throws Exception {
        try (KeYEnvironment<?> env =
            KeYEnvironment.load(problem("jml-model-overload"), null, null, null)) {
            KeYJavaType type =
                Objects.requireNonNull(env.getJavaInfo().getKeYJavaType("pk.M"), "type pk.M");
            List<String> methods = env.getJavaInfo().getAllProgramMethods(type).stream()
                    .filter(it -> it.getName().equals("m"))
                    .map(it -> Objects.requireNonNull(it.getParameterType(0), "parameter type")
                            .getName())
                    .toList();
            assertEquals(2, methods.size(),
                "M declares m(int) and the model method m(\\bigint), but got " + methods);
        }
    }

    @Test
    void jmlFileInTheJavaSourceSpecifiesItsClass() throws Exception {
        try (KeYEnvironment<?> env =
            KeYEnvironment.load(problem("jml-java-source"), null, null, null)) {
            List<String> contracts = contractTexts(env, "pk.A[pk.A::get(");
            assertTrue(contracts.stream().anyMatch(it -> it.contains("result_get = 1")),
                "the contract of A.jml must be attached to get, but got " + contracts);
        }
    }

    @Test
    void jmlFileWithoutJavaFileInTheJavaSourceFailsTheLoad() throws Exception {
        // JML RM §17.2: a .jml file has a corresponding .java or .class file; KeY reads no
        // .class files, so it would read X.jml as the implementation of X
        String messages = loadFailure("jml-java-source-without-java");
        assertTrue(messages.contains("X.jml' specifies types that no .java file of the Java "
            + "source declares (JML RM §17.2).") && messages.contains("X.jml:3:1"),
            "src contains X.jml without X.java, but got " + messages);
    }

    @Test
    void loadingASingleJavaFileReadsItsJmlFile() throws Exception {
        Path javaFile = problem("jml-java-source").resolveSibling("src").resolve("pk")
                .resolve("A.java");
        @SuppressWarnings({ "NullAway", "argument.type.incompatible" })
        AbstractProblemLoader loader = new SingleThreadProblemLoader(javaFile, null, null, null,
            AbstractProfile.getDefaultProfile(), false, new DefaultUserInterfaceControl(null),
            false, new Properties());
        loader.setLoadSingleJavaFile(true);
        loader.load();
        Services services =
            Objects.requireNonNull(loader.getInitConfig(), "init config").getServices();
        List<String> contracts = new ArrayList<>();
        for (Contract contract : services.getSpecificationRepository().getAllContracts()) {
            if (contract.getName().contains("pk.A[pk.A::get(")) {
                contracts.add(contract.getPlainText(services));
            }
        }
        assertTrue(contracts.stream().anyMatch(it -> it.contains("result_get = 1")),
            "the contract of A.jml must be attached to get, but got " + contracts);
    }

    @Test
    void jmlFileBeforeItsJavaFileInTheJavaSourceSpecifiesTheJavaType() throws Exception {
        // H.jml comes before U.java, which declares H; V names H (JLS 6.4.1)
        try (KeYEnvironment<?> env =
            KeYEnvironment.load(problem("jml-java-source-jml-before-java"), null, null, null)) {
            KeYJavaType h =
                Objects.requireNonNull(env.getJavaInfo().getKeYJavaType("pk.H"), "type pk.H");
            KeYJavaType v =
                Objects.requireNonNull(env.getJavaInfo().getKeYJavaType("pk.V"), "type pk.V");
            List<KeYJavaType> parameters = env.getJavaInfo().getAllProgramMethods(v).stream()
                    .filter(it -> it.getName().equals("v"))
                    .map(it -> Objects.requireNonNull(it.getParameterType(0), "parameter type"))
                    .toList();
            assertEquals(List.of(h), parameters,
                "V.v takes the type pk.H that U.java declares and H.jml specifies");
        }
    }

    @Test
    void jmlFileOfAClassOfAnotherSourceFailsTheLoad() throws Exception {
        String classPathClass = loadFailure("jml-other-source");
        assertTrue(classPathClass.contains("specifies type 'pk.A', which is declared in")
                && classPathClass.contains("A.java"),
            "src/pk/A.jml specifies the class pk.A of the class path, but got " + classPathClass);
        String bootClass = loadFailure("jml-other-source-boot");
        assertTrue(bootClass.contains("specifies type 'java.lang.Integer', which is declared in"),
            "src/java/lang/Integer.jml specifies a boot class, but got " + bootClass);
        String bootClassFromClassPath = loadFailure("jml-classpath-boot");
        assertTrue(
            bootClassFromClassPath
                    .contains("specifies type 'java.lang.Integer', which is declared in"),
            "lib/java/lang/Integer.jml specifies a boot class, but got " + bootClassFromClassPath);
        String sourceClass = loadFailure("jml-classpath-java-source");
        assertTrue(sourceClass.contains("specifies type 'pk.A', which is declared in")
                && sourceClass.contains("A.jml"),
            "specs/pk/A.jml specifies the class pk.A of the Java source, but got " + sourceClass);
    }

    @Test
    void jmlFileOfAnotherTypeKeepsTheJmlOfTheJavaFile() throws Exception {
        try (KeYEnvironment<?> env =
            KeYEnvironment.load(problem("jml-file-of-other-type"), null, null, null)) {
            List<String> u = contractTexts(env, "pk.U[pk.U::u(");
            assertTrue(u.stream().anyMatch(it -> it.contains("result_u = 1")),
                "H.jml is not the .jml file of U.java, so U keeps its contract, but got " + u);
            List<String> h = contractTexts(env, "pk.H[pk.H::h(");
            assertTrue(h.stream().anyMatch(it -> it.contains("result_h = 5")),
                "the contract of H.jml must be attached to h, but got " + h);
        }
    }

    @Test
    void memberTypesThatTheJmlFileOmitsAreInScope() throws Exception {
        try (KeYEnvironment<?> env =
            KeYEnvironment.load(problem("jml-omitted-member-types"), null, null, null)) {
            List<String> contracts =
                contractTexts(env, "pk.Outer.Inner[pk.Outer.Inner::get(pk.Outer.Base)]");
            assertTrue(contracts.stream().anyMatch(it -> it.contains("result_get = 1")),
                "Outer.jml names the member types Base, Ex and Shape of Outer.java, but got "
                    + contracts);
        }
    }

    @Test
    void jmlTextUsesTheImportsOfTheJmlFile() throws Exception {
        try (KeYEnvironment<?> env =
            KeYEnvironment.load(problem("jml-import-only-in-jml"), null, null, null)) {
            List<String> contracts = contractTexts(env, "pk.K[pk.K::get(");
            assertTrue(
                contracts.stream().anyMatch(it -> it.contains("result_get = pk2.Helper.ONE")),
                "K.jml imports pk2.Helper, but got " + contracts);
        }
        try (KeYEnvironment<?> env =
            KeYEnvironment.load(problem("jml-import-differs"), null, null, null)) {
            List<String> contracts = contractTexts(env, "pk.K[pk.K::get(");
            assertTrue(contracts.stream().anyMatch(it -> it.contains("result_get = pb.Helper.ONE")),
                "K.jml imports pb.Helper, K.java imports pa.Helper, but got " + contracts);
        }
    }

    @Test
    void ghostAndModelDeclarationsUseTheImportsOfTheJmlFile() throws Exception {
        try (KeYEnvironment<?> env =
            KeYEnvironment.load(problem("jml-ghost-type-import"), null, null, null)) {
            KeYJavaType k =
                Objects.requireNonNull(env.getJavaInfo().getKeYJavaType("pk.K"), "type pk.K");
            TypeDeclaration declaration =
                (TypeDeclaration) Objects.requireNonNull(k.getJavaType(), "Java type of pk.K");
            List<String> fields = new ArrayList<>();
            for (Field field : env.getJavaInfo().getAllFields(declaration)) {
                fields.add(field.getProgramName() + ":" + field.getType().getFullName());
            }
            assertTrue(fields.contains("h:pk2.Helper"),
                "K.jml declares the ghost field Helper h with import pk2.Helper, but got "
                    + fields);
            List<String> parameters = env.getJavaInfo().getAllProgramMethods(k).stream()
                    .filter(it -> it.getName().equals("one"))
                    .map(it -> Objects.requireNonNull(it.getParameterType(0), "parameter type")
                            .getFullName())
                    .toList();
            assertEquals(List.of("pk2.Helper"), parameters,
                "K.jml declares the model method one(Helper) with import pk2.Helper");
        }
    }

    @Test
    void jmlTextOfARecordUsesTheImportsOfTheJmlFile() throws Exception {
        // R.java imports pa.Helper, R.jml imports pb.Helper
        try (KeYEnvironment<?> env =
            KeYEnvironment.load(problem("jml-record-imports"), null, null, null)) {
            List<String> contracts = contractTexts(env, "pk.R[pk.R::get()]");
            assertTrue(contracts.stream().anyMatch(it -> it.contains("result_get = pb.Helper.ONE")),
                "R.jml specifies get() with pb.Helper.ONE, but got " + contracts);
            KeYJavaType r =
                Objects.requireNonNull(env.getJavaInfo().getKeYJavaType("pk.R"), "type pk.R");
            List<String> fields = new ArrayList<>();
            for (Field field : env.getJavaInfo().getAllFields((TypeDeclaration) Objects
                    .requireNonNull(r.getJavaType(), "Java type of pk.R"))) {
                fields.add(field.getProgramName() + ":" + field.getType().getFullName());
            }
            assertTrue(fields.contains("h:pb.Helper"),
                "R.jml declares the ghost field Helper h with import pb.Helper, but got " + fields);
        }
    }

    @Test
    void namesThatOnlyTheJavaFileImportsAreNotResolvedInTheJmlFile() throws Exception {
        // JLS 7.5: the import pa.Helper of K.java does not apply to K.jml
        String ghost = loadFailure("jml-ghost-type-not-imported");
        assertTrue(ghost.contains("The type Helper of a ghost or model declaration cannot be "
            + "resolved with the package declaration and the imports of the .jml file (JLS 7.5).")
                && ghost.contains("K.jml:4:22"),
            "K.jml declares the ghost field Helper h without importing Helper, but got " + ghost);
        String text = loadFailure("jml-text-type-not-imported");
        assertTrue(text.contains("Cannot resolve 'Helper.ONE'") && text.contains("K.jml:5:28"),
            "K.jml specifies get() with Helper.ONE without importing Helper, but got " + text);
    }

    @Test
    void jmlInMethodBodiesUsesTheImportsOfTheJavaFile() throws Exception {
        // K.java imports pa.Helper for the assert in the body of get; K.jml imports nothing
        try (KeYEnvironment<?> env =
            KeYEnvironment.load(problem("jml-body-keeps-java-imports"), null, null, null)) {
            List<String> contracts = contractTexts(env, "pk.K[pk.K::get(");
            assertTrue(contracts.stream().anyMatch(it -> it.contains("result_get = 1")),
                "the contract of K.jml must be attached to get, but got " + contracts);
        }
    }

    @Test
    void memberTypeShadowsAnImportOfTheJmlFile() throws Exception {
        // JLS 6.4.1: the member type Outer.Helper shadows the import pb.Helper of Outer.jml
        try (KeYEnvironment<?> env =
            KeYEnvironment.load(problem("jml-member-type-shadows-import"), null, null, null)) {
            List<String> contracts = contractTexts(env, "pk.Outer[pk.Outer::get(");
            assertTrue(
                contracts.stream().anyMatch(it -> it.contains("result_get = pk.Outer.Helper.ONE")),
                "the member type Outer.Helper shadows the import pb.Helper, but got " + contracts);
        }
    }

    @Test
    void annotationsAreComparedByTheirAnnotationInterfaces() throws Exception {
        // JLS 9.7.1, 9.7.3: @Ann(1) and @pk.Ann(value = 1) are the same annotation
        try (KeYEnvironment<?> env =
            KeYEnvironment.load(problem("jml-annotation-spelling"), null, null, null)) {
            List<String> contracts = contractTexts(env, "pk.A[pk.A::get(");
            assertTrue(contracts.stream().anyMatch(it -> it.contains("result_get = 1")),
                "the contract of A.jml must be attached to get, but got " + contracts);
        }
        String otherInterface = loadFailure("jml-annotation-import");
        assertTrue(otherInterface.contains(
            "Java declares '@pa.Mark public int m()', the .jml file declares '@pb.Mark public int m()'"),
            "@Mark of D.java is pa.Mark, @Mark of D.jml is pb.Mark, but got " + otherInterface);
    }

    @Test
    void annotationOfTheJdkIsTheSameInSimpleAndQualifiedForm() throws Exception {
        // JLS 7.3: java.lang is imported on demand, so @Deprecated is @java.lang.Deprecated
        try (KeYEnvironment<?> env =
            KeYEnvironment.load(problem("jml-annotation-jdk"), null, null, null)) {
            List<String> contracts = contractTexts(env, "pk.D[pk.D::m(");
            assertTrue(contracts.stream().anyMatch(it -> it.contains("result_m = 1")),
                "the contract of D.jml must be attached to m, but got " + contracts);
        }
    }

    @Test
    void annotationsInParametersAndTypesAreCompared() throws Exception {
        String parameter = loadFailure("jml-annotation-parameter");
        assertTrue(parameter.contains(
            "Java declares 'public int m(@uq.Peer pk.Node)', the .jml file declares 'public int m(@uq.Rep pk.Node)'"),
            "C.java has m(@Peer Node n), C.jml has m(@Rep Node n), but got " + parameter);
        String array = loadFailure("jml-annotation-array");
        assertTrue(array.contains(
            "Java declares 'public [[], [@uq.Peer]] pk.Node[] a', the .jml file declares 'public [[], [@uq.Rep]] pk.Node[] a'"),
            "C.java has Node @Peer [] a, C.jml has Node @Rep [] a, but got " + array);
    }

    @Test
    void pureModifierInJavaAndJmlFileLoadsWithoutDuplicate() throws Exception {
        try (KeYEnvironment<?> env =
            KeYEnvironment.load(problem("jml-pure-both"), null, null, null)) {
            assertNotNull(env.getJavaInfo().getKeYJavaType("pk.U"), "class pk.U must be loaded");
        }
    }

    @Test
    void jmlMethodWithoutJavaCounterpartFailsTheLoad() throws Exception {
        ProblemLoaderException exception = assertThrows(ProblemLoaderException.class,
            () -> KeYEnvironment.load(problem("jml-unknown-method"), null, null, null));
        String messages = messageChain(exception);
        assertTrue(messages.contains("has no corresponding Java declaration"),
            "expected missing Java counterpart error, but got " + messages);
        assertTrue(messages.contains("m(long)"),
            "expected the offending signature in the error, but got " + messages);
    }

    @Test
    void jmlModifierMismatchFailsTheLoad() throws Exception {
        ProblemLoaderException exception = assertThrows(ProblemLoaderException.class,
            () -> KeYEnvironment.load(problem("jml-modifier-mismatch"), null, null, null));
        String messages = messageChain(exception);
        assertTrue(
            messages.contains(
                "Java declares 'public int m()', the .jml file declares 'public static int m()'"),
            "expected modifier mismatch error, but got " + messages);
    }

    @Test
    void jmlFieldWithDifferentTypeFailsTheLoad() throws Exception {
        ProblemLoaderException exception = assertThrows(ProblemLoaderException.class,
            () -> KeYEnvironment.load(problem("jml-field-type"), null, null, null));
        String messages = messageChain(exception);
        assertTrue(
            messages.contains(
                "Java declares 'public int x', the .jml file declares 'public long x'"),
            "expected a field type mismatch error, but got " + messages);
        assertTrue(messages.contains("T.jml"),
            "expected the error at T.jml, but got " + messages);
    }

    @Test
    void multipleJmlFilesForOneClassAreRejected() throws Exception {
        ProblemLoaderException exception = assertThrows(ProblemLoaderException.class,
            () -> KeYEnvironment.load(problem("jml-last"), null, null, null));
        String messages = messageChain(exception);
        assertTrue(messages.contains("more than one JML specification file"),
            "expected duplicate JML file error, but got " + messages);
        assertTrue(messages.contains("C.jml") && messages.contains("C2.jml"),
            "expected both JML files in the error, but got " + messages);
    }

    /**
     * Loads the problem of the given folder and runs the automatic strategy on it.
     *
     * @param folder the folder below {@code testcase/issues/779}
     * @return whether the proof is closed
     */
    private static boolean proves(String folder) throws Exception {
        try (KeYEnvironment<?> env = KeYEnvironment.load(problem(folder), null, null, null)) {
            Proof proof = Objects.requireNonNull(env.getLoadedProof(), "loaded proof");
            Objects.requireNonNull(env.getProofControl(), "proof control")
                    .startAndWaitForAutoMode(proof);
            return proof.closed();
        }
    }

    private static String loadFailure(String folder) {
        ProblemLoaderException exception = assertThrows(ProblemLoaderException.class,
            () -> KeYEnvironment.load(problem(folder), null, null, null));
        return messageChain(exception);
    }

    private static Path problem(String folder) throws Exception {
        return Path.of(Objects.requireNonNull(
            Issue779JmlOverlayTest.class
                    .getResource("/testcase/issues/779/" + folder + "/problem.key"),
            "problem resource").toURI());
    }

    /**
     * The messages of an exception and its causes, each followed by its location as
     * {@code file:line:column} if it has one.
     */
    private static String messageChain(Throwable throwable) {
        StringBuilder messages = new StringBuilder();
        for (Throwable current = throwable; current != null; current = current.getCause()) {
            messages.append(current.getMessage()).append('\n');
            if (current instanceof HasLocation located) {
                Location location = located.getLocation();
                if (location != null) {
                    var fileUri = location.getFileUri();
                    if (fileUri != null) {
                        String path = fileUri.getPath();
                        if (path != null) {
                            messages.append(path.substring(path.lastIndexOf('/') + 1)).append(':')
                                    .append(location.getPosition().line()).append(':')
                                    .append(location.getPosition().column()).append('\n');
                        }
                    }
                }
            }
        }
        return messages.toString();
    }

    private static List<String> fieldNames(KeYEnvironment<?> env, TypeDeclaration declaration) {
        List<String> fields = new ArrayList<>();
        for (Field field : env.getJavaInfo().getAllFields(declaration)) {
            fields.add(Objects.requireNonNull(field.getName(), "field name"));
        }
        return fields;
    }

    /**
     * The modifiers of the field x of the record pk.R, as KeY's program model has them.
     */
    private static List<String> recordFieldModifiers(String folder) throws Exception {
        List<String> modifiers = new ArrayList<>();
        try (KeYEnvironment<?> env = KeYEnvironment.load(problem(folder), null, null, null)) {
            TypeDeclaration record = (TypeDeclaration) Objects.requireNonNull(
                Objects.requireNonNull(env.getJavaInfo().getKeYJavaType("pk.R"), "type pk.R")
                        .getJavaType(),
                "Java type of pk.R");
            for (MemberDeclaration member : record.getMembers()) {
                if (member instanceof FieldDeclaration field
                        && field.getFieldSpecifications().head().getProgramName().equals("x")) {
                    for (Modifier modifier : field.getModifiers()) {
                        modifiers.add(modifier.getText());
                    }
                }
            }
        }
        return modifiers;
    }

    private static List<String> contractTexts(KeYEnvironment<?> env, String methodName) {
        List<String> contracts = new ArrayList<>();
        for (Contract contract : env.getSpecificationRepository().getAllContracts()) {
            if (contract.getName().contains(methodName)) {
                contracts.add(contract.getPlainText(env.getServices()));
            }
        }
        return contracts;
    }
}
