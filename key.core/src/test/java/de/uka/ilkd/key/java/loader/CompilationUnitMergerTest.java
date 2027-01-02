/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.loader;

import java.nio.file.Paths;
import java.util.ArrayList;
import java.util.List;
import java.util.Objects;
import java.util.stream.Collectors;

import de.uka.ilkd.key.java.transformations.pipeline.JMLTransformer;
import de.uka.ilkd.key.util.parsing.BuildingExceptions;

import com.github.javaparser.JavaParser;
import com.github.javaparser.ParserConfiguration;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.body.BodyDeclaration;
import com.github.javaparser.ast.body.CallableDeclaration;
import com.github.javaparser.ast.body.ConstructorDeclaration;
import com.github.javaparser.ast.body.FieldDeclaration;
import com.github.javaparser.ast.body.MethodDeclaration;
import com.github.javaparser.ast.body.Parameter;
import com.github.javaparser.ast.body.TypeDeclaration;
import com.github.javaparser.ast.body.VariableDeclarator;
import com.github.javaparser.ast.jml.doc.JmlDocDeclaration;
import com.github.javaparser.ast.jml.doc.JmlDocModifier;
import com.github.javaparser.ast.jml.doc.JmlDocType;
import com.github.javaparser.symbolsolver.JavaSymbolSolver;
import com.github.javaparser.symbolsolver.resolution.typesolvers.CombinedTypeSolver;
import com.github.javaparser.symbolsolver.resolution.typesolvers.ReflectionTypeSolver;
import org.junit.jupiter.api.Test;

import static org.assertj.core.api.Assertions.assertThat;
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Tests the merge rules of {@link CompilationUnitMerger} on parsed snippets. The snippets are
 * parsed with the same configuration as {@link JavaParserFactory}, in particular with JML
 * processing disabled: every JML comment then is a {@link JmlDocDeclaration} member.
 */
class CompilationUnitMergerTest {

    @Test
    void duplicateJavaDeclarationsAreRejected() {
        List<CompilationUnit> units = new ArrayList<>();
        ParserConfiguration configuration = configuration(units);
        units.add(parse(configuration, "A.java", "class A { int x; }"));
        units.add(parse(configuration, "A2.java", "class A { int y; }"));

        BuildingExceptions exception =
            assertThrows(BuildingExceptions.class,
                () -> CompilationUnitMerger.merge(units, List.of()));

        assertThat(Objects.requireNonNull(exception.getMessage(), "message"))
                .contains("Duplicate class 'A'").contains("A.java")
                .contains("A2.java");
    }

    @Test
    void jmlDocumentsBeforeTypesAreNoTypeDeclarations() {
        List<CompilationUnit> units = new ArrayList<>();
        ParserConfiguration configuration = configuration(units);
        units.add(parse(configuration, "A.java", "/*@ pure @*/ class A { }"));
        units.add(parse(configuration, "B.java", "/*@ pure @*/ class B { }"));

        assertEquals(units, CompilationUnitMerger.merge(units, List.of()));
    }

    @Test
    void typesOfAJmlFileWithoutJavaTypesAreUsedAsDeclared() {
        List<CompilationUnit> units = new ArrayList<>();
        ParserConfiguration configuration = configuration(units);
        units.add(parse(configuration, "A.java", "class A { }"));
        units.add(parse(configuration, "B.jml", "class B { int m(); }"));

        assertEquals(units, CompilationUnitMerger.merge(units, List.of()));
    }

    @Test
    void otherTypeInAJmlFileOfAJavaTypeIsRejected() {
        BuildingExceptions exception = assertThrows(BuildingExceptions.class,
            () -> merge("class X { }", "class X { } class Extra { }"));
        assertThat(Objects.requireNonNull(exception.getMessage(), "message"))
                .contains("Type 'Extra'")
                .contains("has no Java declaration");
    }

    @Test
    void jmlFileOfATypeOfAnotherSourceIsRejected() {
        List<CompilationUnit> classPath = new ArrayList<>();
        ParserConfiguration configuration = configuration(classPath);
        classPath.add(parse(configuration, "lib/A.java", "class A { int get() { return 1; } }"));
        List<CompilationUnit> source =
            List.of(parse(configuration, "src/A.jml", "class A { int get() { return 2; } }"));

        BuildingExceptions exception = assertThrows(BuildingExceptions.class,
            () -> CompilationUnitMerger.merge(source, classPath));

        assertThat(Objects.requireNonNull(exception.getMessage(), "message"))
                .contains(
                    Paths.get("src", "A.jml") + "' specifies type 'A', which is declared in '")
                .contains(Paths.get("lib", "A.java") + "'");
    }

    @Test
    void javaTypeSpecifiedByAJmlFileOfAnotherSourceIsRejected() {
        List<CompilationUnit> classPath = new ArrayList<>();
        ParserConfiguration configuration = configuration(classPath);
        classPath.add(parse(configuration, "specs/A.jml", "class A { int get(); }"));
        List<CompilationUnit> source =
            List.of(parse(configuration, "src/A.java", "class A { int get() { return 1; } }"));

        BuildingExceptions exception = assertThrows(BuildingExceptions.class,
            () -> CompilationUnitMerger.merge(source, classPath));

        assertThat(Objects.requireNonNull(exception.getMessage(), "message"))
                .contains(
                    Paths.get("specs", "A.jml") + "' specifies type 'A', which is declared in '")
                .contains(Paths.get("src", "A.java") + "'");
    }

    @Test
    void jmlFileOfAnotherNameSupersedesOnlyTheJmlOfItsType() {
        List<CompilationUnit> units = new ArrayList<>();
        ParserConfiguration configuration = configuration(units);
        units.add(parse(configuration, "U.java", """
                /*@ pure @*/ public class U {
                    /*@ ensures true; @*/
                    public int u() { return 1; }
                }
                /*@ pure @*/ class H {
                    /*@ ensures true; @*/
                    int h() { return 5; }
                }"""));
        units.add(parse(configuration, "H.jml", "class H { int h(); }"));

        CompilationUnit javaUnit = CompilationUnitMerger.merge(units, List.of()).getFirst();

        TypeDeclaration<?> u = javaUnit.getType(1);
        TypeDeclaration<?> h = javaUnit.getType(2);
        assertThat(javaUnit.getType(0)).isInstanceOf(JmlDocType.class);
        assertThat(docsBefore(u, u.getMember(1))).hasSize(1);
        assertThat(h.getNameAsString()).isEqualTo("H");
        assertThat(h.getMembers()).noneMatch(it -> it instanceof JmlDocDeclaration);
    }

    @Test
    void jmlFileWithoutThePublicTypeOfItsJavaFileIsRejected() {
        List<CompilationUnit> units = new ArrayList<>();
        ParserConfiguration configuration = configuration(units);
        units.add(
            parse(configuration, "U.java", "public class U { } class H { int h() { return 5; } }"));
        units.add(parse(configuration, "U.jml", "class H { int h(); }"));

        BuildingExceptions exception = assertThrows(BuildingExceptions.class,
            () -> CompilationUnitMerger.merge(units, List.of()));

        assertThat(Objects.requireNonNull(exception.getMessage(), "message"))
                .contains("does not declare the public type 'U'");
    }

    @Test
    void jmlModifiersInsideADeclarationAreKept() {
        TypeDeclaration<?> type = merge("class F { private final Object o = new Object(); }",
            "class F { private final /*@ nullable @*/ Object o; }");

        assertEquals(1, type.getMembers().size());
        FieldDeclaration field = (FieldDeclaration) type.getMember(0);
        assertThat(jmlModifierText(field)).contains("nullable");
        assertThat(field.getModifiers()).anyMatch(it -> it.toString().trim().equals("final"));
        assertThat(field.getVariable(0).getInitializer()).isPresent();
    }

    @Test
    void jmlMethodIsPairedWithTheVarargsOverload() {
        TypeDeclaration<?> type = merge("""
                class V {
                    int m(int x) { return 1; }
                    int m(int... xs) { return 2; }
                }""", """
                class V {
                    /*@ public normal_behavior
                      @ ensures \\result == 2; @*/
                    int m(int... xs);
                }""");

        assertThat(type.getMethods()).hasSize(2);
        MethodDeclaration varArgs =
            type.getMethods().stream().filter(CompilationUnitMergerTest::isVarArgs)
                    .findFirst().orElseThrow();
        assertThat(varArgs.getBody()).isPresent();
        assertThat(varArgs.getBody().orElseThrow().toString()).contains("return 2");

        MethodDeclaration plain = type.getMethods().stream()
                .filter(it -> !isVarArgs(it)).findFirst().orElseThrow();
        assertThat(docsBefore(type, plain)).isEmpty();
        assertThat(docsBefore(type, varArgs)).anyMatch(it -> it.contains("result == 2"));
    }

    @Test
    void jmlMethodIsPairedWithArrayParameterOfVarargsMethod() {
        TypeDeclaration<?> type = merge("class W { int m(int... xs) { return 0; } }",
            "class W { int m(int[] xs); }");

        assertThat(type.getMethods()).hasSize(1);
        assertThat(type.getMethods().getFirst().getBody()).isPresent();
    }

    @Test
    void jmlMethodIsPairedWithQualifiedParameterType() {
        TypeDeclaration<?> type = merge("class T { int m(String s) { return 0; } }", """
                class T {
                    /*@ public normal_behavior
                      @ ensures \\result == 0; @*/
                    int m(java.lang.String s);
                }""");

        assertThat(type.getMethods()).hasSize(1);
        MethodDeclaration method = type.getMethods().getFirst();
        assertThat(method.getBody()).isPresent();
        assertThat(docsBefore(type, method)).anyMatch(it -> it.contains("result == 0"));
    }

    @Test
    void multiDeclaratorFieldIsNotDuplicated() {
        TypeDeclaration<?> type = merge("class G { int a, b; }", """
                class G {
                    /*@ public invariant a > 0; @*/
                    int a;
                    int b;
                }""");

        // the invariant is a class-level specification; the Java field declaration stays whole
        assertThat(type.getFields()).hasSize(1);
        assertThat(type.getFields().getFirst().getVariables())
                .extracting(VariableDeclarator::getNameAsString).containsExactly("a", "b");
    }

    @Test
    void specificationsOfNestedClassesAreMerged() {
        TypeDeclaration<?> type = merge("""
                class N {
                    static class In {
                        int a;
                        int f() { return a; }
                    }
                }""", """
                class N {
                    static class In {
                        /*@ public normal_behavior
                          @ ensures \\result == 7; @*/
                        int f();
                    }
                }""");

        TypeDeclaration<?> nested = (TypeDeclaration<?>) type.getMembers().stream()
                .filter(it -> it instanceof TypeDeclaration<?>).findFirst().orElseThrow();
        assertThat(nested.getMethods()).hasSize(1);
        MethodDeclaration method = nested.getMethods().getFirst();
        assertThat(method.getBody()).isPresent();
        assertThat(docsBefore(nested, method)).anyMatch(it -> it.contains("result == 7"));
        assertThat(nested.getFieldByName("a")).isPresent();
    }

    @Test
    void javaInvariantIsIgnoredWhenJmlFileExistsBeforeTheField() {
        assertOnlyOverlayInvariantIsKept("class I { //@ public invariant x > 0;\n int x; }",
            "class I { /*@ public invariant x < 10; @*/ int x; }");
    }

    @Test
    void javaInvariantIsIgnoredWhenJmlFileExistsAfterTheField() {
        assertOnlyOverlayInvariantIsKept("class I { //@ public invariant x > 0;\n int x; }",
            "class I { int x; /*@ public invariant x < 10; @*/ }");
    }

    @Test
    void javaContractIsReplacedByJmlContract() {
        TypeDeclaration<?> type = merge("""
                class C {
                    /*@ public normal_behavior
                      @ ensures \\result == 1; @*/
                    int get() { return 1; }
                }""", """
                class C {
                    /*@ public normal_behavior
                      @ ensures \\result == 2; @*/
                    int get();
                }""");
        MethodDeclaration method = type.getMethods().getFirst();
        String docs = String.join("\n", docsBefore(type, method));
        assertThat(docs).contains("\\result == 2").doesNotContain("\\result == 1");
    }

    @Test
    void javaJmlModifiersAreDroppedWhenJmlFileExists() {
        TypeDeclaration<?> type = merge("class J { /*@ nullable @*/ Object o; }",
            "class J { Object o; }");
        FieldDeclaration field = (FieldDeclaration) type.getMember(0);
        assertThat(jmlModifierText(field)).isEmpty();
    }

    @Test
    void pureJmlInJavaFileIsNotDuplicated() {
        TypeDeclaration<?> type = merge("""
                class U {
                    /*@ pure @*/ public int get() { return 0; }
                }""", """
                class U {
                    /*@ pure @*/ public int get();
                }""");
        String members = type.getMembers().toString();
        assertThat(members.split("\\bpure\\b", -1).length - 1).isEqualTo(1);
    }

    @Test
    void javaParameterNamesAreKeptAndJmlParameterNamesAreStored() {
        TypeDeclaration<?> type = merge("class P { int x; P(int x) { this.x = x; } }", """
                class P {
                    /*@ public normal_behavior
                      @ ensures this.x == v; @*/
                    P(int v);
                }""");

        ConstructorDeclaration constructor = type.getConstructors().getFirst();
        assertEquals("x", constructor.getParameter(0).getNameAsString());
        assertThat(constructor.getBody().orElseThrow().toString()).contains("this.x = x;");
        assertThat(String.join("\n", docsBefore(type, constructor))).contains("this.x == v");
        assertThat(specParameterNames(constructor)).containsExactly("v");
    }

    @Test
    void jmlParameterNameOfAFieldLeavesTheJavaBodyUnchanged() {
        TypeDeclaration<?> type = merge("""
                class R {
                    public int x;
                    public int y = 10;
                    public R(int a) { this.x = a + y; }
                }""", """
                class R {
                    /*@ public normal_behavior
                      @ ensures this.x == y; @*/
                    public R(int y);
                }""");
        ConstructorDeclaration constructor = type.getConstructors().getFirst();
        assertEquals("a", constructor.getParameter(0).getNameAsString());
        assertThat(constructor.getBody().orElseThrow().toString()).contains("this.x = a + y;");
        assertThat(String.join("\n", docsBefore(type, constructor))).contains("this.x == y");
        assertThat(specParameterNames(constructor)).containsExactly("y");
    }

    @Test
    void jmlParameterNameOfALocalVariableLeavesTheJavaBodyUnchanged() {
        TypeDeclaration<?> type = merge("""
                class L {
                    public int x;
                    public L(int a) { int b = 1; this.x = a + b; }
                }""", """
                class L {
                    /*@ public normal_behavior
                      @ ensures this.x == b; @*/
                    public L(int b);
                }""");
        ConstructorDeclaration constructor = type.getConstructors().getFirst();
        assertEquals("a", constructor.getParameter(0).getNameAsString());
        String body = constructor.getBody().orElseThrow().toString();
        assertThat(body).contains("int b = 1;").contains("this.x = a + b;");
        assertThat(String.join("\n", docsBefore(type, constructor))).contains("this.x == b");
        assertThat(specParameterNames(constructor)).containsExactly("b");
    }

    @Test
    void jmlStatementInConstructorBodyKeepsJavaParameterName() {
        TypeDeclaration<?> type = merge("""
                class Q {
                    public int x;
                    public Q(int x) {
                        //@ assert x >= 0;
                        this.x = x;
                    }
                }""", """
                class Q {
                    /*@ public normal_behavior
                      @ requires v >= 0;
                      @ ensures this.x == v; @*/
                    public Q(int v);
                }""");
        ConstructorDeclaration constructor = type.getConstructors().getFirst();
        assertEquals("x", constructor.getParameter(0).getNameAsString());
        String body = constructor.getBody().orElseThrow().toString();
        assertThat(body).contains("assert x >= 0").contains("this.x = x;");
        String docs = String.join("\n", docsBefore(type, constructor));
        assertThat(docs).contains("requires v >= 0").contains("this.x == v");
        assertThat(specParameterNames(constructor)).containsExactly("v");
    }

    @Test
    void classInvariantBeforeAMethodIsNotRenamed() {
        TypeDeclaration<?> type = merge("""
                class V {
                    public int y;
                    public int z;
                    public int f(int z) { return z; }
                }""", """
                class V {
                    //@ public invariant y >= 0;
                    /*@ public normal_behavior
                      @ ensures \\result == y; @*/
                    public int f(int y);
                }""");
        MethodDeclaration method = type.getMethodsByName("f").getFirst();
        assertEquals("z", method.getParameter(0).getNameAsString());
        String docs = String.join("\n", docsBefore(type, method));
        assertThat(docs).contains("invariant y >= 0").contains("\\result == y");
        assertThat(specParameterNames(method)).containsExactly("y");
    }

    @Test
    void jmlDeclarationWithoutWrittenJavaDeclarationAddsNoMember() {
        // a .jml declaration without written Java declaration waits for a declaration that the
        // Java type declares implicitly; the JML transformation rejects it if there is none
        TypeDeclaration<?> type = merge("class M { public int m(int x) { return x; } }", """
                class M {
                    /*@ public normal_behavior
                      @ ensures \\result == x; @*/
                    public int m(long x);
                }""");
        assertEquals(List.of("m"),
            type.getMethods().stream().map(MethodDeclaration::getNameAsString).toList());
    }

    @Test
    void jmlFieldWithDifferentTypeIsRejected() {
        BuildingExceptions exception = assertThrows(BuildingExceptions.class,
            () -> merge("class T { public int x; }", "class T { public long x; }"));
        assertThat(Objects.requireNonNull(exception.getMessage(), "message"))
                .contains("Java declares 'public int x', the .jml file declares 'public long x'");
    }

    @Test
    void jmlFieldWithQualifiedTypeIsMerged() {
        TypeDeclaration<?> type = merge("class T { public String s; }",
            "class T { public /*@ nullable @*/ java.lang.String s; }");
        assertThat(type.getFields()).hasSize(1);
        assertThat(jmlModifierText(type.getFields().getFirst())).contains("nullable");
    }

    @Test
    void jmlFieldWithInitializerIsRejected() {
        BuildingExceptions exception = assertThrows(BuildingExceptions.class,
            () -> merge("class F { int x; }", "class F { int x = 5; }"));
        assertThat(Objects.requireNonNull(exception.getMessage(), "message"))
                .contains("field x has an initializer");
    }

    @Test
    void jmlMethodWithBodyIsRejected() {
        BuildingExceptions exception = assertThrows(BuildingExceptions.class,
            () -> merge("class P { int m() { return 1; } }", "class P { int m() { return 2; } }"));
        assertThat(Objects.requireNonNull(exception.getMessage(), "message"))
                .contains("method m() has a body");
    }

    @Test
    void modifiersAreComparedAsWritten() {
        merge("""
                interface I {
                    int C = 1;
                    int m();
                    class N {}
                }""", """
                interface I {
                    int C;
                    int m();
                    class N {}
                }""");
        // JLS 9.4: the method is implicitly public and abstract, but the Java file does not write
        // it
        BuildingExceptions implied = assertThrows(BuildingExceptions.class,
            () -> merge("interface I { int m(); }", "interface I { public abstract int m(); }"));
        assertThat(Objects.requireNonNull(implied.getMessage(), "message")).contains(
            "Java declares 'int m()', the .jml file declares 'public abstract int m()'");
    }

    @Test
    void interfaceMethodWithOtherModifiersIsRejected() {
        BuildingExceptions exception = assertThrows(BuildingExceptions.class,
            () -> merge("interface I { int m(); }", "interface I { static int m(); }"));
        assertThat(Objects.requireNonNull(exception.getMessage(), "message"))
                .contains("Java declares 'int m()', the .jml file declares 'static int m()'");
    }

    @Test
    void jmlDeclarationOfAnotherKindOfTypeIsRejected() {
        BuildingExceptions exception = assertThrows(BuildingExceptions.class,
            () -> merge("class K { }", "interface K { }"));
        assertThat(Objects.requireNonNull(exception.getMessage(), "message")).contains(
            "Java declares 'class K extends java.lang.Object', the .jml file declares 'interface K'");
    }

    @Test
    void supertypesAreComparedAfterResolution() {
        // JLS 8.1.4: without an extends clause, the direct superclass is Object
        merge("class A implements Runnable, Cloneable { }",
            "class A extends java.lang.Object implements Cloneable, java.lang.Runnable { }");
        merge("interface I extends Runnable { }", "interface I extends java.lang.Runnable { }");
    }

    @Test
    void jmlDeclarationWithOtherSupertypesIsRejected() {
        BuildingExceptions superclass = assertThrows(BuildingExceptions.class,
            () -> merge("class A extends Number { }", "class A { }"));
        assertThat(Objects.requireNonNull(superclass.getMessage(), "message")).contains(
            "Java declares 'class A extends java.lang.Number', the .jml file declares 'class A extends java.lang.Object'");
        BuildingExceptions superinterfaces = assertThrows(BuildingExceptions.class,
            () -> merge("interface I extends Runnable { }", "interface I { }"));
        assertThat(Objects.requireNonNull(superinterfaces.getMessage(), "message")).contains(
            "Java declares 'interface I extends java.lang.Runnable', the .jml file declares 'interface I'");
        BuildingExceptions nested = assertThrows(BuildingExceptions.class,
            () -> merge("class O { static class N implements Runnable { } }",
                "class O { static class N { } }"));
        assertThat(Objects.requireNonNull(nested.getMessage(), "message")).contains(
            "Java declares 'static class N extends java.lang.Object implements java.lang.Runnable', the .jml file declares 'static class N extends java.lang.Object'");
    }

    @Test
    void permitsClausesAreComparedAsWritten() {
        String subclasses = " final class A extends S { } final class B extends S { }";
        merge("sealed class S permits A, B { }" + subclasses,
            "sealed class S permits B, A { }" + subclasses);
        BuildingExceptions other = assertThrows(BuildingExceptions.class,
            () -> merge("sealed class S permits A, B { }" + subclasses,
                "sealed class S permits A { }" + subclasses));
        assertThat(Objects.requireNonNull(other.getMessage(), "message")).contains(
            "Java declares 'sealed class S extends java.lang.Object permits A, B', the .jml file declares 'sealed class S extends java.lang.Object permits A'");
        // JLS 9.1.4: without a permits clause, the permitted subclasses are those of the
        // compilation unit
        BuildingExceptions omitted = assertThrows(BuildingExceptions.class,
            () -> merge("sealed interface I permits A { } final class A implements I { }",
                "sealed interface I { } final class A implements I { }"));
        assertThat(Objects.requireNonNull(omitted.getMessage(), "message")).contains(
            "Java declares 'sealed interface I permits A', the .jml file declares 'sealed interface I'");
    }

    @Test
    void mergeAddsNoImplicitlyDeclaredMember() {
        // the default constructor and the accessor method are added by the transformation of
        // the type, not by the merge
        assertTrue(merge("public class A { int f; }", "public class A { int f; public A(); }")
                .getConstructors().isEmpty());
        assertTrue(merge("record R(int x) { }", "record R(int x) { public final int x(); }")
                .getMethods().isEmpty());
    }

    @Test
    void jmlFileWithoutTypesIsDropped() {
        List<CompilationUnit> units = new ArrayList<>();
        ParserConfiguration configuration = configuration(units);
        units.add(parse(configuration, "A.java", "class A { }"));
        units.add(parse(configuration, "B.jml", "// no type"));
        units.add(parse(configuration, "package-info.java", "package pk;"));
        assertEquals(List.of(units.get(0), units.get(2)),
            CompilationUnitMerger.merge(units, List.of()));
    }

    @Test
    void enumConstantsOfAJmlFileCorrespondToJavaConstants() {
        merge("enum E { A, B }", "enum E { A, B }");
        BuildingExceptions other = assertThrows(BuildingExceptions.class,
            () -> merge("enum E { A, B }", "enum E { A, C }"));
        assertThat(Objects.requireNonNull(other.getMessage(), "message"))
                .contains("The JML declaration of enum constant C")
                .contains("has no corresponding Java declaration");
        // JLS 8.9.2: a constructor of an enum class without access modifier is private
        merge("enum E { A; E() { } }", "enum E { A; private E(); }");
        // JLS 8.9.1: the arguments of an enum constant implement it
        BuildingExceptions arguments = assertThrows(BuildingExceptions.class,
            () -> merge("enum E { A(1); E(int i) { } }", "enum E { A(1); E(int i); }"));
        assertThat(Objects.requireNonNull(arguments.getMessage(), "message")).contains(
            "The JML declaration of enum constant A has arguments. A .jml file does not implement a Java declaration.");
    }

    @Test
    void memberDeclaredTwiceInAJmlFileIsRejected() {
        BuildingExceptions exception = assertThrows(BuildingExceptions.class,
            () -> merge("class D { int m() { return 1; } }", "class D { int m(); int m(); }"));
        assertThat(Objects.requireNonNull(exception.getMessage(), "message"))
                .contains("X.jml' declares method m() twice.");
        BuildingExceptions field = assertThrows(BuildingExceptions.class,
            () -> merge("class D { int a, b; }", "class D { int b; int a, b; }"));
        assertThat(Objects.requireNonNull(field.getMessage(), "message"))
                .contains("X.jml' declares field b twice.");
    }

    @Test
    void compactConstructorCorrespondsToTheCanonicalConstructor() {
        // JLS 8.10.4.2: a compact constructor declares the canonical constructor R(int)
        merge("record R(int x) { public R { } }", "record R(int x) { public R(int x); }");
        merge("record R(int x) { public R(int x) { this.x = x; } }",
            "record R(int x) { public R { } }");
        BuildingExceptions statements = assertThrows(BuildingExceptions.class,
            () -> merge("record R(int x) { public R { } }",
                "record R(int x) { public R { x = 5; } }"));
        assertThat(Objects.requireNonNull(statements.getMessage(), "message")).contains(
            "The JML declaration of constructor R(int) has statements in its body. A .jml file does not implement a Java declaration.");
    }

    @Test
    void javaFieldDeclarationsStayAsTheJavaFileWritesThem() {
        // JLS 8.3: int a, b; declares the same fields as int a; int b;
        TypeDeclaration<?> type = merge("class F { int a, b; }", "class F { int a; int b; }");
        assertEquals(List.of(2), type.getFields().stream().map(it -> it.getVariables().size())
                .toList());
    }

    @Test
    void jmlModifiersOfFieldsThatTheJavaFileGroupsDifferentlyAreRejected() {
        BuildingExceptions fewer = assertThrows(BuildingExceptions.class,
            () -> merge("class F { private int a, b; }",
                "class F { private /*@ spec_public @*/ int a; private int b; }"));
        assertThat(Objects.requireNonNull(fewer.getMessage(), "message"))
                .contains("The .jml file declares the fields a in one field"
                    + " declaration with JML modifiers, the .java file declares a, b in one field"
                    + " declaration.");
        BuildingExceptions more = assertThrows(BuildingExceptions.class,
            () -> merge("class F { private int a; private int b; }",
                "class F { private /*@ spec_public @*/ int a, b; }"));
        assertThat(Objects.requireNonNull(more.getMessage(), "message")).contains(
            "The .jml file declares the fields a, b in one"
                + " field declaration with JML modifiers, the .java file declares a in one field"
                + " declaration.");
    }

    @Test
    void initializerInAJmlFileIsRejected() {
        BuildingExceptions exception = assertThrows(BuildingExceptions.class,
            () -> merge("class I { static int f; static { f = 1; } }",
                "class I { static int f; static { } }"));
        assertThat(Objects.requireNonNull(exception.getMessage(), "message")).contains(
            "The JML declaration of type I has a static initializer. A JML redeclaration of a Java class has no initializers (JML RM §17.2).");
    }

    @Test
    void memberTypesAreInScopeInTheRecordHeader() {
        // JLS 6.3: the scope of a member of a record class includes the record header
        merge("record R(Box b) { static class Box { } }",
            "record R(Box b) { static class Box { } }");
    }

    @Test
    void jmlDeclarationOfATypeWithOtherJavaModifiersIsRejected() {
        BuildingExceptions exception = assertThrows(BuildingExceptions.class,
            () -> merge("public class P { }", "class P { }"));
        assertThat(Objects.requireNonNull(exception.getMessage(), "message")).contains(
            "Java declares 'public class P extends java.lang.Object', the .jml file declares 'class P extends java.lang.Object'");
    }

    @Test
    void memberTypesThatTheJmlFileOmitsAreInScope() {
        // JLS 6.3: the scope of a member type is the whole body of its class
        merge("""
                class O {
                    static class B { }
                    static class E extends Exception { }
                    interface S { }
                    static class I extends B implements S {
                        int m(B b) throws E { return 1; }
                    }
                }""", """
                class O {
                    static class I extends B implements S {
                        int m(B b) throws E;
                    }
                }""");
    }

    @Test
    void annotationsInShortAndQualifiedFormsAreTheSame() {
        // JLS 9.7.2, 9.7.3: the forms of an annotation; element pairs are named
        merge("""
                class S {
                    @Deprecated
                    @SuppressWarnings("x")
                    int m() { return 1; }
                }""", """
                class S {
                    @java.lang.SuppressWarnings(value = "x")
                    @java.lang.Deprecated()
                    int m();
                }""");
    }

    @Test
    void annotationWithOtherValueIsRejected() {
        BuildingExceptions exception = assertThrows(BuildingExceptions.class,
            () -> merge("class S { @SuppressWarnings(\"x\") int m() { return 1; } }",
                "class S { @SuppressWarnings(\"y\") int m(); }"));
        assertThat(Objects.requireNonNull(exception.getMessage(), "message")).contains(
            "Java declares '@java.lang.SuppressWarnings(value=\"x\") int m()', the .jml file declares '@java.lang.SuppressWarnings(value=\"y\") int m()'");
    }

    @Test
    void annotationsWithTheSameElementValuesAreTheSame() {
        // JLS 9.7.1: a single element value of an array type is the array with this element
        merge("class A { @SuppressWarnings(\"unused\") int get() { return 1; } }",
            "class A { @SuppressWarnings({ \"unused\" }) int get(); }");
        // JLS 9.6.2, 9.7.1: an element with its default value counts as omitted
        merge("class A { @Deprecated int get() { return 1; } }",
            "class A { @Deprecated(forRemoval = false) int get(); }");
    }

    @Test
    void annotationsOfAnEllipsisAreThoseOfTheArrayDimension() {
        // JLS 8.4.1: the type of the variable arity parameter int... is int[]
        String annotation = """
                @java.lang.annotation.Target(java.lang.annotation.ElementType.TYPE_USE)
                @interface R { }
                """;
        merge("class V { " + annotation + " int m(int @R ... xs) { return 1; } }",
            "class V { " + annotation + " int m(int @R [] xs); }");
        BuildingExceptions exception = assertThrows(BuildingExceptions.class,
            () -> merge("class V { " + annotation + " int m(int @R ... xs) { return 1; } }",
                "class V { " + annotation + " int m(int [] xs); }"));
        assertThat(Objects.requireNonNull(exception.getMessage(), "message"))
                .contains(
                    "Java declares 'int m([[[]], [@V.R]] int[])', the .jml file declares 'int m(int[])'");
    }

    @Test
    void jmlDeclarationWithDifferentJavaModifierIsRejected() {
        BuildingExceptions exception = assertThrows(BuildingExceptions.class,
            () -> merge("class S { public int m() { return 1; } }", """
                    class S {
                        /*@ public normal_behavior
                          @ ensures \\result == 1; @*/
                        public static int m();
                    }"""));
        assertThat(Objects.requireNonNull(exception.getMessage(), "message"))
                .contains(
                    "Java declares 'public int m()', the .jml file declares 'public static int m()'");
    }

    @Test
    void jmlDeclarationWithDifferentJavaAnnotationIsRejected() {
        BuildingExceptions exception = assertThrows(BuildingExceptions.class,
            () -> merge("class S { @Deprecated public int m() { return 1; } }",
                "class S { public int m(); }"));
        assertThat(Objects.requireNonNull(exception.getMessage(), "message"))
                .contains(
                    "Java declares '@java.lang.Deprecated public int m()', the .jml file declares 'public int m()'");
    }

    @Test
    void multipleJmlFilesForOneTypeAreRejected() {
        BuildingExceptions exception = assertThrows(BuildingExceptions.class,
            () -> merge("class C { int getC() { return 0; } }", """
                    class C {
                        /*@ public normal_behavior
                          @ ensures \\result == 11; @*/
                        int getC();
                    }""", """
                    class C {
                        /*@ public normal_behavior
                          @ ensures \\result == 22; @*/
                        int getC();
                    }"""));
        assertThat(Objects.requireNonNull(exception.getMessage(), "message"))
                .contains("more than one JML specification file")
                .contains("X.jml").contains("X1.jml");
    }

    private static List<String> specParameterNames(CallableDeclaration<?> callable) {
        return callable.getData(JMLTransformer.KEY_SPEC_PARAMETER_NAMES).toList();
    }

    private static boolean isVarArgs(MethodDeclaration method) {
        return method.getParameters().stream().anyMatch(Parameter::isVarArgs);
    }

    private static void assertOnlyOverlayInvariantIsKept(String javaSource, String jmlSource) {
        TypeDeclaration<?> type = merge(javaSource, jmlSource);
        List<String> docs = type.getMembers().stream()
                .filter(JmlDocDeclaration.class::isInstance)
                .map(it -> ((JmlDocDeclaration) it).getJmlComments().toString()).toList();
        assertThat(String.join("\n", docs)).contains("x < 10").doesNotContain("x > 0");
    }

    private static TypeDeclaration<?> merge(String javaSource, String... jmlSources) {
        List<CompilationUnit> units = new ArrayList<>();
        ParserConfiguration configuration = configuration(units);
        units.add(parse(configuration, "X.java", javaSource));
        for (int i = 0; i < jmlSources.length; i++) {
            units.add(parse(configuration, "X" + (i == 0 ? "" : i) + ".jml", jmlSources[i]));
        }
        List<CompilationUnit> merged = CompilationUnitMerger.merge(units, List.of());
        assertEquals(1, merged.size());
        return merged.getFirst().getType(0);
    }

    /**
     * Returns a parser configuration that resolves types against the given units and the classes
     * of the running Java platform. The merger resolves the types of matched declarations.
     */
    private static ParserConfiguration configuration(List<CompilationUnit> units) {
        ParserConfiguration configuration = new ParserConfiguration();
        configuration.setStoreTokens(true);
        configuration.setLanguageLevel(ParserConfiguration.LanguageLevel.RAW);
        configuration.setSymbolResolver(new JavaSymbolSolver(new CombinedTypeSolver(
            new ReflectionTypeSolver(), new JavaParserFactory.ListTypeSolver(units))));
        return configuration;
    }

    private static CompilationUnit parse(ParserConfiguration configuration, String fileName,
            String source) {
        CompilationUnit unit =
            new JavaParser(configuration).parse(source).getResult().orElseThrow();
        unit.setStorage(Paths.get(fileName));
        return unit;
    }

    /**
     * The JML comments that directly precede the given member.
     */
    private static List<String> docsBefore(TypeDeclaration<?> type, Object member) {
        List<BodyDeclaration<?>> members = type.getMembers();
        int index = members.indexOf(member);
        List<String> docs = new ArrayList<>();
        for (int i = index - 1; i >= 0 && members.get(i) instanceof JmlDocDeclaration doc; i--) {
            docs.addFirst(doc.getJmlComments().toString());
        }
        return docs;
    }

    private static String jmlModifierText(FieldDeclaration field) {
        return field.getModifiers().stream()
                .filter(it -> it.getKeyword() instanceof JmlDocModifier)
                .map(it -> ((JmlDocModifier) it.getKeyword()).getJmlComments().toString())
                .collect(Collectors.joining());
    }
}
