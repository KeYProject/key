/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.loader;

import java.nio.file.Paths;
import java.util.ArrayList;
import java.util.List;
import java.util.stream.Collectors;

import de.uka.ilkd.key.util.parsing.BuildingExceptions;

import com.github.javaparser.JavaParser;
import com.github.javaparser.ParserConfiguration;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.body.BodyDeclaration;
import com.github.javaparser.ast.body.ConstructorDeclaration;
import com.github.javaparser.ast.body.FieldDeclaration;
import com.github.javaparser.ast.body.MethodDeclaration;
import com.github.javaparser.ast.body.Parameter;
import com.github.javaparser.ast.body.TypeDeclaration;
import com.github.javaparser.ast.expr.NameExpr;
import com.github.javaparser.ast.jml.doc.JmlDocDeclaration;
import com.github.javaparser.ast.jml.doc.JmlDocModifier;
import org.junit.jupiter.api.Test;

import static org.assertj.core.api.Assertions.assertThat;
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;

/**
 * Tests the merge rules of {@link CompilationUnitMerger} on parsed snippets. The snippets are
 * parsed with the same configuration as {@link JavaParserFactory}, in particular with JML
 * processing disabled: every JML comment then is a {@link JmlDocDeclaration} member.
 */
class CompilationUnitMergerTest {

    @Test
    void duplicateJavaDeclarationsAreRejected() {
        List<CompilationUnit> units = List.of(parse("A.java", "class A { int x; }"),
            parse("A2.java", "class A { int y; }"));

        BuildingExceptions exception =
            assertThrows(BuildingExceptions.class, () -> CompilationUnitMerger.merge(units));

        assertThat(exception.getMessage()).contains("Duplicate class 'A'").contains("A.java")
                .contains("A2.java");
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

        assertThat(type.getFields()).hasSize(2);
        assertThat(type.getFields()).extracting(it -> it.getVariable(0).getNameAsString())
                .containsExactly("a", "b");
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
    void javaParameterNamesAreKeptAndSpecificationIsRenamed() {
        TypeDeclaration<?> type = merge("class P { int x; P(int x) { this.x = x; } }", """
                class P {
                    /*@ public normal_behavior
                      @ ensures this.x == v; @*/
                    P(int v);
                }""");

        ConstructorDeclaration constructor = type.getConstructors().getFirst();
        assertEquals("x", constructor.getParameter(0).getNameAsString());
        assertThat(constructor.getBody()).isPresent();
        List<String> referencedNames = constructor.getBody().orElseThrow()
                .findAll(NameExpr.class).stream().map(NameExpr::getNameAsString).toList();
        assertThat(referencedNames).contains("x").doesNotContain("v");
        String docs = String.join("\n", docsBefore(type, constructor));
        assertThat(docs).contains("this.x == x").doesNotContain("this.x == v");
    }

    @Test
    void renamedParameterDoesNotShadowFieldOfJavaBody() {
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
        String body = constructor.getBody().orElseThrow().toString();
        assertThat(body).contains("this.x = a + y;");
        String docs = String.join("\n", docsBefore(type, constructor));
        assertThat(docs).contains("this.x == a").doesNotContain("this.x == y");
    }

    @Test
    void renamedParameterDoesNotClashWithLocalVariableOfJavaBody() {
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
        String docs = String.join("\n", docsBefore(type, constructor));
        assertThat(docs).contains("this.x == a").doesNotContain("this.x == b");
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
        assertThat(docs).contains("requires x >= 0").contains("this.x == x");
        assertThat(docs).doesNotContain(" v ");
    }

    @Test
    void jmlDeclarationWithoutJavaCounterpartIsRejected() {
        BuildingExceptions exception = assertThrows(BuildingExceptions.class,
            () -> merge("class M { public int m(int x) { return x; } }", """
                    class M {
                        /*@ public normal_behavior
                          @ ensures \\result == x; @*/
                        public int m(long x);
                    }"""));
        assertThat(exception.getMessage()).contains("has no matching Java declaration")
                .contains("method 'm(long)'").contains("X.jml");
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
        assertThat(exception.getMessage()).contains("different Java modifiers")
                .contains("STATIC");
    }

    @Test
    void jmlDeclarationWithDifferentJavaAnnotationIsRejected() {
        BuildingExceptions exception = assertThrows(BuildingExceptions.class,
            () -> merge("class S { @Deprecated public int m() { return 1; } }",
                "class S { public int m(); }"));
        assertThat(exception.getMessage()).contains("different Java annotations");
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
        assertThat(exception.getMessage()).contains("more than one JML specification file")
                .contains("X.jml").contains("X1.jml");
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
        units.add(parse("X.java", javaSource));
        for (int i = 0; i < jmlSources.length; i++) {
            units.add(parse("X" + (i == 0 ? "" : i) + ".jml", jmlSources[i]));
        }
        List<CompilationUnit> merged = CompilationUnitMerger.merge(units);
        assertEquals(1, merged.size());
        return merged.getFirst().getType(0);
    }

    private static CompilationUnit parse(String fileName, String source) {
        ParserConfiguration configuration = new ParserConfiguration();
        configuration.setStoreTokens(true);
        configuration.setLanguageLevel(ParserConfiguration.LanguageLevel.RAW);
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
