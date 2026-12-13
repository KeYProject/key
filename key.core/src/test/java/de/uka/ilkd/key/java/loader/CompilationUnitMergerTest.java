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
            "class F { public /*@ nullable @*/ Object o; }");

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
    void javaInvariantSurvivesOverlayInvariantBeforeTheField() {
        assertBothInvariantsAreKept("class I { //@ public invariant x > 0;\n int x; }",
            "class I { /*@ public invariant x < 10; @*/ int x; }");
    }

    @Test
    void javaInvariantSurvivesOverlayInvariantAfterTheField() {
        assertBothInvariantsAreKept("class I { //@ public invariant x > 0;\n int x; }",
            "class I { int x; /*@ public invariant x < 10; @*/ }");
    }

    @Test
    void bodyReferencesRenamedConstructorParameter() {
        TypeDeclaration<?> type = merge("class P { int x; P(int x) { this.x = x; } }", """
                class P {
                    /*@ public normal_behavior
                      @ ensures this.x == v; @*/
                    P(int v);
                }""");

        ConstructorDeclaration constructor = type.getConstructors().getFirst();
        assertEquals("v", constructor.getParameter(0).getNameAsString());
        assertThat(constructor.getBody()).isPresent();
        List<String> referencedNames = constructor.getBody().orElseThrow()
                .findAll(NameExpr.class).stream().map(NameExpr::getNameAsString).toList();
        assertThat(referencedNames).contains("v").doesNotContain("x");
    }

    @Test
    void lastJmlFileWinsForAMember() {
        TypeDeclaration<?> type = merge("class C { int getC() { return 0; } }", """
                class C {
                    /*@ public normal_behavior
                      @ ensures \\result == 11; @*/
                    int getC();
                }""", """
                class C {
                    /*@ public normal_behavior
                      @ ensures \\result == 22; @*/
                    int getC();
                }""");

        List<String> docs = type.getMembers().stream()
                .filter(JmlDocDeclaration.class::isInstance)
                .map(it -> ((JmlDocDeclaration) it).getJmlComments().toString()).toList();
        assertThat(docs).hasSize(1);
        assertThat(docs.getFirst()).contains("22").doesNotContain("11");
    }

    private static boolean isVarArgs(MethodDeclaration method) {
        return method.getParameters().stream().anyMatch(Parameter::isVarArgs);
    }

    private static void assertBothInvariantsAreKept(String javaSource, String jmlSource) {
        TypeDeclaration<?> type = merge(javaSource, jmlSource);
        List<String> docs = type.getMembers().stream()
                .filter(JmlDocDeclaration.class::isInstance)
                .map(it -> ((JmlDocDeclaration) it).getJmlComments().toString()).toList();
        assertThat(String.join("\n", docs)).contains("x > 0").contains("x < 10");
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
