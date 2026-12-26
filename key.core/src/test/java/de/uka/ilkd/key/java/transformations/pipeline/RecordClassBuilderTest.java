/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.transformations.pipeline;

import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Objects;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.speclang.Contract;

import com.github.javaparser.JavaParser;
import com.github.javaparser.ParserConfiguration;
import com.github.javaparser.ast.NodeList;
import com.github.javaparser.ast.body.Parameter;
import com.github.javaparser.ast.body.RecordDeclaration;
import com.github.javaparser.ast.expr.AnnotationExpr;
import com.github.javaparser.symbolsolver.JavaSymbolSolver;
import com.github.javaparser.symbolsolver.resolution.typesolvers.ReflectionTypeSolver;
import org.junit.jupiter.api.Test;

import static org.assertj.core.api.Assertions.assertThat;

/**
 * Tests for the {@link RecordClassBuilder} transformer, on records that KeY loads.
 */
class RecordClassBuilderTest {
    @Test
    void writtenCanonicalConstructorHasItsSpecificationOnly() throws Exception {
        Path problem = Path.of(Objects.requireNonNull(
            RecordClassBuilderTest.class
                    .getResource("/testcase/records/canonical-constructor/problem.key"),
            "problem resource").toURI());
        try (KeYEnvironment<?> env = KeYEnvironment.load(problem, null, null, null)) {
            List<String> contracts = new ArrayList<>();
            for (Contract contract : env.getSpecificationRepository().getAllContracts()) {
                if (contract.getName().startsWith("pk.R[pk.R::R(int)]")) {
                    contracts.add(contract.getPlainText(env.getServices()).replaceAll("\\s+", " "));
                }
            }
            // the specification written before the constructor in R.java
            assertThat(contracts).filteredOn(it -> it.contains("post: (self.x = x")).hasSize(1);
            // an explicitly written canonical constructor does not get a generated contract
            assertThat(contracts).filteredOn(it -> it.contains("post: (x = self.x")).isEmpty();
        }
    }

    @Test
    void compactConstructorDeclaresTheCanonicalConstructorWithItsAccessAndJml() throws Exception {
        // JLS 8.10.4.2: the compact constructor declares the canonical constructor of R, public
        // in the record R of package access, with the JML before it
        Path problem = Path.of(Objects.requireNonNull(
            RecordClassBuilderTest.class
                    .getResource("/testcase/records/compact-constructor/problem.key"),
            "problem resource").toURI());
        try (KeYEnvironment<?> env = KeYEnvironment.load(problem, null, null, null)) {
            KeYJavaType record =
                Objects.requireNonNull(env.getJavaInfo().getKeYJavaType("pk.R"), "type pk.R");
            assertThat(env.getJavaInfo().getConstructors(record))
                    .anyMatch(it -> it.getParameterDeclarationCount() == 1 && it.isPublic());
            List<String> constructor = new ArrayList<>();
            List<String> one = new ArrayList<>();
            for (Contract contract : env.getSpecificationRepository().getAllContracts()) {
                String text = contract.getPlainText(env.getServices()).replaceAll("\\s+", " ");
                if (contract.getName().startsWith("pk.R[pk.R::R(int)]")) {
                    constructor.add(text);
                } else if (contract.getName().startsWith("pk.R[pk.R::one()]")) {
                    one.add(text);
                }
            }
            assertThat(constructor).anyMatch(it -> it.contains("pre: x >= 0"));
            assertThat(one).noneMatch(it -> it.contains("x >= 0"));
        }
    }

    @Test
    void implicitMembersOfAComponentHaveItsDeclaredTypeAndItsApplicableAnnotations() {
        // F, M and P apply to fields, methods and parameters; A has no @Target annotation and
        // applies to all declarations (JLS 9.6.4.1)
        ParserConfiguration configuration = new ParserConfiguration()
                .setLanguageLevel(ParserConfiguration.LanguageLevel.RAW)
                .setSymbolResolver(new JavaSymbolSolver(new ReflectionTypeSolver()));
        RecordDeclaration record = new JavaParser(configuration).parse("""
                import java.lang.annotation.ElementType;
                import java.lang.annotation.Target;
                @Target(ElementType.FIELD) @interface F { }
                @Target(ElementType.METHOD) @interface M { }
                @Target(ElementType.PARAMETER) @interface P { }
                @interface A { }
                record R(@F @M @P @A int x, int... xs) { }
                """).getResult().orElseThrow().findFirst(RecordDeclaration.class).orElseThrow();
        Parameter x = record.getParameter(0);
        // JLS 8.10.3, 8.10.4
        assertThat(names(RecordClassBuilder.componentField(x).getAnnotations()))
                .containsExactly("F", "A");
        assertThat(names(RecordClassBuilder.accessor(x).getAnnotations()))
                .containsExactly("M", "A");
        assertThat(names(
            RecordClassBuilder.canonicalConstructor(record).getParameter(0).getAnnotations()))
                .containsExactly("P", "A");
        // JLS 8.10.1: the declared type of a variable arity record component is an array type
        Parameter xs = record.getParameter(1);
        assertThat(RecordClassBuilder.componentField(xs).getVariable(0).getType().asString())
                .isEqualTo("int[]");
        assertThat(RecordClassBuilder.accessor(xs).getType().asString()).isEqualTo("int[]");
    }

    private static List<String> names(NodeList<AnnotationExpr> annotations) {
        return annotations.stream().map(AnnotationExpr::getNameAsString).toList();
    }
}
