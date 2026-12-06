/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.transformations.pipeline;

import java.util.Collections;
import java.util.List;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.nparser.NamespaceBuilder;
import de.uka.ilkd.key.proof.init.JavaProfile;
import de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLClassInv;
import de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLSpecCase;

import com.github.javaparser.ParseResult;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.body.EnumDeclaration;
import com.github.javaparser.ast.body.MethodDeclaration;
import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;

import static org.assertj.core.api.Assertions.assertThat;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Regression tests for JML specifications in enum bodies (issue #4072). JMLtk used to parse a
 * JML comment in an enum body as a modifier of the following declaration, which made KeY's
 * {@link JMLTransformer} understand it as a modifier list instead of a specification.
 */
class JmlEnumTransformerTest {
    private static Services services;

    @BeforeAll
    static void initServices() {
        services = new Services(JavaProfile.getDefaultProfile());
        var namespaces = services.getNamespaces();
        new NamespaceBuilder(namespaces).addSort("boolean").addSort("int").addSort("Seq")
                .addSort("LocSet").addSort("double").addSort("float");
        var javaService = services.activateJava(null, Collections.emptyList(), null);
        javaService.parseSpecialClasses();
    }

    private static CompilationUnit parseAndTransform(String source) {
        ParseResult<CompilationUnit> result =
            services.getJavaService().getProgramFactory().createJavaParser().parse(source);
        result.getProblems().forEach(System.out::println);
        assertTrue(result.isSuccessful(), () -> "Could not parse: " + result.getProblems());
        CompilationUnit cu = result.getResult().orElseThrow();
        var pipelineServices = new TransformationPipelineServices(
            services.getJavaService().getProgramFactory(),
            new TransformationPipelineServices.TransformerCache(List.of(cu)));
        new JMLTransformer(pipelineServices).apply(cu);
        return cu;
    }

    @Test
    void methodContractInEnumBody() {
        var cu = parseAndTransform("""
                public enum Color {
                    RED, GREEN;

                    /*@ normal_behavior
                      @ ensures \\result == 1;
                      @*/
                    public int one() { return 1; }
                }
                """);
        var type = (EnumDeclaration) cu.getType(0);
        MethodDeclaration method = type.getMethodsByName("one").getFirst();
        assertThat(TransformationPipelineServices.getSpec(method))
                .hasAtLeastOneElementOfType(TextualJMLSpecCase.class);
    }

    @Test
    void classInvariantBeforeEnumConstants() {
        var cu = parseAndTransform("""
                public enum Color {
                    //@ public invariant true;
                    RED, GREEN;
                }
                """);
        var type = (EnumDeclaration) cu.getType(0);
        assertThat(TransformationPipelineServices.getClassSpec(type))
                .hasAtLeastOneElementOfType(TextualJMLClassInv.class);
    }

    @Test
    void classInvariantBeforeEnumMethod() {
        var cu = parseAndTransform("""
                public enum Color {
                    RED, GREEN;

                    //@ public invariant true;
                    public int one() { return 1; }
                }
                """);
        var type = (EnumDeclaration) cu.getType(0);
        assertThat(TransformationPipelineServices.getClassSpec(type))
                .hasAtLeastOneElementOfType(TextualJMLClassInv.class);
        MethodDeclaration method = type.getMethodsByName("one").getFirst();
        assertThat(TransformationPipelineServices.getSpec(method)).isEmpty();
    }
}
