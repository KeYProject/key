/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.transformations.pipeline;

import java.util.LinkedHashMap;
import java.util.Map;

import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.body.EnumDeclaration;
import com.github.javaparser.ast.expr.FieldAccessExpr;
import com.github.javaparser.ast.expr.NameExpr;
import com.github.javaparser.ast.stmt.SwitchEntry;
import com.github.javaparser.symbolsolver.javaparsermodel.declarations.JavaParserEnumConstantDeclaration;
import org.jspecify.annotations.NullMarked;

/// This transformation is made to transform any found [EnumDeclaration] into a corresponding
/// [EnumClassDeclaration].
///
/// @author mulbrich, drodt
/// @since 2006-11-20
/// @version 2026-03-03
@NullMarked
public class EnumClassBuilder extends JavaTransformerAbstract {
    /// a mapping of enums to the newly created class declarations.
    final Map<EnumDeclaration, EnumClassDeclaration> substitutes = new LinkedHashMap<>();

    public EnumClassBuilder(TransformationPipelineServices pipelineServices) {
        super(pipelineServices);
    }

    @Override
    public void apply(CompilationUnit cu) {
        cu.walk(EnumDeclaration.class, it -> {
            substitutes.put(it, new EnumClassDeclaration(it));
        });
        cu.walk(NameExpr.class, it -> {
            if (it.getParentNode().isPresent() && it.getParentNode().get() instanceof SwitchEntry
                    && it.resolve() instanceof JavaParserEnumConstantDeclaration ed) {
                it.replace(
                    new FieldAccessExpr(new NameExpr(ed.getType().toString()), ed.getName()));
            }
        });
        for (var e : substitutes.entrySet()) {
            // the enum class keeps the data and the source position of the enum declaration
            e.getKey().replace(TransformationPipelineServices.withData(e.getKey(), e.getValue()));
        }
    }
}
