/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.transformations.pipeline;

import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.body.EnumDeclaration;
import com.github.javaparser.ast.expr.*;
import com.github.javaparser.ast.stmt.SwitchEntry;
import com.github.javaparser.symbolsolver.javaparsermodel.declarations.JavaParserEnumConstantDeclaration;

/// Qualifies bare enum constant references in `switch` case labels with their enum type, e.g.
/// `case A:` becomes `case SimpleEnum.A:`. This has to happen before [EnumClassBuilder] rewrites
/// the enum declaration into a plain class, because afterwards the constant would no longer be in
/// scope at the case label.
///
/// @author mulbrich, drodt
/// @version 2026-03-03
/// @since 2006-11-20
public class EnumClassAccessExplicit extends JavaTransformerAbstract {
    public EnumClassAccessExplicit(TransformationPipelineServices pipelineServices) {
        super(pipelineServices);
    }

    @Override
    public void apply(CompilationUnit cu) {
        cu.walk(NameExpr.class, it -> {
            if (it.getParentNode().isPresent() && it.getParentNode().get() instanceof SwitchEntry
                    && it.resolve() instanceof JavaParserEnumConstantDeclaration ed) {
                it.replace(new FieldAccessExpr(new NameExpr(enumName(ed)), ed.getName()));
            }
        });
    }

    private static String enumName(JavaParserEnumConstantDeclaration constant) {
        return constant.getWrappedNode().getParentNode()
                .filter(EnumDeclaration.class::isInstance)
                .map(node -> ((EnumDeclaration) node).getNameAsString())
                .orElseThrow(() -> new IllegalStateException(
                    "Enum constant " + constant.getName() + " is not declared inside an enum"));
    }
}
