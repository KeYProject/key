/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.transformations.pipeline;

import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.body.AnnotationDeclaration;
import com.github.javaparser.ast.body.ClassOrInterfaceDeclaration;
import com.github.javaparser.ast.body.EnumDeclaration;
import com.github.javaparser.ast.body.RecordDeclaration;
import com.github.javaparser.ast.body.TypeDeclaration;
import org.jspecify.annotations.NonNull;

import static com.github.javaparser.ast.Modifier.DefaultKeyword.STATIC;

/// Adds the modifier `static` to every type that is implicitly static. These types are the
/// types declared directly in an interface or an annotation interface (JLS 9.5), nested enums
/// (JLS 8.9), and nested and local records (JLS 8.10). [ImplicitFieldAdder] adds the field for
/// the enclosing instance only to nested classes without the modifier `static`.
///
/// The step runs before [EnumClassBuilder] and [RecordClassBuilder]. Both copy the modifiers of
/// the enum or record to the class they create.
public class ImplicitStaticModifierAdder extends JavaTransformerAbstract {
    public ImplicitStaticModifierAdder(@NonNull TransformationPipelineServices services) {
        super(services);
    }

    @Override
    public void apply(CompilationUnit cu) {
        for (TypeDeclaration<?> type : cu.findAll(TypeDeclaration.class)) {
            if (!type.hasModifier(STATIC) && isImplicitlyStatic(type)) {
                type.addModifier(STATIC);
            }
        }
    }

    private boolean isImplicitlyStatic(TypeDeclaration<?> type) {
        return type.getParentNode().filter(this::isInterface).isPresent()
                || type instanceof EnumDeclaration && type.isNestedType()
                || type instanceof RecordDeclaration record
                        && (record.isNestedType() || record.isLocalRecordDeclaration());
    }

    private boolean isInterface(Node node) {
        return node instanceof ClassOrInterfaceDeclaration declaration && declaration.isInterface()
                || node instanceof AnnotationDeclaration;
    }
}
