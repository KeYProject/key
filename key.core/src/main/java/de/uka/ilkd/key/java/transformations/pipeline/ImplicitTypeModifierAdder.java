/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.transformations.pipeline;

import com.github.javaparser.ast.AccessSpecifier;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.body.AnnotationDeclaration;
import com.github.javaparser.ast.body.ClassOrInterfaceDeclaration;
import com.github.javaparser.ast.body.EnumDeclaration;
import com.github.javaparser.ast.body.RecordDeclaration;
import com.github.javaparser.ast.body.TypeDeclaration;
import org.jspecify.annotations.NonNull;
import org.jspecify.annotations.NullMarked;

import static com.github.javaparser.ast.Modifier.DefaultKeyword.PUBLIC;
import static com.github.javaparser.ast.Modifier.DefaultKeyword.STATIC;

/// Adds the modifiers `public` and `static` to every type that has them implicitly. The types
/// declared directly in an interface or an annotation interface are implicitly public and static
/// (JLS 9.5). Nested enums (JLS 8.9) and nested and local records (JLS 8.10) are implicitly
/// static. [ImplicitFieldAdder] adds the field for the enclosing instance only to nested classes
/// without the modifier `static`. The default constructor of a class and the canonical
/// constructor of a record have the access modifier of their type (JLS 8.8.9, 8.10.4).
///
/// The step runs before [EnumClassBuilder] and [RecordClassBuilder]. Both copy the modifiers of
/// the enum or record to the class they create.
@NullMarked
public class ImplicitTypeModifierAdder extends JavaTransformerAbstract {
    public ImplicitTypeModifierAdder(@NonNull TransformationPipelineServices services) {
        super(services);
    }

    @Override
    public void apply(CompilationUnit cu) {
        for (TypeDeclaration<?> type : cu.findAll(TypeDeclaration.class)) {
            final boolean memberOfInterface =
                type.getParentNode().filter(this::isInterface).isPresent();
            if (memberOfInterface && type.getAccessSpecifier() == AccessSpecifier.NONE) {
                type.addModifier(PUBLIC);
            }
            if (!type.hasModifier(STATIC)
                    && (memberOfInterface || isImplicitlyStaticInClass(type))) {
                type.addModifier(STATIC);
            }
        }
    }

    /// Returns whether a type that is no member of an interface is implicitly static.
    private boolean isImplicitlyStaticInClass(TypeDeclaration<?> type) {
        return type instanceof EnumDeclaration && type.isNestedType()
                || type instanceof RecordDeclaration record
                        && (record.isNestedType() || record.isLocalRecordDeclaration());
    }

    private boolean isInterface(Node node) {
        return node instanceof ClassOrInterfaceDeclaration declaration && declaration.isInterface()
                || node instanceof AnnotationDeclaration;
    }
}
