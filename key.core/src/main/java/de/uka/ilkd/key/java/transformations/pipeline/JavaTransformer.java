/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.transformations.pipeline;


import javax.annotation.processing.Generated;

import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.DataKey;
import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.body.TypeDeclaration;
import com.github.javaparser.ast.expr.StringLiteralExpr;
import com.github.javaparser.ast.nodeTypes.NodeWithAnnotations;
import org.jspecify.annotations.NullMarked;

/**
 * A transformation of Java ASTs in an early loading stage.
 * <p>
 * A {@link JavaTransformer} defines a transformation on mutable {@link Node}.
 * As an entry an transformer receives the compilation unit. Traversal of it is left to the
 * implementation of the transformer. The code should be transformed in-place. Creation of new
 * {@link CompilationUnit}
 * is not possible, but the creation of new {@link TypeDeclaration}
 * <p>
 * Implementation should be stateless as instances are reused accross {@link CompilationUnit}s but
 * not across
 * loading requests.
 *
 * @author weigl
 */
@NullMarked
public interface JavaTransformer {
    /// Modifying the given `td` without constraints.
    default void apply(TypeDeclaration<?> td) {
    }

    /// Transform the given {@link CompilationUnit} in place. The default implementation
    /// iterates over all {@link TypeDeclaration}, and calls {@link #apply(TypeDeclaration)}.
    default void apply(CompilationUnit cu) {
        for (TypeDeclaration<?> type : cu.getTypes()) {
            apply(type);
            for (var m : type.getMembers()) {
                if (m instanceof TypeDeclaration<?> ty) {
                    apply(ty);
                }
            }
        }
    }

    static RuntimeException reportError(Node node, String message, Object... args) {
        var path = node.findCompilationUnit().flatMap(CompilationUnit::getStorage)
                .map(it -> it.getPath().toString())
                .orElse("<unknown>");
        var line = node.getRange().map(it -> it.begin.line).orElse(-1);
        var col = node.getRange().map(it -> it.begin.column).orElse(-1);
        var pos = " at " + path + ":" + line + ":" + col;
        return new IllegalStateException(String.format(message + pos, args));
    }

    /**
     * The name of the annotation with which a transformation marks the declarations it generates.
     */
    String GENERATED = Generated.class.getName();

    /**
     * Marks a member that the JLS declares implicitly and that a transformation adds, such as the
     * default constructor (JLS 8.8.9) or the accessor method of a record component (JLS 8.10.3).
     * A {@code .jml} file can specify such a member (JML RM §17.2). It cannot specify a member that
     * KeY adds for its own use, such as {@code $allocate}.
     */
    DataKey<Boolean> IMPLICITLY_DECLARED = new DataKey<>() {
    };

    /**
     * Marks a modifier or an annotation that a transformation adds to a member beyond the
     * declaration of the JLS, such as the annotation {@link #GENERATED} or {@code final} on the
     * accessor method of a record component. A {@code .jml} declaration corresponds to the
     * declaration of the JLS (JML RM §17.2).
     */
    DataKey<Boolean> ADDED_BY_KEY = new DataKey<>() {
    };

    /**
     * Marks a modifier or an annotation that a transformation adds beyond the declaration of the
     * JLS, see {@link #ADDED_BY_KEY}.
     *
     * @param node the modifier or the annotation
     * @return the node
     */
    static <N extends Node> N addedByKey(N node) {
        node.setData(ADDED_BY_KEY, true);
        return node;
    }

    /**
     * Marks a member that the JLS declares implicitly, see {@link #IMPLICITLY_DECLARED}.
     *
     * @param member the member that a transformation adds
     * @return the member
     */
    static <N extends Node> N implicitlyDeclared(N member) {
        member.setData(IMPLICITLY_DECLARED, true);
        return member;
    }

    default void addGenerated(NodeWithAnnotations<?> node) {
        node.addSingleMemberAnnotation(
            GENERATED,
            new StringLiteralExpr(this.getClass().getSimpleName()));
        addedByKey(node.getAnnotations().getLast());
    }
}
