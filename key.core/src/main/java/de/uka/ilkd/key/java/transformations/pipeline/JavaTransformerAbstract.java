/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.transformations.pipeline;


import java.util.ArrayList;

import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.body.TypeDeclaration;
import com.github.javaparser.ast.jml.doc.JmlDocType;
import org.jspecify.annotations.NullMarked;

/**
 * {@link JavaTransformer} with an internal state towards the current
 * {@link TransformationPipelineServices}
 * and {@link TransformationPipelineServices.TransformerCache}. These fields are set by the
 * constructor, and given by
 * the {@link de.uka.ilkd.key.java.transformations.KeYJavaPipeline}.
 *
 * @author weigl
 * @see de.uka.ilkd.key.java.transformations.KeYJavaPipeline
 */
@NullMarked
public abstract class JavaTransformerAbstract implements JavaTransformer {
    /**
     * Further services and helper function for this pipeline step.
     */
    protected final TransformationPipelineServices services;

    /**
     * a cache object that stores information which is needed by
     * and common to many transformations. it includes the
     * compilation units, the declared classes, and information
     * for local classes.
     */
    protected final TransformationPipelineServices.TransformerCache cache;

    /**
     * creates a transformer for the recoder model
     *
     * @param services the CrossReferenceServiceConfiguration to access
     *        model information
     */
    public JavaTransformerAbstract(TransformationPipelineServices services) {
        this.services = services;
        this.cache = services.getCache();
    }

    /**
     * Transforms a single type declaration. {@link #apply(CompilationUnit)} calls this method
     * for every top-level type and every member type at any nesting depth. Local and anonymous
     * classes are not visited.
     */
    @Override
    public void apply(TypeDeclaration<?> td) {
    }

    @Override
    public void apply(CompilationUnit cu) {
        for (TypeDeclaration<?> type : cu.getTypes()) {
            // a JML comment before a type declaration declares no type
            if (!(type instanceof JmlDocType)) {
                applyWithMemberTypes(type);
            }
        }
    }

    private void applyWithMemberTypes(TypeDeclaration<?> type) {
        apply(type);
        for (var member : new ArrayList<>(type.getMembers())) {
            if (member instanceof TypeDeclaration<?> memberType) {
                applyWithMemberTypes(memberType);
            }
        }
    }

    public static RuntimeException reportError(Node node, String message, Object... args) {
        var path = node.findCompilationUnit().flatMap(CompilationUnit::getStorage)
                .map(it -> it.getPath().toString())
                .orElse("<unknown>");
        var line = node.getRange().map(it -> it.begin.line).orElse(-1);
        var col = node.getRange().map(it -> it.begin.column).orElse(-1);
        var pos = " at " + path + ":" + line + ":" + col;
        return new IllegalStateException(String.format(message + pos, args));
    }
}
