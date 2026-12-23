/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.loader;

import java.net.URI;
import java.util.ArrayList;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import java.util.Optional;

import de.uka.ilkd.key.java.transformations.pipeline.JMLTransformer;

import com.github.javaparser.Range;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.Modifier;
import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.body.BodyDeclaration;
import com.github.javaparser.ast.jml.doc.JmlDoc;
import com.github.javaparser.ast.jml.doc.JmlDocContainer;
import com.github.javaparser.ast.jml.doc.JmlDocModifier;
import com.github.javaparser.ast.stmt.BlockStmt;

/**
 * Keeps the file of the JML that {@link CompilationUnitMerger} moved from a {@code .jml} file into
 * a Java compilation unit. The JML comments carry the file under
 * {@link JMLTransformer#KEY_SOURCE_FILE}; the JML AST that is translated from them does not. Its
 * nodes are recognized by their position inside the comments.
 */
public final class JmlFileOrigin {

    private record Origin(Range range, URI file) {
    }

    private final CompilationUnit unit;
    private final List<Origin> origins = new ArrayList<>();

    /** The positions of the Java declarations, which the JML of another file must not move. */
    private final Map<Node, Range> declarations = new IdentityHashMap<>();

    private JmlFileOrigin(CompilationUnit unit) {
        this.unit = unit;
    }

    /**
     * Records the JML comments of a unit that were read from another file.
     *
     * @param unit a compilation unit with unprocessed JML comments
     * @return the recorded comments
     */
    public static JmlFileOrigin of(CompilationUnit unit) {
        var result = new JmlFileOrigin(unit);
        unit.walk(node -> {
            if (node.containsData(JMLTransformer.KEY_SOURCE_FILE)) {
                URI file = node.getData(JMLTransformer.KEY_SOURCE_FILE);
                if (node instanceof JmlDocContainer comment) {
                    comment.getJmlComments().forEach(doc -> result.add(doc, file));
                } else if (node instanceof Modifier modifier
                        && modifier.getKeyword() instanceof JmlDocModifier comment) {
                    comment.getJmlComments().forEach(doc -> result.add(doc, file));
                }
            }
        });
        if (!result.origins.isEmpty()) {
            unit.walk(BodyDeclaration.class, declaration -> declaration.getRange()
                    .ifPresent(range -> result.declarations.put(declaration, (Range) range)));
        }
        return result;
    }

    private void add(JmlDoc doc, URI file) {
        doc.getRange().ifPresent(range -> origins.add(new Origin(range, file)));
    }

    /**
     * The file of the moved JML at a position of the unit.
     *
     * @param range a range in the unit
     * @return the other file, or empty if the range is not inside a moved comment
     */
    public Optional<URI> fileAt(Range range) {
        return origins.stream().filter(origin -> origin.range.contains(range.begin)).findFirst()
                .map(Origin::file);
    }

    /** Stores the files at the JML AST nodes of the processed unit. */
    public void apply() {
        if (origins.isEmpty()) {
            return;
        }
        // the JML processing extends a declaration to the start of its contract
        declarations.forEach(Node::setRange);
        unit.walk(node -> {
            if (isJmlNode(node)) {
                node.getRange().flatMap(this::fileAt).ifPresent(
                    file -> node.setData(JMLTransformer.KEY_SOURCE_FILE, file));
            }
        });
    }

    /**
     * Whether a node is part of the JML AST of a declaration. The JML in method bodies is that of
     * the Java file.
     */
    private static boolean isJmlNode(Node node) {
        boolean jml = node.getClass().getPackageName().contains(".ast.jml")
                && !node.getClass().getPackageName().endsWith(".doc");
        return (jml || node instanceof Modifier) && node.findAncestor(BlockStmt.class).isEmpty();
    }
}
