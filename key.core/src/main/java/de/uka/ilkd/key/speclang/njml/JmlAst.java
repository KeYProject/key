/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.njml;

import java.net.URI;
import java.nio.file.Path;
import java.util.Optional;

import de.uka.ilkd.key.java.transformations.pipeline.JMLTransformer;
import de.uka.ilkd.key.logic.label.OriginTermLabel;
import de.uka.ilkd.key.logic.label.OriginTermLabelFactory;
import de.uka.ilkd.key.logic.label.TermLabel;

import org.key_project.util.parsing.Location;
import org.key_project.util.parsing.Position;

import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.DataKey;
import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.jml.clauses.JmlClauseKeyword;
import org.jspecify.annotations.Nullable;

/**
 * Wraps a JMLtk AST node together with an optional term label. Replaces the former ANTLR-based
 * {@code LabeledParserRuleContext}; all translation works directly on the JMLtk AST.
 */
public final class JmlAst {

    /** Location override for nodes parsed from an isolated string. */
    public static final DataKey<Location> LOCATION_KEY = new DataKey<>() {
    };

    /**
     * Synthetic nodes that do not originate from a Jmltk source node.
     */
    public enum Synthetic {
        ASSIGNABLE_NOTHING, ASSIGNABLE_FREE_NOTHING
    }

    public final @Nullable Node node;
    public final @Nullable TermLabel second;
    public final @Nullable Synthetic synthetic;

    private JmlAst(@Nullable Node node, @Nullable TermLabel second,
            @Nullable Synthetic synthetic) {
        if (node == null && synthetic == null) {
            throw new IllegalArgumentException("JmlAst requires a node or a synthetic kind");
        }
        this.node = node;
        this.second = second;
        this.synthetic = synthetic;
    }

    public JmlAst(Node node, TermLabel second) {
        this(node, second, null);
    }

    public JmlAst(Node node) {
        this(node, null, null);
    }

    public static JmlAst synthetic(Synthetic synthetic, @Nullable TermLabel label) {
        return new JmlAst(null, label, synthetic);
    }

    public static JmlAst createLabeled(Node node, OriginTermLabel.SpecType specType,
            boolean attachOriginLabel) {
        return attachOriginLabel
                ? new JmlAst(node, constructTermLabel(node, specType))
                : new JmlAst(node);
    }

    private static TermLabel constructTermLabel(Node node, OriginTermLabel.SpecType specType) {
        Location location = getLocation(node);
        URI filename = location.getFileUri();
        int line = location.getPosition().isNegative() ? 0 : location.getPosition().line();
        OriginTermLabel.Origin origin = new OriginTermLabel.FileOrigin(specType, filename, line);
        return new OriginTermLabelFactory().createOriginTermLabel(origin);
    }

    public static Location getLocation(Node node) {
        Location explicit = node.containsData(LOCATION_KEY) ? node.getData(LOCATION_KEY) : null;
        if (explicit != null) {
            return explicit;
        }
        Position position = node.getRange()
                .map(r -> Position.newOneBased(r.begin.line, r.begin.column))
                .orElse(Position.UNDEFINED);
        return new Location(getFileUri(node), position);
    }

    public static URI getFileUri(Node node) {
        // JML that was merged from a .jml file into its Java compilation unit
        for (Node it = node; it != null; it = it.getParentNode().orElse(null)) {
            if (it.containsData(JMLTransformer.KEY_SOURCE_FILE)) {
                return it.getData(JMLTransformer.KEY_SOURCE_FILE);
            }
        }
        return node.findCompilationUnit()
                .flatMap(CompilationUnit::getStorage)
                .map(CompilationUnit.Storage::getPath)
                .map(Path::toUri)
                .orElse(null);
    }

    /**
     * Returns the source location of the wrapped node.
     */
    public Location getLocation() {
        if (node == null) {
            return new Location(null, Position.UNDEFINED);
        }
        return getLocation(node);
    }

    public @Nullable Node node() {
        return node;
    }

    public Optional<Node> nodeOptional() {
        return Optional.ofNullable(node);
    }

    public @Nullable JmlClauseKeyword clauseKind() {
        if (node instanceof com.github.javaparser.ast.jml.clauses.JmlClause clause
                && clause.getKind() != null) {
            return clause.getKind().getValue();
        }
        return null;
    }

    @Override
    public String toString() {
        return node != null ? node.toString() : String.valueOf(synthetic);
    }
}
