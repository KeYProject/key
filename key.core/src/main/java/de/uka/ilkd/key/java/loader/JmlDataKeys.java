/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.loader;

import java.net.URI;
import java.util.List;

import org.key_project.util.collection.ImmutableList;

import com.github.javaparser.ast.DataKey;

/**
 * Data keys attached by the JML loader and AST preparation to JavaParser nodes.
 */
public final class JmlDataKeys {

    private JmlDataKeys() {
    }

    /**
     * Key for the parameter names that the specification cases of a method or constructor refer
     * to. The merger of a Java file and a `.jml` file stores the names of the `.jml` declaration
     * here. The merged declaration has the parameter names of the Java file.
     */
    public static final DataKey<ImmutableList<String>> KEY_SPEC_PARAMETER_NAMES =
        new DataKey<>() {
        };

    /**
     * Key for the file that a JML comment or a JML modifier was read from, if it differs from
     * the file of its compilation unit. The merger of a Java file and a `.jml` file stores the
     * `.jml` file here for the JML comments and JML modifiers it inserts.
     */
    public static final DataKey<URI> KEY_SOURCE_FILE = new DataKey<>() {
    };

    /**
     * Key for the fields of the `.jml` field declaration before which a JML comment stands, if
     * the Java file declares these fields in another field declaration. The JML modifiers of the
     * comment then do not apply to the Java field declaration.
     */
    public static final DataKey<List<String>> KEY_FIELD_GROUP = new DataKey<>() {
    };
}
