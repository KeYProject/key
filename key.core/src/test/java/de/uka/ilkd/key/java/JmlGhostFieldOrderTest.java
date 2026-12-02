/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java;

import java.nio.file.Path;
import java.util.List;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.java.ast.declaration.TypeDeclaration;

import org.key_project.util.helper.FindResources;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Pins that class-level JML ghost fields keep their source order. JMLtk currently returns the
 * {@code JmlFieldDeclaration} members in reverse source order (jmltk#116); the pipeline restores
 * the order before unwrapping, because field order determines heap-store order in constructor
 * proofs.
 */
class JmlGhostFieldOrderTest {

    @Test
    void ghostFieldsKeepSourceOrder() throws Exception {
        Path keyFile = FindResources.getExampleDirectory()
                .resolve("heap/vstte10_05_Queue/LinkedList_LinkedList1.key");

        KeYEnvironment<?> env = KeYEnvironment.load(keyFile);
        try {
            var javaInfo = env.getJavaInfo();
            var kjt = javaInfo.getTypeByClassName("LinkedList");
            var type = (TypeDeclaration) kjt.getJavaType();
            List<String> fields = javaInfo.getAllFields(type).stream()
                    .map(field -> field.getName().toString()).toList();

            int seq = fields.indexOf("LinkedList::seq");
            int repr = fields.indexOf("LinkedList::repr");
            assertTrue(seq >= 0 && repr >= 0,
                "expected the seq and repr ghost fields in " + fields);
            assertTrue(seq < repr,
                "ghost fields must keep source order (seq before repr), but were " + fields);
        } finally {
            env.dispose();
        }
    }
}
