/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.init;

import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.java.ast.abstraction.Field;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.declaration.TypeDeclaration;
import de.uka.ilkd.key.java.loader.CompilationUnitMerger;

import ch.qos.logback.classic.Logger;
import ch.qos.logback.classic.spi.ILoggingEvent;
import ch.qos.logback.core.AppenderBase;
import org.junit.jupiter.api.Test;
import org.slf4j.LoggerFactory;

import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Reproducer for issue #779: loading two files that declare the same class used to merge them
 * silently. The first Java file in classpath order now wins and the duplicate is reported.
 */
class Issue779Test {

    @Test
    void duplicateClassDeclarationKeepsFirstJavaFile() throws Exception {
        Path problem = Path.of(
            Issue779Test.class.getResource("/testcase/issues/779/problem.key").toURI());
        List<String> warnings = new ArrayList<>();
        Logger logger = (Logger) LoggerFactory.getLogger(CompilationUnitMerger.class);
        AppenderBase<ILoggingEvent> appender = new AppenderBase<>() {
            @Override
            protected void append(ILoggingEvent event) {
                warnings.add(event.getFormattedMessage());
            }
        };
        appender.setContext(logger.getLoggerContext());
        appender.start();
        logger.addAppender(appender);

        try (KeYEnvironment<?> env = KeYEnvironment.load(problem, null, null, null)) {
            KeYJavaType type = env.getJavaInfo().getKeYJavaType("A");
            assertNotNull(type, "class A must be loaded");
            TypeDeclaration declaration = (TypeDeclaration) type.getJavaType();
            assertNotNull(declaration, "class A must have a Java declaration");

            List<String> fields = new ArrayList<>();
            for (Field field : env.getJavaInfo().getAllFields(declaration)) {
                fields.add(field.getName());
            }
            assertTrue(fields.stream().anyMatch(it -> it.endsWith("::x")),
                "A.java is first, so its field x must be kept, but got fields " + fields
                    + " from " + declaration.getFullName());
            assertFalse(fields.stream().anyMatch(it -> it.endsWith("::y")),
                "the duplicate A2.java must be ignored, but got fields " + fields);
        } finally {
            logger.detachAppender(appender);
        }

        assertTrue(warnings.stream().anyMatch(it -> it.contains("Duplicate class 'A'")
                && it.contains("A.java") && it.contains("A2.java")),
            "the duplicate declaration must be reported, but got: " + warnings);
    }
}
