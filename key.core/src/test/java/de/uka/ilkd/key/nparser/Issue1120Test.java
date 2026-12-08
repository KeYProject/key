/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.nparser;

import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.List;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.proof.io.ProblemLoaderException;
import de.uka.ilkd.key.speclang.PositionedString;
import de.uka.ilkd.key.util.ExceptionTools;

import org.junit.jupiter.api.Test;

import static org.assertj.core.api.Assertions.assertThat;
import static org.junit.jupiter.api.Assertions.assertDoesNotThrow;
import static org.junit.jupiter.api.Assertions.assertThrows;

/**
 * Reproducer for issue #1120: an instance member is accessed from a static method. {@code javac}
 * rejects {@code Test2.java}, but KeY used to load it without a diagnostic, silently rewrite the
 * access to {@code this.x} and then fail while proving with a {@code NullPointerException} in
 * {@code TypeConverter} (there is no {@code this} in a static method).
 * <p>
 * A static method has no {@code this}, so the input has to be rejected when the problem is loaded,
 * with a diagnostic that points at the offending access.
 */
class Issue1120Test {

    private static Path testcase(String dir) throws Exception {
        Path p = Paths.get(Issue1120Test.class.getResource("/" + dir).toURI());
        assertThat(Files.isDirectory(p)).as("missing testcase directory: %s", p).isTrue();
        return p;
    }

    @Test
    void instanceMemberAccessInStaticMethodIsRejected() throws Exception {
        Path dir = testcase("testcase/issues/1120");
        ProblemLoaderException exception = assertThrows(ProblemLoaderException.class,
            () -> KeYEnvironment.load(dir, null, null, null));

        List<PositionedString> messages = ExceptionTools.getMessages(exception);
        assertThat(messages).anySatisfy(message -> {
            assertThat(message.text).contains("Instance field access 'x'");
            assertThat(message.location.getPosition().line()).isEqualTo(8);
        });
    }

    @Test
    void instanceMemberAccessInInstanceMethodIsAccepted() throws Exception {
        Path dir = testcase("testcase/issues/1120/valid");
        assertDoesNotThrow(() -> KeYEnvironment.load(dir, null, null, null));
    }
}
