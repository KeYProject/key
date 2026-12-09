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

    private static Path testcase(String resource) throws Exception {
        Path p = Paths.get(Issue1120Test.class.getResource("/" + resource).toURI());
        assertThat(Files.exists(p)).as("missing testcase: %s", p).isTrue();
        return p;
    }

    @Test
    void instanceMemberAccessInStaticMethodIsRejected() throws Exception {
        Path file = testcase("testcase/issues/1120/implicitfield/Test2.java");
        ProblemLoaderException exception = assertThrows(ProblemLoaderException.class,
            () -> KeYEnvironment.load(file, null, null, null));

        List<PositionedString> messages = ExceptionTools.getMessages(exception);
        assertThat(messages).anySatisfy(message -> {
            assertThat(message.text).contains("Instance field access 'x'");
            assertThat(message.location.getPosition().line()).isEqualTo(8);
        });
    }

    @Test
    void inheritedInstanceFieldAccessInStaticMethodIsRejected() throws Exception {
        Path file = testcase("testcase/issues/1120/inherited/Inherited.java");
        ProblemLoaderException exception = assertThrows(ProblemLoaderException.class,
            () -> KeYEnvironment.load(file, null, null, null));

        assertThat(ExceptionTools.getMessages(exception))
                .anySatisfy(
                    message -> assertThat(message.text).contains("Instance field access 'x'"));
    }

    @Test
    void explicitThisAccessInStaticMethodIsRejected() throws Exception {
        Path file = testcase("testcase/issues/1120/explicitthis/ExplicitThis.java");
        ProblemLoaderException exception = assertThrows(ProblemLoaderException.class,
            () -> KeYEnvironment.load(file, null, null, null));

        assertThat(ExceptionTools.getMessages(exception))
                .anySatisfy(
                    message -> assertThat(message.text).contains("Instance field access 'x'"));
    }

    @Test
    void instanceMethodCallFromStaticMethodIsRejected() throws Exception {
        Path file = testcase("testcase/issues/1120/instancecall/InstanceCall.java");
        ProblemLoaderException exception = assertThrows(ProblemLoaderException.class,
            () -> KeYEnvironment.load(file, null, null, null));

        assertThat(ExceptionTools.getMessages(exception))
                .anySatisfy(
                    message -> assertThat(message.text).contains("Instance method call 'get'"));
    }

    @Test
    void superFieldAccessInStaticMethodIsRejected() throws Exception {
        Path file = testcase("testcase/issues/1120/superfield/SuperField.java");
        ProblemLoaderException exception = assertThrows(ProblemLoaderException.class,
            () -> KeYEnvironment.load(file, null, null, null));

        assertThat(ExceptionTools.getMessages(exception))
                .anySatisfy(
                    message -> assertThat(message.text).contains("Instance field access 'g'"));
    }

    @Test
    void instanceFieldAccessInStaticInitializerIsRejected() throws Exception {
        Path file = testcase("testcase/issues/1120/staticinit/StaticInit.java");
        ProblemLoaderException exception = assertThrows(ProblemLoaderException.class,
            () -> KeYEnvironment.load(file, null, null, null));

        assertThat(ExceptionTools.getMessages(exception))
                .anySatisfy(
                    message -> assertThat(message.text).contains("Instance field access 'x'"));
    }

    @Test
    void instanceMemberAccessInInstanceMethodIsAccepted() throws Exception {
        Path file = testcase("testcase/issues/1120/valid/Valid.java");
        assertDoesNotThrow(() -> KeYEnvironment.load(file, null, null, null));
    }

    @Test
    void instanceFieldAccessThroughLocalVariableInStaticMethodIsAccepted() throws Exception {
        // #1120 regression: access like `ra.a` where `ra` is a local variable is valid Java
        // even from a static method; only an implicit/explicit `this` receiver is forbidden.
        Path file = testcase("testcase/issues/1120/localreceiver/LocalReceiver.java");
        assertDoesNotThrow(() -> KeYEnvironment.load(file, null, null, null));
    }

    @Test
    void instanceFieldInConstructorInvocationArgumentIsRejected() throws Exception {
        // JLS 8.8.7.1: an explicit constructor invocation introduces a static context, so
        // `this(x)` must not read the instance field `x` (javac: "reference to x may only
        // appear after an explicit constructor invocation").
        Path file = testcase("testcase/issues/1120/ctorinvokearg/CtorInvocationArg.java");
        ProblemLoaderException exception = assertThrows(ProblemLoaderException.class,
            () -> KeYEnvironment.load(file, null, null, null));

        assertThat(ExceptionTools.getMessages(exception))
                .anySatisfy(
                    message -> assertThat(message.text).contains("Instance field access 'x'"));
    }

    @Test
    void instanceFieldInConstructorBodyAndConstantInvocationArgumentIsAccepted() throws Exception {
        // Negative control for the explicit-constructor-invocation rule: an instance field access
        // in a constructor body is fine, and a non-field argument of `this(...)` is fine too.
        Path file = testcase("testcase/issues/1120/ctorbody/CtorBodyAccess.java");
        assertDoesNotThrow(() -> KeYEnvironment.load(file, null, null, null));
    }
}
