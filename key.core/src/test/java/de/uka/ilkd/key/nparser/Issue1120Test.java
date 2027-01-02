/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.nparser;

import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.List;
import java.util.Objects;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.proof.io.ProblemLoaderException;
import de.uka.ilkd.key.speclang.PositionedString;
import de.uka.ilkd.key.util.ExceptionTools;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.CsvSource;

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
        Path p = Paths.get(Objects.requireNonNull(Issue1120Test.class.getResource("/" + resource),
            "the testcase must be on the classpath").toURI());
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
        // JLS 25, 6.5.6.1: the arguments of `this(...)` belong to the early construction context
        // of the class (8.8.7), so `this(x)` must not read the instance field `x`.
        Path file = testcase("testcase/issues/1120/ctorinvokearg/CtorInvocationArg.java");
        ProblemLoaderException exception = assertThrows(ProblemLoaderException.class,
            () -> KeYEnvironment.load(file, null, null, null));

        assertThat(ExceptionTools.getMessages(exception))
                .anySatisfy(
                    message -> assertThat(message.text).contains("Instance field access 'x'"));
    }

    @Test
    void fieldAssignmentInConstructorInvocationArgumentIsNotYetSupported() throws Exception {
        // JLS 25, 6.5.6.1: `this(x = 1)` assigns a field without initializer, which Java 25
        // allows. KeY reports it as not yet supported.
        Path file = testcase("testcase/issues/1120/ctorinvokeassign/CtorInvocationAssign.java");
        ProblemLoaderException exception = assertThrows(ProblemLoaderException.class,
            () -> KeYEnvironment.load(file, null, null, null));

        assertThat(ExceptionTools.getMessages(exception))
                .anySatisfy(message -> assertThat(message.text)
                        .contains("Assignment to the field 'x'")
                        .contains("not yet supported"));
    }

    @Test
    void instanceMethodCallInConstructorInvocationArgumentIsRejected() throws Exception {
        // JLS 25, 15.12.3: `this(get())` calls an instance method of the class under construction.
        Path file = testcase("testcase/issues/1120/ctorinvokemethod/CtorInvocationMethod.java");
        ProblemLoaderException exception = assertThrows(ProblemLoaderException.class,
            () -> KeYEnvironment.load(file, null, null, null));

        assertThat(ExceptionTools.getMessages(exception))
                .anySatisfy(
                    message -> assertThat(message.text).contains("Instance method call 'get'"));
    }

    @Test
    void instanceFieldInConstructorBodyAndConstantInvocationArgumentIsAccepted() throws Exception {
        // Negative control for the explicit-constructor-invocation rule: an instance field access
        // in a constructor body is fine, and a non-field argument of `this(...)` is fine too.
        Path file = testcase("testcase/issues/1120/ctorbody/CtorBodyAccess.java");
        assertDoesNotThrow(() -> KeYEnvironment.load(file, null, null, null));
    }

    @Test
    void enclosingInstanceInConstructorInvocationArgumentIsAccepted() throws Exception {
        // JLS 25, 6.5.6.1, 15.8.4, 15.12.3, 15.9.2: `this(...)` of an inner class may use the
        // enclosing instance, whose construction is complete.
        Path file = testcase("testcase/issues/1120/ctorinvokeouter/CtorInvocationOuter.java");
        assertDoesNotThrow(() -> KeYEnvironment.load(file, null, null, null));
    }

    @Test
    void enclosingInstanceSuperInConstructorInvocationArgumentIsAccepted() throws Exception {
        // JLS 25, 15.12.1: `T.super.get()` with an enclosing class T calls the method on the
        // enclosing instance, whose construction is complete.
        Path file = testcase(
            "testcase/issues/1120/ctorinvokeoutersuper/CtorInvocationOuterSuper.java");
        assertDoesNotThrow(() -> KeYEnvironment.load(file, null, null, null));
    }

    @ParameterizedTest
    @CsvSource({
        "ctorinvokesuper/CtorInvocationSuper.java, 7",
        "ctorinvokeownsuper/CtorInvocationOwnSuper.java, 7",
        "ctorinvokeinterfacesuper/CtorInvocationInterfaceSuper.java, 9" })
    void superOfObjectUnderConstructionInConstructorInvocationArgumentIsRejected(String resource,
            int line) throws Exception {
        // JLS 25, 15.12.1: `super.get()`, `C.super.get()` in a constructor of C and
        // `I.super.get()` with an interface I call a method on the object under construction.
        Path file = testcase("testcase/issues/1120/" + resource);
        ProblemLoaderException exception = assertThrows(ProblemLoaderException.class,
            () -> KeYEnvironment.load(file, null, null, null));

        assertThat(ExceptionTools.getMessages(exception)).anySatisfy(message -> {
            assertThat(message.text).contains("'super' in an explicit constructor invocation");
            assertThat(message.location.getPosition().line()).isEqualTo(line);
        });
    }

    @Test
    void anonymousClassMembersInConstructorInvocationArgumentAreAccepted() throws Exception {
        // An anonymous class in the arguments of `this(...)` may use its own fields, methods and
        // `this`: it declares no constructor of its own.
        Path file = testcase("testcase/issues/1120/ctorinvokeanon/CtorInvocationAnon.java");
        assertDoesNotThrow(() -> KeYEnvironment.load(file, null, null, null));
    }

    @Test
    void innerClassCreationInStaticMethodIsRejected() throws Exception {
        // JLS 25, 15.9.2: `new Inner()` in a static method has no enclosing instance.
        Path file = testcase("testcase/issues/1120/innercreation/InnerCreation.java");
        ProblemLoaderException exception = assertThrows(ProblemLoaderException.class,
            () -> KeYEnvironment.load(file, null, null, null));

        assertThat(ExceptionTools.getMessages(exception))
                .anySatisfy(message -> assertThat(message.text)
                        .contains("Creation of the inner class 'Inner' from a static context"));
    }

    @Test
    void innerClassCreationInConstructorInvocationArgumentIsRejected() throws Exception {
        // JLS 25, 15.9.2: the enclosing instance of `new Inner()` in `this(...)` is the object
        // under construction.
        Path file = testcase(
            "testcase/issues/1120/ctorinvokeinner/CtorInvocationInnerCreation.java");
        ProblemLoaderException exception = assertThrows(ProblemLoaderException.class,
            () -> KeYEnvironment.load(file, null, null, null));

        assertThat(ExceptionTools.getMessages(exception))
                .anySatisfy(message -> assertThat(message.text).contains(
                    "Creation of the inner class 'Inner' in an explicit constructor invocation"));
    }
}
