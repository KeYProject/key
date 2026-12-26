/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.init;

import java.util.ArrayDeque;
import java.util.Deque;
import java.util.Objects;
import java.util.Set;

import de.uka.ilkd.key.java.ast.PositionInfo;
import de.uka.ilkd.key.java.ast.SourceElement;
import de.uka.ilkd.key.java.ast.StatementBlock;
import de.uka.ilkd.key.java.ast.abstraction.ClassType;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.declaration.ClassDeclaration;
import de.uka.ilkd.key.java.ast.expression.Assignment;
import de.uka.ilkd.key.java.ast.expression.BinaryAssignment;
import de.uka.ilkd.key.java.ast.expression.operator.New;
import de.uka.ilkd.key.java.ast.reference.*;
import de.uka.ilkd.key.logic.op.IProgramMethod;
import de.uka.ilkd.key.logic.op.ProgramMethod;
import de.uka.ilkd.key.logic.op.ProgramVariable;

import org.key_project.logic.SyntaxElement;
import org.key_project.util.collection.IdentityHashSet;
import org.key_project.util.parsing.LocatableException;
import org.key_project.util.parsing.Location;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * Validates a constructor to ensure that the executed code does not read final fields before they
 * have been initialized. This is implemented by a rather straightforward static analysis of the
 * code.
 * <p>
 * Currently, the rather rules to be obeyed here are rather strict, but safe:
 * <ul>
 * <li>Called methods must not receive 'this' as an explicit parameter.</li>
 * <li>'this' must not be assigned to any field or variable.</li>
 * <li>'final' fields must not be read.</li>
 * <li>Methods called on 'this' must be effectively final (not overridable).</li>
 * <li>The body of methods called on 'this' must not read any final fields as well.
 * (This applies transitively.)</li>
 * </ul>
 * <p>
 * There is some potential for relaxations should the above rules turn out to be too strict
 * in practice:
 * <ul>
 * <li>Final fields may be read after their initialization (locally and also in called methods).
 * This requires a lot more bookkeeping, though.</li>
 * <li>Effective 'final'-ness can be relaxed: If every constructor of every subclass is subject
 * to this treatment, violations would still be observable by expanding methods, and any
 * illegal reads would be revealed. That would require 'super(...)' calls to be expanded
 * for analysis.</li>
 * </ul>
 * <p>
 * There are no restrictions for secondary constructors (referring to another constructor
 * via 'this(...)').
 * </p>
 *
 * @author Mattias Ulbrich
 * @since 2024-12-10
 */

@NullMarked
class FinalFieldCodeValidator {
    private final InitConfig initConfig;
    private final KeYJavaType enclosingClass;

    /**
     * Methods that have already been validated so far.
     */
    private final Set<IProgramMethod> validatedMethods = new IdentityHashSet<>();

    /**
     * Stack of methods currently being validated. Needed to resolve method references.
     */
    private final Deque<IProgramMethod> methodStack = new ArrayDeque<>();

    private FinalFieldCodeValidator(InitConfig initConfig, KeYJavaType containerType) {
        this.initConfig = initConfig;
        this.enclosingClass = containerType;
    }

    /**
     * Validates the given constructor.
     *
     * The method does not do anything if the constructor is not problematic.
     * If the code is deemed problematic a {@link FinalViolationException} is thrown.
     *
     * @param constructor the constructor to validate
     * @param initConfig the init config to be used during validation
     * @throws FinalViolationException if the code is considered problematic wrt. final fields
     */
    public static void validateFinalFields(ProgramMethod constructor, InitConfig initConfig) {
        var validator = new FinalFieldCodeValidator(initConfig, constructor.getContainerType());
        if (isSecondaryConstructor(constructor)) {
            // secondary constructors are fine!
            return;
        }
        validator.validate(constructor);
    }

    /*
     * Secondary constructors have a 'this(...)' (ThisConstructorReference) as their first
     * statement.
     */
    private static boolean isSecondaryConstructor(IProgramMethod constructor) {
        StatementBlock body = constructor.getBody();
        if (body == null) {
            return false;
        }

        if (body.getStatementCount() == 0) {
            return false;
        }

        var firstStatement = body.getStatementAt(0);
        return firstStatement instanceof ThisConstructorReference;
    }

    /*
     * Recursively validate code and all called methods.
     *
     */
    private void validate(IProgramMethod method) {
        if (validatedMethods.contains(method)) {
            return;
        }

        methodStack.push(method);

        StatementBlock body = method.getBody();
        if (body == null) {
            throw new FinalViolationException("Method " + method.getFullName() + " has no body.");
        }

        validateProgramElement(body);

        var popped = methodStack.pop();
        assert popped == method;
        validatedMethods.add(method);
    }

    /*
     * Recursively validate code and all called methods. Makes case distinctions for different
     * program elements.
     */
    private void validateProgramElement(SyntaxElement element) {
        if (element instanceof MethodReference methodReference) {
            validateMethodReference(methodReference);
        } else if (element instanceof New _new) {
            validateNew(_new);
        } else if (element instanceof Assignment<?> assignment) {
            validateAssignment(assignment);
        } else if (element instanceof FieldReference fieldReference) {
            validateFieldReference(fieldReference);
        } else {
            validateChildren(element);
        }
        // Case: "string" + this .... not allowed!
        // Case: Model method calls are as problematic as the rest ...

    }

    /*
     * Recursively validate all children of the given element.
     */
    private void validateChildren(SyntaxElement element) {
        for (int i = 0; i < element.getChildCount(); i++) {
            validateProgramElement(element.getChild(i));
        }
    }

    /**
     * Constructor calls must not leak 'this' to the called constructor.
     * <p>
     * The type reference of a {@code new} expression always carries a KeY Java type; the
     * dereference of the (nullable) KeY Java type is suppressed with a scoped key.
     */
    @SuppressWarnings({ "NullAway", "dereference.of.nullable" })
    private void validateNew(New _new) {

        if (passesThisAsEnclosingInstance(_new)) {
            throw new FinalViolationException(
                "Constructor call to non-static inner class "
                    + _new.getTypeReference().getKeYJavaType().getFullName() +
                    " leaks 'this' to the constructor",
                _new);
        }

        var hasThisArgument =
            _new.getArguments().stream().anyMatch(this::isObjectUnderConstruction);

        if (hasThisArgument) {
            throw new FinalViolationException(
                "Method call " + _new + " leaks 'this' to called method.", _new);
        }

        validateChildren(_new);
    }

    /**
     * Method calls must not leak 'this' to the called method (other than as receiver). Method
     * calls on 'this' must be effectively final and are recursively validated.
     * <p>
     * The enclosing class of an effectively-final 'this' receiver always carries a Java type; the
     * dereference of the (nullable) Java type is suppressed with a scoped key.
     */
    @SuppressWarnings({ "NullAway", "dereference.of.nullable" })
    private void validateMethodReference(MethodReference methodReference) {
        var calledOnThis = isCalledOnObjectUnderConstruction(methodReference);
        var hasThisArgument =
            methodReference.getArguments().stream().anyMatch(this::isObjectUnderConstruction);

        if (hasThisArgument) {
            throw new FinalViolationException(
                "Method call to " + methodReference.getName() + " leaks 'this' to called method.",
                methodReference);
        }

        if (calledOnThis) {
            IProgramMethod method = findMethod(methodReference);
            assert !method.isConstructor()
                    : "Constructor calls should have been handled by the New handler above.";
            if (method.isStatic() || method.isConstructor()) {
                // local static methods are acutally fine ...
                // constructor calls are also fine
                // TODO (well ... what about inner classes? Aren't they evil?)
                return;
            }
            if (!method.isFinal() && !method.isPrivate()
                    && !((ClassType) enclosingClass.getJavaType()).isFinal()) {
                throw new FinalViolationException(
                    "Method to " + method.getFullName() +
                        " called on 'this' that is not effectively final.",
                    methodReference);
            }
            validate(method);
        }

        validateChildren(methodReference);
    }

    private IProgramMethod findMethod(MethodReference methodReference) {
        ExecutionContext ec = executionContext(methodReference);
        IProgramMethod method = methodReference.method(initConfig.getServices(),
            methodReference.determineStaticPrefixType(initConfig.getServices(), ec), ec);
        if (method == null) {
            throw new IllegalStateException("Cannot resolve method reference " + methodReference);
        }
        return method;
    }

    /**
     * Returns the execution context of a method call in the checked method. Its class is the
     * class that declares the checked method.
     */
    private ExecutionContext executionContext(MethodReference methodReference) {
        return new ExecutionContext(new TypeRef(currentClass()), methodStack.peek(),
            methodReference.getReferencePrefix());
    }

    /**
     * Returns the class that declares the method whose body is checked. In this body
     * {@code this} is the object under construction.
     */
    // legacy AST node may be uninitialised; null means absent
    @SuppressWarnings({ "NullAway", "return.type.incompatible" })
    private KeYJavaType currentClass() {
        return Objects.requireNonNull(methodStack.peek(), "no method on the stack")
                .getContainerType();
    }

    /**
     * Returns whether an expression is a {@code this} that denotes the object under
     * construction. A qualified this {@code T.this} denotes it only if {@code T} is the checked
     * class. For an enclosing class {@code T} it denotes an enclosing instance, which is another
     * object.
     */
    private boolean isObjectUnderConstruction(SyntaxElement element) {
        return element instanceof ThisReference reference
                && (!(reference.getReferencePrefix() instanceof TypeReference qualifier)
                        || java.util.Objects.requireNonNull(qualifier.getKeYJavaType())
                                .equals(currentClass()));
    }

    /**
     * Returns whether the receiver of a method call is the object under construction. A call
     * without prefix has this receiver if the checked class has the method as a member. If only
     * an enclosing class has it, the receiver is an enclosing instance (JLS 15.12.1).
     */
    private boolean isCalledOnObjectUnderConstruction(MethodReference call) {
        final ReferencePrefix prefix = call.getReferencePrefix();
        if (prefix != null) {
            return isObjectUnderConstruction(prefix);
        }
        return call.determineStaticPrefixType(initConfig.getServices(), executionContext(call))
                .equals(currentClass());
    }

    /**
     * Returns whether an instance creation may pass the object under construction to the
     * constructor as the enclosing instance of the new object. Without qualifier the enclosing
     * instance is the instance of the innermost class that has the created class as a member
     * (JLS 15.9.2). For a qualifier that is not a {@code this} the result is true.
     */
    private boolean passesThisAsEnclosingInstance(New creation) {
        final KeYJavaType created = creation.getTypeReference().getKeYJavaType();
        if (!(java.util.Objects.requireNonNull(created)
                .getJavaType() instanceof ClassDeclaration classType)
                || !classType.isInnerClass() || classType.isStatic()) {
            return false;
        }
        final ReferencePrefix qualifier = creation.getReferencePrefix();
        if (qualifier instanceof ThisReference) {
            return isObjectUnderConstruction(qualifier);
        }
        return qualifier != null || initConfig.getServices().getJavaInfo().enclosingClasses()
                .ownerOfMemberClass(created, currentClass()).equals(currentClass());
    }

    /*
     * Validate assignments. 'this' must not be assigned to any field or variable.
     * References to final fields are ok on the left hand side.
     */
    private void validateAssignment(Assignment<?> assignment) {
        SyntaxElement assignee = assignment.getChild(0);
        if (assignment instanceof BinaryAssignment) {
            SyntaxElement value = assignment.getChild(1);
            if (isObjectUnderConstruction(value)) {
                throw new FinalViolationException("'this' is leaked to a field or variable.",
                    assignment);
            }
            validateProgramElement(value);
        }
        if (assignee instanceof FieldReference fr) {
            // it is ok to assign to this.finalfield!
            // The prefix of an assigned field is always present: an implicit 'this' prefix is
            // materialized by the parser, and an unqualified static-field write cannot occur in
            // constructor code (the recursive walk required a non-null element here before).
            validateProgramElement(Objects.requireNonNull(fr.getReferencePrefix()));
        } else {
            validateProgramElement(assignee);
        }
    }

    /*
     * Validate field references. Final fields must not be read. (Exception see assignment.)
     */
    private void validateFieldReference(FieldReference fieldReference) {
        ReferencePrefix prefix = fieldReference.getReferencePrefix();
        ProgramVariable field = fieldReference.getProgramVariable();
        if (field.isFinal()
                && isObjectUnderConstruction(java.util.Objects.requireNonNull(prefix))) {
            throw new FinalViolationException("Final field " + field + " is read.", fieldReference);
        }
        validateChildren(fieldReference);
    }

    static class FinalViolationException extends LocatableException {

        public FinalViolationException(String message) {
            // violations without a concrete code location (e.g. a missing method body)
            // legitimately carry no syntax element
            this(message, null);
        }

        /**
         * @param syntaxElement the program element at fault, or {@code null} if the violation has
         *        no concrete code location; the resulting location is undefined in that case
         */
        public FinalViolationException(String message, @Nullable SyntaxElement syntaxElement) {
            super(message, computeLocation(syntaxElement));
        }

        /**
         * A missing source URI (an empty {@link PositionInfo#getURI()}) is a genuine "unknown
         * source" state for synthetic program elements without file attribution; {@link Location}
         * documents and supports a null fileUri (see also {@link Location#UNDEFINED}).
         */
        @SuppressWarnings({ "NullAway", "argument.type.incompatible" })
        private static Location computeLocation(@Nullable SyntaxElement syntaxElement) {
            if (syntaxElement instanceof SourceElement sourceElement) {
                PositionInfo posInfo = sourceElement.getPositionInfo();
                var uri = posInfo.getURI().orElse(null);
                var pos = posInfo.getStartPosition();
                return new Location(uri, pos);
            }
            return Location.UNDEFINED;
        }
    }
}
