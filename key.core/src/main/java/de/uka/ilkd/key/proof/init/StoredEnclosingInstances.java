/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.init;

import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.function.Predicate;

import de.uka.ilkd.key.java.EnclosingClasses;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.StatementBlock;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.declaration.TypeDeclaration;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.ast.reference.ExecutionContext;
import de.uka.ilkd.key.java.ast.reference.SpecialConstructorReference;
import de.uka.ilkd.key.java.ast.reference.SuperConstructorReference;
import de.uka.ilkd.key.java.ast.reference.ThisConstructorReference;
import de.uka.ilkd.key.java.ast.reference.ThisReference;
import de.uka.ilkd.key.java.ast.reference.TypeRef;
import de.uka.ilkd.key.java.ast.reference.TypeReference;
import de.uka.ilkd.key.java.transformations.pipeline.PipelineConstants;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.TermBuilder;
import de.uka.ilkd.key.logic.op.IProgramMethod;
import de.uka.ilkd.key.logic.op.LocationVariable;
import de.uka.ilkd.key.logic.op.ProgramVariable;

import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * The equations for the enclosing instances of an object that a constructor creates.
 * <p>
 * An object has one enclosing instance with respect to each inner class among its class and its
 * superclasses. The field {@code $enclosingThis} of that inner class holds this instance. Java
 * fixes the instance as follows.
 * <ul>
 * <li>The class of the object: the enclosing instance of the instance creation (JLS 15.9.2).</li>
 * <li>A superclass whose constructor is called without qualifier: a lexically enclosing instance
 * of the object. Its class is the innermost enclosing class that has the superclass as a member
 * (JLS 8.8.7.1).</li>
 * <li>A superclass whose constructor is called by {@code q.super(...)}: the value of {@code q}
 * (JLS 8.8.7.1).</li>
 * </ul>
 * The calls are read from the constructors as written. The constructor of the instance creation
 * is the first one. A call {@code this(...)} leads to another constructor of the same class. A
 * call {@code super(...)} leads to a constructor of the superclass. The value of {@code q} or of
 * an argument is known if it is a parameter with a known value or a qualified this
 * {@code T.this}.
 */
@NullMarked
public final class StoredEnclosingInstances {

    private final Services services;
    private final TermBuilder tb;
    /** The created object. */
    private final JTerm self;
    /** One equation for each enclosing instance whose value is known. */
    private final List<JTerm> equations = new ArrayList<>();

    private StoredEnclosingInstances(JTerm self, Services services) {
        this.services = services;
        this.tb = services.getTermBuilder();
        this.self = self;
    }

    /**
     * A constructor that runs for the created object.
     *
     * @param constructor the constructor
     * @param type the class that declares the constructor
     * @param instance the enclosing instance of the created object with respect to {@code type}.
     *        It is null if {@code type} is no inner class or the value is unknown.
     * @param values the known values of the parameters of the constructor
     */
    private record Invocation(IProgramMethod constructor, KeYJavaType type,
            @Nullable JTerm instance, Map<ProgramVariable, JTerm> values) {
    }

    /**
     * Returns the formula that the fields {@code $enclosingThis} of a created object hold its
     * enclosing instances. The formula contains one equation for each enclosing instance whose
     * value is known. The reads of {@code $enclosingThis} fields refer to the current heap.
     *
     * @param constructor the constructor of the instance creation
     * @param self the created object
     * @param enclosingInstance the enclosing instance of the instance creation, or null if the
     *        class of the object is no inner class
     * @param params the arguments of the constructor
     * @param services the services
     * @return the conjunction of the equations, or null if no value is known
     */
    public static @Nullable JTerm of(IProgramMethod constructor, JTerm self,
            @Nullable JTerm enclosingInstance, ImmutableList<JTerm> params, Services services) {
        final var collector = new StoredEnclosingInstances(self, services);
        collector.collect(new Invocation(constructor,
            java.util.Objects.requireNonNull(constructor.getContainerType()),
            enclosingInstance, bind(constructor, params.toList())));
        return collector.equations.isEmpty() ? null
                : services.getTermBuilder().and(collector.equations);
    }

    /**
     * Adds the equation for the class of {@code first} and the equations for its superclasses.
     * The called constructors are followed while a superclass of the current class is an inner
     * class.
     *
     * @param first the constructor of the instance creation
     */
    private void collect(Invocation first) {
        addEquation(first.type(), first.instance());
        Invocation current = first;
        while (current != null && hasInnerSuperclass(current.type())) {
            final Invocation called = called(current);
            if (called != null && !called.type().equals(current.type())) {
                addEquation(called.type(), called.instance());
            }
            current = called;
        }
    }

    /**
     * Adds the equation that the field {@code $enclosingThis} of {@code type} holds
     * {@code instance}. No equation is added if {@code type} is no inner class or the instance is
     * unknown.
     *
     * @param type the class of the created object or one of its superclasses
     * @param instance the enclosing instance with respect to {@code type}, or null
     */
    private void addEquation(KeYJavaType type, @Nullable JTerm instance) {
        final ProgramVariable field = enclosingThisField(type);
        if (field != null && instance != null) {
            equations.add(tb.equals(select(self, field), instance));
        }
    }

    /**
     * Returns the invocation of the constructor that {@code caller} calls as its first statement.
     * A call {@code this(...)} leads to a constructor of the same class. A call
     * {@code super(...)}, or no written call, leads to a constructor of the superclass.
     *
     * @param caller a constructor whose class has a superclass
     * @return the invocation of the called constructor. It is null if the caller has no body or
     *         the called constructor is not found.
     */
    private @Nullable Invocation called(Invocation caller) {
        final StatementBlock body = caller.constructor().getBody();
        if (body == null) {
            return null;
        }
        final SpecialConstructorReference call = body.getStatementCount() > 0
                && body.getStatementAt(0) instanceof SpecialConstructorReference first ? first
                        : null;
        final ImmutableList<Expression> arguments =
            call == null ? ImmutableList.nil() : call.getArguments();
        KeYJavaType type = caller.type();
        JTerm instance = caller.instance();
        if (!(call instanceof ThisConstructorReference)) {
            type = services.getJavaInfo().getSuperclass(caller.type());
            instance = superclassInstance(caller, java.util.Objects.requireNonNull(type), call);
        }
        final IProgramMethod constructor =
            services.getJavaInfo().getConstructor(java.util.Objects.requireNonNull(type),
                signature(arguments, caller.type()), caller.type(), false);
        if (constructor == null) {
            return null;
        }
        final List<@Nullable JTerm> values = new ArrayList<>();
        for (Expression argument : arguments) {
            values.add(value(argument, caller));
        }
        return new Invocation(constructor, java.util.Objects.requireNonNull(type), instance,
            bind(constructor, values));
    }

    /**
     * Returns the enclosing instance of the created object with respect to the superclass of the
     * class of {@code caller}.
     *
     * @param caller the constructor that calls the superclass constructor
     * @param superclass the superclass
     * @param call the written call {@code super(...)}, or null if none is written
     * @return the instance. It is null if the superclass is no inner class or the value is
     *         unknown.
     */
    private @Nullable JTerm superclassInstance(Invocation caller, KeYJavaType superclass,
            @Nullable SpecialConstructorReference call) {
        final ProgramVariable field = enclosingThisField(superclass);
        if (field == null || !(superclass.getJavaType() instanceof TypeDeclaration declaration)) {
            return null;
        }
        if (call instanceof SuperConstructorReference qualified
                && qualified.getReferencePrefix() != null) {
            return qualified.getReferencePrefix() instanceof Expression qualifier
                    ? value(qualifier, caller)
                    : null;
        }
        final KeYJavaType declaring = field.getKeYJavaType();
        return lexicallyEnclosingInstance(caller,
            enclosing -> services.getJavaInfo().isMember(enclosing, declaration,
                java.util.Objects.requireNonNull(declaring)));
    }

    /**
     * Returns the value of an expression in an argument or qualifier of a constructor call.
     *
     * @param expression the expression
     * @param caller the constructor that contains the call
     * @return the value of a parameter or of a qualified this {@code T.this}. It is null for
     *         other expressions and for a parameter whose value is unknown.
     */
    private @Nullable JTerm value(Expression expression, Invocation caller) {
        if (expression instanceof ProgramVariable parameter) {
            return caller.values().get(parameter);
        }
        if (expression instanceof ThisReference reference
                && reference.getReferencePrefix() instanceof TypeReference qualifier) {
            return lexicallyEnclosingInstance(caller,
                java.util.Objects.requireNonNull(qualifier.getKeYJavaType())::equals);
        }
        return null;
    }

    /**
     * Returns the innermost lexically enclosing instance of the created object whose class
     * satisfies {@code target}. The first lexically enclosing instance is the enclosing instance
     * with respect to the class of {@code caller}. The further ones are its lexically enclosing
     * instances ({@link EnclosingClasses}).
     *
     * @param caller the constructor in which the instance is used
     * @param target the condition on the class of the instance
     * @return the instance. It is null if no enclosing class satisfies {@code target} or the
     *         first instance is unknown.
     */
    private @Nullable JTerm lexicallyEnclosingInstance(Invocation caller,
            Predicate<KeYJavaType> target) {
        final EnclosingClasses enclosing = services.getJavaInfo().enclosingClasses();
        final KeYJavaType first = enclosing.enclosingClass(caller.type());
        final JTerm instance = caller.instance();
        if (instance == null || first == null) {
            return null;
        }
        final EnclosingClasses.Found<KeYJavaType> found =
            enclosing.innermost(first, c -> target.test(c) ? c : null);
        return found == null ? null : enclosing.instance(instance, first, found.owner());
    }

    /** Returns the static types of the arguments of a constructor call in {@code type}. */
    private ImmutableList<KeYJavaType> signature(ImmutableList<Expression> arguments,
            KeYJavaType type) {
        final ExecutionContext context = new ExecutionContext(new TypeRef(type), null, null);
        ImmutableList<KeYJavaType> result = ImmutableList.nil();
        for (Expression argument : arguments) {
            result = result.append(services.getTypeConverter().getKeYJavaType(argument, context));
        }
        return result;
    }

    /** Returns whether a superclass of {@code type} is an inner class. */
    private boolean hasInnerSuperclass(KeYJavaType type) {
        final KeYJavaType object = services.getJavaInfo().getJavaLangObject();
        KeYJavaType current = type;
        while (!java.util.Objects.requireNonNull(current).equals(object)) {
            current = services.getJavaInfo().getSuperclass(current);
            if (enclosingThisField(java.util.Objects.requireNonNull(current)) != null) {
                return true;
            }
        }
        return false;
    }

    /** Returns the field {@code $enclosingThis} of an inner class, or null for other classes. */
    private @Nullable ProgramVariable enclosingThisField(KeYJavaType type) {
        return services.getJavaInfo().getAttribute(PipelineConstants.IMPLICIT_ENCLOSING_THIS, type);
    }

    private JTerm select(JTerm object, ProgramVariable field) {
        return tb.dot(field.sort(), object, (LocationVariable) field);
    }

    /**
     * Returns the known values of the parameters of a constructor.
     *
     * @param constructor the constructor
     * @param arguments the values of the arguments by position. An unknown value is null.
     */
    private static Map<ProgramVariable, JTerm> bind(IProgramMethod constructor,
            List<? extends @Nullable JTerm> arguments) {
        final Map<ProgramVariable, JTerm> values = new LinkedHashMap<>();
        for (int i = 0; i < constructor.getParameterDeclarationCount()
                && i < arguments.size(); i++) {
            final JTerm value = arguments.get(i);
            if (value != null) {
                values.put((ProgramVariable) java.util.Objects.requireNonNull(
                    constructor.getParameterDeclarationAt(i))
                        .getVariableSpecification().getProgramVariable(),
                    value);
            }
        }
        return values;
    }
}
