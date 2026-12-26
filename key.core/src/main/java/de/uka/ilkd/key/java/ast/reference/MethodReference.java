/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.ast.reference;

import java.util.List;
import java.util.Objects;

import de.uka.ilkd.key.java.*;
import de.uka.ilkd.key.java.ast.*;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.ast.expression.ExpressionStatement;
import de.uka.ilkd.key.java.transformations.pipeline.PipelineConstants;
import de.uka.ilkd.key.java.visitor.Visitor;
import de.uka.ilkd.key.logic.JavaDLFieldNames;
import de.uka.ilkd.key.logic.ProgramElementName;
import de.uka.ilkd.key.logic.op.IProgramMethod;
import de.uka.ilkd.key.logic.op.ProgramSV;
import de.uka.ilkd.key.util.Debug;

import org.key_project.util.ExtList;
import org.key_project.util.collection.ImmutableList;
import org.key_project.util.collection.ImmutableListArray;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * Method reference.
 *
 * @author <TT>AutoDoc</TT>
 */
@NullMarked
public class MethodReference extends JavaNonTerminalProgramElement
        implements MethodOrConstructorReference, ReferenceSuffix,
        ExpressionStatement, TypeReferenceContainer, NameReference {

    /**
     * Access path.
     */
    protected final @Nullable ReferencePrefix prefix;

    /**
     * Name.
     */
    protected final MethodName name;

    /**
     * Arguments.
     */
    protected final ImmutableListArray<? extends Expression> arguments;

    public MethodReference(ExtList args, MethodName n, @Nullable ReferencePrefix p,
            PositionInfo pos) {
        super(pos);
        this.prefix = p;
        name = n;
        Debug.assertTrue(name != null, "Tried to reference unnamed method.");
        this.arguments =
            ImmutableList.asArray(args.collect(Expression.class));
    }

    public MethodReference(ImmutableList<? extends Expression> args, MethodName n,
            @Nullable ReferencePrefix p) {
        this.prefix = p;
        name = n;
        Debug.assertTrue(name != null, "Tried to reference unnamed method.");
        this.arguments = ImmutableList.asArray(args);
        checkArguments(arguments);
    }

    public MethodReference(ImmutableList<Expression> args, MethodName n,
            @Nullable ReferencePrefix p,
            PositionInfo pos) {
        super(pos);
        this.prefix = p;
        name = n;
        Debug.assertTrue(name != null, "Tried to reference unnamed method.");
        this.arguments = ImmutableList.asArray(args);
        checkArguments(arguments);
    }

    public MethodReference(ExtList children, MethodName n, @Nullable ReferencePrefix p) {
        this(ImmutableList.of(children.collect(Expression.class)), n, p,
            java.util.Objects.requireNonNull(children.get(PositionInfo.class)));
    }

    public MethodReference(ExtList children, MethodName n, ReferencePrefix p, PositionInfo pos,
            String scope) {
        this(ImmutableList.of(children.collect(Expression.class)), n, p, pos);
    }

    public MethodReference(PositionInfo pi, List<Comment> c, @Nullable ReferencePrefix prefix,
            MethodName name, ImmutableList<Expression> args) {
        super(pi, c);
        this.arguments = ImmutableList.asArray(args);
        this.name = name;
        this.prefix = prefix;
    }

    /**
     * Checks that none of the given arguments is null.
     *
     * @param args the arguments to check
     */
    protected static void checkArguments(ImmutableList<? extends Expression> args) {
        for (Expression arg : args) {
            if (arg == null) {
                throw new NullPointerException();
            }
        }
    }

    public SourceElement getFirstElement() {
        return (prefix == null) ? getChildAt(0).getFirstElement() : prefix.getFirstElement();
    }

    @Override
    public SourceElement getFirstElementIncludingBlocks() {
        return (prefix == null) ? getChildAt(0).getFirstElement()
                : prefix.getFirstElementIncludingBlocks();
    }


    /**
     * Get reference prefix.
     *
     * @return the reference prefix.
     */
    @Override
    public @Nullable ReferencePrefix getReferencePrefix() {
        return prefix;
    }

    /**
     * Returns the number of children of this node.
     *
     * @return an int giving the number of children of this node
     */

    public int getChildCount() {
        int result = 0;
        if (prefix != null) {
            result++;
        }
        if (name != null) {
            result++;
        }
        if (arguments != null) {
            result += arguments.size();
        }
        return result;
    }

    /**
     * Returns the child at the specified index in this node's "virtual" child array
     *
     * @param index
     *        an index into this node's "virtual" child array
     * @return the program element at the given position
     * @throws ArrayIndexOutOfBoundsException
     *         if <tt>index</tt> is out of bounds
     */
    public ProgramElement getChildAt(int index) {
        if (prefix != null) {
            if (index == 0) {
                return prefix;
            }
            index--;
        }
        if (name != null) {
            if (index == 0) {
                return name;
            }
            index--;
        }
        if (arguments != null) {
            return arguments.get(index);
        }
        throw new ArrayIndexOutOfBoundsException();
    }

    /**
     * Get the number of type references in this container.
     *
     * @return the number of type references.
     */
    public int getTypeReferenceCount() {
        return (prefix instanceof TypeReference) ? 1 : 0;
    }


    /*
     * Return the type reference at the specified index in this node's "virtual" type reference
     * array.
     *
     * @param index an index for a type reference.
     *
     * @return the type reference with the given index.
     *
     * @exception ArrayIndexOutOfBoundsException if <tt>index</tt> is out of bounds.
     */
    public TypeReference getTypeReferenceAt(int index) {
        if (prefix instanceof TypeReference prefixRef && index == 0) {
            return prefixRef;
        }
        throw new ArrayIndexOutOfBoundsException();
    }


    /**
     * Get the number of expressions in this container.
     *
     * @return the number of expressions.
     */
    public int getExpressionCount() {
        int result = 0;
        if (prefix instanceof Expression) {
            result += 1;
        }
        if (arguments != null) {
            result += arguments.size();
        }
        return result;
    }

    /*
     * Return the expression at the specified index in this node's "virtual" expression array.
     *
     * @param index an index for an expression.
     *
     * @return the expression with the given index.
     *
     * @exception ArrayIndexOutOfBoundsException if <tt>index</tt> is out of bounds.
     */
    public Expression getExpressionAt(int index) {
        if (prefix instanceof Expression prefixExpr) {
            if (index == 0) {
                return prefixExpr;
            }
            index -= 1;
        }
        if (arguments != null) {
            return arguments.get(index);
        }
        throw new ArrayIndexOutOfBoundsException();
    }

    /**
     * Get name.
     *
     * @return the string.
     */
    public final @Nullable String getName() {
        return (name == null) ? null : name.toString();
    }

    /**
     * Get identifier.
     *
     * @return the identifier.
     */
    public @Nullable ProgramElementName getProgramElementName() {
        if (name instanceof ProgramElementName peName) {
            return peName;
        } else if (name instanceof ProgramSV sv) {
            return sv.getProgramElementName();
        } else {
            return null;
        }
    }

    /**
     * Get arguments.
     *
     * @return the expression array wrapper.
     */
    @Override
    public ImmutableList<? extends Expression> getArguments() {
        return arguments;
    }

    /**
     * Gets index-th argument
     *
     * @return the expression
     */
    public Expression getArgumentAt(int index) {
        if (arguments != null) {
            return arguments.get(index);
        }
        throw new ArrayIndexOutOfBoundsException();
    }

    /**
     * determines the arguments types and constructs a signature of the current method
     */
    public ImmutableList<KeYJavaType> getMethodSignature(Services services,
            @Nullable ExecutionContext ec) {
        ImmutableList<KeYJavaType> signature = ImmutableList.nil();
        if (arguments != null) {
            final TypeConverter typeConverter = services.getTypeConverter();
            for (int i = arguments.size() - 1; i >= 0; i--) {
                signature = signature.prepend(typeConverter.getKeYJavaType(getArgumentAt(i), ec));
            }
        }
        return signature;
    }

    /**
     * Returns the static type of the prefix of this method reference. For a reference without a
     * prefix, the static type is the innermost class that declares or inherits the referenced
     * method. The search starts at the class of {@code ec} and continues with its enclosing
     * classes (JLS 15.12.1).
     *
     * @param services the services
     * @param ec the execution context of this reference
     * @return the static type of the prefix
     */
    public KeYJavaType determineStaticPrefixType(Services services, @Nullable ExecutionContext ec) {
        final KeYJavaType prefixType;
        if (prefix == null) {
            prefixType = classToSearch(services, java.util.Objects.requireNonNull(ec));
        } else {
            if (prefix instanceof Expression) {
                prefixType =
                    Objects.requireNonNull(((Expression) prefix).getKeYJavaType(services, ec),
                        "no KeYJavaType for the prefix");
            } else {
                prefixType = Objects.requireNonNull(((TypeReference) prefix).getKeYJavaType(),
                    "no KeYJavaType for the prefix");
            }
        }
        return prefixType;
    }

    /**
     * Returns the class in which a reference without prefix finds its method. It is the
     * innermost class that has the method as a member ({@link #memberOfEnclosingClass}). If no
     * class on this path has the method as a member, the method is looked up in the class of
     * {@code ec}. The result is then the declaring class of the method found, or the class of
     * {@code ec} if no method is found.
     *
     * @param services the services
     * @param ec the execution context of this reference
     * @return the class to search for the method
     */
    // legacy AST node may be uninitialised; null means absent
    @SuppressWarnings({ "NullAway", "return.type.incompatible" })
    private KeYJavaType classToSearch(Services services, ExecutionContext ec) {
        final EnclosingClasses.Found<IProgramMethod> found =
            memberOfEnclosingClass(services, ec);
        if (found != null) {
            return found.owner();
        }
        final KeYJavaType context = ec.getTypeReference().getKeYJavaType();
        final IProgramMethod pm = lookup(services, java.util.Objects.requireNonNull(context), ec);
        return pm == null ? context : pm.getContainerType();
    }

    /**
     * Returns the method that a reference without prefix calls, with the innermost class that
     * has it as a member (JLS 15.12.1). The search starts at the class of {@code ec} and
     * continues with the classes that lexically enclose it.
     *
     * @param services the services
     * @param ec the execution context of this reference
     * @return the method with its class, or null if no class on this path has such a member
     */
    private EnclosingClasses.@Nullable Found<IProgramMethod> memberOfEnclosingClass(
            Services services, ExecutionContext ec) {
        final JavaInfo javaInfo = services.getJavaInfo();
        return javaInfo.enclosingClasses().innermost(
            java.util.Objects.requireNonNull(ec.getTypeReference().getKeYJavaType()),
            type -> {
                final IProgramMethod pm = lookup(services, type, ec);
                return pm != null && javaInfo.isMember(type, pm,
                    java.util.Objects.requireNonNull(pm.getContainerType())) ? pm
                            : null;
            });
    }

    /** Returns the method that this reference calls on a receiver of class {@code type}. */
    private @Nullable IProgramMethod lookup(Services services, KeYJavaType type,
            ExecutionContext ec) {
        return services.getJavaInfo().getProgramMethod(type, name.toString(),
            getMethodSignature(services, ec),
            java.util.Objects.requireNonNull(ec.getTypeReference().getKeYJavaType()));
    }

    /**
     * Returns the method that this reference calls. The method is looked up in
     * {@code refPrefixType}. A reference without prefix whose method is not found there calls a
     * member of an enclosing class ({@link #memberOfEnclosingClass}). The normal form
     * {@code $init} of a constructor is looked up in {@code refPrefixType} only, because a
     * constructor belongs to its class.
     *
     * @param services the services
     * @param refPrefixType the static type of the prefix
     * @param ec the execution context of this reference
     * @return the called method, or null if none is found
     */
    // legacy AST node may be uninitialised; null means absent
    @SuppressWarnings({ "NullAway", "return.type.incompatible" })
    public IProgramMethod method(Services services, KeYJavaType refPrefixType,
            ExecutionContext ec) {
        final IProgramMethod pm = lookup(services, refPrefixType, ec);
        if (pm != null || prefix != null || implicit()
                && name.toString().equals(PipelineConstants.CONSTRUCTOR_NORMALFORM_IDENTIFIER)) {
            return pm;
        }
        final EnclosingClasses.Found<IProgramMethod> found =
            memberOfEnclosingClass(services, ec);
        return found == null ? null : found.member();
    }

    /**
     * @param services
     *        the Services class offering access to metamodel information
     * @param classType
     *        the KeYJavaType where to start looking for the declared method
     * @param signature
     *        the IList<KeYJavaType> of the arguments types
     * @return the found program method
     */
    public @Nullable IProgramMethod method(Services services, KeYJavaType classType,
            ImmutableList<KeYJavaType> signature, KeYJavaType context) {
        final String methodName = name.toString();
        return services.getJavaInfo().getProgramMethod(classType, methodName, signature, context);
    }

    public boolean implicit() {
        final ProgramElementName peName = Objects.requireNonNull(getProgramElementName(),
            "method has no program element name");
        return peName.toString().charAt(0) == JavaDLFieldNames.IMPLICIT_NAME_PREFIX;
    }

    public MethodName getMethodName() {
        return name;
    }

    /**
     * calls the corresponding method of a visitor in order to perform some action/transformation on
     * this element
     *
     * @param v
     *        the Visitor
     */
    public void visit(Visitor v) {
        v.performActionOnMethodReference(this);
    }

    public KeYJavaType getKeYJavaType(Services services, @Nullable ExecutionContext ec) {
        final ExecutionContext context = Objects.requireNonNull(ec,
            "execution context required for method reference");
        IProgramMethod meth = method(services, determineStaticPrefixType(services, context),
            context);
        if (meth == null) {
            throw new IllegalStateException(
                "Could not determine type for method " + name.toString());
        }
        return Objects.requireNonNull(meth.getReturnType(), "method has no return type");

    }

    public @Nullable KeYJavaType getKeYJavaType(Services javaServ) {
        return getKeYJavaType();
    }

    public @Nullable KeYJavaType getKeYJavaType() {
        Debug.fail("");
        return null;
    }

}
