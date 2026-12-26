/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule.metaconstruct;

import java.util.ArrayList;
import java.util.List;
import java.util.Objects;

import de.uka.ilkd.key.java.JavaInfo;
import de.uka.ilkd.key.java.KeYJavaASTFactory;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.ProgramElement;
import de.uka.ilkd.key.java.ast.Statement;
import de.uka.ilkd.key.java.ast.abstraction.ArrayType;
import de.uka.ilkd.key.java.ast.abstraction.ClassType;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.abstraction.Type;
import de.uka.ilkd.key.java.ast.declaration.ClassDeclaration;
import de.uka.ilkd.key.java.ast.declaration.LocalVariableDeclaration;
import de.uka.ilkd.key.java.ast.declaration.MethodDeclaration;
import de.uka.ilkd.key.java.ast.declaration.ParameterDeclaration;
import de.uka.ilkd.key.java.ast.declaration.VariableSpecification;
import de.uka.ilkd.key.java.ast.expression.ArrayInitializer;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.ast.expression.operator.NewArray;
import de.uka.ilkd.key.java.ast.reference.ExecutionContext;
import de.uka.ilkd.key.java.ast.reference.FieldReference;
import de.uka.ilkd.key.java.ast.reference.IExecutionContext;
import de.uka.ilkd.key.java.ast.reference.MethodReference;
import de.uka.ilkd.key.java.ast.reference.ReferencePrefix;
import de.uka.ilkd.key.java.ast.reference.SuperReference;
import de.uka.ilkd.key.java.ast.reference.ThisReference;
import de.uka.ilkd.key.java.ast.reference.TypeRef;
import de.uka.ilkd.key.java.ast.reference.TypeReference;
import de.uka.ilkd.key.java.transformations.pipeline.PipelineConstants;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.ProgramElementName;
import de.uka.ilkd.key.logic.op.IProgramMethod;
import de.uka.ilkd.key.logic.op.IProgramVariable;
import de.uka.ilkd.key.logic.op.ProgramSV;
import de.uka.ilkd.key.logic.op.ProgramVariable;
import de.uka.ilkd.key.logic.sort.ProgramSVSort;
import de.uka.ilkd.key.rule.inst.SVInstantiations;
import de.uka.ilkd.key.util.Debug;

import org.key_project.logic.Name;
import org.key_project.logic.op.sv.SchemaVariable;
import org.key_project.logic.sort.Sort;
import org.key_project.util.collection.ImmutableList;
import org.key_project.util.collection.ImmutableListArray;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

/**
 * Symbolically executes a method invocation.
 *
 * <p>
 * This class is intentionally {@code final}. Its {@link #transform} runs on a fresh per-call copy
 * (see there) so that the instance shared via the taclet base is never mutated and concurrent
 * method-call expansions in the parallel prover do not race on the scratch instance fields. That
 * delegation copies {@code this} by constructing a plain {@code MethodCall}; if a subclass existed
 * and overrode any of the transform helpers, the copy would silently drop the override and run the
 * wrong transformation. Forbidding subclasses keeps the copy faithful and the thread-safety
 * argument sound. Behaviour is varied through the taclet/{@link ProgramElement} arguments, not by
 * subclassing, so nothing is lost.
 */
@TransformerMeta(name = "#methodCall")
@NullMarked
public final class MethodCall extends ProgramTransformer {
    public static final Logger LOGGER = LoggerFactory.getLogger(MethodCall.class);

    private final @Nullable SchemaVariable resultVar;

    protected MethodReference methRef;
    private IProgramMethod pm;
    protected @Nullable ReferencePrefix newContext;
    protected @Nullable ProgramVariable pvar;
    private final IExecutionContext execContextSV;
    private @Nullable ExecutionContext execContext;
    protected ImmutableListArray<Expression> arguments;
    protected KeYJavaType staticPrefixType;

    /**
     * creates the methodcall-MetaConstruct
     *
     * @param body the ProgramElement contained by the meta construct
     */
    public MethodCall(ProgramElement body) {
        this(null, null, body);
    }

    /**
     * Creates the methodcall-MetaConstruct with a single optional schema variable. The variable's
     * program sort decides its role: an execution-context variable is passed as the execution
     * context, a program variable as the holder of the call's result.
     *
     * @param sv the schema variable that is either the execution context or keeps the result
     * @param body the ProgramElement contained by the meta construct
     */
    public MethodCall(ProgramSV sv, ProgramElement body) {
        this(sv.sort() == ProgramSVSort.EXECUTIONCONTEXT ? sv : null,
            sv.sort() == ProgramSVSort.VARIABLE ? sv : null, body);
        if (sv.sort() != ProgramSVSort.EXECUTIONCONTEXT && sv.sort() != ProgramSVSort.VARIABLE) {
            throw new IllegalArgumentException("A single schema variable of #methodCall must be "
                + "an execution context or a result variable, but was " + sv.sort() + ".");
        }
    }

    /**
     * creates the methodcall-MetaConstruct
     *
     * @param result the SchemaVariable that is used to keep the result
     * @param body the ProgramElement contained by the meta construct
     */
    public MethodCall(@Nullable ProgramSV ec, @Nullable SchemaVariable result,
            ProgramElement body) {
        this(new Name("#methodCall"), ec, result, body);
        if (ec != null && ec.sort() != ProgramSVSort.EXECUTIONCONTEXT) {
            throw new IllegalArgumentException("The execution context of #methodCall must be "
                + "an execution-context variable, but was " + ec.sort() + ".");
        }
        if (result != null && result.sort() != ProgramSVSort.VARIABLE) {
            throw new IllegalArgumentException("The result variable of #methodCall must be "
                + "a program-variable schema variable, but was " + result.sort() + ".");
        }
    }

    /**
     * creates the methodcall-MetaConstruct
     *
     * @param result the SchemaVariable that is used to keep the result
     * @param body the ProgramElement contained by the meta construct
     * @param name Method name.
     * @param ec The Schema Variable.
     */
    // The scratch fields below (methRef, pm, newContext, pvar, execContext, arguments,
    // staticPrefixType) are filled by transformImpl before they are read; the fresh per-call
    // copy (see transform) is never exposed before that.
    @SuppressWarnings({ "NullAway", "assignment.type.incompatible",
        "initialization.fields.uninitialized" })
    protected MethodCall(Name name, @Nullable ProgramSV ec, @Nullable SchemaVariable result,
            ProgramElement body) {
        super(name, body);
        this.resultVar = result;
        this.execContextSV = ec;
    }

    @Override
    public ImmutableList<ProgramElement> getArguments() {
        final ProgramElement ec = (ProgramElement) execContextSV;
        final ProgramElement result = (ProgramElement) resultVar;
        if (ec != null) {
            return result == null ? ImmutableList.of(ec, body())
                    : ImmutableList.of(ec, result, body());
        }
        return result == null ? ImmutableList.of(body()) : ImmutableList.of(result, body());
    }

    /** gets an array of expression and returns a list of types */
    private ImmutableList<KeYJavaType> getTypes(ImmutableList<Expression> args,
            Services services) {
        ImmutableList<KeYJavaType> result = ImmutableList.nil();
        for (int i = args.size() - 1; i >= 0; i--) {
            Expression argument = args.get(i);
            result = result.prepend(
                services.getTypeConverter().getKeYJavaType(argument, execContext));
        }
        return result;
    }

    private KeYJavaType getStaticPrefixType(@Nullable ReferencePrefix refPrefix,
            Services services) {
        if (refPrefix == null && execContext != null) {
            // the innermost enclosing class that has the method as a member (JLS 15.12.1)
            return methRef.determineStaticPrefixType(services, execContext);
        } else if (refPrefix == null
                || refPrefix instanceof ThisReference && refPrefix.getReferencePrefix() == null) {
            return Objects.requireNonNull(Objects.requireNonNull(execContext,
                "no execution context").getTypeReference().getKeYJavaType(),
                "no KeYJavaType for the context class");
        } else if (refPrefix instanceof ThisReference) {
            final ReferencePrefix nestedPrefix = refPrefix.getReferencePrefix();
            if (nestedPrefix == null) {
                throw new NullPointerException("no reference prefix in " + refPrefix);
            }
            final KeYJavaType nestedType = ((TypeReference) nestedPrefix).getKeYJavaType();
            if (nestedType == null) {
                throw new NullPointerException("no KeYJavaType for " + nestedPrefix);
            }
            return nestedType;
            // ((ProgramVariable)
            // services.getTypeConverter().convertToLogicElement(refPrefix).op()).getKeYJavaType();
        } else if (refPrefix instanceof TypeRef) {
            KeYJavaType t = ((TypeRef) refPrefix).getKeYJavaType();
            if (t == null) { // %%%
                Debug.fail();
            }
            return t;
        } else if (refPrefix instanceof ProgramVariable) {
            final KeYJavaType type = ((ProgramVariable) refPrefix).getKeYJavaType();
            if (type == null) {
                throw new NullPointerException("no KeYJavaType for " + refPrefix);
            }
            return type;
        } else if (refPrefix instanceof FieldReference) {
            final KeYJavaType type =
                ((FieldReference) refPrefix).getProgramVariable().getKeYJavaType();
            if (type == null) {
                throw new NullPointerException("no KeYJavaType for " + refPrefix);
            }
            return type;
        } else if (refPrefix instanceof SuperReference) {
            return ((SuperReference) refPrefix).getKeYJavaType(services, execContext);
        } else {
            throw new IllegalArgumentException(
                "Unsupported method invocation mode\n" + refPrefix.getClass());
        }
    }

    /**
     * Returns the method that the reference {@code mr} calls on a receiver of type
     * {@code prefixType}. The method is looked up in {@code prefixType} for a call from the class
     * of the execution context. If no method is found, or if there is no execution context, it is
     * looked up for a call from {@code prefixType}.
     *
     * @param prefixType the type of the receiver
     * @param mr the method reference
     * @param services the services
     * @return the method, or null if no method is found
     */
    protected IProgramMethod getMethod(KeYJavaType prefixType, MethodReference mr,
            Services services) {
        IProgramMethod result;
        if (execContext != null) {
            result = mr.method(services, prefixType, execContext);
            if (result == null) {
                // if a method is declared protected and prefix and
                // execContext are in different packages we have to
                // simulate visibility rules like being in prefixType
                result = mr.method(services, prefixType,
                    mr.getMethodSignature(services, execContext), prefixType);
            }
        } else {
            result = mr.method(services, prefixType,
                mr.getMethodSignature(services, execContext), prefixType);
        }
        if (result == null) {
            throw new NullPointerException("no implementation of " + mr);
        }
        return result;
    }

    /**
     * Performs the program transformation needed for symbolic program execution.
     *
     * <p>
     * The actual work ({@link #transformImpl}) fills several scratch instance fields. Because this
     * transformer object is part of the shared taclet base, running it on {@code this} would race
     * across concurrent workers (the parallel prover). We therefore run on a fresh, per-call copy:
     * its scratch fields are confined to this invocation, and it is throwaway state &mdash; never
     * inserted into any AST. (MethodCall has no subclasses, so the copy faithfully replaces this.)
     *
     * @param services the Services with all necessary information about the java programs
     * @param svInst the instantiations esp. of the inner and outer label
     * @return the transformed program
     */
    @Override
    public ProgramElement[] transform(ProgramElement pe, Services services,
            SVInstantiations svInst) {
        return new MethodCall((ProgramSV) execContextSV, resultVar, body())
                .transformImpl(pe, services, svInst);
    }

    // EISOP: this legacy code path carries null in slots declared non-null
    @SuppressWarnings("argument.type.incompatible")
    private ProgramElement[] transformImpl(ProgramElement pe, Services services,
            SVInstantiations svInst) {
        LOGGER.trace("#methodCall: called for {}", pe);
        if (resultVar != null) {
            pvar = (ProgramVariable) svInst.getInstantiation(resultVar);
        }

        execContext = execContextSV == null
                ? Objects.requireNonNull(svInst.getContextInstantiation(),
                    "no context instantiation").activeStatementContext()
                : (ExecutionContext) svInst.getInstantiation((SchemaVariable) execContextSV);
        methRef = (MethodReference) pe;

        ReferencePrefix refPrefix = methRef.getReferencePrefix();
        if (refPrefix == null) {
            ExecutionContext currentContext =
                Objects.requireNonNull(execContext, "no execution context");
            if (currentContext.getRuntimeInstance() == null) {
                refPrefix = currentContext.getTypeReference();
            } else {
                refPrefix = currentContext.getRuntimeInstance();
            }
        }

        staticPrefixType = getStaticPrefixType(methRef.getReferencePrefix(), services);
        final IProgramMethod resolved = execContext == null
                ? methRef.method(services, staticPrefixType,
                    methRef.getMethodSignature(services, null), staticPrefixType)
                : methRef.method(services, staticPrefixType, execContext);
        if (resolved == null) {
            throw new NullPointerException("methodcall:No implementation available for " + methRef);
        }
        pm = resolved;

        newContext = methRef.getReferencePrefix();
        if (newContext == null) {
            // the instance of the innermost enclosing class that has the method as a member
            JTerm self = pm.isStatic() ? null
                    : services.getTypeConverter().enclosingInstance(
                        methRef.determineStaticPrefixType(services,
                            java.util.Objects.requireNonNull(execContext)),
                        execContext);
            if (self != null) {
                newContext = (ReferencePrefix) services.getTypeConverter()
                        .convertToProgramElement(self);
            }
        } else if (newContext instanceof ThisReference || newContext instanceof SuperReference) {
            newContext = (ReferencePrefix) services.getTypeConverter().convertToProgramElement(
                services.getTypeConverter().convertToLogicElement(newContext, execContext));
        }

        VariableSpecification[] paramSpecs = createParamSpecs(services);
        Statement[] paramDecl = createParamAssignments(paramSpecs);
        arguments = ImmutableList.asArray(getVariables(paramSpecs));

        Statement result = null;
        if (pm.isStatic()) { // Static invocation mode
            result = handleStatic(services);
        } else if (refPrefix instanceof SuperReference) {
            result = handleSuperReference();
        } else { // Instance invocation mode
            result = handleInstanceInvocation(services);
        }
        return new ProgramElement[] {
            KeYJavaASTFactory.insertStatementInBlock(paramDecl, KeYJavaASTFactory.block(result)) };
    }

    private Statement handleStatic(Services services) {
        Statement result;
        LOGGER.trace("#methodCall: invocation of static method detected");
        newContext = null;
        IProgramMethod staticMethod = getMethod(staticPrefixType, methRef, services);
        result = KeYJavaASTFactory.methodBody(pvar, newContext, staticMethod, arguments);
        return result;
    }

    private Statement handleSuperReference() {
        Statement result;
        LOGGER.trace(
            "#methodCall: super invocation of method detected." + "Requires static resolving.");
        result = KeYJavaASTFactory.methodBody(pvar, java.util.Objects.requireNonNull(newContext),
            pm, arguments);
        return result;
    }

    private Statement handleInstanceInvocation(Services services) {
        Statement result = null;
        if (pm.isPrivate() || (methRef.implicit()
                && requireMethodName(methRef)
                        .equals(PipelineConstants.CONSTRUCTOR_NORMALFORM_IDENTIFIER))) {
            // private methods or constructor invocations are bound
            // statically
            LOGGER.trace("#methodCall: invocation of private method detected."
                + "Requires static resolving.");
            result = makeMbs(staticPrefixType, services);
        } else {
            LOGGER.trace("#methodCall: invocation of non-private" + " instance method detected."
                + "Requires dynamic resolving.");
            final String methodName = requireMethodName(methRef);
            ImmutableList<KeYJavaType> imps =
                services.getJavaInfo().getKeYProgModelInfo().findImplementations(staticPrefixType,
                    methodName, getTypes(arguments, services));
            if (imps.isEmpty()) {
                final KeYJavaType containerType = pm.getContainerType();
                if (containerType == null) {
                    throw new NullPointerException("no container type for " + pm);
                }
                imps = services.getJavaInfo().getKeYProgModelInfo().findImplementations(
                    containerType, methodName, getTypes(arguments, services));
            }
            if (imps.isEmpty()) {
                Type staticPrefix = staticPrefixType.getJavaType();
                if (staticPrefix instanceof ClassType && (((ClassType) staticPrefix).isInterface()
                        || ((ClassType) staticPrefix).isAbstract())) {
                    // no implementing sub type found
                    // insert mbs with interface type so that contracts are
                    // applicable
                    result = makeMbs(staticPrefixType, services);
                }
            } else {
                result = makeIfCascade(imps, services);
            }
        }
        if (result == null) {
            throw new NullPointerException("no implementation to dispatch to for " + methRef);
        }
        return result;
    }

    private static String requireMethodName(MethodReference mr) {
        final String name = mr.getName();
        if (name == null) {
            throw new NullPointerException("no method name in " + mr);
        }
        return name;
    }

    // ***************** Dynamic Binding Construction Utilities ***************

    private Statement makeMbs(KeYJavaType t, Services services) {
        Statement result;
        IProgramMethod meth = implementation(t, services);

        // Add a down cast if the programvariable is of a supertype
        // bugfix for #1226 (first bugfix was in expand, but moved here and
        // modified it to avoid incompleteness issues)
        if (!meth.isStatic()) {
            final ReferencePrefix invocationTarget = newContext;
            if (invocationTarget == null) {
                throw new NullPointerException("no invocation target for " + meth);
            }
            ReferencePrefix localContext = invocationTarget;
            final Expression newContextAsExp = (Expression) localContext;

            LocalVariableDeclaration castedThisVar = null;
            final KeYJavaType targetType = meth.getContainerType();
            if (targetType == null) {
                throw new NullPointerException("no container type for " + meth);
            }
            if (newContextAsExp.getKeYJavaType(services, execContext) != targetType) {
                castedThisVar = KeYJavaASTFactory.declare(
                    new ProgramElementName(services.getTermBuilder().newName("target")),
                    KeYJavaASTFactory.cast(newContextAsExp, targetType), new TypeRef(targetType));

                localContext = (ReferencePrefix) castedThisVar.getVariableSpecifications().get(0)
                        .getProgramVariable();
            }

            result = KeYJavaASTFactory.methodBody(pvar, localContext, meth, arguments);
            if (castedThisVar != null) {
                result = KeYJavaASTFactory.block(castedThisVar, result);
            }

        } else {
            result = KeYJavaASTFactory.methodBody(pvar,
                newContext, meth, arguments);
        }
        return result;

    }

    /**
     * Returns the method that an object of class {@code t} executes for the called method
     * {@code pm} (JLS 15.12.4.4). The classes from the declaring class of {@code pm} down to
     * {@code t} are visited in order. A method with the signature of {@code pm} declared in one of
     * them is selected if it overrides {@code pm} or a method selected before (JLS 8.4.8.1). It
     * overrides a method m if it is neither private nor static, and m is public or protected or
     * declared in the same package. If {@code t} is neither the declaring class of {@code pm} nor
     * one of its subclasses, the result is the method that the lookup in {@code t} finds. A
     * method declared in an interface is such a case.
     *
     * @param t the type of the receiver
     * @param services the services
     * @return the method that is executed
     */
    private IProgramMethod implementation(KeYJavaType t, Services services) {
        final JavaInfo javaInfo = services.getJavaInfo();
        final KeYJavaType declaring = pm.getContainerType();
        if (!isClass(t) || !isClass(java.util.Objects.requireNonNull(declaring))
                || !javaInfo.isSubtype(t, declaring)) {
            return getMethod(t, methRef, services);
        }
        // a class that is a supertype of the class t is t or one of its superclasses
        final List<KeYJavaType> chain = new ArrayList<>();
        for (KeYJavaType c = java.util.Objects.requireNonNull(t); !c.equals(declaring); c =
            java.util.Objects.requireNonNull(javaInfo.getSuperclass(c))) {
            chain.add(0, c);
        }
        final List<IProgramMethod> overridden = new ArrayList<>();
        overridden.add(pm);
        IProgramMethod result = pm;
        for (KeYJavaType c : chain) {
            final IProgramMethod m =
                javaInfo.getProgramMethod(c, pm.getName(), pm.getParamTypes(), c);
            if (m == null || !java.util.Objects.requireNonNull(m.getContainerType()).equals(c)
                    || m.isPrivate() || m.isStatic()) {
                continue;
            }
            for (IProgramMethod o : overridden) {
                if (o.isPublic() || o.isProtected()
                        || javaInfo.samePackage(c,
                            java.util.Objects.requireNonNull(o.getContainerType()))) {
                    result = m;
                    break;
                }
            }
            if (result == m) {
                overridden.add(m);
            }
        }
        return result;
    }

    /** Returns whether {@code type} is a class. An interface or an array type is no class. */
    private static boolean isClass(KeYJavaType type) {
        return type.getJavaType() instanceof ClassDeclaration;
    }

    private Expression makeIOf(Type t) {
        return KeYJavaASTFactory.instanceOf(
            (Expression) Objects.requireNonNull(newContext, "no receiver for the dispatch test"),
            (KeYJavaType) t);
    }

    /**
     * TODO
     *
     * @param imps TODO
     * @param services The Services object.
     * @return TODO
     */
    protected Statement makeIfCascade(ImmutableList<KeYJavaType> imps, Services services) {
        KeYJavaType currType = imps.head();
        if (imps.size() == 1) {
            return makeMbs(currType, services);
        } else {
            return KeYJavaASTFactory.ifElse(makeIOf(currType), makeMbs(currType, services),
                makeIfCascade(imps.tail(), services));
        }
    }

    private VariableSpecification[] createParamSpecs(Services services) {

        final MethodDeclaration methDecl = pm.getMethodDeclaration();
        if (methDecl == null) {
            throw new NullPointerException("no method declaration for " + pm);
        }
        int params = methDecl.getParameterDeclarationCount();
        VariableSpecification[] varSpecs = new VariableSpecification[params];
        for (int i = 0; i < params; i++) {
            ParameterDeclaration parDecl = methDecl.getParameterDeclarationAt(i);
            VariableSpecification originalSpec = parDecl.getVariableSpecification();
            final ProgramVariable originalParamVar =
                (ProgramVariable) originalSpec.getProgramVariable();

            final TypeReference typeRef = originalParamVar.getTypeReference();
            if (typeRef == null) {
                throw new NullPointerException("no type reference for " + originalParamVar);
            }
            final IProgramVariable paramVar = KeYJavaASTFactory.localVariable(services,
                originalParamVar.getProgramElementName().toString(), typeRef);

            // this condition checks whether this is the last formal parameter
            // and is used
            // in the context of a method with a variable number of args.
            // see makeVariableArgument below
            if (i == params - 1 && methDecl.isVarArgMethod()
                    && (methRef.getArguments().size() != params
                            || !assignmentCompatible(methRef.getArgumentAt(i),
                                originalSpec.getType(), services))) {
                // variable argument
                varSpecs[i] = KeYJavaASTFactory.variableSpecification(paramVar, 1,
                    makeVariableArgument(originalSpec), originalSpec.getType());
            } else {
                // normal argument
                varSpecs[i] = KeYJavaASTFactory.variableSpecification(paramVar,
                    originalSpec.getDimensions(), methRef.getArgumentAt(i), originalSpec.getType());
            }
        }
        return varSpecs;
    }

    /**
     * make an array out of a list of arguments to a method with variable arguments.
     *
     * <pre>
     * Quote JLS 15.12.4.2 Evaluate Arguments The process of evaluating of the
     * argument list differs, depending on whether the method being invoked is a
     * fixed arity method or a variable arity method (JLS 8.4.1).
     *
     * If the method being invoked is a variable arity method (JLS 8.4.1) m, it
     * necessarily has n>0 formal parameters. The final formal parameter of m
     * necessarily has type T[] for some T, and m is necessarily being invoked
     * with k0 actual argument expressions.
     *
     * If m is being invoked with kn actual argument expressions, or, if m is
     * being invoked with k=n actual argument expressions and the type of the
     * kth argument expression is not assignment compatible with T[], then the
     * argument list (e1, ... , en-1, en, ...ek) is evaluated as if it were
     * written as (e1, ..., en-1, new T[]{en, ..., ek}).
     * </pre>
     *
     * Thus, when the last formal parameter is reached and circumstances enforce wrapping arguments
     * in an array, this method creates the expected.
     *
     * @author MU
     * @since 2008-Mar
     *
     *        see examples/java_dl/java5/vararg.key for examples and tests.
     *
     * @param originalSpec the original sepcification of the formal paramater
     * @return an Newarray expression conglomerating all remaining arguments may be zero.
     */
    private Expression makeVariableArgument(VariableSpecification originalSpec) {

        final MethodDeclaration methDecl = pm.getMethodDeclaration();
        if (methDecl == null) {
            throw new NullPointerException("no method declaration for " + pm);
        }
        int params = methDecl.getParameterDeclarationCount();
        int args = methRef.getArguments().size();
        Expression[] exps = new Expression[args - params + 1];

        for (int i = 0; i < exps.length; i++) {
            exps[i] = methRef.getArgumentAt(params - 1 + i);
        }

        Type type = originalSpec.getType();

        // for some reason this does not work, but type itself is a KJT ???
        // KeYJavaType kjt = services.getJavaInfo().getKeYJavaType(type);
        KeYJavaType kjt = (KeYJavaType) type;
        final Type arrayType = kjt.getJavaType();
        if (arrayType == null) {
            throw new NullPointerException("no array type for " + kjt);
        }
        ArrayType arrayTy = (ArrayType) arrayType;

        TypeReference baseTyRef = arrayTy.getBaseType();

        ArrayInitializer arrayInit = KeYJavaASTFactory.arrayInitializer(exps, kjt);
        NewArray newArray = KeYJavaASTFactory.newArray(baseTyRef, 1, arrayInit, kjt);

        return newArray;
    }

    private Statement[] createParamAssignments(VariableSpecification[] specs) {
        final MethodDeclaration methDecl = pm.getMethodDeclaration();
        if (methDecl == null) {
            throw new NullPointerException("no method declaration for " + pm);
        }
        Statement[] paramDecl = new Statement[specs.length];
        for (int i = 0; i < specs.length; i++) {
            ParameterDeclaration parDecl = methDecl.getParameterDeclarationAt(i);
            final TypeReference typeRef = parDecl.getTypeReference();
            if (typeRef == null) {
                throw new NullPointerException("no type reference for " + parDecl);
            }
            paramDecl[i] = KeYJavaASTFactory.declare(parDecl.getModifiers(), typeRef, specs[i]);
        }
        return paramDecl;
    }

    private ImmutableList<Expression> getVariables(VariableSpecification[] varspecs) {
        Expression[] vars = new Expression[varspecs.length];
        for (int i = 0; i < varspecs.length; i++) {
            vars[i] = (Expression) varspecs[i].getProgramVariable();
        }
        return ImmutableList.of(vars);
    }

    /**
     * check whether an expression is assignment-compatible with the array over a type.
     *
     * Quoting JLS: 15.12.4.2 Evaluate Arguments
     *
     * "if m is being invoked with k=n actual argument expressions and the type of the kth argument
     * expression is not assignment compatible with T[], then the argument list"
     *
     * In the absence of autoboxing this is the case if the type is a subtype.
     *
     * @param exp expression to check
     * @param type type to check for
     * @return true iff exp is assign compatible with type
     */
    private boolean assignmentCompatible(Expression exp, Type type, Services services) {
        final KeYJavaType expKjt = exp.getKeYJavaType(services, execContext);
        if (expKjt == null) {
            throw new NullPointerException("no KeYJavaType for " + exp);
        }
        final Sort expSort = expKjt.getSort();
        if (expSort == null) {
            throw new NullPointerException("no sort for " + expKjt);
        }
        final Sort typeSort = ((KeYJavaType) type).getSort();
        if (typeSort == null) {
            throw new NullPointerException("no sort for " + type);
        }
        /* was: services.getJavaInfo().getKeYJavaType(type); */
        return expSort.extendsTrans(typeSort);
    }
}
