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
import de.uka.ilkd.key.java.ast.StatementBlock;
import de.uka.ilkd.key.java.ast.abstraction.ArrayType;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.declaration.ClassDeclaration;
import de.uka.ilkd.key.java.ast.declaration.MethodDeclaration;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.ast.expression.operator.New;
import de.uka.ilkd.key.java.ast.expression.operator.NewArray;
import de.uka.ilkd.key.java.ast.reference.ExecutionContext;
import de.uka.ilkd.key.java.ast.statement.MethodBodyStatement;
import de.uka.ilkd.key.java.transformations.pipeline.PipelineConstants;
import de.uka.ilkd.key.logic.op.IProgramMethod;
import de.uka.ilkd.key.logic.op.ProgramVariable;
import de.uka.ilkd.key.rule.inst.SVInstantiations;

import org.key_project.logic.Name;
import org.key_project.logic.op.sv.SchemaVariable;
import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * The constructor call meta construct is used to handle a allocation expression like
 * <code>new Class(...)</code>. Thereby it replaces the allocation expression by a method reference
 * to an implict method called <code>&lt;init&gt;</code> that is mainly the constructor but in its
 * normalform.
 */
@TransformerMeta(name = "#constructorCall")
@NullMarked
public class ConstructorCall extends ProgramTransformer {

    private static final String CONSTRUCTOR_CALL = "#constructorCall";

    // @ invariant (newObjectSV == null) != (newObjectVar == null);
    private final @Nullable SchemaVariable newObjectSV;
    private final @Nullable ProgramVariable newObjectVar;

    /** The called constructor, or null if the class instance creation expression determines it. */
    private final @Nullable IProgramMethod constructor;

    /**
     * @param name
     *        Constructor Name.
     * @param newObjectSV
     *        The {@link SchemaVariable}
     * @param consRef
     *        The constructor reference.
     */
    protected ConstructorCall(Name name, SchemaVariable newObjectSV, ProgramElement consRef) {
        super(name, consRef);
        this.newObjectSV = newObjectSV;
        newObjectVar = null;
        constructor = null;
    }

    @Override
    public ImmutableList<ProgramElement> getArguments() {
        return newObjectSV == null ? ImmutableList.of(body())
                : ImmutableList.of((ProgramElement) newObjectSV, body());
    }

    /**
     * creates the metaconstruct
     *
     * @param newObjectSV
     *        TODO
     * @param consRef
     *        TODO
     */
    public ConstructorCall(SchemaVariable newObjectSV, ProgramElement consRef) {
        this(new Name(CONSTRUCTOR_CALL), newObjectSV, consRef);
    }

    /**
     * Used to programmatically produce the call of a given constructor. There is no schema variable
     * instantiation, since we have a concrete variable.
     */
    private ConstructorCall(ProgramVariable pv, New n, IProgramMethod constructor) {
        super(new Name(CONSTRUCTOR_CALL), n);
        newObjectSV = null;
        newObjectVar = pv;
        this.constructor = constructor;
    }

    /**
     * Returns the statements of a proof obligation that execute a constructor for an allocated
     * object: the call of the constructor and the assignment that marks the object as initialized.
     * The proof obligation is about this constructor. It is called without a lookup, and its
     * access does not matter.
     *
     * @param object the variable that holds the allocated object
     * @param creation the class instance creation expression with the arguments of the constructor
     * @param constructor the constructor
     * @param services the services
     * @return the statements
     */
    public static StatementBlock execute(ProgramVariable object, New creation,
            IProgramMethod constructor, Services services) {
        final SVInstantiations svInst = SVInstantiations.EMPTY_SVINSTANTIATIONS;
        return new StatementBlock(
            (Statement) new ConstructorCall(object, creation, constructor)
                    .transform(creation, services, svInst)[0],
            (Statement) new PostWork(object).transform(object, services, svInst)[0]);
    }

    /*
     * The method is optimized in the sense that instead of returning
     * <code>newObject.$init(args);</code> a statementblock is returned which evaluates the
     * constructor's arguments and inserts a method body statement rather than the method call which
     * avoids unneccessary proof branches. As <code>newObject</code> can never be <code>null</code>
     * no null pointer check is necessary.
     */
    @Override
    public ProgramElement[] transform(ProgramElement pe, Services services,
            SVInstantiations svInst) {

        final New constructorReference = (New) pe;
        final KeYJavaType classType = Objects.requireNonNull(
            constructorReference.getTypeReference().getKeYJavaType(),
            "no KeYJavaType for type reference " + constructorReference.getTypeReference());

        if (!(classType.getJavaType() instanceof ClassDeclaration)) {
            // no implementation available
            return new ProgramElement[] { pe };
        }

        final List<Statement> stmnts =
            constructorCallSequence(constructorReference, classType, svInst, services);

        return new ProgramElement[] { KeYJavaASTFactory.block(stmnts) };
    }

    /**
     * returns a sequence of statements modelling the Java constructor call semantics explicitly
     */
    // EISOP: this legacy code path carries null in slots declared non-null
    @SuppressWarnings("argument.type.incompatible")
    protected List<Statement> constructorCallSequence(final New constructorReference,
            final KeYJavaType classType, SVInstantiations svInst, Services services) {
        assert (newObjectVar == null) != (newObjectSV == null);

        final ProgramVariable newObject = Objects.requireNonNull(newObjectSV == null
                ? newObjectVar
                : (ProgramVariable) svInst.getInstantiation(newObjectSV),
            "no new object variable for " + constructorReference);
        final ExecutionContext ec = svInst.getExecutionContext();
        final ImmutableList<Expression> arguments = constructorReference.getArguments();
        final ArrayList<Statement> evaluatedArgs = new ArrayList<>();
        final ArrayList<ProgramVariable> argumentVariables = new ArrayList<>();
        final ProgramVariable enclosingThisField = services.getJavaInfo()
                .getAttribute(PipelineConstants.IMPLICIT_ENCLOSING_THIS, classType);
        if (enclosingThisField != null) {
            Expression enclosingThis =
                (Expression) (constructorReference.getReferencePrefix() instanceof Expression
                        ? constructorReference.getReferencePrefix()
                        : services.getTypeConverter().convertToProgramElement(
                            java.util.Objects.requireNonNull(services.getTypeConverter()
                                    .findThisForMemberClass(classType,
                                        java.util.Objects.requireNonNull(ec)))));
            argumentVariables
                    .add(EvaluateArgs.evaluate(enclosingThis, evaluatedArgs, services, ec));
        }
        for (Expression argument : arguments) {
            argumentVariables.add(EvaluateArgs.evaluate(argument, evaluatedArgs, services, ec));
        }
        final IProgramMethod init = constructor != null
                ? services.getJavaInfo().getNormalForm(constructor)
                : calledNormalForm(classType,
                    argumentVariables.stream().map(ProgramVariable::getKeYJavaType).toList(), ec,
                    services);
        final List<ProgramVariable> initArguments =
            variableArityArguments(java.util.Objects.requireNonNull(init), argumentVariables,
                evaluatedArgs, services, ec);
        final MethodBodyStatement mbs =
            KeYJavaASTFactory.methodBody(null, newObject, java.util.Objects.requireNonNull(init),
                initArguments.toArray(new ProgramVariable[0]));
        // the assignment statements + the method body statement +
        // <allocateArea> for memory areas

        final ArrayList<Statement> stmnts = new ArrayList<>(evaluatedArgs);

        stmnts.add(mbs);

        return stmnts;
    }


    /**
     * Returns the normal form of the constructor that a class instance creation expression calls.
     *
     * @param classType the class of the created object
     * @param argumentTypes the types of the arguments of the normal form
     * @param ec the execution context of the expression
     * @param services the services
     * @return the normal form
     * @throws IllegalStateException if no accessible constructor is applicable; this is a
     *         compile-time error in Java (JLS 15.9.3)
     */
    private static IProgramMethod calledNormalForm(KeYJavaType classType,
            List<KeYJavaType> argumentTypes, @Nullable ExecutionContext ec, Services services) {
        final JavaInfo javaInfo = services.getJavaInfo();
        final KeYJavaType caller = javaInfo.getContainingClass(ec);
        final IProgramMethod init =
            javaInfo.getNormalFormOfInstanceCreation(classType, argumentTypes, caller);
        if (init != null) {
            return init;
        }
        throw new IllegalStateException("No constructor of " + classType.getFullName()
            + " is applicable to the argument types "
            + argumentTypes.stream().map(KeYJavaType::getFullName).toList()
            + " and accessible from "
            + (caller.equals(javaInfo.getContainingClass(null))
                    ? "the program of a problem, which is code of a class in the unnamed package"
                    : caller.getFullName())
            + " (JLS 15.9.3, 6.6.1).");
    }

    /**
     * Returns the arguments of a call of {@code init}. For a variable arity method the trailing
     * arguments are collected in an array (JLS 15.12.4.2). The array is evaluated into a new
     * variable, whose declaration is appended to {@code evaluated}.
     *
     * @param init the called normal form of a constructor
     * @param arguments the variables that hold the evaluated arguments
     * @param evaluated the statements that evaluate the arguments
     * @param services the services
     * @param ec the execution context
     * @return the arguments of the call
     */
    private static List<ProgramVariable> variableArityArguments(IProgramMethod init,
            List<ProgramVariable> arguments, List<Statement> evaluated, Services services,
            @Nullable ExecutionContext ec) {
        final MethodDeclaration declaration = init.getMethodDeclaration();
        final int params =
            java.util.Objects.requireNonNull(declaration).getParameterDeclarationCount();
        if (!declaration.isVarArgMethod()) {
            return arguments;
        }
        final KeYJavaType arrayType =
            (KeYJavaType) declaration.getParameterDeclarationAt(params - 1)
                    .getVariableSpecification()
                    .getType();
        if (arguments.size() == params && java.util.Objects.requireNonNull(
            java.util.Objects.requireNonNull(arguments.get(params - 1).getKeYJavaType())
                    .getSort())
                .extendsTrans(java.util.Objects.requireNonNull(
                    java.util.Objects.requireNonNull(arrayType).getSort()))) {
            return arguments;
        }
        final Expression[] elements =
            arguments.subList(params - 1, arguments.size()).toArray(new Expression[0]);
        final NewArray array = KeYJavaASTFactory.newArray(
            java.util.Objects.requireNonNull(((ArrayType) arrayType.getJavaType())).getBaseType(),
            1,
            KeYJavaASTFactory.arrayInitializer(elements, arrayType), arrayType);
        final List<ProgramVariable> result = new ArrayList<>(arguments.subList(0, params - 1));
        result.add(EvaluateArgs.evaluate(array, evaluated, services, ec));
        return result;
    }
}
