/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.logic.op;

import java.util.Objects;

import de.uka.ilkd.key.java.*;
import de.uka.ilkd.key.java.ast.*;
import de.uka.ilkd.key.java.ast.abstraction.Constructor;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.declaration.*;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.ast.reference.MethodReference;
import de.uka.ilkd.key.java.ast.reference.ReferencePrefix;
import de.uka.ilkd.key.java.ast.reference.TypeRef;
import de.uka.ilkd.key.java.visitor.Visitor;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.JavaDLFieldNames;
import de.uka.ilkd.key.logic.ProgramElementName;
import de.uka.ilkd.key.logic.ProgramInLogic;
import de.uka.ilkd.key.rule.MatchConditions;
import de.uka.ilkd.key.speclang.ContractFactory;

import org.key_project.logic.sort.Sort;
import org.key_project.util.ExtList;
import org.key_project.util.collection.ImmutableList;
import org.key_project.util.collection.ImmutableSet;
import org.key_project.util.parsing.Position;

import org.jspecify.annotations.NonNull;
import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;


/**
 * The program method represents a (pure) method in the logic. In case of a non-static method the
 * first argument represents the object on which the method is invoked.
 * <p>
 * This data is used in
 * {@link de.uka.ilkd.key.speclang.QueryAxiom#getTaclets(ImmutableSet, Services)}.
 */
@NullMarked
public final class ProgramMethod extends ObserverFunction
        implements ProgramInLogic, IProgramMethod {

    /**
     * The referenced method.
     */
    private final MethodDeclaration method;
    /**
     * Return type of the method. Must not be null. Use KeYJavaType.VOID_TYPE for void methods.
     */
    private final KeYJavaType returnType;
    /**
     * Where the method is located in a .java file.
     */
    private final PositionInfo pi;

    // -------------------------------------------------------------------------
    // constructors
    // -------------------------------------------------------------------------
    public ProgramMethod(MethodDeclaration method, KeYJavaType container, KeYJavaType kjt,
            PositionInfo pi, final Sort heapSort) {
        this(method, container, kjt, pi, heapSort, 1);
    }

    public ProgramMethod(MethodDeclaration method, KeYJavaType container, KeYJavaType kjt,
            PositionInfo pi, Sort heapSort, int heapCount) {
        super(method.getProgramElementName().toString(), Objects.requireNonNull(kjt.getSort(),
            "no sort for the method's KeYJavaType"), kjt, heapSort, container, method.isStatic(),
            getParamTypes(method), heapCount, method.getStateCount());
        this.method = method;
        this.returnType = kjt;
        this.pi = pi;
    }

    // -------------------------------------------------------------------------
    // internal methods
    // -------------------------------------------------------------------------

    /**
     * Get the java types of the parameters required by the method md.
     *
     * @param md some method declaration
     * @return java types of the parameters required by md
     */
    private static ImmutableList<KeYJavaType> getParamTypes(MethodDeclaration md) {
        KeYJavaType[] result = new KeYJavaType[md.getParameterDeclarationCount()];
        for (int i = 0; i < result.length; i++) {
            result[i] = Objects.requireNonNull(
                md.getParameterDeclarationAt(i).getVariableSpecification().getProgramVariable()
                        .getKeYJavaType(),
                "no KeYJavaType for the parameter program variable");
        }
        return ImmutableList.of(result);
    }

    // -------------------------------------------------------------------------
    // public interface
    // -------------------------------------------------------------------------

    // convenience methods to access methods of the corresponding
    // MethodDeclaration
    // in a direct way

    @Override
    public MethodDeclaration getMethodDeclaration() {
        return method;
    }

    /*
     * (non-Javadoc)
     *
     * @see de.uka.ilkd.key.logic.op.IProgramMethod#getParameterType(int)
     */
    @Override
    public @Nullable KeYJavaType getParameterType(int i) {
        return method.getParameterDeclarationAt(i).getVariableSpecification().getProgramVariable()
                .getKeYJavaType();
    }

    /*
     * (non-Javadoc)
     *
     * @see de.uka.ilkd.key.logic.op.IProgramMethod#getBody()
     */
    @Override
    public @Nullable StatementBlock getBody() {
        return getMethodDeclaration().getBody();
    }

    @Override
    public SourceElement getFirstElement() {
        return this;
    }

    @Override
    public SourceElement getFirstElementIncludingBlocks() {
        return getFirstElement();
    }

    @Override
    public SourceElement getLastElement() {
        return this;
    }

    @Override
    public Comment[] getComments() {
        return method.getComments();
    }

    /**
     * calls the corresponding method of a visitor in order to perform some action/transformation on
     * this element
     *
     * @param v the Visitor
     */
    @Override
    public void visit(Visitor v) {
        v.performActionOnProgramMethod(this);
    }

    /**
     * Returns the start position of the primary token of this element. To get the start position of
     * the syntactical first token, call the corresponding method of <CODE>getFirstElement()</CODE>.
     *
     * @return the start position of the primary token.
     */
    @Override
    public Position getStartPosition() {
        return pi.getStartPosition();
    }

    /**
     * Returns the end position of the primary token of this element. To get the end position of the
     * syntactical first token, call the corresponding method of <CODE>getLastElement()</CODE>.
     *
     * @return the end position of the primary token.
     */
    @Override
    public Position getEndPosition() {
        return pi.getEndPosition();
    }

    @Override
    public PositionInfo getPositionInfo() {
        return pi;
    }

    /**
     * Test whether the declaration is private.
     */
    @Override
    public boolean isPrivate() {
        return method.isPrivate();
    }

    /**
     * Test whether the declaration is protected.
     */
    @Override
    public boolean isProtected() {
        return method.isProtected();
    }

    /**
     * Test whether the declaration is public.
     */
    @Override
    public boolean isPublic() {
        return method.isPublic();
    }

    /*
     * (non-Javadoc)
     *
     * @see de.uka.ilkd.key.logic.op.IProgramMethod#isConstructor()
     */
    @Override
    public boolean isConstructor() {
        return method instanceof Constructor;
    }

    /*
     * (non-Javadoc)
     *
     * @see de.uka.ilkd.key.logic.op.IProgramMethod#isModel()
     */
    @Override
    public boolean isModel() {
        return method.isModel();
    }

    /**
     * Test whether the declaration is strictfp.
     */
    @Override
    public boolean isStrictFp() {
        return method.isStrictFp();
    }

    /*
     * (non-Javadoc)
     *
     * @see de.uka.ilkd.key.logic.op.IProgramMethod#isVoid()
     */
    @Override
    public boolean isVoid() {
        return returnType == KeYJavaType.VOID_TYPE && !isConstructor();
    }

    @Override
    public @NonNull ImmutableList<Modifier> getModifiers() {
        return method.getModifiers();
    }

    @Override
    public int getChildCount() {
        return 0;
    }

    @Override
    // getChildAt never yields a child (getChildCount()==0); honest @Nullable conflicts with the
    // @NonNull NonTerminalProgramElement base — base widening deferred to the getChildAt-base item
    // (see progress ledger)
    @SuppressWarnings({ "nullness:override.return.invalid", "NullAway" })
    public @Nullable ProgramElement getChildAt(int i) {
        return null;
    }

    @Override
    public boolean equals(@Nullable Object obj) {
        if (!(obj instanceof IProgramMethod ipm)) {
            return false;
        }

        return method == ipm.getMethodDeclaration();
    }

    @Override
    public int hashCode() {
        return method.hashCode();
    }

    @Deprecated
    public KeYJavaType getKJT() {
        return returnType;
    }

    /*
     * (non-Javadoc)
     *
     * @see de.uka.ilkd.key.logic.op.IProgramMethod#getReturnType()
     */
    @Override
    public KeYJavaType getReturnType() {
        return returnType;
    }

    @Override
    public Expression convertToProgram(JTerm t, ExtList l) {
        ProgramElement called;
        if (isStatic()) {
            called = new TypeRef(getContainerType());
        } else {
            called = (ProgramElement) l.get(0);
            l.remove(0);
        }
        return new MethodReference(l, getProgramElementName(), (ReferencePrefix) called);
    }

    /*
     * (non-Javadoc)
     *
     * @see de.uka.ilkd.key.logic.op.IProgramMethod#getProgramElementName()
     */
    @Override
    public ProgramElementName getProgramElementName() {
        return getMethodDeclaration().getProgramElementName();
    }

    /*
     * (non-Javadoc)
     *
     * @see de.uka.ilkd.key.logic.op.IProgramMethod#getUniqueName()
     */
    @Override
    public String getUniqueName() {
        return getName() + "_"
            + Math.abs(ContractFactory
                    .generateContractTypeName("", getContainerType(), this, getContainerType())
                    .hashCode());
    } // Included HashCode to make IF-Predicates unique and still reproducible

    /*
     * (non-Javadoc)
     *
     * @see de.uka.ilkd.key.logic.op.IProgramMethod#getFullName()
     */
    @Override
    public String getFullName() {
        return getMethodDeclaration().getFullName();
    }

    /*
     * (non-Javadoc)
     *
     * @see de.uka.ilkd.key.logic.op.IProgramMethod#getName()
     */
    @Override
    public String getName() {
        return getMethodDeclaration().getName();
    }

    /*
     * (non-Javadoc)
     *
     * @see de.uka.ilkd.key.logic.op.IProgramMethod#isAbstract()
     */
    @Override
    public boolean isAbstract() {
        return getMethodDeclaration().isAbstract();
    }

    /*
     * (non-Javadoc)
     *
     * @see de.uka.ilkd.key.logic.op.IProgramMethod#isImplicit()
     */
    @Override
    public boolean isImplicit() {
        return getName().startsWith(JavaDLFieldNames.IMPLICIT_NAME_PREFIX + "");
    }

    /*
     * (non-Javadoc)
     *
     * @see de.uka.ilkd.key.logic.op.IProgramMethod#isNative()
     */
    @Override
    public boolean isNative() {
        return getMethodDeclaration().isNative();
    }

    /*
     * (non-Javadoc)
     *
     * @see de.uka.ilkd.key.logic.op.IProgramMethod#isFinal()
     */
    @Override
    public boolean isFinal() {
        return getMethodDeclaration().isFinal();
    }

    /*
     * (non-Javadoc)
     *
     * @see de.uka.ilkd.key.logic.op.IProgramMethod#isSynchronized()
     */
    @Override
    public boolean isSynchronized() {
        return getMethodDeclaration().isSynchronized();
    }

    /*
     * (non-Javadoc)
     *
     * @see de.uka.ilkd.key.logic.op.IProgramMethod#getThrown()
     */
    @Override
    public @Nullable Throws getThrown() {
        return getMethodDeclaration().getThrown();
    }

    /*
     * (non-Javadoc)
     *
     * @see de.uka.ilkd.key.logic.op.IProgramMethod#getParameterDeclarationAt(int)
     */
    @Override
    public ParameterDeclaration getParameterDeclarationAt(int index) {
        return getMethodDeclaration().getParameterDeclarationAt(index);
    }

    /*
     * (non-Javadoc)
     *
     * @see de.uka.ilkd.key.logic.op.IProgramMethod#getVariableSpecification(int)
     */
    @Override
    public VariableSpecification getVariableSpecification(int index) {
        return method.getParameterDeclarationAt(index).getVariableSpecification();
    }

    /*
     * (non-Javadoc)
     *
     * @see de.uka.ilkd.key.logic.op.IProgramMethod#getParameterDeclarationCount()
     */
    @Override
    public int getParameterDeclarationCount() {
        return getMethodDeclaration().getParameterDeclarationCount();
    }

    /*
     * (non-Javadoc)
     *
     * @see de.uka.ilkd.key.logic.op.IProgramMethod#getParameters()
     */
    @Override
    public ImmutableList<ParameterDeclaration> getParameters() {
        return getMethodDeclaration().getParameters();
    }

    @Override
    public @Nullable MatchConditions match(SourceData source, MatchConditions matchCond) {
        final ProgramElement src = source.getSource();
        if (src == this) {
            source.next();
            return matchCond;
        } else {
            return null;
        }
    }

    @Override
    public ImmutableList<LocationVariable> collectParameters() {
        ImmutableList<LocationVariable> paramVars = ImmutableList.nil();
        int numParams = getParameterDeclarationCount();
        for (int i = numParams - 1; i >= 0; i--) {
            ParameterDeclaration pd = getParameterDeclarationAt(i);
            IProgramVariable paramProgVar = pd.getVariableSpecification().getProgramVariable();
            assert paramProgVar instanceof LocationVariable
                    : "Parameter declaration expected to be location var!";
            LocationVariable paramLocVar = (LocationVariable) paramProgVar;
            paramVars = paramVars.prepend(paramLocVar);
        }
        return paramVars;
    }
}
