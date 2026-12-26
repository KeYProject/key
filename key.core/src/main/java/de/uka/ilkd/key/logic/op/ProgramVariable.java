/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.logic.op;

import java.util.Objects;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.*;
import de.uka.ilkd.key.java.ast.abstraction.ArrayType;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.abstraction.Type;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.ast.reference.*;
import de.uka.ilkd.key.java.visitor.Visitor;
import de.uka.ilkd.key.ldt.JavaDLTheory;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.JavaDLFieldNames;
import de.uka.ilkd.key.logic.ProgramElementName;
import de.uka.ilkd.key.logic.ProgramInLogic;
import de.uka.ilkd.key.rule.MatchConditions;

import org.key_project.logic.SyntaxElement;
import org.key_project.logic.op.ParsableVariable;
import org.key_project.logic.sort.Sort;
import org.key_project.util.ExtList;
import org.key_project.util.parsing.Position;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

/**
 * The objects of this class represent program variables and program constants (resulting from
 * static final declarations in programs; TODO: it is weird that constants are a special case of
 * variables).
 * <br>
 * Additionally, as a legacy of the past, the RecodeR front end of KeY still creates objects of this
 * class also for fields (aka. attributes, member variables), even though theoretically, these are
 * *not* program variables (not any more)! Such fake "program variables" can be recognized by the
 * fact that calling isMember() on them returns true. Thus, they must never occur in actual proofs.
 * The method HeapLDT.getFieldSymbolForPV() serves to convert such fake program variables to the
 * appropriate constant symbols.
 */
@NullMarked
public abstract class ProgramVariable extends JAbstractSortedOperator
        implements Expression, ReferencePrefix, IProgramVariable,
        ParsableVariable, ReferenceSuffix, ProgramInLogic {
    public static final Logger LOGGER = LoggerFactory.getLogger(ProgramVariable.class);

    private final @Nullable TypeReference type;
    private final boolean isStatic;
    private final boolean isModel;
    private final boolean isGhost;
    private final boolean isFinal;

    // the type where this program variable is declared if and only if
    // the program variable denotes a field
    private final @Nullable KeYJavaType containingType;

    /**
     * Creates a new program variable. The sanity-check asserts below call {@link #sort()} on
     * {@code this} while the receiver is still under initialization (EISOP initialization
     * check); safe here because the sort/type fields were assigned earlier in this constructor,
     * suppressed with a scoped key. A {@code null} {@code s} is tolerated and the sort is then
     * derived from the type reference; the fallback may still resolve to {@code null} and is
     * passed on to the super class field as in main (EISOP/NullAway suppression).
     */
    @SuppressWarnings({ "NullAway", "method.invocation.invalid" })
    protected ProgramVariable(ProgramElementName name, @Nullable Sort s, @Nullable TypeReference t,
            @Nullable KeYJavaType containingType, boolean isStatic, boolean isModel,
            boolean isGhost,
            boolean isFinal) {
        super(name, s == null
                ? Objects.requireNonNull(
                    Objects.requireNonNull(
                        Objects.requireNonNull(t, "program variable type").getKeYJavaType(),
                        "type has no KeYJavaType").getSort(),
                    "type has no sort")
                : s,
            false);
        this.type = t;
        this.containingType = containingType;
        this.isStatic = isStatic;
        this.isModel = isModel;
        this.isGhost = isGhost;
        assert !(isModel && isGhost) : "Program variable cannot be model and ghost";
        this.isFinal = isFinal;

        assert sort() != JavaDLTheory.FORMULA;
        assert sort() != JavaDLTheory.UPDATE;
    }

    protected ProgramVariable(ProgramElementName name, @Nullable Sort s, @Nullable TypeReference t,
            @Nullable KeYJavaType containingType, boolean isStatic, boolean isModel,
            boolean isGhost) {
        this(name, s, t, containingType, isStatic, isModel, isGhost, false);
    }


    /** @return name of the ProgramVariable */
    public ProgramElementName getProgramElementName() {
        return (ProgramElementName) name();
    }


    /**
     * returns true iff the program variable has been declared as static
     */
    public boolean isStatic() {
        return isStatic;
    }


    /**
     * returns true iff the program variable has been declared as model
     */
    public boolean isModel() {
        return isModel;
    }

    /**
     * returns true if the program variable has been declared as ghost
     */
    public boolean isGhost() {
        return isGhost;
    }


    /**
     * returns true iff the program variable has been declared as final
     */
    public boolean isFinal() {
        return isFinal;
    }


    /**
     * returns true iff the program variable is a member
     */
    public boolean isMember() {
        return containingType != null;
    }


    /**
     * returns the KeYJavaType where the program variable is declared or null if the program
     * variable denotes not a field
     */
    public @Nullable KeYJavaType getContainerType() {
        return containingType;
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
        return new Comment[0];
    }


    @Override
    public void visit(Visitor v) {
        v.performActionOnProgramVariable(this);
    }


    @Override
    public Position getStartPosition() {
        return Position.UNDEFINED;
    }


    @Override
    public Position getEndPosition() {
        return Position.UNDEFINED;
    }


    @Override
    public PositionInfo getPositionInfo() {
        return PositionInfo.UNDEFINED;
    }

    @Override
    public @Nullable TypeReference getTypeReference() {
        return type;
    }

    @Override
    public @Nullable KeYJavaType getKeYJavaType() {
        return type != null ? type.getKeYJavaType() : null;
    }


    @Override
    public @Nullable KeYJavaType getKeYJavaType(Services javaServ) {
        return getKeYJavaType();
    }

    @Override
    public @Nullable KeYJavaType getKeYJavaType(Services javaServ, @Nullable ExecutionContext ec) {
        return getKeYJavaType();
    }


    /**
     * We do not have a prefix, so fake it! This way we implement ReferencePrefix
     *
     * @author VK
     */
    @Override
    public @Nullable ReferencePrefix getReferencePrefix() {
        return null;
    }

    @Override
    public Expression convertToProgram(JTerm t, ExtList l) {
        if (isStatic()) {
            return new FieldReference(this,
                new TypeRef(Objects.requireNonNull(getContainerType(),
                    "containing type of static field")));
        } else {
            return this;
        }
    }


    public String proofToString() {
        final KeYJavaType kt =
            Objects.requireNonNull(getKeYJavaType(), "no type for program variable");
        final Type javaType = kt.getJavaType();
        final String typeName;
        if (javaType instanceof ArrayType) {
            typeName = ((ArrayType) javaType).getAlternativeNameRepresentation();
        } else if (javaType != null) {
            typeName = javaType.getFullName();
        } else {
            typeName = Objects.requireNonNull(kt.getSort(), "no sort for program variable")
                    .name().toString();
        }
        return typeName + " " + name() + ";\n";
    }


    public boolean isImplicit() {
        return JavaDLFieldNames.isImplicit(getProgramElementName());
    }


    @Override
    public @Nullable MatchConditions match(SourceData source, MatchConditions matchCond) {
        final ProgramElement src = source.getSource();
        source.next();
        if (src == this) {
            return matchCond;
        } else {
            return null;
        }
    }

    @Override
    public int getChildCount() {
        return 0;
    }

    @Override
    public SyntaxElement getChild(int n) {
        throw new IndexOutOfBoundsException(
            "Program variable " + name() + " does not have children");
    }
}
