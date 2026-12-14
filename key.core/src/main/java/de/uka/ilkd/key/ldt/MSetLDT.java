/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.ldt;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.abstraction.PrimitiveType;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.ast.expression.Operator;
import de.uka.ilkd.key.java.ast.expression.literal.EmptyMSetLiteral;
import de.uka.ilkd.key.java.ast.expression.literal.Literal;
import de.uka.ilkd.key.java.ast.reference.ExecutionContext;
import de.uka.ilkd.key.logic.GenericArgument;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.TermServices;
import de.uka.ilkd.key.logic.op.ParametricFunctionDecl;
import de.uka.ilkd.key.logic.op.ParametricFunctionInstance;
import de.uka.ilkd.key.logic.sort.ParametricSortInstance;

import org.key_project.logic.Name;
import org.key_project.logic.op.Function;
import org.key_project.logic.sort.Sort;
import org.key_project.util.ExtList;
import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.Nullable;

public final class MSetLDT extends ParametricLDT {

    public static final Name NAME = new Name("Mset");

    private final ParametricFunctionDecl msetRange;
    private final ParametricFunctionDecl msetEmpty;
    private final ParametricFunctionDecl msetSingle;
    private final ParametricFunctionDecl msetSum;
    private final Function msetCard;
    private final Function msetMul;

    public MSetLDT(TermServices services) {
        super(NAME, services);
        msetMul = addFunction(services, "msetMul");
        msetEmpty = addParametricFunction(services, "msetEmpty");
        msetSingle = addParametricFunction(services, "msetSingle");
        msetSum = addParametricFunction(services, "msetSum");
        msetCard = addFunction(services, "msetCard");
        msetRange = addParametricFunction(services, "msetRange");
    }

    public ParametricFunctionDecl getMsetRange() {
        return msetRange;
    }

    /**
     * Returns the range function instantiated for the given element sort.
     */
    public ParametricFunctionInstance getMsetRange(Sort elementSort, TermServices services) {
        return ParametricFunctionInstance.get(msetRange,
            ImmutableList.of(new GenericArgument(elementSort)), (Services) services);
    }

    public Function getMsetMul() {
        return msetMul;
    }

    public Function getMsetCard() {
        return msetCard;
    }

    public ParametricFunctionDecl getMsetEmpty() {
        return msetEmpty;
    }

    /**
     * Returns the empty multiset function instantiated for the given element sort.
     */
    public ParametricFunctionInstance getMsetEmpty(Sort elementSort, TermServices services) {
        return ParametricFunctionInstance.get(msetEmpty,
            ImmutableList.of(new GenericArgument(elementSort)), (Services) services);
    }

    public ParametricFunctionDecl getMsetSingle() {
        return msetSingle;
    }

    /**
     * Returns the singleton function instantiated for the given element sort.
     */
    public ParametricFunctionInstance getMsetSingle(Sort elementSort, TermServices services) {
        return ParametricFunctionInstance.get(msetSingle,
            ImmutableList.of(new GenericArgument(elementSort)), (Services) services);
    }

    public ParametricFunctionDecl getMsetSum() {
        return msetSum;
    }

    /**
     * Returns the multiset sum function instantiated for the given element sort.
     */
    public ParametricFunctionInstance getMsetSum(Sort elementSort, TermServices services) {
        return ParametricFunctionInstance.get(msetSum,
            ImmutableList.of(new GenericArgument(elementSort)), (Services) services);
    }

    /**
     * Returns the parametric multiset sort instantiated for the given element sort.
     */
    public ParametricSortInstance getMsetSort(Sort elementSort, Services services) {
        return ParametricSortInstance.get(targetSort(),
            ImmutableList.of(new GenericArgument(elementSort)), services);
    }

    /**
     * Returns a Java type for a multiset over the given element sort.
     */
    public KeYJavaType getMsetJavaType(Sort elementSort, Services services) {
        return new KeYJavaType(PrimitiveType.JAVA_MSET, getMsetSort(elementSort, services));
    }

    @Override
    public boolean isResponsible(Operator op, JTerm[] subs, Services services,
            ExecutionContext ec) {
        return false;
    }

    @Override
    public boolean isResponsible(Operator op, JTerm left, JTerm right, Services services,
            ExecutionContext ec) {
        return false;
    }

    @Override
    public boolean isResponsible(Operator op, JTerm sub, TermServices services,
            ExecutionContext ec) {
        return false;
    }

    @Override
    public JTerm translateLiteral(Literal lit, Services services) {
        assert lit instanceof EmptyMSetLiteral;
        return services.getTermBuilder().func(getMsetEmpty(JavaDLTheory.ANY, services));
    }

    @Override
    public @Nullable Function getFunctionFor(Operator op, Services services, ExecutionContext ec) {
        return null;
    }

    @Override
    public boolean hasLiteralFunction(Function f) {
        return f instanceof ParametricFunctionInstance pfi && pfi.getBase() == msetEmpty;
    }

    @Override
    public Expression translateTerm(JTerm t, ExtList children, Services services) {
        if (t.op() instanceof ParametricFunctionInstance pfi && pfi.getBase() == msetEmpty) {
            return EmptyMSetLiteral.INSTANCE;
        }
        assert false;
        return null;
    }
}
