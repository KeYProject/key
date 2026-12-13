/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.logic;

import java.util.Objects;

import de.uka.ilkd.key.logic.op.JModality;
import de.uka.ilkd.key.logic.op.Transformer;
import de.uka.ilkd.key.logic.op.UpdateApplication;
import de.uka.ilkd.key.logic.op.WarySubstOp;

import org.key_project.logic.op.QuantifiableVariable;
import org.key_project.util.collection.ImmutableList;
import org.key_project.util.collection.ImmutableSet;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

@NullMarked
public class WaryClashFreeSubst extends ClashFreeSubst {

    /** depth of recursion of the <code>apply</code> method */
    private int depth = 0;
    /** the formula should be prepended with a quantifier */
    private boolean createQuantifier = false;

    /**
     * variable with which the original variable should be substituted below modalities
     */
    private @Nullable QuantifiableVariable newVar = null;
    private @Nullable JTerm newVarTerm = null;

    /**
     * variables occurring within the original term and within the term to be substituted
     */
    private @Nullable ImmutableSet<QuantifiableVariable> warysvars = null;

    public WaryClashFreeSubst(QuantifiableVariable v, JTerm s, TermBuilder tb) {
        super(v, s, tb);
        warysvars = null;
    }

    /**
     * substitute <code>s</code> for <code>v</code> in <code>t</code>, avoiding collisions by
     * replacing bound variables in <code>t</code> if necessary.
     */
    @Override
    public JTerm apply(JTerm t) {
        JTerm res;

        if (depth == 0) {
            if (!getSubstitutedTerm().isRigid()) {
                findUsedVariables(t);
            }
        }

        ++depth;
        try {
            res = super.apply(t);
        } finally {
            --depth;
        }

        if (createQuantifier && depth == 0) {
            res = addWarySubst(res);
        }

        return res;
    }

    /**
     * Determine a set of variables that do already appear within <code>t</code> or the substituted
     * term, and whose names should not be used for free variables
     * <p>
     * The set of wary variables is initialized before the walk of the term below; the
     * dereferences of the (nullable) set field are suppressed with a scoped key.
     */
    @SuppressWarnings("nullness:dereference.of.nullable")
    private void findUsedVariables(JTerm t) {
        VariableCollectVisitor vcv;

        vcv = new VariableCollectVisitor();
        getSubstitutedTerm().execPostOrder(vcv);
        warysvars = vcv.vars();

        vcv = new VariableCollectVisitor();
        t.execPostOrder(vcv);
        warysvars = warysvars.union(vcv.vars());
    }

    /**
     * Create a new logic variable to be used for substitutions below modalities
     */
    private void createVariable() {
        if (!createQuantifier) {
            createQuantifier = true;

            if (getSubstitutedTerm().freeVars().contains(getVariable())) {
                // in this case one might otherwise get collisions, as the
                // substitution might be carried out partially within the scope
                // of the original substitution operator
                // createVariable is only reached on the non-rigid path, where
                // findUsedVariables has already populated warysvars
                newVar = newVarFor(getVariable(), Objects.requireNonNull(warysvars));
            } else {
                newVar = getVariable();
            }
            newVarTerm = tb.varOfQuantVar(newVar);
        }
    }

    /**
     * substitute <code>s</code> for <code>v</code> in <code>t</code>, avoiding collisions by
     * replacing bound variables in <code>t</code> if necessary. It is assumed, that <code>t</code>
     * contains a free occurrence of <code>v</code>.
     */
    @Override
    protected JTerm apply1(JTerm t) {
        // don't move to a different modality level
        if (!getSubstitutedTerm().isRigid()) {
            if (t.op() instanceof JModality) {
                return applyOnModality(t);
            }
            if (t.op() instanceof UpdateApplication) {
                return applyOnUpdate(t);
            }
        }
        if (t.op() instanceof Transformer) {
            return applyOnTransformer(t);
        }
        return super.apply1(t);
    }

    /**
     * Apply the substitution (that replaces a variable with a non-rigid term) on t, which has a
     * modality as top-level operator. This is done by creating a (top-level) existential
     * quantifier. This method is only called from <code>apply1</code> for substitutions with
     * non-rigid terms
     *
     * PRECONDITION: <code>warysvars != null</code>
     */
    private JTerm applyOnModality(JTerm t) {
        return applyBelowModality(t);
    }

    /**
     * Apply the substitution (that replaces a variable with a term) on t, which has a transformer
     * procedure as top-level operator. This is done by creating a (top-level) existential
     * quantifier. This method is only called from <code>apply1</code> for substitutions with
     * non-rigid terms
     *
     * PRECONDITION: <code>warysvars != null</code>
     */
    private JTerm applyOnTransformer(JTerm t) {
        return applyBelowTransformer(t);
    }

    /**
     * Apply the substitution (that replaces a variable with a non-rigid term) on t, which has an
     * update operator as top-level operator. This is done by creating a (top-level) existential
     * quantifier. This method is only called from <code>apply1</code> for substitutions with
     * non-rigid terms
     *
     * PRECONDITION: <code>warysvars != null</code>
     */
    private JTerm applyOnUpdate(JTerm t) {

        // only the last child is below the update
        final JTerm target = UpdateApplication.getTarget(t);
        if (!target.freeVars().contains(getVariable())) {
            return super.apply1(t);
        }

        final JTerm[] newSubterms = new JTerm[t.arity()];
        @SuppressWarnings({ "unchecked", "rawtypes" }) // generic array creation requires the raw
        // ImmutableList type; the element type is kept consistent by applyOnSubterm
        final ImmutableList<QuantifiableVariable>[] newBoundVars = new ImmutableList[t.arity()];

        final int targetPos = UpdateApplication.targetPos();
        for (int i = 0; i < t.arity(); i++) {
            if (i != targetPos) {
                applyOnSubterm(t, i, newSubterms, newBoundVars);
            }
        }

        newBoundVars[targetPos] = t.varsBoundHere(targetPos);
        final boolean addSubst = subTermChanges(t.varsBoundHere(targetPos), target);
        newSubterms[targetPos] = addSubst ? substWithNewVar(target) : target;

        // use the master createTerm, which declares the labels parameter
        // nullable (null means "no labels"); the JTerm[] overload does not
        return tb.tf().createTerm(t.op(), ImmutableList.asArray(newSubterms),
            getSingleArray(newBoundVars), null);
    }

    /**
     * Apply the substitution to a term/formula below a modality or update
     */
    private JTerm applyBelowModality(JTerm t) {
        return substWithNewVar(t);
    }

    /**
     * Apply the substitution to a term/formula below a transformer procedure
     */
    private JTerm applyBelowTransformer(JTerm t) {
        return substWithNewVar(t);
    }

    /**
     * Prepend the given term with a wary substitution (substituting <code>newVar</code> with
     * <code>getSubstitutedTerm()</code>)
     */
    private JTerm addWarySubst(JTerm t) {
        createVariable();
        // createVariable always assigns newVar before setting createQuantifier
        return tb.subst(WarySubstOp.SUBST, Objects.requireNonNull(newVar),
            getSubstitutedTerm(), t);
    }

    /**
     * Rename the original variable to be substituted to <code>newVar</code>
     */
    private JTerm substWithNewVar(JTerm t) {
        createVariable();
        // createVariable always assigns newVarTerm alongside newVar
        final ClashFreeSubst cfs =
            new ClashFreeSubst(getVariable(), Objects.requireNonNull(newVarTerm), tb);
        return cfs.apply(t);
    }
}
