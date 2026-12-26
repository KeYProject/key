/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.smt.newsmt2;

import java.util.*;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.op.Quantifier;
import de.uka.ilkd.key.smt.SMTTranslationException;
import de.uka.ilkd.key.smt.newsmt2.SExpr.Type;

import org.key_project.logic.Term;
import org.key_project.logic.op.Operator;
import org.key_project.logic.op.QuantifiableVariable;
import org.key_project.logic.sort.Sort;
import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * This SMT translation handler takes care of quantifier formulas using existential or universal
 * quantifiers.
 *
 * It is non-trivial because triggers need to be dealt with and type guards must be added.
 *
 * @author Jonas Schiffl
 * @author Mattias Ulbrich
 */
@NullMarked
public class QuantifierHandler implements SMTHandler {

    private @Nullable Services services;

    @Override
    public void init(MasterHandler masterHandler, Services services,
            @Nullable Properties handlerSnippets, String[] handlerOptions) {
        this.services = services;
    }

    @Override
    public boolean canHandle(Operator op) {
        return op == Quantifier.ALL || op == Quantifier.EX;
    }

    @Override
    @SuppressWarnings("unchecked") // the bound-variable list cast relies on the quantifier term's
    // invariant that boundVars() contains QuantifiableVariable elements
    public SExpr handle(MasterHandler trans, Term term) throws SMTTranslationException {
        term = collectQuantifications(term);

        Services services = Objects.requireNonNull(this.services, "services");

        Set<Term> triggerTerms = new HashSet<>();
        collectTriggers(term, triggerTerms);

        Set<SExpr> triggers = new HashSet<>();
        for (Term triggerTerm : triggerTerms) {
            triggers.add(trans.translate(triggerTerm));
        }

        SExpr matrix = trans.translate(term.sub(0), Type.BOOL);
        List<SExpr> vars = new ArrayList<>();
        List<SExpr> typeGuards = new ArrayList<>();
        for (var bv : term.boundVars()) {
            Sort sort = bv.sort();
            String name = bv.name().toString();
            vars.add(LogicalVariableHandler.makeVarDecl(name, sort));
            if (!sort.equals(services.getTypeConverter().getIntegerLDT().targetSort())) {
                // Special casing integer quantification: Avoid conversion to "U".
                // Caution: Must be in sync with logical variable treatment.
                trans.addSort(sort);
                typeGuards.add(SExprs.instanceOf(
                    new SExpr(LogicalVariableHandler.VAR_PREFIX + name), SExprs.sortExpr(sort)));
            }
        }
        SExpr typeGuard = SExprs.and(typeGuards);
        String smtOp;
        Operator op = term.op();
        if (op == Quantifier.ALL) {
            smtOp = "forall";
            matrix = SExprs.imp(typeGuard, matrix);
        } else if (op == Quantifier.EX) {
            smtOp = "exists";
            typeGuards.add(matrix);
            matrix = SExprs.and(typeGuards);
        } else {
            throw new SMTTranslationException("Unknown quantifier " + op);
        }

        matrix = SExprs.patternSExpr(matrix, new ArrayList<>(triggers));

        return new SExpr(smtOp, Type.BOOL, new SExpr(vars), matrix);
    }

    private void collectTriggers(Term term, Set<Term> triggers) {
        if (((JTerm) term)
                .containsLabel(DefinedSymbolsHandler.TRIGGER_LABEL)) {
            triggers.add(term);
        }
        term.subs().forEach(x -> collectTriggers(x, triggers));
    }

    @SuppressWarnings("unchecked") // boundVars() is guaranteed to contain QuantifiableVariable
    // elements by the quantifier invariant
    private Term collectQuantifications(Term term) {
        final var type = term.op();
        assert type == Quantifier.ALL || type == Quantifier.EX;
        var current = (JTerm) term.sub(0);
        if (current.op() != type) {
            return term;
        }

        List<QuantifiableVariable> boundVars =
            (List<QuantifiableVariable>) term.boundVars().toList();
        while (current.op() == type) {
            boundVars.addAll(current.boundVars().toList());
            current = current.sub(0);
        }

        ImmutableList<JTerm> subs = ImmutableList.of(current);
        ImmutableList<QuantifiableVariable> bvars = ImmutableList.fromList(boundVars);
        return java.util.Objects.requireNonNull(services).getTermFactory().createTerm(type, subs,
            bvars, null);
    }

}
