/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.smt.newsmt2;

import java.util.*;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.ldt.IntegerLDT;
import de.uka.ilkd.key.smt.SMTTranslationException;
import de.uka.ilkd.key.smt.newsmt2.SExpr.Type;
import de.uka.ilkd.key.smt.newsmt2.SMTHandlerProperty.BooleanProperty;

import org.key_project.logic.Term;
import org.key_project.logic.op.Function;
import org.key_project.logic.op.Operator;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * This SMT translation handler takes care of integer expressions.
 *
 * This includes the unary and binary integer operations and relational operations.
 *
 * @author Jonas Schiffl
 */
@NullMarked
public class IntegerOpHandler implements SMTHandler {

    /** to indicate that an expression holds a value of type Int. */
    public static final Type INT = new Type("Int", "i2u", "u2i");

    public static final SMTHandlerProperty.BooleanProperty PROPERTY_PRESBURGER =
        new BooleanProperty("Presburger", "Limit arithmetics to Presburger arithmetic (LIA)",
            "Some tools only support linear arithmetic, others "
                + "may handle this more efficiently.");

    private final Map<Operator, String> supportedOperators = new HashMap<>();
    private final Set<Operator> predicateOperators = new HashSet<>();
    private @Nullable Function mul;
    private boolean limitedToPresbuger;
    private @Nullable IntegerLDT integerLDT;

    @Override
    public void init(MasterHandler masterHandler, Services services,
            @Nullable Properties handlerSnippets, String[] handlerOptions) {
        supportedOperators.clear();
        // the local keeps the LDT reference non-null for the rest of this method
        final IntegerLDT integerLDT = services.getTypeConverter().getIntegerLDT();
        this.integerLDT = integerLDT;

        supportedOperators.put(integerLDT.getAdd(), "+");
        mul = integerLDT.getMul();
        supportedOperators.put(mul, "*");
        supportedOperators.put(integerLDT.getSub(), "-");
        supportedOperators.put(integerLDT.getDiv(), "div");
        supportedOperators.put(integerLDT.getMod(), "mod");
        supportedOperators.put(integerLDT.getNeg(), "-");

        supportedOperators.put(integerLDT.getLessOrEquals(), "<=");
        predicateOperators.add(integerLDT.getLessOrEquals());
        supportedOperators.put(integerLDT.getLessThan(), "<");
        predicateOperators.add(integerLDT.getLessThan());
        supportedOperators.put(integerLDT.getGreaterOrEquals(), ">=");
        predicateOperators.add(integerLDT.getGreaterOrEquals());
        supportedOperators.put(integerLDT.getGreaterThan(), ">");
        predicateOperators.add(integerLDT.getGreaterThan());

        // the master always loads the snippets for every handler
        masterHandler.addDeclarationsAndAxioms(
            Objects.requireNonNull(handlerSnippets, "handler snippets"));

        // sort_int is defined here, declare it as already defined
        masterHandler.addKnownSymbol("sort_int");
        masterHandler.addSort(integerLDT.targetSort());

        this.limitedToPresbuger = Objects.requireNonNull(
            PROPERTY_PRESBURGER.get(masterHandler.getTranslationState()), "presburger property");
    }

    @Override
    public boolean canHandle(Operator op) {
        return supportedOperators.containsKey(op);
    }

    @Override
    public Capability canHandle(Term term) {
        Operator op = term.op();
        if (!supportedOperators.containsKey(op)) {
            return Capability.UNABLE;
        }

        if (!limitedToPresbuger || op != mul) {
            return Capability.YES_THIS_OPERATOR;
        }

        if (!isIntLiteral(term.sub(0))) {
            isIntLiteral(term.sub(1));
        }

        return Capability.YES_THIS_INSTANCE;
    }

    private boolean isIntLiteral(Term term) {
        final IntegerLDT integerLDT = Objects.requireNonNull(this.integerLDT, "integer LDT");
        return term.op() == integerLDT.getNumberSymbol() && integerLDT.isNumberLiteral(term.sub(0));
    }

    @Override
    public SExpr handle(MasterHandler trans, Term term) throws SMTTranslationException {
        List<SExpr> children = trans.translate(term.subs(), INT);
        Operator op = term.op();
        String smtOp = supportedOperators.get(op);
        assert smtOp != null;

        Type resultType;
        if (predicateOperators.contains(op)) {
            resultType = Type.BOOL;
        } else {
            resultType = INT;
        }

        // canHandle guarantees that op is a supported operator
        return new SExpr(Objects.requireNonNull(smtOp, "operator not supported"), resultType,
            children);
    }

    /*
     * There is a switch for limiting to presburger arithmetic.
     */
    @Override
    public List<SMTHandlerProperty<?>> getProperties() {
        return List.of(PROPERTY_PRESBURGER);
    }

}
