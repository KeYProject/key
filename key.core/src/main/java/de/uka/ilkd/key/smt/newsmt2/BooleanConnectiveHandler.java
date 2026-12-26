/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.smt.newsmt2;

import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Properties;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.ldt.BooleanLDT;
import de.uka.ilkd.key.logic.op.Equality;
import de.uka.ilkd.key.logic.op.Junctor;
import de.uka.ilkd.key.smt.SMTTranslationException;
import de.uka.ilkd.key.smt.newsmt2.SExpr.Type;

import org.key_project.logic.Term;
import org.key_project.logic.op.Operator;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * This SMT translation handler takes care of the builtin Boolean connectives.
 *
 * @author Jonas Schiffl
 */
@NullMarked
public class BooleanConnectiveHandler implements SMTHandler {

    private final Map<Operator, String> supportedOperators = new HashMap<>();
    {
        supportedOperators.put(Junctor.AND, "and");
        supportedOperators.put(Junctor.OR, "or");
        supportedOperators.put(Junctor.IMP, "=>");
        supportedOperators.put(Junctor.NOT, "not");
        supportedOperators.put(Junctor.FALSE, "false");
        supportedOperators.put(Junctor.TRUE, "true");
        supportedOperators.put(Equality.EQV, "=");
    }

    @Override
    public void init(MasterHandler masterHandler, Services services,
            @Nullable Properties handlerSnippets, String[] handlerOptions) {
        BooleanLDT ldt = services.getTypeConverter().getBooleanLDT();
        var logicFalse = ldt.getFalseConst();
        supportedOperators.put(logicFalse, "false");

        var logicTrue = ldt.getTrueConst();
        supportedOperators.put(logicTrue, "true");

        // the master always loads the snippets for every handler
        Properties snippets = Objects.requireNonNull(handlerSnippets, "handler snippets");
        masterHandler.addDeclaration(new VerbatimSMT(Objects.requireNonNull(
            snippets.getProperty("bool.decls"), "bool.decls snippet")));
        masterHandler.addAxiom(new VerbatimSMT(Objects.requireNonNull(
            snippets.getProperty("bool.axioms"), "bool.axioms snippet")));
        masterHandler.addKnownSymbol("sort_boolean");
        masterHandler.addSort(ldt.targetSort());
    }

    @Override
    public boolean canHandle(Operator op) {
        return supportedOperators.containsKey(op);
    }

    @Override
    public SExpr handle(MasterHandler trans, Term term) throws SMTTranslationException {
        List<SExpr> children = trans.translate(term.subs(), Type.BOOL);
        Operator op = term.op();
        String smtOp = supportedOperators.get(op);
        assert smtOp != null;
        // canHandle guarantees that op is a supported operator
        return new SExpr(Objects.requireNonNull(smtOp, "operator not supported"), Type.BOOL,
            children);
    }

}
