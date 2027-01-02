/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule.conditions;

import java.util.Objects;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.ldt.HeapLDT;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.op.JOperatorSV;
import de.uka.ilkd.key.logic.op.ProgramVariable;

import org.key_project.logic.LogicServices;
import org.key_project.logic.SyntaxElement;
import org.key_project.logic.op.Function;
import org.key_project.logic.op.Operator;
import org.key_project.logic.op.sv.SchemaVariable;
import org.key_project.prover.rules.VariableCondition;
import org.key_project.prover.rules.instantiation.MatchResultInfo;

/**
 * Variable condition that checks the Java type of a field constant, as opposed to
 * {@link FieldTypeToSortCondition}, which only exposes the logical sort. All integral Java types
 * are mapped to the logical sort {@code int}, so the declared Java type (e.g. {@code byte}) is not
 * visible in the sort of a term and has to be tested on the field symbol.
 * <p>
 * Usage in a taclet: {@code \varcond(\fieldJavaType(f, "byte"))}.
 */
public final class FieldJavaTypeCondition implements VariableCondition {

    private final SchemaVariable field;
    private final String javaType;

    public FieldJavaTypeCondition(JOperatorSV field, String javaType) {
        this.field = field;
        this.javaType = Objects.requireNonNull(javaType);
    }

    @Override
    public MatchResultInfo check(SchemaVariable var, SyntaxElement svSubst,
            MatchResultInfo matchCond, LogicServices services) {
        if (var != field) {
            return matchCond;
        }

        if (!(svSubst instanceof JTerm term)) {
            return null;
        }

        Operator op = term.op();
        if (!(op instanceof Function)) {
            return null;
        }

        HeapLDT.SplitFieldName split = HeapLDT.trySplitFieldName(op);
        if (split == null) {
            return null;
        }

        ProgramVariable attribute;
        try {
            attribute =
                ((Services) services).getJavaInfo().getAttribute(split.attributeName(),
                    split.className());
        } catch (RuntimeException e) {
            // The field symbol may be a Skolem constant standing for an arbitrary field. Its class
            // (or attribute) is then not part of the program model, and the lookup fails (e.g. with
            // an UnknownJavaTypeException). The Java type is unknown, so the condition cannot
            // succeed; failing closed keeps the taclet from matching on such symbols.
            return null;
        }
        if (attribute == null) {
            return null;
        }

        return javaType.equals(attribute.getKeYJavaType().getName()) ? matchCond : null;
    }

    @Override
    public String toString() {
        return "\\fieldJavaType(" + field + ", \"" + javaType + "\")";
    }
}
