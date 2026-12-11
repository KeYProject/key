/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule.conditions;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.JavaDLFieldNames;
import de.uka.ilkd.key.logic.op.SchemaVariableFactory;
import de.uka.ilkd.key.logic.op.TermSV;
import de.uka.ilkd.key.rule.MatchConditions;
import de.uka.ilkd.key.rule.TacletForTests;

import org.key_project.logic.Name;
import org.key_project.logic.op.Function;
import org.key_project.logic.sort.Sort;
import org.key_project.prover.rules.instantiation.MatchResultInfo;
import org.key_project.util.collection.ImmutableList;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertSame;

/**
 * Tests for {@link FieldJavaTypeCondition}.
 * <p>
 * The condition is applied while a taclet such as {@code wellFormedStorePrimitiveByte} matches
 * against a goal. The field schema variable can be instantiated not only with a concrete field
 * constant but also with a Skolem constant standing for an arbitrary field, whose declaring class
 * is not part of the program model. The type lookup then has to fail closed (return {@code null})
 * instead of throwing (see issue #1324 review).
 */
class TestFieldJavaTypeCondition {

    /**
     * A concrete {@link Function} standing for a field symbol, so a field-like term can be built
     * without touching the taclet parser.
     */
    private static final class TestFunction extends Function {
        TestFunction(Name name, Sort resultSort) {
            super(name, ImmutableList.nil(), resultSort, null, true, false,
                Function.FunctionKind.ORDINARY, -1);
        }
    }

    @Test
    void skolemFieldConstantWithUnknownTypeFailsClosed() {
        Services services = TacletForTests.services();
        Sort intSort = TacletForTests.parseTerm("0", services).sort();

        // A field symbol whose name splits into "class::#attr" for a class that is not part of
        // the program model, as a Skolem constant standing for an arbitrary field would look like.
        // JavaInfo.getAttribute(..) throws UnknownJavaTypeException for it.
        Function skolem = new TestFunction(
            new Name("NoSuchClass" + JavaDLFieldNames.FIELD_INFIX + "x"), intSort);
        JTerm term = services.getTermFactory().createTerm(skolem);

        TermSV fieldSV = SchemaVariableFactory.createTermSV(new Name("f"), intSort);
        FieldJavaTypeCondition condition = new FieldJavaTypeCondition(fieldSV, "byte");

        MatchResultInfo result =
            condition.check(fieldSV, term, MatchConditions.EMPTY_MATCHCONDITIONS, services);

        assertNull(result,
            "a field of unknown type must make the condition fail closed rather than throw");
    }

    @Test
    void unrelatedSchemaVariableIsIgnored() {
        Services services = TacletForTests.services();
        Sort intSort = TacletForTests.parseTerm("0", services).sort();

        TermSV fieldSV = SchemaVariableFactory.createTermSV(new Name("f"), intSort);
        TermSV otherSV = SchemaVariableFactory.createTermSV(new Name("other"), intSort);
        FieldJavaTypeCondition condition = new FieldJavaTypeCondition(fieldSV, "byte");

        MatchResultInfo result =
            condition.check(otherSV, null, MatchConditions.EMPTY_MATCHCONDITIONS, services);

        assertSame(MatchConditions.EMPTY_MATCHCONDITIONS, result,
            "the condition must not apply to a schema variable it does not check");
    }
}
