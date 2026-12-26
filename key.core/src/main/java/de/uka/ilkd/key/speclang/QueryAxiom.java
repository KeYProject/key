/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang;

import java.util.ArrayList;
import java.util.List;
import java.util.Objects;
import java.util.function.Predicate;
import java.util.function.UnaryOperator;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.StatementBlock;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.declaration.MethodDeclaration;
import de.uka.ilkd.key.java.ast.declaration.ModifierKind;
import de.uka.ilkd.key.java.ast.statement.MethodBodyStatement;
import de.uka.ilkd.key.ldt.HeapLDT;
import de.uka.ilkd.key.logic.*;
import de.uka.ilkd.key.logic.op.*;
import de.uka.ilkd.key.logic.sort.ProgramSVSort;
import de.uka.ilkd.key.proof.calculus.JavaDLSequentKit;
import de.uka.ilkd.key.rule.RewriteTaclet;
import de.uka.ilkd.key.rule.Taclet;
import de.uka.ilkd.key.rule.tacletbuilder.RewriteTacletBuilder;
import de.uka.ilkd.key.rule.tacletbuilder.RewriteTacletGoalTemplate;
import de.uka.ilkd.key.util.MiscTools;

import org.key_project.logic.Name;
import org.key_project.logic.op.sv.SchemaVariable;
import org.key_project.logic.sort.Sort;
import org.key_project.prover.rules.ApplicationRestriction;
import org.key_project.prover.rules.RuleSet;
import org.key_project.prover.sequent.Sequent;
import org.key_project.prover.sequent.SequentFormula;
import org.key_project.util.collection.DefaultImmutableSet;
import org.key_project.util.collection.ImmutableList;
import org.key_project.util.collection.ImmutableSet;
import org.key_project.util.collection.Pair;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * A class axiom that connects an observer symbol representing a Java method (i.e., an object of
 * type IProgramMethod), with the corresponding method body.
 */
@NullMarked
public final class QueryAxiom extends ClassAxiom {

    /**
     * The unique internal name of the query axiom.
     */
    private final String name;
    /**
     * The axiomatised query function symbol.
     */
    private final IProgramMethod target;
    /**
     * The KeYJavaType representing the function to which the query belongs.
     */
    private final KeYJavaType kjt;

    public QueryAxiom(String name, IProgramMethod target, KeYJavaType kjt) {
        assert name != null;
        assert target != null;
        assert target.getReturnType() != null;
        assert kjt != null;
        this.name = name;
        this.target = target;
        this.kjt = kjt;
    }

    @Override
    public QueryAxiom map(UnaryOperator<JTerm> op, Services services) {
        return this;
    }


    @Override
    public boolean equals(@Nullable Object o) {
        if (o == null || o.getClass() != getClass()) {
            return false;
        }
        final QueryAxiom other = (QueryAxiom) o;
        return name.equals(other.name) && target.equals(other.target) && kjt.equals(other.kjt);
    }

    @Override
    public int hashCode() {
        return name.hashCode() * 7 + target.hashCode() * 49 + kjt.hashCode() * 17;
    }


    @Override
    public String getName() {
        return name;
    }


    @Override
    public IObserverFunction getTarget() {
        return target;
    }


    @Override
    public KeYJavaType getKJT() {
        return kjt;
    }


    @Override
    public ModifierKind getVisibility() {
        return ModifierKind.PRIVATE;
    }


    @Override
    public ImmutableSet<Taclet> getTaclets(ImmutableSet<Pair<Sort, IObserverFunction>> toLimit,
            Services services) {
        final HeapLDT heapLDT = services.getTypeConverter().getHeapLDT();
        final TermBuilder tb = services.getTermBuilder();

        // create schema variables
        final List<TermSV> heapSVs = new ArrayList<>();
        for (int i = 0; i < target.getHeapCount(services); i++) {
            heapSVs.add(SchemaVariableFactory.createTermSV(new Name("h" + i),
                Objects.requireNonNull(heapLDT, "heap LDT").targetSort(), false, false));
        }
        final var selfSV = target.isStatic() ? null
                : SchemaVariableFactory.createTermSV(new Name("self"),
                    Objects.requireNonNull(kjt.getSort(), "kjt sort"), false, false);
        final TermSV[] paramSVs = new TermSV[target.getNumParams()];
        for (int i = 0; i < paramSVs.length; i++) {
            paramSVs[i] = SchemaVariableFactory.createTermSV(new Name("p" + i),
                Objects.requireNonNull(
                    Objects.requireNonNull(target.getParamType(i), "param type").getSort(),
                    "param type sort"),
                false, false);
        }
        final var skolemSV = SchemaVariableFactory
                .createSkolemTermSV(new Name(target.getName() + "_sk"), target.sort());

        // create schema variables for program variables
        final ProgramSV selfProgSV = target.isStatic() ? null
                : SchemaVariableFactory.createProgramSV(new ProgramElementName("#self"),
                    ProgramSVSort.VARIABLE, false);
        final ProgramSV[] paramProgSVs = new ProgramSV[target.getNumParams()];
        for (int i = 0; i < paramProgSVs.length; i++) {
            paramProgSVs[i] = SchemaVariableFactory.createProgramSV(
                new ProgramElementName("#p" + i), ProgramSVSort.VARIABLE, false);
        }
        final ProgramSV resultProgSV = SchemaVariableFactory
                .createProgramSV(new ProgramElementName("#res"), ProgramSVSort.VARIABLE, false);

        // create update and postcondition linking schema variables and
        // program variables
        JTerm update = null;
        int hc = 0;
        for (LocationVariable heap : HeapContext.getModifiableHeaps(services, false)) {
            if (hc >= target.getHeapCount(services)) {
                break;
            }
            JTerm u = tb.elementary(heap, tb.var(heapSVs.get(hc++)));
            if (update == null) {
                update = u;
            } else {
                update = tb.parallel(update, u);
            }
        }
        if (!target.isStatic()) {
            update = tb.parallel(Objects.requireNonNull(update, "update"),
                tb.elementary(Objects.requireNonNull(selfProgSV, "self program variable"),
                    tb.var(Objects.requireNonNull(selfSV, "self schema variable"))));
        }
        for (int i = 0; i < paramSVs.length; i++) {
            update = tb.parallel(Objects.requireNonNull(update, "update"),
                tb.elementary(paramProgSVs[i], tb.var(paramSVs[i])));
        }
        final JTerm post = tb.imp(
            tb.reachableValue(tb.var(resultProgSV),
                Objects.requireNonNull(target.getReturnType(), "return type")),
            tb.equals(tb.var(skolemSV), tb.var(resultProgSV)));

        // create java block
        final ImmutableList<KeYJavaType> sig = ImmutableList.<KeYJavaType>nil().append(Objects
                .requireNonNull(target.getParamTypes(), "param types")
                .toArray(new KeYJavaType[target.getNumParams()]));
        // get real implementation of program method
        final IProgramMethod targetImpl = Objects.requireNonNull(
            services.getJavaInfo().getProgramMethod(kjt, target.getName(), sig, kjt),
            "target program method");
        final MethodDeclaration methodDeclaration =
            Objects.requireNonNull(targetImpl.getMethodDeclaration(), "method declaration");

        if (targetImpl.getMethodDeclaration().getBody() == null) {
            // no method implementation available so using a query axiom
            // that requires inlining of the body is not sensible.
            return DefaultImmutableSet.nil();
        }

        @SuppressWarnings("NullAway") // static queries legitimately pass null as self program var
        final MethodBodyStatement mbs = new MethodBodyStatement(targetImpl, selfProgSV,
            resultProgSV, ImmutableList.of(paramProgSVs));
        final StatementBlock sb = new StatementBlock(mbs);
        final JavaBlock jb = JavaBlock.createJavaBlock(sb);

        // create if sequent
        final Sequent ifSeq;
        if (target.isStatic()) {
            ifSeq = null;
        } else {
            final JTerm ifFormula = tb.exactInstance(
                Objects.requireNonNull(kjt.getSort(), "kjt sort"),
                tb.var(Objects.requireNonNull(selfSV, "self schema variable")));
            final SequentFormula ifCf = new SequentFormula(ifFormula);
            final ImmutableList<SequentFormula> antecedent =
                ImmutableList.singleton(ifCf);
            ifSeq = JavaDLSequentKit.createAnteSequent(antecedent);
        }

        // create find
        final JTerm[] subs = new JTerm[target.arity()];
        int offset = 0;
        for (var heapSV : heapSVs) {
            subs[offset] = tb.var(heapSV);
            offset++;
        }
        if (!target.isStatic()) {
            subs[offset] = tb.var(Objects.requireNonNull(selfSV, "self schema variable"));
            offset++;
        }
        for (var paramSV : paramSVs) {
            subs[offset] = tb.var(paramSV);
            offset++;
        }
        final JTerm find = tb.func(target, subs);

        // create replacewith
        final JTerm replacewith = tb.var(skolemSV);

        // create added sequent
        final JTerm addedFormula =
            tb.apply(Objects.requireNonNull(update, "update"),
                tb.prog(JModality.JavaModalityKind.BOX, jb, post), null);
        final SequentFormula addedCf = new SequentFormula(addedFormula);
        final Sequent addedSeq =
            JavaDLSequentKit.createAnteSequent(ImmutableList.singleton(addedCf));

        // build taclet
        final RewriteTacletBuilder<RewriteTaclet> tacletBuilder =
            new RewriteTacletBuilder<>();
        tacletBuilder.setFind(find);
        for (SchemaVariable heapSV : heapSVs) {
            tacletBuilder.addVarsNewDependingOn(skolemSV, heapSV);
        }
        if (!target.isStatic()) {
            tacletBuilder.addVarsNewDependingOn(skolemSV,
                Objects.requireNonNull(selfSV, "self schema variable"));
            tacletBuilder.setAssumesSequent(Objects.requireNonNull(ifSeq, "if sequent"));
            tacletBuilder.addVarsNew(Objects.requireNonNull(selfProgSV, "self program variable"),
                kjt);
        }
        for (int i = 0; i < paramSVs.length; i++) {
            tacletBuilder.addVarsNewDependingOn(skolemSV, paramSVs[i]);
            tacletBuilder.addVarsNew(paramProgSVs[i],
                Objects.requireNonNull(target.getParamType(i), "param type"));
        }
        tacletBuilder.addVarsNew(resultProgSV,
            Objects.requireNonNull(target.getReturnType(), "return type"));
        tacletBuilder.setApplicationRestriction(
            new ApplicationRestriction(ApplicationRestriction.SAME_UPDATE_LEVEL));
        tacletBuilder.addTacletGoalTemplate(
            new RewriteTacletGoalTemplate(addedSeq, ImmutableList.nil(), replacewith));
        tacletBuilder.setName(MiscTools.toValidTacletName(name));
        tacletBuilder.addRuleSet(new RuleSet(new Name("query_axiom")));
        // Originally used to be "simplify"

        return DefaultImmutableSet.<Taclet>nil().add(tacletBuilder.getTaclet());
        // return DefaultImmutableSet.<Taclet>nil();
    }


    @Override
    public ImmutableSet<Pair<Sort, IObserverFunction>> getUsedObservers(Services services,
            Predicate<JTerm> isCollected) {
        return DefaultImmutableSet.nil();
    }


    @Override
    public String toString() {
        return "query axiom for " + target;
    }
}
