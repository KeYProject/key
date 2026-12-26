/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.jml.translation;

import java.util.*;
import java.util.stream.Collectors;
import java.util.stream.Stream;

import de.uka.ilkd.key.axiom_abstraction.predicateabstraction.AbstractionPredicate;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.*;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.declaration.LocalVariableDeclaration;
import de.uka.ilkd.key.java.ast.declaration.MethodDeclaration;
import de.uka.ilkd.key.java.ast.declaration.ModifierKind;
import de.uka.ilkd.key.java.ast.declaration.ParameterDeclaration;
import de.uka.ilkd.key.java.ast.declaration.VariableSpecification;
import de.uka.ilkd.key.java.ast.reference.TypeRef;
import de.uka.ilkd.key.java.ast.statement.*;
import de.uka.ilkd.key.ldt.HeapLDT;
import de.uka.ilkd.key.ldt.HeapLDT.SplitFieldName;
import de.uka.ilkd.key.ldt.JavaDLTheory;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.ProgramElementName;
import de.uka.ilkd.key.logic.TermBuilder;
import de.uka.ilkd.key.logic.label.OriginTermLabel.Origin;
import de.uka.ilkd.key.logic.label.OriginTermLabel.SpecType;
import de.uka.ilkd.key.logic.label.ParameterlessTermLabel;
import de.uka.ilkd.key.logic.op.*;
import de.uka.ilkd.key.nparser.KeyAst;
import de.uka.ilkd.key.proof.mgt.SpecificationRepository;
import de.uka.ilkd.key.rule.merge.MergeProcedure;
import de.uka.ilkd.key.rule.merge.procedures.MergeByIfThenElse;
import de.uka.ilkd.key.rule.merge.procedures.MergeWithPredicateAbstraction;
import de.uka.ilkd.key.rule.merge.procedures.ParametricMergeProcedure;
import de.uka.ilkd.key.rule.merge.procedures.UnparametricMergeProcedure;
import de.uka.ilkd.key.speclang.*;
import de.uka.ilkd.key.speclang.infflow.InformationFlowContract;
import de.uka.ilkd.key.speclang.jml.JMLInfoExtractor;
import de.uka.ilkd.key.speclang.jml.JMLSpecExtractor;
import de.uka.ilkd.key.speclang.jml.pretranslation.*;
import de.uka.ilkd.key.speclang.njml.*;
import de.uka.ilkd.key.speclang.translation.SLTranslationException;
import de.uka.ilkd.key.speclang.translation.SLWarningException;
import de.uka.ilkd.key.util.InfFlowSpec;
import de.uka.ilkd.key.util.MiscTools;
import de.uka.ilkd.key.util.mergerule.MergeParamsSpec;

import org.key_project.logic.Name;
import org.key_project.logic.Term;
import org.key_project.logic.op.Operator;
import org.key_project.util.collection.*;
import org.key_project.util.parsing.Location;

import org.antlr.v4.runtime.Token;
import org.jspecify.annotations.NonNull;
import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

import static de.uka.ilkd.key.logic.equality.IrrelevantTermLabelsProperty.IRRELEVANT_TERM_LABELS_PROPERTY;
import static de.uka.ilkd.key.logic.equality.RenamingTermProperty.RENAMING_TERM_PROPERTY;
import static de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLSpecCase.Clause.DIVERGES;
import static de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLSpecCase.Clause.SIGNALS;
import static de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLSpecCase.ClauseHd.ENSURES;
import static de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLSpecCase.ClauseHd.REQUIRES;
import static java.lang.String.format;

/**
 * A factory for creating class invariants and operation contracts from textual JML specifications.
 * This is the public interface to the jml.translation package.
 */
@NullMarked
public class JMLSpecFactory {

    public static final String AT_PRE = "AtPre";
    protected final TermBuilder tb;
    protected final Services services;
    protected final ContractFactory cf;

    /**
     * Counter for numbering the partial invariant rules. One counter is maintained per type.
     * Otherwise, partial invariant taclets might not be applicable during proof reloading, when
     * additional classes are added.
     */
    private final Map<KeYJavaType, Integer> invCounter = new IdentityHashMap<>();
    /**
     * Used to check that there is only one represents clause per type and field.
     */
    private final Set<Pair<KeYJavaType, IObserverFunction>> modelFields;


    // -------------------------------------------------------------------------
    // constructors
    // -------------------------------------------------------------------------
    public JMLSpecFactory(Services services) {
        if (services == null) {
            throw new AssertionError();
        }
        this.services = services;
        this.tb = services.getTermBuilder();
        cf = new ContractFactory(services);
        modelFields = new LinkedHashSet<>();
    }

    private HeapLDT heapLDT() {
        return Objects.requireNonNull(services.getTypeConverter().getHeapLDT(), "heap LDT");
    }

    private static Map<LocationVariable, JTerm> createAtPres(
            final ImmutableList<LocationVariable> paramVars,
            final ImmutableList<LocationVariable> allHeaps, final TermBuilder tb) {
        Map<LocationVariable, JTerm> atPres = new LinkedHashMap<>();
        for (LocationVariable heap : allHeaps) {
            atPres.put(heap, tb.var(tb.atPreVar(heap.toString(), heap.sort(), false)));
        }
        for (LocationVariable param : paramVars) {
            atPres.put(param, tb.var(tb.atPreVar(param.toString(), param.sort(), false)));
        }
        return atPres;
    }

    // EISOP: this legacy code path carries null in slots declared non-null
    @SuppressWarnings("argument.type.incompatible")
    private static Map<LocationVariable, JTerm> translateToTermInvariants(Context context,
            Map<String, ImmutableList<LabeledParserRuleContext>> originalInvariants,
            ImmutableList<LocationVariable> allVars, final ImmutableList<LocationVariable> allHeaps,
            final Map<LocationVariable, JTerm> atPres, final Services services,
            final TermBuilder tb) {
        Map<LocationVariable, JTerm> invariants = new LinkedHashMap<>();
        for (LocationVariable heap : allHeaps) {
            JTerm invariant;
            ImmutableList<LabeledParserRuleContext> originalInvariant =
                originalInvariants.get(heap.name().toString());
            if (originalInvariant == null || originalInvariant.isEmpty()) {
                invariant = null;
            } else {
                invariant = tb.tt();
                for (LabeledParserRuleContext expr : originalInvariant) {
                    JTerm translated =
                        new JmlIO(services).context(context).parameters(allVars).atPres(atPres)
                                .atBefore(atPres).translateTerm(expr, SpecType.LOOP_INVARIANT);
                    invariant = tb.andSC(invariant, tb.convertToFormula(translated));
                }
            }
            invariants.put(heap, invariant);
        }
        return invariants;
    }

    // EISOP: this legacy code path carries null in slots declared non-null
    @SuppressWarnings("argument.type.incompatible")
    private static Map<LocationVariable, JTerm> translateToTermFreeInvariants(Context context,
            Map<String, ImmutableList<LabeledParserRuleContext>> originalFreeInvariants,
            ImmutableList<LocationVariable> allVars, final ImmutableList<LocationVariable> allHeaps,
            final Map<LocationVariable, JTerm> atPres, final Services services,
            final TermBuilder tb) {
        Map<LocationVariable, JTerm> freeInvariants = new LinkedHashMap<>();
        for (LocationVariable heap : allHeaps) {
            JTerm freeInvariant;
            ImmutableList<LabeledParserRuleContext> originalFreeInvariant =
                originalFreeInvariants.get(heap.name().toString());
            if (originalFreeInvariant == null || originalFreeInvariant.isEmpty()) {
                freeInvariant = null;
            } else {
                freeInvariant = tb.tt();
                for (LabeledParserRuleContext expr : originalFreeInvariant) {
                    JTerm translated = new JmlIO(services).context(context)
                            .parameters(allVars).atPres(atPres).atBefore(atPres)
                            .translateTerm(expr, SpecType.LOOP_INVARIANT_FREE);
                    freeInvariant = tb.andSC(freeInvariant, tb.convertToFormula(translated));
                }
            }
            freeInvariants.put(heap, freeInvariant);
        }
        return freeInvariants;
    }

    // The clause maps are populated for every heap in translateJMLClauses and measuredBy is
    // genuinely nullable; ContractFactory.createInformationFlowContract only takes @NonNull
    // arguments, so the null values from the maps cannot be widened from here.
    @SuppressWarnings({ "NullAway", "argument.type.incompatible", "unboxing.of.nullable" })
    private ImmutableSet<Contract> createInformationFlowContracts(ContractClauses clauses,
            IProgramMethod pm, ProgramVariableCollection progVars) {
        LocationVariable heap = heapLDT().getHeap();

        // create contracts
        ImmutableSet<Contract> symbDatas = DefaultImmutableSet.nil();
        if (clauses.infFlowSpecs != null && !clauses.infFlowSpecs.isEmpty()) {
            if (clauses.diverges.equals(tb.ff())) {
                InformationFlowContract symbData = cf.createInformationFlowContract(
                    pm.getContainerType(), pm, pm.getContainerType(),
                    JModality.JavaModalityKind.DIA,
                    clauses.requires.get(heap), clauses.requiresFree.get(heap), clauses.measuredBy,
                    clauses.assignables.get(heap), !clauses.hasAssignable.get(heap), progVars,
                    clauses.accessibles.get(heap), clauses.infFlowSpecs, false);
                if (symbData != null) {
                    symbDatas = symbDatas.add(symbData);
                }
            } else if (clauses.diverges.equals(tb.tt())) {
                InformationFlowContract symbData = cf.createInformationFlowContract(
                    pm.getContainerType(), pm, pm.getContainerType(),
                    JModality.JavaModalityKind.BOX,
                    clauses.requires.get(heap), clauses.requiresFree.get(heap), clauses.measuredBy,
                    clauses.assignables.get(heap), !clauses.hasAssignable.get(heap), progVars,
                    clauses.accessibles.get(heap), clauses.infFlowSpecs, false);
                if (symbData != null) {
                    symbDatas = symbDatas.add(symbData);
                }
            } else {
                InformationFlowContract symbData1 = cf.createInformationFlowContract(
                    pm.getContainerType(), pm, pm.getContainerType(),
                    JModality.JavaModalityKind.DIA,
                    tb.and(clauses.requires.get(heap), tb.not(clauses.diverges)),
                    clauses.requiresFree.get(heap), clauses.measuredBy,
                    clauses.assignables.get(heap), !clauses.hasAssignable.get(heap), progVars,
                    clauses.accessibles.get(heap), clauses.infFlowSpecs, false);
                if (symbData1 != null) {
                    symbDatas = symbDatas.add(symbData1);
                }

                InformationFlowContract symbData2 = cf.createInformationFlowContract(
                    pm.getContainerType(), pm, pm.getContainerType(),
                    JModality.JavaModalityKind.BOX,
                    clauses.requires.get(heap), clauses.requiresFree.get(heap), clauses.measuredBy,
                    clauses.assignables.get(heap), !clauses.hasAssignable.get(heap), progVars,
                    clauses.accessibles.get(heap), clauses.infFlowSpecs, false);
                if (symbData2 != null) {
                    symbDatas = symbDatas.add(symbData2);
                }
            }
        }
        return symbDatas;
    }

    // A default contract has no measuredBy clause, but ContractFactory.func requires a @NonNull
    // term; the resulting default contracts have terminates/measuredBy handled separately.
    @SuppressWarnings({ "NullAway", "argument.type.incompatible" })
    public Contract createDefaultContract(IProgramMethod method, boolean useSoundDefault) {
        ProgramVariableCollection progVarCollection = createProgramVariables(method);
        LocationVariable heap = heapLDT().getHeap();
        JTerm excNull = tb.equals(tb.var(progVarCollection.excVar), tb.NULL());

        if (useSoundDefault) {
            return cf.func(
                generateName(method, Behavior.BEHAVIOR, null), // base name
                method, // program method
                false, // terminates
                Map.of(heap, tb.tt()), // pre
                Map.of(heap, tb.tt()), // freePre
                null, // measuredBy
                Map.of(heap, tb.tt()), // post
                Map.of(heap, tb.tt()), // freePost
                Map.of(), // axioms
                Map.of(heap, tb.allLocs()), // mod
                Map.of(heap, tb.allLocs()), // freeMod
                Map.of(heap, tb.allLocs()), // accessible
                Map.of(heap, true), // has mod
                Map.of(heap, true), // has free mod
                progVarCollection);
        } else {
            return cf.func(
                generateName(method, Behavior.NORMAL_BEHAVIOR, null), // base name
                method, // program method
                true, // terminates
                Map.of(heap, tb.tt()), // pre
                Map.of(heap, tb.tt()), // freePre
                null, // measuredBy
                Map.of(heap, excNull), // post
                Map.of(heap, tb.tt()), // freePost
                Map.of(), // axioms
                Map.of(heap, tb.empty()), // mod
                Map.of(heap, tb.empty()), // freeMod
                Map.of(heap, tb.empty()), // accessible
                Map.of(heap, false), // has mod
                Map.of(heap, false), // has free mod
                progVarCollection);
        }
    }

    // -------------------------------------------------------------------------
    // internal classes
    // -------------------------------------------------------------------------
    public class ContractClauses {
        public ImmutableList<JTerm> abbreviations = ImmutableList.nil();
        public final Map<LocationVariable, JTerm> requires = new LinkedHashMap<>();
        public final Map<LocationVariable, JTerm> requiresFree = new LinkedHashMap<>();
        public @Nullable JTerm measuredBy;
        public @Nullable JTerm decreases;
        /**
         * The name 'assignable' is kept here for legacy reasons.
         * Note that KeY does only verify what can be modified (i.e., what is 'modifiable').
         */
        public final Map<LocationVariable, JTerm> assignables = new LinkedHashMap<>();
        /**
         * The name 'assignable' is kept here for legacy reasons.
         * Note that KeY does only verify what can be modified (i.e., what is 'modifiable').
         */
        public final Map<LocationVariable, JTerm> assignablesFree = new LinkedHashMap<>();
        public final Map<LocationVariable, JTerm> accessibles = new LinkedHashMap<>();
        public final Map<LocationVariable, JTerm> ensures = new LinkedHashMap<>();
        public final Map<LocationVariable, JTerm> ensuresFree = new LinkedHashMap<>();
        public final Map<LocationVariable, JTerm> axioms = new LinkedHashMap<>();
        // The following fields are always overwritten before read (see translateJMLClauses); the
        // initializers below only guarantee a non-null value for the nullness checker.
        public JTerm signals = tb.ff();
        public JTerm signalsOnly = tb.ff();
        public JTerm diverges = tb.ff();
        public Map<Label, JTerm> breaks = new LinkedHashMap<>();
        public Map<Label, JTerm> continues = new LinkedHashMap<>();
        public JTerm returns = tb.ff();
        public final Map<LocationVariable, Boolean> hasAssignable = new LinkedHashMap<>();
        public final Map<LocationVariable, Boolean> hasFreeAssignable = new LinkedHashMap<>();
        public ImmutableList<InfFlowSpec> infFlowSpecs = ImmutableList.nil();

        public void clear() {
        }
    }

    // -------------------------------------------------------------------------
    // internal methods
    // -------------------------------------------------------------------------

    protected String getDefaultInvName(@Nullable String name, KeYJavaType kjt) {
        if (name == null) {
            int number = invCounter.getOrDefault(kjt, 1);
            invCounter.put(kjt, number + 1);
            return "JML class invariant in " + kjt.getFullName() + " no " + number;
        } else {
            return "JML class invariant \"" + name + "\" in " + kjt.getFullName();
        }
    }

    private String getInicName() {
        return "JML initially clause";
    }

    private String getContractName(IProgramMethod programMethod, Behavior behavior) {
        return "JML " + behavior.toString() + "operation contract";
    }

    /**
     * Collects local variables of the passed statement that are visible for the passed loop.
     * Returns null if the loop has not been found.
     */
    private @Nullable ImmutableList<LocationVariable> collectLocalVariables(StatementContainer sc,
            LoopStatement loop) {
        ImmutableList<LocationVariable> result = ImmutableList.nil();
        for (int i = 0, m = sc.getStatementCount(); i < m; i++) {
            Statement s = sc.getStatementAt(i);

            if (s instanceof For) {
                ImmutableList<VariableSpecification> avs = ((For) s).getVariablesInScope();
                for (int j = 0, n = avs.size(); j < n; j++) {
                    VariableSpecification vs = avs.get(j);
                    LocationVariable pv = (LocationVariable) vs.getProgramVariable();
                    result = result.prepend(pv);
                }
            }

            if (s == loop) {
                return result;
            } else if (s instanceof LocalVariableDeclaration) {
                ImmutableList<VariableSpecification> vars =
                    ((LocalVariableDeclaration) s).getVariables();
                for (int j = 0, n = vars.size(); j < n; j++) {
                    LocationVariable pv = (LocationVariable) vars.get(j).getProgramVariable();
                    result = result.prepend(pv);
                }
            } else if (s instanceof StatementContainer) {
                ImmutableList<LocationVariable> lpv =
                    collectLocalVariables((StatementContainer) s, loop);
                if (lpv != null) {
                    result = result.prepend(lpv);
                    return result;
                }
            } else if (s instanceof BranchStatement bs) {
                for (int j = 0, n = bs.getBranchCount(); j < n; j++) {
                    ImmutableList<LocationVariable> lpv =
                        collectLocalVariables(bs.getBranchAt(j), loop);
                    if (lpv != null) {
                        result = result.prepend(lpv);
                        return result;
                    }
                }
            }
        }
        return null;
    }

    private @Nullable ModifierKind getVisibility(TextualJMLConstruct textualConstruct) {
        for (JMLModifier modifier : textualConstruct.getModifiers()) {
            switch (modifier) {
                case PRIVATE:
                    return (ModifierKind.PRIVATE);
                case PROTECTED:
                    return (ModifierKind.PROTECTED);
                case PUBLIC:
                    return (ModifierKind.PUBLIC);
            }
        }
        return null;
    }

    /**
     * Creates the variables for self, the parameters, the result, the exception and the heaps
     * before the method call. The parameter variables have the names in the method declaration.
     *
     * @param pm the method
     * @return the variables
     */
    public ProgramVariableCollection createProgramVariables(IProgramMethod pm) {
        return createProgramVariables(pm, tb.paramVars(pm, false));
    }

    private ProgramVariableCollection createProgramVariables(IProgramMethod pm,
            ImmutableList<LocationVariable> paramVars) {
        ProgramVariableCollection progVar = new ProgramVariableCollection();
        progVar.selfVar = tb.selfVar(pm,
            new TypeRef(Objects.requireNonNull(pm.getContainerType(), "container type")), false);
        progVar.paramVars = paramVars;
        progVar.resultVar = tb.resultVar(pm, false);
        progVar.excVar = pm.isModel() ? null : tb.excVar(pm, false);

        progVar.atPreVars = new LinkedHashMap<>();
        progVar.atPres = new LinkedHashMap<>();
        for (LocationVariable h : heapLDT().getAllHeaps()) {
            LocationVariable lv = tb.atPreVar(h.toString(), h.sort(), false);
            progVar.atPreVars.put(h, lv);
            progVar.atPres.put(h, tb.var(lv));
        }
        return progVar;
    }

    /**
     * Creates the parameter variables of a method under the names that a specification case uses
     * for the parameters.
     *
     * @param pm the method
     * @param specCase the specification case of the method
     * @return the parameter variables in parameter order
     */
    private ImmutableList<LocationVariable> paramVars(IProgramMethod pm,
            TextualJMLSpecCase specCase) {
        ImmutableList<String> names = specCase.getParameterNames();
        if (names == null) {
            return tb.paramVars(pm, false);
        }
        ImmutableList<LocationVariable> result = ImmutableList.nil();
        for (int i = 0; i < pm.getNumParams(); i++) {
            result = result.append(tb.locationVariable(names.get(i),
                new TypeRef(Objects.requireNonNull(pm.getParamType(i), "parameter type")), false));
        }
        return result;
    }

    private static @Nullable SpecMathMode specMathModeFromModifiers(
            ImmutableList<JMLModifier> modifiers) {
        for (var modifier : modifiers) {
            // Consistency: bigint > safe > java
            if (modifier == JMLModifier.SPEC_BIGINT_MATH) {
                return SpecMathMode.BIGINT;
            }
            if (modifier == JMLModifier.SPEC_SAFE_MATH) {
                return SpecMathMode.JAVA;
            }
            if (modifier == JMLModifier.SPEC_JAVA_MATH) {
                return SpecMathMode.JAVA;
            }
        }
        return null;
    }

    private ContractClauses translateJMLClauses(TextualJMLSpecCase textualSpecCase,
            Context outerContext, ProgramVariableCollection progVars, Behavior originalBehavior)
            throws SLTranslationException {
        var context =
            outerContext
                    .orWithSpecMathMode(specMathModeFromModifiers(textualSpecCase.getModifiers()));
        ContractClauses clauses = new ContractClauses();
        final LocationVariable savedHeap = heapLDT().getSavedHeap();

        clauses.abbreviations =
            registerAbbreviationVariables(textualSpecCase, context, progVars, clauses);

        clauses.measuredBy =
            translateMeasuredBy(context, progVars.paramVars, textualSpecCase.getMeasuredBy());

        clauses.decreases = translateDecreases(context, progVars.paramVars, progVars.atPres,
            progVars.atBefores, textualSpecCase.getDecreases());

        for (LocationVariable heap : heapLDT().getAllHeaps()) {
            translateAssignable(context, progVars, heap, savedHeap,
                textualSpecCase.getAssignable(heap.name()),
                textualSpecCase.getAssignableFree(heap.name()), clauses);
            translateRequires(context, progVars, heap, savedHeap,
                textualSpecCase.getRequires(heap.name()),
                textualSpecCase.getRequiresFree(heap.name()), clauses);
            translateEnsures(context, progVars, heap, savedHeap,
                textualSpecCase.getEnsures(heap.name()),
                textualSpecCase.getEnsuresFree(heap.name()), clauses, originalBehavior);
            translateAxioms(context, progVars, heap, textualSpecCase.getAxioms(heap.name()),
                clauses, originalBehavior);
            translateAccessible(context, progVars, heap,
                Objects.requireNonNull(progVars.atPreVars.get(heap),
                    "at-pre variable for " + heap),
                savedHeap,
                textualSpecCase.getAccessible(heap.name()),
                textualSpecCase.getAccessible(new Name(heap.name() + AT_PRE)), clauses);
        }
        clauses.signals = translateSignals(context, progVars.paramVars, progVars.resultVar,
            progVars.excVar, progVars.atPres, progVars.atBefores, originalBehavior,
            textualSpecCase.getSignals());
        clauses.signalsOnly = translateSignalsOnly(context, progVars.excVar, originalBehavior,
            textualSpecCase.getSignalsOnly());
        clauses.diverges =
            translateOrClauses(context, progVars.paramVars, textualSpecCase.getDiverges());
        clauses.breaks =
            translateBreaks(context, progVars.paramVars, progVars.resultVar, progVars.excVar,
                progVars.atPres, progVars.atBefores, originalBehavior, textualSpecCase.getBreaks());
        clauses.continues = translateContinues(context, progVars.paramVars, progVars.resultVar,
            progVars.excVar, progVars.atPres, progVars.atBefores, originalBehavior,
            textualSpecCase.getContinues());
        clauses.returns = translateReturns(context, progVars.paramVars, progVars.resultVar,
            progVars.excVar, progVars.atPres, progVars.atBefores, originalBehavior,
            textualSpecCase.getReturns());
        clauses.infFlowSpecs = translateInfFlowSpecClauses(context, progVars.paramVars,
            progVars.resultVar, progVars.excVar, textualSpecCase.getInfFlowSpecs());
        return clauses;
    }

    // EISOP: this legacy code path carries null in slots declared non-null
    @SuppressWarnings("argument.type.incompatible")
    private void translateAccessible(Context context, ProgramVariableCollection progVars,
            LocationVariable heap, LocationVariable heapAtPre, final LocationVariable savedHeap,
            ImmutableList<LabeledParserRuleContext> accessible,
            ImmutableList<LabeledParserRuleContext> accessiblePre, ContractClauses clauses)
            throws SLTranslationException {
        if (heap == savedHeap && accessible.isEmpty()) {
            clauses.accessibles.put(heap, null);
            clauses.accessibles.put(heapAtPre, null);
        } else {
            clauses.accessibles.put(heap, translateAssignable(context, progVars.paramVars,
                progVars.atPres, progVars.atBefores, accessible));
            clauses.accessibles.put(heapAtPre, translateAssignable(context, progVars.paramVars,
                progVars.atPres, progVars.atBefores, accessiblePre));
        }
    }

    // EISOP: this legacy code path carries null in slots declared non-null
    @SuppressWarnings({ "argument.type.incompatible", "dereference.of.nullable" })
    private void translateAxioms(Context context, ProgramVariableCollection progVars,
            LocationVariable heap, ImmutableList<LabeledParserRuleContext> axioms,
            ContractClauses clauses, Behavior originalBehavior) {
        boolean empty = axioms.isEmpty() // either the list is empty
                || (axioms.size() == 1 // or the first element is an empty method_decl
                        && axioms.head().first instanceof JmlParser.Method_declarationContext
                        && ((JmlParser.Method_declarationContext) axioms
                                .head().first).method_body == null);
        if (empty) {
            clauses.axioms.put(heap, null);
        } else {
            clauses.axioms.put(heap,
                translateEnsures(context, progVars.paramVars, progVars.resultVar, progVars.excVar,
                    progVars.atPres, progVars.atBefores, originalBehavior, axioms));
        }
    }

    // EISOP: this legacy code path carries null in slots declared non-null
    @SuppressWarnings("argument.type.incompatible")
    private void translateEnsures(Context context, ProgramVariableCollection progVars,
            LocationVariable heap, final LocationVariable savedHeap,
            ImmutableList<LabeledParserRuleContext> ensures,
            ImmutableList<LabeledParserRuleContext> ensuresFree, ContractClauses clauses,
            Behavior originalBehavior) {
        if (heap == savedHeap && ensures.isEmpty()) {
            clauses.ensures.put(heap, null);
        } else {
            clauses.ensures.put(heap,
                translateEnsures(context, progVars.paramVars, progVars.resultVar, progVars.excVar,
                    progVars.atPres, progVars.atBefores, originalBehavior, ensures));
        }

        if (heap == savedHeap && ensuresFree.isEmpty()) {
            clauses.ensuresFree.put(heap, null);
        } else {
            clauses.ensuresFree.put(heap,
                translateAndClauses(context, progVars.paramVars, progVars.resultVar,
                    progVars.excVar, progVars.atPres, progVars.atBefores, ensuresFree,
                    SpecType.ENSURES_FREE));
        }
    }

    // EISOP: this legacy code path carries null in slots declared non-null
    @SuppressWarnings("argument.type.incompatible")
    private void translateRequires(Context context, ProgramVariableCollection progVars,
            LocationVariable heap, final LocationVariable savedHeap,
            final ImmutableList<LabeledParserRuleContext> requires,
            final ImmutableList<LabeledParserRuleContext> requiresFree, ContractClauses clauses) {
        if (heap == savedHeap && requires.isEmpty()) {
            clauses.requires.put(heap, null);
        } else {
            clauses.requires.put(heap, translateAndClauses(context, progVars.paramVars, null, null,
                progVars.atPres, progVars.atBefores, requires, SpecType.REQUIRES));
        }
        if (heap == savedHeap && requiresFree.isEmpty()) {
            clauses.requiresFree.put(heap, null);
        } else {
            clauses.requiresFree.put(heap, translateAndClauses(context, progVars.paramVars, null,
                null, progVars.atPres, progVars.atBefores, requiresFree, SpecType.REQUIRES_FREE));
        }
    }

    // EISOP: this legacy code path carries null in slots declared non-null
    @SuppressWarnings("argument.type.incompatible")
    private void translateAssignable(Context context, ProgramVariableCollection progVars,
            LocationVariable heap, final LocationVariable savedHeap,
            final ImmutableList<LabeledParserRuleContext> assignable,
            final ImmutableList<LabeledParserRuleContext> assignableFree, ContractClauses clauses)
            throws SLTranslationException {
        clauses.hasAssignable.put(heap,
            !translateStrictlyPure(context, progVars.paramVars, assignable));

        // For the frame condition, the default if there is no _free term is strictly_nothing.
        clauses.hasFreeAssignable.put(heap,
            !assignableFree.isEmpty()
                    && !translateStrictlyPure(context, progVars.paramVars, assignableFree));

        if (heap == savedHeap && assignable.isEmpty()) {
            clauses.assignables.put(heap, null);
        } else {
            final Boolean hasAssignable = clauses.hasAssignable.get(heap);
            if (hasAssignable == null || !hasAssignable) {
                final ImmutableList<LabeledParserRuleContext> assignableNothing =
                    ImmutableList.<LabeledParserRuleContext>nil().append(getAssignableNothing());
                clauses.assignables.put(heap, translateAssignable(context, progVars.paramVars,
                    progVars.atPres, progVars.atBefores, assignableNothing));
            } else {
                clauses.assignables.put(heap, translateAssignable(context, progVars.paramVars,
                    progVars.atPres, progVars.atBefores, assignable));
            }
        }

        if (heap == savedHeap && assignableFree.isEmpty()) {
            clauses.assignablesFree.put(heap, null);
        } else {
            final Boolean hasFreeAssignable = clauses.hasFreeAssignable.get(heap);
            if (hasFreeAssignable == null || !hasFreeAssignable) {
                final ImmutableList<LabeledParserRuleContext> assignableFreeNothing =
                    ImmutableList
                            .<LabeledParserRuleContext>nil().append(getAssignableFreeNothing());
                clauses.assignablesFree.put(heap,
                    translateAssignableFree(context, progVars.paramVars,
                        progVars.atPres, progVars.atBefores, assignableFreeNothing));
            } else {
                clauses.assignablesFree.put(heap,
                    translateAssignableFree(context, progVars.paramVars,
                        progVars.atPres, progVars.atBefores, assignableFree));
            }
        }

    }

    /**
     * The name 'assignable' is kept here for legacy reasons.
     * Note that KeY does only verify what can be modified (i.e., what is 'modifiable').
     */
    private @NonNull LabeledParserRuleContext getAssignableNothing() {
        return new LabeledParserRuleContext(JmlFacade.parseClause("assignable \\nothing;"),
            ParameterlessTermLabel.IMPLICIT_SPECIFICATION_LABEL);
    }

    /**
     * The name 'assignable' is kept here for legacy reasons.
     * Note that KeY does only verify what can be modified (i.e., what is 'modifiable').
     */
    private @NonNull LabeledParserRuleContext getAssignableFreeNothing() {
        return new LabeledParserRuleContext(JmlFacade.parseClause("assignable_free \\nothing;"),
            ParameterlessTermLabel.IMPLICIT_SPECIFICATION_LABEL);
    }

    /**
     * register abbreviations in contracts (aka. old clauses). creates update terms.
     */
    private ImmutableList<JTerm> registerAbbreviationVariables(TextualJMLSpecCase textualSpecCase,
            Context context, ProgramVariableCollection progVars, ContractClauses clauses) {
        for (TextualJMLSpecCase.Abbreviation abbrv : textualSpecCase.getAbbreviations()) {
            final KeYJavaType abbrKJT = Objects.requireNonNull(
                services.getJavaInfo().getKeYJavaType(
                    Objects.requireNonNull(abbrv.typeName().first, "abbreviation type").getText()),
                "abbreviation KJT");
            final ProgramElementName abbrVarName = new ProgramElementName(
                Objects.requireNonNull(abbrv.abbrevName().first, "abbreviation name").getText());
            final LocationVariable abbrVar =
                new LocationVariable(abbrVarName, new TypeRef(abbrKJT), true, true);
            assert abbrVar.isGhost() : "specification parameter not ghost";
            services.getNamespaces().programVariables().addSafely(abbrVar);
            progVars.paramVars = progVars.paramVars.append(abbrVar); // treat as
            // (ghost)
            // parameter
            JTerm rhs = new JmlIO(services).context(context).parameters(progVars.paramVars)
                    .atPres(progVars.atPres).atBefore(progVars.atBefores)
                    .translateTerm(abbrv.abbreviatedTerm());
            clauses.abbreviations =
                clauses.abbreviations.append(tb.elementary(tb.var(abbrVar), rhs));
        }
        return clauses.abbreviations;
    }

    private ImmutableList<InfFlowSpec> translateInfFlowSpecClauses(Context context,
            ImmutableList<LocationVariable> paramVars, @Nullable LocationVariable resultVar,
            @Nullable LocationVariable excVar,
            ImmutableList<LabeledParserRuleContext> originalClauses) {
        if (originalClauses.isEmpty()) {
            return ImmutableList.nil();
        } else {
            ImmutableList<InfFlowSpec> result = ImmutableList.nil();
            for (LabeledParserRuleContext expr : originalClauses) {
                InfFlowSpec translated = new JmlIO(services).context(context).parameters(paramVars)
                        .resultVariable(resultVar).exceptionVariable(excVar).translateInfFlow(expr);
                if (translated != null) {
                    result = result.append(translated);
                }
            }
            return result;
        }
    }

    /**
     * Clauses are expected to be conjoined in a right-associative way, i.e. A & (B & ( C (...&
     * N))). When using auto induction with lemmas, then A will be used as a lemma for B, A & B will
     * be used as a lemma for C and so on. This mimics the Isabelle-style of proving.
     */
    private JTerm translateAndClauses(Context context, ImmutableList<LocationVariable> paramVars,
            @Nullable LocationVariable resultVar, @Nullable LocationVariable excVar,
            @Nullable Map<LocationVariable, JTerm> atPres,
            @Nullable Map<LocationVariable, JTerm> atBefores,
            ImmutableList<LabeledParserRuleContext> originalClauses, SpecType specType) {
        // The array is used to invert the order in which the elements are read.
        LabeledParserRuleContext[] array = new LabeledParserRuleContext[originalClauses.size()];
        originalClauses.toArray(array);

        var io =
            new JmlIO(services).context(context).parameters(paramVars).resultVariable(resultVar)
                    .exceptionVariable(excVar).atPres(atPres).atBefore(atBefores);

        JTerm result = tb.tt();
        for (int i = array.length - 1; i >= 0; i--) {
            JTerm translated = io.translateTerm(array[i], specType);
            JTerm translatedFormula = tb.convertToFormula(translated);
            result = tb.andSC(translatedFormula, result);
        }
        return result;
    }

    private JTerm translateOrClauses(Context context, ImmutableList<LocationVariable> paramVars,
            ImmutableList<LabeledParserRuleContext> originalClauses) {
        JTerm result = tb.ff();
        for (LabeledParserRuleContext expr : originalClauses) {
            JTerm translated =
                new JmlIO(services).context(context).parameters(paramVars).translateTerm(expr);
            result = tb.orSC(result, tb.convertToFormula(translated));
        }
        return result;
    }

    private JTerm translateUnionClauses(Context context, ImmutableList<LocationVariable> paramVars,
            @Nullable Map<LocationVariable, JTerm> atPres,
            @Nullable Map<LocationVariable, JTerm> atBefores,
            ImmutableList<LabeledParserRuleContext> originalClauses, SpecType specType)
            throws SLTranslationException {
        JTerm result = tb.empty();
        for (LabeledParserRuleContext expr : originalClauses) {
            JTerm translated = new JmlIO(services).context(context).parameters(paramVars)
                    .atPres(atPres).atBefore(atBefores).translateTerm(expr, specType);

            // less than nothing is marked by some special term
            if (translated.equalsModProperty(tb.strictlyNothing(),
                IRRELEVANT_TERM_LABELS_PROPERTY)) {
                if (originalClauses.size() > 1) {
                    throw new SLTranslationException(
                        "\"assignable \\strictly_nothing\" cannot be joined with other "
                            + "\"assignable\" clauses (even if they declare the same).",
                        Location.fromToken(
                            Objects.requireNonNull(expr.first, "first child").start));
                }
                return tb.empty();
            }

            result = tb.union(result, translated);
        }

        return result;
    }

    private Map<Label, JTerm> translateBreaks(Context context,
            ImmutableList<LocationVariable> paramVars, @Nullable LocationVariable resultVar,
            @Nullable LocationVariable excVar, @Nullable Map<LocationVariable, JTerm> atPres,
            @Nullable Map<LocationVariable, JTerm> atBefores, Behavior originalBehavior,
            ImmutableList<LabeledParserRuleContext> originalClauses) {
        LabeledParserRuleContext[] array = new LabeledParserRuleContext[originalClauses.size()];
        originalClauses.toArray(array);
        Map<Label, JTerm> result = new LinkedHashMap<>();
        for (int i = array.length - 1; i >= 0; i--) {
            Pair<Label, JTerm> translation =
                new JmlIO(services).context(context).parameters(paramVars).resultVariable(resultVar)
                        .exceptionVariable(excVar).atPres(atPres).atBefore(atBefores)
                        .translateLabeledClause(array[i], SpecType.BREAKS);
            result.put(translation.first, translation.second);
        }
        return result;
    }

    private Map<Label, JTerm> translateContinues(Context context,
            ImmutableList<LocationVariable> paramVars, @Nullable LocationVariable resultVar,
            @Nullable LocationVariable excVar, @Nullable Map<LocationVariable, JTerm> atPres,
            @Nullable Map<LocationVariable, JTerm> atBefores, Behavior originalBehavior,
            ImmutableList<LabeledParserRuleContext> originalClauses) {
        LabeledParserRuleContext[] array = new LabeledParserRuleContext[originalClauses.size()];
        originalClauses.toArray(array);
        Map<Label, JTerm> result = new LinkedHashMap<>();
        for (int i = array.length - 1; i >= 0; i--) {
            Pair<Label, JTerm> translation =
                new JmlIO(services).context(context).parameters(paramVars).resultVariable(resultVar)
                        .exceptionVariable(excVar).atPres(atPres).atBefore(atBefores)
                        .translateLabeledClause(array[i], SpecType.CONTINUES);
            result.put(translation.first, translation.second);
        }
        return result;
    }

    private JTerm translateReturns(Context context, ImmutableList<LocationVariable> paramVars,
            @Nullable LocationVariable resultVar, @Nullable LocationVariable excVar,
            @Nullable Map<LocationVariable, JTerm> atPres,
            @Nullable Map<LocationVariable, JTerm> atBefores, Behavior originalBehavior,
            ImmutableList<LabeledParserRuleContext> originalClauses) {
        if (originalBehavior == Behavior.NORMAL_BEHAVIOR) {
            assert originalClauses.isEmpty();
            return tb.ff();
        } else {
            return translateAndClauses(context, paramVars, resultVar, excVar, atPres, atBefores,
                originalClauses, SpecType.RETURNS);
        }
    }

    private JTerm translateSignals(Context context, ImmutableList<LocationVariable> paramVars,
            @Nullable LocationVariable resultVar, @Nullable LocationVariable excVar,
            @Nullable Map<LocationVariable, JTerm> atPres,
            @Nullable Map<LocationVariable, JTerm> atBefores, Behavior originalBehavior,
            ImmutableList<LabeledParserRuleContext> originalClauses) {
        if (originalBehavior == Behavior.NORMAL_BEHAVIOR) {
            assert originalClauses.isEmpty();
            return tb.ff();
        } else {
            return translateAndClauses(context, paramVars, resultVar, excVar, atPres, atBefores,
                originalClauses, SpecType.SIGNALS);
        }
    }

    // NullAway: signals-only clauses carry no parameter mapping, so paramVars/resultVar and the
    // at-pres/at-before maps are intentionally null; widening translateSignals' parameters would
    // cascade into translateAndClauses, whose @NonNull parameters are not nullable
    @SuppressWarnings({ "NullAway", "argument.type.incompatible" })
    private JTerm translateSignalsOnly(Context context, @Nullable LocationVariable excVar,
            Behavior originalBehavior, ImmutableList<LabeledParserRuleContext> originalClauses) {
        return translateSignals(context, null, null, excVar, null, null, originalBehavior,
            originalClauses);
    }

    private JTerm translateEnsures(Context context, ImmutableList<LocationVariable> paramVars,
            @Nullable LocationVariable resultVar, @Nullable LocationVariable excVar,
            @Nullable Map<LocationVariable, JTerm> atPres,
            @Nullable Map<LocationVariable, JTerm> atBefores, Behavior originalBehavior,
            ImmutableList<LabeledParserRuleContext> originalClauses) {
        if (originalBehavior == Behavior.EXCEPTIONAL_BEHAVIOR) {
            if (!originalClauses.isEmpty()) {
                throw new IllegalArgumentException(
                    "An exceptional_behavior contract is not allowed to have ensures clauses.");
            }
            return tb.ff();
        } else {
            return translateAndClauses(context, paramVars, resultVar, excVar, atPres, atBefores,
                originalClauses, SpecType.ENSURES);
        }
    }

    @SuppressWarnings("unused")
    private JTerm translateAccessible(Context context, ImmutableList<LocationVariable> paramVars,
            @Nullable Map<LocationVariable, JTerm> atPres,
            @Nullable Map<LocationVariable, JTerm> atBefores,
            ImmutableList<LabeledParserRuleContext> originalClauses) throws SLTranslationException {
        if (originalClauses.isEmpty()) {
            return tb.allLocs();
        } else {
            return translateUnionClauses(context, paramVars, atPres, atBefores, originalClauses,
                SpecType.ACCESSIBLE);
        }
    }

    /**
     * The name 'assignable' is kept here for legacy reasons.
     * Note that KeY does only verify what can be modified (i.e., what is 'modifiable').
     */
    private JTerm translateAssignable(Context context, ImmutableList<LocationVariable> paramVars,
            @Nullable Map<LocationVariable, JTerm> atPres,
            @Nullable Map<LocationVariable, JTerm> atBefores,
            ImmutableList<LabeledParserRuleContext> originalClauses) throws SLTranslationException {

        if (originalClauses.isEmpty()) {
            return tb.allLocs();
        } else {
            return translateUnionClauses(context, paramVars, atPres, atBefores, originalClauses,
                SpecType.ASSIGNABLE);
        }
    }

    /**
     * The name 'assignable' is kept here for legacy reasons.
     * Note that KeY does only verify what can be modified (i.e., what is 'modifiable').
     */
    private JTerm translateAssignableFree(Context context,
            ImmutableList<LocationVariable> paramVars,
            @Nullable Map<LocationVariable, JTerm> atPres,
            @Nullable Map<LocationVariable, JTerm> atBefores,
            ImmutableList<LabeledParserRuleContext> originalClauses) throws SLTranslationException {
        // If originalClauses.isEmpty, the default value for _free is strictly_nothing,
        // which cannot be represented by a LocSet term.
        assert !originalClauses.isEmpty();
        return translateUnionClauses(context, paramVars, atPres, atBefores, originalClauses,
            SpecType.ASSIGNABLE_FREE);
    }

    /**
     * The name 'assignable' is kept here for legacy reasons.
     * Note that KeY does only verify what can be modified (i.e., what is 'modifiable').
     */
    private boolean translateStrictlyPure(Context context,
            ImmutableList<LocationVariable> paramVars,
            ImmutableList<LabeledParserRuleContext> assignableClauses) {

        for (LabeledParserRuleContext expr : assignableClauses) {
            JTerm translated =
                new JmlIO(services).context(context).parameters(paramVars).translateTerm(expr);

            // less than nothing is marked by some special term
            if (translated.equalsModProperty(tb.strictlyNothing(),
                IRRELEVANT_TERM_LABELS_PROPERTY)) {
                return true;
            }
        }

        return false;
    }

    private @Nullable JTerm translateMeasuredBy(Context context,
            ImmutableList<LocationVariable> paramVars,
            ImmutableList<LabeledParserRuleContext> originalMeasuredBy) {
        JTerm measuredBy = null;
        if (!originalMeasuredBy.isEmpty()) {
            for (LabeledParserRuleContext expr : originalMeasuredBy) {
                JTerm translated =
                    new JmlIO(services).context(context).parameters(paramVars).translateTerm(expr);
                if (measuredBy == null) {
                    measuredBy = translated;
                } else {
                    measuredBy = tb.pair(measuredBy, translated);
                }
            }
        }
        return measuredBy;
    }

    private @Nullable JTerm translateDecreases(Context context,
            ImmutableList<LocationVariable> paramVars,
            @Nullable Map<LocationVariable, JTerm> atPres,
            @Nullable Map<LocationVariable, JTerm> atBefores,
            ImmutableList<LabeledParserRuleContext> originalDecreases) {
        JTerm decreases = null;
        if (!originalDecreases.isEmpty()) {
            for (LabeledParserRuleContext expr : originalDecreases) {
                JTerm translated = new JmlIO(services).context(context).parameters(paramVars)
                        .atPres(atPres).atBefore(atBefores).translateTerm(expr, SpecType.DECREASES);
                if (decreases == null) {
                    decreases = translated;
                } else {
                    decreases = tb.pair(decreases, translated);
                }
            }
        }
        return decreases;
    }

    public String generateName(IProgramMethod pm, TextualJMLSpecCase textualSpecCase,
            Behavior originalBehavior) {
        String customName = textualSpecCase.getName();
        return generateName(pm, originalBehavior, customName);
    }

    public String generateName(IProgramMethod pm, Behavior originalBehavior,
            @Nullable String customName) {
        return ((!(customName == null) && !customName.isEmpty()) ? customName
                : getContractName(pm, originalBehavior));
    }

    private Map<LocationVariable, JTerm> generatePostCondition(ProgramVariableCollection progVars,
            ContractClauses clauses, Behavior originalBehavior) {
        Map<LocationVariable, JTerm> result = new LinkedHashMap<>();
        if (progVars.excVar == null) { // Model methods do not have exceptions
            for (LocationVariable heap : heapLDT().getAllHeaps()) {
                if (clauses.ensures.get(heap) != null) {
                    JTerm post = tb.convertToFormula(clauses.ensures.get(heap));
                    result.put(heap, post);
                }
            }
        } else {
            for (LocationVariable heap : heapLDT().getAllHeaps()) {
                if (clauses.ensures.get(heap) != null) {
                    JTerm excNull = tb.addLabelToAllSubs(
                        (tb.label(tb.equals(tb.var(Objects.requireNonNull(progVars.excVar,
                            "an exceptional behavior has an exception variable")), tb.NULL()),
                            ParameterlessTermLabel.IMPLICIT_SPECIFICATION_LABEL)),
                        new Origin(SpecType.ENSURES));
                    JTerm post1 = (originalBehavior == Behavior.NORMAL_BEHAVIOR
                            ? tb.convertToFormula(clauses.ensures.get(heap))
                            : tb.imp(excNull, tb.convertToFormula(clauses.ensures.get(heap))));
                    JTerm post2 = (originalBehavior == Behavior.EXCEPTIONAL_BEHAVIOR
                            ? tb.and(tb.convertToFormula(clauses.signals),
                                tb.convertToFormula(clauses.signalsOnly))
                            : tb.imp(tb.not(excNull), tb.and(tb.convertToFormula(clauses.signals),
                                tb.convertToFormula(clauses.signalsOnly))));

                    JTerm post = heap == heapLDT().getHeap()
                            ? tb.and(post1, post2)
                            : post1;

                    result.put(heap, post);
                } else {
                    if (clauses.assignables.get(heap) != null) {
                        result.put(heap, tb.tt());
                    }
                }
            }
        }
        return result;
    }

    private Map<LocationVariable, JTerm> generateRepresentsAxioms(
            ProgramVariableCollection progVars,
            ContractClauses clauses, Behavior originalBehavior) {
        Map<LocationVariable, JTerm> result = new LinkedHashMap<>();
        for (LocationVariable heap : heapLDT().getAllHeaps()) {
            if (clauses.axioms.get(heap) != null) {
                result.put(heap, tb.convertToFormula(clauses.axioms.get(heap)));
            }
        }
        return result;
    }

    /**
     * Generate functional operation contracts.
     *
     * @param name base name of the contract (does not have to be unique)
     * @param pm the IProgramMethod to which the contract belongs
     * @param progVars pre-generated collection of variables for the receiver object, operation
     *        parameters, operation result, thrown exception and the pre-heap
     * @param clauses pre-translated JML clauses
     * @return operation contracts including new functional operation contracts
     */
    // measuredBy and the abbreviation prefix (abbrvLhs) are genuinely nullable, but
    // ContractFactory.func/addGlobalDefs only accept @NonNull terms, so they cannot be widened.
    @SuppressWarnings({ "NullAway", "argument.type.incompatible" })
    public ImmutableSet<Contract> createFunctionalOperationContracts(String name, IProgramMethod pm,
            ProgramVariableCollection progVars, ContractClauses clauses,
            Map<LocationVariable, JTerm> posts, Map<LocationVariable, JTerm> axioms) {
        ImmutableSet<Contract> result = DefaultImmutableSet.nil();

        JTerm abbrvLhs = null;
        if (!clauses.abbreviations.isEmpty()) {
            abbrvLhs = tb.sequential(clauses.abbreviations);
        }

        // requires
        Map<LocationVariable, JTerm> pres = new LinkedHashMap<>();
        for (LocationVariable heap : heapLDT().getAllHeaps()) {
            if (clauses.requires.get(heap) != null) {
                JTerm pre = tb.convertToFormula(clauses.requires.get(heap));
                pres.put(heap, pre);
            } else {
                if (clauses.assignables.get(heap) != null) {
                    pres.put(heap, tb.tt());
                }
            }
        }

        // diverges
        if (clauses.diverges.equals(tb.ff())) {
            // create diamond modality contract
            FunctionalOperationContract contract = cf.func(name, pm, true, pres,
                clauses.requiresFree, clauses.measuredBy, posts, clauses.ensuresFree, axioms,
                clauses.assignables, clauses.assignablesFree, clauses.accessibles,
                clauses.hasAssignable, clauses.hasFreeAssignable, progVars);
            contract = cf.addGlobalDefs(contract, abbrvLhs);
            result = result.add(contract);
        } else if (clauses.diverges.equals(tb.tt())) {
            // create box modality contract
            FunctionalOperationContract contract = cf.func(name, pm, false, pres,
                clauses.requiresFree, clauses.measuredBy, posts, clauses.ensuresFree, axioms,
                clauses.assignables, clauses.assignablesFree, clauses.accessibles,
                clauses.hasAssignable, clauses.hasFreeAssignable, progVars);
            contract = cf.addGlobalDefs(contract, abbrvLhs);
            result = result.add(contract);
        } else {
            // create two contracts for each diamond and box modality
            Map<LocationVariable, JTerm> boxPres = new LinkedHashMap<>(pres);
            for (LocationVariable heap : heapLDT().getAllHeaps()) {
                if (clauses.requires.get(heap) != null) {
                    var div = tb.convertToFormula(clauses.diverges);
                    pres.put(heap,
                        tb.andSC(pres.get(heap), tb.not(div)));
                    boxPres.put(heap, tb.andSC(boxPres.get(heap), div));
                    break;
                }
            }
            FunctionalOperationContract contract1 = cf.func(name, pm, true, pres,
                clauses.requiresFree, clauses.measuredBy, posts, clauses.ensuresFree, axioms,
                clauses.assignables, clauses.assignablesFree, clauses.accessibles,
                clauses.hasAssignable, clauses.hasFreeAssignable, progVars);
            contract1 = cf.addGlobalDefs(contract1, abbrvLhs);
            FunctionalOperationContract contract2 = cf.func(name, pm, false, boxPres,
                clauses.requiresFree, clauses.measuredBy, posts, clauses.ensuresFree, axioms,
                clauses.assignables, clauses.assignablesFree, clauses.accessibles,
                clauses.hasAssignable, clauses.hasFreeAssignable, progVars);
            contract2 = cf.addGlobalDefs(contract2, abbrvLhs);
            result = result.add(contract1).add(contract2);
        }
        return result;
    }

    /**
     * Generate dependency operation contract out of the JML accessible clause.
     *
     * @param pm the IProgramMethod to which the contract belongs
     * @param progVars collection of variables for the receiver object, operation parameters,
     *        operation result, thrown exception and the pre-heap
     * @param clauses pre-translated JML clauses
     * @return operation contracts including a new dependency contract
     */
    private ImmutableSet<Contract> createDependencyOperationContract(IProgramMethod pm,
            ProgramVariableCollection progVars, ContractClauses clauses) {
        ImmutableSet<Contract> result = DefaultImmutableSet.nil();

        JTerm abbrvLhs = null;
        if (!clauses.abbreviations.isEmpty()) {
            abbrvLhs = tb.sequential(clauses.abbreviations);
        }

        boolean createContract = true;
        for (LocationVariable heap : HeapContext.getModifiableHeaps(services, false)) {
            Term term1 = Objects.requireNonNull(clauses.accessibles.get(heap),
                "accessible clause for " + heap);
            Term formula1 = tb.allLocs();
            if (RENAMING_TERM_PROPERTY.equalsModThisProperty(term1, formula1)) {
                createContract = false;
                break;
            }
            if (pm.isModel() && pm.getStateCount() > 1) {
                Term term = Objects.requireNonNull(
                    clauses.accessibles.get(Objects.requireNonNull(progVars.atPreVars.get(heap),
                        "atPre variable for " + heap)),
                    "accessible clause at pre");
                Term formula = tb.allLocs();
                if (RENAMING_TERM_PROPERTY.equalsModThisProperty(term, formula)) {
                    createContract = false;
                    break;
                }
            } else if (pm.isModel() && pm.getStateCount() == 0) {
                createContract = false;
                break;
            }
        }
        if (createContract) {
            assert (progVars.selfVar == null) == pm.isStatic();
            final KeYJavaType containerType =
                Objects.requireNonNull(pm.getContainerType(), "container type");
            Map<LocationVariable, JTerm> pres = new LinkedHashMap<>();
            for (LocationVariable heap : heapLDT().getAllHeaps()) {
                if (clauses.requires.get(heap) != null) {
                    final JTerm pre = tb.convertToFormula(clauses.requires.get(heap));
                    pres.put(heap, pre);
                }
            }
            final Contract depContract = cf.dep(containerType, pm, containerType, pres,
                clauses.measuredBy, clauses.accessibles, progVars.selfVar, progVars.paramVars,
                progVars.atPreVars, abbrvLhs);
            result = result.add(depContract);
        }
        return result;
    }

    // -------------------------------------------------------------------------
    // public interface
    // -------------------------------------------------------------------------
    public ClassInvariant createJMLClassInvariant(@NonNull KeYJavaType kjt,
            @Nullable ModifierKind visibility, boolean isStatic,
            @NonNull LabeledParserRuleContext originalInv) {
        var context = Context.inClass(kjt, isStatic, tb);

        // translateToTerm expression
        final JTerm inv0 = new JmlIO(services).context(context).translateTerm(originalInv);
        JTerm inv = tb.convertToFormula(inv0);
        // create invariant
        String name = getDefaultInvName(null, kjt);
        return new ClassInvariantImpl(name, name, kjt, visibility, inv, context.selfVar());
    }

    public ClassInvariant createJMLClassInvariant(KeYJavaType kjt, TextualJMLClassInv textualInv) {
        // check whether the invariant is static
        final ImmutableList<JMLModifier> modifiers = textualInv.getModifiers();
        final boolean isStatic = (modifiers.contains(JMLModifier.STATIC) || // modifier
        // "static"
        // in an interface "static" is the default (see Sect. 2.5 of the
        // reference manual)
                (services.getJavaInfo().isInterface(kjt)
                        && !modifiers.contains(JMLModifier.INSTANCE)));

        // create variable for self
        var context = Context.inClass(kjt, isStatic, tb);

        // translateToTerm expression
        final JTerm inv0 = new JmlIO(services).context(context).translateTerm(textualInv.getInv());
        JTerm inv = tb.convertToFormula(inv0);
        // create invariant
        String name = getDefaultInvName(null, kjt);
        String display = getDefaultInvName(textualInv.getName(), kjt);
        return new ClassInvariantImpl(name, display, kjt, getVisibility(textualInv), inv,
            context.selfVar(), textualInv.isFree());
    }

    public InitiallyClause createJMLInitiallyClause(@NonNull KeYJavaType kjt,
            @Nullable ModifierKind visibility, @NonNull LabeledParserRuleContext original) {
        var context = Context.inClass(kjt, false, tb);

        // translateToTerm expression
        final JTerm inv0 = new JmlIO(services).context(context).translateTerm(original);

        JTerm inv = tb.convertToFormula(inv0);

        // create invariant
        String name = getInicName();
        return new InitiallyClauseImpl(name, name, kjt, ModifierKind.PUBLIC, inv, context.selfVar(),
            original);

    }

    public InitiallyClause createJMLInitiallyClause(KeYJavaType kjt,
            TextualJMLInitially textualInv) {
        return createJMLInitiallyClause(kjt, getVisibility(textualInv), textualInv.getInv());
    }

    public ClassAxiom createJMLRepresents(@NonNull KeYJavaType kjt, ModifierKind visibility,
            @NonNull LabeledParserRuleContext originalRep, boolean isStatic)
            throws SLTranslationException {

        var context = Context.inClass(kjt, isStatic, tb);

        // translateToTerm expression
        final Pair<IObserverFunction, JTerm> rep =
            new JmlIO(services).context(context).translateRepresents(originalRep);
        // represents clauses must be unique per type
        for (Pair<KeYJavaType, IObserverFunction> p : modelFields) {
            if (p.first.equals(kjt) && p.second.equals(rep.first)) {
                throw new SLTranslationException(
                    "JML represents clauses must occur uniquely per type and target.",
                    Location.fromToken(
                        Objects.requireNonNull(originalRep.first, "first child").start));
            }
        }
        modelFields.add(new Pair<>(kjt, rep.first));
        JTerm repFormula = tb.convertToFormula(rep.second);
        // create class axiom
        // The at-pre-vars map is never read (see RepresentsAxiom), and no NPE occurred before,
        // so a requireNonNull here would introduce a new crash; the map is left null.
        @SuppressWarnings({ "NullAway", "argument.type.incompatible" })
        ClassAxiom axiom =
            new RepresentsAxiom("JML represents clause for " + rep.first.name(), rep.first, kjt,
                visibility, null, repFormula, context.selfVar(), ImmutableList.nil(), null);
        return axiom;
    }

    // EISOP: this legacy code path carries null in slots declared non-null
    @SuppressWarnings("argument.type.incompatible")
    public ClassAxiom createJMLRepresents(KeYJavaType kjt, TextualJMLRepresents textualRep)
            throws SLTranslationException {

        boolean isStatic = textualRep.getModifiers().contains(JMLModifier.STATIC);
        var context = Context.inClass(kjt, isStatic, tb);

        // translateToTerm expression
        final LabeledParserRuleContext clause = textualRep.getRepresents();
        final Pair<IObserverFunction, JTerm> rep =
            new JmlIO(services).context(context).translateRepresents(clause);

        // check whether there already is a represents clause
        if (!modelFields.add(new Pair<>(kjt, rep.first))) {
            Token start = Objects.requireNonNull(clause.first, "first child").start;
            throw new SLWarningException(
                "JML represents clauses must occur uniquely per " + "type and target."
                    + "\nAll but one are ignored.",
                Location.fromToken(start));
        }
        // create class axiom
        String name = "JML represents clause for " + rep.first.name();
        String displayName = textualRep.getName() == null ? name
                : "JML represents clause \"" + textualRep.getName() + "\" for " + rep.first.name();
        JTerm repFormula = tb.convertToFormula(rep.second);
        // The at-pre-vars map is never read (see RepresentsAxiom), and no NPE occurred before,
        // so a requireNonNull here would introduce a new crash; the map is left null.
        @SuppressWarnings("NullAway")
        ClassAxiom axiom = new RepresentsAxiom(name, displayName, rep.first, kjt,
            getVisibility(textualRep), null, repFormula, context.selfVar(), ImmutableList.nil(),
            null);
        return axiom;
    }

    /**
     * Creates a class axiom from a textual JML representation. As JML axioms are always without
     * modifiers, they are implicitly non-static and public.
     *
     * @param kjt the type where the axiom is declared
     * @param textual textual representation
     * @return created {@link ClassAxiom}
     */
    public ClassAxiom createJMLClassAxiom(@NonNull KeYJavaType kjt, TextualJMLClassAxiom textual) {
        LabeledParserRuleContext originalRep = textual.getAxiom();
        if (originalRep == null) {
            throw new NullPointerException();
        }

        var context = Context.inClass(kjt, false, tb);

        // translate expression
        final JTerm inv0 = new JmlIO(services).context(context).translateTerm(originalRep);
        final JTerm ax = tb.convertToFormula(inv0);

        // create class axiom
        String name = "class axiom in " + kjt.getFullName();
        String displayName = textual.getName() == null ? name
                : "class axiom \"" + textual.getName() + "\" in " + kjt.getFullName();
        return new ClassAxiomImpl(name, displayName, kjt, ModifierKind.PUBLIC, ax,
            context.selfVar());
    }

    public Contract createJMLDependencyContract(@Nullable KeYJavaType kjt,
            @Nullable LocationVariable targetHeap, @Nullable LabeledParserRuleContext originalDep) {
        if (kjt == null) {
            throw new NullPointerException();
        }
        if (originalDep == null) {
            throw new NullPointerException();
        }

        var context = Context.inClass(kjt, false, tb);

        // translateToTerm expression
        TranslatedDependencyContract dep =
            new JmlIO(services).context(context).translateDependencyContract(originalDep);
        return cf.dep(kjt, Objects.requireNonNull(targetHeap, "target heap"), dep,
            dep.observerFunction().isStatic() ? null : context.selfVar());
    }

    public Contract createJMLDependencyContract(KeYJavaType kjt, TextualJMLDepends textualDep) {
        LabeledParserRuleContext dep = null;
        LocationVariable targetHeap = null;
        for (LocationVariable heap : HeapContext.getModifiableHeaps(services, false)) {
            ImmutableList<LabeledParserRuleContext> depends = textualDep.getDepends(heap.name());
            if (!depends.isEmpty()) {
                dep = textualDep.getDepends(heap.name()).head();
                targetHeap = heap;
                break;
            }
        }
        return createJMLDependencyContract(kjt, targetHeap, dep);
    }

    /**
     * Creates operation contracts out of the passed JML specification.
     *
     * @param pm corresponding program method
     * @param textualSpecCase textual representation of spec
     * @return created JML operation contracts
     * @throws SLTranslationException a translation exception
     */
    public ImmutableSet<Contract> createJMLOperationContracts(IProgramMethod pm,
            TextualJMLSpecCase textualSpecCase) throws SLTranslationException {
        if (pm == null) {
            throw new NullPointerException();
        }
        if (textualSpecCase == null) {
            throw new NullPointerException();
        }

        Behavior originalBehavior =
            pm.isModel() ? Behavior.MODEL_BEHAVIOR : textualSpecCase.getBehavior();

        String name = generateName(pm, textualSpecCase, originalBehavior);

        // prepare program variables, translateToTerm JML clauses and generate
        // post
        // condition

        ProgramVariableCollection progVars =
            createProgramVariables(pm, paramVars(pm, textualSpecCase));
        var context = Context.inMethodWithSelfVar(pm, progVars.selfVar);
        ContractClauses clauses =
            translateJMLClauses(textualSpecCase, context, progVars, originalBehavior);
        Map<LocationVariable, JTerm> posts =
            generatePostCondition(progVars, clauses, originalBehavior);
        Map<LocationVariable, JTerm> axioms =
            generateRepresentsAxioms(progVars, clauses, originalBehavior);

        // create contracts
        ImmutableSet<Contract> result = DefaultImmutableSet.nil();
        result = result.union(createInformationFlowContracts(clauses, pm, progVars));
        result = result.union(
            createFunctionalOperationContracts(name, pm, progVars, clauses, posts, axioms));
        result = result.union(createDependencyOperationContract(pm, progVars, clauses));

        return result;
    }

    public ImmutableSet<MergeContract> createJMLMergeContracts(final IProgramMethod method,
            final MergePointStatement mps, final TextualJMLMergePointDecl mergePointDecl)
            throws SLTranslationException {

        final JmlParser.Merge_point_statementContext ctx = mergePointDecl.getMergeProc();

        // default merge procedure is MergeByIfThenElse
        final String mergeProcStr = ctx.proc == null ? MergeByIfThenElse.instance().toString()
                : ctx.proc.getText().replaceAll("\"", "");

        MergeProcedure mergeProc = MergeProcedure.getProcedureByName(mergeProcStr);
        if (mergeProc == null) {
            throw new SLTranslationException(
                format("Unknown merge procedure: \"%s\"", mergeProcStr),
                mergePointDecl.getLocation());
        }
        ImmutableSet<MergeContract> result = DefaultImmutableSet.nil();

        KeYJavaType kjt = Objects.requireNonNull(method.getContainerType(), "container type");
        if (mergeProc instanceof UnparametricMergeProcedure) {
            final UnparameterizedMergeContract unparameterizedMergeContract =
                new UnparameterizedMergeContract(mergeProc, mps, kjt);
            result = result.add(unparameterizedMergeContract);
        } else if (mergeProc instanceof ParametricMergeProcedure) { // arguments expected looking
            // for params
            if (!(mergeProc instanceof MergeWithPredicateAbstraction)) {
                throw new IllegalStateException("Currently, MergeWithPredicateAbstraction(Factory) "
                    + "is the only supported ParametricMergeProcedure");
            }

            // @formatter:off
            // Expected merge params structure:
            // merge_params <LATTICE-TYPE>: (<TYPE> <PLACHOLDER>) -> {<JML-FORMULA>}
            // @formatter:on
            final ProgramVariableCollection progVars = createProgramVariables(method);
            var context = Context.inMethodWithSelfVar(method, progVars.selfVar);

            // Determine the variables in "\old(...)" expressions and register
            // remembrance variables for them
            final ImmutableList<LocationVariable> params =
                Objects.requireNonNull(method.collectParameters(), "parameters");
            final Map<LocationVariable, JTerm> atPres = new LinkedHashMap<>();
            final ImmutableList<LocationVariable> allHeaps =
                heapLDT().getAllHeaps();
            allHeaps.forEach(
                heap -> atPres.put(heap, tb.var(tb.atPreVar(heap.toString(), heap.sort(), false))));
            params.forEach(param -> atPres.put(param,
                tb.var(tb.atPreVar(param.toString(), param.sort(), false))));

            final MergeParamsSpec specs = new JmlIO(services).context(context)
                    .parameters(append(ImmutableList.nil(), params))
                    .resultVariable(progVars.resultVar).exceptionVariable(progVars.excVar)
                    .atPres(atPres).translateMergeParams(ctx.mergeparamsspec());

            final Stream<JTerm> stream = specs.predicates().stream();
            final List<AbstractionPredicate> abstractionPredicates =
                stream.map(t -> AbstractionPredicate.create(t, specs.placeholder(), services))
                        .collect(Collectors.toList());

            result = result.add(new PredicateAbstractionMergeContract(mps, atPres, kjt,
                specs.latticeType(), abstractionPredicates));
        } else {
            throw new IllegalStateException(
                "MergeProcedures should either be an UnparametricMergeProcedure or a ParametricMergeProcedure");
        }
        return result;
    }

    /**
     * Creates a set of block contracts for a block from a textual specification case.
     *
     * @param method the method containing the block.
     * @param labels all labels belonging to the block.
     * @param block the block which the block contracts belong to.
     * @param specificationCase the textual specification case.
     * @return a set of block contracts for a block from a textual specification case.
     * @throws SLTranslationException translation exception
     */
    public ImmutableSet<BlockContract> createJMLBlockContracts(IProgramMethod method,
            List<Label> labels, StatementBlock block, TextualJMLSpecCase specificationCase)
            throws SLTranslationException {
        if (specificationCase.isLoopContract()) {
            return DefaultImmutableSet.nil();
        }

        final Behavior behavior = specificationCase.getBehavior();
        final AuxiliaryContract.Variables variables =
            AuxiliaryContract.Variables.create(block, labels, method, services);
        final ProgramVariableCollection programVariables =
            createProgramVariables(method, block, variables);
        var context = Context.inMethodWithSelfVar(method, programVariables.selfVar);
        final ContractClauses clauses =
            translateJMLClauses(specificationCase, context, programVariables, behavior);
        return new BlockContractImpl.Creator("JML " + behavior + "block contract", block, labels,
            method, behavior, variables, clauses.requires, clauses.requiresFree, clauses.measuredBy,
            clauses.ensures, clauses.ensuresFree, clauses.infFlowSpecs, clauses.breaks,
            clauses.continues, clauses.returns, clauses.signals, clauses.signalsOnly,
            clauses.diverges, clauses.assignables, clauses.assignablesFree,
            clauses.hasAssignable, clauses.hasFreeAssignable, services).create();
    }

    /**
     * Creates a set of loop contracts for a loop from a textual specification case.
     *
     * @param method the method containing the block.
     * @param labels all labels belonging to the block.
     * @param loop the loop which the loop contracts belong to.
     * @param specificationCase the textual specification case.
     * @return a set of loop contracts for a block from a textual specification case.
     * @throws SLTranslationException a translation exception
     */
    public ImmutableSet<LoopContract> createJMLLoopContracts(final IProgramMethod method,
            final List<Label> labels, final LoopStatement loop,
            final TextualJMLSpecCase specificationCase) throws SLTranslationException {
        if (!specificationCase.isLoopContract()) {
            return DefaultImmutableSet.nil();
        }

        final Behavior behavior = specificationCase.getBehavior();
        final AuxiliaryContract.Variables variables =
            AuxiliaryContract.Variables.create(loop, labels, method, services);
        final ProgramVariableCollection programVariables =
            createProgramVariables(method, loop, variables);
        var context = Context.inMethod(method, tb);
        final ContractClauses clauses =
            translateJMLClauses(specificationCase, context, programVariables, behavior);
        return new LoopContractImpl.Creator("JML " + behavior + "loop contract", loop, labels,
            method, behavior, variables, clauses.requires, clauses.requiresFree, clauses.measuredBy,
            clauses.ensures, clauses.ensuresFree, clauses.infFlowSpecs, clauses.breaks,
            clauses.continues, clauses.returns, clauses.signals, clauses.signalsOnly,
            clauses.diverges, clauses.assignables, clauses.assignablesFree, clauses.hasAssignable,
            clauses.hasFreeAssignable, clauses.decreases, services)
                .create();
    }

    /**
     * Creates a set of loop contracts for a block from a textual specification case.
     *
     * @param method the method containing the block.
     * @param labels all labels belonging to the block.
     * @param block the block which the loop contracts belong to.
     * @param specificationCase the textual specification case.
     * @return a set of loop contracts for a block from a textual specification case.
     * @throws SLTranslationException a translation exception
     */
    public ImmutableSet<LoopContract> createJMLLoopContracts(IProgramMethod method,
            List<Label> labels, StatementBlock block, TextualJMLSpecCase specificationCase)
            throws SLTranslationException {

        if (!specificationCase.isLoopContract()) {
            return DefaultImmutableSet.nil();
        }

        final Behavior behavior = specificationCase.getBehavior();
        final AuxiliaryContract.Variables variables =
            AuxiliaryContract.Variables.create(block, labels, method, services);
        final ProgramVariableCollection programVariables =
            createProgramVariables(method, block, variables);
        var context = Context.inMethod(method, tb);
        final ContractClauses clauses =
            translateJMLClauses(specificationCase, context, programVariables, behavior);
        return new LoopContractImpl.Creator("JML " + behavior + "loop contract", block, labels,
            method, behavior, variables, clauses.requires, clauses.requiresFree, clauses.measuredBy,
            clauses.ensures, clauses.ensuresFree, clauses.infFlowSpecs, clauses.breaks,
            clauses.continues, clauses.returns, clauses.signals, clauses.signalsOnly,
            clauses.diverges, clauses.assignables, clauses.assignablesFree, clauses.hasAssignable,
            clauses.hasFreeAssignable, clauses.decreases, services)
                .create();
    }

    private ProgramVariableCollection createProgramVariablesForStatement(Statement statement,
            IProgramMethod pm) {
        final Map<LocationVariable, LocationVariable> atPreVars = new LinkedHashMap<>();
        for (LocationVariable heap : heapLDT().getAllHeaps()) {
            atPreVars.put(heap, tb.atPreVar(heap.toString(), heap.sort(), true));
        }
        final ImmutableList<LocationVariable> parameters =
            Objects.requireNonNull(pm.collectParameters(), "parameters");
        for (LocationVariable parameter : parameters) {
            atPreVars.put(parameter, tb.atPreVar(parameter.toString(),
                Objects.requireNonNull(parameter.getTypeReference(), "type reference"), true));
        }
        final ImmutableList<LocationVariable> paramVars =
            append(Objects.requireNonNull(collectLocalVariablesVisibleTo(statement, pm),
                "visible local variables"), parameters);
        return new ProgramVariableCollection(
            tb.selfVar(pm, new TypeRef(
                Objects.requireNonNull(pm.getContainerType(), "container type")), false),
            paramVars, tb.resultVar(pm, false), tb.excVar(pm, false), atPreVars, termify(atPreVars),
            Collections.emptyMap(), // should be the pre-state of the enclosing contract
            Collections.emptyMap() // ignore for now
        );
    }

    /**
     * Translates the condition Term of a JmlAssert statement.
     *
     * @param jmlAssert the statement to create the condition for
     * @param pm the enclosing method
     */
    public void translateJmlAssertCondition(final JmlAssert jmlAssert, final IProgramMethod pm) {
        final ProgramVariableCollection pv = createProgramVariablesForStatement(jmlAssert, pm);
        var io = new JmlIO(services).context(Context.inMethod(pm, tb))
                .selfVar(pv.selfVar)
                .parameters(pv.paramVars)
                .resultVariable(pv.resultVar)
                .exceptionVariable(pv.excVar)
                .atPres(pv.atPres)
                .atBefore(pv.atBefores);
        ImmutableList<LocationVariable> varsInProof = jmlAssert.collectVariablesInProof(io);
        io.parameters(pv.paramVars.prepend(varsInProof));
        ImmutableList<JTerm> terms = jmlAssert.collectTerms().map(io::translateTerm);
        services.getSpecificationRepository().addStatementSpec(
            jmlAssert,
            new SpecificationRepository.JmlStatementSpec(pv, terms));
    }

    public @Nullable String checkSetStatementAssignee(JTerm assignee) {
        if (assignee.op() instanceof LocationVariable variable) {
            if (variable.isGhost()) {
                return null;
            } else {
                return variable + " is not a ghost variable";
            }
        } else if (heapLDT().isSelectOp(assignee.op())) {
            JTerm field = assignee.subs().last();
            Operator op = field.op();
            SplitFieldName split = HeapLDT.trySplitFieldName(op);
            if (split != null) {
                ProgramVariable attribute = Objects.requireNonNull(
                    services.getJavaInfo().getAttribute(split.attributeName(), split.className()),
                    "attribute");
                if (attribute.isGhost()) {
                    return null;
                } else {
                    return op + " is not a ghost field";
                }
            } else if (op.equals(heapLDT().getArr())) {
                return "Arrays are not writeable using set statements";
            } else {
                return op + " is not a class field";
            }
        } else {
            return "Neither a field access nor a local variable access";
        }
    }

    /**
     * Translates a set statement.
     *
     * @param statement the set statement
     * @param pm the enclosing method
     */
    public void translateSetStatement(final SetStatement statement, final IProgramMethod pm)
            throws SLTranslationException {
        final var pv = createProgramVariablesForStatement(statement, pm);
        KeyAst.SetStatementContext setStatementContext = statement.getParserContext();
        var io = new JmlIO(services).context(Context.inMethod(pm, tb)).selfVar(pv.selfVar)
                .parameters(pv.paramVars)
                .resultVariable(pv.resultVar).exceptionVariable(pv.excVar).atPres(pv.atPres)
                .atBefore(pv.atBefores);
        JTerm assignee = io.translateTerm(setStatementContext.getAssignee());
        assignee = resolveFinalAssignee(assignee);
        JTerm value = io.translateTerm(setStatementContext.getValue());
        if (value.sort() == JavaDLTheory.FORMULA) {
            value = tb.convertToBoolean(value);
        }
        String error = checkSetStatementAssignee(assignee);
        if (error != null) {
            throw new SLTranslationException(
                "Invalid assignment target for set statement: " + error,
                setStatementContext.getStartLocation());
        }

        services.getSpecificationRepository().addStatementSpec(
            statement,
            new SpecificationRepository.JmlStatementSpec(pv, ImmutableList.of(assignee, value)));
    }

    /**
     * If the LHS of a set statement has been translated into a final term, this method undoes this
     * encoding since LHS need to be encoded as select terms for KeY's mechanisms to works.
     *
     * @param assignee the LHS term of an assignment
     * @return the term that should be used as the LHS of the assignment
     */
    private JTerm resolveFinalAssignee(JTerm assignee) {
        if (heapLDT().isFinalOp(assignee.op())) {
            ParametricFunctionInstance finalOp = assignee.op(ParametricFunctionInstance.class);
            return tb.select(
                finalOp.sort(),
                tb.getBaseHeap(),
                assignee.sub(0),
                assignee.sub(1));
        } else {
            return assignee;
        }
    }

    /**
     * Creates a program variable collection for a specified block. This collection contains all
     * program variables that occur freely in the block as parameters (i.e., in
     * {@link ProgramVariableCollection#paramVars}).
     *
     * @param method the method containing the block.
     * @param block the block.
     * @param variables an instance of {@link AuxiliaryContract.Variables} for the block.
     */
    private ProgramVariableCollection createProgramVariables(final IProgramMethod method,
            final JavaStatement block, final AuxiliaryContract.Variables variables) {
        final Map<LocationVariable, LocationVariable> remembranceVariables =
            variables.combineRemembranceVariables();
        final Map<LocationVariable, LocationVariable> outerRemembranceVariables =
            variables.combineOuterRemembranceVariables();

        ImmutableList<LocationVariable> vars;
        final ImmutableList<LocationVariable> parameters =
            Objects.requireNonNull(method.collectParameters(), "parameters");

        SourceElement first = block.getFirstElement();
        while (first instanceof LabeledStatement) {
            first = ((LabeledStatement) first).getBody();
        }

        if (first instanceof For) {
            vars = append(Objects.requireNonNull(
                collectLocalVariables(Objects.requireNonNull(method.getBody(), "method body"),
                    (For) first),
                "loop variables"), parameters)
                    .append(Objects.requireNonNull(collectLocalVariablesVisibleTo(block, method),
                        "visible local variables"));
        } else {
            vars = append(ImmutableList.nil(), parameters)
                    .append(Objects.requireNonNull(collectLocalVariablesVisibleTo(block, method),
                        "visible local variables"));
        }

        return new ProgramVariableCollection(variables.self, vars, variables.result,
            variables.exception, outerRemembranceVariables, termify(outerRemembranceVariables),
            remembranceVariables, termify(remembranceVariables));
    }

    private Map<LocationVariable, JTerm> termify(
            final Map<LocationVariable, LocationVariable> remembranceVariables) {
        final Map<LocationVariable, JTerm> result = new LinkedHashMap<>();
        for (Map.Entry<LocationVariable, LocationVariable> remembranceVariable : remembranceVariables
                .entrySet()) {
            result.put(remembranceVariable.getKey(), tb.var(remembranceVariable.getValue()));
        }
        return result;
    }

    protected @Nullable ImmutableList<LocationVariable> collectLocalVariablesVisibleTo(
            final Statement statement, final IProgramMethod method) {
        return collectLocalVariablesVisibleTo(statement,
            Objects.requireNonNull(method.getBody(), "method body"));
    }

    private @Nullable ImmutableList<LocationVariable> collectLocalVariablesVisibleTo(
            Statement statement,
            StatementContainer container) {
        ImmutableList<LocationVariable> result = ImmutableList.nil();
        final int statementCount = container.getStatementCount();
        for (int i = 0; i < statementCount; i++) {
            final Statement s = container.getStatementAt(i);
            if (s instanceof For) {
                final ImmutableList<VariableSpecification> variables =
                    ((For) s).getVariablesInScope();
                for (int j = 0; j < variables.size(); j++) {
                    result =
                        result.prepend((LocationVariable) variables.get(j).getProgramVariable());
                }
            }
            if (s == statement) {
                return result;
            } else if (s instanceof LocalVariableDeclaration) {
                final ImmutableList<VariableSpecification> variables =
                    ((LocalVariableDeclaration) s).getVariables();
                for (int j = 0; j < variables.size(); j++) {
                    result =
                        result.prepend((LocationVariable) variables.get(j).getProgramVariable());
                }
            } else if (s instanceof StatementContainer) {
                final ImmutableList<LocationVariable> visibleLocalVariables =
                    collectLocalVariablesVisibleTo(statement, (StatementContainer) s);
                if (visibleLocalVariables != null) {
                    result = result.prepend(visibleLocalVariables);
                    return result;
                }
            } else if (s instanceof BranchStatement branch) {
                final int branchCount = branch.getBranchCount();
                for (int j = 0; j < branchCount; j++) {
                    final ImmutableList<LocationVariable> visibleLocalVariables =
                        collectLocalVariablesVisibleTo(statement, branch.getBranchAt(j));
                    if (visibleLocalVariables != null) {
                        result = result.prepend(visibleLocalVariables);
                        return result;
                    }
                }
            }
        }
        return null;
    }

    private LoopSpecification createJMLLoopInvariant(IProgramMethod pm, LoopStatement loop,
            Map<String, ImmutableList<LabeledParserRuleContext>> originalInvariants,
            Map<String, ImmutableList<LabeledParserRuleContext>> originalFreeInvariants,
            Map<String, ImmutableList<LabeledParserRuleContext>> originalModifiables,
            Map<String, ImmutableList<LabeledParserRuleContext>> originalFreeModifiables,
            ImmutableList<LabeledParserRuleContext> originalInfFlowSpecs,
            @Nullable LabeledParserRuleContext originalVariant) {
        assert pm != null;
        assert loop != null;
        assert originalInvariants != null;
        assert originalModifiables != null;
        assert originalInfFlowSpecs != null;

        // create variables for self, parameters, other relevant local variables
        // (disguised as parameters to the translator) and the map for
        // atPre-Functions
        var context = Context.inMethod(pm, tb);
        final ImmutableList<LocationVariable> paramVars =
            Objects.requireNonNull(pm.collectParameters(), "parameters");
        LocationVariable resultVar = tb.resultVar(pm, false);
        LocationVariable excVar = tb.excVar(pm, false); // only for information
        // flow

        final ImmutableList<LocationVariable> allHeaps =
            heapLDT().getAllHeaps();

        final Map<LocationVariable, JTerm> atPres = createAtPres(paramVars, allHeaps, tb);

        ImmutableList<LocationVariable> localVars =
            Objects.requireNonNull(
                collectLocalVariables(Objects.requireNonNull(pm.getBody(), "method body"), loop),
                "local variables");
        ImmutableList<LocationVariable> allVars = append(localVars, paramVars);

        // translateToTerm invariant
        final Map<LocationVariable, JTerm> invariants = translateToTermInvariants(context,
            originalInvariants, allVars, allHeaps, atPres, services, tb);

        Map<LocationVariable, JTerm> freeInvariants = translateToTermFreeInvariants(context,
            originalFreeInvariants, allVars, allHeaps, atPres, services, tb);

        // translateToTerm modifiable
        Map<LocationVariable, JTerm> modifiables =
            translateToTermModifiable(context, atPres, allVars, originalModifiables, false);
        Map<LocationVariable, JTerm> freeModifiables =
            translateToTermModifiable(context, atPres, allVars, originalFreeModifiables, true);


        // translateToTerm infFlowSpecs
        Map<LocationVariable, ImmutableList<InfFlowSpec>> infFlowSpecs =
            translateToTermInfFlowSpecs(context, resultVar, excVar, allVars, allHeaps,
                originalInfFlowSpecs);

        // translateToTerm variant
        JTerm variant = translateToTermVariant(context, atPres, allVars, originalVariant);

        ImmutableList<JTerm> localIns = tb.var(MiscTools.getLocalIns(loop, services));
        ImmutableList<JTerm> localOuts = tb.var(MiscTools.getLocalOuts(loop, services));

        // create loop invariant annotation
        JTerm selfTerm = context.selfVar() == null ? null : tb.var(context.selfVar());

        return new LoopSpecImpl(loop, pm,
            Objects.requireNonNull(pm.getContainerType(), "container type"), invariants,
            freeInvariants, modifiables, freeModifiables, infFlowSpecs, variant, selfTerm,
            localIns, localOuts, atPres);
    }

    private @Nullable JTerm translateToTermVariant(Context context,
            Map<LocationVariable, JTerm> atPres,
            ImmutableList<LocationVariable> allVars,
            @Nullable LabeledParserRuleContext originalVariant) {
        final JTerm variant;
        if (originalVariant == null) {
            variant = null;
        } else {
            variant = new JmlIO(services).context(context).parameters(allVars).atPres(atPres)
                    .atBefore(atPres).translateTerm(originalVariant, SpecType.DECREASES);
        }
        return variant;
    }

    private Map<LocationVariable, ImmutableList<InfFlowSpec>> translateToTermInfFlowSpecs(
            Context context, @Nullable LocationVariable resultVar, LocationVariable excVar,
            ImmutableList<LocationVariable> allVars, final ImmutableList<LocationVariable> allHeaps,
            ImmutableList<LabeledParserRuleContext> originalInfFlowSpecs) {
        Map<LocationVariable, ImmutableList<InfFlowSpec>> infFlowSpecs = new LinkedHashMap<>();
        ImmutableList<InfFlowSpec> infFlowSpecTermList;
        final LocationVariable baseHeap = heapLDT().getHeap();
        for (LocationVariable heap : allHeaps) {
            if (!originalInfFlowSpecs.isEmpty() && heap.equals(baseHeap)) {
                infFlowSpecTermList = translateInfFlowSpecClauses(context, allVars, resultVar,
                    excVar, originalInfFlowSpecs);
            } else {
                infFlowSpecTermList = ImmutableList.nil();
            }
            infFlowSpecs.put(heap, infFlowSpecTermList);
        }
        return infFlowSpecs;
    }

    private Map<LocationVariable, JTerm> translateToTermModifiable(Context context,
            Map<LocationVariable, JTerm> atPres, ImmutableList<LocationVariable> allVars,
            Map<String, ImmutableList<LabeledParserRuleContext>> originalModifiables,
            boolean free) {
        Map<LocationVariable, JTerm> modifiables = new LinkedHashMap<>();
        for (String h : originalModifiables.keySet()) {
            LocationVariable heap =
                heapLDT().getHeapForName(new Name(h));
            if (heap == null) {
                continue;
            }
            JTerm a;
            ImmutableList<LabeledParserRuleContext> as = originalModifiables.get(h);
            if (as.isEmpty()) {
                if (free) {
                    a = tb.strictlyNothing();
                } else {
                    a = tb.allLocs();
                }
            } else {
                a = tb.empty();
                for (LabeledParserRuleContext expr : as) {
                    JTerm translated =
                        new JmlIO(services).context(context).parameters(allVars).atPres(atPres)
                                .atBefore(atPres).translateTerm(expr,
                                    free ? SpecType.ASSIGNABLE_FREE : SpecType.ASSIGNABLE);
                    a = tb.union(a, translated);
                }
            }
            modifiables.put(heap, a);
        }
        return modifiables;
    }

    // ImmutableList does not accept lists of subclasses to #append and cannot
    // be lifted without changing the interface.
    // Hence this little helper.
    private ImmutableList<LocationVariable> append(ImmutableList<LocationVariable> localVars,
            ImmutableList<LocationVariable> paramVars) {
        ImmutableList<LocationVariable> result = ImmutableList.nil();
        for (LocationVariable param : paramVars) {
            result = result.prepend(param);
        }
        return result.prepend(localVars);
    }

    public LoopSpecification createJMLLoopInvariant(IProgramMethod pm, LoopStatement loop,
            TextualJMLLoopSpec textualLoopSpec) {
        return createJMLLoopInvariant(pm, loop, textualLoopSpec.getInvariants(),
            textualLoopSpec.getFreeInvariants(), textualLoopSpec.getAssignablesInit(),
            textualLoopSpec.getAssignablesFreeInit(), textualLoopSpec.getInfFlowSpecs(),
            textualLoopSpec.getVariant());
    }

    /**
     * Translate initially clause to a contract for the given constructor. Exception is thrown if
     * the methods passed is not a constructor. For an initially clause <tt>ini</tt> the resulting
     * contract looks like:<br>
     * <tt>requires true;<br>ensures ini;<br>signals (Exception) ini;<br>diverges true;</tt>
     *
     * @param ini initially clause
     * @param pm constructor
     * @return the translated (functional operation) contract
     * @throws SLTranslationException a translation exception
     */
    public FunctionalOperationContract initiallyClauseToContract(InitiallyClause ini,
            IProgramMethod pm) throws SLTranslationException {
        final ImmutableList<JMLModifier> modifiers =
            ImmutableList.<JMLModifier>singleton(JMLModifier.PRIVATE);
        final TextualJMLSpecCase specCase = new TextualJMLSpecCase(modifiers, Behavior.NONE);
        specCase.addName(ini.getName());
        for (LabeledParserRuleContext context : createPrecond(pm, ini.getOriginalSpec())) {
            specCase.addClause(REQUIRES, context);
        }

        final String invariantFor = "\\invariant_for(this)";
        final LabeledParserRuleContext ctxFor = new LabeledParserRuleContext(
            JmlFacade.parseExpr(invariantFor), ParameterlessTermLabel.IMPLICIT_SPECIFICATION_LABEL);

        specCase.addClause(ENSURES, ctxFor);
        specCase.addClause(ENSURES, ini.getOriginalSpec());

        specCase.addClause(SIGNALS, ctxFor);
        specCase.addClause(SIGNALS, ini.getOriginalSpec());

        specCase.addClause(DIVERGES, JmlFacade.parseExpr("true"));

        ImmutableSet<Contract> resultList = createJMLOperationContracts(pm, specCase);
        assert resultList.size() == 1;
        Contract result = resultList.toArray(new Contract[1])[0];
        assert result instanceof FunctionalOperationContract;
        return ((FunctionalOperationContract) result);
    }

    private ImmutableList<LabeledParserRuleContext> createPrecond(IProgramMethod pm,
            LabeledParserRuleContext originalSpec) {
        ImmutableList<LabeledParserRuleContext> res = ImmutableList.nil();
        // TODO: add static invariant
        MethodDeclaration methodDeclaration =
            Objects.requireNonNull(pm.getMethodDeclaration(), "method declaration");
        for (ParameterDeclaration p : methodDeclaration.getParameters()) {
            if (!JMLInfoExtractor.parameterIsNullable(pm, p)) {
                final VariableSpecification variableSpecification =
                    Objects.requireNonNull(p.getVariableSpecification(),
                        "variable specification");
                final ImmutableSet<LabeledParserRuleContext> nonNullPositionedString =
                    JMLSpecExtractor.createNonNullPositionedString(variableSpecification.getName(),
                        Objects.requireNonNull(Objects.requireNonNull(
                            variableSpecification.getProgramVariable(), "program variable")
                                .getKeYJavaType(),
                            "key Java type"),
                        false,
                        Location.fromToken(
                            Objects.requireNonNull(originalSpec.first, "first child").start),
                        services);
                res = res.append(nonNullPositionedString);
            }
        }
        return res;
    }
}
