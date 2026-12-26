/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.init;

import java.util.*;

import de.uka.ilkd.key.java.JavaInfo;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.ldt.HeapLDT;
import de.uka.ilkd.key.ldt.JavaDLTheory;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.TermBuilder;
import de.uka.ilkd.key.logic.op.*;
import de.uka.ilkd.key.nparser.KeyAst;
import de.uka.ilkd.key.proof.Node;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.proof.ProofAggregate;
import de.uka.ilkd.key.proof.mgt.AxiomJustification;
import de.uka.ilkd.key.proof.mgt.SpecificationRepository;
import de.uka.ilkd.key.rule.NoPosTacletApp;
import de.uka.ilkd.key.rule.Taclet;
import de.uka.ilkd.key.settings.Configuration;
import de.uka.ilkd.key.speclang.*;

import org.key_project.logic.Namespace;
import org.key_project.logic.op.Function;
import org.key_project.logic.sort.Sort;
import org.key_project.util.collection.DefaultImmutableSet;
import org.key_project.util.collection.ImmutableList;
import org.key_project.util.collection.ImmutableSet;
import org.key_project.util.collection.Pair;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;


/**
 * An abstract proof obligation implementing common functionality.
 *
 * <p>
 * The {@link #tb} field is assigned by {@code postInit()} in every subclass before any of the
 * proof-obligation building steps run (each subclass invokes {@code postInit()} at the very
 * beginning of its {@code readProblem()}); it is never read before that assignment. It is declared
 * {@code @Nullable} since it cannot be assigned in the constructor -- the term builder has to be
 * built from the proof-specific {@link Services} that {@code postInit()} derives. The dereferences
 * of {@code tb} in these helpers are therefore suppressed with scoped keys.
 */
@NullMarked
public abstract class AbstractPO implements IPersistablePO {

    protected @Nullable TermBuilder tb;
    protected final InitConfig environmentConfig;
    protected Services environmentServices;
    protected final JavaInfo javaInfo;
    protected final HeapLDT heapLDT;
    protected final SpecificationRepository specRepos;
    protected final String name;
    protected ImmutableSet<NoPosTacletApp> taclets;
    protected @Nullable JTerm[] poTerms;
    protected @Nullable String[] poNames;
    private KeyAst.@Nullable Declarations header;
    private @Nullable ProofAggregate proofAggregate;


    // fields used by Tarjan Algorithm
    private final HashMap<Pair<Sort, IObserverFunction>, ImmutableSet<Pair<Sort, IObserverFunction>>> allSCCs =
        new HashMap<>();
    private final HashMap<Pair<Sort, IObserverFunction>, Vertex> vertices = new HashMap<>();
    private final ArrayDeque<Vertex> stack = new ArrayDeque<>();


    /**
     * number of currently visited nodes
     */
    private int index = 0;


    // -------------------------------------------------------------------------
    // constructors
    // -------------------------------------------------------------------------
    /**
     * The proof-obligation terms are produced by {@code assignPOTerms(JTerm...)} after construction
     * (and are {@code @Nullable} until then); the difference is suppressed with a scoped key. The
     * heap LDT of a fully configured {@link InitConfig} is always present (it is part of the JavaDL
     * theory, see the assertion in {@code ProblemInitializer}); the lookups below and the resulting
     * assignments into final fields are suppressed with scoped keys.
     */
    @SuppressWarnings({ "NullAway", "initialization.fields.uninitialized",
        "assignment.type.incompatible" })
    protected AbstractPO(InitConfig initConfig, String name) {
        this.environmentConfig = initConfig;
        this.environmentServices = initConfig.getServices();
        this.javaInfo = initConfig.getServices().getJavaInfo();
        this.heapLDT = initConfig.getServices().getTypeConverter().getHeapLDT();
        this.specRepos = initConfig.getServices().getSpecificationRepository();
        this.name = name;
        taclets = DefaultImmutableSet.nil();
    }


    // -------------------------------------------------------------------------
    // methods for use in subclasses
    // -------------------------------------------------------------------------
    /**
     * Returns the axioms whose target is the observer of the pair and whose class is the sort of
     * the pair or a supertype of it.
     *
     * @param axiomsByTarget the axioms by their targets
     */
    private static List<ClassAxiom> getAxiomsForObserver(Pair<Sort, IObserverFunction> usedObs,
            Map<IObserverFunction, List<ClassAxiom>> axiomsByTarget) {
        final List<ClassAxiom> result = new ArrayList<>();
        for (ClassAxiom axiom : axiomsByTarget.getOrDefault(usedObs.second, List.of())) {
            Sort axiomSort = axiom.getKJT().getSort();
            if (axiomSort != null && usedObs.first.extendsTrans(axiomSort)) {
                result.add(axiom);
            }
        }
        return result;
    }

    /// Queries the registered (dynamic) taclet generators.
    /// The taclet generator receives the `initConfig` to add further taclets to the proof.
    /// @see TacletPOGenerator
    protected void generateDynamicTaclets(InitConfig initConfig) {
        var generators = ServiceLoader.load(TacletPOGenerator.class);
        generators.forEach(it -> it.generate(this, initConfig, specRepos));
    }


    protected ImmutableSet<ClassAxiom> selectClassAxioms(KeYJavaType selfKJT) {
        return specRepos.getClassAxioms(selfKJT);
    }


    protected void collectClassAxioms(KeYJavaType selfKJT, InitConfig proofConfig) {
        registerClassAxiomTaclets(selfKJT, proofConfig);
    }

    public void register(Taclet t, InitConfig proofConfig) {
        assert t != null;
        taclets = taclets.add(NoPosTacletApp.createNoPosTacletApp(t));
        proofConfig.registerRule(t, AxiomJustification.INSTANCE);
    }


    protected final void register(@Nullable LocationVariable pv, Services services) {
        Namespace<IProgramVariable> progVarNames = services.getNamespaces().programVariables();
        if (pv != null && progVarNames.lookup(pv.name()) == null) {
            progVarNames.addSafely(pv);
        }
    }


    protected final void register(ImmutableList<LocationVariable> pvs, Services services) {
        for (LocationVariable pv : pvs) {
            register(pv, services);
        }
    }


    protected final void register(@Nullable Function f, Services services) {
        Namespace<Function> functionNames = services.getNamespaces().functions();
        if (f != null && functionNames.lookup(f.name()) == null) {
            assert f.sort() != JavaDLTheory.UPDATE;
            functionNames.addSafely(f);
        }
    }

    /**
     * Generates the general assumption that self is not null.
     *
     * @param pm The {@link IProgramMethod} to execute.
     * @param selfVar The self variable.
     * @return The term representing the general assumption.
     */
    /**
     * The {@link #tb} term builder is assigned by {@code postInit()} before this helper is invoked
     * (see the class level invariant documentation), so its dereference here is suppressed with a
     * scoped key.
     */
    @SuppressWarnings({ "NullAway", "dereference.of.nullable" })
    protected JTerm generateSelfNotNull(IProgramMethod pm, @Nullable ProgramVariable selfVar) {
        return selfVar == null || pm.isConstructor() ? tb.tt()
                : tb.not(tb.equals(tb.var(selfVar), tb.NULL()));
    }

    /**
     * Generates the general assumption that self is created.
     *
     * @param heaps The heap context
     * @param pm The {@link IProgramMethod} to execute.
     * @param selfVar The self variable.
     * @param services The services instance.
     * @return The term representing the general assumption.
     */
    /**
     * The accumulator is {@code @Nullable} during the build; the invariants of the method guarantee
     * a non-null result, so the difference is suppressed with a scoped key. The {@link #tb} term
     * builder and the heap LDT are guaranteed by the {@code postInit()} contract as documented at
     * the field declaration, so their dereferences are suppressed with scoped keys too.
     */
    @SuppressWarnings({ "NullAway", "return.type.incompatible",
        "dereference.of.nullable" })
    protected JTerm generateSelfCreated(List<LocationVariable> heaps, IProgramMethod pm,
            @Nullable ProgramVariable selfVar, Services services) {
        if (selfVar == null || pm.isConstructor()) {
            return tb.tt();
        }
        return generateCreated(heaps, selfVar, services);
    }

    /**
     * Generates the general assumption that the enclosing instances of self are not null. The
     * formula is {@link TermBuilder#enclosingInstancesNotNull} for the base heap.
     *
     * @param pm The {@link IProgramMethod} to execute.
     * @param selfVar The self variable.
     * @param type The class whose enclosing instance fields are covered, or null for none.
     * @return The term representing the general assumption.
     */
    protected JTerm generateEnclosingInstancesNotNull(IProgramMethod pm, ProgramVariable selfVar,
            @Nullable KeYJavaType type) {
        if (selfVar == null || pm.isConstructor() || type == null) {
            return java.util.Objects.requireNonNull(tb).tt();
        }
        return java.util.Objects.requireNonNull(tb).enclosingInstancesNotNull(tb.getBaseHeap(),
            tb.var(selfVar), type);
    }

    /**
     * Generates the general assumption that the enclosing instance passed to a constructor is not
     * null and created.
     *
     * @param heaps The heap context
     * @param enclosingThisVar The variable for the enclosing instance, or null if there is none.
     * @param services The services instance.
     * @return The term representing the general assumption.
     */
    protected JTerm generateEnclosingThisCreated(List<LocationVariable> heaps,
            ProgramVariable enclosingThisVar, Services services) {
        if (enclosingThisVar == null) {
            return java.util.Objects.requireNonNull(tb).tt();
        }
        return java.util.Objects.requireNonNull(tb).and(
            tb.not(tb.equals(tb.var(enclosingThisVar), tb.NULL())),
            generateCreated(heaps, enclosingThisVar, services));
    }

    /**
     * Generates the assumption that an object is created in every heap except the saved heap.
     *
     * @param heaps The heap context
     * @param var The variable holding the object.
     * @param services The services instance.
     * @return The term representing the assumption.
     */
    // legacy AST node may be uninitialised; null means absent
    @SuppressWarnings({ "NullAway", "return.type.incompatible" })
    private JTerm generateCreated(List<LocationVariable> heaps, ProgramVariable var,
            Services services) {
        // the term builder is assigned by postInit() before this helper is invoked
        final TermBuilder tb = java.util.Objects.requireNonNull(this.tb, "term builder");
        JTerm created = null;
        for (LocationVariable heap : heaps) {
            if (heap == java.util.Objects.requireNonNull(services.getTypeConverter().getHeapLDT())
                    .getSavedHeap()) {
                continue;
            }
            final JTerm cr =
                java.util.Objects.requireNonNull(tb).created(tb.var(heap), tb.var(var));
            if (created == null) {
                created = cr;
            } else {
                created = tb.and(created, cr);
            }
        }
        return created;
    }


    /**
     * Generates the general assumption which defines the type of self.
     *
     * @param pm The {@link IProgramMethod} to execute.
     * @param selfVar The self variable.
     * @param selfKJT The {@link KeYJavaType} of the self variable.
     * @return The term representing the general assumption.
     */
    /**
     * The {@link #tb} term builder is assigned by {@code postInit()} before this helper is invoked
     * (see the field declaration), so its dereference here is suppressed with a scoped key.
     */
    @SuppressWarnings({ "NullAway", "dereference.of.nullable" })
    protected JTerm generateSelfExactType(IProgramMethod pm, @Nullable ProgramVariable selfVar,
            KeYJavaType selfKJT) {
        return selfVar == null || pm.isConstructor() ? tb.tt()
                : generateSelfExactType(pm, tb.var(selfVar), selfKJT);
    }

    /**
     * Generates the general assumption which defines the type of self.
     *
     * @param pm The {@link IProgramMethod} to execute.
     * @param selfVar The self variable.
     * @param selfKJT The {@link KeYJavaType} of the self variable.
     * @return The term representing the general assumption.
     */
    /**
     * The {@link #tb} term builder is assigned by {@code postInit()} before this helper is invoked
     * (see the field declaration); the lookups of the self type and its sort below are guaranteed
     * to be present for the receiver type of a program method. The differences are suppressed with
     * scoped keys.
     */
    @SuppressWarnings({ "NullAway", "argument.type.incompatible",
        "dereference.of.nullable" })
    protected JTerm generateSelfExactType(IProgramMethod pm, @Nullable JTerm selfVar,
            KeYJavaType selfKJT) {
        return selfVar == null || pm.isConstructor() ? tb.tt()
                : tb.exactInstance(selfKJT.getSort(), selfVar);
    }

    // ==================================================
    // Implementation of Tarjan algorithm to compute SCC
    // ==================================================

    /**
     * Represents a vertex and additional information required by the Tarjan algorithm. Two vertices
     * are equal if the observer function and the target sort are identical.
     */
    static class Vertex {

        /**
         * to avoid linear lookup in the stack
         */
        boolean onStack;

        /**
         * the index (number of already visited nodes) and -1 if not yet visited
         */
        int index;

        /**
         * an SCC is identified by the node that was visited first
         */
        int lowLink;

        private final ClassAxiom axiom;
        private final Pair<Sort, IObserverFunction> core;

        public Vertex(Pair<Sort, IObserverFunction> vertexCore, ClassAxiom axiom, boolean onStack,
                int index, int lowLink) {
            this.core = vertexCore;
            this.axiom = axiom;
            this.onStack = onStack;
            this.index = index;
            this.lowLink = lowLink;
        }

        public boolean equals(@Nullable Object o) {
            if (o instanceof Vertex other) {
                return core.equals(other.core);
            } else {
                return false;
            }
        }

        public int hashCode() {
            return 17 * core.hashCode();
        }

        ClassAxiom getAxiom() {
            return axiom;
        }
    }

    private Vertex getVertexFor(Sort targetSort, IObserverFunction observer, ClassAxiom axiom) {
        final Pair<Sort, IObserverFunction> vertexCore = new Pair<>(targetSort, observer);
        Vertex vertex = vertices.get(vertexCore);
        if (vertex == null) {
            vertex = new Vertex(vertexCore, axiom, false, -1, -1);
            vertices.put(vertexCore, vertex);
        }
        return vertex;
    }

    private Vertex getVertexFor(Pair<Sort, IObserverFunction> vertexCore, ClassAxiom axiom) {
        Vertex vertex = vertices.get(vertexCore);
        if (vertex == null) {
            vertex = new Vertex(vertexCore, axiom, false, -1, -1);
            vertices.put(vertexCore, vertex);
        }
        return vertex;
    }


    /**
     * Adds the taclets for the class axioms that this proof obligation can use.
     * <p>
     * If class axioms depend on each other in a cycle, their taclets could be applied again and
     * again. In a cycle, the taclet of an axiom therefore uses the limited versions of the
     * observers ({@code f$lmtd} for {@code f}), for which there are no class axioms:
     * <ul>
     * <li>A class axiom that is not a contract axiom uses them for the observers of its cycle; this
     * cycle is computed without the contract axioms.</li>
     * <li>A contract axiom uses them for the observers of its cycle if an axiom of the cycle calls
     * an observer of the cycle with arguments other than its parameters (see
     * {@link #hasCallWithOtherArguments}). Otherwise, it uses none: the calls in the cycle then
     * have only heaps, {@code this} and parameters as arguments, so its taclets add formulas about
     * finitely many terms. A contract axiom of a cycle is applied at most once to each term.</li>
     * </ul>
     * <p>
     * The vertex graph is keyed on the pair (sort, target observer) of a class axiom; class axioms
     * do not have a target (see {@code ClassAxiom#getTarget()}, whose implementation always
     * returns {@code null}), so the {@link #getVertexFor(Sort, IObserverFunction, ClassAxiom)}
     * arguments are the (nullable) lookups without an intermediate guard, suppressed with a scoped
     * key.
     *
     * @param selfKJT the {@link KeYJavaType} for which to collect all accessible class axioms
     * @param proofConfig the {@link InitConfig} of the proof for this PO
     */
    @SuppressWarnings({ "NullAway", "argument.type.incompatible" })
    private void registerClassAxiomTaclets(KeYJavaType selfKJT, InitConfig proofConfig) {
        final Services services = proofConfig.getServices();
        final ImmutableSet<ClassAxiom> axioms = selectClassAxioms(selfKJT);
        ImmutableSet<ClassAxiom> definitions = axioms;
        for (ClassAxiom axiom : axioms) {
            if (axiom instanceof ContractAxiom) {
                definitions = definitions.remove(axiom);
            }
        }
        final var cycles = computeCycles(axioms, axioms, services);
        final var cyclesOfDefinitions = computeCycles(axioms, definitions, services);
        for (ClassAxiom axiom : axioms) {
            final ImmutableSet<Taclet> axiomTaclets;
            if (axiom instanceof ContractAxiom contractAxiom) {
                final var cycle = cycles.get(getTarget(axiom));
                axiomTaclets = contractAxiom.getTaclets(
                    hasCallWithOtherArguments(cycle, axioms, cyclesOfDefinitions, services) ? cycle
                            : DefaultImmutableSet.nil(),
                    !cycle.isEmpty(), services);
            } else {
                axiomTaclets =
                    axiom.getTaclets(cyclesOfDefinitions.get(getTarget(axiom)), services);
            }
            for (Taclet axiomTaclet : axiomTaclets) {
                assert axiomTaclet != null : "class axiom returned null taclet: " + axiom.getName();
                // only include if choices are appropriate
                // weigl: register always! choices are evaluated as late as possible.
                // This would technically allow to change Taclet options after loading.
                register(axiomTaclet, proofConfig);
            }
        }
    }

    @SuppressWarnings({ "NullAway", "argument.type.incompatible", "type.arguments.not.inferred" })
    private static Pair<Sort, IObserverFunction> getTarget(ClassAxiom axiom) {
        return new Pair<>(axiom.getKJT().getSort(), axiom.getTarget());
    }

    /**
     * Returns true if an axiom of the cycle contains a term of an observer of the cycle with an
     * argument that is neither a heap nor {@code this} nor a parameter of the axiom. Observers that
     * the taclets of the axiom limit are not counted.
     */
    private static boolean hasCallWithOtherArguments(
            ImmutableSet<Pair<Sort, IObserverFunction>> cycle,
            ImmutableSet<ClassAxiom> axioms,
            Map<Pair<Sort, IObserverFunction>, ImmutableSet<Pair<Sort, IObserverFunction>>> cyclesOfDefinitions,
            Services services) {
        return axioms.exists(axiom -> {
            final LocationVariable result;
            final ImmutableSet<Pair<Sort, IObserverFunction>> limited;
            if (axiom instanceof ContractAxiom contractAxiom) {
                result = contractAxiom.getResultVar();
                limited = DefaultImmutableSet.nil();
            } else {
                result = null;
                limited = Objects.requireNonNull(cyclesOfDefinitions.get(getTarget(axiom)),
                    "cycles of definitions for " + axiom);
            }
            return cycle.contains(getTarget(axiom)) && axiom.getUsedObservers(services,
                observer -> observer.subs().exists(
                    argument -> !(argument.op() instanceof LocationVariable)
                            || argument.op() == result))
                    .exists(used -> cycle.contains(used) && !limited.contains(used));
        });
    }

    /**
     * Returns for each observer the observers that are on a cycle with it.
     *
     * @param axioms the axioms whose targets are the start vertices
     * @param edges the axioms that define the edges
     */
    @SuppressWarnings({ "NullAway", "argument.type.incompatible" })
    private Map<Pair<Sort, IObserverFunction>, ImmutableSet<Pair<Sort, IObserverFunction>>> computeCycles(
            ImmutableSet<ClassAxiom> axioms, ImmutableSet<ClassAxiom> edges, Services services) {
        final Map<IObserverFunction, List<ClassAxiom>> edgesByTarget = new HashMap<>();
        for (ClassAxiom edge : edges) {
            if (edge.getTarget() != null) {
                edgesByTarget.computeIfAbsent(edge.getTarget(), target -> new ArrayList<>())
                        .add(edge);
            }
        }
        for (ClassAxiom axiom : axioms) {
            final Vertex node = getVertexFor(axiom.getKJT().getSort(), axiom.getTarget(), axiom);
            if (node.index == -1) {
                getSCCForNode(node, edgesByTarget, services);
            }
        }
        final var result = new HashMap<>(allSCCs);
        index = 0;
        stack.clear();
        vertices.clear();
        allSCCs.clear();
        return result;
    }

    /**
     * computes all strongly connected components reachable by the given node and adds them to
     * {@link AbstractPO#allSCCs}. Each observer of a component is mapped to the component. An
     * observer that is not on a cycle is mapped to the empty set.
     *
     * @param node the starting {@link Vertex}
     * @param axioms the {@link ClassAxiom}s used to compute the outgoing edges of the nodes, by
     *        their targets
     * @param services the services of the proof for this PO
     */
    private void getSCCForNode(final Vertex node, Map<IObserverFunction, List<ClassAxiom>> axioms,
            Services services) {
        node.index = index;
        node.lowLink = index;
        index++;
        stack.push(node);
        node.onStack = true;

        boolean usesItself = false;
        for (final ClassAxiom nodeAxiom : getAxiomsForObserver(node.core, axioms)) {
            ImmutableSet<Pair<Sort, IObserverFunction>> nextNodes =
                nodeAxiom.getUsedObservers(services, observer -> true);
            // the axioms of a supertype are also applicable to the observer
            for (final var used : nextNodes) {
                for (ClassAxiom applicable : getAxiomsForObserver(used, axioms)) {
                    nextNodes = nextNodes.add(getTarget(applicable));
                }
            }
            usesItself |= nextNodes.contains(node.core);
            for (Pair<Sort, IObserverFunction> nextNodeCore : nextNodes) {
                final Vertex nextNode = getVertexFor(nextNodeCore, nodeAxiom);
                if (nextNode.index == -1) {
                    getSCCForNode(nextNode, axioms, services);
                    if (node.lowLink > nextNode.lowLink) {
                        node.lowLink = nextNode.lowLink;
                    }
                } else if (nextNode.onStack) {
                    if (node.lowLink > nextNode.index) {
                        node.lowLink = nextNode.index;
                    }
                }
            }
        }

        if (node.index == node.lowLink) {
            ImmutableSet<Pair<Sort, IObserverFunction>> scc = DefaultImmutableSet.nil();
            Vertex sccMember;
            do {
                sccMember = stack.pop();
                sccMember.onStack = false;
                scc = scc.add(sccMember.core);
            } while (!sccMember.equals(node));
            for (var observer : scc) {
                allSCCs.put(observer,
                    scc.size() > 1 || usesItself ? scc : DefaultImmutableSet.nil());
            }
        }
    }


    // -------------------------------------------------------------------------
    // public interface
    // -------------------------------------------------------------------------
    @Override
    public final String name() {
        return name;
    }


    /**
     * Creates a Proof (helper for getPO()).
     *
     * @param proofName name of the proof
     * @param poTerm term of the proof obligation
     * @param proofConfig the proof configuration
     * @return the created proof
     */
    protected Proof createProof(String proofName, JTerm poTerm, @Nullable InitConfig proofConfig) {
        if (proofConfig == null) {
            proofConfig = environmentConfig.deepCopy();
        }
        header = proofConfig.getProblemHeader();

        final Proof proof = createProofObject(proofName, header, poTerm, proofConfig);

        assert proof.openGoals().size() == 1 : "expected one first open goal";
        return proof;
    }



    /**
     * Creates the {@link Proof} object for a single proof obligation.
     *
     * @param proofName the name of the proof
     * @param proofHeader the user-given declarations from the problem file, or {@code null} if none
     *        were loaded (the {@link Proof} constructor accepts a nullable problem header)
     * @param poTerm the proof obligation term
     * @param proofConfig the init config of the proof
     * @return the created proof
     */
    protected Proof createProofObject(String proofName, KeyAst.@Nullable Declarations proofHeader,
            JTerm poTerm,
            InitConfig proofConfig) {
        return new Proof(proofName, poTerm, proofHeader, proofConfig);
    }


    protected abstract @Nullable InitConfig getCreatedInitConfigForSingleProof();

    @Override
    /**
     * The {@code proofAggregate} field is {@code @Nullable} only because the obligation is built
     * lazily by {@link #createPOs(String, List, InitConfig, TacletIndex)}; the caller is expected
     * to invoke that builder first, so the difference is suppressed with a scoped key. Likewise,
     * the init configuration from {@link #getCreatedInitConfigForSingleProof()} and the goal
     * lookups on the freshly created proofs are guaranteed by the {@code postInit()} contract
     * documented at the {@link #tb} field, so their dereferences are suppressed with a scoped key
     * too.
     */
    @SuppressWarnings({ "NullAway", "return.type.incompatible",
        "dereference.of.nullable" })
    public final ProofAggregate getPO() {
        if (proofAggregate != null) {
            return proofAggregate;
        }

        if (poTerms == null) {
            throw new IllegalStateException("No proof obligation terms.");
        }

        Proof[] proofs = new Proof[poTerms.length];
        InitConfig ic = getCreatedInitConfigForSingleProof();
        for (int i = 0; i < proofs.length; i++) {
            if (i > 0) {
                ic = ic.deepCopy();
            }
            final String poName = poNames != null && poNames[i] != null ? poNames[i] : name;
            // the PO terms are guaranteed by the {@code assignPOTerms(JTerm...)} contract to be
            // present and non-null once {@code getPO()} is called; the guard below only documents
            // that invariant
            final @Nullable JTerm poTerm = poTerms[i];
            if (poTerm == null) {
                throw new IllegalStateException("No proof obligation term for " + poName);
            }
            proofs[i] = createProof(poName, poTerm, ic);
            if (taclets != null) {
                var filteredTaclets = proofs[i].getInitConfig().filterTaclets(taclets);
                // the root of a freshly created proof is guaranteed to be set by its constructor;
                // the guard below only documents that invariant
                final @Nullable Node root = proofs[i].root();
                if (root != null) {
                    proofs[i].getOpenGoal(root).indexOfTaclets()
                            .addTaclets(filteredTaclets);
                }
            }
        }

        proofAggregate = ProofAggregate.createProofAggregate(proofs, name);
        return proofAggregate;
    }


    @Override
    public boolean implies(ProofOblInput po) {
        return equals(po);
    }


    protected void assignPOTerms(JTerm... poTerms) {
        this.poTerms = poTerms;
    }

    /**
     * {@inheritDoc}
     *
     * @return
     */
    @Override
    public Configuration createLoaderConfig() {
        var c = new Configuration();
        c.set(PROPERTY_CLASS, getClass().getCanonicalName());
        c.set(PROPERTY_NAME, name);
        return c;
    }

    /**
     * Returns the name value from the given properties.
     *
     * @param properties The properties to read from.
     * @return The name value.
     */
    public static @Nullable String getName(Configuration properties) {
        return properties.getString(PROPERTY_NAME);
    }

    /**
     * {@inheritDoc}
     */
    @Override
    public @Nullable KeYJavaType getContainerType() {
        return null;
    }
}
