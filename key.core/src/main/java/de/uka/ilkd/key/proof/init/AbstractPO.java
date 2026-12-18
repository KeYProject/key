/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.init;

import java.util.*;
import java.util.function.Predicate;

import de.uka.ilkd.key.java.JavaInfo;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.ldt.HeapLDT;
import de.uka.ilkd.key.ldt.JavaDLTheory;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.TermBuilder;
import de.uka.ilkd.key.logic.op.*;
import de.uka.ilkd.key.nparser.KeyAst;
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

import org.jspecify.annotations.Nullable;


/**
 * An abstract proof obligation implementing common functionality.
 */
public abstract class AbstractPO implements IPersistablePO {

    protected TermBuilder tb;
    protected final InitConfig environmentConfig;
    protected Services environmentServices;
    protected final JavaInfo javaInfo;
    protected final HeapLDT heapLDT;
    protected final SpecificationRepository specRepos;
    protected final String name;
    protected ImmutableSet<NoPosTacletApp> taclets;
    protected JTerm[] poTerms;
    protected String[] poNames;
    private KeyAst.Declarations header;
    private ProofAggregate proofAggregate;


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
    private ImmutableSet<ClassAxiom> getAxiomsForObserver(Pair<Sort, IObserverFunction> usedObs,
            ImmutableSet<ClassAxiom> axioms) {
        for (ClassAxiom axiom : axioms) {
            if (axiom.getTarget() == null || !(axiom.getTarget().equals(usedObs.second)
                    && usedObs.first.extendsTrans(axiom.getKJT().getSort()))) {
                axioms = axioms.remove(axiom);
            }
        }
        return axioms;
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


    protected final void register(LocationVariable pv, Services services) {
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


    protected final void register(Function f, Services services) {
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
    protected JTerm generateSelfNotNull(IProgramMethod pm, ProgramVariable selfVar) {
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
    protected JTerm generateSelfCreated(List<LocationVariable> heaps, IProgramMethod pm,
            ProgramVariable selfVar, Services services) {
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
            return tb.tt();
        }
        return tb.enclosingInstancesNotNull(tb.getBaseHeap(), tb.var(selfVar), type);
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
            return tb.tt();
        }
        return tb.and(tb.not(tb.equals(tb.var(enclosingThisVar), tb.NULL())),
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
    private JTerm generateCreated(List<LocationVariable> heaps, ProgramVariable var,
            Services services) {
        JTerm created = null;
        for (LocationVariable heap : heaps) {
            if (heap == services.getTypeConverter().getHeapLDT().getSavedHeap()) {
                continue;
            }
            final JTerm cr = tb.created(tb.var(heap), tb.var(var));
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
    protected JTerm generateSelfExactType(IProgramMethod pm, ProgramVariable selfVar,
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
    protected JTerm generateSelfExactType(IProgramMethod pm, JTerm selfVar, KeYJavaType selfKJT) {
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

        public boolean equals(Object o) {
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
     * adds all taclets for the class axioms accessible and needed by this PO.
     * <p>
     * Axioms that depend on each other could be applied forever. In each cycle of axioms, some
     * observers are therefore replaced by their limited counterparts:
     * <ul>
     * <li>The cycle consists of definitions and contains an invariant: the invariants are
     * limited.</li>
     * <li>The cycle consists of definitions without an invariant: all its observers are
     * limited.</li>
     * <li>The cycle contains the contract of a model method: the contract axiom limits all
     * observers of the cycle. This is not necessary if no axiom of the cycle changes the
     * arguments, because a contract axiom only adds a formula.</li>
     * </ul>
     *
     * @param selfKJT the {@link KeYJavaType} for which to collect all accessible class axioms
     * @param proofConfig the {@link InitConfig} of the proof for this PO
     */
    private void registerClassAxiomTaclets(KeYJavaType selfKJT, InitConfig proofConfig) {
        final Services services = proofConfig.getServices();
        final ImmutableSet<ClassAxiom> axioms = selectClassAxioms(selfKJT);
        final Set<IObserverFunction> invariants = new HashSet<>();
        ImmutableSet<ClassAxiom> definitions = axioms;
        for (ClassAxiom axiom : axioms) {
            if (axiom instanceof PartialInvAxiom) {
                invariants.add(axiom.getTarget());
            } else if (axiom instanceof ContractAxiom) {
                definitions = definitions.remove(axiom);
            }
        }
        ImmutableSet<ClassAxiom> otherDefinitions = definitions;
        for (ClassAxiom axiom : definitions) {
            if (invariants.contains(axiom.getTarget())) {
                otherDefinitions = otherDefinitions.remove(axiom);
            }
        }

        final var components = computeSCCs(axioms, axioms, services);
        final var componentsOfDefinitions = computeSCCs(axioms, definitions, services);
        final var componentsWithoutInvariants = computeSCCs(axioms, otherDefinitions, services);
        for (ClassAxiom axiom : axioms) {
            final Pair<Sort, IObserverFunction> target = targetOf(axiom);
            ImmutableSet<Pair<Sort, IObserverFunction>> toLimit;
            if (axiom instanceof ContractAxiom) {
                toLimit = components.get(target);
                if (!changesArguments(toLimit, axioms, services)) {
                    toLimit = DefaultImmutableSet.nil();
                }
            } else {
                toLimit = componentsWithoutInvariants.get(target);
                for (var observer : componentsOfDefinitions.get(target)) {
                    if (invariants.contains(observer.second)) {
                        toLimit = toLimit.add(observer);
                    }
                }
            }
            for (Taclet axiomTaclet : axiom.getTaclets(toLimit, services)) {
                assert axiomTaclet != null : "class axiom returned null taclet: " + axiom.getName();
                // only include if choices are appropriate
                // weigl: register always! choices are evaluated as late as possible.
                // This would technically allow to change Taclet options after loading.
                register(axiomTaclet, proofConfig);
            }
        }
    }

    private static Pair<Sort, IObserverFunction> targetOf(ClassAxiom axiom) {
        return new Pair<>(axiom.getKJT().getSort(), axiom.getTarget());
    }

    /**
     * Returns true if an axiom of the component contains an observer of the component with an
     * argument that is not a variable of the axiom.
     */
    private static boolean changesArguments(ImmutableSet<Pair<Sort, IObserverFunction>> component,
            ImmutableSet<ClassAxiom> axioms, Services services) {
        final Predicate<JTerm> changed = observer -> !observer.subs().stream()
                .allMatch(argument -> argument.op() instanceof LocationVariable);
        return axioms.exists(axiom -> component.contains(targetOf(axiom))
                && axiom.getUsedObservers(services, changed).exists(component::contains));
    }

    /**
     * Returns the strongly connected component of each observer.
     *
     * @param axioms the axioms whose targets are the start vertices
     * @param edges the axioms that define the edges
     */
    private Map<Pair<Sort, IObserverFunction>, ImmutableSet<Pair<Sort, IObserverFunction>>> computeSCCs(
            ImmutableSet<ClassAxiom> axioms, ImmutableSet<ClassAxiom> edges, Services services) {
        for (ClassAxiom axiom : axioms) {
            final Vertex node = getVertexFor(axiom.getKJT().getSort(), axiom.getTarget(), axiom);
            if (node.index == -1) {
                getSCCForNode(node, edges, services);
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
     * {@link AbstractPO#allSCCs}. Each observer of a component is mapped to the component.
     *
     * @param node the starting {@link Vertex}
     * @param axioms set of {@link ClassAxiom} used to compute the outgoing edges of the nodes
     * @param services the services of the proof for this PO
     */
    private void getSCCForNode(final Vertex node, ImmutableSet<ClassAxiom> axioms,
            Services services) {
        node.index = index;
        node.lowLink = index;
        index++;
        stack.push(node);
        node.onStack = true;

        for (final ClassAxiom nodeAxiom : getAxiomsForObserver(node.core, axioms)) {
            final ImmutableSet<Pair<Sort, IObserverFunction>> nextNodes =
                nodeAxiom.getUsedObservers(services, observer -> true);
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
                allSCCs.put(observer, scc);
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
    protected Proof createProof(String proofName, JTerm poTerm, InitConfig proofConfig) {
        if (proofConfig == null) {
            proofConfig = environmentConfig.deepCopy();
        }
        header = proofConfig.getProblemHeader();

        final Proof proof = createProofObject(proofName, header, poTerm, proofConfig);

        assert proof.openGoals().size() == 1 : "expected one first open goal";
        return proof;
    }



    protected Proof createProofObject(String proofName, KeyAst.Declarations proofHeader,
            JTerm poTerm,
            InitConfig proofConfig) {
        return new Proof(proofName, poTerm, proofHeader, proofConfig);
    }


    protected abstract InitConfig getCreatedInitConfigForSingleProof();

    @Override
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
            proofs[i] = createProof(poNames != null ? poNames[i] : name, poTerms[i], ic);
            if (taclets != null) {
                var filteredTaclets = proofs[i].getInitConfig().filterTaclets(taclets);
                proofs[i].getOpenGoal(proofs[i].root()).indexOfTaclets()
                        .addTaclets(filteredTaclets);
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
    public static String getName(Configuration properties) {
        return properties.getString(PROPERTY_NAME);
    }

    /**
     * {@inheritDoc}
     */
    @Override
    public KeYJavaType getContainerType() {
        return null;
    }
}
