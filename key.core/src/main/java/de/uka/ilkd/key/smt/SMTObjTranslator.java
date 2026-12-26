/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.smt;

import java.util.*;

import de.uka.ilkd.key.java.JavaInfo;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.declaration.ClassDeclaration;
import de.uka.ilkd.key.java.ast.declaration.InterfaceDeclaration;
import de.uka.ilkd.key.java.transformations.pipeline.PipelineConstants;
import de.uka.ilkd.key.ldt.JavaDLTheory;
import de.uka.ilkd.key.logic.GenericArgument;
import de.uka.ilkd.key.logic.JavaDLFieldNames;
import de.uka.ilkd.key.logic.op.*;
import de.uka.ilkd.key.smt.hierarchy.SortNode;
import de.uka.ilkd.key.smt.hierarchy.TypeHierarchy;
import de.uka.ilkd.key.smt.lang.*;
import de.uka.ilkd.key.util.Debug;

import org.key_project.logic.Term;
import org.key_project.logic.op.Function;
import org.key_project.logic.op.Operator;
import org.key_project.logic.op.QuantifiableVariable;
import org.key_project.logic.sort.Sort;
import org.key_project.prover.sequent.Sequent;
import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

import static de.uka.ilkd.key.smt.SMTProblem.sequentToTerm;

@NullMarked
public class SMTObjTranslator implements SMTTranslator {
    private static final Logger LOGGER = LoggerFactory.getLogger(SMTObjTranslator.class);

    public static final String CLASS_INVARIANT = "classInvariant";
    public static final String LENGTH = "length";
    private static final String WELL_FORMED_NAME = "wellFormed";
    public static final String BINT_SORT = "IntB";
    public static final String HEAP_SORT = "Heap";
    public static final String FIELD_SORT = "Field";
    public static final String LOCSET_SORT = "LocSet";
    public static final String OBJECT_SORT = "Object";
    public static final String ANY_SORT = "Any";
    public static final String SEQ_SORT = "SeqB";
    private static final String NULL_CONSTANT = "null";
    private static final String EMPTY_CONSTANT = "empty";
    public static final String ELEMENTOF = "elementOf";
    private static final String SELECT = "select";
    private static final String CREATED_FIELD_NAME = "java.lang.Object::#$created";
    private static final String ARR_FUNCTION_NAME = "arr";
    private static final String SEQ_EMPTY = "seqEmpty";
    private static final String SEQ_OUTSIDE = "seqGetOutside";
    public static final String SEQ_GET = "seqGet";
    public static final String SEQ_LEN = "seqLen";
    private static final String SELF = "self";
    /**
     * Mapps some basic KeY operators to their equivalent built in operators. Initialized in
     * initOpTable.
     */
    private Map<Operator, SMTTermMultOp.Op> opTable;
    private int varNr;
    /**
     * The SMT translation settings.
     */
    private SMTSettings settings;
    /**
     * KeY services provide a lot of useful stuff.
     */
    private Services services;
    /**
     * Info regarding the selected proof.
     */
    private final @Nullable KeYJavaType typeOfClassUnderTest;
    /**
     * Assertions regarding Any2Object, Any2BInt, Object2Any, etc. functions.
     */
    private @Nullable List<SMTTerm> castAssertions;
    /**
     * Assertions regarding the wellformed function.
     */
    private final List<SMTTerm> wellFormedAssertions;
    /**
     * The select function. select : Heap x Object x Field -> Any
     */
    private @Nullable SMTFunction selectFunction;
    /**
     * The wellformed predicate. wellformed : Heap -> Bool
     */
    private @Nullable SMTFunction wellformedFunction;
    /**
     * The SMT sorts used in this translation. Use the String constants LOCSET_SORT, HEAP_SORT, etc.
     * to get wanted sort. Initialized in
     */
    private @Nullable Map<String, SMTSort> sorts;
    /**
     * Type bits for the SMTSorts that are subtypes of any.
     */
    private @Nullable Map<SMTSort, SMTTermNumber> sortNumbers;
    /**
     * Stores the sort of each field. First column is field name, second is field sort.
     */
    private final Map<String, Sort> fieldSorts;
    /**
     * Type predicates used to specify the java type hierarchy. Maps the name of the type Predicate
     * function, which is unique for each sort to its SMTFunction. This way we ensure that we do not
     * have 2 identical type predicates.
     */
    private final Map<String, SMTFunction> typePredicates;
    /**
     * Assertions for specifying the java type hierarchy. First column is the java type, second
     * column the assertion.
     */
    private final Map<String, SMTTerm> typeAssertions;
    /**
     * Assertions regarding the return type of functions. If a function returns a type T, then we
     * state that for all possible arguments, the function call is of type T.
     */
    private final List<SMTTerm> functionTypeAssertions;
    /**
     * The java sorts that we have encountered in the proof obligation.
     */
    private final Set<Sort> javaSorts;
    /**
     * The java sorts that we encountered in the proof obligation and all their supersorts.
     */
    private Set<Sort> extendedJavaSorts;
    /**
     * The functions that we declare are stored here.
     */
    private final Map<String, SMTFunction> functions;
    /**
     * Stores the order in which the function definitions should be written in the SMT file. If the
     * id of f1 appears before the id of f2 in this list, f1 will be written before f2.
     */
    private final List<String> functionDefinitionOrder;
    /**
     * The null constant.
     */
    private @Nullable SMTTerm nullConstant;
    /**
     * The empty constant.
     */
    private @Nullable SMTTerm emptyConstant;
    /**
     * List of current quantified variables.
     */
    private final List<SMTTermVariable> quantifiedVariables;
    /**
     * Overflow guards for ground terms.
     */
    private final Set<SMTTerm> overflowGuards;
    /**
     * The java type hierarchy.
     */
    private final TypeHierarchy thierarchy;
    /**
     * The concrete java type hierarchy obtained by contracting all abstract types from the java
     * type hierarchy.
     */
    private final TypeHierarchy concreteHierarchy;
    /**
     * Types information needed by the counterexample formatter.
     */
    private final ProblemTypeInformation types;
    /**
     * The query that will extract the counterexample from the z3 solver.
     */
    private final ModelExtractor query = new ModelExtractor();
    // some special KeY sorts
    private Sort integerSort;
    private Sort heapSort;
    private Sort fieldSort;
    private Sort locsetSort;
    private Sort boolSort;
    private Sort seqSort;
    private Sort objectSort;

    /**
     * The elementOf predicate.
     */
    private @Nullable SMTFunction elementOfFunction;
    /**
     * The constant counter counts the number of heap and field constants in order to determine the
     * size of their sorts.
     */
    private ConstantCounter cc;
    /**
     * If true, guards for preventing integer overflows will be added.
     */
    private static final boolean GUARD_OVERFLOW = true;

    // the initialization checker cannot follow the helper methods below, which populate the
    // remaining fields; the helpers are safe as they only fill caches and touch no uninitialized
    // state of the receiver
    @SuppressWarnings({ "initialization.method.invocation.invalid",
        "initialization.fields.uninitialized" })
    public SMTObjTranslator(SMTSettings settings, Services services,
            @Nullable KeYJavaType typeOfClassUnderTest) {
        super();
        this.settings = settings;
        this.services = services;
        this.typeOfClassUnderTest = typeOfClassUnderTest;
        types = new ProblemTypeInformation(services);
        initSorts();
        initOpTable();
        overflowGuards = new HashSet<>();
        typePredicates = new HashMap<>();
        functions = new HashMap<>();
        quantifiedVariables = new LinkedList<>();
        functionTypeAssertions = new LinkedList<>();
        functionDefinitionOrder = new LinkedList<>();
        new LinkedList<SMTTerm>();
        javaSorts = new HashSet<>();
        extendedJavaSorts = new HashSet<>();
        thierarchy = new TypeHierarchy(services);
        concreteHierarchy = new TypeHierarchy(services);
        concreteHierarchy.removeInterfaceNodes();
        typeAssertions = new HashMap<>();
        new LinkedList<SMTTerm>();
        new LinkedList<SMTTerm>();
        fieldSorts = new HashMap<>();
        wellFormedAssertions = new LinkedList<>();
    }

    /**
     * Creates some special constant functions, which are used in every translation.
     */
    private void createSpecialFunctions() {
        nullConstant = createNullConstant();
        castAssertions = new LinkedList<>();
        selectFunction = createSelectFunction();
        wellformedFunction = createWellFormedFunction();
        elementOfFunction = createElementOfFunction();
        emptyConstant = createEmptyConstant();
        createSelfObject();
        createLengthFunction();
        createArrFunction();
        createSeqConstantsAndAssertions();
        createCreatedConstant();
        createClassInvariantFunction();
    }

    /**
     * @return the types
     */
    public ProblemTypeInformation getTypes() {
        return types;
    }

    /**
     * Creates the arr function.
     */
    private void createArrFunction() {
        Map<String, SMTSort> sorts = Objects.requireNonNull(this.sorts, "sorts");
        String id = ARR_FUNCTION_NAME;
        List<SMTSort> domain = new LinkedList<>();
        domain.add(Objects.requireNonNull(sorts.get(BINT_SORT), "BINT_SORT sort"));
        SMTSort image = Objects.requireNonNull(sorts.get(FIELD_SORT), "FIELD_SORT sort");
        SMTFunction f = new SMTFunction(id, domain, image);
        functions.put(id, f);
    }

    private SMTFunction createSelfObject() {
        Map<String, SMTSort> sorts = Objects.requireNonNull(this.sorts, "sorts");
        SMTSort object = Objects.requireNonNull(sorts.get(OBJECT_SORT), "OBJECT_SORT sort");
        SMTFunction f = new SMTFunction(SELF, new LinkedList<>(), object);
        SMTTerm zero = new SMTTermNumber(1, settings.getObjectBound(), object);
        SMTFunctionDef def = new SMTFunctionDef(f, new LinkedList<>(), zero);
        functions.put(SELF, def);
        functionDefinitionOrder.add(SELF);
        types.putConstantType(Util.processName(SELF), object);
        def.setComment("The self object");

        if (typeOfClassUnderTest != null) {
            Sort sort = Objects.requireNonNull(typeOfClassUnderTest.getSort(), "self sort");
            forceAddTypePredicate(sort);
            SMTFunction tp = getTypePredicate(sort.name().toString());
            if (tp != null) {

                SMTTerm selfConst = SMTTerm.call(def);
                SMTTerm assertion = SMTTerm.call(tp, selfConst);
                assertion.setComment("Assertion regarding the type of self");
                functionTypeAssertions.add(assertion);

            }
        }


        return def;
    }

    /**
     * Creates the select function.
     */
    private SMTFunction createSelectFunction() {
        Map<String, SMTSort> sorts = Objects.requireNonNull(this.sorts, "sorts");
        List<SMTSort> domainSorts = new LinkedList<>();
        domainSorts.add(Objects.requireNonNull(sorts.get(HEAP_SORT), "HEAP_SORT sort"));
        domainSorts.add(Objects.requireNonNull(sorts.get(OBJECT_SORT), "OBJECT_SORT sort"));
        domainSorts.add(Objects.requireNonNull(sorts.get(FIELD_SORT), "FIELD_SORT sort"));
        SMTSort imageSort = Objects.requireNonNull(sorts.get(ANY_SORT), "ANY_SORT sort");
        SMTFunction f = new SMTFunction(SELECT, domainSorts, imageSort);
        functions.put(SELECT, f);
        return f;
    }

    /**
     * Creates the elementOf function.
     */
    private SMTFunction createElementOfFunction() {
        Map<String, SMTSort> sorts = Objects.requireNonNull(this.sorts, "sorts");
        List<SMTSort> domainSorts = new LinkedList<>();
        domainSorts.add(Objects.requireNonNull(sorts.get(OBJECT_SORT), "OBJECT_SORT sort"));
        domainSorts.add(Objects.requireNonNull(sorts.get(FIELD_SORT), "FIELD_SORT sort"));
        domainSorts.add(Objects.requireNonNull(sorts.get(LOCSET_SORT), "LOCSET_SORT sort"));
        SMTSort imageSort = SMTSort.BOOL;
        SMTFunction f = new SMTFunction(ELEMENTOF, domainSorts, imageSort);
        functions.put(ELEMENTOF, f);
        return f;
    }

    /**
     * Creates the length function.
     */
    private SMTFunction createLengthFunction() {
        Map<String, SMTSort> sorts = Objects.requireNonNull(this.sorts, "sorts");
        List<SMTSort> domainSorts = new LinkedList<>();
        domainSorts.add(Objects.requireNonNull(sorts.get(OBJECT_SORT), "OBJECT_SORT sort"));
        SMTSort imageSort = Objects.requireNonNull(sorts.get(BINT_SORT), "BINT_SORT sort");
        SMTFunction f = new SMTFunction(LENGTH, domainSorts, imageSort);
        functions.put(LENGTH, f);
        return f;
    }

    /**
     * Creates the wellformed function.
     */
    private SMTFunction createWellFormedFunction() {
        Map<String, SMTSort> sorts = Objects.requireNonNull(this.sorts, "sorts");
        List<SMTSort> domainSorts = new LinkedList<>();
        domainSorts.add(Objects.requireNonNull(sorts.get(HEAP_SORT), "HEAP_SORT sort"));
        SMTSort imageSort = SMTSort.BOOL;
        SMTFunction f = new SMTFunction(WELL_FORMED_NAME, domainSorts, imageSort);
        functions.put(WELL_FORMED_NAME, f);
        return f;
    }

    /**
     * Fills the operator table.
     */
    private void initOpTable() {
        opTable = new HashMap<>();
        opTable.put(Junctor.AND, SMTTermMultOp.Op.AND);
        opTable.put(Junctor.OR, SMTTermMultOp.Op.OR);
        opTable.put(Junctor.IMP, SMTTermMultOp.Op.IMPLIES);
        opTable.put(Equality.EQUALS, SMTTermMultOp.Op.EQUALS);
        opTable.put(Equality.EQV, SMTTermMultOp.Op.EQUALS);
        opTable.put(services.getTypeConverter().getIntegerLDT().getLessThan(),
            SMTTermMultOp.Op.BVSLT);
        opTable.put(services.getTypeConverter().getIntegerLDT().getLessOrEquals(),
            SMTTermMultOp.Op.BVSLE);
        opTable.put(services.getTypeConverter().getIntegerLDT().getGreaterThan(),
            SMTTermMultOp.Op.BVSGT);
        opTable.put(services.getTypeConverter().getIntegerLDT().getGreaterOrEquals(),
            SMTTermMultOp.Op.BVSGE);
        opTable.put(services.getTypeConverter().getIntegerLDT().getAdd(), SMTTermMultOp.Op.PLUS);
        opTable.put(services.getTypeConverter().getIntegerLDT().getSub(), SMTTermMultOp.Op.MINUS);
        opTable.put(services.getTypeConverter().getIntegerLDT().getMul(), SMTTermMultOp.Op.MUL);
        opTable.put(services.getTypeConverter().getIntegerLDT().getDiv(), SMTTermMultOp.Op.BVSDIV);
    }

    /**
     * Get special KeY sorts that we need.
     */
    private void initSorts() {
        // KeY Sorts
        seqSort = services.getTypeConverter().getSeqLDT().targetSort();
        integerSort = services.getTypeConverter().getIntegerLDT().targetSort();
        heapSort =
            Objects.requireNonNull(services.getTypeConverter().getHeapLDT()).targetSort();
        fieldSort =
            Objects.requireNonNull(services.getTypeConverter().getHeapLDT()).getFieldSort();
        locsetSort = services.getTypeConverter().getLocSetLDT().targetSort();
        boolSort = services.getTypeConverter().getBooleanLDT().targetSort();
        objectSort =
            Objects.requireNonNull(services.getJavaInfo().getJavaLangObject().getSort());
        cc = new ConstantCounter();
    }

    /**
     * Create the needed SMT sorts.
     */
    private void initSMTSorts() {
        // locals keep the freshly created maps non-null for the rest of this method
        final Map<String, SMTSort> sorts = new HashMap<>();
        final Map<SMTSort, SMTTermNumber> sortNumbers = new HashMap<>();
        this.sorts = sorts;
        this.sortNumbers = sortNumbers;
        long maxSize = 0;
        // Bounded Integer
        SMTSort smtBoundedInt = new SMTSort(BINT_SORT);
        smtBoundedInt.setBitSize(settings.getIntBound());
        maxSize = Math.max(maxSize, smtBoundedInt.getBitSize());
        sorts.put(BINT_SORT, smtBoundedInt);
        sortNumbers.put(smtBoundedInt, new SMTTermNumber(5, 3, sorts.get(BINT_SORT)));
        // Heap
        SMTSort heap = new SMTSort(HEAP_SORT);
        int heapBound = cc.getHeaps().size();
        heap.setBound(heapBound);
        if (heap.getBitSize() < 1) {
            heap.setBitSize(1);
        }
        maxSize = Math.max(maxSize, heap.getBitSize());
        sorts.put(HEAP_SORT, heap);
        sortNumbers.put(heap, new SMTTermNumber(1, 3, sorts.get(BINT_SORT)));
        // Field
        SMTSort field = new SMTSort(FIELD_SORT);
        field.setBound(cc.getFields().size() + smtBoundedInt.getBound());
        sorts.put(FIELD_SORT, field);
        sortNumbers.put(field, new SMTTermNumber(2, 3, sorts.get(BINT_SORT)));
        // LocSet
        SMTSort locset = new SMTSort(LOCSET_SORT);
        locset.setBitSize(settings.getLocSetBound());
        maxSize = Math.max(maxSize, locset.getBitSize());
        sorts.put(LOCSET_SORT, locset);
        sortNumbers.put(locset, new SMTTermNumber(4, 3, sorts.get(BINT_SORT)));
        // Object
        SMTSort object = new SMTSort(OBJECT_SORT);
        object.setBitSize(settings.getObjectBound());
        maxSize = Math.max(maxSize, object.getBitSize());
        sorts.put(OBJECT_SORT, object);
        sortNumbers.put(object, new SMTTermNumber(3, 3, sorts.get(BINT_SORT)));
        // Seq
        SMTSort seq = new SMTSort(SEQ_SORT);
        seq.setBitSize(settings.getSeqBound());
        maxSize = Math.max(maxSize, seq.getBitSize());
        sorts.put(SEQ_SORT, seq);
        sortNumbers.put(seq, new SMTTermNumber(7, 3, sorts.get(BINT_SORT)));
        // Any
        SMTSort any = new SMTSort(ANY_SORT);
        any.setBitSize((int) (maxSize + 3));
        sorts.put(ANY_SORT, any);
        sortNumbers.put(any, new SMTTermNumber(6, 3, sorts.get(BINT_SORT)));
        // don't forget the bool sort number!!
        sortNumbers.put(SMTSort.BOOL, new SMTTermNumber(0, 3, sorts.get(BINT_SORT)));
    }

    @Override
    public StringBuffer translateProblem(Sequent sequent, Services services, SMTSettings settings)
            throws IllegalFormulaException {
        this.settings = settings;
        this.services = services;
        Term problem = sequentToTerm(sequent, services);
        SMTFile file = translateProblem(problem);
        String s = file.toString();
        return new StringBuffer(s);
    }

    public ModelExtractor getQuery() {
        for (var f : functions.values()) {
            query.addFunction(f);
        }
        types.setServices(services);
        types.setJavaSorts(extendedJavaSorts);
        types.setSettings(settings);
        types.setSortNumbers(Objects.requireNonNull(sortNumbers, "sortNumbers"));
        types.setSorts(Objects.requireNonNull(sorts, "sorts"));
        query.setIntBound((int) settings.getIntBound());
        query.setTypes(types);
        return query;
    }

    /**
     * Creates the null constant.
     */
    private SMTTerm createNullConstant() {
        Map<String, SMTSort> sorts = Objects.requireNonNull(this.sorts, "sorts");
        SMTSort object = Objects.requireNonNull(sorts.get(OBJECT_SORT), "OBJECT_SORT sort");
        SMTFunction f = new SMTFunction(NULL_CONSTANT, new LinkedList<>(), object);
        SMTTerm zero = new SMTTermNumber(0, settings.getObjectBound(), object);
        SMTFunctionDef def = new SMTFunctionDef(f, new LinkedList<>(), zero);
        def.setComment(
            "This function is dedicated to Mattias, who has insisted for a long time that the "
                + "null object should always be object 0.");
        functions.put(NULL_CONSTANT, def);
        functionDefinitionOrder.add(NULL_CONSTANT);
        types.putConstantType(Util.processName(NULL_CONSTANT), object);
        return SMTTerm.call(def);
    }

    /**
     * Creates the necessary sequence functions and assertions.
     */
    private void createSeqConstantsAndAssertions() {
        Map<String, SMTSort> sorts = Objects.requireNonNull(this.sorts, "sorts");
        SMTSort seqSort = Objects.requireNonNull(sorts.get(SEQ_SORT), "SEQ_SORT sort");
        SMTSort anySort = Objects.requireNonNull(sorts.get(ANY_SORT), "ANY_SORT sort");
        SMTSort bintSort = Objects.requireNonNull(sorts.get(BINT_SORT), "BINT_SORT sort");
        // seq empty
        SMTFunction seqEmpty = new SMTFunction(SEQ_EMPTY, new LinkedList<>(), seqSort);
        functions.put(SEQ_EMPTY, seqEmpty);
        types.putConstantType(SEQ_EMPTY, seqSort);
        // seq outside
        SMTFunction outside = new SMTFunction(SEQ_OUTSIDE, new LinkedList<>(), anySort);
        functions.put(SEQ_OUTSIDE, outside);
        types.putConstantType(SEQ_OUTSIDE, anySort);
        List<SMTSort> getDomain = new LinkedList<>();
        getDomain.add(seqSort);
        getDomain.add(bintSort);
        // seqget
        SMTFunction seqGet = new SMTFunction(SEQ_GET, getDomain, anySort);
        functions.put(SEQ_GET, seqGet);
        List<SMTSort> lenDomain = new LinkedList<>();
        lenDomain.add(seqSort);
        // seqlen
        SMTFunction seqLen = new SMTFunction(SEQ_LEN, lenDomain, bintSort);
        functions.put(SEQ_LEN, seqLen);
        // Assertion 1: length >= 0
        SMTTermVariable i = new SMTTermVariable("i", bintSort);
        SMTTermVariable s = new SMTTermVariable("s", seqSort);
        SMTTerm lenS = SMTTerm.call(Objects.requireNonNull(functions.get(SEQ_LEN), SEQ_LEN), s);
        SMTTerm zero = new SMTTermNumber(0, settings.getIntBound(), bintSort);
        SMTTerm axiom1 = lenS.gte(zero);
        axiom1 = axiom1.forall(s);
        axiom1.setComment("All sequents have length >= 0");
        functionTypeAssertions.add(axiom1);
        // Assertion 2: out of bounds -> outside
        SMTTerm getS =
            SMTTerm.call(Objects.requireNonNull(functions.get(SEQ_GET), SEQ_GET), s, i);
        SMTTerm left = i.lt(zero).or(lenS.lte(i));
        SMTTerm right =
            getS.equal(SMTTerm.call(
                Objects.requireNonNull(functions.get(SEQ_OUTSIDE), SEQ_OUTSIDE)));
        SMTTerm axiom2 = left.implies(right);
        List<SMTTermVariable> a2vars = new LinkedList<>();
        a2vars.add(s);
        a2vars.add(i);
        axiom2 = axiom2.forall(a2vars);
        axiom2.setComment("Index out of bounds implies seqGetOutside");
        functionTypeAssertions.add(axiom2);

        // Axiom 4: length of empty is 0
        SMTTerm lenEmpty = SMTTerm.call(Objects.requireNonNull(functions.get(SEQ_LEN), SEQ_LEN),
            SMTTerm.call(Objects.requireNonNull(functions.get(SEQ_EMPTY), SEQ_EMPTY)));
        SMTTerm axiom4 = lenEmpty.equal(zero);
        axiom4.setComment("Length of seqEmpty is 0");
        functionTypeAssertions.add(axiom4);
    }

    /**
     * Creates the empty constant.
     */
    private SMTTerm createEmptyConstant() {
        Map<String, SMTSort> sorts = Objects.requireNonNull(this.sorts, "sorts");
        SMTSort locsetSort = Objects.requireNonNull(sorts.get(LOCSET_SORT), "LOCSET_SORT sort");
        SMTSort objectSort = Objects.requireNonNull(sorts.get(OBJECT_SORT), "OBJECT_SORT sort");
        SMTSort fieldSort = Objects.requireNonNull(sorts.get(FIELD_SORT), "FIELD_SORT sort");
        SMTFunction elementOf =
            Objects.requireNonNull(elementOfFunction, "elementOfFunction");
        SMTFunction f = new SMTFunction(EMPTY_CONSTANT, new LinkedList<>(), locsetSort);
        functions.put(EMPTY_CONSTANT, f);
        SMTTerm empty = SMTTerm.call(f);
        SMTTermVariable o = new SMTTermVariable("o", objectSort);
        SMTTermVariable v = new SMTTermVariable("f", fieldSort);
        SMTTerm elementOfEmpty = SMTTerm.call(elementOf, o, v, empty);
        SMTTerm sub = elementOfEmpty.not();
        List<SMTTermVariable> vars = new LinkedList<>();
        vars.add(o);
        vars.add(v);
        SMTTerm assertion = forallWithoutPatterns(vars, sub);
        functionTypeAssertions.add(assertion);
        types.putConstantType(Util.processName(EMPTY_CONSTANT), locsetSort);
        return empty;
    }

    /**
     * Creates assertion which states that the length of each object is greater than or equal to 0.
     */
    private void generateLengthAssertions() {
        Map<String, SMTSort> sorts = Objects.requireNonNull(this.sorts, "sorts");
        SMTSort objectSort = Objects.requireNonNull(sorts.get(OBJECT_SORT), "OBJECT_SORT sort");
        SMTSort bintSort = Objects.requireNonNull(sorts.get(BINT_SORT), "BINT_SORT sort");
        SMTFunction length = Objects.requireNonNull(functions.get(LENGTH), LENGTH);
        SMTTermVariable o = new SMTTermVariable("o", objectSort);
        SMTTerm call = SMTTerm.call(length, o);
        SMTTermNumber zero = new SMTTermNumber(0, settings.getIntBound(), bintSort);
        SMTTerm gtzero = call.gte(zero);
        SMTTerm assertion1 = forallWithoutPatterns(o, gtzero);
        assertion1.setComment("Assert that all lengths are positive");
        functionTypeAssertions.add(assertion1);
    }

    /**
     * Creates an SMT constant for each named field pointing to a distinct value. Creates the arr
     * function.
     */
    private void generateFieldFunctionDefinitions() {
        Map<String, SMTSort> sorts = Objects.requireNonNull(this.sorts, "sorts");
        List<SMTFunction> fieldConstants = new LinkedList<>();
        // also dynamically calculate bound for field
        int bound = 0;
        for (var f : functions.values()) {
            if (Objects.requireNonNull(f.getDomainSorts(), "domain sorts").size() == 0
                    && Objects.requireNonNull(f.getImageSort(), "image sort").getId()
                            .equals(FIELD_SORT)) {
                fieldConstants.add(f);
                ++bound;
            }
        }
        SMTSort field = Objects.requireNonNull(sorts.get(FIELD_SORT), "FIELD_SORT sort");
        long intSize = settings.getIntBound();
        long fieldSize;
        // compute bitsize for sort field
        field.setBitSize(intSize);
        field.setBound(field.getBound() + bound);
        fieldSize = field.getBitSize();
        // create function definition for all named fields
        long i = (long) Math.pow(2, intSize);
        for (SMTFunction f : fieldConstants) {
            SMTTermNumber fieldarg = new SMTTermNumber(i++, fieldSize, sorts.get(BINT_SORT));
            SMTFunctionDef fieldConstant = new SMTFunctionDef(f, new LinkedList<>(), fieldarg);
            String id = Objects.requireNonNull(f.getId(), "function id");
            if (!functions.containsKey(id)) {
                id = id.replace("|", "");
            }
            functions.put(id, fieldConstant);
            functionDefinitionOrder.add(id);
        }
        // create arr function def
        SMTTermVariable intarg = new SMTTermVariable(varName('i'),
            Objects.requireNonNull(sorts.get(BINT_SORT), "BINT_SORT sort"));
        long diff = fieldSize - intSize;
        SMTTermNumber bitDiff = new SMTTermNumber(0, diff, sorts.get(BINT_SORT));
        SMTTerm sub = bitDiff.concat(intarg);
        SMTFunctionDef arr = new SMTFunctionDef(ARR_FUNCTION_NAME, intarg, field, sub);
        functions.put(ARR_FUNCTION_NAME, arr);
        functionDefinitionOrder.add(ARR_FUNCTION_NAME);
    }

    /**
     * Creates the wellformed function definition.
     */
    private void generateWellFormedAssertions() throws IllegalFormulaException {
        Map<String, SMTSort> sorts = Objects.requireNonNull(this.sorts, "sorts");
        SMTFunction selectFun = Objects.requireNonNull(selectFunction, "selectFunction");
        SMTTerm nullConst = Objects.requireNonNull(nullConstant, "nullConstant");
        SMTFunction elementOf = Objects.requireNonNull(elementOfFunction, "elementOfFunction");
        SMTSort heapSort = Objects.requireNonNull(sorts.get(HEAP_SORT), "HEAP_SORT sort");
        SMTSort objectSort = Objects.requireNonNull(sorts.get(OBJECT_SORT), "OBJECT_SORT sort");
        SMTSort fieldSort = Objects.requireNonNull(sorts.get(FIELD_SORT), "FIELD_SORT sort");
        SMTSort bintSort = Objects.requireNonNull(sorts.get(BINT_SORT), "BINT_SORT sort");
        SMTSort locsetSort = Objects.requireNonNull(sorts.get(LOCSET_SORT), "LOCSET_SORT sort");
        // Assertion 1:
        SMTTermVariable h = new SMTTermVariable("h", heapSort);
        SMTTermVariable o = new SMTTermVariable("o", objectSort);
        SMTTermVariable f = new SMTTermVariable("f", fieldSort);
        SMTTermVariable o1 = new SMTTermVariable("o1", objectSort);
        SMTTermVariable f1 = new SMTTermVariable("f1", fieldSort);
        SMTTermVariable bi = new SMTTermVariable(varName('i'), bintSort);
        List<SMTTerm> vars = new LinkedList<>();
        vars.add(h);
        vars.add(o);
        vars.add(f);
        // wellformed(h)
        // select(h,o,f)
        SMTTerm select = SMTTerm.call(selectFun, vars);

        // any2obj(select(h,o,f))
        SMTTerm selectObj = castTermIfNecessary(select, objectSort);

        // any2obj(select(h,o,f)) == null
        SMTTerm right = selectObj.equal(nullConst);
        // created
        SMTTerm created =
            SMTTerm.call(
                Objects.requireNonNull(functions.get(CREATED_FIELD_NAME), CREATED_FIELD_NAME));
        List<SMTTerm> args = new LinkedList<>();
        args.add(h);
        args.add(selectObj);
        args.add(created);
        // select(h,any2obj(select(h,o,f)),created)
        SMTTerm selectCreated = SMTTerm.call(selectFun, args);
        SMTTerm selectCreatedBool = castTermIfNecessary(selectCreated, SMTSort.BOOL);
        right = right.or(selectCreatedBool);
        SMTTerm assertion1 = right;
        List<SMTTermVariable> assertion1Vars = new LinkedList<>();
        assertion1Vars.add(o);
        assertion1Vars.add(f);
        assertion1 = forallWithoutPatterns(assertion1Vars, assertion1);
        // Assertion 2 - locset
        SMTFunction isLocSetFun = getIsFunction(locsetSort);
        SMTTerm selectLocSet = castTermIfNecessary(select, locsetSort);
        SMTTerm right2 = o1.equal(nullConst);
        SMTTerm selectCreated2 = SMTTerm.call(selectFun, h, o1, created);
        SMTTerm selectCreatedBool2 = castTermIfNecessary(selectCreated2, SMTSort.BOOL);
        right2 = right2.or(selectCreatedBool2);
        List<SMTTermVariable> forallVariables = new LinkedList<>();
        forallVariables.add(o);
        forallVariables.add(f);
        forallVariables.add(o1);
        forallVariables.add(f1);
        SMTTerm assertion2 = SMTTerm.call(elementOf, o1, f1, selectLocSet).implies(right2);
        assertion2 = forallWithoutPatterns(forallVariables, assertion2);
        // Assertion(s) 3 - normal field types
        SMTTerm assertion3 = SMTTerm.TRUE;
        for (String field : fieldSorts.keySet()) {
            assertion3 = assertion3.and(addAssertionForField(field));
        }
        assertion3 = forallWithoutPatterns(o, assertion3);
        // Assertion(s) 4 - array field types
        SMTTerm assertion4 = new SMTTerm.True();
        for (Sort s : thierarchy.getArraySortList()) {
            String name = s.name().toString();
            addTypePredicate(s);
            String single = name.substring(0, name.length() - 2);
            SMTFunction tp = getTypePredicate(name);
            if (tp == null) {
                continue;
            }
            SMTTerm tpo = SMTTerm.call(tp, o);
            SMTTerm oNotNull = o.equal(nullConst).not();
            SMTTerm premise = tpo.and(oNotNull);
            SMTTerm arr = SMTTerm.call(
                Objects.requireNonNull(functions.get(ARR_FUNCTION_NAME), ARR_FUNCTION_NAME), bi);
            SMTTerm selectArr = SMTTerm.call(selectFun, h, o, arr);
            SMTTerm typeReq;
            switch (single) {
                case "int", "char", "byte" -> typeReq =
                    SMTTerm.call(getIsFunction(bintSort), selectArr);
                case "java.lang.Object" -> typeReq =
                    SMTTerm.call(getIsFunction(objectSort), selectArr);
                case "boolean" -> typeReq = SMTTerm.call(getIsFunction(SMTSort.BOOL), selectArr);
                default -> {
                    typeReq = SMTTerm.call(getIsFunction(objectSort), selectArr);
                    Sort singleSort = Objects.requireNonNull(
                        Objects.requireNonNull(services.getJavaInfo().getKeYJavaType(single),
                            "KJT of " + single).getSort(),
                        "sort of " + single);
                    addTypePredicate(singleSort);
                    SMTFunction tps = Objects.requireNonNull(
                        getTypePredicate(singleSort.name().toString()),
                        "type predicate of " + singleSort.name());
                    SMTTerm selectObjArr = castTermIfNecessary(selectArr, objectSort);
                    typeReq = typeReq.and(SMTTerm.call(tps, selectObjArr));
                }
            }
            assertion4 = assertion4.and(premise.implies(typeReq));
        }
        List<SMTTermVariable> a4vars = new LinkedList<>();
        a4vars.add(o);
        a4vars.add(bi);
        assertion4 = forallWithoutPatterns(a4vars, assertion4);
        // Combined Assertion
        SMTTerm finalAssertion = assertion1.and(assertion2).and(assertion3).and(assertion4);
        wellformedFunction = new SMTFunctionDef(
            Objects.requireNonNull(wellformedFunction, "wellformedFunction"), h, finalAssertion);
        functions.put(WELL_FORMED_NAME, wellformedFunction);
        functionDefinitionOrder.add(WELL_FORMED_NAME);
    }

    /**
     * Create the created field constant.
     */
    private void createCreatedConstant() {
        Map<String, SMTSort> sorts = Objects.requireNonNull(this.sorts, "sorts");
        SMTFunction c = new SMTFunction(CREATED_FIELD_NAME, new LinkedList<>(),
            Objects.requireNonNull(sorts.get(FIELD_SORT), "FIELD_SORT sort"));
        functions.put(CREATED_FIELD_NAME, c);
    }

    /**
     * Create assertion which states that a field is of the correct type.
     */
    private SMTTerm addAssertionForField(String fieldName) throws IllegalFormulaException {
        Map<String, SMTSort> sorts = Objects.requireNonNull(this.sorts, "sorts");
        SMTTerm f =
            SMTTerm.call(Objects.requireNonNull(functions.get(fieldName), "field function"));
        Sort type = Objects.requireNonNull(fieldSorts.get(fieldName), "field sort");
        SMTSort target = translateSort(type);
        SMTTermVariable h = new SMTTermVariable("h",
            Objects.requireNonNull(sorts.get(HEAP_SORT), "HEAP_SORT sort"));
        SMTTermVariable o = new SMTTermVariable("o",
            Objects.requireNonNull(sorts.get(OBJECT_SORT), "OBJECT_SORT sort"));
        List<SMTTerm> selectArgs = new LinkedList<>();
        selectArgs.add(h);
        selectArgs.add(o);
        selectArgs.add(f);
        // select(h,o,f)
        SMTTerm select =
            SMTTerm.call(Objects.requireNonNull(selectFunction, "selectFunction"), selectArgs);
        // wellformed(h)
        SMTFunction isFunction = getIsFunction(target);
        // isTargetSort(select(h,o,f)) , TargetSort is bInt, object, bool, ...
        SMTTerm right = SMTTerm.call(isFunction, select);
        if (target.getId().equals(OBJECT_SORT)) {
            SMTTerm selectObj = castTermIfNecessary(select, target);
            String typeOfName = getTypePredicateName(type.toString());
            SMTFunction typeOf = typePredicates.get(typeOfName);
            if (typeOf == null) {
                LOGGER.error(typeOfName);
            }
            SMTTerm typeOfTerm = SMTTerm.call(
                Objects.requireNonNull(typeOf, "type predicate of " + typeOfName), selectObj);
            right = right.and(typeOfTerm);
        }
        return right;
    }

    /**
     * Casts a term to the specified sort, if the term is not already of that sort.
     *
     * @param term the term to be casted
     * @param target the sort to which the term must be casted
     * @return the casted term, or the original term if no cast was necessary
     */
    private SMTTerm castTermIfNecessary(SMTTerm term, SMTSort target) {
        if (term.sort().getId().equals(target.getId())) {
            return term;
        } else {
            SMTFunction cast = getCastFunction(term.sort(), target);
            return SMTTerm.call(cast, term);
        }
    }

    /**
     * Return a function which casts a term from the source sort to the target sort.
     */
    private SMTFunction getCastFunction(SMTSort source, SMTSort target) {
        SMTFunction f = functions.get(getCastFunctionName(source, target));
        return Objects.requireNonNullElseGet(f, () -> createCastFunction(source, target));
    }

    /**
     * Returns the name of a cast function determined by the specified source and target sorts.
     */
    private String getCastFunctionName(SMTSort source, SMTSort target) {
        return source.getId() + "2" + target.getId();
    }

    /**
     * Creates a function which casts a term from the source sort tot the target sort.
     */
    private SMTFunction createCastFunction(SMTSort source, SMTSort target) {
        String id = getCastFunctionName(source, target);
        List<SMTSort> domainSorts = new LinkedList<>();
        domainSorts.add(source);
        SMTFunction f = new SMTFunction(id, domainSorts, target);
        functions.put(id, f);
        addCastAssertions(source, target, id);
        return f;
    }

    /**
     * Adds the necessary assertions for a cast function
     *
     * @param source source sort of the cast function
     * @param target target sort of the cast function
     * @param id key where the cast function can be found in the function table
     */
    private void addCastAssertions(SMTSort source, SMTSort target, String id) {
        Map<String, SMTSort> sorts = Objects.requireNonNull(this.sorts, "sorts");
        List<SMTTerm> castAssertions =
            Objects.requireNonNull(this.castAssertions, "castAssertions");
        SMTTermVariable v = new SMTTermVariable("v", source);
        SMTFunction fun = getCastFunction(source, target);
        SMTTerm call = SMTTerm.call(fun, v);
        SMTSort anySort = Objects.requireNonNull(sorts.get(ANY_SORT), "ANY_SORT sort");
        long anySize = anySort.getBitSize();
        SMTTerm sub;
        if (target.getId().equals(anySort.getId())) {
            if (source.equals(SMTSort.BOOL)) {
                sub = SMTTerm.ite(v, new SMTTermNumber(1, anySize, sorts.get(BINT_SORT)),
                    new SMTTermNumber(0, anySize, sorts.get(BINT_SORT)));
            } else {
                SMTTermNumber n = Objects.requireNonNull(sortNumbers, "sortNumbers").get(source);
                if (n == null) {
                    LOGGER.error("{} has no number", source.getId());
                }
                long bitDiff = anySize - source.getBitSize() - 3;
                if (bitDiff == 0) {
                    sub = Objects.requireNonNull(n, "number of " + source).concat(v);
                } else {
                    SMTTermNumber diff = new SMTTermNumber(0, bitDiff, sorts.get(BINT_SORT));
                    sub = Objects.requireNonNull(n, "number of " + source)
                            .concat(diff.concat(v));
                }
            }
            SMTFunction is = functions.get(id);
            SMTFunctionDef def =
                new SMTFunctionDef(Objects.requireNonNull(is, "cast function"), v, sub);
            functions.put(id, def);
            functionDefinitionOrder.add(id);
            return;
        } else if (source.getId().equals(anySort.getId())) {
            if (target.equals(SMTSort.BOOL)) {
                SMTTermNumber one = new SMTTermNumber(1, anySize, sorts.get(BINT_SORT));
                SMTTermNumber zero = new SMTTermNumber(0, anySize, sorts.get(BINT_SORT));
                SMTTerm implies1 = v.equal(one).implies(call.equal(SMTTerm.TRUE));
                SMTTerm implies2 = v.equal(zero).implies(call.equal(SMTTerm.FALSE));
                sub = implies1.and(implies2);
            } else {
                // extract type
                long targetSize = target.getBitSize();
                List<SMTSort> extrIDDomain = new LinkedList<>();
                extrIDDomain.add(anySort);
                SMTFunction isFunction = getIsFunction(target);
                // extract value
                long firstBit = targetSize - 1;
                long lastBit = 0;
                String extractValID = "(_ extract " + firstBit + " " + lastBit + ")";
                List<SMTSort> extrValDomain = new LinkedList<>();
                extrValDomain.add(anySort);
                SMTFunction extractVal =
                    new SMTFunction(extractValID, extrIDDomain, SMTSort.mkBV(targetSize));
                SMTTerm extractValue = SMTTerm.call(extractVal, v);
                SMTTerm right = call.equal(extractValue);
                if (target.getId().equals(OBJECT_SORT)) {
                    SMTTerm condition = SMTTerm.call(isFunction, v);
                    SMTTerm trueCase = extractValue;
                    SMTTerm falseCase = Objects.requireNonNull(nullConstant, "nullConstant");
                    sub = new SMTTermITE(condition, trueCase, falseCase);
                    SMTFunction is = functions.get(id);
                    SMTFunctionDef def =
                        new SMTFunctionDef(Objects.requireNonNull(is, "cast function"), v, sub);
                    functions.put(id, def);
                    functionDefinitionOrder.add(id);
                    return;
                } else if (target.getId().equals(LOCSET_SORT)) {
                    SMTTerm condition = SMTTerm.call(isFunction, v);
                    SMTTerm trueCase = extractValue;
                    SMTTerm falseCase = Objects.requireNonNull(emptyConstant, "emptyConstant");
                    sub = new SMTTermITE(condition, trueCase, falseCase);
                    SMTFunction is = functions.get(id);
                    SMTFunctionDef def =
                        new SMTFunctionDef(Objects.requireNonNull(is, "cast function"), v, sub);
                    functions.put(id, def);
                    functionDefinitionOrder.add(id);
                    return;
                } else {
                    sub = SMTTerm.call(isFunction, v).implies(right);
                }
            }
        } else {
            SMTSort any = Objects.requireNonNull(sorts.get(ANY_SORT), "ANY_SORT sort");
            String sourceName = source.getId();
            String targetName = target.getId();
            if (sourceName.equals(FIELD_SORT) || sourceName.equals(HEAP_SORT)
                    || targetName.equals(FIELD_SORT) || targetName.equals(HEAP_SORT)) {
                throw new IllegalStateException(
                    "Error: Attempted cast between " + sourceName + " to " + targetName);
            }

            SMTFunction s2any = getCastFunction(source, any);
            SMTFunction any2t = getCastFunction(any, target);
            SMTTerm body = SMTTerm.call(s2any, v);
            body = SMTTerm.call(any2t, body);
            SMTFunctionDef def =
                new SMTFunctionDef(Objects.requireNonNull(functions.get(id), "cast function"), v,
                    body);
            functions.put(id, def);
            functionDefinitionOrder.add(id);
            return;
        }
        if (sub != null) {
            SMTTerm assertion = forallWithoutPatterns(v, sub);
            assertion.setComment("Assertion for " + fun.getId());
            castAssertions.add(assertion);
        }
    }

    /**
     * Recursively finds all sorts in a term
     *
     * @param sorts list of accumulated sorts
     * @param term the term where we look for the sorts
     */
    private void findSorts(Set<Sort> sorts, Term term) {
        addSingleSort(sorts, term.sort());
        if (term.op() instanceof ParametricFunctionInstance pfi) {
            for (GenericArgument a : pfi.getArgs()) {
                addSingleSort(sorts, a.sort());
            }
        }
        for (Term sub : term.subs()) {
            findSorts(sorts, sub);
        }
    }

    private void addSingleSort(Set<Sort> sorts, Sort s) {
        String name = s.name().toString();
        JavaInfo javaInfo = services.getJavaInfo();
        Sort object = Objects.requireNonNull(javaInfo.getJavaLangObject().getSort(), "object sort");
        Sort nullSort = Objects.requireNonNull(services.getTypeConverter().getHeapLDT())
                .getNull().sort();
        // if java reference type
        if (s.extendsTrans(object) && !s.equals(nullSort)) {
            sorts.add(s);
        }
        // if array type- add element type
        if (name.endsWith("[]")) {
            String single = name.substring(0, name.length() - 2);
            Sort singleSort = Objects.requireNonNull(
                Objects.requireNonNull(services.getJavaInfo().getKeYJavaType(single),
                    "KJT of " + single).getSort(),
                "sort of " + single);
            addSingleSort(sorts, singleSort);
        }
    }

    /**
     * Translates a KeY problem into a SMTFile.
     *
     * @param problem The KeY proof obligation.
     */
    private SMTFile translateProblem(Term problem) throws IllegalFormulaException {
        SMTFile file = new SMTFile();
        // initialize smt sorts
        cc.countConstants(problem);
        initSMTSorts();
        Map<String, SMTSort> sorts = Objects.requireNonNull(this.sorts, "sorts");
        findSorts(javaSorts, problem);
        // create special functions and constants
        createSpecialFunctions();
        // Translate the proof obligation
        SMTTerm po = translateTerm(problem);
        po = po.not();
        po.setComment("The negated proof obligation");
        generateTypeConstraints();
        generateFieldFunctionDefinitions();
        generateWellFormedAssertions();
        generateLengthAssertions();
        if (GUARD_OVERFLOW) {
            OverflowChecker oc =
                new OverflowChecker(Objects.requireNonNull(sorts.get(BINT_SORT), "BINT_SORT sort"));
            Set<SMTTerm> groundTerms = new HashSet<>();
            oc.searchArithGroundTerms(groundTerms, po);
            overflowGuards.addAll(oc.createGuards(groundTerms));
            oc.processTerm(po);
        }

        // Add SMT sorts to file.
        for (String s : sorts.keySet()) {
            file.addSort(sorts.get(s));
        }
        // Add type predicates as functions to KeY file.
        for (String s : typePredicates.keySet()) {
            file.addFunction(typePredicates.get(s));
        }
        // Add other function declarations to file.
        for (String s : functions.keySet()) {
            SMTFunction f = functions.get(s);
            if (!(f instanceof SMTFunctionDef)) {
                file.addFunction(functions.get(s));
            }
        }
        // Add function definitions to file.
        for (String s : functionDefinitionOrder) {
            file.addFunction(Objects.requireNonNull(functions.get(s), "function " + s));
        }
        // Add assertions for type hierarchy to file.
        for (String s : typeAssertions.keySet()) {
            file.addFormula(typeAssertions.get(s));
        }
        // Add function return type assertions to file.
        file.addFormulas(functionTypeAssertions);
        // Add cast assertions to file.
        file.addFormulas(Objects.requireNonNull(castAssertions, "castAssertions"));
        // Add wellformedness assertions to file.
        file.addFormulas(wellFormedAssertions);
        // Add overflow formulas to file
        for (SMTTerm term : overflowGuards) {
            term.setComment("Overflow guard");
            file.addFormula(term);
        }
        // should all objects satisfy their invariant?
        if (settings.invarianForall()) {
            SMTTermVariable o = new SMTTermVariable("o",
                Objects.requireNonNull(sorts.get(OBJECT_SORT), "OBJECT_SORT sort"));
            SMTTermVariable h = new SMTTermVariable("h",
                Objects.requireNonNull(sorts.get(HEAP_SORT), "HEAP_SORT sort"));
            List<SMTTermVariable> vars = new LinkedList<>();
            vars.add(h);
            vars.add(o);
            SMTTerm inv = SMTTerm.call(
                Objects.requireNonNull(functions.get(CLASS_INVARIANT), CLASS_INVARIANT), h, o);
            SMTTerm forall = inv.forall(vars);
            file.addFormula(forall);
        }
        // Add assertion stating that all fields are distinct to file.
        // Add the proof obligation to file.
        file.addFormula(po);
        return file;
    }

    /**
     * Translates a KeY term to an SMT term.
     *
     * @param term the KeY term.
     * @return the SMT term.
     */
    private SMTTerm translateTerm(Term term) throws IllegalFormulaException {
        Map<String, SMTSort> sorts = Objects.requireNonNull(this.sorts, "sorts");
        Operator op = term.op();
        if (opTable.containsKey(op)) {
            SMTTerm left = translateTerm(term.sub(0));
            SMTTerm right = translateTerm(term.sub(1));
            // make necessary casts
            if (!left.sort().getId().equals(right.sort().getId())) {
                if (left.sort().getId().equals(ANY_SORT)) {
                    if (right instanceof SMTTermCall tc) {
                        if (Objects.requireNonNull(tc.getFunc().getId(), "function id")
                                .startsWith(ANY_SORT + "2")) {
                            right = tc.getArgs().get(0);
                        } else {
                            right = castTermIfNecessary(right,
                                Objects.requireNonNull(sorts.get(ANY_SORT), "ANY_SORT sort"));
                        }
                    } else {
                        right = castTermIfNecessary(right,
                            Objects.requireNonNull(sorts.get(ANY_SORT), "ANY_SORT sort"));
                    }
                } else if (right.sort().getId().equals(ANY_SORT)) {
                    if (left instanceof SMTTermCall tc) {
                        if (Objects.requireNonNull(tc.getFunc().getId(), "function id")
                                .startsWith(ANY_SORT + "2")) {
                            left = tc.getArgs().get(0);
                        } else {
                            left = castTermIfNecessary(left,
                                Objects.requireNonNull(sorts.get(ANY_SORT), "ANY_SORT sort"));
                        }
                    } else {
                        left = castTermIfNecessary(left,
                            Objects.requireNonNull(sorts.get(ANY_SORT), "ANY_SORT sort"));
                    }
                }
            }
            return left.multOp(opTable.get(op), right);
        } else if (op == Junctor.NOT) {
            SMTTerm sub = translateTerm(term.sub(0));
            return sub.not();
        } else if (op == IfThenElse.IF_THEN_ELSE) {
            SMTTerm condition = translateTerm(term.sub(0));
            SMTTerm trueCase = translateTerm(term.sub(1));
            SMTTerm falseCase = translateTerm(term.sub(2));
            if (!trueCase.sort().getId().equals(falseCase.sort().getId())) {
                trueCase = castTermIfNecessary(trueCase,
                    Objects.requireNonNull(sorts.get(ANY_SORT), "ANY_SORT sort"));
                falseCase = castTermIfNecessary(falseCase,
                    Objects.requireNonNull(sorts.get(ANY_SORT), "ANY_SORT sort"));
            }
            return SMTTerm.ite(condition, trueCase, falseCase);
        } else if (op == Quantifier.ALL || op == Quantifier.EX) {
            var vars = term.varsBoundHere(0);
            Debug.assertTrue(vars.size() == 1);
            SMTTermVariable var = translateVariable(vars.get(0));
            List<SMTTermVariable> variables = new LinkedList<>();
            quantifiedVariables.add(var);
            variables.add(var);
            Sort sort = vars.get(0).sort();
            String sortName = sort.name().toString();
            String id = getTypePredicateName(sortName);
            SMTTerm sub = translateTerm(term.sub(0));
            if (typePredicates.containsKey(id) && !sort.equals(objectSort)) {
                SMTTerm call = SMTTerm.call(typePredicates.get(id), var);
                sub = call.implies(sub);
            }
            SMTTerm result = op == Quantifier.ALL ? forallWithoutPatterns(variables, sub)
                    : existsWithoutPatterns(variables, sub);
            quantifiedVariables.remove(quantifiedVariables.size() - 1);
            return result;
        } else if (op == Junctor.TRUE) {
            return SMTTerm.TRUE;
        } else if (op == Junctor.FALSE) {
            return SMTTerm.FALSE;
        } else if (op == Objects.requireNonNull(services.getTypeConverter().getHeapLDT())
                .getNull()) {
            return Objects.requireNonNull(nullConstant, "nullConstant");
        } else if (op instanceof QuantifiableVariable qop) {
            // translate as variable or constant
            SMTTermVariable var = translateVariable(qop);
            if (quantifiedVariables.contains(var)) {
                return var;
            } else {
                SMTFunction constant = translateConstant(var.getId(), qop.sort());
                return SMTTerm.call(constant);
            }
        } else if (op instanceof ProgramVariable pv) {
            SMTFunction constant = translateConstant(pv.name().toString(), pv.sort());
            return SMTTerm.call(constant);
        } else if (op == services.getTypeConverter().getIntegerLDT().getNumberSymbol()) {
            Debug.assertTrue(term.arity() == 1);

            long num = Objects.requireNonNull(NumberTranslation.translate(term.sub(0)),
                "translated number").longValue();
            long size = Objects.requireNonNull(sorts.get(BINT_SORT), "BINT_SORT sort").getBitSize();
            // modulo max int
            SMTTerm n;
            if (num < 0) {
                n = new SMTTermNumber(-num, size, sorts.get(BINT_SORT));
                return n.unaryOp(SMTTermUnaryOp.Op.BVNEG);
            } else {
                return new SMTTermNumber(num, size, sorts.get(BINT_SORT));
            }

        } else if (op instanceof Function fun) {
            if (isTrueConstant(fun, services)) {
                return SMTTerm.TRUE;
            } else if (isFalseConstant(fun, services)) {
                return SMTTerm.FALSE;
            } else if (fun == services.getTypeConverter().getIntegerLDT().getNeg()) {
                SMTTerm left =
                    new SMTTermNumber(0, settings.getIntBound(), sorts.get(BINT_SORT));
                SMTTerm right = translateTerm(term.sub(0));
                return left.minus(right);
            } else {
                return translateCall(fun, term.subs());
            }
        } else {
            String msg = "Unable to translate " + term + " of type " + term.getClass().getName();
            throw new IllegalStateException(msg);
        }
    }

    /**
     * Translates a quantified variable.
     */
    private SMTTermVariable translateVariable(QuantifiableVariable q)
            throws IllegalFormulaException {
        SMTSort s = translateSort(q.sort());
        return new SMTTermVariable(q.name().toString(), s);
    }

    /**
     * Translates a KeY sort to an SMT sort.
     */
    private SMTSort translateSort(Sort s) throws IllegalFormulaException {
        Map<String, SMTSort> sorts = Objects.requireNonNull(this.sorts, "sorts");
        if (s.equals(boolSort)) {
            return SMTSort.BOOL;
        } else if (s.equals(JavaDLTheory.FORMULA)) {
            return SMTSort.BOOL;
        } else if (s.equals(integerSort)) {
            return Objects.requireNonNull(sorts.get(BINT_SORT), "BINT_SORT sort");
        } else if (s.equals(heapSort)) {
            return Objects.requireNonNull(sorts.get(HEAP_SORT), "HEAP_SORT sort");
        } else if (s.equals(fieldSort)) {
            return Objects.requireNonNull(sorts.get(FIELD_SORT), "FIELD_SORT sort");
        } else if (s.equals(locsetSort)) {
            return Objects.requireNonNull(sorts.get(LOCSET_SORT), "LOCSET_SORT sort");
        } else if (s.equals(JavaDLTheory.ANY)) {
            return Objects.requireNonNull(sorts.get(ANY_SORT), "ANY_SORT sort");
        } else if (s.equals(seqSort)) {
            return Objects.requireNonNull(sorts.get(SEQ_SORT), "SEQ_SORT sort");
        } else {

            if (!(s.equals(objectSort) || s.extendsTrans(objectSort))) {
                throw new IllegalFormulaException(
                    "Translation Failed: Unsupported Sort: " + s.name());
            }
            LOGGER.debug("Found sort in PO: {}", s);
            javaSorts.add(s);
            addTypePredicate(s);
            return Objects.requireNonNull(sorts.get(OBJECT_SORT), "OBJECT_SORT sort");
        }
    }

    /**
     * Generates the necessary assertions for specifying the type hierarchy.
     */
    private void generateTypeConstraints() throws IllegalFormulaException {
        // create type hierarchy assertions
        Set<Sort> tempsorts = new HashSet<>(javaSorts);
        for (Sort s : tempsorts) {
            addTypeConstarints(s);
        }
        // null is of all types
        List<SMTTerm> typeCalls = new LinkedList<>();
        for (String s : typePredicates.keySet()) {
            SMTFunction f = typePredicates.get(s);
            typeCalls.add(SMTTerm.call(f, Objects.requireNonNull(nullConstant, "nullConstant")));
        }
        SMTTerm nullTypeAssertion = SMTTerm.and(typeCalls);
        nullTypeAssertion.setComment("Assert that null is all types");
        typeAssertions.put("null", nullTypeAssertion);
        // create exactinstance predicate for all used types
        Set<Sort> tempSortList = new HashSet<>(extendedJavaSorts);
        for (Sort s : tempSortList) {
            getExactInstanceFunction(s);
        }
        extendedJavaSorts = tempSortList;
    }

    /**
     * Generates the type assertions for the java reference type s.
     */
    private void addTypeConstarints(Sort s) throws IllegalFormulaException {
        Map<String, SMTSort> sorts = Objects.requireNonNull(this.sorts, "sorts");
        // Did we already specify the constraints?
        if (typeAssertions.containsKey(s.toString())) {
            return;
        }
        // Do not specify constraint for these sorts:
        if (s == JavaDLTheory.ANY || s.equals(objectSort)
                || s.name().toString().equalsIgnoreCase("Null")) {
            return;
        }
        /*
         * First we need to say that if an object is of type s, then it is of the type of its
         * parents as well.
         */
        // create a variable x of type object
        SMTTermVariable var = new SMTTermVariable("x",
            Objects.requireNonNull(sorts.get(OBJECT_SORT), "OBJECT_SORT sort"));
        // generate the type predicate for sort s
        addTypePredicate(s);
        // get the parent of sort s
        Set<SortNode> parents = thierarchy.getParents(s);
        SMTTerm parentsFormulae = SMTTerm.TRUE;
        // for each parent sort of s
        for (SortNode n : parents) {
            // first we need to generate the type constraints for the parent
            addTypeConstarints(n.getSort());
            // we should have a type predicate for the parent now
            SMTFunction typefun = typePredicates.get(getTypePredicateName(n.getSort().toString()));
            // no type predicate means that the parent was Object or Any, so
            // ignore it
            if (typefun == null) {
                LOGGER.debug("Could not find parent: {}", n.getSort().name());
                continue;
            }
            // say that x is of parent type
            SMTTerm parType = SMTTerm.call(typefun, var);
            // add it to the other parent assertions
            parentsFormulae = parentsFormulae.and(parType);
        }
        // typeOfS(x)
        SMTFunction tf = typePredicates.get(getTypePredicateName(s.toString()));
        if (tf == null) {
            LOGGER.error("Error: could not find type predicate: {}",
                getTypePredicateName(s.toString()));
        }
        SMTTerm left = SMTTerm.call(Objects.requireNonNull(tf, "type predicate of " + s), var);
        SMTTerm right = null;
        // x == null
        List<SMTTerm> eqnullArgs = var.toList();
        eqnullArgs.add(
            SMTTerm.call(Objects.requireNonNull(functions.get(NULL_CONSTANT), NULL_CONSTANT)));
        SMTTerm eqnull = SMTTerm.equal(eqnullArgs);
        SMTTerm eiCall = null;
        if (s.isAbstract() || isFinal(s)) {
            SMTFunction ei = getExactInstanceFunction(s);
            eiCall = SMTTerm.call(ei, var);
            // equals null or (is parent and not exact instance)
            right = eqnull.or(parentsFormulae.and(eiCall.not()));
        }
        if (!isInterface(s)) {
            Sort concreteParent = null;
            Set<SortNode> concreteParents = concreteHierarchy.getParents(s);
            for (SortNode n : concreteParents) {
                addTypePredicate(n.getSort());
                if (concreteParent == null || concreteParent.equals(objectSort)) {
                    concreteParent = n.getSort();
                }
            }
            LOGGER.debug("Concrete parent: {}", String.valueOf(concreteParent));
            if (concreteParent == null) {
                LOGGER.debug("{} has no concrete Parent", s);
            }
            Set<SortNode> siblings = getChildrenOf(concreteParent);
            SMTTerm sibFormulae = SMTTerm.FALSE;
            LOGGER.debug("Processing siblings");
            for (SortNode sibling : siblings) {
                LOGGER.debug("Check: {}", sibling);
                if (sibling.getSort().equals(s)) {
                    continue;
                }
                addTypePredicate(sibling.getSort());
                SMTFunction typefun =
                    typePredicates.get(getTypePredicateName(sibling.getSort().toString()));
                if (typefun == null) {
                    continue;
                }
                SMTTerm sibType = SMTTerm.call(typefun, var);
                sibFormulae = sibFormulae.or(sibType);
            }
            if (!s.isAbstract()) {
                if (isFinal(s)) {
                    SMTTerm exact = Objects.requireNonNull(eiCall, "exact instance call");
                    right = eqnull.or(exact.and(parentsFormulae.and(sibFormulae.not())));
                } else {
                    right = eqnull.or(parentsFormulae.and(sibFormulae.not()));
                }

            } else {
                SMTTerm exact = Objects.requireNonNull(eiCall, "exact instance call");
                right = eqnull.or(parentsFormulae.and(exact.not().and(sibFormulae.not())));
            }

        }
        SMTTerm forall = forallWithoutPatterns(var,
            left.implies(Objects.requireNonNull(right, "type assertion")));
        forall.setComment("Assertions for type " + s.name());
        typeAssertions.put(s.name().toString(), forall);
    }

    private boolean isFinal(Sort s) {
        KeYJavaType kjt = services.getJavaInfo().getKeYJavaType(s);
        return kjt != null && kjt.getJavaType() instanceof ClassDeclaration
                && ((ClassDeclaration) Objects.requireNonNull(kjt.getJavaType(), "java type"))
                        .isFinal();
    }

    private String varName(char c) {
        varNr++;
        return c + "_" + varNr;
    }

    /**
     * Generates an assertion which states that the function f is of type specified by the type
     * predicate tp.
     */
    private void addTypeAssertion(SMTFunction f, SMTFunction tp) {
        List<SMTTermVariable> vars = new LinkedList<>();
        List<SMTTerm> args = new LinkedList<>();
        for (SMTSort s : Objects.requireNonNull(f.getDomainSorts(), "domain sorts")) {
            SMTTermVariable v = new SMTTermVariable(varName('x'), s);
            vars.add(v);
            args.add(v);
        }
        SMTTerm fcall = SMTTerm.call(f, args);
        SMTTerm tpcall = SMTTerm.call(tp, fcall);
        SMTTerm asrt = forallWithoutPatterns(vars, tpcall);
        if (!functionTypeAssertions.contains(asrt)) {
            asrt.setComment("Assertion regarding the type of " + f.getId());
            functionTypeAssertions.add(asrt);
        }
    }

    /**
     * @return the type predicate corresponding to the given sort name
     */
    private @Nullable SMTFunction getTypePredicate(String sortName) {
        return typePredicates.get(getTypePredicateName(sortName));
    }

    public static String getTypePredicateName(String id) {
        return "typeof_" + id;
    }

    /**
     * @return true if s or a subtype of s appears in the proof obligation
     */
    private boolean appearsInPO(Sort s) {
        for (Sort poSort : javaSorts) {
            if (poSort.extendsTrans(s)) {
                return true;
            }
        }
        return false;
    }

    /**
     * Creates a type predicate for the sort s if acceptable.
     */
    private void addTypePredicate(Sort s) {
        if (!appearsInPO(s)) {
            return;
        }
        forceAddTypePredicate(s);
    }

    private void forceAddTypePredicate(Sort s) {
        Map<String, SMTSort> sorts = Objects.requireNonNull(this.sorts, "sorts");
        String id = s.name().toString();
        String name = getTypePredicateName(id);
        if (!typePredicates.containsKey(name)) {
            SMTSort imageSort = SMTSort.BOOL;
            SMTSort domainSort = Objects.requireNonNull(sorts.get(OBJECT_SORT), "OBJECT_SORT sort");
            List<SMTSort> domainSorts = new LinkedList<>();
            domainSorts.add(domainSort);
            SMTFunction fun = new SMTFunction(name, domainSorts, imageSort);
            if (s.equals(objectSort)) {
                fun = new SMTFunctionDef(fun,
                    new SMTTermVariable("o",
                        Objects.requireNonNull(sorts.get(OBJECT_SORT), "OBJECT_SORT sort")),
                    SMTTerm.TRUE);
            } else {
                extendedJavaSorts.add(s);
            }
            typePredicates.put(name, fun);
        }
    }

    /**
     * Creates an SMT constant with the specified id and sort.
     */
    private SMTFunction translateConstant(String id, Sort s) throws IllegalFormulaException {
        if (functions.containsKey(id)) {
            return functions.get(id);
        }
        SMTSort imageSort = translateSort(s);
        List<SMTSort> domainSorts = new LinkedList<>();
        SMTFunction fun = new SMTFunction(id, domainSorts, imageSort);
        functions.put(id, fun);
        SMTFunction tp = getTypePredicate(s.name().toString());
        if (tp != null) {
            addTypeAssertion(fun, tp);
        }
        types.putConstantType(Util.processName(id), imageSort);
        types.putOriginalConstantType(Util.processName(id), s);
        return fun;
    }

    /**
     * Translates a function call of function f with argument subs.
     */
    private SMTTerm translateCall(Function fun, ImmutableList<? extends Term> subs)
            throws IllegalFormulaException {
        Map<String, SMTSort> sorts = Objects.requireNonNull(this.sorts, "sorts");
        String name = fun.name().toString();
        // handle sort constants
        if (fun.sort().equals(fieldSort) && subs.isEmpty()) {
            name = JavaDLFieldNames.toJava(name);
            JavaInfo info = services.getJavaInfo();
            Sort sort = Objects.requireNonNull(
                Objects.requireNonNull(
                    Objects.requireNonNull(info.getAttribute(name), "attribute " + name)
                            .getKeYJavaType(),
                    "KJT of attribute " + name).getSort(),
                "sort of attribute " + name);
            fieldSorts.put(name, sort);
            types.putFieldType(Util.processName(name), translateSort(sort));
            types.putConstantType(Util.processName(name),
                Objects.requireNonNull(sorts.get(FIELD_SORT), "FIELD_SORT sort"));
        } else if (subs.isEmpty()) {
            types.putConstantType(Util.processName(name), translateSort(fun.sort()));
        }
        // handle select functions
        if (name.endsWith(SELECT)) {
            SMTSort target = translateSort(fun.sort());
            SMTTerm selectCall =
                call(Objects.requireNonNull(selectFunction, "selectFunction"), subs);
            SMTTerm result = castTermIfNecessary(selectCall, target);
            if (target.getId().equals(OBJECT_SORT) && !fun.sort().equals(objectSort)) {
                Sort castTarget = fun.sort();
                SMTFunction f = getCastFunction(castTarget);
                result = SMTTerm.call(f, result);
            }
            return result;
        }
        // handle seqGet functions
        if (name.endsWith(SEQ_GET)) {
            SMTSort target = translateSort(fun.sort());
            SMTTerm seqGetCall = call(
                Objects.requireNonNull(functions.get(SEQ_GET), SEQ_GET), subs);
            SMTTerm result = castTermIfNecessary(seqGetCall, target);
            if (target.getId().equals(OBJECT_SORT) && !fun.sort().equals(objectSort)) {
                Sort castTarget = fun.sort();
                SMTFunction f = getCastFunction(castTarget);
                result = SMTTerm.call(f, result);
            }
            return result;
        }
        SMTFunction function;
        if (functions.containsKey(name)) {
            function = functions.get(name);
        } else if (name.equals(WELL_FORMED_NAME)) {
            function = wellformedFunction;
        } else if (name.equals(ELEMENTOF)) {
            function = elementOfFunction;
        } else if (fun instanceof ParametricFunctionInstance pfi
                && pfi.getBase() == services.getJavaDLTheory().getExactInstanceofSymbol(services)) {
            Sort depSort = pfi.getArgs().head().sort();
            function = getExactInstanceFunction(depSort);
        } else if (fun instanceof ParametricFunctionInstance pfi
                && pfi.getBase() == services.getJavaDLTheory().getInstanceofSymbol(services)) {
            Sort sort = pfi.getArgs().head().sort();
            Sort depSort = sort;
            addTypePredicate(depSort);
            function = getTypePredicate(sort.name().toString());
        } else if (fun instanceof ParametricFunctionInstance pfi
                && pfi.getBase() == services.getJavaDLTheory().getCastSymbol(services)) {
            Sort sort = pfi.getArgs().head().sort();
            SMTSort target = translateSort(sort);
            if (target.getId().equals(OBJECT_SORT)) {
                function = getCastFunction(sort);
            } else {
                Sort s = subs.get(0).sort();
                SMTSort source = translateSort(s);
                // if already the correct type ignore the cast
                if (source.getId().equals(target.getId())) {
                    return translateTerm(subs.get(0));
                }
                function = getCastFunction(source, target);
            }
        } else if (name.endsWith("::" + PipelineConstants.IMPLICIT_OBJECT_INVARIANT)) { // is the
                                                                                        // static
            // invariant
            // supposed to
            // be here?
            if (functions.containsKey(CLASS_INVARIANT)) {
                function = functions.get(CLASS_INVARIANT);
            } else {
                function = createClassInvariantFunction();
            }
        } else {
            List<SMTSort> domainSorts = new LinkedList<>();
            for (int i = 0; i < fun.argSorts().size(); ++i) {
                Sort s = fun.argSort(i);
                domainSorts.add(translateSort(s));
            }
            SMTSort imageSort = translateSort(fun.sort());
            function = new SMTFunction(name, domainSorts, imageSort);
            functions.put(name, function);
            // add type assertion if necessary
            SMTFunction tp = getTypePredicate(fun.sort().name().toString());
            if (tp != null) {
                addTypeAssertion(function, tp);
            }
        }
        if (function == null) {
            LOGGER.error("Null function {}", name);
        }
        return call(Objects.requireNonNull(function, "function"), subs);
    }

    /**
     * Creates the class invariant function.
     */
    private SMTFunction createClassInvariantFunction() {
        Map<String, SMTSort> sorts = Objects.requireNonNull(this.sorts, "sorts");
        SMTFunction function;
        List<SMTSort> domain = new LinkedList<>();
        domain.add(Objects.requireNonNull(sorts.get(HEAP_SORT), "HEAP_SORT sort"));
        domain.add(Objects.requireNonNull(sorts.get(OBJECT_SORT), "OBJECT_SORT sort"));
        function = new SMTFunction(CLASS_INVARIANT, domain, SMTSort.BOOL);
        functions.put(CLASS_INVARIANT, function);
        return function;
    }

    /**
     * Creates a reference type cast function for the castTarget type.
     */
    private SMTFunction getCastFunction(Sort castTarget) throws IllegalFormulaException {
        Map<String, SMTSort> sorts = Objects.requireNonNull(this.sorts, "sorts");
        SMTSort sort = translateSort(castTarget);
        if (sort.getId().equals(OBJECT_SORT)) {
            SMTFunction f;
            String castFunctionName = getCastFunctionName(castTarget);
            if (functions.containsKey(castFunctionName)) {
                f = functions.get(castFunctionName);
            } else {
                List<SMTSort> domain = new LinkedList<>();
                domain.add(Objects.requireNonNull(sorts.get(OBJECT_SORT), "OBJECT_SORT sort"));
                SMTSort image = Objects.requireNonNull(sorts.get(OBJECT_SORT), "OBJECT_SORT sort");
                f = new SMTFunction(castFunctionName, domain, image);
                functions.put(castFunctionName, f);
                addCastFunctionAssertions(castTarget);
            }
            return f;
        } else {
            return getCastFunction(
                Objects.requireNonNull(sorts.get(OBJECT_SORT), "OBJECT_SORT sort"), sort);
        }
    }

    /**
     * Adds the necessary assertions for the cast function for the castTarget sort.
     */
    private void addCastFunctionAssertions(Sort castTarget) {
        Map<String, SMTSort> sorts = Objects.requireNonNull(this.sorts, "sorts");
        addTypePredicate(castTarget);
        SMTFunction f =
            Objects.requireNonNull(functions.get(getCastFunctionName(castTarget)), "cast function");
        SMTFunction t = getTypePredicate(castTarget.name().toString());
        if (t == null) {
            LOGGER.error("No tp for {}", castTarget.name());
        }
        SMTTermVariable o = new SMTTermVariable("o",
            Objects.requireNonNull(sorts.get(OBJECT_SORT), "OBJECT_SORT sort"));
        // cast(o)
        SMTTerm fo = SMTTerm.call(f, o);
        SMTTerm.call(Objects.requireNonNull(t, "type predicate of " + castTarget), fo);
        // typeof(o)
        SMTTerm to = SMTTerm.call(Objects.requireNonNull(t, "type predicate of " + castTarget), o);
        SMTTerm body = SMTTerm.ite(to, o, Objects.requireNonNull(nullConstant, "nullConstant"));
        SMTTerm assertion = fo.equal(body);
        assertion = forallWithoutPatterns(o, assertion);
        assertion.setComment("Assertion for " + castTarget + " cast function.");
        typeAssertions.put(Objects.requireNonNull(f.getId(), "cast function id"), assertion);
    }

    private String getCastFunctionName(Sort castTarget) {
        return "cast" + castTarget;
    }

    /**
     * Creates the exactInstance predicate for a sort s.
     */
    private SMTFunction getExactInstanceFunction(Sort s) throws IllegalFormulaException {
        SMTSort smtSort = translateSort(s);
        if (!smtSort.getId().equals(OBJECT_SORT)) {
            LOGGER.error("{} is not an object", s.name());
            return getIsFunction(smtSort);
        } else if (functions.containsKey(getExactInstanceName(s.name().toString()))) {
            return Objects.requireNonNull(
                functions.get(getExactInstanceName(s.name().toString())),
                "exact instance of " + s.name());
        } else {
            SMTFunction f = createExactInstanceDefinition(s);
            functions.put(getExactInstanceName(s.name().toString()), f);
            if (f instanceof SMTFunctionDef) {
                functionDefinitionOrder.add(getExactInstanceName(s.name().toString()));
            }
            return f;
        }
    }

    public static String getExactInstanceName(String sortName) {
        return "exactInstanceOf_" + sortName;
    }

    /**
     * @return true if s is an interface
     */
    private boolean isInterface(Sort s) {
        KeYJavaType kjt = services.getJavaInfo().getKeYJavaType(s);
        if (kjt == null) {
            return false;
        }
        return kjt.getJavaType() instanceof InterfaceDeclaration;
    }

    /**
     * Creates the exactInstance function assertion(definition for final classes) for sort s.
     */
    private SMTFunction createExactInstanceDefinition(Sort sort) {
        Map<String, SMTSort> sorts = Objects.requireNonNull(this.sorts, "sorts");
        String id = getExactInstanceName(sort.name().toString());
        SMTSort image = SMTSort.BOOL;
        SMTTermVariable o = new SMTTermVariable("o",
            Objects.requireNonNull(sorts.get(OBJECT_SORT), "OBJECT_SORT sort"));
        addTypePredicate(sort);
        SMTFunction typeofFun = getTypePredicate(sort.name().toString());
        SMTTerm typeof;
        if (typeofFun != null) {
            typeof = SMTTerm.call(typeofFun, o);
        } else {
            typeof = SMTTerm.TRUE;
        }
        SMTTerm children = o.equal(Objects.requireNonNull(nullConstant, "nullConstant"));
        for (SortNode node : thierarchy.getChildren(sort)) {
            Sort child = node.getSort();
            addTypePredicate(child);
            SMTFunction typeofChildFun = getTypePredicate(child.name().toString());
            if (typeofChildFun == null) {
                continue;
            }
            SMTTerm typeofChild = SMTTerm.call(typeofChildFun, o);
            children = children.or(typeofChild);
        }
        for (Sort s : thierarchy.getSortList()) {
            if (s.equals(sort) || sort.extendsTrans(s)) {
                continue;
            }
            if (isInterface(s)) {
                addTypePredicate(s);
                SMTFunction typeOfI = getTypePredicate(s.name().toString());
                if (typeOfI == null) {
                    continue;
                }
                SMTTerm call = SMTTerm.call(typeOfI, o);
                children = children.or(call);
            }
        }
        children = children.not();
        boolean finalClass = isFinal(sort);
        SMTTerm body = typeof.and(children);
        if (finalClass) {
            SMTFunctionDef def = new SMTFunctionDef(id, o, image, body);
            def.setComment("exactInstance function definition for " + sort.name());
            return def;
        } else {
            List<SMTSort> domain = new LinkedList<>();
            domain.add(Objects.requireNonNull(sorts.get(OBJECT_SORT), "OBJECT_SORT sort"));
            SMTFunction fun = new SMTFunction(id, domain, image);
            SMTTerm call = SMTTerm.call(fun, o);
            body = call.implies(body);
            body = body.forall(o);
            body.setComment("Assertion for exactInstance for sort: " + sort.name());
            typeAssertions.put(id, body);
            return fun;
        }
    }

    /**
     * Creates a function for checking if the given sort is the actual sort of an Any value.
     */
    private SMTFunction getIsFunction(SMTSort sort) {
        Map<String, SMTSort> sorts = Objects.requireNonNull(this.sorts, "sorts");
        String id = "is" + sort.getId();
        if (functions.containsKey(id)) {
            return functions.get(id);
        }
        List<SMTSort> domain = new LinkedList<>();
        domain.add(Objects.requireNonNull(sorts.get(ANY_SORT), "ANY_SORT sort"));
        SMTSort image = SMTSort.BOOL;
        SMTFunction isFunction = new SMTFunction(id, domain, image);
        SMTFunctionDef def;
        SMTTermVariable v = new SMTTermVariable("x",
            Objects.requireNonNull(sorts.get(ANY_SORT), "ANY_SORT sort"));
        List<SMTTermVariable> vars = new LinkedList<>();
        vars.add(v);
        long anySize = Objects.requireNonNull(sorts.get(ANY_SORT), "ANY_SORT sort").getBitSize();
        // special case for boolean
        if (sort.equals(SMTSort.BOOL)) {
            SMTTermNumber zero = new SMTTermNumber(0, anySize, sorts.get(BINT_SORT));
            SMTTermNumber one = new SMTTermNumber(1, anySize, sorts.get(BINT_SORT));
            // x = 1 or x = 0
            SMTTerm t = v.equal(one).or(v.equal(zero));
            def = new SMTFunctionDef(isFunction, vars, t);
            functions.put(id, def);
            functionDefinitionOrder.add(id);
            return def;
        }
        SMTTermNumber targetNumber =
            Objects.requireNonNull(sortNumbers, "sortNumbers").get(sort);
        long firstBit = anySize - 1;
        long lastBit = anySize - 3;
        String extractTypeID = "(_ extract " + firstBit + " " + lastBit + ")";
        List<SMTSort> extrIDDomain = new LinkedList<>();
        extrIDDomain.add(Objects.requireNonNull(sorts.get(ANY_SORT), "ANY_SORT sort"));
        SMTFunction extractId = new SMTFunction(extractTypeID, extrIDDomain, SMTSort.mkBV(3));
        SMTTerm extract = SMTTerm.call(extractId, v);
        SMTTerm isAssertion =
            extract.equal(Objects.requireNonNull(targetNumber, "number of " + sort));
        def = new SMTFunctionDef(isFunction, vars, isAssertion);
        functions.put(id, def);
        functionDefinitionOrder.add(id);
        return def;
    }

    /**
     * Creates a universally quantified term without patterns.
     * <p>
     * The static {@link SMTTerm#forall} is used instead of the instance method to avoid flattening
     * nested quantifiers.
     */
    @SuppressWarnings({ "NullAway", "argument.type.incompatible" })
    private static SMTTerm forallWithoutPatterns(SMTTermVariable bindVar, SMTTerm subForm) {
        return SMTTerm.forall(bindVar, subForm, null);
    }

    /**
     * Creates a universally quantified term without patterns.
     * <p>
     * The static {@link SMTTerm#forall} is used instead of the instance method to avoid flattening
     * nested quantifiers.
     */
    @SuppressWarnings({ "NullAway", "argument.type.incompatible" })
    private static SMTTerm forallWithoutPatterns(List<SMTTermVariable> bindVars,
            SMTTerm subForm) {
        return SMTTerm.forall(bindVars, subForm, null);
    }

    /**
     * Creates an existentially quantified term without patterns.
     * <p>
     * The static {@link SMTTerm#exists} is used instead of the instance method to avoid flattening
     * nested quantifiers.
     */
    @SuppressWarnings({ "NullAway", "argument.type.incompatible" })
    private static SMTTerm existsWithoutPatterns(List<SMTTermVariable> bindVars,
            SMTTerm subForm) {
        return SMTTerm.exists(bindVars, subForm, null);
    }

    /**
     * Returns the children of the given sort in the concrete type hierarchy.
     * <p>
     * The hierarchy treats a {@code null} sort as the root and returns an empty set in that case.
     */
    @SuppressWarnings({ "NullAway", "argument.type.incompatible" })
    private Set<SortNode> getChildrenOf(@Nullable Sort sort) {
        return concreteHierarchy.getChildren(sort);
    }

    /**
     * Creates an SMTTermCall using the given function and arguments.
     */
    private SMTTerm call(SMTFunction function, ImmutableList<? extends Term> subs)
            throws IllegalFormulaException {
        List<SMTTerm> subTerms = new LinkedList<>();
        int i = 0;
        for (Term t : subs) {
            SMTTerm sub = translateTerm(t);
            SMTSort target =
                Objects.requireNonNull(function.getDomainSorts(), "domain sorts").get(i);
            sub = castTermIfNecessary(sub, target);
            subTerms.add(sub);
            i++;
        }
        return SMTTerm.call(function, subTerms);
    }

    private boolean isTrueConstant(Operator o, Services s) {
        return o.equals(s.getTypeConverter().getBooleanLDT().getTrueConst());
    }

    private boolean isFalseConstant(Operator o, Services s) {
        return o.equals(s.getTypeConverter().getBooleanLDT().getFalseConst());
    }

    /**
     * Class for counting constants of different types appearing in the proof obligation.
     *
     * @author mihai
     */
    private class ConstantCounter {


        final Set<String> locsets;
        final Set<String> heaps;
        final Set<String> fields;

        public ConstantCounter() {
            locsets = new HashSet<>();
            heaps = new HashSet<>();
            fields = new HashSet<>();
        }

        public void countConstants(Term t) {


            if (t.arity() == 0) {
                Sort s = t.sort();
                String str = t.toString();
                if (s.equals(heapSort)) {
                    heaps.add(str);
                } else if (s.equals(locsetSort)) {
                    locsets.add(str);
                } else if (s.equals(fieldSort)) {
                    fields.add(str);
                }
            } else {
                for (Term sub : t.subs()) {
                    countConstants(sub);
                }
            }
        }

        /**
         * @return the locsets
         */
        public Set<String> getLocsets() {
            return locsets;
        }

        /**
         * @return the heaps
         */
        public Set<String> getHeaps() {
            return heaps;
        }

        /**
         * @return the fields
         */
        public Set<String> getFields() {
            return fields;
        }
    }
}
