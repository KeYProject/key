/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.runallproofs;


import java.io.IOException;
import java.util.Date;

import de.uka.ilkd.key.proof.runallproofs.proofcollection.ForkMode;
import de.uka.ilkd.key.proof.runallproofs.proofcollection.ProofCollection;
import de.uka.ilkd.key.proof.runallproofs.proofcollection.ProofCollectionSettings;

/**
 * This class configures the "runAllProofs" test runs.
 *
 * The ProofCollection objects are created and configured in the two methods
 * #automaticJavaDL() and #automaticInfFlow(). You can add new files
 * to existing groups to be run by CI or you can add new groups. Follow the
 * example set by the other test cases.
 *
 * @author Alexander Weigl
 * @version 1 (08.02.23)
 */
public class ProofCollections {

    public static final String ENV_KEY_RAP_FUN_KEEP = "KEY_RAP_FUN_KEEP";

    /**
     * A small curated set of representative proofs (heap, arithmetic, splitting, quantifier) for
     * running the RunAllProofs machinery under the <em>multi-core</em> prover. Uses
     * {@link ForkMode#NOFORK} so the proofs are proved in the test JVM, where the caller
     * ({@code RunSmallProofsMt*wTest}) has enabled the parallel prover via the system properties;
     * a forked run would not inherit those. Kept small so a 2- and 4-worker pass is affordable on
     * CI. Reload is enabled, so it also checks that MT-built proofs save and reload.
     *
     * @return the small multi-core proof collection
     * @throws IOException if the KeY settings cannot be read
     */
    public static ProofCollection smallMultiThreaded() throws IOException {
        var settings = new ProofCollectionSettings(new Date());
        settings.setBaseDirectory("../key.ui/examples/");
        settings.setStatisticsFile("build/reports/runallproofs/runStatisticsMt.csv");
        settings.setForkMode(ForkMode.NOFORK);
        settings.setReloadEnabled(true);
        settings.setTempDir("build/runallproofs_tmp");
        settings.setVerboseOutput(true);
        // Give the multi-core runs headroom over the standard 10000-step budget: the proof size
        // varies a few percent with the worker count (rule-app age is part of the strategy cost,
        // and generation timing differs across schedules), and median.key sits right at the
        // standard budget -- enough to close on one runner and be cut off on another.
        settings.setKeySettings(GenerateUnitTestsUtil.loadFromFile("automaticJAVADL.properties")
            + "\n[Strategy]MaximumNumberOfAutomaticApplications=20000");

        var c = new ProofCollection(settings);
        // Stratified by prover subsystem, so that a change to one of them has a good chance of
        // being exercised here. Rows are short-to-medium proofs from automaticJavaDL (known
        // provable); the comment gives nodes/branches from a single-core reference run. The
        // "branches" number is what matters for the multi-core prover: only proofs with many
        // simultaneously open goals let several workers interleave.
        var g = c.group("multithreaded_smoke");
        // first-order logic / quantifiers
        g.provable("standard_key/pred_log/tptp/SYN/SYN036p2.key"); // 1200n 72br
        g.provable("standard_key/pred_log/tptp/PUZ/PUZ001p1.key"); // 1922n 61br
        g.provable("standard_key/pred_log/steam1.key"); // 392n 32br
        g.provable("standard_key/prop_log/allClausesLength5.key"); // 645n 16br
        g.provable("standard_key/quantifiers/normalisation9.key"); // 45n 1br
        // integer arithmetic
        g.provable("standard_key/arith/median.key"); // 14942n 28br
        g.provable("standard_key/arith/overflow_hija.key"); // 2682n 5br
        g.provable("standard_key/arith/divisionAssoc.key"); // 816n 5br
        g.provable("standard_key/arith/check_jmod.key"); // 742n 8br
        g.provable("standard_key/inEqSimp/quadraticInEq.key"); // 1042n 33br
        // heap / select-store (fields, arrays)
        g.provable("heap/simple/select_store.key"); // 12n 1br
        g.provable("heap/simple/arrays.key"); // 150n 7br
        g.provable("standard_key/java_dl/arrayMax.key"); // 989n 19br
        g.provable("heap/simple/object_creation.key"); // 182n 5br
        g.provable("standard_key/java_dl/symmArray.key"); // 13517n 74br
        // loop invariants
        g.provable("heap/simple/loop1.key"); // 114n 3br
        g.provable("heap/simple/loop2.key"); // 509n 8br
        g.provable("heap/simple/selection_sort.key"); // 3330n 49br
        g.provable("standard_key/java_dl/reverseArray2.key"); // 1016n 16br
        g.provable("heap/saddleback_search/Saddleback_search.key"); // 31630n 143br
        // method / operation contracts (incl. dependency and model fields)
        g.provable("heap/simple/operation_contracts.key"); // 842n 22br
        g.provable("heap/simple/dependency_contracts.key"); // 1057n 43br
        g.provable("newBook/09.list_modelfield/ArrayList.remFirst.key"); // 2908n 42br
        g.provable("heap/list/ArrayList_get_dep.key"); // 516n 20br
        g.provable("heap/model_methods/CellTest_test.key"); // 690n 15br
        // sequences and strings
        g.provable("heap/simple/seq.key"); // 595n 6br
        g.provable("heap/list_seq/ArrayList.contains.key"); // 1458n 19br
        g.provable("standard_key/strings/stringCompileTimeConstant2.key"); // 922n 23br
        g.provable("standard_key/strings/concat2.key"); // 55n 1br
        g.provable("heap/comprehensions/sum1.key"); // 348n 6br
        // wide splitting (many open goals -> real worker interleaving)
        g.provable("performance-test/Dynamic(Dynamic__foo_08()).JML_operation_contract.0.key"); // 3327n;
                                                                                                // stale
                                                                                                // dependency-contract
                                                                                                // step
                                                                                                // reproducer
        g.provable("heap/list/ArrayList_add.key"); // 2844n 115br
        g.provable("standard_key/java_dl/strassen/strassen.key"); // 1797n 79br
        g.provable("standard_key/java_dl/switch/large_switch.key"); // 2607n 70br
        g.provable("heap/javacard/arrayFillNonAtomic.key"); // 2634n 54br
        g.provable("standard_key/java_dl/polishFlagSort.key"); // 2515n 47br
        g.provable("heap/list/ArrayList_concatenate.key"); // 12082n 224br
        // simplification / rewriting
        g.provable("standard_key/polySimp/simplify8.key"); // 755n 1br
        g.provable("standard_key/polySimp/simplify19.key"); // 3062n 1br
        g.provable("standard_key/inEqSimp/division.key"); // 2205n 23br
        g.provable("standard_key/inEqSimp/simplify5.key"); // 1459n 15br
        return c;
    }

    /**
     * The widest-splitting rows of {@link #smallMultiThreaded()}: proofs with many goals open at
     * the same time, where the goal scheduling of the multi-core prover actually interleaves.
     * Used by the 4-worker CI test, which stays small because CI runners only have few cores.
     * Every row is listed three times: races are timing-dependent, so each extra run is another
     * chance to hit one.
     *
     * @return the splitting-heavy multi-core proof collection
     * @throws IOException if the KeY settings cannot be read
     */
    public static ProofCollection smallMultiThreadedSplitting() throws IOException {
        var settings = new ProofCollectionSettings(new Date());
        settings.setBaseDirectory("../key.ui/examples/");
        settings.setStatisticsFile("build/reports/runallproofs/runStatisticsMt4w.csv");
        settings.setForkMode(ForkMode.NOFORK);
        settings.setReloadEnabled(true);
        settings.setTempDir("build/runallproofs_tmp");
        settings.setVerboseOutput(true);
        settings.setKeySettings(GenerateUnitTestsUtil.loadFromFile("automaticJAVADL.properties")
            + "\n[Strategy]MaximumNumberOfAutomaticApplications=20000");

        var c = new ProofCollection(settings);
        var g = c.group("multithreaded_splitting");
        final String[] rows = {
            // reproducer for the stale dependency-contract step (UseDependencyContractApp):
            // flaked ~2/12 at 4 workers before the graceful-skip fix
            "performance-test/Dynamic(Dynamic__foo_08()).JML_operation_contract.0.key",
            "heap/list/ArrayList_add.key", // 115br
            "standard_key/java_dl/strassen/strassen.key", // 79br
            "standard_key/pred_log/tptp/SYN/SYN036p2.key", // 72br
            "standard_key/java_dl/switch/large_switch.key", // 70br
            "standard_key/pred_log/tptp/PUZ/PUZ001p1.key", // 61br
            "heap/javacard/arrayFillNonAtomic.key", // 54br
            "heap/simple/selection_sort.key", // 49br
            "standard_key/java_dl/polishFlagSort.key", // 47br
            "heap/simple/dependency_contracts.key", // 43br
            "newBook/09.list_modelfield/ArrayList.remFirst.key", // 42br
            "standard_key/inEqSimp/quadraticInEq.key", // 33br
            "standard_key/pred_log/steam1.key", // 32br
        };
        for (int repetition = 0; repetition < 3; repetition++) {
            for (String row : rows) {
                g.provable(row);
            }
        }
        return c;
    }

    public static ProofCollection automaticJavaDL() throws IOException {
        var settings = new ProofCollectionSettings(new Date());
        /*
         * Defines a base directory.
         * All paths in this file are treated relative to base directory (except path for base
         * directory itself).
         */
        settings.setBaseDirectory("../key.ui/examples/");

        /*
         * Defines a statistics file.
         * Path is relative to base directory.
         */
        settings.setStatisticsFile("build/reports/runallproofs/runStatistics.csv");

        /*
         * Fork mode setting, can be declared to create subprocesses while running tests declared in
         * this file.
         * Possible modes: noFork-all files are proven within a single process
         * pervar g = c.group("- one subprocess is created for each group
         * perFile-one subprocess is created for each file
         */
        settings.setForkMode(ForkMode.NOFORK);

        /*
         * Enable or disable proof reloading.
         * If enabled, closed proofs will be saved and reloaded after prover is finished.
         */
        settings.setReloadEnabled(true);

        /*
         * Temporary directory, which is used for inter process communication when using forked
         * mode.
         * The given path is relative to baseDirectory.
         */
        settings.setTempDir("build/runallproofs_tmp");

        /*
         * If the fork mode is not set to noFork, the launched subprocesses are terminated as
         * soon as the timeout specified here has elapsed. No timeout occurs if not specified.
         *
         * Timeout per subprocess in seconds
         */
        settings.setForkTimeout(2000);

        /*
         * If the fork mode is not set to noFork, the launched subprocesses
         * get the specified amount of heap memory.
         *
         * Heap memory for subprocesses (like 500m or 3G)
         */
        settings.setForkMemory("3g");


        /*
         * To run the forked JVM in debug mode, set the TCP port to listen to here.
         * You can prefix the port with "wait:" to make the JVM suspend till the
         * process has connected.
         *
         * Examples: forkDebugPort = "8000"
         * forkDebugPort = "wait:1234"
         */
        // forkDebugPort = "wait:1234"

        /*
         * By default, runAllProofs does not print a lot of information.
         * Set this to true to get more output.
         */
        settings.setVerboseOutput(true);
        // verboseOutput = true

        /*
         * By default, runAllProofs runs all groups in this file.
         * By naming a comma separated list of groups here, the
         * test can be restricted to these groups (for debugging).
         */
        // runOnlyOn = group1, group2 (the space after each comma is mandatory)
        // settings.setRunOnlyOn("example-algos");

        settings.setKeySettings(GenerateUnitTestsUtil.loadFromFile("automaticJAVADL.properties"));

        var c = new ProofCollection(settings);

        // Examples used in the new book
        var newBook = c.group("newBook");
        newBook.provable("newBook/09.list_modelfield/ArrayList.add.key");
        newBook.provable("newBook/09.list_modelfield/ArrayList.remFirst.key");
        newBook.provable("newBook/09.list_modelfield/ArrayList.empty.key");
        newBook.provable("newBook/09.list_modelfield/ArrayList.size.key");
        newBook.provable("newBook/09.list_modelfield/ArrayList.get.key");

        var oldBook = c.group("oldBook");
        oldBook.provable("standard_key/BookExamples/02FirstOrderLogic/Ex2.58.key");
        oldBook.provable("standard_key/BookExamples/03DynamicLogic/Sect3.3.1.key");;

        // Real literals
        var reals = c.group("reals");
        reals.provable("standard_key/reals/realLiterals.key");

        // Comprehension Tests
        var comprehensions = c.group("comprehensions");
        comprehensions.provable("heap/comprehensions/general_sum.key");
        comprehensions.provable("heap/comprehensions/sum0.key");
        comprehensions.provable("heap/comprehensions/sum1.key");
        comprehensions.provable("heap/comprehensions/sum2.key");
        comprehensions.provable("heap/comprehensions/sum3.key");
        comprehensions.provable("heap/comprehensions/segsum.key");
        comprehensions.provable("heap/comprehensions/bsum_negative.key");
        comprehensions.provable("heap/comprehensions/bsum_neg2.key");
        comprehensions.provable("heap/comprehensions/bsumSplit.key");
        comprehensions.provable("heap/comprehensions/bprodSplit.key");
        comprehensions.notprovable("heap/comprehensions/bsumSplitInvalid.key");


        // Performance tests
        var performance = c.group("performance");
        performance.provable(
            "performance-test/Disjoint(Disjoint__disjoint_08()).JML_operation_contract.0.key");
        performance.provable(
            "performance-test/Disjoint(Disjoint__disjoint2_08()).JML_operation_contract.0.key");
        performance.provable(
            "performance-test/AccessChain1(AccessChain1__foo_08()).JML_operation_contract.0.key");
        performance.provable(
            "performance-test/AccessChain4(AccessChain4__foo_08()).JML_operation_contract.0.key");
        performance.provable(
            "performance-test/Disjoint(Disjoint__xZero_08()).JML_operation_contract.0.key");
        performance.provable(
            "performance-test/Dynamic(Dynamic__foo_08()).JML_operation_contract.0.key");
        performance.provable(
            "performance-test/DynamicGhost(DynamicGhost__dynamicGhost_08()).JML_normal_behavior_operation_contract.0.key");
        performance.provable(
            "performance-test/GhostFrame(GhostFrame__foo_08()).JML_operation_contract.0.key");
        performance.provable(
            "performance-test/Modelfield(Modelfield__foo_08()).JML_operation_contract.0.key");
        performance.provable("performance-test/updateSimplification/heap_array_25.key");
        performance.provable("performance-test/updateSimplification/heap_array_50.key");
        performance.provable("performance-test/updateSimplification/heap_array_100.key");
        performance.provable("performance-test/updateSimplification/heap_array_200.key");
        performance.provable("performance-test/updateSimplification/heap_array_400.key");

        // Test performance of PO construction
        var performancePOConstruction = c.group("performancePOConstruction");
        performancePOConstruction.provable(
            "performance-test/Test(Test__a0(int)).JML_normal_behavior_operation_contract.0.key");
        performancePOConstruction.provable(
            "performance-test/Test(Test__a1(int)).JML_normal_behavior_operation_contract.0.key");
        performancePOConstruction.provable(
            "performance-test/Test(Test__f1(int)).JML_normal_behavior_operation_contract.0.key");

        // Symbolic-execution performance: straight-line code and (unrolled) bounded loops execute
        // a long program with many parallel updates, which stresses the update-simplification
        // machinery (\dropEffectlessElementaries). These close quickly with the targeted update
        // simplification but degrade quadratically without it; straightline_10000 in particular is
        // a regression canary -- fast as is, but it explodes if the quadratic behaviour returns.
        var updateSimplificationPerformance = c.group("updateSimplificationPerformance");
        updateSimplificationPerformance
                .provable("performance-test/updateSimplification/straightline_1000.key");
        updateSimplificationPerformance
                .provable("performance-test/updateSimplification/straightline_4000.key");
        updateSimplificationPerformance
                .provable("performance-test/updateSimplification/straightline_8000.key");
        // switched off due to memory problems in the CI
        // updateSimplificationPerformance
        // .provable("performance-test/updateSimplification/straightline_10000.key");
        updateSimplificationPerformance
                .provable("performance-test/updateSimplification/loop_2000.key");
        // switched off due to memory problems in the CI
        // updateSimplificationPerformance
        // .provable("performance-test/updateSimplification/loop_5000.key");


        // Tests for rule application restrictions
        var g = c.group("applicationRestrictions");
        g.provable("heap/polarity_tests/wellformed1.key");
        g.notprovable("heap/polarity_tests/wellformed2.key");
        g.provable("heap/polarity_tests/wellformed3.key");
        g.notprovable("heap/polarity_tests/wellformed4.key");
        g.provable("heap/polarity_tests/wellformed5.key");
        g.notprovable("heap/polarity_tests/wellformed6.key");
        g.provable("heap/polarity_tests/wellformed7.key");
        g.notprovable("heap/polarity_tests/wellformed8.key");
        g.provable("heap/polarity_tests/wellformed9.key");
        g.notprovable("heap/polarity_tests/wellformed10.key");
        g.notprovable("heap/polarity_tests/wellformed11.key");


        // Tests for block & loop contracts:
        g = c.group("blockContracts");
        g.provable("heap/block_contracts/Simple__add.key");
        g.provable("heap/block_contracts/Simple__addAbsoluteValues.key");
        g.provable("heap/block_contracts/Simple__addWithJump.key");
        g.provable("heap/block_contracts/Simple__addWithTwoBlockContracts.key");
        g.provable("heap/block_contracts/Simple__generateByteArray.key");
        g.provable("heap/block_contracts/Simple__getLength.key");
        g.provable("heap/block_contracts/Simple__square.key");
        g.provable("heap/block_contracts/Simple__unnecessaryBlockContract.key");
        g.provable("heap/block_contracts/Simple__unnecessaryLoopInvariant.key");
        // the following test has a reload problem probably caused by the one -step-simplifier
        // provable: ./heap/block_contracts/GreatestCommonDivisor.key");
        g.provable("standard_key/java_dl/jml-assert/assert.key");
        g.provable("standard_key/java_dl/jml-assert/assert_assume_order.key");
        g.provable("heap/block_loop_contracts/SimpleVariants/sum_onBlock_external.key");
        g.provable("heap/block_loop_contracts/SimpleVariants/sum_onBlock_internal.key");
        g.provable("heap/block_loop_contracts/SimpleVariants/sum_onBlock_loop.key");
        g.provable("heap/block_loop_contracts/SimpleVariants/sum_onLoop_external.key");
        g.provable("heap/block_loop_contracts/SimpleVariants/sum_onLoop_internal.key");
        g.provable("heap/block_loop_contracts/SimpleVariants/sum_onLoop_loop.key");
        g.provable("heap/block_loop_contracts/Free/blockContracts0.key");
        g.provable("heap/block_loop_contracts/Free/blockContracts1.key");
        g.notprovable("heap/block_loop_contracts/Finally/block_finally.key");
        g.notprovable("heap/block_loop_contracts/Finally/loop_finally.key");


        g = c.group("jmlAsserts");
        g.provable("standard_key/java_dl/jml-assert/assert.key");
        g.provable("heap/block_loop_contracts/Free/assertions0.key");
        g.provable("heap/block_loop_contracts/Free/assertions1.key");
        // issue 1669
        g.provable("standard_key/java_dl/jml-assert/recursion-assert.key");
        g.provable("standard_key/java_dl/jml-assert/recursion-assume.key");
        g.provable("standard_key/java_dl/jml-assert/quantor-assert.key");
        g.provable("standard_key/java_dl/jml-assert/quantor-assume.key");
        // issue 1698
        g.provable("standard_key/java_dl/jml-assert/model-methods-static-static.key");
        g.provable("standard_key/java_dl/jml-assert/model-methods-instance-static.key");
        g.provable(
            "standard_key/java_dl/jml-assert/model-methods-instance-instance.key");
        g.provable("standard_key/java_dl/jml-assert/model-methods-static-instance.key");
        // \old()
        g.provable("standard_key/java_dl/jml-assert/assert-old/inc-field.key");
        g.provable("standard_key/java_dl/jml-assert/assert-old/inc-parameter.key");
        g.provable("standard_key/java_dl/jml-assert/assert-old/inc-parameter-field.key");
        g.provable("standard_key/java_dl/jml-assert/assert-old/inc-ghost-field.key");


        // Tests for Java Card (should also include the API, pending fix to bug //1475)
        g = c.group("javaCard");
        g.provable("heap/javacard/updateBalance0.key");
        g.provable("heap/javacard/updateBalance1.key");
        g.provable("heap/javacard/setArray1.key");
        g.provable("heap/javacard/setArray2.key");
        // For this only "half" of the proof is done(see bug //1475), but it makes sure that the PO
        // with two subproofs is
        g.provable("heap/javacard/arrayFillNonAtomic.key");


        g = c.group("other");
        // Other tests:
        g.provable("heap/coincidence_count/project.key");
        g.provable("heap/verifyThis11_1_Maximum/project.key");
        g.provable("heap/fm12_01_LRS/lcp.key");
        g.provable("heap/SemanticSlicing/project.key");
        g.provable("heap/verifyThis26_01_hIndex/compute.key");
        g.provable("heap/verifyThis26_01_hIndex/compute_opt.key");
        g.provable("heap/verifyThis26_01_hIndex/lemma1.key");
        g.provable("heap/verifyThis26_01_hIndex/update.key");

        g = c.group("funOfIF");
        g.provable("heap/information_flow/ArrayList_contains.key");
        g.provable("heap/information_flow/ArrayList_get.key");
        g.provable("heap/information_flow/ArrayList_size.key");
        g.provable("heap/information_flow/UpdateAbstraction_ex7_3_secure.key");
        g.provable("heap/information_flow/UpdateAbstraction_ex7_4_secure.key");
        g.provable("heap/information_flow/UpdateAbstraction_ex7_5_secure.key");
        g.provable("heap/information_flow/UpdateAbstraction_ex7_6_secure.key");
        g.provable("heap/information_flow/UpdateAbstraction_ex9_secure.key");

        g = c.group("list");
        g.provable("heap/list/ArrayList_add.key");
        g.provable("heap/list/ArrayList_ArrayList.key");
        g.provable("heap/list/ArrayList_concatenate.key");
        g.provable("heap/list/ArrayList_contains_dep.key");
        g.provable("heap/list/ArrayList_enlarge.key");
        g.provable("heap/list/ArrayList_footprint.key");
        g.provable("heap/list/ArrayList_get_dep.key");
        g.provable("heap/list/ArrayList_get_exceptional.key");
        g.provable("heap/list/ArrayList_get_normal.key");
        g.provable("heap/list/ArrayList_inv.key");
        g.provable("heap/list/ArrayList_iterator.key");
        g.provable("heap/list/ArrayList_size_dep.key");
        g.provable("heap/list/ArrayList_size.key");
        g.provable("heap/list/ArrayList.ArrayListIterator_ArrayListIterator.key");
        g.provable("heap/list/ArrayList.ArrayListIterator_hasNext_dep.key");
        g.provable("heap/list/ArrayList.ArrayListIterator_hasNext.key");
        g.provable("heap/list/ArrayList.ArrayListIterator_inv.key");
        g.provable("heap/list/ArrayList.ArrayListIterator_list.key");
        g.provable("heap/list/ArrayList.ArrayListIterator_next_exceptional.key");
        g.provable("heap/list/ArrayList.ArrayListIterator_next_normal.key");
        g.provable("heap/list/ArrayList.ArrayListIterator_pos.key");
        g.provable("heap/list/Client_m.key");
        g.provable("heap/list/Client_n.key");
        g.provable("heap/list/LinkedList_get_exceptional.key");
        g.provable("heap/list/LinkedList_get_normal.key");
        g.provable("heap/list/LinkedList_LinkedList.key");
        g.provable("heap/list/LinkedList_size_dep.key");
        g.provable("heap/list/LinkedList_size.key");
        g.provable("heap/list/MySet_footprint.key");
        g.provable("heap/list/MySet_MySet.key");


        g = c.group("list_ghost");
        g.provable("heap/list_ghost/ArrayList_add.key");
        g.provable("heap/list_ghost/ArrayList_ArrayList.key");
        g.provable("heap/list_ghost/ArrayList_enlarge.key");
        g.provable("heap/list_ghost/ArrayList_get_dep.key");
        g.provable("heap/list_ghost/ArrayList_get_exceptional.key");
        g.provable("heap/list_ghost/ArrayList_get_normal.key");
        g.provable("heap/list_ghost/ArrayList_inv.key");
        g.provable("heap/list_ghost/ArrayList_size_dep.key");
        g.provable("heap/list_ghost/ArrayList_size.key");


        g = c.group("list_recursive");
        g.provable(
            "heap/list_recursiveSpec/ListOperationsNonNull_getNextNN_normal_behavior.key");
        g.provable(
            "heap/list_recursiveSpec/ListOperationsNonNull_setValueAt_normal_behavior.key");
        // Note:
        // This proof was automatic in earlier versions of KeY but the automatic inductions do not
        // work with model methods
        // g.provable("heap/list_recursiveSpec/ListOperationsNonNull_remove_normal_behavior.key");


        g = c.group("list_seq");
        g.provable("heap/list_seq/SimplifiedLinkedList.remove.key");
        g.provable("heap/list_seq/ArrayList.ArrayList.key");
        g.provable("heap/list_seq/ArrayList.add.key");
        g.provable("heap/list_seq/ArrayList.contains.key");
        g.provable("heap/list_seq/ArrayList.enlarge.key");
        g.provable("heap/list_seq/ArrayList.get.key");
        g.provable("heap/list_seq/ArrayList.set.key");
        g.provable("heap/list_seq/ArrayList.newArray.key");
        g.provable("heap/list_seq/ArrayList.remove.0.key");
        g.provable("heap/list_seq/ArrayList.remove.1.key");
        g.provable("heap/list_seq/LinkedList.set.key");


        g = c.group("observer");
        g.provable("heap/observer/ExampleObserver_ExampleObserver.key");
        g.provable("heap/observer/ExampleObserver_inv.key");
        g.provable("heap/observer/ExampleObserver_subject.key");
        g.provable("heap/observer/ExampleObserver_update.key");
        g.provable("heap/observer/ExampleObserver_upToDate.key");
        g.provable("heap/observer/ExampleObserver_value.key");
        g.provable("heap/observer/ExampleSubject_addObserver.key");
        g.provable("heap/observer/ExampleSubject_change.key");
        g.provable("heap/observer/ExampleSubject_ExampleSubject.key");
        g.provable("heap/observer/ExampleSubject_footprint.key");
        g.provable("heap/observer/ExampleSubject_inv.key");
        g.provable("heap/observer/ExampleSubject_notifyObservers.key");
        g.provable("heap/observer/ExampleSubject_value_dep.key");
        g.provable("heap/observer/ExampleSubject_value.key");


        g = c.group("example-algos");
        g.provable("heap/removeDups/arrayPart.key");
        g.provable("heap/removeDups/contains.key");
        g.provable("heap/removeDups/removeDup.key");
        g.provable("heap/saddleback_search/Saddleback_search.key");
        // DONE: Make BoyerMoore run automatically, not only loading proofs. Need proofs scripts for
        // that. YESSS, it runs with scripts now ...
        g.provable("heap/BoyerMoore/BM.bm.key");
        g.provable("heap/BoyerMoore/BM.count.accessible.key");
        g.provable("heap/BoyerMoore/BM.count.key");
        g.provable("heap/BoyerMoore/BM.monoLemma.key");
        g.provable("heap/Adjacency/project.key");
        g.provable("heap/Adjacency/distinct.key");

        g = c.group("quicksort");
        g.setDirectory("heap/quicksort");
        g.provable("toplevel.key");
        g.provable("sort.key");
        g.provable("sort-jmlscript.key");
        g.provable("split-jmlscript.key");
        g.provable("split.key");

        /*
         * These are simpler regression tests that show a certain feature works
         * fine.
         */
        g = c.group("simpleTests");
        g.provable("heap/simple/anonymise_datagroup.key");
        g.provable("heap/simple/array_creation.key");
        g.provable("heap/simple/arrays_with_disjoint_sorts.key");
        g.provable("heap/simple/arrays.key");
        g.provable("heap/simple/attributes.key");
        g.provable("heap/simple/constructor_contracts.key");
        g.provable("heap/simple/dependencies.key");
        g.provable("heap/simple/dependency_contracts.key");
        g.provable("heap/simple/invariant_preservation.key");
        g.provable("heap/simple/locsets.key");
        g.provable("heap/simple/loop1.key");
        g.provable("heap/simple/loop2.key");
        g.provable("heap/simple/modifiable_datagroup.key");
        g.provable("heap/simple/modifiable.key");
        g.provable("heap/simple/object_creation.key");
        g.provable("heap/simple/operation_contracts.key");
        g.provable("heap/simple/select_store.key");
        g.provable("heap/simple/selection_sort.key");
        g.provable("heap/simple/seq.key");
        g.provable("heap/simple/oldForParams.key");
        g.provable("heap/simple/parse_lmtd.key");
        g.provable("heap/strictly_pure/strictlyPureMethod.key");
        g.provable("heap/strictly_pure/useStrictlyPureMethod.key");
        g.provable("heap/Wellfounded/ackermann.key");
        g.provable("standard_key/unicode_test.key");
        g.provable("heap/strictlyModular/mayExpand.key");
        g.notprovable("heap/strictlyModular/modularOnly.key");
        g.notprovable("standard_key/GhostSetInLoop/set_ghost.key");


        g = c.group("SmansEtAl");
        g.provable("heap/SmansEtAl/ArrayList_add.key");
        g.provable("heap/SmansEtAl/ArrayList_ArrayList.key");
        g.provable("heap/SmansEtAl/ArrayList_footprint.key");
        g.provable("heap/SmansEtAl/ArrayList_get_dep.key");
        g.provable("heap/SmansEtAl/ArrayList_get.key");
        g.provable("heap/SmansEtAl/ArrayList_inv.key");
        g.provable("heap/SmansEtAl/ArrayList_size_dep.key");
        g.provable("heap/SmansEtAl/ArrayList_size.key");
        g.provable("heap/SmansEtAl/Cell_Cell.key");
        g.provable("heap/SmansEtAl/Cell_footprint.key");
        g.provable("heap/SmansEtAl/Cell_getX_dep.key");
        g.provable("heap/SmansEtAl/Cell_getX.key");
        g.provable("heap/SmansEtAl/Cell_inv.key");
        g.provable("heap/SmansEtAl/Cell_setX.key");
        g.provable("heap/SmansEtAl/CellClient_m.key");
        g.provable("heap/SmansEtAl/Iterator_footprint.key");
        g.provable("heap/SmansEtAl/Iterator_hasNext_dep.key");
        g.provable("heap/SmansEtAl/Iterator_hasNext.key");
        g.provable("heap/SmansEtAl/Iterator_inv.key");
        g.provable("heap/SmansEtAl/Iterator_Iterator.key");
        g.provable("heap/SmansEtAl/Iterator_list_dep.key");
        g.provable("heap/SmansEtAl/Iterator_list.key");
        g.provable("heap/SmansEtAl/Iterator_next.key");
        g.provable("heap/SmansEtAl/Stack_footprint.key");
        g.provable("heap/SmansEtAl/Stack_inv.key");
        g.provable("heap/SmansEtAl/Stack_push.key");
        g.provable("heap/SmansEtAl/Stack_size.key");
        g.provable("heap/SmansEtAl/Stack_Stack.key");
        g.provable("heap/SmansEtAl/Stack_switchContents.key");


        g = c.group("VACID0");
        g.provable("heap/vacid0_01_SparseArray/Harness_sparseArrayTestHarness1.key");
        g.provable("heap/vacid0_01_SparseArray/Harness_sparseArrayTestHarness2.key");
        g.provable("heap/vacid0_01_SparseArray/MemoryAllocator_alloc_unsigned.key");
        g.provable("heap/vacid0_01_SparseArray/MemoryAllocator_alloc.key");
        g.provable("heap/vacid0_01_SparseArray/SparseArray_get_dep.key");
        g.provable("heap/vacid0_01_SparseArray/SparseArray_get.key");
        g.provable("heap/vacid0_01_SparseArray/SparseArray_inv.key");
        g.provable("heap/vacid0_01_SparseArray/SparseArray_SparseArray.key");


        g = c.group("VSTTE10");
        g.provable("heap/vstte10_01_SumAndMax/SumAndMax_sumAndMax.key");
        g.provable("heap/vstte10_03_LinkedList/Node_cons.key");
        g.provable("heap/vstte10_03_LinkedList/Node_inv.key");
        g.provable("heap/vstte10_03_LinkedList/Node_search.key");
        g.provable("heap/vstte10_04_Queens/Queens_isConsistent.key");
        g.provable("heap/vstte10_04_Queens/Queens_nQueens.key");
        g.provable("heap/vstte10_05_Queue/AmortizedQueue_AmortizedQueue.key");
        g.provable("heap/vstte10_05_Queue/AmortizedQueue_front.key");
        g.provable("heap/vstte10_05_Queue/LinkedList_concat.key");
        g.provable("heap/vstte10_05_Queue/LinkedList_cons.key");
        g.provable("heap/vstte10_05_Queue/LinkedList_head.key");
        g.provable("heap/vstte10_05_Queue/LinkedList_inv.key");
        g.provable("heap/vstte10_05_Queue/LinkedList_length.key");
        g.provable("heap/vstte10_05_Queue/LinkedList_LinkedList1.key");
        g.provable("heap/vstte10_05_Queue/LinkedList_LinkedList2.key");
        g.provable("heap/vstte10_05_Queue/LinkedList_LinkedList3.key");
        g.provable("heap/vstte10_05_Queue/LinkedList_reverse.key");
        g.provable("heap/vstte10_05_Queue/LinkedList_tail.key");

        g = c.group("VSTTE12");
        g.provable("heap/vstte12_01_Swap/TwoWaySwap_set.key");
        g.provable("heap/vstte12_01_Swap/TwoWaySwap_swap.key");
        g.provable("heap/vstte12_01_Swap/TwoWaySwap_twoWaySort.key");

        g = c.group("FM2024Tutorial");
        g.provable("heap/FM2024Tutorial/BinarySearch/BinSearch_binSearchR.key");
        g.provable("heap/FM2024Tutorial/BinarySearch/BinSearch_binSearch_normal.key");
        g.provable("heap/FM2024Tutorial/BinarySearch/BinSearch_binSearch_exc.key");
        g.provable("heap/FM2024Tutorial/ArrayList/ArrayList_ArrayList.key");
        g.provable("heap/FM2024Tutorial/ArrayList/ArrayList_find.key");
        g.loadable("heap/FM2024Tutorial/ArrayList/ArrayList_add.proof");
        g.provable("heap/FM2024Tutorial/ArrayList/ArrayList_size.key");
        g.provable("heap/FM2024Tutorial/ArrayList/ArrayList_size_acc.key");
        g.provable("heap/FM2024Tutorial/ArrayList/ArrayList_get_normal.key");
        g.provable("heap/FM2024Tutorial/ArrayList/ArrayList_get_acc.key");
        g.provable("heap/FM2024Tutorial/ArrayList/ArrayList_inv_acc.key");
        g.provable("heap/FM2024Tutorial/ArrayList/ArrayList_swap.key");
        g.provable("heap/FM2024Tutorial/ArrayList/ArrayList_sort.key");
        g.provable("heap/FM2024Tutorial/ArrayList/ArrayList_binSearch.key");
        g.provable("heap/FM2024Tutorial/ArrayList/LinkedList_add.key");
        g.provable("heap/FM2024Tutorial/ArrayList/LinkedList_find.key");
        g.provable("heap/FM2024Tutorial/ArrayList/LinkedList_get.key");
        g.loadable("heap/FM2024Tutorial/ArrayList/LinkedList_get_acc.proof");
        g.loadable("heap/FM2024Tutorial/ArrayList/LinkedList_inv_acc.proof");
        g.provable("heap/FM2024Tutorial/ArrayList/LinkedList_LinkedList.key");
        g.loadable("heap/FM2024Tutorial/ArrayList/LinkedList_newNode.proof");
        g.provable("heap/FM2024Tutorial/ArrayList/LinkedList_size.key");
        g.loadable("heap/FM2024Tutorial/ArrayList/LinkedList_size_acc.proof");

        g = c.group("WeideEtAl");
        g.provable("heap/WeideEtAl_01_AddAndMultiply/AddAndMultiply_add.key");
        g.provable("heap/WeideEtAl_01_AddAndMultiply/AddAndMultiply_mul.key");
        g.provable("heap/WeideEtAl_02_BinarySearch/BinarySearch_search.key");


        // this file contains Unicode symbols for logic operators
        g = c.group("arithmetic");
        g.provable("standard_key/arith/binomial1.key");
        g.provable("standard_key/arith/binomial2.key");
        g.provable("standard_key/arith/check_jdiv.key");
        g.provable("standard_key/arith/check_jdiv_concrete.key");
        g.provable("standard_key/arith/check_jdiv_instantiated.key");
        g.provable("standard_key/arith/check_jmod.key");
        g.provable("standard_key/arith/complexExpressions.key");
        g.provable("standard_key/arith/compound_unaryMinus.key");
        g.provable("standard_key/arith/computation.key");
        g.provable("standard_key/arith/cubicSum.key");
        g.provable("standard_key/arith/divByZero.key");
        g.provable("standard_key/arith/divisionAssoc.key");
        g.provable("standard_key/arith/divisionBy2.key");
        g.provable("standard_key/arith/euclidean/gcdHelp-post.key");
        g.provable("standard_key/arith/gemplusDecimal/add.key");
        g.provable("standard_key/arith/jdivevenodd.key");
        g.provable("standard_key/arith/median.key");
        g.provable("standard_key/arith/mod1.key");
        g.provable("standard_key/arith/mod2.key");
        g.provable("standard_key/arith/mod7.key");
        g.provable("standard_key/arith/overflow_hija.key");
        g.provable("standard_key/arith/poly_division0.key");
        g.provable("standard_key/arith/poly_division1.key");
        g.provable("standard_key/inEqSimp/division.key");
        g.provable("standard_key/inEqSimp/inequations0.key");
        g.provable("standard_key/inEqSimp/inequations1.key");
        g.provable("standard_key/inEqSimp/inequations2.key");
        g.provable("standard_key/inEqSimp/linApprox.key");
        g.provable("standard_key/inEqSimp/nonLinInEqExample0.key");
        g.provable("standard_key/inEqSimp/nonLinInEqExample2.key");
        g.provable("standard_key/inEqSimp/nonLinInEqExample3.key");
        g.provable("standard_key/inEqSimp/nonLinInEqExample4.key");
        g.provable("standard_key/inEqSimp/quadraticInEq.key");
        g.provable("standard_key/inEqSimp/quadraticInEq10.key");
        g.provable("standard_key/inEqSimp/quadraticInEq13.key");
        g.provable("standard_key/inEqSimp/quadraticInEq14.key");
        g.provable("standard_key/inEqSimp/quadraticInEq2.key");
        g.provable("standard_key/inEqSimp/quadraticInEq3.key");
        g.provable("standard_key/inEqSimp/quadraticInEq4.key");
        g.provable("standard_key/inEqSimp/quadraticInEq5.key");
        g.provable("standard_key/inEqSimp/quadraticInEq6.key");
        g.provable("standard_key/inEqSimp/quadraticInEq7.key");
        g.provable("standard_key/inEqSimp/quadraticInEq8.key");
        g.provable("standard_key/inEqSimp/simplify0.key");
        g.provable("standard_key/inEqSimp/simplify1.key");
        g.provable("standard_key/inEqSimp/simplify2.key");
        g.provable("standard_key/inEqSimp/simplify3.key");
        g.provable("standard_key/inEqSimp/simplify4.key");
        g.provable("standard_key/inEqSimp/simplify5.key");
        g.provable("standard_key/inEqSimp/subsumptionExample.key");
        g.provable("standard_key/polySimp/simplify0.key");
        g.provable("standard_key/polySimp/simplify1.key");
        g.provable("standard_key/polySimp/simplify10.key");
        g.provable("standard_key/polySimp/simplify11.key");
        g.provable("standard_key/polySimp/simplify12.key");
        g.provable("standard_key/polySimp/simplify13.key");
        g.provable("standard_key/polySimp/simplify14.key");
        g.provable("standard_key/polySimp/simplify15.key");
        g.provable("standard_key/polySimp/simplify16.key");
        g.provable("standard_key/polySimp/simplify17.key");
        g.provable("standard_key/polySimp/simplify18.key");
        g.provable("standard_key/polySimp/simplify19.key");
        g.provable("standard_key/polySimp/simplify2.key");
        g.provable("standard_key/polySimp/simplify20.key");
        g.provable("standard_key/polySimp/simplify21.key");
        g.provable("standard_key/polySimp/simplify22.key");
        g.provable("standard_key/polySimp/simplify23.key");
        g.provable("standard_key/polySimp/simplify24.key");
        g.provable("standard_key/polySimp/simplify25.key");
        g.provable("standard_key/polySimp/simplify3.key");
        g.provable("standard_key/polySimp/simplify4.key");
        g.provable("standard_key/polySimp/simplify5.key");
        g.provable("standard_key/polySimp/simplify6.key");
        g.provable("standard_key/polySimp/simplify7.key");
        g.provable("standard_key/polySimp/simplify8.key");
        g.provable("standard_key/polySimp/simplify9.key");


        g = c.group("arrays");
        g.provable("standard_key/arrays/arrayStoreException/array2DimPrim.key");
        g.provable("standard_key/arrays/arrayStoreException/arrayStoreKnownDynType.key");
        g.provable("standard_key/arrays/arrayStoreException/reverseArray.key");
        g.provable("standard_key/arrays/arrayStoreException/throwArrayStoreException.key");
        g.provable("standard_key/arrays/creation/arrayCreation1.key");
        g.notprovable("standard_key/arrays/arrayStoreException/array2Dim.key");
        g.notprovable("standard_key/arrays/arrayStoreException/array2DimClose.key");
        g.notprovable("standard_key/arrays/arrayStoreException/throwASEForPrim.key");


        g = c.group("javadl");
        g.provable("standard_key/instanceCreation/instanceCreation1.key");
        g.provable("standard_key/instanceCreation/instanceCreation2.key");
        g.provable(
            "standard_key/instanceCreation/interfacesAndAbstractClassesHaveNoInstances.key");
        g.provable("standard_key/instanceCreation/successiveCreatedObjectsAreDistinct.key");
        g.provable("standard_key/instanceCreation/testOverloadingConstructors.key");
        g.provable("standard_key/java_dl/SimpleAttributes.key");
        g.provable("standard_key/java_dl/arrayMax.key");
        g.provable("standard_key/java_dl/arrayUpdateSimp.key");
        g.provable("standard_key/arrayInitializers/ArrayInitializers_local.key");
        g.notprovable("standard_key/arrayInitializers/ArrayInitializers_localWrong.key");
        g.provable("standard_key/arrayInitializers/ArrayInitializers_nested.key");
        g.provable("standard_key/arrayInitializers/ArrayInitializers_empty.key");
        g.provable("standard_key/arrayInitializers/ArrayInitializers_instanceField.key");
        g.provable("standard_key/arrayInitializers/ArrayInitializers_enumValues.key");
        g.notprovable("standard_key/arrayInitializers/ArrayInitializers_enumValuesWrong.key");
        g.provable("standard_key/java_dl/attributes.key");
        g.provable("standard_key/java_dl/break.key");
        g.provable("standard_key/java_dl/char.key");
        g.provable("standard_key/java_dl/compileTimeConstants.key");
        g.provable("standard_key/constants/Constants_values.key");
        g.provable("standard_key/constants/Constants_escapes.key");
        g.provable("standard_key/constants/Constants_references.key");
        g.provable("standard_key/constants/Constants_interfaceField.key");
        g.notprovable("standard_key/constants/Constants_escapesWrong.key");
        g.notprovable("standard_key/constants/Constants_referencesWrong.key");
        g.notprovable("standard_key/constants/Constants_callWrong.key");
        g.provable("standard_key/inheritedFields/Sub_read.key");
        g.notprovable("standard_key/inheritedFields/Sub_readWrong.key");
        g.provable("standard_key/inheritedFields/Sub_write.key");
        g.provable("standard_key/inheritedFields/Sub_constants.key");
        g.provable("standard_key/inheritedFields/Sub_readFromInner.key");
        g.provable("standard_key/java_dl/constructorException/test.key");
        g.notprovable("standard_key/java_dl/constructorException/regressionTestBug1333.key");
        g.provable("standard_key/java_dl/continue1.key");
        g.provable("standard_key/java_dl/continue2.key");
        g.provable("standard_key/java_dl/complexAssignment.key");
        g.provable("standard_key/java_dl/danglingElseSolution1.key");
        g.provable("standard_key/java_dl/danglingElseSolution2.key");
        g.provable("standard_key/java_dl/deepNonNull/deepNonNull0.key");
        g.provable("standard_key/java_dl/deepNonNull/deepNonNull1.key");
        g.notprovable("standard_key/java_dl/deepNonNull/deepNonNull2.key");
        g.provable("standard_key/java_dl/deepNonNull/deepNonNull3.key");
        g.provable("standard_key/java_dl/exceptions.key");
        g.provable("standard_key/java_dl/exceptions1.key");
        g.provable("standard_key/java_dl/exceptions2.key");
        g.provable("standard_key/java_dl/exceptions3.key");
        g.provable("standard_key/java_dl/exchange.key");
        g.provable("standard_key/java_dl/if.key");
        g.provable("standard_key/java_dl/incrementcounter.key");
        g.notprovable("standard_key/java_dl/danglingElse.key");
        // commented out -in the current handling of this references(from branch mostThisRef)
        // inner classes do not work.According to Richard, there is a bug in handling inner classes
        // that needs a non-trivial fix.
        // g.provable("./standard_key/java_dl/innerClasses/inner.key");
        g.provable("standard_key/java_dl/iteratedAssignment.key");
        g.notprovable("standard_key/java_dl/assert/assert1.key");
        g.provable("standard_key/java_dl/assert/assert2.key");
        g.notprovable("standard_key/java_dl/assert/assert3.key");
        g.provable("standard_key/java_dl/java5/vararg.key");
        g.provable("standard_key/java_dl/java5/for_Array.key");
        g.provable("standard_key/java_dl/java5/for_Iterable.key");
        g.provable("standard_key/java_dl/java5/for_ReferenceArray.key");
        g.provable("standard_key/java_dl/jml-bigint/cast.key");
        g.provable("standard_key/java_dl/jml-free/loopInvFree.key");
        g.provable("standard_key/java_dl/jml-free/ensuresFree.key");
        // proof gets very long
        // requires further investigations
        g.provable("standard_key/java_dl/jml-information-flow.key");
        g.notprovable("standard_key/java_dl/jml-min/min-unprovable1.key");
        g.notprovable("standard_key/java_dl/jml-min/min-unprovable2.key");
        g.provable("standard_key/java_dl/methodCall.key");
        g.provable("standard_key/java_dl/methodCall1.key");
        g.provable("standard_key/java_dl/methodCall1box.key");
        // Commented out as this can not be proved modularly sound (See !183 which is related)
        // g.provable("standard_key/java_dl/methodCall2.key");
        g.provable("standard_key/java_dl/methodCall3.key");
        g.provable("standard_key/java_dl/polishFlagSort.key");
        g.provable("standard_key/java_dl/postConditionTaclets1.key");
        g.provable("standard_key/java_dl/postConditionTaclets2.key");
        g.provable("standard_key/java_dl/quantifiedQuery.key");
        g.provable("standard_key/java_dl/recursion/triangular.key");
        g.provable("standard_key/java_dl/reverseArray.key");
        g.provable("standard_key/java_dl/reverseArray2.key");
        g.provable("standard_key/java_dl/simpleAssignment.key");
        g.provable("standard_key/java_dl/simpleAssignment2.key");
        g.provable("standard_key/java_dl/splittingWithQueries.key");
        g.provable("standard_key/java_dl/strassen/strassen.key");
        g.provable("standard_key/java_dl/symmArray.key");
        g.provable("standard_key/java_dl/methodResolution/testcontext.key");
        g.provable("standard_key/java_dl/methodResolution/testMethodCallContextInnerClasses.key");
        g.provable("standard_key/staticInitialisation/cascadeStaticInitialisation.key");
        g.provable(
            "standard_key/staticInitialisation/erroneousClassImpliesErroneousSubclass.key");
        g.provable(
            "standard_key/staticInitialisation/initializedSubclassImpliesInitializedSuperclass.key");
        g.provable("standard_key/staticInitialisation/fieldInitializers.key");
        g.notprovable("standard_key/staticInitialisation/fieldInitializersWrong.key");
        g.provable("standard_key/staticInitialisation/localDeclared.key");
        g.provable("standard_key/staticInitialisation/localDeclaredMethod.key");
        g.provable("standard_key/staticInitialisation/objectOfErroneousClass.key");
        g.provable("standard_key/staticInitialisation/staticInitialisersAreNonSimple.key");
        g.provable("standard_key/staticInitialisation/classInitialisedBeforeArguments.key");
        g.notprovable(
            "standard_key/staticInitialisation/classInitialisedBeforeArguments_unprovable.key");
        g.provable("standard_key/types/disjoint.key");
        g.provable("standard_key/types/finalTypes.key");
        g.notprovable("standard_key/types/finalTypes_unprovable.key");
        g.provable("../../key.core/src/test/resources/testcase/classpath/classpath.key");
        g.notprovable("heap/inconsistent_represents/MyClass_m.key");
        g.notprovable("heap/inconsistent_represents/MyClass_n.key");
        g.provable("standard_key/java_dl/typeInference.key");


        g = c.group("FOL");
        g.provable("standard_key/pred_log/count.key");
        g.provable("standard_key/pred_log/count2.key");
        g.provable("standard_key/pred_log/count3.key");
        g.provable("standard_key/pred_log/equalities.key");
        g.provable("standard_key/pred_log/equalities2.key");
        g.provable("standard_key/pred_log/equalities3.key");
        // cannot be proven automatically (see bug //1248)
        // provable: ./standard_key/pred_log/exist1.key");
        g.provable("standard_key/pred_log/functions.key");
        g.provable("standard_key/pred_log/mv1.key");
        g.provable("standard_key/pred_log/mv2.key");
        g.provable("standard_key/pred_log/quantifiers.key");
        g.provable("standard_key/pred_log/simpleEps.key");
        g.provable("standard_key/pred_log/steam1.key");
        g.provable("standard_key/pred_log/tptp/PUZ/PUZ001p1.key");
        g.provable("standard_key/pred_log/tptp/PUZ/PUZ001p1-eq.key");
        g.provable("standard_key/pred_log/tptp/PUZ/PUZ031p1.key");
        g.provable("standard_key/pred_log/tptp/SET/SET027p3.key");
        g.provable("standard_key/pred_log/tptp/SET/SET043p1.key");
        // cannot be proven automatically (see bug //1248)
        // provable: ./standard_key/pred_log/tptp/SET/SET044p1.key");
        g.provable("standard_key/pred_log/tptp/SET/SET045p1.key");
        g.provable("standard_key/pred_log/tptp/SET/SET062p3.key");
        g.provable("standard_key/pred_log/tptp/SET/SET063p3.key");
        // cannot be proven automatically (see bug //1248)
        // provable: ./standard_key/pred_log/tptp/SYN/SYN002m1 .007 .008.key");
        g.provable("standard_key/pred_log/tptp/SYN/SYN036p2.key");
        // cannot be proven automatically (timeout, possibly due to bug //1248)
        // provable: ./standard_key/pred_log/tptp/SYN/SYN548p1.key");
        g.provable("standard_key/pred_log/tptp/SYN/SYN550p1.key");
        g.notprovable("standard_key/prop_log/reallySimple.key");
        g.notprovable("standard_key/pred_log/sameName1.key");
        g.provable("standard_key/pred_log/jbyteIfEx.key");
        g.provable("standard_key/prop_log/allClausesLength4.key");
        g.provable("standard_key/prop_log/allClausesLength5.key");
        g.provable("standard_key/prop_log/doubleNeg.key");
        g.provable("standard_key/prop_log/liarsville.key");
        g.provable("standard_key/prop_log/simplest.key");
        g.provable("standard_key/prop_log/contraposition.key");
        g.provable("standard_key/quantifiers/elimination0.key");
        g.provable("standard_key/quantifiers/heuristic_PUZ001p1-eq.key");
        g.provable("standard_key/quantifiers/heuristic_PUZ001p1.key");
        g.provable("standard_key/quantifiers/heuristic_PUZ031p1.key");
        g.provable("standard_key/quantifiers/heuristic_SYN036p2.key");
        g.provable("standard_key/quantifiers/injectivity.key");
        g.provable("standard_key/quantifiers/normalisation0.key");
        g.provable("standard_key/quantifiers/normalisation1.key");
        g.provable("standard_key/quantifiers/normalisation2.key");
        g.provable("standard_key/quantifiers/normalisation3.key");
        g.provable("standard_key/quantifiers/normalisation4.key");
        g.provable("standard_key/quantifiers/normalisation5.key");
        g.provable("standard_key/quantifiers/normalisation6.key");
        g.provable("standard_key/quantifiers/normalisation7.key");
        g.provable("standard_key/quantifiers/normalisation8.key");
        g.provable("standard_key/quantifiers/normalisation9.key");
        g.provable("standard_key/quantifiers/normalisation10.key");
        // removed as long as we do not have a rule safely removing identical updates
        // provable: ./standard_key/quantifiers/normalisation11.key");
        g.provable("standard_key/quantifiers/normalisation12.key");
        g.provable("standard_key/quantifiers/normalisation13.key");
        g.provable("standard_key/quantifiers/triggers0.key");
        g.provable("standard_key/quantifiers/affineArrayIndices.key");
        g.provable("standard_key/quantifiers/issue3972MVE.key");
        g.provable("standard_key/quantifiers/affineSeqIndices.key");
        g.provable("standard_key/quantifiers/affineSeqSub.key");


        g = c.group("strings");
        g.provable("standard_key/strings/charAt0.key");
        g.provable("standard_key/strings/charAt1.key");
        g.provable("standard_key/strings/concat1.key");
        g.provable("standard_key/strings/concat2.key");
        g.provable("standard_key/strings/deriveLength1.key");
        g.provable("standard_key/strings/emptyStringLengthZero.key");
        g.provable("standard_key/strings/implicitBooleanStringConversion.key");
        g.provable("standard_key/strings/implicitBooleanStringConversion2.key");
        g.provable("standard_key/strings/implicitIntStringConversion.key");
        g.provable("standard_key/strings/implicitNullStringConversion.key");
        g.provable("standard_key/strings/implicitNullStringConversion2.key");
        g.provable("standard_key/strings/implicitObjectStringConversion.key");
        g.provable("standard_key/strings/literalEquality.key");
        g.provable("standard_key/strings/replace0.key");
        g.provable("standard_key/strings/replace1.key");
        g.provable("standard_key/strings/simpleAssignment.key");
        g.provable("standard_key/strings/simpleLengthComp.key");
        g.provable("standard_key/strings/stringCompileTimeConstant1.key");
        g.provable("standard_key/strings/stringCompileTimeConstant2.key");
        g.provable("standard_key/strings/stringEquality1.key");
        g.provable("standard_key/strings/stringEquality2.key");
        g.provable("standard_key/strings/substring0.key");
        g.provable("standard_key/strings/substring1.key");
        g.provable("standard_key/strings/substring2.key");
        g.provable("standard_key/strings/substring3.key");
        g.provable("standard_key/strings/substring4.key");
        g.provable("standard_key/strings/substring5.key");


        g = c.group("simple_info_flow");
        g.notprovable("heap/information_flow/UpdateAbstraction_ex7_1_insecure.key");
        g.notprovable("heap/information_flow/UpdateAbstraction_ex7_2_insecure.key");


        // Model methods tests:
        // (Note:some of the problems are trivial, but they should be kept
        // here as these problems provide the only test base for model methods)
        g = c.group("modelMethods");
        g.provable("heap/model_methods/Cell_footprint_acc.key");
        g.provable("heap/model_methods/Cell_footprint.key");
        g.provable("heap/model_methods/Cell_get_acc.key");
        g.provable("heap/model_methods/Cell_get.key");
        g.provable("heap/model_methods/Cell_post_set.key");
        g.provable("heap/model_methods/Cell_set.key");
        g.provable("heap/model_methods/CellTest_callSet.key");
        g.provable("heap/model_methods/CellTest_test2.key");
        g.provable("heap/model_methods/CellTest_test.key");
        g.provable("heap/model_methods/Coll1_add.key");
        g.provable("heap/model_methods/Coll1_Coll1_add_pre.key");
        g.provable("heap/model_methods/Coll1_Coll_add_pre.key");
        g.provable("heap/model_methods/Coll2_add.key");
        g.provable("heap/model_methods/Coll2_Coll2_add_pre.key");
        g.provable("heap/model_methods/Coll2_Coll_add_pre.key");
        g.provable("heap/model_methods/Coll_add.key");
        g.provable("heap/model_methods/Coll_add_pre.key");
        g.provable("heap/model_methods/Indirect_callAdd.key");
        g.provable("heap/model_methods/Indirect_test.key");
        g.provable("heap/model_methods/Recell_Cell_footprint.key");
        g.provable("heap/model_methods/Recell_Cell_post_set.key");
        g.provable("heap/model_methods/Recell_footprint_acc.key");
        g.provable("heap/model_methods/Recell_get_acc.key");
        g.provable("heap/model_methods/Recell_get.key");
        g.provable("heap/model_methods/Recell_Recell_footprint.key");
        g.provable("heap/model_methods/Recell_Recell_post_set.key");
        g.provable("heap/model_methods/Recell_set.key");
        g.provable("heap/model_methods/Recell_undo.key");


        // Permission heap problems:
        // var pHSettings = new ProofCollectionSettings(settings);
        // settings.setResetEachTest(true);
        g = c.group("permissionHeap1");
        g.provable("heap/permissions/permissions_method0.key");
        g.provable("heap/permissions/permissions_method1.key");
        g.provable("heap/permissions/permissions_method3.key");
        g.provable("heap/permissions/permissions_setAB.key");
        g.provable("heap/permissions/permissionProperties.key");

        g = c.group("permissionHeap2");
        g.provable("heap/permissions/threads/AFilter_AFilter.key");
        g.provable("heap/permissions/threads/AFilter_initPost_accessible.key");
        g.provable("heap/permissions/threads/AFilter_inv_accessible1.key");
        g.provable("heap/permissions/threads/AFilter_inv_accessible2.key");
        g.provable("heap/permissions/threads/AFilter_joinTransfer_accessible.key");
        g.provable("heap/permissions/threads/AFilter_joinTransfer_contract.key");
        g.provable("heap/permissions/threads/AFilter_postJoin_accessible.key");
        g.provable("heap/permissions/threads/AFilter_preStart_accessible.key");
        g.provable("heap/permissions/threads/AFilter_startTransfer_accessible.key");
        g.provable("heap/permissions/threads/AFilter_startTransfer_contract.key");
        g.provable("heap/permissions/threads/AFilter_stateInv_accessible.key");
        g.provable("heap/permissions/threads/AFilter_staticPermissions_accessible.key");
        g.provable("heap/permissions/threads/AFilter_workingPermissions_accessible.key");

        g = c.group("permissionHeap3");
        g.provable("heap/permissions/threads/BFilter_BFilter.key");
        g.provable("heap/permissions/threads/BFilter_initPost_accessible.key");
        g.provable("heap/permissions/threads/BFilter_inv_accessible1.key");
        g.provable("heap/permissions/threads/BFilter_inv_accessible2.key");
        g.provable("heap/permissions/threads/BFilter_joinTransfer_accessible.key");
        g.provable("heap/permissions/threads/BFilter_joinTransfer_contract.key");
        g.provable("heap/permissions/threads/BFilter_postJoin_accessible.key");
        g.provable("heap/permissions/threads/BFilter_preStart_accessible.key");
        g.provable("heap/permissions/threads/BFilter_startTransfer_accessible.key");
        g.provable("heap/permissions/threads/BFilter_startTransfer_contract.key");
        g.provable("heap/permissions/threads/BFilter_stateInv_accessible.key");
        g.provable("heap/permissions/threads/BFilter_staticPermissions_accessible.key");
        g.provable("heap/permissions/threads/BFilter_workingPermissions_accessible.key");

        g = c.group("permissionHeap4");
        g.provable("heap/permissions/threads/Fib_Fib.key");
        g.provable("heap/permissions/threads/Fib_initPost_accessible.key");
        g.provable("heap/permissions/threads/Fib_inv1_accessible.key");
        g.provable("heap/permissions/threads/Fib_inv2_accessible.key");
        g.provable("heap/permissions/threads/Fib_joinTransfer_accessible.key");
        g.provable("heap/permissions/threads/Fib_joinTransfer_contract.key");
        g.provable("heap/permissions/threads/Fib_postJoin_accessible.key");
        g.provable("heap/permissions/threads/Fib_preStart_accessible.key");
        g.provable("heap/permissions/threads/Fib_startTransfer_accessible.key");
        g.provable("heap/permissions/threads/Fib_startTransfer_contract.key");
        g.provable("heap/permissions/threads/Fib_workingPermissions_accessible.key");

        g = c.group("permissionHeap5");
        g.provable("heap/permissions/threads/Plotter_initPost_accessible.key");
        g.provable("heap/permissions/threads/Plotter_inv_accessible1.key");
        g.provable("heap/permissions/threads/Plotter_inv_accessible2.key");
        g.provable("heap/permissions/threads/Plotter_joinTransfer_contract.key");
        g.provable("heap/permissions/threads/Plotter_Plotter.key");
        g.provable("heap/permissions/threads/Plotter_postJoin_accessible.key");
        g.provable("heap/permissions/threads/Plotter_preStart_accessible.key");
        g.provable("heap/permissions/threads/Plotter_stateInv_accessible.key");
        g.provable("heap/permissions/threads/Plotter_staticPermissions_accessible.key");
        g.provable("heap/permissions/threads/Plotter_workingPermissions_accessible.key");

        g = c.group("permissionHeap6");
        g.provable("heap/permissions/threads/Sampler_initPost_accessible.key");
        g.provable("heap/permissions/threads/Sampler_inv_accessible1.key");
        g.provable("heap/permissions/threads/Sampler_inv_accessible2.key");
        g.provable("heap/permissions/threads/Sampler_joinTransfer_accessible.key");
        g.provable("heap/permissions/threads/Sampler_joinTransfer_contract.key");
        g.provable("heap/permissions/threads/Sampler_postJoin_accessible.key");
        g.provable("heap/permissions/threads/Sampler_preStart_accessible.key");

        g = c.group("permissionHeap7");
        g.provable("heap/permissions/threads/Sampler_run.key");
        g.provable("heap/permissions/threads/Sampler_Sampler.key");
        g.provable("heap/permissions/threads/Sampler_startTransfer_accessible.key");
        g.provable("heap/permissions/threads/Sampler_startTransfer_contract.key");
        g.provable("heap/permissions/threads/Sampler_stateInv_accessible.key");
        g.provable("heap/permissions/threads/Sampler_staticPermissions_accessible.key");
        g.provable("heap/permissions/threads/Sampler_workingPermissions_accessible.key");

        // Müller et al example
        g.provable("heap/permissions/mulleretal/ReadWrite_doRead_contract.key");
        g.provable("heap/permissions/mulleretal/ReadWrite_doWrite_contract.key");
        g.provable("heap/permissions/mulleretal/ReadWrite_read_contract.key");
        g.provable("heap/permissions/mulleretal/ReadWrite_write_contract.key");
        g.provable("heap/permissions/mulleretal/ReadWrite_inv1_accessible.key");
        g.provable("heap/permissions/mulleretal/ReadWrite_inv2_accessible.key");

        // The LockSpec example(permissions & model methods)
        g.provable("heap/permissions/lockspec/Counter_lockConsistent_contract.key");
        g.provable("heap/permissions/lockspec/Counter_increase_contract.key");
        g.provable("heap/permissions/lockspec/Counter_fp_accessible.key");
        g.provable("heap/permissions/lockspec/Counter_fpLock_accessible.key");
        g.provable("heap/permissions/lockspec/Counter_fpPerm_accessible.key");
        g.provable("heap/permissions/lockspec/Counter_inv_accessible1.key");
        g.provable("heap/permissions/lockspec/Counter_inv_accessible2.key");
        g.provable("heap/permissions/lockspec/Counter_lockRef_accessible.key");
        g.provable("heap/permissions/lockspec/Counter_lockRef_contract1.key");
        g.provable("heap/permissions/lockspec/Counter_lockRef_contract2.key");
        g.provable("heap/permissions/lockspec/Counter_lockState_accessible.key");
        g.provable("heap/permissions/lockspec/Counter_lockStatus_accessible.key");
        g.provable("heap/permissions/lockspec/Counter_lockTransfer_accessible.key");
        g.provable("heap/permissions/lockspec/Counter_unlockTransfer_accessible.key");

        // These need (a lot of)interaction at the moment:
        // provable: ./heap/permissions/threads/AFilter_run.key");
        // provable: ./heap/permissions/threads/BFilter_run.key");
        // provable: ./heap/permissions/threads/Fib_run.key");
        // provable: ./heap/permissions/threads/Plotter_run.key");
        // provable: ./heap/permissions/threads/Main_main.key");

        // Is provable, but very heavy (~400000 steps)
        // g.provable("heap/permissions/threads/Plotter_startTransfer_contract.key");
        g.loadable("heap/permissions/threads/Plotter_startTransfer_contract.proof");

        // after !513 no longer g.provable(in automode but the old proofs are still loadable:
        // g.provable("heap/permissions/threads/Plotter_startTransfer_accessible.key");
        g.loadable("heap/permissions/threads/Plotter_startTransfer_accessible.proof");
        // g.provable("heap/permissions/threads/Plotter_joinTransfer_accessible.key");
        g.loadable("heap/permissions/threads/Plotter_joinTransfer_accessible.proof");


        // Completion scopes /Exec statement tests
        g = c.group("completionScopes");
        g.provable("completionscopes/testCcatchReturnVal.key");
        g.provable("completionscopes/testMultCcatchClauses.key");
        g.provable("completionscopes/testNestedExec.key");
        g.provable("completionscopes/testCcatchBreakLabel.key");
        g.provable("completionscopes/testCcatchContinueLabel.key");
        g.provable("completionscopes/testCcatchBreakLabelWildcard.key");
        g.provable("completionscopes/testCcatchContinueLabelWildcard.key");
        g.provable("completionscopes/testCcatchBreakLabelNonmatchingNested.key");


        // These are the proof files which can be loaded from the examples menu.
        // They must work with the current version.
        g = c.group("reload_examples");
        g.provable("firstTouch/05-ReverseArray/reverseArray.key");

        // This is a reload regression test.Since it is the only one
        // it goes here with the sibling reload tests
        g.loadable("standard_key/arith/saveProofTest.key.proof");
        g.loadable("heap/permutedSum/perm.proof");
        g.loadable("firstTouch/05-ReverseArray/reverseArray.proof");
        g.loadable("heap/verifyThis15_1_RelaxedPrefix/relax.proof");
        g.loadable("heap/verifyThis15_3_DLL/doUndo.proof");
        g.loadable("heap/verifyThis15_2_ParallelGcd/parallelGcd.proof");
        // Temporarily disabled, see //1720
        // loadable./heap/verifyThis17_1_PairInsertionSort/sort.proof.gz


        // Test whether reloading works (no examples)
        g = c.group("proofLoadRepair");

        // Demonstrate that loading a manipulated proof with wrong
        // assumes instantiations works(MR !516).
        // Provided that there is a unique candidate to instantiate.
        g.loadable("proofLoadRepair/disjConj-manipulated.proof");

        // There are two possible candidates to instantiate the assumes sequent.
        g.notloadable("proofLoadRepair/insufficient-manipulated.proof");

        // SuccTaclet is applied at a non-top-level position
        g.notloadable("proofLoadRepair/if.key.proof");

        // Verify that taclet instantiations read from proof files are checked
        // for correct polarity (Issue //1716).
        g.notloadable(
            "../../key.core/src/test/resources/testcase/issues/1716/incorrectPolarity.proof");
        g.notloadable(
            "../../key.core/src/test/resources/testcase/issues/1716/incorrectPolarity2.proof");
        g.notloadable(
            "../../key.core/src/test/resources/testcase/issues/1716/incorrectPolarity3.proof");


        g = c.group("switch");

        // This isn 't a good test as it depends on ordering and naming scheme
        // but it should be ok as regression test
        // keep as first test in this group
        g.provable("standard_key/java_dl/switch/labeled_case.key");

        g.provable("standard_key/java_dl/switch/empty_switch.key");

        // testing that side effects of the expression matter
        g.provable("standard_key/java_dl/switch/empty_switch_null.key");
        g.provable("standard_key/java_dl/switch/empty_switch_null_catch.key");
        g.provable("standard_key/java_dl/switch/empty_switch_array_out_of_bounds.key");
        g.provable("standard_key/java_dl/switch/empty_switch_array_out_of_bounds_catch.key");

        // test that breaks and labels are handled correctly with nested switches
        g.provable("standard_key/java_dl/switch/switch_in_switch.key");

        g.provable("standard_key/java_dl/switch/while_and_switch.key");

        // this is to test that proving large switch statements are reasonable fast
        g.provable("standard_key/java_dl/switch/large_switch.key");


        // tests that KeY can deal with identical classes in different packages
        g.provable("standard_key/java_dl/identical_classes/pkgA_inc.key");
        g.provable("standard_key/java_dl/identical_classes/pkgB_inc.key");

        g = c.group("redux");
        g.provable("redux/arrays/Arrays.copyOf.key");
        g.provable("redux/arrays/Arrays.copyOf.float.key");
        g.provable("redux/arrays/Arrays.copyOfRange.key");
        g.provable("redux/arrays/Arrays.copyOfRange.float.key");
        g.provable("redux/arrays/Arrays.equals.key");
        g.provable("redux/arrays/Arrays.fill.key");
        g.provable("redux/arrays/Arrays.fill.float.key");
        g.provable("redux/arrays/Arrays.fillFromTo.key");
        g.provable("redux/arrays/Arrays.fillFromTo.float.key");
        g.provable("redux/arrays/ArrayCopy.arraycopy.normal.0.key");
        g.provable("redux/arrays/ArrayCopy.arraycopy.exceptional.0.key");
        g.provable("redux/arrays/ArrayCopy.arraycopy.exceptional.1.key");

        g = c.group("AlgebraicDatatypes");
        g.loadable("standard_key/adt/dt_list_revrev.proof");
        g.loadable("standard_key/adt/dt_list_appnil.proof");
        g.loadable("standard_key/adt/dt_color.proof");
        g.loadable("standard_key/adt/dt_list_deconstruct.key");
        g.loadable("standard_key/adt/dt_polymorphic.proof");

        g = c.group("PolymorphicSorts");
        g.loadable("standard_key/polymorphic/pseq.key");
        g.provable("standard_key/polymorphic/setExample.key");

        g = c.group("JavaFeatures");
        g.loadable("Java/TextBlockLiterals/project.key");
        g.loadable("Java/Records/Use.key");
        g.loadable("Java/Records/Constructor.key");
        g.provable("Java/Annotations/test_annotation.key");

        g = c.group("nestedTypes");
        g.provable("heap/nestedTypes/Account_constructor.key");
        g.provable("heap/nestedTypes/Limit_initializerFirst.key");
        g.provable("heap/nestedTypes/Limit_explicitSuper.key");
        g.provable("heap/nestedTypes/Limit_outerFee.key");
        g.provable("heap/nestedTypes/Rule_ownerMax.key");
        g.provable("heap/nestedTypes/Rule_outerFee.key");
        g.provable("heap/nestedTypes/Entry_enclosingInstance.key");
        g.provable("heap/nestedTypes/Entry_thisDelegation.key");
        g.provable("heap/nestedTypes/Entry_failingDelegation.key");
        g.provable("heap/nestedTypes/Entry_reset.key");
        g.provable("heap/nestedTypes/Entry_outerBalance.key");
        g.provable("heap/nestedTypes/Entry_outerFee.key");
        g.provable("heap/nestedTypes/Note_deeplyNested.key");
        g.provable("heap/nestedTypes/Account_noteLength.key");
        g.provable("heap/nestedTypes/Account_target.key");
        g.provable("heap/nestedTypes/Account_snapshotOf.key");
        g.provable("heap/nestedTypes/Account_snapshotOfNull.key");
        g.provable("heap/nestedTypes/Flat_interfaceMember.key");
        g.provable("heap/nestedTypes/FeeUse_flatFee.key");
        g.provable("heap/nestedTypes/Shop_price.key");
        g.provable("heap/nestedTypes/Account_recordedBalance.key");
        g.provable("heap/nestedTypes/Account_recordedBalanceOf.key");
        g.provable("heap/nestedTypes/Scopes_inheritedField.key");
        g.provable("heap/nestedTypes/Scopes_ownField.key");
        g.provable("heap/nestedTypes/Scopes_parameter.key");
        g.provable("heap/nestedTypes/Scopes_qualifiedOuterField.key");
        g.provable("heap/nestedTypes/Scopes_outerStaticField.key");
        g.provable("heap/nestedTypes/Scopes_inheritedFieldInSpec.key");
        g.provable("heap/nestedTypes/Scopes_outerFieldInSpec.key");
        g.provable("heap/nestedTypes/Scopes_outerStaticsInSpec.key");
        g.provable("heap/nestedTypes/Scopes_inheritedFromOuterClass.key");
        g.provable("heap/nestedTypes/Scopes_outerStaticMethodInSpec.key");
        g.provable("heap/nestedTypes/Scopes_basePlusTwo.key");
        g.provable("heap/nestedTypes/Creation_slotFromSlot.key");
        g.provable("heap/nestedTypes/Creation_slotFromBox.key");
        g.provable("heap/nestedTypes/Creation_boxFromBox.key");
        g.provable("heap/nestedTypes/Creation_onThis.key");
        g.provable("heap/nestedTypes/Creation_onField.key");
        g.provable("heap/nestedTypes/Creation_onArrayElement.key");
        g.provable("heap/nestedTypes/Creation_onNullArrayElement.key");
        g.provable("heap/nestedTypes/Creation_onCast.key");
        g.provable("heap/nestedTypes/Creation_onFailingCast.key");
        g.provable("heap/nestedTypes/Creation_discard.key");
        g.provable("heap/nestedTypes/Creation_discardOnNull.key");
        g.provable("heap/nestedTypes/Creation_discard_ban.key");
        g.provable("heap/nestedTypes/Creation_onThis_ban.key");
        g.provable("heap/nestedTypes/Creation_discardUnknown_ignore.key");
        g.provable("heap/nestedTypes/Creation_keepUnknown_ignore.key");
        g.provable("heap/nestedTypes/Creation_argumentAfterNullCheck.key");
        g.provable("heap/nestedTypes/Creation_argumentAfterNullCheckStatement.key");
        g.provable("heap/nestedTypes/Creation_argumentOnNonNull.key");
        g.provable("heap/nestedTypes/Creation_argumentOnNonNull_ban.key");
        g.provable("heap/nestedTypes/Creation_argumentOnNonNull_ignore.key");
        g.provable("heap/nestedTypes/CreationOrder_create.key");
        g.provable("heap/nestedTypes/CreationOrder_createOnNull.key");
        g.provable("heap/nestedTypes/CreationOrder_createOnVariable.key");
        g.provable("heap/nestedTypes/CreationSub_boxInSubclass.key");
        g.provable("heap/nestedTypes/CreationSub_boxOnOther.key");
        g.provable("heap/nestedTypes/CreationSub_boxFromInnerOfSubclass.key");
        g.provable("heap/nestedTypes/Construction_hookBeforeInitializers.key");
        g.provable("heap/nestedTypes/Construction_superArgument.key");
        g.provable("heap/nestedTypes/Construction_parameterNamedEnclosingThis.key");
        g.provable("heap/nestedTypes/Construction_writeArrayElement.key");
        g.provable("heap/nestedTypes/Construction_readThroughField.key");
        g.provable("heap/nestedTypes/Nesting_origin.key");
        g.provable("heap/nestedTypes/Nesting_meter.key");
        g.provable("heap/nestedTypes/Nesting_line.key");
        g.provable("heap/nestedTypes/Nesting_third.key");
        g.provable("heap/nestedTypes/Nesting_sum.key");
        g.provable("heap/nestedTypes/Nesting_axisNumber.key");
        g.provable("heap/nestedTypes/Nesting_coordinate.key");
        g.provable("heap/nestedTypes/Nesting_weight.key");
        g.provable("heap/nestedTypes/Nesting_part.key");
        g.provable("heap/nestedTypes/ConstructorLookup_notInherited.key");
        g.provable("heap/nestedTypes/ConstructorLookup_privateConstructor.key");
        g.provable("heap/nestedTypes/ConstructorLookup_superclassOfInner.key");
        g.provable("heap/nestedTypes/VariableArity_topLevel.key");
        g.provable("heap/nestedTypes/VariableArity_inner.key");
        g.provable("heap/nestedTypes/InnerSuperclass_construct.key");
        g.provable("heap/nestedTypes/InnerSuperclass_delegateAndNest.key");
        g.provable("heap/nestedTypes/InnerSuperclass_initializeAndChain.key");
        g.provable("heap/nestedTypes/InnerSuperclass_qualified.key");
        g.provable("heap/nestedTypes/InnerSuperclass_qualifiedNull.key");
        g.provable("heap/nestedTypes/SuperclassEnclosingInstance_viaImplicit.key");
        g.provable("heap/nestedTypes/SuperclassEnclosingInstance_viaDelegation.key");
        g.provable("heap/nestedTypes/SuperclassEnclosingInstance_viaChain.key");
        g.provable("heap/nestedTypes/SuperclassEnclosingInstance_viaNesting.key");
        g.provable("heap/nestedTypes/SuperclassEnclosingInstance_viaQualified.key");
        g.provable("heap/nestedTypes/SuperclassEnclosingInstance_constructorImplicit.key");
        g.provable("heap/nestedTypes/SuperclassEnclosingInstance_constructorDelegating.key");
        g.provable("heap/nestedTypes/SuperclassEnclosingInstance_constructorChained.key");
        g.provable("heap/nestedTypes/SuperclassEnclosingInstance_constructorDeep.key");
        g.provable("heap/nestedTypes/SuperclassEnclosingInstance_constructorTop.key");
        g.provable("heap/nestedTypes/OuterIncrement_increment.key");
        g.provable("heap/nestedTypes/OuterField_privateField.key");
        g.provable("heap/nestedTypes/OuterField_inheritedByOuter.key");
        g.provable("heap/nestedTypes/OuterField_inheritedByInner.key");
        g.provable("heap/nestedTypes/OuterMethod_privateMethod.key");
        g.provable("heap/nestedTypes/OuterMethod_inheritedByOuter.key");
        g.provable("heap/nestedTypes/OuterMethod_Sub_callPrivate.key");
        g.provable("heap/nestedTypes/OuterMethod_inheritedByInner.key");
        g.provable("heap/nestedTypes/OuterDispatch_overriddenInSubclass.key");
        g.provable("heap/nestedTypes/DispatchOrder_twoLevels.key");
        g.provable("heap/nestedTypes/DispatchOrder_viaInterface.key");
        g.provable("heap/nestedTypes/dispatch_q_Overriding_select.key");
        g.provable("heap/nestedTypes/DelegationArguments_arguments.key");
        g.provable("heap/nestedTypes/DelegationArguments_twoLevels.key");
        g.provable("heap/nestedTypes/QualifiedReceiver_In_onOuter.key");
        g.provable("heap/nestedTypes/QualifiedReceiver_In_onThis.key");
        g.provable("heap/nestedTypes/inherit_p_Chain_select.key");
        g.provable("heap/nestedTypes/QualifiedSuper_In_contract.key");
        g.provable("heap/nestedTypes/QualifiedSuper_In_inline.key");
        g.provable("heap/nestedTypes/QualifiedSuper_In_statement.key");
        g.provable("heap/nestedTypes/QualifiedSuper_own.key");
        g.provable("heap/nestedTypes/QualifiedSuper_ofInterface.key");
        g.provable("heap/nestedTypes/ModelFieldReceiver_In_onOuter.key");
        g.provable("heap/nestedTypes/ModelFieldReceiver_Hiding_onOuter.key");
        g.provable("heap/nestedTypes/ModelFieldReceiver_Hiding_onSuper.key");
        g.notprovable("heap/nestedTypes/Limit_initializerLastWrong.key");
        g.notprovable("heap/nestedTypes/Limit_outerFeeWrong.key");
        g.notprovable("heap/nestedTypes/Rule_ownerMaxWrong.key");
        g.notprovable("heap/nestedTypes/Rule_outerFeeWrong.key");
        g.notprovable("heap/nestedTypes/Entry_initializerLastWrong.key");
        g.notprovable("heap/nestedTypes/Entry_failingDelegationWrong.key");
        g.notprovable("heap/nestedTypes/Entry_resetWrong.key");
        g.notprovable("heap/nestedTypes/Entry_outerBalanceWrong.key");
        g.notprovable("heap/nestedTypes/Entry_outerFeeWrong.key");
        g.notprovable("heap/nestedTypes/Account_targetWrong.key");
        g.notprovable("heap/nestedTypes/Account_snapshotOfWrong.key");
        g.notprovable("heap/nestedTypes/Account_snapshotOfNullWrong.key");
        g.notprovable("heap/nestedTypes/FeeUse_flatFeeWrong.key");
        g.notprovable("heap/nestedTypes/Shop_priceWrong.key");
        g.notprovable("heap/nestedTypes/Account_recordedBalanceWrong.key");
        g.notprovable("heap/nestedTypes/Account_recordedBalanceOfWrong.key");
        g.notprovable("heap/nestedTypes/Scopes_inheritedFieldWrong.key");
        g.notprovable("heap/nestedTypes/Scopes_ownFieldWrong.key");
        g.notprovable("heap/nestedTypes/Scopes_inheritedFieldInSpecWrong.key");
        g.notprovable("heap/nestedTypes/Scopes_outerFieldInSpecWrong.key");
        g.notprovable("heap/nestedTypes/Scopes_inheritedFromOuterClassWrong.key");
        g.notprovable("heap/nestedTypes/Scopes_outerStaticMethodInSpecWrong.key");
        g.notprovable("heap/nestedTypes/Scopes_basePlusTwoWrong.key");
        g.notprovable("heap/nestedTypes/Creation_slotFromSlotWrong.key");
        g.notprovable("heap/nestedTypes/Creation_boxFromBoxWrong.key");
        g.notprovable("heap/nestedTypes/Creation_discardUnknown_allowWrong.key");
        g.notprovable("heap/nestedTypes/Creation_keepUnknown_allowWrong.key");
        g.notprovable("heap/nestedTypes/Creation_discardOnNull_banWrong.key");
        g.notprovable("heap/nestedTypes/Creation_keepUnknown_banWrong.key");
        g.notprovable("heap/nestedTypes/Creation_argumentAfterNullCheckWrong.key");
        g.notprovable("heap/nestedTypes/Creation_failingArgument_allowWrong.key");
        g.notprovable("heap/nestedTypes/Creation_failingArgument_banWrong.key");
        g.notprovable("heap/nestedTypes/CreationOrder_createWrong.key");
        g.notprovable("heap/nestedTypes/CreationOrder_createOnNullWrong.key");
        g.notprovable("heap/nestedTypes/CreationOrder_createOnVariableWrong.key");
        g.notprovable("heap/nestedTypes/CreationSub_boxInSubclassWrong.key");
        g.notprovable("heap/nestedTypes/CreationSub_boxFromInnerOfSubclassWrong.key");
        g.notprovable("heap/nestedTypes/Construction_hookBeforeInitializersWrong.key");
        g.notprovable("heap/nestedTypes/Construction_superArgumentWrong.key");
        g.notprovable("heap/nestedTypes/Construction_parameterNamedEnclosingThisWrong.key");
        g.notprovable("heap/nestedTypes/Nesting_sumWrong.key");
        g.notprovable("heap/nestedTypes/Nesting_coordinateWrong.key");
        g.notprovable("heap/nestedTypes/Nesting_weightWrong.key");
        g.notprovable("heap/nestedTypes/ConstructorLookup_notInheritedWrong.key");
        g.notprovable("heap/nestedTypes/ConstructorLookup_privateConstructorWrong.key");
        g.notprovable("heap/nestedTypes/ConstructorLookup_superclassOfInnerWrong.key");
        g.notprovable("heap/nestedTypes/VariableArity_topLevelWrong.key");
        g.notprovable("heap/nestedTypes/VariableArity_innerWrong.key");
        g.notprovable("heap/nestedTypes/InnerSuperclass_constructWrong.key");
        g.notprovable("heap/nestedTypes/InnerSuperclass_delegateAndNestWrong.key");
        g.notprovable("heap/nestedTypes/InnerSuperclass_initializeAndChainWrong.key");
        g.notprovable("heap/nestedTypes/InnerSuperclass_qualifiedWrong.key");
        g.notprovable("heap/nestedTypes/InnerSuperclass_qualifiedNullWrong.key");
        g.notprovable("heap/nestedTypes/SuperclassEnclosingInstance_viaImplicitWrong.key");
        g.notprovable("heap/nestedTypes/SuperclassEnclosingInstance_viaNestingWrong.key");
        g.notprovable("heap/nestedTypes/SuperclassEnclosingInstance_viaQualifiedWrong.key");
        g.notprovable("heap/nestedTypes/OuterIncrement_incrementWrong.key");
        g.notprovable("heap/nestedTypes/OuterField_privateFieldWrong.key");
        g.notprovable("heap/nestedTypes/OuterField_inheritedByOuterWrong.key");
        g.notprovable("heap/nestedTypes/OuterMethod_privateMethodWrong.key");
        g.notprovable("heap/nestedTypes/OuterMethod_Sub_callPrivateWrong.key");
        g.notprovable("heap/nestedTypes/OuterMethod_inheritedByInnerWrong.key");
        g.notprovable("heap/nestedTypes/OuterDispatch_overriddenInSubclassWrong.key");
        g.notprovable("heap/nestedTypes/DispatchOrder_twoLevelsWrong.key");
        g.notprovable("heap/nestedTypes/DispatchOrder_viaInterfaceWrong.key");
        g.notprovable("heap/nestedTypes/dispatch_q_Overriding_selectWrong.key");
        g.notprovable("heap/nestedTypes/DelegationArguments_argumentsWrong.key");
        g.notprovable("heap/nestedTypes/DelegationArguments_twoLevelsWrong.key");
        g.notprovable("heap/nestedTypes/QualifiedReceiver_In_onOuterWrong.key");
        g.notprovable("heap/nestedTypes/inherit_p_Chain_selectWrong.key");
        g.notprovable("heap/nestedTypes/QualifiedSuper_In_contractWrong.key");
        g.notprovable("heap/nestedTypes/QualifiedSuper_In_inlineWrong.key");
        g.notprovable("heap/nestedTypes/QualifiedSuper_ofInterfaceWrong.key");
        g.notprovable("heap/nestedTypes/ModelFieldReceiver_In_onOuterWrong.key");
        g.notprovable("heap/nestedTypes/ModelFieldReceiver_Hiding_onSuperWrong.key");

        g = c.group("StipuLa");
        g.provable("case-studies/stipula/behavior_run_bet.key");
        g.provable("case-studies/stipula/behavior_run_bike.key");
        g.provable("case-studies/stipula/behavior_run_donation.key");
        g.provable("case-studies/stipula/behavior_run_license.key");
        g.provable("case-studies/stipula/behavior_run_loanForUse.key");

        g = c.group("regression"); // proof files that fixed regressions
        // must not be provable
        g.notprovable(
            "../../key.core/src/test/resources/testcase/issues/metaDisjointBug/metaDisjointBug.key");

        // use for debugging purposes.
        // c.keep("VSTTE10");
        String s = System.getenv(ENV_KEY_RAP_FUN_KEEP);
        if (s != null) {
            c.keep(s.split(","));
        }
        return c;
    }
}
