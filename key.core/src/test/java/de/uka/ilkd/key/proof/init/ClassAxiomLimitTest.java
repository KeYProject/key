/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.init;

import java.nio.file.Files;
import java.nio.file.Path;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.logic.op.IProgramMethod;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.settings.ProofIndependentSettings;
import de.uka.ilkd.key.util.ProofStarter;

import org.junit.jupiter.api.AfterAll;
import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Timeout;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;

import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Tests the strategy for class axioms that depend on each other: provable contracts are proven, and
 * the proof search stops within {@link #MAX_STEPS} steps for the other contracts.
 */
@Timeout(value = 30, threadMode = Timeout.ThreadMode.SEPARATE_THREAD)
class ClassAxiomLimitTest {
    private static final int MAX_STEPS = 1000;

    private static boolean useJml;

    /** The result of the proof search. */
    private record Result(boolean closed, int nodes) {
    }

    @BeforeAll
    static void enableJml() {
        useJml = ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings().isUseJML();
        ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings().setUseJML(true);
    }

    @AfterAll
    static void restoreSettings() {
        ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings().setUseJML(useJml);
    }

    @ParameterizedTest
    @ValueSource(strings = {
        // the definition of a model method contains the invariant of another object
        """
                final class C {
                    /*@ nullable @*/ C next;
                    //@ model boolean nextOk() { return next != null ==> \\invariant_for(next); }
                    //@ invariant nextOk();
                    //@ requires next != null; ensures \\invariant_for(next);
                    void m() {}
                }
                """,
        // the same with the free invariant
        """
                final class C {
                    int x; /*@ nullable @*/ C next;
                    /*@ helper model boolean ok() {
                      @     return x > 0 && (next != null ==> \\invariant_free_for(next)); } @*/
                    //@ invariant_free ok();
                    //@ requires \\invariant_free_for(this); ensures x > 0;
                    /*@ helper @*/ void m() {}
                }
                """,
        // a private static invariant of another class
        """
                final class D {
                    static int x;
                    /*@ helper static model boolean ok() {
                      @     return x > 0 && (x > 5 ==> \\static_invariant_for(D)); } @*/
                    //@ private static invariant ok();
                }
                final class C {
                    //@ requires \\static_invariant_for(D); ensures D.x > 0;
                    static void m() {}
                }
                """,
        // the invariant contains a model method of another object, whose contract contains the
        // invariant
        """
                final class C {
                    int x; /*@ nullable @*/ C next;
                    /*@ public model_behavior requires true; ensures \\result ==> x >= 0;
                      @ model boolean positive() { return x > 0; } @*/
                    //@ invariant next != null ==> next.positive();
                    //@ requires next != null; ensures next.x > 0;
                    void m() {}
                }
                """,
        // the definition limits the invariant of the other object, so the taclet of the contract
        // axiom need not limit it
        """
                final class C {
                    int x; int y; /*@ nullable @*/ C next;
                    /*@ public model_behavior requires true; ensures \\result ==> x < 50;
                      @ model boolean p() {
                      @     return x < 50 && (next != null ==> \\invariant_for(next)); } @*/
                    //@ invariant y >= x;
                    //@ invariant p();
                    //@ requires x < 50 && (next != null ==> (next.y >= next.x && next.p()));
                    //@ ensures p();
                    /*@ helper @*/ void m() {}
                }
                """,
        // the definition is needed for the object after the next one
        """
                final class C {
                    int x; /*@ nullable @*/ C next;
                    /*@ helper model boolean positive() {
                      @     return x > 0 && (next != null ==> next.positive()); } @*/
                    //@ requires positive() && next != null && next.next != null;
                    //@ ensures next.next.x > 0;
                    /*@ helper @*/ void m() {}
                }
                """,
        // the definition is needed for a number two steps ahead
        """
                final class C {
                    /*@ helper static model \\bigint sum(\\bigint n) {
                      @     return n <= 0 ? 0 : n + sum(n - 1); } @*/
                    //@ requires n > 2; ensures sum(n) == n + (n - 1) + sum(n - 2);
                    static void m(int n) {}
                }
                """,
        // the definition is unfolded for a concrete number until the recursion ends
        """
                final class C {
                    /*@ helper static model \\bigint sum(\\bigint n) {
                      @     return n <= 0 ? 0 : n + sum(n - 1); } @*/
                    //@ ensures sum(5) == 15;
                    static void m() {}
                }
                """,
        // the definition is unfolded for two numbers for which the recursion ends
        """
                final class C {
                    /*@ helper static model \\bigint fib(\\bigint n) {
                      @     return n <= 1 ? n : fib(n - 1) + fib(n - 2); } @*/
                    //@ ensures fib(5) == 5;
                    static void m() {}
                }
                """,
        // the definition is unfolded for a larger number if all unfoldings are decided
        """
                final class C {
                    /*@ helper static model \\bigint sum(\\bigint n) {
                      @     return n <= 0 ? 0 : n + sum(n - 1); } @*/
                    //@ ensures sum(20) == 210;
                    static void m() {}
                }
                """,
        // the recursion ends for a number with a small bound
        """
                final class C {
                    /*@ helper static model \\bigint factorial(\\bigint n) {
                      @     return n <= 1 ? 1 : n * factorial(n - 1); } @*/
                    //@ requires n <= 3; ensures factorial(n) <= 6;
                    static void m(int n) {}
                }
                """,
        // the recursion ends at the length of the array
        """
                final class C {
                    int[] a;
                    /*@ helper model boolean positive(\\bigint n) {
                      @     return n < a.length ==> a[n] > 0 && positive(n + 1); } @*/
                    //@ requires a != null && a.length == 3; ensures positive(0);
                    /*@ helper @*/ void m() { a[0] = 1; a[1] = 2; a[2] = 3; }
                }
                """,
        // the recursion ends at the length of the array after a method call
        """
                final class C {
                    int x; int[] a;
                    /*@ helper model boolean positive(\\bigint n) {
                      @     return n < a.length ==> a[n] > 0 && positive(n + 1); } @*/
                    //@ ensures true; assignable x;
                    /*@ helper @*/ void set() { x = 1; }
                    //@ requires a != null && a.length == 3 && positive(0); ensures positive(0);
                    /*@ helper @*/ void m() { set(); }
                }
                """,
        // a value contradicts the definition for the object after the next one
        """
                final class C {
                    int x; /*@ nullable @*/ C next;
                    /*@ helper model boolean positive() {
                      @     return x > 0 && (next != null ==> next.positive()); } @*/
                    //@ requires positive() && x == 3 && next != null && next.x == 4;
                    //@ requires next.next != null && next.next.x == -1; ensures false;
                    /*@ helper @*/ void m() {}
                }
                """,
        // a recursion through two definitions
        """
                final class C {
                    //@ helper static model boolean even(\\bigint n) { return n == 0 || odd(n - 1); }
                    //@ helper static model boolean odd(\\bigint n) { return n != 0 && even(n - 1); }
                    //@ requires n > 1 && odd(n); ensures odd(n - 2) && odd(1) && even(2);
                    static void m(int n) {}
                }
                """,
        // the definition is needed for an index that the sequent contains
        """
                final class C {
                    int[] a;
                    /*@ helper model boolean positive(\\bigint n) {
                      @     return n < a.length ==> a[n] > 0 && positive(n + 1); } @*/
                    //@ requires a != null && a.length > 3 && positive(0); ensures a[2] > 0;
                    /*@ helper @*/ void m() {}
                }
                """,
        // the definition is needed for both subtrees
        """
                final class C {
                    int x; /*@ nullable @*/ C left; /*@ nullable @*/ C right;
                    /*@ helper model boolean sorted(\\bigint low, \\bigint high) {
                      @     return low < x && x < high && (left != null ==> left.sorted(low, x))
                      @         && (right != null ==> right.sorted(x, high)); } @*/
                    //@ requires sorted(0, 100) && left != null && right != null;
                    //@ ensures left.x < right.x;
                    /*@ helper @*/ void m() {}
                }
                """,
        // the definition is needed for an object that occurs in an argument
        """
                final class C {
                    int x; /*@ nullable @*/ C next;
                    /*@ helper model boolean contains(\\bigint n) {
                      @     return x == n || (next != null && next.contains(n)); } @*/
                    //@ requires next != null && next.next != null;
                    //@ ensures contains(next.next.x);
                    /*@ helper @*/ void m() {}
                }
                """,
        // the definition is needed for a location of the next object
        """
                final class C {
                    int x; /*@ nullable @*/ C next;
                    /*@ helper model \\locset footprint() {
                      @     return \\set_union(this.*, next == null ? \\empty : next.footprint()); } @*/
                    //@ requires next != null; ensures \\subset(next.*, footprint());
                    /*@ helper @*/ void m() {}
                }
                """ })
    void provableContractIsProven(String source, @TempDir Path dir) throws Exception {
        assertTrue(prove(source, dir).closed());
    }

    @ParameterizedTest
    @ValueSource(strings = {
        // a cycle of definitions with the invariant of the same object
        """
                final class C {
                    int x;
                    //@ model boolean ok() { return \\invariant_for(this) && x > 0; }
                    //@ invariant ok();
                    //@ ensures x > 5;
                    void m() {}
                }
                """,
        // a cycle of represents clauses
        """
                final class C {
                    int x;
                    //@ model boolean empty; represents empty = !filled;
                    //@ model boolean filled; represents filled = !empty && x > 0;
                    //@ requires filled; ensures x > 5;
                    void m() {}
                }
                """,
        // a cycle without invariant, whose observers are also on a cycle with the invariant
        """
                final class C {
                    int x;
                    //@ model boolean p() { return x > 0 && (q() || \\invariant_for(this)); }
                    //@ model boolean q() { return x > 1 || p(); }
                    //@ invariant p();
                    //@ ensures x > 5;
                    void m() {}
                }
                """,
        // a recursive definition that swaps the arguments
        """
                final class C {
                    /*@ public model_behavior requires true;
                      @ helper static model boolean eq(int a, int b) {
                      @     return a == b || eq(b, a); } @*/
                    //@ requires eq(a, b); ensures a == 7;
                    static void m(int a, int b) {}
                }
                """,
        // the definition of a model method selects a field of the object of the limited invariant
        """
                final class C {
                    int x; /*@ nullable @*/ C next;
                    /*@ helper model boolean sorted() {
                      @     return next != null ==> (x <= next.x && \\invariant_for(next)); } @*/
                    //@ invariant x >= 0;
                    //@ invariant sorted();
                    //@ requires next != null; ensures x == 7;
                    void m() {}
                }
                """,
        // a recursion over a list
        """
                final class C {
                    int x; /*@ nullable @*/ C next;
                    /*@ helper model boolean positive() {
                      @     return x > 0 && (next != null ==> next.positive()); } @*/
                    //@ requires positive(); ensures x == 7;
                    /*@ helper @*/ void m() {}
                }
                """,
        // a recursion over a list with a counter
        """
                final class C {
                    int x; /*@ nullable @*/ C next;
                    /*@ helper model boolean above(\\bigint n) {
                      @     return x > n && (next != null ==> next.above(n + 1)); } @*/
                    //@ requires above(0); ensures x == 7;
                    /*@ helper @*/ void m() {}
                }
                """,
        // a recursion whose values are added
        """
                final class C {
                    int x; /*@ nullable @*/ C next;
                    /*@ helper model \\bigint sum() {
                      @     return next == null ? x : x + next.sum(); } @*/
                    //@ requires sum() > 0; ensures x == 7;
                    /*@ helper @*/ void m() {}
                }
                """,
        // a recursion over a symbolic number
        """
                final class C {
                    /*@ helper static model \\bigint sum(\\bigint n) {
                      @     return n <= 0 ? 0 : n + sum(n - 1); } @*/
                    //@ requires sum(n) > 0; ensures n == 7;
                    static void m(int n) {}
                }
                """,
        // a recursion that leads away from the number with which it compares
        """
                final class C {
                    //@ helper static model boolean p(\\bigint n) { return n >= 0 && p(n + 1); }
                    //@ requires p(1); ensures a == 7;
                    static void m(int a) {}
                }
                """,
        // a recursion over an array in two heaps
        """
                final class C {
                    int x; int[] a;
                    /*@ helper model boolean positive(\\bigint n) {
                      @     return n < a.length ==> a[n] > 0 && positive(n + 1); } @*/
                    //@ requires a != null && positive(0); ensures positive(0);
                    /*@ helper @*/ void m() { x = 5; }
                }
                """,
        // a recursion over a large array
        """
                final class C {
                    int x; int[] a;
                    /*@ helper model \\bigint sum(\\bigint n) {
                      @     return n <= 0 ? 0 : a[n - 1] + sum(n - 1); } @*/
                    //@ requires a != null && a.length == 256 && sum(a.length) == 7; ensures x == 7;
                    /*@ helper @*/ void m() {}
                }
                """,
        // a recursion over an array, and a loop that computes the minimum instead of the maximum
        """
                final class C {
                    int[] a;
                    /*@ helper model \\bigint max(\\bigint n) { return n <= 1 ? a[0]
                      @     : (a[n - 1] > max(n - 1) ? a[n - 1] : max(n - 1)); } @*/
                    //@ requires a != null && a.length > 0; ensures \\result == max(a.length);
                    //@ assignable \\strictly_nothing;
                    /*@ helper @*/ int m() {
                        int m = a[0];
                        /*@ loop_invariant 1 <= i && i <= a.length && m == max(i);
                          @ assignable \\strictly_nothing; decreases a.length - i; @*/
                        for (int i = 1; i < a.length; i++) { if (a[i] < m) { m = a[i]; } }
                        return m;
                    }
                }
                """,
        // a recursion that terminates only in the heap before the method call
        """
                final class C {
                    int x; /*@ nullable @*/ C next;
                    /*@ helper model boolean ok() {
                      @     return x > 0 && (next != null ==> next.ok()); } @*/
                    //@ ensures ok(); assignable next, x;
                    /*@ helper @*/ void set() { x = 1; next = null; }
                    //@ requires next == this; ensures x == 7;
                    /*@ helper @*/ void m() { set(); }
                }
                """,
        // a recursion whose argument is a bound variable
        """
                final class C {
                    /*@ helper static model boolean p(\\bigint n) {
                      @     return (\\forall \\bigint i; 0 <= i && i < n; p(i)); } @*/
                    //@ ensures p(n);
                    static void m(int n) {}
                }
                """,
        // a recursion with two recursive calls over a large array
        """
                final class C {
                    int[] a;
                    /*@ helper model \\bigint sum(\\bigint low, \\bigint high) {
                      @     return high <= low ? 0 : high == low + 1 ? a[low]
                      @         : sum(low, (low + high) / 2) + sum((low + high) / 2, high); } @*/
                    //@ requires a != null && a.length == 1000000 && sum(0, a.length) == 7;
                    //@ ensures false;
                    /*@ helper @*/ void m() {}
                }
                """,
        // a recursion whose value grows exponentially
        """
                final class C {
                    /*@ helper static model boolean p(\\bigint n, \\bigint k) {
                      @     return n <= 0 ? k > 3 : p(n - 1, k) && p(n - 1, k + 1); } @*/
                    //@ requires p(30, k); ensures k == 7;
                    static void m(int k) {}
                }
                """,
        // a recursion over a tree
        """
                final class C {
                    int x; /*@ nullable @*/ C left; /*@ nullable @*/ C right;
                    /*@ helper model \\bigint size() {
                      @     return 1 + (left == null ? 0 : left.size())
                      @              + (right == null ? 0 : right.size()); } @*/
                    //@ requires size() == 7; ensures x == 7;
                    /*@ helper @*/ void m() {}
                }
                """,
        // a recursion that replaces the arguments by other terms
        """
                final class C {
                    /*@ helper static model \\bigint gcd(\\bigint a, \\bigint b) {
                      @     return b == 0 ? a : gcd(b, a % b); } @*/
                    //@ requires gcd(a, b) == 4; ensures a == 7;
                    static void m(int a, int b) {}
                }
                """,
        // a recursion that collects the locations of a list
        """
                final class C {
                    int x; /*@ nullable @*/ C next;
                    /*@ helper model \\locset footprint() {
                      @     return \\set_union(this.*, next == null ? \\empty : next.footprint()); } @*/
                    //@ requires \\disjoint(footprint(), other.*); ensures x == 7;
                    /*@ helper @*/ void m(C other) {}
                }
                """,
        // two recursions over a tree, and a faulty method that ignores a subtree
        """
                final class C {
                    /*@ nullable @*/ C left; /*@ nullable @*/ C right; //@ ghost \\bigint height;
                    /*@ helper model boolean ok() {
                      @     return height >= 0
                      @         && (left != null ==> left.height < height && left.ok())
                      @         && (right != null ==> right.height < height && right.ok()); } @*/
                    /*@ helper model \\bigint size() {
                      @     return 1 + (left == null ? 0 : left.size())
                      @              + (right == null ? 0 : right.size()); } @*/
                    //@ requires ok(); ensures \\result == size(); measured_by height;
                    //@ assignable \\strictly_nothing;
                    /*@ helper @*/ int m() { return left == null ? 1 : 1 + left.m(); }
                }
                """,
        // an invariant that defines a ghost field by the ghost field of the next object
        """
                final class C {
                    int x; /*@ nullable @*/ C next; //@ ghost \\locset footprint;
                    //@ invariant x > 0;
                    /*@ invariant footprint
                      @     == \\set_union(this.*, next == null ? \\empty : next.footprint); @*/
                    /*@ invariant next != null
                      @     ==> \\invariant_for(next) && \\disjoint(this.*, next.footprint); @*/
                    //@ ensures \\result > 1; assignable \\strictly_nothing;
                    int m() { return next == null ? x : next.x; }
                }
                """,
        // a recursion in a quantified formula
        """
                final class C {
                    int[] a;
                    /*@ helper model \\bigint count(\\bigint n, \\bigint x) {
                      @     return n <= 0 ? 0 : count(n - 1, x) + (a[n - 1] == x ? 1 : 0); } @*/
                    //@ requires a != null && n > 0;
                    //@ requires (\\forall \\bigint x; 2 * count(n, x) <= n); ensures n == 7;
                    /*@ helper @*/ void m(int n) {}
                }
                """ })
    void proofSearchStops(String source, @TempDir Path dir) throws Exception {
        final Result result = prove(source, dir);
        assertFalse(result.closed());
        assertTrue(result.nodes() < MAX_STEPS, () -> result.nodes() + " nodes");
    }

    /** Tries to prove the contract of the method {@code m} of the class C. */
    private static Result prove(String source, Path dir) throws Exception {
        final Path file = Files.writeString(dir.resolve("C.java"), source);
        try (KeYEnvironment<?> env = KeYEnvironment.load(file)) {
            final var contract = env.getProofContracts().stream()
                    .filter(c -> c.getTarget() instanceof IProgramMethod pm
                            && pm.getName().equals("m"))
                    .findFirst().orElseThrow();
            final Proof proof = env.createProof(contract.createProofObl(env.getInitConfig()));
            final ProofStarter starter = new ProofStarter(false);
            starter.init(proof);
            starter.setMaxRuleApplications(MAX_STEPS);
            starter.start();
            return new Result(proof.closed(), proof.countNodes());
        }
    }
}
