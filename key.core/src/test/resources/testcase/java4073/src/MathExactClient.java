/**
 * Calls the integer arithmetic methods of {@link Math} and {@link Long} from JavaRedux so that
 * their contracts can be exercised by proof search.
 */
public final class MathExactClient {

    private MathExactClient() {}

    // ---------------------------------------------------------------- Math: *Exact (int)

    /*@ public normal_behavior
      @ requires Integer.MIN_VALUE <= (\bigint) x + (\bigint) y
      @       && (\bigint) x + (\bigint) y <= Integer.MAX_VALUE;
      @ ensures \result == (\bigint) x + (\bigint) y;
      @ assignable \nothing;
      @*/
    public static int addExactInt(int x, int y) {
        return Math.addExact(x, y);
    }

    /*@ public exceptional_behavior
      @ requires !(Integer.MIN_VALUE <= (\bigint) x + (\bigint) y
      @         && (\bigint) x + (\bigint) y <= Integer.MAX_VALUE);
      @ signals_only ArithmeticException;
      @ assignable \nothing;
      @*/
    public static void addExactIntOverflow(int x, int y) {
        Math.addExact(x, y);
    }

    /*@ public normal_behavior
      @ requires Integer.MIN_VALUE <= (\bigint) x - (\bigint) y
      @       && (\bigint) x - (\bigint) y <= Integer.MAX_VALUE;
      @ ensures \result == (\bigint) x - (\bigint) y;
      @ assignable \nothing;
      @*/
    public static int subtractExactInt(int x, int y) {
        return Math.subtractExact(x, y);
    }

    /*@ public exceptional_behavior
      @ requires !(Integer.MIN_VALUE <= (\bigint) x - (\bigint) y
      @         && (\bigint) x - (\bigint) y <= Integer.MAX_VALUE);
      @ signals_only ArithmeticException;
      @ assignable \nothing;
      @*/
    public static void subtractExactIntOverflow(int x, int y) {
        Math.subtractExact(x, y);
    }

    /*@ public normal_behavior
      @ requires Integer.MIN_VALUE <= (\bigint) x * (\bigint) y
      @       && (\bigint) x * (\bigint) y <= Integer.MAX_VALUE;
      @ ensures \result == (\bigint) x * (\bigint) y;
      @ assignable \nothing;
      @*/
    public static int multiplyExactInt(int x, int y) {
        return Math.multiplyExact(x, y);
    }

    /*@ public exceptional_behavior
      @ requires !(Integer.MIN_VALUE <= (\bigint) x * (\bigint) y
      @         && (\bigint) x * (\bigint) y <= Integer.MAX_VALUE);
      @ signals_only ArithmeticException;
      @ assignable \nothing;
      @*/
    public static void multiplyExactIntOverflow(int x, int y) {
        Math.multiplyExact(x, y);
    }

    /*@ public normal_behavior
      @ requires x != Integer.MIN_VALUE;
      @ ensures \result == -(\bigint) x;
      @ assignable \nothing;
      @*/
    public static int negateExactInt(int x) {
        return Math.negateExact(x);
    }

    /*@ public exceptional_behavior
      @ requires x == Integer.MIN_VALUE;
      @ signals_only ArithmeticException;
      @ assignable \nothing;
      @*/
    public static void negateExactIntOverflow(int x) {
        Math.negateExact(x);
    }

    /*@ public normal_behavior
      @ requires x != Integer.MAX_VALUE;
      @ ensures \result == (\bigint) x + 1;
      @ assignable \nothing;
      @*/
    public static int incrementExactInt(int x) {
        return Math.incrementExact(x);
    }

    /*@ public exceptional_behavior
      @ requires x == Integer.MAX_VALUE;
      @ signals_only ArithmeticException;
      @ assignable \nothing;
      @*/
    public static void incrementExactIntOverflow(int x) {
        Math.incrementExact(x);
    }

    /*@ public normal_behavior
      @ requires x != Integer.MIN_VALUE;
      @ ensures \result == (\bigint) x - 1;
      @ assignable \nothing;
      @*/
    public static int decrementExactInt(int x) {
        return Math.decrementExact(x);
    }

    /*@ public exceptional_behavior
      @ requires x == Integer.MIN_VALUE;
      @ signals_only ArithmeticException;
      @ assignable \nothing;
      @*/
    public static void decrementExactIntOverflow(int x) {
        Math.decrementExact(x);
    }

    /*@ public normal_behavior
      @ requires Integer.MIN_VALUE <= (\bigint) x && (\bigint) x <= Integer.MAX_VALUE;
      @ ensures \result == (\bigint) x;
      @ assignable \nothing;
      @*/
    public static int toIntExact(long x) {
        return Math.toIntExact(x);
    }

    /*@ public exceptional_behavior
      @ requires !(Integer.MIN_VALUE <= (\bigint) x && (\bigint) x <= Integer.MAX_VALUE);
      @ signals_only ArithmeticException;
      @ assignable \nothing;
      @*/
    public static void toIntExactOverflow(long x) {
        Math.toIntExact(x);
    }

    // ---------------------------------------------------------------- Math: *Exact (long)

    /*@ public normal_behavior
      @ requires Long.MIN_VALUE <= (\bigint) x + (\bigint) y
      @       && (\bigint) x + (\bigint) y <= Long.MAX_VALUE;
      @ ensures \result == (\bigint) x + (\bigint) y;
      @ assignable \nothing;
      @*/
    public static long addExactLong(long x, long y) {
        return Math.addExact(x, y);
    }

    /*@ public exceptional_behavior
      @ requires !(Long.MIN_VALUE <= (\bigint) x + (\bigint) y
      @         && (\bigint) x + (\bigint) y <= Long.MAX_VALUE);
      @ signals_only ArithmeticException;
      @ assignable \nothing;
      @*/
    public static void addExactLongOverflow(long x, long y) {
        Math.addExact(x, y);
    }

    /*@ public normal_behavior
      @ requires Long.MIN_VALUE <= (\bigint) x - (\bigint) y
      @       && (\bigint) x - (\bigint) y <= Long.MAX_VALUE;
      @ ensures \result == (\bigint) x - (\bigint) y;
      @ assignable \nothing;
      @*/
    public static long subtractExactLong(long x, long y) {
        return Math.subtractExact(x, y);
    }

    /*@ public exceptional_behavior
      @ requires !(Long.MIN_VALUE <= (\bigint) x - (\bigint) y
      @         && (\bigint) x - (\bigint) y <= Long.MAX_VALUE);
      @ signals_only ArithmeticException;
      @ assignable \nothing;
      @*/
    public static void subtractExactLongOverflow(long x, long y) {
        Math.subtractExact(x, y);
    }

    /*@ public normal_behavior
      @ requires Long.MIN_VALUE <= (\bigint) x * (\bigint) y
      @       && (\bigint) x * (\bigint) y <= Long.MAX_VALUE;
      @ ensures \result == (\bigint) x * (\bigint) y;
      @ assignable \nothing;
      @*/
    public static long multiplyExactLong(long x, long y) {
        return Math.multiplyExact(x, y);
    }

    /*@ public exceptional_behavior
      @ requires !(Long.MIN_VALUE <= (\bigint) x * (\bigint) y
      @         && (\bigint) x * (\bigint) y <= Long.MAX_VALUE);
      @ signals_only ArithmeticException;
      @ assignable \nothing;
      @*/
    public static void multiplyExactLongOverflow(long x, long y) {
        Math.multiplyExact(x, y);
    }

    /*@ public normal_behavior
      @ requires x != Long.MIN_VALUE;
      @ ensures \result == -(\bigint) x;
      @ assignable \nothing;
      @*/
    public static long negateExactLong(long x) {
        return Math.negateExact(x);
    }

    /*@ public exceptional_behavior
      @ requires x == Long.MIN_VALUE;
      @ signals_only ArithmeticException;
      @ assignable \nothing;
      @*/
    public static void negateExactLongOverflow(long x) {
        Math.negateExact(x);
    }

    /*@ public normal_behavior
      @ requires x != Long.MAX_VALUE;
      @ ensures \result == (\bigint) x + 1;
      @ assignable \nothing;
      @*/
    public static long incrementExactLong(long x) {
        return Math.incrementExact(x);
    }

    /*@ public exceptional_behavior
      @ requires x == Long.MAX_VALUE;
      @ signals_only ArithmeticException;
      @ assignable \nothing;
      @*/
    public static void incrementExactLongOverflow(long x) {
        Math.incrementExact(x);
    }

    /*@ public normal_behavior
      @ requires x != Long.MIN_VALUE;
      @ ensures \result == (\bigint) x - 1;
      @ assignable \nothing;
      @*/
    public static long decrementExactLong(long x) {
        return Math.decrementExact(x);
    }

    /*@ public exceptional_behavior
      @ requires x == Long.MIN_VALUE;
      @ signals_only ArithmeticException;
      @ assignable \nothing;
      @*/
    public static void decrementExactLongOverflow(long x) {
        Math.decrementExact(x);
    }

    // ---------------------------------------------------------------- Math: floorDiv / floorMod

    /*@ public normal_behavior
      @ requires y != 0;
      @ requires !(x == Integer.MIN_VALUE && y == -1);
      @ ensures (\exists \bigint r;
      @      (\bigint) x == (\bigint) \result * (\bigint) y + r
      @      && (y > 0 ==> (0 <= r && r < (\bigint) y))
      @      && (y < 0 ==> ((\bigint) y < r && r <= 0)));
      @ assignable \nothing;
      @*/
    public static int floorDivInt(int x, int y) {
        return Math.floorDiv(x, y);
    }

    /*@ public exceptional_behavior
      @ requires y == 0;
      @ signals_only ArithmeticException;
      @ assignable \nothing;
      @*/
    public static void floorDivIntByZero(int x, int y) {
        Math.floorDiv(x, y);
    }

    /*@ public normal_behavior
      @ requires y != 0;
      @ requires !(x == Long.MIN_VALUE && y == -1);
      @ ensures (\exists \bigint r;
      @      (\bigint) x == (\bigint) \result * (\bigint) y + r
      @      && (y > 0 ==> (0 <= r && r < (\bigint) y))
      @      && (y < 0 ==> ((\bigint) y < r && r <= 0)));
      @ assignable \nothing;
      @*/
    public static long floorDivLong(long x, long y) {
        return Math.floorDiv(x, y);
    }

    /*@ public exceptional_behavior
      @ requires y == 0;
      @ signals_only ArithmeticException;
      @ assignable \nothing;
      @*/
    public static void floorDivLongByZero(long x, long y) {
        Math.floorDiv(x, y);
    }

    /*@ public normal_behavior
      @ requires y != 0;
      @ ensures (y > 0 ==> (0 <= \result && \result < y))
      @      && (y < 0 ==> (y < \result && \result <= 0));
      @ assignable \nothing;
      @*/
    public static int floorModInt(int x, int y) {
        return Math.floorMod(x, y);
    }

    /*@ public exceptional_behavior
      @ requires y == 0;
      @ signals_only ArithmeticException;
      @ assignable \nothing;
      @*/
    public static void floorModIntByZero(int x, int y) {
        Math.floorMod(x, y);
    }

    /*@ public normal_behavior
      @ requires y != 0;
      @ ensures (y > 0 ==> (0 <= \result && \result < y))
      @      && (y < 0 ==> (y < \result && \result <= 0));
      @ assignable \nothing;
      @*/
    public static long floorModLong(long x, long y) {
        return Math.floorMod(x, y);
    }

    /*@ public exceptional_behavior
      @ requires y == 0;
      @ signals_only ArithmeticException;
      @ assignable \nothing;
      @*/
    public static void floorModLongByZero(long x, long y) {
        Math.floorMod(x, y);
    }

    // ---------------------------------------------------------------- Long: compare / signum

    /*@ public normal_behavior
      @ ensures x < y ==> \result < 0;
      @ ensures x == y ==> \result == 0;
      @ ensures x > y ==> \result > 0;
      @ assignable \nothing;
      @*/
    public static int compareLong(long x, long y) {
        return Long.compare(x, y);
    }

    /*@ public normal_behavior
      @ ensures x < 0 ==> \result == -1;
      @ ensures x == 0 ==> \result == 0;
      @ ensures x > 0 ==> \result == 1;
      @ assignable \nothing;
      @*/
    public static int signumLong(long x) {
        return Long.signum(x);
    }

    // ---------------------------------------------------------------- concrete witnesses
    // Concrete values are pinned in the specification and passed through parameters, so that the
    // same client can be proved under both default and Java integer semantics. Program literals
    // would leave range well-definedness goals open under Java semantics.

    /*@ public normal_behavior
      @ requires (\bigint) x == 3 && (\bigint) y == 4;
      @ ensures \result == 12;
      @ assignable \nothing;
      @*/
    public static long multiplyLongWitness(long x, long y) {
        return Math.multiplyExact(x, y);
    }

    /*@ public normal_behavior
      @ requires x == Integer.MAX_VALUE && y == 0;
      @ ensures \result == Integer.MAX_VALUE;
      @ assignable \nothing;
      @*/
    public static int addExactMaxWitness(int x, int y) {
        return Math.addExact(x, y);
    }

    /*@ public normal_behavior
      @ requires x == Integer.MIN_VALUE && y == 0;
      @ ensures \result == Integer.MIN_VALUE;
      @ assignable \nothing;
      @*/
    public static int addExactMinWitness(int x, int y) {
        return Math.addExact(x, y);
    }

    /*@ public normal_behavior
      @ requires x == Integer.MAX_VALUE && y == 0;
      @ ensures \result == Integer.MAX_VALUE;
      @ assignable \nothing;
      @*/
    public static int subtractExactMaxWitness(int x, int y) {
        return Math.subtractExact(x, y);
    }

    /*@ public normal_behavior
      @ requires x == Integer.MIN_VALUE && y == 0;
      @ ensures \result == Integer.MIN_VALUE;
      @ assignable \nothing;
      @*/
    public static int subtractExactMinWitness(int x, int y) {
        return Math.subtractExact(x, y);
    }

    /*@ public normal_behavior
      @ requires x == Integer.MAX_VALUE && y == 1;
      @ ensures \result == Integer.MAX_VALUE;
      @ assignable \nothing;
      @*/
    public static int multiplyExactMaxWitness(int x, int y) {
        return Math.multiplyExact(x, y);
    }

    /*@ public normal_behavior
      @ requires x == Integer.MIN_VALUE && y == 1;
      @ ensures \result == Integer.MIN_VALUE;
      @ assignable \nothing;
      @*/
    public static int multiplyExactMinWitness(int x, int y) {
        return Math.multiplyExact(x, y);
    }

    /*@ public normal_behavior
      @ requires x == -2147483647;
      @ ensures \result == Integer.MAX_VALUE;
      @ assignable \nothing;
      @*/
    public static int negateExactEdgeWitness(int x) {
        return Math.negateExact(x);
    }

    /*@ public normal_behavior
      @ requires x == -1;
      @ ensures \result == 1;
      @ assignable \nothing;
      @*/
    public static int negateExactSimpleWitness(int x) {
        return Math.negateExact(x);
    }

    /*@ public normal_behavior
      @ requires x == 2147483646;
      @ ensures \result == Integer.MAX_VALUE;
      @ assignable \nothing;
      @*/
    public static int incrementExactEdgeWitness(int x) {
        return Math.incrementExact(x);
    }

    /*@ public normal_behavior
      @ requires x == -2147483647;
      @ ensures \result == Integer.MIN_VALUE;
      @ assignable \nothing;
      @*/
    public static int decrementExactEdgeWitness(int x) {
        return Math.decrementExact(x);
    }

    /*@ public normal_behavior
      @ requires x == Integer.MIN_VALUE;
      @ ensures \result == Integer.MIN_VALUE;
      @ assignable \nothing;
      @*/
    public static int toIntExactMinWitness(long x) {
        return Math.toIntExact(x);
    }

    /*@ public normal_behavior
      @ requires x == Integer.MAX_VALUE;
      @ ensures \result == Integer.MAX_VALUE;
      @ assignable \nothing;
      @*/
    public static int toIntExactMaxWitness(long x) {
        return Math.toIntExact(x);
    }

    /*@ public exceptional_behavior
      @ requires x == Integer.MAX_VALUE + 1;
      @ signals_only ArithmeticException;
      @ assignable \nothing;
      @*/
    public static void toIntExactAboveMaxWitness(long x) {
        Math.toIntExact(x);
    }

    /*@ public exceptional_behavior
      @ requires x == Integer.MIN_VALUE - 1;
      @ signals_only ArithmeticException;
      @ assignable \nothing;
      @*/
    public static void toIntExactBelowMinWitness(long x) {
        Math.toIntExact(x);
    }

    /*@ public normal_behavior
      @ requires x == -7 && y == 2;
      @ ensures \result == -4;
      @ assignable \nothing;
      @*/
    public static int floorDivWitness(int x, int y) {
        return Math.floorDiv(x, y);
    }

    /*@ public normal_behavior
      @ requires x == 7 && y == -2;
      @ ensures \result == -4;
      @ assignable \nothing;
      @*/
    public static int floorDivNegativeDivisorWitness(int x, int y) {
        return Math.floorDiv(x, y);
    }

    /*@ public normal_behavior
      @ requires x == -7 && y == 2;
      @ ensures \result == 1;
      @ assignable \nothing;
      @*/
    public static int floorModWitness(int x, int y) {
        return Math.floorMod(x, y);
    }

    /*@ public normal_behavior
      @ requires x == 7 && y == -2;
      @ ensures \result == -1;
      @ assignable \nothing;
      @*/
    public static int floorModNegativeDivisorWitness(int x, int y) {
        return Math.floorMod(x, y);
    }

    /*@ public normal_behavior
      @ requires x == 4 && y == 3;
      @ ensures \result == 1;
      @ assignable \nothing;
      @*/
    public static int floorModPositiveWitness(int x, int y) {
        return Math.floorMod(x, y);
    }

    /*@ public normal_behavior
      @ requires x == -4 && y == 3;
      @ ensures \result == 2;
      @ assignable \nothing;
      @*/
    public static int floorModNegativeDividendWitness(int x, int y) {
        return Math.floorMod(x, y);
    }

    /*@ public normal_behavior
      @ requires x == 4 && y == -3;
      @ ensures \result == -2;
      @ assignable \nothing;
      @*/
    public static int floorModPositiveDividendNegativeDivisorWitness(int x, int y) {
        return Math.floorMod(x, y);
    }

    /*@ public normal_behavior
      @ requires x == -4 && y == -3;
      @ ensures \result == -1;
      @ assignable \nothing;
      @*/
    public static int floorModBothNegativeWitness(int x, int y) {
        return Math.floorMod(x, y);
    }

    /*@ public normal_behavior
      @ requires (\bigint) x == -7 && (\bigint) y == 2;
      @ ensures \result == -4;
      @ assignable \nothing;
      @*/
    public static long floorDivLongWitness(long x, long y) {
        return Math.floorDiv(x, y);
    }

    /*@ public normal_behavior
      @ requires (\bigint) x == 7 && (\bigint) y == -2;
      @ ensures \result == -4;
      @ assignable \nothing;
      @*/
    public static long floorDivLongNegativeDivisorWitness(long x, long y) {
        return Math.floorDiv(x, y);
    }

    /*@ public normal_behavior
      @ requires (\bigint) x == -7 && (\bigint) y == 2;
      @ ensures \result == 1;
      @ assignable \nothing;
      @*/
    public static long floorModLongWitness(long x, long y) {
        return Math.floorMod(x, y);
    }

    /*@ public normal_behavior
      @ requires (\bigint) x == 7 && (\bigint) y == -2;
      @ ensures \result == -1;
      @ assignable \nothing;
      @*/
    public static long floorModLongNegativeDivisorWitness(long x, long y) {
        return Math.floorMod(x, y);
    }

    /*@ public normal_behavior
      @ requires (\bigint) x == 4 && (\bigint) y == 3;
      @ ensures \result == 1;
      @ assignable \nothing;
      @*/
    public static long floorModLongPositiveWitness(long x, long y) {
        return Math.floorMod(x, y);
    }

    /*@ public normal_behavior
      @ requires (\bigint) x == -4 && (\bigint) y == 3;
      @ ensures \result == 2;
      @ assignable \nothing;
      @*/
    public static long floorModLongNegativeDividendWitness(long x, long y) {
        return Math.floorMod(x, y);
    }

    /*@ public normal_behavior
      @ requires (\bigint) x == 4 && (\bigint) y == -3;
      @ ensures \result == -2;
      @ assignable \nothing;
      @*/
    public static long floorModLongPositiveDividendNegativeDivisorWitness(long x, long y) {
        return Math.floorMod(x, y);
    }

    /*@ public normal_behavior
      @ requires (\bigint) x == -4 && (\bigint) y == -3;
      @ ensures \result == -1;
      @ assignable \nothing;
      @*/
    public static long floorModLongBothNegativeWitness(long x, long y) {
        return Math.floorMod(x, y);
    }

    /*@ public normal_behavior
      @ requires x == Integer.MIN_VALUE && y == -1;
      @ ensures \result == Integer.MIN_VALUE;
      @ assignable \nothing;
      @*/
    public static int floorDivMinWitness(int x, int y) {
        return Math.floorDiv(x, y);
    }

    /*@ public normal_behavior
      @ requires x == Integer.MIN_VALUE && y == -1;
      @ ensures \result == 0;
      @ assignable \nothing;
      @*/
    public static int floorModMinWitness(int x, int y) {
        return Math.floorMod(x, y);
    }

    /*@ public normal_behavior
      @ requires x == Long.MIN_VALUE && y == -1;
      @ ensures \result == Long.MIN_VALUE;
      @ assignable \nothing;
      @*/
    public static long floorDivLongMinWitness(long x, long y) {
        return Math.floorDiv(x, y);
    }

    /*@ public normal_behavior
      @ requires x == Long.MIN_VALUE && y == -1;
      @ ensures \result == 0;
      @ assignable \nothing;
      @*/
    public static long floorModLongMinWitness(long x, long y) {
        return Math.floorMod(x, y);
    }

    /*@ public normal_behavior
      @ requires x == 1 && y == 2;
      @ ensures \result < 0;
      @ assignable \nothing;
      @*/
    public static int compareWitness(long x, long y) {
        return Long.compare(x, y);
    }

    /*@ public normal_behavior
      @ requires x == 2 && y == 1;
      @ ensures \result > 0;
      @ assignable \nothing;
      @*/
    public static int compareGreaterWitness(long x, long y) {
        return Long.compare(x, y);
    }

    /*@ public normal_behavior
      @ requires x == 7 && y == 7;
      @ ensures \result == 0;
      @ assignable \nothing;
      @*/
    public static int compareEqualWitness(long x, long y) {
        return Long.compare(x, y);
    }

    /*@ public normal_behavior
      @ requires x == -1 && y == 0;
      @ ensures \result < 0;
      @ assignable \nothing;
      @*/
    public static int compareCrossSignWitness(long x, long y) {
        return Long.compare(x, y);
    }

    /*@ public normal_behavior
      @ requires x == -5;
      @ ensures \result == -1;
      @ assignable \nothing;
      @*/
    public static int signumWitness(long x) {
        return Long.signum(x);
    }

    /*@ public normal_behavior
      @ requires x == 5;
      @ ensures \result == 1;
      @ assignable \nothing;
      @*/
    public static int signumPositiveWitness(long x) {
        return Long.signum(x);
    }

    /*@ public normal_behavior
      @ requires x == Long.MIN_VALUE;
      @ ensures \result == -1;
      @ assignable \nothing;
      @*/
    public static int signumMinWitness(long x) {
        return Long.signum(x);
    }

    /*@ public normal_behavior
      @ requires x == 0;
      @ ensures \result == 0;
      @ assignable \nothing;
      @*/
    public static int signumZeroWitness(long x) {
        return Long.signum(x);
    }
}

