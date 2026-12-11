package java.lang;

public final class Math {

    private Math() {}
    
    /*@ public normal_behavior
      @ requires y != 0;
      @ ensures (\exists \bigint q;
      @      q * (\bigint) y + (\bigint) \result == (\bigint) x
      @      && (y > 0 ==> (0 <= \result && \result < y))
      @      && (y < 0 ==> (y < \result && \result <= 0)));
      @ assignable \strictly_nothing;
      @ also public exceptional_behavior
      @ requires y == 0;
      @ signals_only ArithmeticException;
      @ assignable \nothing;
      @*/
    public static int floorMod(int x, int y);

    /*@ public normal_behavior
      @ requires y != 0;
      @ ensures (\exists \bigint q;
      @      q * (\bigint) y + (\bigint) \result == (\bigint) x
      @      && (y > 0 ==> (0 <= \result && \result < y))
      @      && (y < 0 ==> (y < \result && \result <= 0)));
      @ assignable \strictly_nothing;
      @ also public exceptional_behavior
      @ requires y == 0;
      @ signals_only ArithmeticException;
      @ assignable \nothing;
      @*/
    public static long floorMod(long x, long y);

    /*@ public normal_behavior
      @ requires y != 0;
      @ requires !(x == Integer.MIN_VALUE && y == -1);
      @ ensures (\exists \bigint r;
      @      (\bigint) x == (\bigint) \result * (\bigint) y + r
      @      && (y > 0 ==> (0 <= r && r < (\bigint) y))
      @      && (y < 0 ==> ((\bigint) y < r && r <= 0)));
      @ assignable \strictly_nothing;
      @ also public normal_behavior
      @ requires x == Integer.MIN_VALUE && y == -1;
      @ ensures \result == Integer.MIN_VALUE;
      @ assignable \strictly_nothing;
      @ also public exceptional_behavior
      @ requires y == 0;
      @ signals_only ArithmeticException;
      @ assignable \nothing;
      @*/
    public static int floorDiv(int x, int y);

    /*@ public normal_behavior
      @ requires y != 0;
      @ requires !(x == Long.MIN_VALUE && y == -1);
      @ ensures (\exists \bigint r;
      @      (\bigint) x == (\bigint) \result * (\bigint) y + r
      @      && (y > 0 ==> (0 <= r && r < (\bigint) y))
      @      && (y < 0 ==> ((\bigint) y < r && r <= 0)));
      @ assignable \strictly_nothing;
      @ also public normal_behavior
      @ requires x == Long.MIN_VALUE && y == -1;
      @ ensures \result == Long.MIN_VALUE;
      @ assignable \strictly_nothing;
      @ also public exceptional_behavior
      @ requires y == 0;
      @ signals_only ArithmeticException;
      @ assignable \nothing;
      @*/
    public static long floorDiv(long x, long y);

    /*@ public normal_behavior
      @ requires Integer.MIN_VALUE <= (\bigint) x + (\bigint) y
      @       && (\bigint) x + (\bigint) y <= Integer.MAX_VALUE;
      @ ensures \result == (\bigint) x + (\bigint) y;
      @ assignable \strictly_nothing;
      @ also public exceptional_behavior
      @ requires !(Integer.MIN_VALUE <= (\bigint) x + (\bigint) y
      @         && (\bigint) x + (\bigint) y <= Integer.MAX_VALUE);
      @ signals_only ArithmeticException;
      @ assignable \nothing;
      @*/
    public static int addExact(int x, int y);

    /*@ public normal_behavior
      @ requires Long.MIN_VALUE <= (\bigint) x + (\bigint) y
      @       && (\bigint) x + (\bigint) y <= Long.MAX_VALUE;
      @ ensures \result == (\bigint) x + (\bigint) y;
      @ assignable \strictly_nothing;
      @ also public exceptional_behavior
      @ requires !(Long.MIN_VALUE <= (\bigint) x + (\bigint) y
      @         && (\bigint) x + (\bigint) y <= Long.MAX_VALUE);
      @ signals_only ArithmeticException;
      @ assignable \nothing;
      @*/
    public static long addExact(long x, long y);

    /*@ public normal_behavior
      @ requires Integer.MIN_VALUE <= (\bigint) x - (\bigint) y
      @       && (\bigint) x - (\bigint) y <= Integer.MAX_VALUE;
      @ ensures \result == (\bigint) x - (\bigint) y;
      @ assignable \strictly_nothing;
      @ also public exceptional_behavior
      @ requires !(Integer.MIN_VALUE <= (\bigint) x - (\bigint) y
      @         && (\bigint) x - (\bigint) y <= Integer.MAX_VALUE);
      @ signals_only ArithmeticException;
      @ assignable \nothing;
      @*/
    public static int subtractExact(int x, int y);

    /*@ public normal_behavior
      @ requires Long.MIN_VALUE <= (\bigint) x - (\bigint) y
      @       && (\bigint) x - (\bigint) y <= Long.MAX_VALUE;
      @ ensures \result == (\bigint) x - (\bigint) y;
      @ assignable \strictly_nothing;
      @ also public exceptional_behavior
      @ requires !(Long.MIN_VALUE <= (\bigint) x - (\bigint) y
      @         && (\bigint) x - (\bigint) y <= Long.MAX_VALUE);
      @ signals_only ArithmeticException;
      @ assignable \nothing;
      @*/
    public static long subtractExact(long x, long y);

    /*@ public normal_behavior
      @ requires Integer.MIN_VALUE <= (\bigint) x * (\bigint) y
      @       && (\bigint) x * (\bigint) y <= Integer.MAX_VALUE;
      @ ensures \result == (\bigint) x * (\bigint) y;
      @ assignable \strictly_nothing;
      @ also public exceptional_behavior
      @ requires !(Integer.MIN_VALUE <= (\bigint) x * (\bigint) y
      @         && (\bigint) x * (\bigint) y <= Integer.MAX_VALUE);
      @ signals_only ArithmeticException;
      @ assignable \nothing;
      @*/
    public static int multiplyExact(int x, int y);

    /*@ public normal_behavior
      @ requires Long.MIN_VALUE <= (\bigint) x * (\bigint) y
      @       && (\bigint) x * (\bigint) y <= Long.MAX_VALUE;
      @ ensures \result == (\bigint) x * (\bigint) y;
      @ assignable \strictly_nothing;
      @ also public exceptional_behavior
      @ requires !(Long.MIN_VALUE <= (\bigint) x * (\bigint) y
      @         && (\bigint) x * (\bigint) y <= Long.MAX_VALUE);
      @ signals_only ArithmeticException;
      @ assignable \nothing;
      @*/
    public static long multiplyExact(long x, long y);

    /*@ public normal_behavior
      @ requires x != Integer.MIN_VALUE;
      @ ensures \result == -(\bigint) x;
      @ assignable \strictly_nothing;
      @ also public exceptional_behavior
      @ requires x == Integer.MIN_VALUE;
      @ signals_only ArithmeticException;
      @ assignable \nothing;
      @*/
    public static int negateExact(int x);

    /*@ public normal_behavior
      @ requires x != Long.MIN_VALUE;
      @ ensures \result == -(\bigint) x;
      @ assignable \strictly_nothing;
      @ also public exceptional_behavior
      @ requires x == Long.MIN_VALUE;
      @ signals_only ArithmeticException;
      @ assignable \nothing;
      @*/
    public static long negateExact(long x);

    /*@ public normal_behavior
      @ requires x != Integer.MAX_VALUE;
      @ ensures \result == (\bigint) x + 1;
      @ assignable \strictly_nothing;
      @ also public exceptional_behavior
      @ requires x == Integer.MAX_VALUE;
      @ signals_only ArithmeticException;
      @ assignable \nothing;
      @*/
    public static int incrementExact(int x);

    /*@ public normal_behavior
      @ requires x != Long.MAX_VALUE;
      @ ensures \result == (\bigint) x + 1;
      @ assignable \strictly_nothing;
      @ also public exceptional_behavior
      @ requires x == Long.MAX_VALUE;
      @ signals_only ArithmeticException;
      @ assignable \nothing;
      @*/
    public static long incrementExact(long x);

    /*@ public normal_behavior
      @ requires x != Integer.MIN_VALUE;
      @ ensures \result == (\bigint) x - 1;
      @ assignable \strictly_nothing;
      @ also public exceptional_behavior
      @ requires x == Integer.MIN_VALUE;
      @ signals_only ArithmeticException;
      @ assignable \nothing;
      @*/
    public static int decrementExact(int x);

    /*@ public normal_behavior
      @ requires x != Long.MIN_VALUE;
      @ ensures \result == (\bigint) x - 1;
      @ assignable \strictly_nothing;
      @ also public exceptional_behavior
      @ requires x == Long.MIN_VALUE;
      @ signals_only ArithmeticException;
      @ assignable \nothing;
      @*/
    public static long decrementExact(long x);

    /*@ public normal_behavior
      @ requires Integer.MIN_VALUE <= (\bigint) x && (\bigint) x <= Integer.MAX_VALUE;
      @ ensures \result == (\bigint) x;
      @ assignable \strictly_nothing;
      @ also public exceptional_behavior
      @ requires !(Integer.MIN_VALUE <= (\bigint) x && (\bigint) x <= Integer.MAX_VALUE);
      @ signals_only ArithmeticException;
      @ assignable \nothing;
      @*/
    public static int toIntExact(long x);

    public static final double PI = 3.14159265358979323846;
    public static final double E = 2.7182818284590452354;

    public static double toRadians(double angdeg) {
        return angdeg / 180.0 * PI;
    }

    public static double toDegrees(double angrad) {
        return angrad * 180.0 / PI;
    }

    public static int abs(int a) {
        return (a < 0) ? -a : a;
    }

    public static long abs(long a) {
        return (a < 0) ? -a : a;
    }

    /*@ public normal_behaviour
      @  ensures a <= 0.0d ==> \result == 0.0d - a;
      @  ensures a > 0.0d ==> \result == a;
      @  assignable \strictly_nothing;
      @  // no_state  // for future use
      @*/
    public static double abs(double a) {
        return (a <= 0.0D) ? 0.0D - a : a;
    }

    public static float abs(float a) {
        return (a <= 0.0F) ? 0.0F - a : a;
    }

    public static int min(int a, int b) {
        return (a <= b) ? a : b;
    }

    public static long min(long a, long b) {
        return (a <= b) ? a : b;
    }

    public static double min(double a, double b) {
        if (a != a)
            return a;
        // For zero operands, prefer negative zero (whose reciprocal is negative infinity).
        if (a == 0.0d && b == 0.0d && 1.0d / b < 0.0d)
            return b;
        return (a <= b) ? a : b;
    }

    public static float min(float a, float b) {
        if (a != a)
            return a;
        // For zero operands, prefer negative zero (whose reciprocal is negative infinity).
        if (a == 0.0f && b == 0.0f && 1.0f / b < 0.0f)
            return b;
        return (a <= b) ? a : b;
    }

    public static int max(int a, int b) {
        return (a >= b) ? a : b;
    }

    public static long max(long a, long b) {
        return (a >= b) ? a : b;
    }

    public static double max(double a, double b) {
        if (a != a)
            return a;
        // For zero operands, prefer positive zero if a is negative zero.
        if (a == 0.0d && b == 0.0d && 1.0d / a < 0.0d)
            return b;
        return (a >= b) ? a : b;
    }

    public static float max(float a, float b) {
        if (a != a)
            return a;
        // For zero operands, prefer positive zero if a is negative zero.
        if (a == 0.0f && b == 0.0f && 1.0f / a < 0.0f)
            return b;
        return (a >= b) ? a : b;
    }

    public static double sin(double d);
    public static double asin(double d);
    public static double cos(double d);
    public static double acos(double d);
    public static double tan(double d);
    public static double atan2(double a, double b);
    public static double sqrt(double d);
    public static double pow(double a , double b);
    public static double exp(double a);
    public static double atan(double a);

    public static double random();
}
