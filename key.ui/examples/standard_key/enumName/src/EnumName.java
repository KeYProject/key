/**
 * Calls of the method {@code name()} of an enum, whose result has type {@code String}.
 */
public class EnumName {
    enum Kind {
        A, B
    }

    /*@ public behavior
      @ requires k != null;
      @ ensures \result;
      @ signals_only Throwable;
      @ signals (Throwable t) true;
      @ diverges true;
      @*/
    public static boolean isString(Kind k) {
        Object o = k.name();
        return o == null || o instanceof String;
    }

    /*@ public behavior
      @ requires k != null;
      @ ensures \result >= 0;
      @ signals_only Throwable;
      @ signals (Throwable t) true;
      @ diverges true;
      @*/
    public static int length(Kind k) {
        String s = k.name();
        return s == null ? 0 : s.length();
    }

    /*@ public behavior
      @ requires k != null;
      @ ensures \result;
      @ signals_only Throwable;
      @ signals (Throwable t) true;
      @ diverges true;
      @*/
    public static boolean isKindWrong(Kind k) {
        Object o = k.name();
        return o == null || o instanceof Kind;
    }
}
