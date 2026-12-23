/**
 * Switch statements with a selector expression of type String (JLS 14.11.1.2, 14.11.3).
 */
public class SwitchString {

    static final String A = "a";

    /*@ public normal_behavior
      @ requires \string_equal(s, "a");
      @ ensures \result == 1;
      @*/
    public static int equalContent(String s) {
        switch (s) {
            case "a": return 1;
            default: return 2;
        }
    }

    /*@ public normal_behavior
      @ requires s != "a";
      @ ensures \result == 2;
      @*/
    public static int otherObjectWrong(String s) {
        switch (s) {
            case "a": return 1;
            default: return 2;
        }
    }

    /*@ public normal_behavior
      @ ensures \result == 1;
      @*/
    public static int newObject() {
        switch (new String("a")) {
            case "a": return 1;
            default: return 2;
        }
    }

    /*@ public normal_behavior
      @ requires \string_equal(s, "a");
      @ ensures \result == 1;
      @*/
    public static int constantVariable(String s) {
        switch (s) {
            case A: return 1;
            default: return 2;
        }
    }

    /*@ public normal_behavior
      @ requires !\string_equal(s, "a") && !\string_equal(s, "c");
      @ ensures \result == 6;
      @*/
    public static int fallThrough(String s) {
        int r = 0;
        switch (s) {
            case "a": r = 1; break;
            default: r = 2;
            case "c": r = r + 4;
        }
        return r;
    }

    /*@ public exceptional_behavior
      @ requires s == null;
      @ signals (NullPointerException e) true;
      @ signals_only NullPointerException;
      @*/
    public static int nullSelector(/*@ nullable @*/ String s) {
        switch (s) {
            case "a": return 1;
            default: return 2;
        }
    }
}
