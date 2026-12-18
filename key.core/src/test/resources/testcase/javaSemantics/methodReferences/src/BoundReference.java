/** A bound method reference checks its receiver at creation time (JLS 15.13.3). */
public class BoundReference {
    interface Getter {
        int get();
    }

    /*@ public normal_behavior
      @ ensures \result;
      @ also
      @ public normal_behavior
      @ ensures !\result;
      @*/
    public static boolean nullReceiver() {
        String s = null;
        try {
            Getter getter = s::length;
            return false;
        } catch (NullPointerException e) {
            return true;
        }
    }
}
