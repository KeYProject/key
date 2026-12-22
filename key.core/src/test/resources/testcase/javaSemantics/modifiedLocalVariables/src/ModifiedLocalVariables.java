/** Local variables that a loop or block with a specification modifies. */
public class ModifiedLocalVariables {

    int[] a;

    /*@ public normal_behavior
      @ requires a.length == 2;
      @ ensures a[0] == 5 && a[1] == \old(a[1]);
      @*/
    public void parenthesizedVariable() {
        int i = 0;
        int n = 1;
        /*@ loop_invariant 0 <= n && n <= 1 && (n == 1 ==> i == 0) && (n == 0 ==> a[0] == 5);
          @ decreases n;
          @ assignable a[i];
          @*/
        while (n > 0) {
            a[i] = 5;
            (i) = 1;
            n--;
        }
    }

    // The result is 7.
    /*@ public normal_behavior
      @ ensures \result == 0;
      @*/
    public int parenthesizedVariableWrong() {
        int i = 0;
        int n = 3;
        /*@ loop_invariant 0 <= n;
          @ decreases n;
          @ assignable \nothing;
          @*/
        while (n > 0) {
            (i) = 7;
            n--;
        }
        return i;
    }
}
