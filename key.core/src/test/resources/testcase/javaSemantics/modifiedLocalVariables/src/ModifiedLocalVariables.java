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

    /*@ public normal_behavior
      @ ensures \result == 1;
      @*/
    public int ghostVariable() {
        int i = 0;
        //@ ghost int g = 0;
        /*@ public normal_behavior
          @ ensures i == 1 && g == \before(g) + 1;
          @ assignable \nothing;
          @*/
        {
            i = 1;
            //@ set g = g + 1;
        }
        //@ assert g == 1;
        return i;
    }

    // The block increments g.
    public void ghostVariableWrong() {
        //@ ghost int g = 0;
        /*@ public normal_behavior
          @ ensures g == \before(g);
          @ assignable \nothing;
          @*/
        {
            //@ set g = g + 1;
        }
    }

    // The postcondition of the block contract does not contain g. The value of g is 1 after the
    // block.
    /*@ public normal_behavior
      @ ensures \result == 1;
      @*/
    public int unspecifiedGhostVariableWrong() {
        int i = 0;
        //@ ghost int g = 0;
        /*@ public normal_behavior
          @ ensures i == 1;
          @ assignable \nothing;
          @*/
        {
            i = 1;
            //@ set g = g + 1;
        }
        //@ assert g == 0;
        return i;
    }

    // The postcondition of the loop contract does not contain g. The value of g is 1 after the
    // loop.
    /*@ public normal_behavior
      @ ensures \result == 0;
      @*/
    public int loopContractWrong() {
        int i = 1;
        //@ ghost int g = 0;
        /*@ loop_contract public normal_behavior
          @ requires i >= 0;
          @ ensures i == 0;
          @ assignable \nothing;
          @ decreases i;
          @*/
        while (i > 0) {
            i--;
            //@ set g = g + 1;
        }
        //@ assert g == 0;
        return i;
    }

    /*@ public normal_behavior
      @ ensures \result == 3;
      @*/
    public int ghostVariableDeclaredInLoop() {
        int i = 0;
        /*@ loop_invariant 0 <= i && i <= 3;
          @ decreases 3 - i;
          @ assignable \nothing;
          @*/
        while (i < 3) {
            //@ ghost ModifiedLocalVariables g = null;
            //@ set g = this;
            i++;
            //@ assert g == this;
        }
        return i;
    }
}
