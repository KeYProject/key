/** The assignable clause of a loop is evaluated in the state before the loop. */
public class LoopInvariants {

    int[] a;

    /*@ public normal_behavior
      @ requires a.length == 2;
      @ ensures a[0] == 5 && a[1] == \old(a[1]);
      @ diverges true;
      @ also
      @ public normal_behavior
      @ requires a.length == 2;
      @ ensures a[0] == 5 && a[1] == \old(a[1]);
      @*/
    public void conditionModifiesIndex() {
        int i = 0;
        /*@ loop_invariant 0 <= i && i <= 1 && (i == 1 ==> a[0] == 5);
          @ decreases 2 - i;
          @ assignable a[i];
          @*/
        while (i++ < 1) {
            a[i - 1] = 5;
        }
    }

    // The loop assigns a[1], but the assignable clause contains only a[0].
    /*@ public normal_behavior
      @ requires a.length == 2 && a[1] == 0;
      @ ensures a[1] == 0;
      @ diverges true;
      @ also
      @ public normal_behavior
      @ requires a.length == 2 && a[1] == 0;
      @ ensures a[1] == 0;
      @*/
    public void conditionModifiesIndexWrong() {
        int i = 0;
        /*@ loop_invariant 0 <= i && i <= 1 && a[0] == \old(a[0]);
          @ decreases 2 - i;
          @ assignable a[i];
          @*/
        while (i++ < 1) {
            a[i] = 5;
        }
    }
}
