public class B {
    //@ ghost int g;

    /*@ public normal_behaviour
      @ requires true;
      @ ensures true;
      @*/
    public static void test(int v) {
        //@ ghost int u = this.g + v;
    }
}
