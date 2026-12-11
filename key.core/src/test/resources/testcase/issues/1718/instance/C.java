public class C {
    //@ ghost int g;

    /*@ public normal_behaviour
      @ requires true;
      @ ensures true;
      @*/
    public void test(int v) {
        //@ ghost int u = this.g + v;
    }
}
