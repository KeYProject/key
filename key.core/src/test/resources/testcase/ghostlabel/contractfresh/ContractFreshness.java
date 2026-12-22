final class ContractFreshness {
    int x;

    /*@ normal_behaviour
      @ ensures \old(mid, this.x) == v && this.x == v;
      @ assignable this.x;
      @*/
    void set(int v) {
        this.x = v;
        //@ mid:
    }

    /*@ normal_behaviour
      @ ensures true;
      @ assignable \everything;
      @*/
    void badAssert() {
        set(1);
        set(2);
        //@ assert this.x == 3;
    }
}
