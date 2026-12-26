final class Client {
    int x;

    /*@ normal_behaviour
      @ ensures \old(mid, this.x) == 1;
      @ ensures this.x == \old(mid, this.x) + 1;
      @ assignable this.x;
      @*/
    void callee() {
        x = 1;
        //@ mid:
        x = 2;
    }

    /*@ normal_behaviour
      @ ensures this.x == 2;
      @ assignable this.x;
      @*/
    void caller() {
        callee();
    }

    void inlineCallee() {
        int y = 0;
        //@ mark:
        y = 10;
        //@ assert \old(mark, y) == 0 && y == 10;
    }

    /*@ normal_behaviour
      @ ensures true;
      @ assignable \strictly_nothing;
      @*/
    void inlineCaller() {
        inlineCallee();
    }
}
