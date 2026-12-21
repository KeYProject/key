final class LocalLabel {
    /*@ normal_behaviour
      @ ensures true;
      @ assignable \strictly_nothing;
      @*/
    void run() {
        int y = 0;
        //@ mark:
        y = 10;
        //@ assert \old(mark, y) == 0 && y == 10;
    }
}
