final class UnmappedLabel {
    /*@ normal_behaviour
      @ ensures true;
      @ assignable \strictly_nothing;
      @*/
    void run() {
        //@ mark:
        int y = 0;
        //@ assert \old(mark, y) == 0;
    }
}
