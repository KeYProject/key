final class ParameterLabel {
    /*@ normal_behaviour
      @ requires p == 0;
      @ ensures \old(mark, p) == 0;
      @ assignable \strictly_nothing;
      @*/
    void run(int p) {
        //@ mark:
        p = 5;
    }
}
