class RefiningBlock {
    /*@ normal_behavior
      @ requires i >= 0;
      @*/
    void m(int i) {
        int j = 0;
        //@ refining
        //@ ensures j >= 11;
        //@ begin
        j = i + 10;
        j++;
        //@ end
    }
}
