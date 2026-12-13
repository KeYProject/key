final class AtHeapBad {
    int x;

    /*@ normal_behaviour
      @ ensures \at(this.x, 42) == this.x;
      @ assignable \strictly_nothing;
      @*/
    void read() {
    }
}
