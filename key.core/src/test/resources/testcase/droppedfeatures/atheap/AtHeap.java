final class AtHeap {
    int x;

    /*@ normal_behaviour
      @ ensures \at(this.x, \dl_heap()) == this.x;
      @ assignable \strictly_nothing;
      @*/
    void read() {
    }
}
