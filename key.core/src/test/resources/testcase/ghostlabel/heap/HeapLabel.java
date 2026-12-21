final class HeapLabel {
    int x;

    /*@ normal_behaviour
      @ ensures \old(mid, this.x) == 1 && this.x == 2;
      @ assignable this.x;
      @*/
    void run() {
        x = 1;
        //@ mid:
        x = 2;
    }
}
