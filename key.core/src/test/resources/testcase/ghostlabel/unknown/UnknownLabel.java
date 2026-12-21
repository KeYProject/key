final class UnknownLabel {
    int x;

    /*@ normal_behaviour
      @ ensures \old(missing, this.x) == this.x;
      @ assignable \strictly_nothing;
      @*/
    void run() {
    }
}
