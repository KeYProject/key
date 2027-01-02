final class Transparent {
    int x;

    /*@ normal_behaviour
      @ ensures this.x == 2;
      @ assignable this.x;
      @*/
    void run() {
        x = 1;
        //@ mark:
        x = 2;
    }
}
