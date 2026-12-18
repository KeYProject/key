package a;

public class S {
    public int f;

    /*@ private normal_behavior
      @ ensures f == 2; @*/
    private S(int x) {
        f = 1;
    }

    /*@ public normal_behavior
      @ ensures f == 2; @*/
    public S(long x) {
        f = 2;
    }
}
