package a;

public class Q {
    public int f;

    /*@ private normal_behavior
      @ ensures f == 1; @*/
    private Q(String s) {
        f = 1;
    }

    /*@ public normal_behavior
      @ ensures f == 2; @*/
    public Q(Object o) {
        f = 2;
    }
}
