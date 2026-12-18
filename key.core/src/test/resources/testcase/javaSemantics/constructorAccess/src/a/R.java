package a;

public class R {
    public int f;

    /*@ normal_behavior
      @ ensures f == 1; @*/
    R(String s) {
        f = 1;
    }

    /*@ public normal_behavior
      @ ensures f == 2; @*/
    public R(Object o) {
        f = 2;
    }
}
