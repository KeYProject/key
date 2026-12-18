package a;

public class P {
    public int f;

    /*@ protected normal_behavior
      @ ensures f == 1; @*/
    protected P(String s) {
        f = 1;
    }

    /*@ public normal_behavior
      @ ensures f == 2; @*/
    public P(Object o) {
        f = 2;
    }
}
