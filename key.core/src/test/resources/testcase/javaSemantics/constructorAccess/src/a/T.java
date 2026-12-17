package a;

public class T {
    public int f;

    /*@ normal_behavior
      @ ensures f == 1; @*/
    T() {
        f = 1;
    }
}
