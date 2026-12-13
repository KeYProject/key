public class A {
    /*@ public normal_behavior
      @ ensures \result == 1;
      @*/
    public static int sm() {
        return 1;
    }

    /*@ public normal_behavior
      @ ensures \result == 1;
      @*/
    public int im() {
        return 1;
    }

    public class B {
    }
}
