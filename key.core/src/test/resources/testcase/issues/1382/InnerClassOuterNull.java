public class InnerClassOuterNull {

    /*@ normal_behavior
      @   ensures \result == 1;
      @*/
    public int foo() {
        InnerClassOuterNull o = null;
        try {
            o.new Inner();
        } catch (NullPointerException e) {
            return 1;
        }
        return 0;
    }

    class Inner { Inner() {} }
}
