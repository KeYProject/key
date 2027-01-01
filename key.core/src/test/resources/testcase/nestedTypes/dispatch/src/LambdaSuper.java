class LambdaSuperBase {
    public int value() {
        return 1;
    }
}

/** A lambda preserves the enclosing method's meaning of super (JLS 15.27.2). */
public final class LambdaSuper extends LambdaSuperBase {
    interface Getter {
        int get();
    }

    @Override
    public int value() {
        return 2;
    }

    /*@ public normal_behavior
      @ ensures \result == 1;
      @ also
      @ public normal_behavior
      @ ensures \result == 2;
      @*/
    public int test() {
        Getter getter = () -> super.value();
        return getter.get();
    }
}
