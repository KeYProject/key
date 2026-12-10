/**
 * A class whose static initializer writes a static field of another class.
 */
public class InitialisedFirst {
    static {
        InitialisationOrder.value = 5;
    }

    public int seen;

    public InitialisedFirst(int a) {
        seen = a;
    }
}
