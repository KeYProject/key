public class InstanceCall {
    int x;

    //@ ensures \result == 4;
    int get() {
        return 4;
    }

    //@ ensures \result == 4;
    public static int foo() {
        return get();
    }
}
