public class FieldInitializers {
    static final Object FINAL_REFERENCE = new Object();
    static Object reference = new Object();
    static int call = next(3);
    static int sum = 1 + call;

    static int next(int i) { return i + 1; }
}
