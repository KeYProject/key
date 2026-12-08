public class ExplicitThis {
    int x;

    //@ ensures \result == 4;
    public static int foo() {
        this.x = 4;
        return this.x;
    }
}
