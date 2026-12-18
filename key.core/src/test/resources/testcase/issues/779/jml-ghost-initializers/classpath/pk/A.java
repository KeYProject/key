package pk;

public class A {
    public static int s = 1;
    public int x = 2;

    {
        x = 3;
    }

    public A() {
    }

    public A(int x) {
        this.x = x;
    }
}
