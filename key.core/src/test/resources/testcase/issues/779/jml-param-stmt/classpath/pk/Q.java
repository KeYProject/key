package pk;

public class Q {
    public int x;
    public Q(int x) {
        //@ assert x >= 0;
        this.x = x;
    }
}
