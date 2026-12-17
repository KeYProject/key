public class CtorBodyAccess {

    int y;

    //@ ensures y == a;
    public CtorBodyAccess(int a) {
        this.y = a;
    }

    //@ ensures y == 0;
    public CtorBodyAccess() {
        this(0);
    }
}
