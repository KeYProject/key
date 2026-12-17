public class G {
    public int a = 1;
    //@ public ghost int g = a;
    public int b = (a = 2);
    //@ public ghost int h = 5;

    public G() {
    }

    public G(int x) {
        this();
    }
}
