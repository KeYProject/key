package pk;

public class G {
    //@ ghost
    public int x;

    public final void inc() {
        //@ set x = 5;
    }
}
