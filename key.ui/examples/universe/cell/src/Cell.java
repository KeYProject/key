import universe.qual.Rep;
import universe.qual.Payload;
import universe.qual.RepOnly;

public class Cell {
    //@ private invariant val == f;
    //@ public accessible \inv: \dl_createdRepfp(this);

    //@ ghost Object val;
    private @Payload Object f;

    /*@ normal_behaviour
      @ ensures val == f;
      @ assignable \dl_createdRepfp(this); */
    @RepOnly
    public Cell(@Payload Object f) {
        this.f = f;
        //@ set val = f;
    }

    /*@ normal_behaviour
      @ ensures \result == val;
      @ accessible \dl_createdRepfp(this);
      @ assignable \strictly_nothing; */
    @RepOnly
    public @Payload Object get() { return f; }


    /*@ normal_behaviour
      @ ensures val == v;
      @ assignable \dl_createdRepfp(this); */
    @RepOnly
    public void set(@Payload Object v) { 
        f = v;
        //@ set val = v;
    }
}
