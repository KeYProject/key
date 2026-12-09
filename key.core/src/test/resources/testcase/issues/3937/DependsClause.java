class DependsClause {
    //@ public ghost \locset footprint;

    //@ public accessible \inv : footprint;

    /*@ public normal_behaviour
      @   requires 0 <= i;
      @   ensures \result == i;
      @*/
    public /*@ pure @*/ int get(int i) { return i; }
}
