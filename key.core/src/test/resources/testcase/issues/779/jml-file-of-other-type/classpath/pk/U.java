package pk;

public class U {
    /*@ public normal_behavior
      @ ensures \result == 1; @*/
    public int u() { return 1; }
}

class H {
    int h() { return 5; }
}
