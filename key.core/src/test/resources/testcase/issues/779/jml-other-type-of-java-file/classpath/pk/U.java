package pk;

public class U {
    /*@ public normal_behavior
      @ ensures \result == 1; @*/
    public int u() { return 1; }
}

class H {
    /*@ public normal_behavior
      @ ensures \result == 5; @*/
    int h() { return 5; }
}
