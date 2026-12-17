package pk;

public record R(int x) {
    /*@ public normal_behavior
      @ ensures this.x == x; @*/
    public R(int x) { this.x = x; }
}
