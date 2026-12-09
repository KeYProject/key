class LeadingAccessible {
    int x;
    int y;

    /*@ accessible x;
      @ requires b;
      @*/
    int m(boolean b) { return b ? x : y; }
}
