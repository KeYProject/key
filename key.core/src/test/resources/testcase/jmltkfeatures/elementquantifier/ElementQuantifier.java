class ElementQuantifier {
    /*@ normal_behavior
      @ requires (\forall int e : a; e > 0);
      @ ensures true;
      @*/
    void allPositive(int[] a) {
    }

    /*@ normal_behavior
      @ requires (\exists int e : a; e == 0);
      @ ensures true;
      @*/
    void hasZero(int[] a) {
    }

    /*@ normal_behavior
      @ requires (\forall int i : 0..n; a[i] > 0);
      @ ensures true;
      @*/
    void prefixPositive(int[] a, int n) {
    }

    /*@ normal_behavior
      @ requires (\sum int e : a; e) >= 0;
      @ ensures true;
      @*/
    void nonNegativeSum(int[] a) {
    }
}
