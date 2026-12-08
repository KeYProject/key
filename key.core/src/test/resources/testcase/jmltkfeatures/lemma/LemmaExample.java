class LemmaExample {
    /*@ requires x >= 0;
      @ ensures x >= 0;
      @ lemma nonNegative(int x) \by { auto; };
      @*/

    /*@ requires x >= 0;
      @ ensures x >= 0;
      @ lemma derived(int x) \by { use_lemma nonNegative(x); auto; };
      @*/

    /*@ requires true;
      @ ensures s == s;
      @ lemma seqReflexive(\seq s) \by { auto; };
      @*/

    /*@ normal_behavior
      @ ensures true;
      @*/
    void m() {
    }
}
