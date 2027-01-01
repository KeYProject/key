class UnsupportedIterableQuantifier {
    /*@ normal_behavior
      @ requires (\forall String s : words; s.length() > 0);
      @ ensures true;
      @*/
    void allNonEmpty(java.util.List<String> words) {
    }
}
