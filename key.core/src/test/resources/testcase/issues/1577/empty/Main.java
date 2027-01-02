public class Main {
    /*@ ensures (\min int i; i >= 5 && i <= 3; i) != (\min int i; i >= 7 && i <= 3; i);
      @*/
    public void emptyMin() {
    }

    /*@ ensures (\max int i; i >= 5 && i <= 3; i) != (\max int i; i >= 7 && i <= 3; i);
      @*/
    public void emptyMax() {
    }

    /*@ ensures (\min int i; i >= 4 && i <= 5; i) == 4;
      @*/
    public void nonEmptyMin() {
    }
}
