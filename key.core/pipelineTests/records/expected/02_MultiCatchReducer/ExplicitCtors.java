record ExplicitCtors(int value) {

    /*@
      @ public normal_behavior
      @   requires value >= 0;
      @   ensures value == this.value;
      @ also
      @ public exceptional_behavior
      @   requires value < 0;
      @   signals_only IllegalArgumentException;
      @*/

    public ExplicitCtors(int value) {
        if (value < 0)
            throw new IllegalArgumentException("negative");
        this.value = value;
    }
}
