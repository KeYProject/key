public class ExampleConditional {

    public /*@nullable@*/ Object value;

    /*@ public instance invariant (value == null ? null : value) == value;
      @*/
}
