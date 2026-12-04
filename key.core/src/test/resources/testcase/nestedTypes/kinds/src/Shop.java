/**
 * A class with a nested enum. The nested enum is implicitly static.
 */
public class Shop {
    public enum Size {
        SMALL, LARGE
    }

    /*@ public normal_behavior
      @ requires s != null;
      @ ensures \result == (s == Size.LARGE ? 10 : 1);
      @*/
    public static int price(Size s) {
        if (s == Size.LARGE) {
            return 10;
        }
        return 1;
    }

    /*@ public normal_behavior
      @ requires s != null;
      @ ensures \result == 1;
      @*/
    public static int priceWrong(Size s) {
        if (s == Size.LARGE) {
            return 10;
        }
        return 1;
    }
}
