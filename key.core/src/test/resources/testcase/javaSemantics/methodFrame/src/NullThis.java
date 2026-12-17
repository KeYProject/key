/**
 * Uses of {@code this} in a method frame whose {@code this} is null. Java has no such frame. A
 * call on null throws a NullPointerException before the method runs (JLS 15.12.4.4). A formula
 * of the logic can contain such a frame. In it a method body runs on null without an exception.
 * A contract is used only after {@code this} is shown to be not null. The proof of a contract
 * assumes a receiver that is not null.
 */
public class NullThis {
    static int s;
    static /*@ nullable @*/ NullThis t;

    /*@ public normal_behavior
      @ ensures \result == 0;
      @ assignable \strictly_nothing;
      @*/
    final /*@ helper @*/ int zero() {
        return this == null ? 1 : 0;
    }

    final int callZero() {
        return zero();
    }
}
