/**
 * Fields of an enclosing class used without qualifier. A simple name denotes a field of the
 * innermost class on the lexical chain of which the field is a member (JLS 15.11.1). A private
 * field is not inherited, so it is no member of a subclass (JLS 8.2).
 */
public class OuterField extends OuterFieldBase {
    private int secret;
    int v = 7;

    /**
     * A subclass of the enclosing class. The name secret denotes OuterField.this.secret.
     */
    public final class Sub extends OuterField {
        int read() {
            return secret;
        }

        void write() {
            secret = 5;
        }

        int own() {
            return ((OuterField) this).secret;
        }
    }

    /**
     * An inner class. The name open denotes the field that the enclosing class inherits.
     */
    public final class In {
        void write() {
            open = 5;
        }

        int read() {
            return open + 1;
        }
    }

    /**
     * An inner class that inherits a field v. The inherited field takes precedence.
     */
    public final class Shadowing extends OuterFieldBase {
        int read() {
            return v;
        }
    }

    /*@ public normal_behavior
      @ ensures \result == 3 + 10 * 50;
      @*/
    public static int privateField() {
        OuterField o = new OuterField();
        o.secret = 3;
        Sub s = o.new Sub();
        int r = s.read();
        s.write();
        return r + 10 * (o.secret * 10 + s.own());
    }

    /*@ public normal_behavior
      @ ensures \result == 0;
      @*/
    public static int privateFieldWrong() {
        OuterField o = new OuterField();
        o.secret = 3;
        Sub s = o.new Sub();
        int r = s.read();
        s.write();
        return r + 10 * (o.secret * 10 + s.own());
    }

    /*@ public normal_behavior
      @ ensures \result == 56;
      @*/
    public static int inheritedByOuter() {
        OuterField o = new OuterField();
        In i = o.new In();
        i.write();
        return o.open * 10 + i.read();
    }

    /*@ public normal_behavior
      @ ensures \result == 6;
      @*/
    public static int inheritedByOuterWrong() {
        OuterField o = new OuterField();
        In i = o.new In();
        i.write();
        return o.open * 10 + i.read();
    }

    /*@ public normal_behavior
      @ ensures \result == 2;
      @*/
    public static int inheritedByInner() {
        OuterField o = new OuterField();
        Shadowing s = o.new Shadowing();
        return s.read();
    }
}

class OuterFieldBase {
    int open;
    int v = 2;
}
