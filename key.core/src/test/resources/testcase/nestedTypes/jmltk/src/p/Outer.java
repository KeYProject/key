package p;

public class Outer {
    int f;

    // (a) The superclass B has a private f, which hides A.f in B. In inherits neither.
    // Java (critique-3/java/j09): f denotes Outer.this.f.
    public final class In extends B {
        /*@ public normal_behavior
          @ ensures \result == Outer.this.f;
          @*/
        public int read() {
            return f;
        }

        /*@ public normal_behavior
          @ ensures \result == ((A) this).f;
          @*/
        public int readWrong() {
            return f;
        }

        /*@ public normal_behavior
          @ ensures Outer.this.f == 5;
          @*/
        public void write() {
            f = 5;
        }

        /*@ public normal_behavior
          @ ensures Outer.this.f == \old(Outer.this.f);
          @*/
        public void writeWrong() {
            f = 5;
        }
    }

    // (b) The superclass q.QA has a package-private f of another package. InQ does not inherit it.
    // Java (critique-3/java/j09): f denotes Outer.this.f.
    public final class InQ extends q.QA {
        /*@ public normal_behavior
          @ ensures \result == Outer.this.f;
          @*/
        public int read() {
            return f;
        }

        /*@ public normal_behavior
          @ ensures Outer.this.f == 5;
          @*/
        public void write() {
            f = 5;
        }

        /*@ public normal_behavior
          @ ensures Outer.this.f == \old(Outer.this.f);
          @*/
        public void writeWrong() {
            f = 5;
        }
    }
}
