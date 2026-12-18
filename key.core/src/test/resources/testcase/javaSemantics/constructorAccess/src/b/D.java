package b;

public class D extends a.P {
    public D() {
        super("x");
    }

    public static int protectedConstructor() {
        return new a.P("x").f;
    }

    /*@ public normal_behavior
      @ ensures \result == 2; @*/
    public static int protectedConstructorByContract() {
        return new a.P("x").f;
    }

    /*@ public normal_behavior
      @ ensures \result == 1; @*/
    public static int protectedConstructorByContractWrong() {
        return new a.P("x").f;
    }

    public static int protectedSuperConstructor() {
        return new D().f;
    }

    public static int privateConstructor() {
        return new a.Q("x").f;
    }

    public static int packageConstructor() {
        return new a.R("x").f;
    }

    public static int defaultConstructorOfInterfaceMember() {
        return new a.I.N().f;
    }

    public static int canonicalConstructorOfInterfaceMember() {
        return new a.I.C(1).x();
    }
}
