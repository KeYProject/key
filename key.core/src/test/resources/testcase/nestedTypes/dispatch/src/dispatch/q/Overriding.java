package dispatch.q;

import dispatch.p.Base;
import dispatch.p.Mid;

/**
 * Dynamic dispatch selects the method that overrides the called one (JLS 8.4.8.1, 15.12.4.4). A
 * method of another package overrides a protected method. It does not override a package-private
 * method, unless it overrides a method of the same package that overrides it.
 */
public class Overriding {

    /*@ public normal_behavior
      @ ensures \result == 3 + 10 * 1 + 100 * 3;
      @*/
    public static int select() {
        return Base.callProt(new ProtectedOverride()) + 10 * Base.callPack(new NoOverride())
                + 100 * Base.callPack(new ViaMid());
    }

    /*@ public normal_behavior
      @ ensures \result == 1 + 10 * 3 + 100 * 2;
      @*/
    public static int selectWrong() {
        return Base.callProt(new ProtectedOverride()) + 10 * Base.callPack(new NoOverride())
                + 100 * Base.callPack(new ViaMid());
    }
}

/** Overrides the protected Base.prot(). */
class ProtectedOverride extends Base {
    protected int prot() {
        return 3;
    }
}

/** Declares pack() with the signature of Base.pack(), which it cannot override. */
class NoOverride extends Base {
    int pack() {
        return 3;
    }
}

/** Overrides Mid.pack(), and through it Base.pack(). */
class ViaMid extends Mid {
    public int pack() {
        return 3;
    }
}
