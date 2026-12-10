/**
 * The order of the dispatch cascade. A call selects the implementation of the most specific
 * class of the receiver, so the cascade tests every subclass before its superclasses.
 */
public class DispatchOrder {
    /*@ public normal_behavior
      @ ensures \result == 321;
      @*/
    public static int twoLevels() {
        DispatchOrderA c = new DispatchOrderC();
        DispatchOrderA b = new DispatchOrderB();
        DispatchOrderA a = new DispatchOrderA();
        return c.get() * 100 + b.get() * 10 + a.get();
    }

    /*@ public normal_behavior
      @ ensures \result == 221;
      @*/
    public static int twoLevelsWrong() {
        DispatchOrderA c = new DispatchOrderC();
        DispatchOrderA b = new DispatchOrderB();
        DispatchOrderA a = new DispatchOrderA();
        return c.get() * 100 + b.get() * 10 + a.get();
    }

    /*@ public normal_behavior
      @ ensures \result == 21;
      @*/
    public static int viaInterface() {
        DispatchOrderI a = new DispatchOrderTwo();
        DispatchOrderI b = new DispatchOrderOne();
        return a.get() * 10 + b.get();
    }

    /*@ public normal_behavior
      @ ensures \result == 11;
      @*/
    public static int viaInterfaceWrong() {
        DispatchOrderI a = new DispatchOrderTwo();
        DispatchOrderI b = new DispatchOrderOne();
        return a.get() * 10 + b.get();
    }
}

class DispatchOrderA {
    int get() {
        return 1;
    }
}

class DispatchOrderB extends DispatchOrderA {
    int get() {
        return 2;
    }
}

class DispatchOrderC extends DispatchOrderB {
    int get() {
        return 3;
    }
}

interface DispatchOrderI {
    int get();
}

class DispatchOrderOne implements DispatchOrderI {
    public int get() {
        return 1;
    }
}

class DispatchOrderTwo extends DispatchOrderOne {
    public int get() {
        return 2;
    }
}
