/**
 * A type name in a specification denotes the type that is in scope where the specification is
 * written (JLS 6.4.1). A member class shadows a top-level class with the same name.
 */
public class ShadowedTypeName {

    /** A member class with the name of the top-level class Hidden. */
    public class Hidden {
    }

    /*@ public normal_behavior
      @ ensures \result == (o instanceof Hidden);
      @*/
    public boolean memberClass(Object o) {
        return o instanceof ShadowedTypeName.Hidden;
    }

    // Wrong: Hidden in the specification is the member class. The method tests for the
    // top-level class.
    /*@ public normal_behavior
      @ ensures \result == (o instanceof Hidden);
      @*/
    public boolean topLevelClassWrong(Object o) {
        return ShadowedTypeNameTop.isHidden(o);
    }
}

/** A top-level class with the name of the member class ShadowedTypeName.Hidden. */
class Hidden {
}

class ShadowedTypeNameTop {
    // Hidden is the top-level class here.
    static boolean isHidden(Object o) {
        return o instanceof Hidden;
    }

    static Object create() {
        return new Hidden();
    }
}
