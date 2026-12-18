class LambdaContract {

    interface IntFunction {

        /*@ model boolean preCondition(int i); */
        /*@ model two_state boolean postCondition(int i, int __result); */
        /*@ model two_state boolean invariantMethod(int i, int __result); */
        /*@ model \locset frameCondition(int i); */
        /*@ model \locset accessibleMethod(int i); */

        int apply(int i);
    }

    int cap = 100;

    IntFunction clamp() {
        int min = 5;
        final int step = 2;
        final class IntFunction__1 implements LambdaContract.IntFunction {

            public int apply(int x) {
                return x < (cap + step) ? java.lang.Integer.valueOf((min + x)) : java.lang.Integer.valueOf(x);
            }
        }
        return new IntFunction__1();
    }
}
