class AmbiguousContractBlock {
    interface MyFunctionalInterface {
        int apply(int x);
    }

    MyFunctionalInterface f() {
        return (x) -> {
            /*@ requires true; ensures true; */
            {
                return x + 1;
            }
        };
    }
}
