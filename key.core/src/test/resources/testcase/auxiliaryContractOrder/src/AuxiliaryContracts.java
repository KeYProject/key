public class AuxiliaryContracts {

    int last;

    int finallyBlock(int n) {
        outer:
        while (n > 0) {
            n--;
            /*@ ensures true;
              @ breaks (outer) true;
              @ continues (outer) true;
              @ returns true;
              @*/
            {
                try {
                    if (n == 1) {
                        break outer;
                    }
                    if (n == 2) {
                        continue outer;
                    }
                    if (n == 3) {
                        return n;
                    }
                } finally {
                    last = n;
                }
            }
        }
        return 0;
    }

    int loopContract(int n) {
        int a = 0;
        int b = 0;
        int c = 0;
        /*@ loop_contract public normal_behavior
          @ requires n >= 0;
          @ ensures true;
          @ decreases n;
          @*/
        while (n > 0) {
            a++;
            b++;
            c++;
            n--;
        }
        return a + b + c;
    }
}
