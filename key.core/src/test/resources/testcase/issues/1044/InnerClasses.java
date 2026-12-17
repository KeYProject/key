class InnerClasses {

    private int privField = 0;

    class Innerst {

        /*@ normal_behavior
            requires true;
            ensures true;
            assignable \nothing;
          */
        Innerst(int val) {
            // ignore argument
        }

        void setPrivField() {
            privField = 1;
        }
    }

    void anonClass() {
        final int newValue = 2;

        Innerst anon = new Innerst(17) {
            void setPrivField() {
                privField = newValue;
            }
        };

        anon.setPrivField();
    }
}
