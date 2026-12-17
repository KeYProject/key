public enum SwitchEnum {

    A, B, C;

    public static int code(SwitchEnum value) {
        switch(value) {
            case A:
                return 1;
            case B:
                return 2;
            default:
                return 0;
        }
    }
}
