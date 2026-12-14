public enum SwitchEnum {

    A, B, C;

    public static int code(SwitchEnum value) {
        switch(value) {
            case SwitchEnum.A:
                return 1;
            case SwitchEnum.B:
                return 2;
            default:
                return 0;
        }
    }
}
