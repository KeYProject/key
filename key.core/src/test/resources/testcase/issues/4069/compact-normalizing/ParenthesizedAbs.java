public record ParenthesizedAbs(int value) {
    public ParenthesizedAbs {
        if (value < 0)
            (value) = -value;
    }
}
