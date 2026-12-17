package pk;

public record R(String s) {
    public R(String s) {
        this.s = s;
    }

    // R declares equals. The specification that KeY generates for equals of a record with a
    // component of reference type fails to load (PR #4120).
    public boolean equals(Object o) {
        return o == this;
    }
}
