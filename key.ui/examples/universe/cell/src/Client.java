import universe.qual.Rep;

public class Client {
    Object a, b, c;

    /*@ normal_behaviour 
      @ requires c1 != c2;
      @ requires c2.get() == a;
      @ requires \invariant_for(c2) && \invariant_for(c1);
      @ ensures c2.get() == a && c1.get() == c; */
    public void use(@Rep Cell c1, @Rep Cell c2) {
        c1.set(b);
        c2.set(c);
        c1.set(c);
        c2.set(a);
    }
}
