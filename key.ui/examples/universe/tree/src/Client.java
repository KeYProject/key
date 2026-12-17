import universe.qual.Peer;

public class Client {
    /*@ normal_behaviour
     @ requires t1 != t2;
     @ requires t1.isConst(0) && t2.isConst(0);
     @ requires \invariant_for(t1) && \invariant_for(t2);
     @ ensures t2.isConst(0) && t1.isConst(1); */
    public void increment(@Peer Tree t1, @Peer Tree t2) {
        t1.increment();
    }

    /*@ normal_behaviour
     @ requires t1 != t2;
     @ requires t2.isConst(0);
     @ requires \invariant_for(t1) && \invariant_for(t2);
     @ ensures t2.isConst(0) && t1.contains(val); */
    public void append(@Peer Tree t1, int val, @Peer Tree t2) {
        t1.append(val);
    }
}

