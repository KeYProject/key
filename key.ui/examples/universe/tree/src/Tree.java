import universe.qual.Rep;
import universe.qual.Peer;
import universe.qual.Payload;
import universe.qual.RepOnly;

public final class Tree {
    public @Rep /*@ nullable */ Tree left;
    public @Rep /*@ nullable */ Tree right;
    public int value;

    //@ public ghost \dl_tree t;
    //@ public invariant t == \dl_Node(left == null ? \dl_Leaf() : left.t, value, right == null ? \dl_Leaf() : right.t);
    //@ public invariant left != null ==> \invariant_for(left);
    //@ public invariant right != null ==> \invariant_for(right);
    //@ public invariant left != null && right != null ==> right != left; 
    //@ public accessible \inv: \dl_createdRepfp(this) \measured_by \dl_tree_count(t);

    /*@ public normal_behaviour
      @ ensures left == null && right == null && value == v;
      @ ensures t == \dl_Node(\dl_Leaf(), v, \dl_Leaf()); */
    @RepOnly
    public /*@ pure */ Tree(int v) {
        left = null;
        right = null;
        value = v;
        //@ set t = \dl_Node(\dl_Leaf(), v, \dl_Leaf());
    }

    /*@ public normal_behaviour
      @ ensures \result == \dl_tree_is_const(t, v);
      @ measured_by \dl_tree_count(t), 0;   
      @ accessible \dl_createdRepfp(this); 
      @ assignable \strictly_nothing; */
    @RepOnly
    public /*@ pure */ boolean isConst(int v) {
        if (value != v) return false;
        if (left != null && !left.isConst(v)) return false;
        if (right != null && !right.isConst(v)) return false;
        return true;
    }

    /*@ public normal_behaviour
      @ ensures \result == \dl_tree_contains(t, v);
      @ measured_by \dl_tree_count(t), 0;   
      @ accessible \dl_createdRepfp(this); 
      @ assignable \strictly_nothing; */
    @RepOnly
    public boolean contains(int v) {
        if (value == v) return true;
        if (left != null && left.contains(v)) return true;
        if (right != null && right.contains(v)) return true;
        return false;
    }

    /*@ public normal_behaviour
      @ ensures t == \dl_tree_append(\old(t), v);
      @ ensures \dl_tree_count(t) == \dl_tree_count(\old(t)) + 1;
      @ measured_by \dl_tree_count(t), 0;
      @ assignable \dl_createdRepfp(this); */
    @RepOnly
    public void append(int v) {
        if (v <= value) {
            if (left == null) {
                left = new @Rep Tree(v);
            } else {
                left.append(v);
            }
        } else {
            if (right == null) {
                right = new @Rep Tree(v);
            } else {
                right.append(v);
            }
        }
        
        //@ set t = \dl_Node(left == null ? \dl_Leaf() : left.t, value, right == null ? \dl_Leaf() : right.t);
    }

    /*@ public normal_behaviour
      @ ensures t == \dl_tree_increment(\old(t));
      @ ensures \dl_tree_count(t) == \dl_tree_count(\old(t));
      @ measured_by \dl_tree_count(t), 0;
      @ assignable \dl_createdRepfp(this); */
    @RepOnly
    public void increment() {
        value++;
        if (left != null) left.increment();
        if (right != null) right.increment();

        //@ set t = \dl_Node(left == null ? \dl_Leaf() : left.t, value, right == null ? \dl_Leaf() : right.t);
    }
}
