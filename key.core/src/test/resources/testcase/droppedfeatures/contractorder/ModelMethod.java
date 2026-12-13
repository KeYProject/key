final class ModelMethod {
    /*@ model_behaviour
      @ requires x >= 0;
      @ ensures \result == x;
      @ static model int identity(int x) { return x; }
      @*/

    /*@ normal_behaviour
      @ requires x >= 0;
      @ ensures \result == x;
      @ assignable \strictly_nothing;
      @*/
    int use(int x) {
        return ModelMethod.identity(x);
    }
}
