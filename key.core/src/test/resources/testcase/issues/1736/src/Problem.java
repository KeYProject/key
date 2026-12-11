class Problem {

	//@ normal_behaviour
	//@   ensures \fresh(\result);
	//@ pure
	Object m() { return new Object(); }


	//@ normal_behaviour
	//@  ensures false;
	void problem() {
	}
}
