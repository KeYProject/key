class A {

	int f;

	//@ normal_behaviour
	//@ ensures \result == f;
	//@ accessible \nothing;
	int m() { return f; }

	//@ normal_behaviour
	//@ ensures false;
	void problem() {}
}
