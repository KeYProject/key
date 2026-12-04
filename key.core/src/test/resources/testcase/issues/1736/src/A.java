class A {
	//@ model int m;
	
	//@ normal_behaviour
	//@ ensures m==43;
	void m() {
		new Object();
	}
}
