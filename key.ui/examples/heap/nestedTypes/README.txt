example.path = Java
example.name = Nested Types
example.file = project.key
example.additionalFile.1 = src/Account.java
example.additionalFile.2 = src/Fees.java

Constructors of nested types in KeY

The contracts cover constructors of a static nested class, of an inner class, and of an inner class of an inner class, a member class of an interface, and a nested record. The constructor of an inner class receives the enclosing instance. JML refers to it as Outer.this. Field initializers run before the constructor body, and this(...) delegates to another constructor without running the initializers twice. A delegating constructor whose arguments throw an exception does not store the enclosing instance. Methods of nested classes call methods of enclosing classes without a qualifier.
