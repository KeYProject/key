example.path = Java
example.name = Nested Types
example.file = project.key
example.additionalFile.1 = src/Account.java
example.additionalFile.2 = src/Fees.java
example.additionalFile.3 = src/Shop.java
example.additionalFile.4 = src/Scopes.java
example.additionalFile.5 = src/Creation.java
example.additionalFile.6 = src/Construction.java
example.additionalFile.7 = src/Nesting.java
example.additionalFile.8 = src/CreationOrder.java
example.additionalFile.9 = src/ConstructorLookup.java
example.additionalFile.10 = src/VariableArity.java
example.additionalFile.11 = src/InnerSuperclass.java
example.additionalFile.12 = src/SuperclassEnclosingInstance.java
example.additionalFile.13 = src/OuterIncrement.java
example.additionalFile.14 = src/OuterField.java
example.additionalFile.15 = src/OuterMethod.java
example.additionalFile.16 = src/OuterDispatch.java
example.additionalFile.17 = src/DispatchOrder.java
example.additionalFile.18 = src/dispatch/p/Base.java
example.additionalFile.19 = src/dispatch/p/Mid.java
example.additionalFile.20 = src/dispatch/q/Overriding.java
example.additionalFile.21 = src/DelegationArguments.java
example.additionalFile.22 = src/QualifiedReceiver.java
example.additionalFile.23 = src/inherit/p/Chain.java
example.additionalFile.24 = src/inherit/q/ChainSub.java
example.additionalFile.25 = src/QualifiedSuper.java
example.additionalFile.26 = src/ModelFieldReceiver.java

Constructors of nested types in KeY

The contracts cover constructors of a static nested class, of an inner class, and of an inner class of an inner class, a member class of an interface, and a nested record. The constructor of an inner class receives the enclosing instance. JML refers to it as Outer.this. Field initializers run before the constructor body, and this(...) delegates to another constructor without running the initializers twice. A delegating constructor whose arguments throw an exception does not store the enclosing instance. Methods of nested classes call methods of enclosing classes without a qualifier.

Scopes.java covers the resolution of simple names in nested classes, in Java and in JML. Creation.java covers the choice of the enclosing instance of new C() and the forms of o.new C(). QualifiedReceiver.java covers contracts of methods called on a qualified this. QualifiedSuper.java covers method calls on a qualified super. ModelFieldReceiver.java covers reads of model fields in ghost code. inherit/p/Chain.java covers package-private members and a class of another package between two classes. DelegationArguments.java covers arguments of this(...) that use the enclosing instance. dispatch/q/Overriding.java covers the selection of the overriding method across packages. DispatchOrder.java covers the order of the dispatch cascade. OuterDispatch.java covers dynamic dispatch of methods of the enclosing instance. OuterMethod.java covers methods of an enclosing class called without qualifier. OuterField.java covers fields of an enclosing class used without qualifier. OuterIncrement.java covers increments and compound assignments on fields of the enclosing instance. SuperclassEnclosingInstance.java covers constructor contracts of subclasses of inner classes: the enclosing instance of the superclass part is known after the contract is applied. InnerSuperclass.java covers superclasses that are inner classes: the enclosing instance passed by super(...) and o.super(...). VariableArity.java covers constructors with a variable arity parameter. ConstructorLookup.java covers the choice of the constructor by new C(...), super(...) and this(...). CreationOrder.java covers the order of the null check, the class initialization and the arguments of o.new C() when static initialisation is enabled. Construction.java covers the order of the store of the enclosing instance, the superclass constructor and the initializers. Nesting.java covers nested types inside records, enums and interfaces, inner classes of a record and of an enum, and a static class inside an inner class.
