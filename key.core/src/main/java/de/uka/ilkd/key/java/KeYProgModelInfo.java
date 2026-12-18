/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java;

import java.util.*;
import java.util.concurrent.ConcurrentHashMap;
import java.util.stream.Collectors;
import java.util.stream.Stream;
import java.util.stream.StreamSupport;

import de.uka.ilkd.key.java.ast.ResolvedLogicalType;
import de.uka.ilkd.key.java.ast.abstraction.ArrayType;
import de.uka.ilkd.key.java.ast.abstraction.Field;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.declaration.*;
import de.uka.ilkd.key.java.loader.JP2KeYTypeConverter;
import de.uka.ilkd.key.java.loader.JmlScope;
import de.uka.ilkd.key.java.transformations.pipeline.PipelineConstants;
import de.uka.ilkd.key.logic.op.IProgramMethod;
import de.uka.ilkd.key.logic.op.ProgramMethod;
import de.uka.ilkd.key.util.Debug;

import org.key_project.util.collection.ImmutableList;

import com.github.javaparser.ast.AccessSpecifier;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.Modifier;
import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.body.ClassOrInterfaceDeclaration;
import com.github.javaparser.ast.expr.ObjectCreationExpr;
import com.github.javaparser.ast.nodeTypes.NodeWithMembers;
import com.github.javaparser.ast.nodeTypes.NodeWithModifiers;
import com.github.javaparser.ast.type.ClassOrInterfaceType;
import com.github.javaparser.ast.type.PrimitiveType;
import com.github.javaparser.ast.type.Type;
import com.github.javaparser.resolution.TypeSolver;
import com.github.javaparser.resolution.declarations.*;
import com.github.javaparser.resolution.logic.ConstructorResolutionLogic;
import com.github.javaparser.resolution.logic.MethodResolutionCapability;
import com.github.javaparser.resolution.logic.MethodResolutionLogic;
import com.github.javaparser.resolution.model.SymbolReference;
import com.github.javaparser.resolution.model.typesystem.ReferenceTypeImpl;
import com.github.javaparser.resolution.types.ResolvedReferenceType;
import com.github.javaparser.resolution.types.ResolvedType;
import com.github.javaparser.symbolsolver.javaparsermodel.declarations.DefaultConstructorDeclaration;
import com.github.javaparser.symbolsolver.javaparsermodel.declarations.JavaParserAnnotationDeclaration;
import com.github.javaparser.symbolsolver.javaparsermodel.declarations.JavaParserMethodDeclaration;
import org.jspecify.annotations.NonNull;
import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;


public class KeYProgModelInfo {

    private static final Logger LOGGER = LoggerFactory.getLogger(KeYProgModelInfo.class);

    private final KeYJPMapping mapping;
    private final JP2KeYTypeConverter typeConverter;
    private final Map<KeYJavaType, Map<String, IProgramMethod>> implicits = new LinkedHashMap<>();

    /**
     * Caches subtype lookup. First it is a general win, but second JavaParser pretty prints AST
     * nodes
     * on every as part of checking assignability, which causes a lot of String creations.
     * The cache is invalidated if the backing Java models number of types changes
     * {@code subtypeCachedSize}.
     */
    private final Map<KeYJavaType, List<ResolvedReferenceTypeDeclaration>> subtypeCache =
        new HashMap<>();

    /** Size of the type model {@link #subtypeCache} was computed from. */
    private int subtypeCachedSize = -1;

    /**
     * Caches locally declared fields; does not need to be invalidated as
     * an existing class declaration is immutable
     */
    private final Map<KeYJavaType, ImmutableList<Field>> localDeclaredFields =
        new ConcurrentHashMap<>();


    public KeYProgModelInfo(JavaService service) {
        this.typeConverter = service.getTypeConverter();
        this.mapping = service.getMapping();
    }

    public KeYJPMapping rec2key() {
        return mapping;
    }

    /**
     * Returns all KeY-elements mapped by Recoder2KeY object of this
     * KeYProgModelInfo.
     *
     * @return a Set object containing the KeY-elements.
     */
    // TODO javaparser Check usages: Does not contain KeYJavaType
    public Set<Object> allElements() {
        return rec2key().elemsKeY();
    }

    /**
     * Returns all KeY-elements mapped by Recoder2KeY object of this
     * KeYProgModelInfo.
     *
     * @return a Set object containing the KeY-elements.
     */

    public Collection<KeYJavaType> allTypes() {
        return rec2key().keYTypes();
    }

    @NonNull
    private List<ResolvedMethodDeclaration> getAllMethods(KeYJavaType kjt) {
        var type = rec2key().resolveType(kjt);
        if (type.isReferenceType()) {
            var tr = type.asReferenceType();

            if (!tr.getTypeDeclaration().orElseThrow().isAnnotation()) {
                final List<ResolvedMethodDeclaration> result = new ArrayList<>();
                collectAllMethods(tr, result);
                return result;
            }
        }
        return Collections.emptyList();
    }

    /**
     * Adds the methods declared in the given type and in its supertypes to the list. The methods
     * of a type precede the methods of its supertypes.
     *
     * @param type a reference type
     * @param result the list to which the methods are added
     */
    private static void collectAllMethods(ResolvedReferenceType type,
            List<ResolvedMethodDeclaration> result) {
        final Optional<ResolvedReferenceTypeDeclaration> declaration = type.getTypeDeclaration();
        if (declaration.isEmpty()) {
            return;
        }
        result.addAll(getDeclaredMethods(declaration.get()));
        for (ResolvedReferenceType ancestor : type.getDirectAncestors()) {
            collectAllMethods(ancestor, result);
        }
    }

    /**
     * Returns the methods declared in the given type. Methods that are declared in source code
     * are in source code order.
     *
     * @param type a type declaration
     * @return the methods declared in the type
     */
    private static List<ResolvedMethodDeclaration> getDeclaredMethods(
            ResolvedReferenceTypeDeclaration type) {
        final Map<Node, Integer> positions = new IdentityHashMap<>();
        for (Node member : getMembers(type)) {
            positions.put(member, positions.size());
        }
        final List<ResolvedMethodDeclaration> result = new ArrayList<>(type.getDeclaredMethods());
        result.sort(Comparator
                .comparingInt((ResolvedMethodDeclaration method) -> method.toAst()
                        .map(positions::get).orElse(Integer.MAX_VALUE))
                .thenComparing(ResolvedMethodDeclaration::getName));
        return result;
    }

    /**
     * Returns the members of a type declaration in source code order.
     *
     * @param type a type declaration
     * @return the members, or the empty list if the type is not declared in source code
     */
    private static List<? extends Node> getMembers(ResolvedReferenceTypeDeclaration type) {
        final Node declaration = type.toAst().orElse(null);
        if (declaration instanceof NodeWithMembers<?> typeDeclaration) {
            return typeDeclaration.getMembers();
        }
        if (declaration instanceof ObjectCreationExpr anonymousClass) {
            return anonymousClass.getAnonymousClassBody()
                    .<List<? extends Node>>map(body -> body).orElse(List.of());
        }
        return List.of();
    }

    /**
     * Returns all visible methods that are defined in this
     * class type or any of its supertypes. The methods are
     * in topological order with respect to the inheritance hierarchy.
     * The methods of a type are in source code order.
     *
     * @return the list of visible methods of this type and its supertypes.
     */
    public List<IProgramMethod> getAllProgramMethods(KeYJavaType kjt) {
        var methods = getAllMethods(kjt);
        List<IProgramMethod> result = new ArrayList<>(methods.size());
        for (var rm : methods) {
            var declaration = rec2key().resolvedDeclarationToKeY(rm);
            if (declaration != null) {
                result.add((IProgramMethod) declaration);
            }
        }
        return result;
    }

    /**
     * Returns the type that a name denotes in the body of a class. The name is resolved by the
     * scoping rules of Java (JLS 6.5.5). A member class of the class or of an enclosing class
     * shadows a top-level class with the same name.
     *
     * @param shortName the name
     * @param context the class
     * @return the type, or null if no type with this name is in scope
     */
    public @Nullable KeYJavaType resolveType(String shortName, KeYJavaType context) {
        return resolveType(shortName, context, null);
    }

    /**
     * Returns the type that a name of a JML text denotes in the body of a class, as by
     * {@link #resolveType(String, KeYJavaType)}. A name that the {@code .jml} file of the class
     * writes is resolved in the scope of the {@code .jml} file (see
     * {@link JmlScope#resolveName(String, com.github.javaparser.ast.body.TypeDeclaration)}): with
     * the imports of the {@code .jml} file; those of the {@code .java} file do not apply.
     *
     * @param shortName the name
     * @param context the class
     * @param sourceName the source name of the JML text: the URI of its file, or {@code null}
     * @return the type, or null if no type with this name is in scope
     */
    public @Nullable KeYJavaType resolveType(String shortName, KeYJavaType context,
            @Nullable String sourceName) {
        Node contextTypeDeclaration = getReferenceType(context)
                .flatMap(ResolvedReferenceType::getTypeDeclaration).orElseThrow().toAst()
                .orElseThrow();
        final ResolvedType resolved =
            contextTypeDeclaration instanceof com.github.javaparser.ast.body.TypeDeclaration<?> declaration
                    && declaration.containsData(JmlScope.KEY)
                    && declaration.getData(JmlScope.KEY).isScopeOf(sourceName)
                            ? declaration.getData(JmlScope.KEY).resolveName(shortName, declaration)
                            : JmlScope.resolveAt(shortName, contextTypeDeclaration);
        return resolved == null ? null : typeConverter.getKeYJavaType(resolved);
    }

    private Optional<CompilationUnit> getCompilationUnit(KeYJavaType kjt) {
        return getReferenceType(kjt)
                .flatMap(ResolvedReferenceType::getTypeDeclaration)
                .flatMap(AssociableToAST::toAst)
                .flatMap(Node::findCompilationUnit);
    }

    /**
     * Returns the full name of a KeYJavaType t.
     *
     * @return the full name of t as a String.
     */
    public String getFullName(KeYJavaType t) {
        var rt = rec2key().resolveType(t);
        if (rt.isReferenceType())
            return rt.asReferenceType().getQualifiedName();
        return rt.describe();
    }

    public boolean isFinal(KeYJavaType kjt) {
        var type = rec2key().resolveType(kjt);
        if (type.isArray() || type.isPrimitive() || type.isVoid() || type.isNull()) {
            return false;
        }
        if (type.isReferenceType()) { // TODO weigl enum declarations and records!
            var rt = type.asReferenceType();
            var td = rt.getTypeDeclaration().orElseThrow();
            if (td.isClass()) {
                var node = (NodeWithModifiers<?>) td.asClass().toAst().get();
                return node.hasModifier(Modifier.DefaultKeyword.FINAL);
            }
            if (td.isInterface() || td.isAnnotation()) {
                // Interfaces can't be final
                return false;
            }
            if (td instanceof ResolvedLogicalType) {
                // Logic types are not final? Just following primitive types here
                return false;
            }
        }
        throw new UnsupportedOperationException("Type " + type.getClass() + " is not supported");
    }

    /**
     * Checks whether subType is a subtype of superType or not.
     *
     * @return true if subType is subtype of superType,
     *         false in the other case.
     */
    public boolean isSubtype(KeYJavaType subType, KeYJavaType superType) {
        return isSubtype(rec2key().resolveType(subType), rec2key().resolveType(superType));
    }

    private boolean isSubtype(ResolvedType subType, ResolvedType superType) {
        // reference and array type is checked to avoid the method returning
        // true for "int" and "Integer" as s.th. like "Integer i = 0";
        // is compilable
        return (subType.isReferenceType() || subType.isArray())
                && (superType.isReferenceType() || subType.isArray()) &&
                superType.isAssignableBy(subType); // TODO weigl check if it is the right method and
        // order.
    }

    public boolean isPackage(String name) {
        return mapping.isPackageName(name);
    }

    private List<ResolvedConstructorDeclaration> getDeclaredConstructors(KeYJavaType ct) {
        return getReferenceType(ct)
                .flatMap(ResolvedReferenceType::getTypeDeclaration)
                .map(ResolvedReferenceTypeDeclaration::getConstructors)
                .orElseGet(ArrayList::new);
    }

    private ResolvedType getJavaParserType(KeYJavaType ct) {
        return rec2key().resolveType(ct);
    }

    private Optional<ResolvedReferenceType> getReferenceType(KeYJavaType ct) {
        var type = rec2key().resolveType(ct);
        return type.isReferenceType() ? Optional.of(type.asReferenceType()) : Optional.empty();
    }

    /**
     * Returns the ProgramMethods locally defined within the given
     * class type. The methods are in source code order.
     *
     * @param ct a class type.
     */
    public List<ProgramMethod> getAllProgramMethodsLocallyDeclared(KeYJavaType ct) {
        var result = new ArrayList<ProgramMethod>();
        var type = getJavaParserType(ct);
        if (!type.isReferenceType()) {
            return result;
        }

        var refType = type.asReferenceType();

        // methods for annotation declarations are currently not implemented in
        // javaparser
        if (refType.getTypeDeclaration()
                .map(d -> d instanceof JavaParserAnnotationDeclaration)
                .orElse(false)) {
            return result;
        }

        var rml = refType.getTypeDeclaration().map(KeYProgModelInfo::getDeclaredMethods)
                .orElse(List.of());
        result.ensureCapacity(rml.size());
        for (ResolvedMethodDeclaration method : rml) {
            if (method instanceof JavaParserMethodDeclaration) {
                var element = mapping.resolvedDeclarationToKeY(method);
                if (element != null) {
                    result.add((ProgramMethod) element);
                }
            }
        }
        return result;
    }

    /**
     * Returns the constructors locally defined within the given
     * class type. If the type is represented in source code,
     * the returned list matches the syntactic order.
     *
     * @param ct a class type.
     */

    public List<IProgramMethod> getConstructors(KeYJavaType ct) {
        var rcl = getDeclaredConstructors(ct);
        var result = new ArrayList<IProgramMethod>(rcl.size());
        for (ResolvedConstructorDeclaration decl : rcl) {
            if (decl instanceof DefaultConstructorDeclaration) {
                // TODO javaparser this node is only returned by
                // ResolvedReferenceTypeDeclaration::getConstructors
                // and neither implements hashCode nor equals
                // and neither implements hashCode nor equals
                continue;
            }
            var m = mapping.resolvedDeclarationToKeY(decl);
            if (m != null) {
                result.add((IProgramMethod) m);
            }
        }
        return result;
    }

    /**
     * retrieves the most specific constructor declared in the given type with
     * respect to the given signature
     *
     * @param ct the KeYJavyType where to look for the constructor
     * @param signature IList<KeYJavaType> representing the signature of the constructor
     * @param context the class that contains the call
     * @param instanceCreation whether a class instance creation expression without class body
     *        calls the constructor; it accesses a protected constructor only in the package of
     *        the constructor (JLS 6.6.2.2)
     * @return the most specific constructor declared in the given type
     */
    @Nullable
    public IProgramMethod getConstructor(KeYJavaType ct, ImmutableList<KeYJavaType> signature,
            KeYJavaType context,
            TypeSolver typeSolver, boolean instanceCreation) {
        var rt = getJavaParserType(ct).asReferenceType().getTypeDeclaration();
        if (rt.isPresent()) {
            List<ResolvedType> sig = signature.stream().map(this::getJavaParserType).toList();

            List<ResolvedConstructorDeclaration> constructors = rt.get().getConstructors();

            SymbolReference<ResolvedConstructorDeclaration> constructor =
                ConstructorResolutionLogic.findMostApplicable(
                    filterVisible(constructors, context, instanceCreation), sig, typeSolver);
            Optional<ResolvedConstructorDeclaration> resolvedConstructorDeclaration =
                constructor.getDeclaration();



            if (resolvedConstructorDeclaration.isPresent()) {
                return (IProgramMethod) mapping
                        .nodeToKeY(resolvedConstructorDeclaration.get().toAst().get());
            } else {
                return null;
            }
        }
        return null;
    }

    /**
     * Returns the constructors that are accessible from {@code context} (JLS 6.6.1), see
     * {@link #isAccessible}.
     */
    private List<ResolvedConstructorDeclaration> filterVisible(
            List<ResolvedConstructorDeclaration> constructors,
            KeYJavaType context, boolean instanceCreation) {
        final ResolvedReferenceTypeDeclaration invocationContext =
            getJavaParserType(context).asReferenceType().getTypeDeclaration().get();
        return constructors.stream()
                .filter(cons -> isAccessible(cons.accessSpecifier(), cons.declaringType(),
                    invocationContext, instanceCreation))
                .toList();
    }

    /**
     * retrieves implicit methods
     */
    private IProgramMethod getImplicitMethod(KeYJavaType ct, String name) {
        final Map<String, IProgramMethod> m = implicits.get(ct);
        if (m != null) {
            final IProgramMethod pm = m.get(name);
            if (pm != null) {
                return pm;
            }
        }
        TypeDeclaration cd = (TypeDeclaration) ct.getJavaType();
        ImmutableList<MemberDeclaration> members = cd.getMembers();
        for (int i = 0; i < members.size(); i++) {
            final MemberDeclaration member = members.get(i);
            if (member instanceof IProgramMethod pm
                    && pm.getMethodDeclaration().getName().equals(name)) {
                return pm;
            }
        }
        LOGGER.debug("keyprogmodelinfo: implicit method {} not found in {}", name, ct);
        return null;
    }

    // TODO: copied from TransformationPipeLineServices we should have some utility class to avoid
    // copy-and-past
    public Type getType(ResolvedType type) {
        if (type.isArray()) {
            // TODO weigl type.arrayLevel()
            return new com.github.javaparser.ast.type.ArrayType(
                getType(type.asArrayType().getComponentType()));
        }

        if (type.isReferenceType()) {
            return getType(type.asReferenceType().getQualifiedName().split("[.]"));
        }

        if (type.isPrimitive()) {
            return new PrimitiveType(PrimitiveType.Primitive.valueOf(type.asPrimitive().name()));
        }

        return null;
    }

    // TODO: copied from TransformationPipeLineServices we should have some utility class to avoid
    // copy-and-past
    public ClassOrInterfaceType getType(String... names) {
        ClassOrInterfaceType type = null;
        for (String name : names) {
            type = new ClassOrInterfaceType(type, name);
        }
        return type;
    }

    /**
     * Returns the IProgramMethods with the given name that is defined
     * in the given type or in a supertype where it is visible for the
     * given type, and has a signature that is compatible to the given one.
     *
     * @param ct the class type to get methods from.
     * @param name the name of the methods in question.
     * @param signature the statical type signature of a callee.
     * @return the IProgramMethods, if one is found,
     *         null if none or more than one IProgramMethod is found (in this case
     *         a debug output is written to console).
     */
    public @Nullable IProgramMethod getProgramMethod(
            @NonNull KeYJavaType ct, String name,
            Iterable<KeYJavaType> signature, KeYJavaType context) {
        return getProgramMethod(ct, name, signature, context, false);
    }

    /**
     * Returns the normal form {@code $init} of the constructor that a class instance creation
     * expression without class body calls, for the given argument types. A protected constructor
     * is accessible to it only in its package (JLS 6.6.2.2).
     *
     * @param ct the class of the created object
     * @param signature the types of the arguments of the normal form
     * @param context the class that contains the class instance creation expression
     * @return the normal form, or null if no accessible constructor is applicable
     */
    public @Nullable IProgramMethod getNormalFormOfInstanceCreation(@NonNull KeYJavaType ct,
            Iterable<KeYJavaType> signature, KeYJavaType context) {
        return getProgramMethod(ct, PipelineConstants.CONSTRUCTOR_NORMALFORM_IDENTIFIER, signature,
            context, true);
    }

    private @Nullable IProgramMethod getProgramMethod(@NonNull KeYJavaType ct, String name,
            Iterable<KeYJavaType> signature, KeYJavaType context, boolean instanceCreation) {

        if (context.getJavaType() instanceof ArrayType || ct.getJavaType() instanceof ArrayType) {
            return getImplicitMethod(ct, name);
        }

        var type = getJavaParserType(ct);
        if (!type.isReferenceType()) {
            return null;
        }

        var rct = type.asReferenceType().getTypeDeclaration().orElseThrow();
        List<ResolvedType> jpSignature =
            StreamSupport.stream(signature.spliterator(), false).map(this::getJavaParserType)
                    .toList();

        final Optional<ResolvedReferenceTypeDeclaration> contextTypeDeclaration =
            getJavaParserType(context).asReferenceType().getTypeDeclaration();
        if (contextTypeDeclaration.isEmpty()) {
            return null;
        }
        final SymbolReference<ResolvedMethodDeclaration> method =
            PipelineConstants.CONSTRUCTOR_NORMALFORM_IDENTIFIER.equals(name)
                    ? solveNormalForm(rct, jpSignature, contextTypeDeclaration.get(),
                        instanceCreation)
                    : MethodResolutionLogic.solveMethodInType(rct, name, jpSignature,
                        contextTypeDeclaration.get());
        return method.getDeclaration()
                .map(d -> (IProgramMethod) Objects
                        .requireNonNull(mapping.resolvedDeclarationToKeY(d)))
                .orElse(null);
    }

    /**
     * Returns the normal form {@code $init} of the constructor that a constructor call with the
     * given argument types invokes. Constructors are not inherited (JLS 8.8). The candidates are
     * the normal forms declared in {@code type} that are accessible from {@code context}.
     *
     * @param type the class whose constructor is called
     * @param argumentTypes the types of the arguments
     * @param context the class that contains the call
     * @param instanceCreation whether a class instance creation expression without class body
     *        calls the constructor, see {@link #isAccessible}
     * @return the normal form, or an unsolved reference if no candidate is applicable
     */
    private SymbolReference<ResolvedMethodDeclaration> solveNormalForm(
            ResolvedReferenceTypeDeclaration type, List<ResolvedType> argumentTypes,
            ResolvedReferenceTypeDeclaration context, boolean instanceCreation) {
        final List<ResolvedMethodDeclaration> candidates = new ArrayList<>();
        for (ResolvedMethodDeclaration m : getDeclaredMethods(type)) {
            if (m.getName().equals(PipelineConstants.CONSTRUCTOR_NORMALFORM_IDENTIFIER)
                    && isAccessible(m.accessSpecifier(), type, context, instanceCreation)) {
                candidates.add(m);
            }
        }
        return MethodResolutionLogic.findMostApplicable(candidates,
            PipelineConstants.CONSTRUCTOR_NORMALFORM_IDENTIFIER, argumentTypes,
            typeConverter.getServices().getJavaService().getProgramFactory().getTypeSolver(),
            (ResolvedReferenceTypeDeclaration) null);
    }

    /**
     * Returns whether a member or constructor of {@code type} with the given access is accessible
     * from {@code context} (JLS 6.6.1). A private member is accessible in the whole top-level
     * class that contains its declaration. A protected member is accessible in the package of
     * {@code type} and in its subclasses (JLS 6.6.2.1). A protected constructor that a class
     * instance creation expression without class body calls is accessible only in the package
     * (JLS 6.6.2.2).
     *
     * @param instanceCreation whether a class instance creation expression without class body
     *        accesses the constructor
     */
    private static boolean isAccessible(AccessSpecifier access,
            ResolvedReferenceTypeDeclaration type, ResolvedReferenceTypeDeclaration context,
            boolean instanceCreation) {
        final boolean samePackage = type.getPackageName().equals(context.getPackageName());
        return switch (access) {
            case PUBLIC -> true;
            case PRIVATE -> topLevel(type).getQualifiedName()
                    .equals(topLevel(context).getQualifiedName());
            case PROTECTED -> samePackage || !instanceCreation && type.isAssignableBy(context);
            case NONE -> samePackage;
        };
    }

    private static ResolvedReferenceTypeDeclaration topLevel(
            ResolvedReferenceTypeDeclaration type) {
        ResolvedReferenceTypeDeclaration result = type;
        while (result.containerType().isPresent()) {
            result = result.containerType().get();
        }
        return result;
    }

    private List<Field> asKeYFieldsR(Stream<ResolvedFieldDeclaration> rfl) {
        return rfl.flatMap(
            it -> ((FieldDeclaration) Objects.requireNonNull(mapping.resolvedDeclarationToKeY(it)))
                    .getFieldSpecifications().stream())
                .collect(Collectors.toList());
    }

    /**
     * returns the fields defined within the given class type.
     * If the type is represented in source code, the returned list
     * matches the syntactic order.
     *
     * @param ct the class type whose fields are returned
     * @return the list of field members of the given type.
     */
    public ImmutableList<Field> getAllFieldsLocallyDeclaredIn(KeYJavaType ct) {
        ImmutableList<Field> fields = localDeclaredFields.get(ct);
        if (fields == null) {
            if (ct.getJavaType() instanceof ArrayType) {
                fields = ImmutableList.fromList(getVisibleArrayFields(ct));
            } else {
                fields = ImmutableList.fromList(getReferenceType(ct)
                        .map(r -> asKeYFieldsR(r.getDeclaredFields().stream()))
                        .orElseGet(ArrayList::new));
            }
            localDeclaredFields.put(ct, fields);
        }
        return fields;
    }


    /**
     * returns all in <tt>ct</tt> visible fields
     * declared in <tt>ct</tt> or one of its supertypes
     * in topological order starting with the fields of
     * the given type
     * If the type is represented in source code, the returned list
     * matches the syntactic order.
     *
     * @param ct the class type whose fields are returned
     * @return the list of field members of the given type.
     */
    public List<Field> getAllVisibleFields(KeYJavaType ct) {
        if (ct.getJavaType() instanceof ArrayDeclaration) {
            return getVisibleArrayFields(ct);
        }
        // TODO javaparser this should be declared + visible to inheritors of super
        return getReferenceType(ct)
                .map(r -> asKeYFieldsR(r.getDeclaredFields().stream()))
                .orElseGet(ArrayList::new);
    }

    /**
     * returns all fields of and visible in an array field
     *
     * @param arrayType the KeYJavaType of the array
     * @return the list of visible fields
     */
    private List<Field> getVisibleArrayFields(KeYJavaType arrayType) {
        final ImmutableList<MemberDeclaration> members =
            ((ArrayDeclaration) arrayType.getJavaType()).getMembers();
        List<Field> result = new ArrayList<>();
        for (MemberDeclaration member : members) {
            if (member instanceof FieldDeclaration) {
                final ImmutableList<FieldSpecification> specs =
                    ((FieldDeclaration) member).getFieldSpecifications();
                for (FieldSpecification spec : specs) {
                    result.add(spec);
                }
            }
        }

        // fields of java.lang.Object visible in an array
        var kjt = typeConverter.getObjectType();
        var objectFields = getReferenceType(kjt)
                .orElseThrow()
                .getDeclaredFields()
                .stream()
                .filter(f -> f.accessSpecifier() != AccessSpecifier.PRIVATE)
                .map(f -> (Field) Objects.requireNonNull(mapping.resolvedDeclarationToKeY(f)))
                .toList();
        result.addAll(objectFields);
        return result;
    }

    /**
     * returns all proper subtypes of class <code>ct</code> (i.e. without <code>ct</code> itself)
     *
     * @return an unmodifiable list of all proper subtypes
     */
    private List<ResolvedReferenceTypeDeclaration> getAllRecoderSubtypes(KeYJavaType ct) {
        final int size = rec2key().elemsRec().size();
        synchronized (subtypeCache) {
            if (size != subtypeCachedSize) {
                subtypeCache.clear();
                subtypeCachedSize = size;
            }
            List<ResolvedReferenceTypeDeclaration> hit = subtypeCache.get(ct);
            if (hit != null) {
                return hit;
            }
        }
        // Computed outside the lock: this is the expensive part and it only reads the model.
        final List<ResolvedReferenceTypeDeclaration> res =
            Collections.unmodifiableList(computeAllRecoderSubtypes(ct));
        synchronized (subtypeCache) {
            // check if the number of known types has changed and invalidate cache if so
            // assumes: no changes to existing types happen
            if (rec2key().elemsRec().size() == subtypeCachedSize) {
                subtypeCache.put(ct, res);
            }
        }
        return res;
    }

    /**
     * computes all proper subtypes of class <code>ct</code> (i.e. without <code>ct</code> itself)
     */
    private List<ResolvedReferenceTypeDeclaration> computeAllRecoderSubtypes(KeYJavaType ct) {
        final ResolvedType rt = getJavaParserType(ct);
        final ResolvedReferenceTypeDeclaration rtAsTypeDecl =
            rt.asReferenceType().getTypeDeclaration().get();

        // TODO javaparser get all known java types in classpath
        // best approximation is to use the recoder2key mapping

        List<Node> types = rec2key().elemsRec().stream()
                .filter(it -> it instanceof com.github.javaparser.ast.body.TypeDeclaration)
                .toList();

        List<ResolvedReferenceTypeDeclaration> res = new ArrayList<>(1024);
        for (var decl : types) {
            ResolvedReferenceTypeDeclaration resolved =
                ((com.github.javaparser.ast.body.TypeDeclaration) decl).resolve();
            if (resolved.canBeAssignedTo(rtAsTypeDecl) && // TODO weigl correct direction?
                    !(rtAsTypeDecl.equals(decl))) {
                res.add(resolved);
            }
        }
        res.remove(rtAsTypeDecl);
        // TODO weigl
        return res;
    }

    /**
     * returns all supertypes of the given class type with the type itself as
     * first element
     */
    private List<ResolvedReferenceType> getAllDeclaredSupertypes(KeYJavaType ct) {
        return getReferenceType(ct)
                .map(r -> {
                    var ancestors = r.getAllAncestors();
                    List<ResolvedReferenceType> res = new ArrayList<>(ancestors.size() + 1);
                    res.add(r);
                    res.addAll(ancestors);
                    return res;
                })
                .orElse(Collections.emptyList());
    }


    /**
     * returns a list of KeYJavaTypes representing the given recoder types in
     * the same order
     *
     * @param rctl the ASTList<ClassType> to be converted
     * @return list of KeYJavaTypes representing the given recoder types in
     *         the same order
     */
    private List<KeYJavaType> asKeYJavaTypes(
            final Stream<ResolvedReferenceTypeDeclaration> rctl) {
        return rctl
                .map(it -> Objects
                        .requireNonNull(rec2key().resolvedTypeToKeY(new ReferenceTypeImpl(it),
                            typeConverter.getServices().getJavaService())))
                .collect(Collectors.toList());
    }

    /**
     * Returns all known supertypes of the given class type with the type itself
     * as first element.
     *
     * @param ct a class type
     * @return the list of the known subtypes of the given class type.
     */
    public List<KeYJavaType> getAllSupertypes(KeYJavaType ct) {
        final var superTypes = getAllDeclaredSupertypes(ct)
                .stream().map(ResolvedReferenceType::asReferenceType)
                .filter(it -> it.getTypeDeclaration().isPresent())
                .map(it -> it.getTypeDeclaration().get());

        return asKeYJavaTypes(superTypes);
    }

    /**
     * Returns all proper subtypes of the given class type
     *
     * @param ct a class type
     * @return the list of the known subtypes of the given class type.
     */
    public List<KeYJavaType> getAllSubtypes(KeYJavaType ct) {
        return asKeYJavaTypes(getAllRecoderSubtypes(ct).stream());
    }

    /// Returns all {@link KeYJavaType},
    /// ```
    /// for all loaded type declarations td
    /// if td <: ct and implements method with name
    /// add to the returning list
    /// endif
    /// endfor
    /// ```
    public ImmutableList<KeYJavaType> findImplementations(KeYJavaType ct, String name,
            ImmutableList<KeYJavaType> signature) {

        var type = rec2key().resolveType(ct);

        // only reference types has overridable methods
        if (!type.isReferenceType()) {
            return ImmutableList.of();
        }

        var rct = type.asReferenceType().getTypeDeclaration().orElseThrow();
        List<ResolvedType> jpSignature = signature.map(this::getJavaParserType).toList();

        // If ct is an interface, but does not declare the method, we
        // need to start the search "upstairs"

        while (rct.toAst(ClassOrInterfaceDeclaration.class).get().isInterface()
                && !isDeclaringInterface(rct, name, jpSignature)) {
            rct = rct.getAncestors().get(1).getTypeDeclaration().orElseThrow();
        }

        ImmutableList<KeYJavaType> classList = ImmutableList.nil();
        classList = recFindImplementations(rct, name, jpSignature, classList);

        if (!declaresApplicableMethods(rct, name, jpSignature, rct)) {
            // ct has no implementation, go up
            List<ResolvedReferenceType> superTypes = rct.getAncestors();
            int k = 0;
            while (k < superTypes.size() && !declaresApplicableMethods(
                superTypes.get(k).getTypeDeclaration().orElseThrow(), name,
                jpSignature, superTypes.get(k).getTypeDeclaration().orElseThrow()))
                k++;
            if (k < superTypes.size()) {
                rct = superTypes.get(k).getTypeDeclaration().orElseThrow();
                KeYJavaType r = (KeYJavaType) mapping.resolvedDeclarationToKeY(rct);
                if (r == null) {
                    LOGGER.info("Type {}", rct.getName());
                } else {
                    classList = classList.append(r);
                }
            } // no implementation is needed if classes above are abstract
        }

        return mostSpecificFirst(classList);
    }

    /**
     * Orders the classes of a dispatch cascade such that no class precedes one of its subclasses.
     * The cascade tests the classes in this order, so the most specific implementation is
     * selected. The relative order of unrelated classes is kept.
     *
     * @param classes the classes that implement a method
     * @return the classes, each subclass before its superclasses
     */
    private ImmutableList<KeYJavaType> mostSpecificFirst(ImmutableList<KeYJavaType> classes) {
        final List<KeYJavaType> rest = new ArrayList<>(classes.toList());
        ImmutableList<KeYJavaType> result = ImmutableList.nil();
        while (!rest.isEmpty()) {
            KeYJavaType next = rest.get(0);
            for (KeYJavaType candidate : rest) {
                if (!candidate.equals(next) && isSubtype(candidate, next)) {
                    next = candidate;
                }
            }
            rest.remove(next);
            result = result.append(next);
        }
        return result;
    }


    // TODO(weigl): Implemented by @Drodt, no idea if it's correct
    private ImmutableList<KeYJavaType> recFindImplementations(
            ResolvedTypeDeclaration ct,
            String name, List<ResolvedType> signature, ImmutableList<KeYJavaType> result) {
        return recFindImplementations(ct, name, signature, result, new HashSet<>());
    }

    private ImmutableList<KeYJavaType> recFindImplementations(
            ResolvedTypeDeclaration ct,
            String name, List<ResolvedType> signature, ImmutableList<KeYJavaType> result,
            Set<ResolvedTypeDeclaration> visited) {
        if (declaresApplicableMethods(ct, name, signature, ct.asReferenceType())) {
            var r = typeConverter.getKeYJavaType(ct.getQualifiedName());
            if (r == null) {
                LOGGER.info("Type {}: {} not found", ct.getQualifiedName(), name);
                return result;
            } else if (!result.contains(r)) {
                result = result.prepend(r);
            }
        }

        List<ResolvedReferenceTypeDeclaration> classes = getAllRecoderSubtypes(result.head());

        // alpha sorting to make order deterministic
        var classesArray = classes.toArray(new ResolvedTypeDeclaration[0]);
        java.util.Arrays.sort(classesArray,
            (o1, o2) -> o2.getQualifiedName().compareTo(o1.getQualifiedName()));

        visited.add(ct);
        for (var c : classesArray) {
            if (!visited.contains(c)) {
                result = recFindImplementations(c, name, signature, result, visited);
            }
        }
        return result;
    }


    // TODO(weigl): Implemented by @Drodt, no idea if it's correct
    private boolean declaresApplicableMethods(ResolvedTypeDeclaration rt, String name,
            List<ResolvedType> signature, ResolvedReferenceTypeDeclaration context) {
        if (rt instanceof MethodResolutionCapability mrc) {
            var method = mrc.solveMethod(name, signature, false, context);
            return method.isSolved();
        }
        return false;
    }

    // TODO(weigl): Implemented by @Drodt, no idea if it's correct
    private boolean isDeclaringInterface(
            ResolvedTypeDeclaration ct, String name,
            List<ResolvedType> signature) {
        Debug.assertTrue(ct.isInterface());
        var id = ct.asInterface();
        var set = id.getDeclaredMethods();
        for (var m : set) {
            // TODO: check if m is visible for ct
            if (name.equals(m.getName())
                    && isCompatibleSignature(signature, m.formalParameterTypes()))
                return true;
        }
        return false;
    }

    // TODO(weigl): Implemented by @Drodt, no idea if it's correct
    private boolean isCompatibleSignature(List<ResolvedType> sig1, List<ResolvedType> sig2) {
        int sl1 = sig1.size();
        int sl2 = sig2.size();
        if (sl1 != sl2) // TODO: what about variadic signatures
            return false;
        for (int i = 0; i < sl1; ++i) {
            var t1 = sig1.get(i);
            var t2 = sig2.get(i);
            if (!isSubtype(t2, t1))
                return false;
        }
        return true;
    }
}
