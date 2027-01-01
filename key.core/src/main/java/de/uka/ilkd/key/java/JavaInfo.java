/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java;

import java.util.*;
import java.util.concurrent.ConcurrentHashMap;

import de.uka.ilkd.key.java.ast.ProgramElement;
import de.uka.ilkd.key.java.ast.abstraction.*;
import de.uka.ilkd.key.java.ast.abstraction.ClassType;
import de.uka.ilkd.key.java.ast.declaration.*;
import de.uka.ilkd.key.java.ast.declaration.MemberDeclaration;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.ast.reference.ExecutionContext;
import de.uka.ilkd.key.java.ast.reference.TypeRef;
import de.uka.ilkd.key.java.ast.reference.TypeReference;
import de.uka.ilkd.key.java.ast.statement.MethodBodyStatement;
import de.uka.ilkd.key.java.ast.statement.MethodFrame;
import de.uka.ilkd.key.java.transformations.pipeline.PipelineConstants;
import de.uka.ilkd.key.ldt.JavaDLTheory;
import de.uka.ilkd.key.ldt.MapLDT;
import de.uka.ilkd.key.logic.GenericArgument;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.JavaBlock;
import de.uka.ilkd.key.logic.JavaDLFieldNames;
import de.uka.ilkd.key.logic.op.*;
import de.uka.ilkd.key.logic.sort.ParametricSortDecl;
import de.uka.ilkd.key.logic.sort.ParametricSortInstance;
import de.uka.ilkd.key.speclang.Contract;
import de.uka.ilkd.key.speclang.ContractFactory;
import de.uka.ilkd.key.speclang.FunctionalOperationContract;
import de.uka.ilkd.key.speclang.HeapContext;
import de.uka.ilkd.key.speclang.SpecificationElement;

import org.key_project.logic.Name;
import org.key_project.logic.sort.Sort;
import org.key_project.util.ConcurrentLruCache;
import org.key_project.util.collection.DefaultImmutableSet;
import org.key_project.util.collection.ImmutableList;
import org.key_project.util.collection.ImmutableSet;
import org.key_project.util.collection.Pair;

import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

import static de.uka.ilkd.key.java.ast.declaration.ModifierKind.*;

/**
 * an instance serves as representation of a Java model underlying a DL formula. This class provides
 * calls to access the elements of the Java model using the KeY data structures only. Implementation
 * specific details like the use of Recoder is hidden in the field of type {@link KeYProgModelInfo}.
 * This class can be extended to provide further services.
 */
public final class JavaInfo {
    public static final Logger LOGGER = LoggerFactory.getLogger(JavaInfo.class);


    private final Services services;
    private final KeYProgModelInfo kpmi;
    private final EnclosingClasses enclosingClasses = new EnclosingClasses(this);

    /**
     * the type of null
     */
    private KeYJavaType nullType = null;

    // Caches for the getKeYJavaType methods. A single JavaInfo is shared across all parallel-prover
    // workers of a proof, so every access below is made thread-safe:
    // * sort2KJTCache / name2KJTCache are built-then-read. Each (re)build constructs a fresh map
    // locally and publishes it via the volatile field in one assignment, so a concurrent reader
    // never observes a half-populated map. Builds are serialized by cacheBuildLock.
    // * type2KJTCache also receives entries on the fly (getPrimitiveKeYJavaType), so it is a
    // ConcurrentHashMap; its lazy creation is serialized by cacheBuildLock.
    // * commonSubtypeCache is an access-ordered LRU (get() mutates), so all access synchronizes on
    // the cache instance.
    private volatile HashMap<Sort, List<KeYJavaType>> sort2KJTCache = null;
    private volatile ConcurrentHashMap<Type, KeYJavaType> type2KJTCache = null;
    private volatile HashMap<String, KeYJavaType> name2KJTCache = null;

    /** serializes (re)builds of the lazily populated caches above */
    private final Object cacheBuildLock = new Object();

    private final ConcurrentLruCache<Pair<KeYJavaType, KeYJavaType>, ImmutableList<KeYJavaType>> commonSubtypeCache =
        new ConcurrentLruCache<>(200);

    private volatile int nameCachedSize = 0;
    private volatile int sortCachedSize = 0;
    /**
     * Cached user-facing type view: all types minus {@link KeYJavaType#isInternal() internal} ones.
     * Rebuilt only when the type set grows (see {@link #getAllKeYJavaTypes(boolean)}).
     */
    private volatile Collection<KeYJavaType> userTypesCache = null;
    private volatile int userTypesCachedSize = 0;

    /**
     * When {@code true}, registering a new Java type is rejected (enforced in
     * {@link de.uka.ilkd.key.java.JavaService#readCompilationUnit}). The parallel prover seals the
     * type model for the duration of a multi-worker run, so a stray lazy type registration on the
     * proving path fails fast (a loud {@link IllegalStateException}) instead of racing the shared
     * model. All types are expected to be registered before proving starts -- see the
     * {@code ProblemInitializer} warm-up that pre-creates the default execution context.
     * Single-threaded proving never seals, so its behaviour is unchanged.
     */
    private volatile boolean typeRegistrationSealed = false;

    /**
     * The default execution context is for the case of program statements on the top level. It is
     * equivalent to a static class belonging the default package. This should only be used when
     * using KeY in academic mode, if the verification conditions are generated they "must" start
     * with a {@link MethodBodyStatement} or a
     * {@link MethodFrame}, which contains a valid execution context.
     */
    private ExecutionContext defaultExecutionContext;

    /**
     * caches the arrays' length attribute
     */
    private LocationVariable length;

    /**
     * caches the observer for {@code $inv}
     */
    private ObserverFunction inv;

    /**
     * caches the observer for {@code <inv_free>}
     */
    private ObserverFunction invFree;

    /**
     * the name of the class used as default execution context
     */
    static final String DEFAULT_EXECUTION_CONTEXT_CLASS = "__Default__";
    static final String DEFAULT_EXECUTION_CONTEXT_METHOD = "__defaultMethod__";

    private final HashMap<KeYJavaType, ObserverFunction> staticInvs = new LinkedHashMap<>();
    private final HashMap<KeYJavaType, ObserverFunction> staticFreeInvs = new LinkedHashMap<>();

    /**
     * creates a new JavaInfo object by giving a KeYProgModelInfo to access the Recoder SourceInfo
     * and using the given {@link Services} object.
     */
    JavaInfo(KeYProgModelInfo kpmi, Services s) {
        this.kpmi = kpmi;
        services = s;
    }

    /**
     * Returns the lookups in the lexically enclosing classes of a class.
     *
     * @return the lookups
     */
    public EnclosingClasses enclosingClasses() {
        return enclosingClasses;
    }

    /**
     * returns the underlying KeYProgModelInfo providing access to the Recoder structures.
     */
    public KeYProgModelInfo getKeYProgModelInfo() {
        return kpmi;
    }

    /**
     * convenience method that returns the Recoder-to-KeY mapping underlying the KeYProgModelInfo of
     * this JavaInfo
     */
    public KeYJPMapping rec2key() {
        return getKeYProgModelInfo().rec2key();
    }

    /**
     * Don't make this method public, use <code>Services</code> instead
     * <p>
     * returns the TypeConverter to translate program parts to their logic equivalent
     */
    private TypeConverter getTypeConverter() {
        return services.getTypeConverter();
    }

    /**
     * returns the services associated with this JavaInfo
     */
    public Services getServices() {
        return services;
    }

    // ------------------- common services ----------------------

    /**
     * returns the full name of a given {@link KeYJavaType}.
     *
     * @param t the KeYJavaType including the package prefix
     * @return the full name
     */
    public String getFullName(KeYJavaType t) {
        return kpmi.getFullName(t);
    }

    /**
     * creates a new TypeReference for the given KeYJavaType
     */
    public TypeReference createTypeReference(KeYJavaType kjt) {
        return new TypeRef(kjt);
    }

    public void resetCaches() {
        synchronized (cacheBuildLock) {
            sort2KJTCache = null;
            type2KJTCache = null;
            name2KJTCache = null;
            nameCachedSize = 0;
            sortCachedSize = 0;
            userTypesCache = null;
            userTypesCachedSize = 0;
        }
    }

    /**
     * looks up the fully qualifying name given by a String in the list of all available
     * KeYJavaTypes in the Java model
     *
     * @param fullName the String
     * @return the KeYJavaType with the name of the String
     */
    public KeYJavaType getTypeByName(String fullName) {
        fullName = translateArrayType(fullName);
        HashMap<String, KeYJavaType> cache = name2KJTCache;
        if (cache == null || kpmi.rec2key().keYTypes().size() > nameCachedSize) {
            cache = buildNameCache();
        }
        return cache.get(fullName);
    }

    /**
     * caches all known types using their qualified name as retrieval key
     *
     * @return the (re)built cache, published to {@link #name2KJTCache}
     */
    private HashMap<String, KeYJavaType> buildNameCache() {
        synchronized (cacheBuildLock) {
            // another worker may have (re)built the cache while we waited for the lock
            if (name2KJTCache != null && kpmi.rec2key().keYTypes().size() <= nameCachedSize) {
                return name2KJTCache;
            }
            var types = kpmi.rec2key().keYTypes();
            var cache = new LinkedHashMap<String, KeYJavaType>();
            for (final KeYJavaType type : types) {
                if (type.getJavaType() instanceof ArrayType) {
                    final ArrayType at = (ArrayType) type.getJavaType();
                    var old = cache.put(at.getFullName(), type);
                    assert old == null;
                    old = cache.put(at.getAlternativeNameRepresentation(), type);
                    assert old == null;
                } else {
                    var name = getFullName(type);
                    var old = cache.put(name, type);
                    assert old == null : "Already had KeYJavaType for name '" + name + "'";
                }
            }
            nameCachedSize = types.size();
            name2KJTCache = cache; // publish fully built map in a single volatile write
            return cache;
        }
    }


    /**
     * checks if name refers to a package
     *
     * @param name a String with the name to be checked
     * @return true iff name refers to a package
     */
    public boolean isPackage(String name) {
        return kpmi.isPackage(name);
    }

    /**
     * Translates things like int[] into [I, etc.
     */
    private String translateArrayType(String s) {
        if ("byte[]".equals(s)) {
            return "[B";
        } else if ("int[]".equals(s)) {
            return "[I";
        } else if ("long[]".equals(s)) {
            return "[J";
        } else if ("short[]".equals(s)) {
            return "[S";
        } else if ("char[]".equals(s)) {
            return "[C";
        }
        // Strangely, this one is not n
        // else if ("boolean[]".equals(s))
        // return "[Z";
        // Not sure if these are needed, commented out for efficiency
        // else if ("char[]".equals(s))
        // return "[C";
        // else if ("double[]".equals(s))
        // return "[D";
        // else if ("float[]".equals(s))
        // return "[F";
        // else if ("\\real[]".equals(s))
        // return "[R";
        // else if ("\\bigint[]".equals(s))
        // return "[Y";
        return s;
    }

    /**
     * looks up a KeYJavaType with given name. If the name is a fully qualifying name with package
     * prefix an element with this full name is taken. In case of an unqualified name to which no
     * type is found in the default package, the type is looked for in package
     * <code>cjava.lang</code>
     *
     * @param className the fully qualified class name (or an unqualified name from package
     *        java.lang)
     * @return a class matching the name
     */
    public KeYJavaType getTypeByClassName(String className) {
        return getTypeByClassName(className, null);
    }


    /**
     * Returns the user-facing KeYJavaTypes of the current program type model. Equivalent to
     * {@link #getAllKeYJavaTypes(boolean) getAllKeYJavaTypes(false)}, i.e. synthetic
     * {@link KeYJavaType#isInternal() internal} types (such as the {@code __Default__}
     * execution-context class) are excluded.
     *
     * @return all non-internal KeYJavaTypes of the current program type model
     */
    public Collection<KeYJavaType> getAllKeYJavaTypes() {
        return getAllKeYJavaTypes(false);
    }

    /**
     * Returns the KeYJavaTypes of the current program type model.
     *
     * @param includeInternal whether to include synthetic, {@link KeYJavaType#isInternal()
     *        internal}
     *        types such as the {@code __Default__} default-execution-context class. Pass
     *        {@code false} (the default of {@link #getAllKeYJavaTypes()}) for user-facing
     *        enumerations -- proof-obligation/specification browsing, "existing classes" queries --
     *        so those synthetic types stay hidden without every call site filtering them out.
     * @return the requested types. The {@code false} result is a cached view rebuilt only when the
     *         type set grows (mirroring {@link #getTypeByName}); both variants stay O(1) amortized.
     */
    public Collection<KeYJavaType> getAllKeYJavaTypes(boolean includeInternal) {
        if (includeInternal) {
            return kpmi.allTypes();
        }
        Collection<KeYJavaType> cache = userTypesCache;
        if (cache == null || kpmi.allTypes().size() > userTypesCachedSize) {
            cache = buildUserTypesCache();
        }
        return cache;
    }

    /**
     * (Re)builds the cache of user-facing (non-{@link KeYJavaType#isInternal() internal}) types.
     * Mirrors {@link #buildNameCache()}.
     *
     * @return the (re)built cache, published to {@link #userTypesCache}
     */
    private Collection<KeYJavaType> buildUserTypesCache() {
        synchronized (cacheBuildLock) {
            final Collection<KeYJavaType> all = kpmi.allTypes();
            // another worker may have (re)built the cache while we waited for the lock
            if (userTypesCache != null && all.size() <= userTypesCachedSize) {
                return userTypesCache;
            }
            final List<KeYJavaType> user = new ArrayList<>(all.size());
            for (final KeYJavaType type : all) {
                if (!type.isInternal()) {
                    user.add(type);
                }
            }
            final Collection<KeYJavaType> cache = Collections.unmodifiableCollection(user);
            userTypesCachedSize = all.size();
            userTypesCache = cache; // publish fully built collection in a single volatile write
            return cache;
        }
    }


    public KeYJavaType getPrimitiveKeYJavaType(PrimitiveType type) {
        if (type == null) {
            throw new IllegalArgumentException("Given type is null");
        }


        final ConcurrentHashMap<Type, KeYJavaType> typeCache = type2KJTCache;
        if (typeCache != null) {
            final KeYJavaType cached = typeCache.get(type);
            if (cached != null) {
                return cached;
            }
        }

        final HashMap<String, KeYJavaType> nameCache = name2KJTCache;
        if (nameCache != null && nameCache.containsKey(type.getName())) {
            return nameCache.get(type.getName());
        }

        Name ldtName;
        if (type.getName().startsWith("\\dl_")) {
            ldtName = new Name(type.getName().substring(4)); // remove '\\dl_' prefix
        } else {
            ldtName = type.getCorrespondingLDTName();
        }

        Sort sort;
        if (type == PrimitiveType.JAVA_MAP) {
            ParametricSortDecl mapSort =
                services.getNamespaces().parametricSorts().lookup(MapLDT.NAME);
            if (mapSort == null) {
                throw new IllegalStateException(
                    "Could not find parametric sort " + ldtName + " for type: " + type);
            }
            ImmutableList<GenericArgument> args = ImmutableList.of(
                new GenericArgument(JavaDLTheory.ANY), new GenericArgument(JavaDLTheory.ANY));
            sort = ParametricSortInstance.get(mapSort, args, services);
        } else {
            sort = services.getNamespaces().lookupSortOrAlias(ldtName);
        }

        if (sort == null) {
            throw new IllegalStateException(
                "Could not find sort " + ldtName + " for type: " + type);
        }

        KeYJavaType result = new KeYJavaType(type, sort);
        final ConcurrentHashMap<Type, KeYJavaType> cacheForPut = type2KJTCache;
        if (cacheForPut != null) {
            // adopt the winner so concurrent misses converge on a single KeYJavaType instance
            final KeYJavaType existing = cacheForPut.putIfAbsent(type, result);
            if (existing != null) {
                return existing;
            }
        }

        return result;
    }


    /**
     * returns a primitive KeYJavaType matching the given typename.
     */
    @Nullable
    public KeYJavaType getPrimitiveKeYJavaType(String typename) {
        PrimitiveType type = PrimitiveType.getPrimitiveType(typename);
        if (type != null) {
            return getPrimitiveKeYJavaType(type);
        } else {
            return null;
        }
    }

    /**
     * returns a KeYJavaType (either primitive of object type) having the full name of the given
     * String fullName
     *
     * @param fullName a String with the type name to lookup
     */
    public KeYJavaType getKeYJavaType(String fullName) {
        KeYJavaType result = getPrimitiveKeYJavaType(fullName);
        return (result == null ? getTypeByClassName(fullName) : result);
    }


    /**
     * Returns whether a field, method or member class declared in {@code declaring} is a member
     * of {@code type} (JLS 8.2, 8.5). It is a member if {@code type} is {@code declaring}, or if
     * {@code type} is a subtype of {@code declaring} and inherits it. A private member is not
     * inherited. A member with package access is inherited only if {@code type} and all classes
     * between it and {@code declaring} are in the package of {@code declaring}. A member of an
     * interface is public (JLS 9.3, 9.4).
     *
     * @param type a class
     * @param member a field, method or member class
     * @param declaring the class that declares {@code member}
     * @return true if {@code member} is a member of {@code type}
     */
    public boolean isMember(KeYJavaType type, MemberDeclaration member, KeYJavaType declaring) {
        if (type.equals(declaring)) {
            return true;
        }
        if (!isSubtype(type, declaring) || member.isPrivate()) {
            return false;
        }
        if (member.isPublic() || member.isProtected()
                || declaring.getJavaType() instanceof ClassType c && c.isInterface()) {
            return true;
        }
        KeYJavaType current = type;
        while (current != null && !current.equals(declaring)) {
            if (!samePackage(current, declaring)) {
                return false;
            }
            current = getSuperclass(current);
        }
        return true;
    }

    /**
     * Returns whether two types belong to the same package.
     *
     * @param a a type
     * @param b a type
     * @return true if {@code a} and {@code b} are in the same package
     */
    public boolean samePackage(KeYJavaType a, KeYJavaType b) {
        return packageOf(a).equals(packageOf(b));
    }

    /**
     * Returns the name of the package of a type, or the empty string for the unnamed package. The
     * package of a nested type is the package of its outermost enclosing type.
     */
    private String packageOf(KeYJavaType type) {
        final var prefix = enclosingClasses.outermostClass(type).createPackagePrefix();
        return prefix == null || !isPackage(prefix.toString()) ? "" : prefix.toString();
    }

    /**
     * returns true iff the given subType KeYJavaType is a sub type of the given KeYJavaType
     * superType.
     */
    public boolean isSubtype(KeYJavaType subType, KeYJavaType superType) {
        return kpmi.isSubtype(subType, superType);
    }

    public boolean isInterface(KeYJavaType t) {
        return (t.getJavaType() instanceof InterfaceDeclaration);
    }


    /**
     * Checks whether the type is declared as final. Returns false for all primitive and array
     * types.
     *
     * @param kjt
     * @return
     */
    public boolean isFinal(KeYJavaType kjt) {
        return kpmi.isFinal(kjt);
    }

    public static boolean isPrivate(KeYJavaType kjt) {
        final Type t = kjt.getJavaType();
        if (t instanceof ClassType) {
            return ((ClassType) t).isPrivate();
        } else if (t instanceof ArrayType at) {
            return isPrivate(at.getBaseType().getKeYJavaType());
        } else // primitive type or null
        {
            return true;
        }
    }

    public static boolean isVisibleTo(SpecificationElement ax, KeYJavaType visibleTo) {
        final KeYJavaType kjt = ax.getKJT();
        // elements of private types are not visible
        if (isPrivate(kjt)) {
            return kjt.equals(visibleTo);
        }
        // TODO: package information not yet available
        // BUGFIX: package-private is understood as private (see bug #1268)
        final boolean visibleToPackage = false;
        final ModifierKind visibility = ax.getVisibility();
        // package private is modelled as null
        assert visibility == null || visibility.isVisibility();

        if (PUBLIC == visibility) {
            return true;
        }

        if (ModifierKind.allowsInheritance(visibility)) {
            return visibleTo.getSort().extendsTrans(kjt.getSort()) || visibleToPackage;
        }

        if (visibility == null || visibility == JML_PACKAGE) {
            return visibleToPackage;
        } else {
            return kjt.equals(visibleTo);
        }
    }

    /**
     * returns a KeYJavaType having the given sort
     */
    public @Nullable KeYJavaType getKeYJavaType(Sort sort) {
        List<KeYJavaType> l = lookupSort2KJTCache(sort);
        if (l != null && l.size() > 0) {
            // Return first KeYJavaType found for sort.
            return l.get(0);
        }

        // sort not found in sort2KJTCache
        Name n = sort.name();
        PrimitiveType pt = PrimitiveType.getPrimitiveTypeByLDT(n);
        if (pt != null) {
            return getPrimitiveKeYJavaType(pt);
        }

        // sort not found
        return null;
    }

    private HashMap<Sort, List<KeYJavaType>> updateSort2KJTCache() {
        HashMap<Sort, List<KeYJavaType>> cache = sort2KJTCache;
        if (cache != null && kpmi.rec2key().size() <= sortCachedSize) {
            return cache;
        }
        synchronized (cacheBuildLock) {
            // another worker may have (re)built the cache while we waited for the lock
            if (sort2KJTCache != null && kpmi.rec2key().size() <= sortCachedSize) {
                return sort2KJTCache;
            }
            var newCache = new HashMap<Sort, List<KeYJavaType>>();
            for (final KeYJavaType oKJT : kpmi.allTypes()) {
                Sort s = oKJT.getSort();
                List<KeYJavaType> l = newCache.computeIfAbsent(s, k -> new LinkedList<>());
                if (!l.contains(oKJT)) {
                    l.add(oKJT);
                }
            }
            sortCachedSize = kpmi.rec2key().size();
            sort2KJTCache = newCache; // publish fully built map in a single volatile write
            return newCache;
        }
    }

    public List<KeYJavaType> lookupSort2KJTCache(Sort sort) {
        return updateSort2KJTCache().get(sort);
    }

    /**
     * returns the KeYJavaType belonging to the given Type t
     */
    public KeYJavaType getKeYJavaType(Type t) {
        ConcurrentHashMap<Type, KeYJavaType> cache = type2KJTCache;
        if (cache == null) {
            cache = buildType2KJTCache();
        }
        if (t instanceof PrimitiveType) {
            return getPrimitiveKeYJavaType((PrimitiveType) t);
        } else {
            return cache.get(t);
        }
    }

    /**
     * lazily builds the {@link Type} to {@link KeYJavaType} cache
     *
     * @return the built cache, published to {@link #type2KJTCache}
     */
    private ConcurrentHashMap<Type, KeYJavaType> buildType2KJTCache() {
        synchronized (cacheBuildLock) {
            if (type2KJTCache != null) {
                return type2KJTCache;
            }
            var cache = new ConcurrentHashMap<Type, KeYJavaType>();
            for (final KeYJavaType type : kpmi.allTypes()) {
                final Type javaType = type.getJavaType();
                // a ConcurrentHashMap rejects null keys; such entries were never retrievable by a
                // (non-null) Type lookup anyway, so skipping them preserves behaviour
                if (javaType != null) {
                    cache.put(javaType, type);
                }
            }
            type2KJTCache = cache; // publish fully built map in a single volatile write
            return cache;
        }
    }

    /**
     * returns all methods from the given Type as IProgramMethods
     */
    public List<IProgramMethod> getAllProgramMethods(KeYJavaType kjt) {
        return kpmi.getAllProgramMethods(kjt);
    }

    /**
     * returns all methods declared in the given Type as IProgramMethods
     */
    public List<ProgramMethod> getAllProgramMethodsLocallyDeclared(KeYJavaType kjt) {
        return kpmi.getAllProgramMethodsLocallyDeclared(kjt);
    }


    public List<IProgramMethod> getConstructors(KeYJavaType kjt) {
        return kpmi.getConstructors(kjt);
    }

    /**
     * Returns the most specific constructor of a class that is applicable to the given argument
     * types and accessible from the invocation context (JLS 15.9.3).
     *
     * @param kjt the class
     * @param signature the types of the arguments
     * @param invocationContext the class that contains the call
     * @param instanceCreation whether a class instance creation expression without class body
     *        calls the constructor; it accesses a protected constructor only in the package of
     *        the constructor (JLS 6.6.2.2)
     * @return the constructor, or null if there is none
     */
    public IProgramMethod getConstructor(KeYJavaType kjt, ImmutableList<KeYJavaType> signature,
            KeYJavaType invocationContext, boolean instanceCreation) {
        return kpmi.getConstructor(kjt, signature, invocationContext,
            services.getJavaService().getProgramFactory().getTypeSolver(), instanceCreation);
    }

    /**
     * Returns the class that contains the code of an execution context. The code accesses members
     * and constructors from this class (JLS 6.6.1). Code without execution context, as the program
     * of a problem, is executed in the {@link #getDefaultExecutionContext() default execution
     * context}.
     *
     * @param ec the execution context, or null
     * @return the class
     */
    public KeYJavaType getContainingClass(@Nullable ExecutionContext ec) {
        return (ec == null || ec.getTypeReference() == null ? getDefaultExecutionContext() : ec)
                .getTypeReference().getKeYJavaType();
    }

    /**
     * Returns the normal form {@code $init} of a constructor. It has the parameters of the
     * constructor. In an inner class the enclosing instance is an additional first parameter.
     *
     * @param constructor the constructor
     * @return the normal form
     */
    public IProgramMethod getNormalForm(IProgramMethod constructor) {
        final KeYJavaType type = constructor.getContainerType();
        final int additional =
            getAttribute(PipelineConstants.IMPLICIT_ENCLOSING_THIS, type) == null ? 0 : 1;
        for (IProgramMethod method : getAllProgramMethodsLocallyDeclared(type)) {
            if (method.getName().equals(PipelineConstants.CONSTRUCTOR_NORMALFORM_IDENTIFIER)
                    && method.getParamTypes().skip(additional)
                            .equals(constructor.getParamTypes())) {
                return method;
            }
        }
        throw new IllegalArgumentException("No normal form of the constructor " + constructor);
    }

    /**
     * Returns the normal form {@code $init} of the constructor that a class instance creation
     * expression without class body calls (JLS 15.9.3, 6.6.2.2).
     *
     * @param classType the class of the created object
     * @param signature the types of the arguments of the normal form
     * @param context the class that contains the class instance creation expression
     * @return the normal form, or null if no accessible constructor is applicable
     */
    public IProgramMethod getNormalFormOfInstanceCreation(KeYJavaType classType,
            Iterable<KeYJavaType> signature, KeYJavaType context) {
        return kpmi.getNormalFormOfInstanceCreation(classType, signature, context);
    }

    /**
     * returns the program methods defined in the given KeYJavaType with name m and the list of
     * types as signature of the method
     *
     * @param classType the KeYJavaType of the class where to look for the method
     * @param methodName the name of the method
     * @param signature a IList<Type> with the arguments types
     * @param context the KeYJavaType of the class context from <em>where</em> the method is called
     * @return a matching program method
     */
    public IProgramMethod getProgramMethod(KeYJavaType classType, String methodName,
            Iterable<KeYJavaType> signature, KeYJavaType context) {
        return kpmi.getProgramMethod(classType, methodName, signature, context);
    }

    @Nullable
    private IProgramMethod getProgramMethodFromPartialSignature(KeYJavaType classType,
            String methodName, List<List<KeYJavaType>> signature,
            ImmutableList<KeYJavaType> partialSignature, KeYJavaType context) {
        if (signature.isEmpty()) {
            return getProgramMethod(classType, methodName, partialSignature, context);
        } else {
            List<KeYJavaType> types = signature.get(0);
            assert !types.isEmpty();
            for (KeYJavaType t : types) {
                IProgramMethod programMethod = getProgramMethodFromPartialSignature(classType,
                    methodName, signature.subList(1, signature.size()), partialSignature.append(t),
                    context);
                if (programMethod != null) {
                    return programMethod;
                }
            }
        }
        return null;
    }

    /*
     * Takes for each signature entry a list of types for all of which a corresponding
     * IProgramMethod is looked up. Several types must be considered if for one sort several
     * KeYJavaTypes must be considered. This is the case for sort int in KeY, which has the
     * following as possible corresponding KeYJavaTypes: char, byte, short, int, long
     */
    @Nullable
    public IProgramMethod getProgramMethod(KeYJavaType classType, String methodName,
            List<List<KeYJavaType>> signature, KeYJavaType context) {
        ImmutableList<KeYJavaType> partialSignature = ImmutableList.nil();
        return getProgramMethodFromPartialSignature(classType, methodName, signature,
            partialSignature, context);
    }

    /**
     * returns the program method defined in the KeYJavaType of the program variable clv, with the
     * name m, and the KeYJavaTypes of the given array of program variables as signatures.
     *
     * @param classType the KeYJavaType of the class where to look for the method
     * @param methodName the name of the method
     * @param args an array of ProgramVariables as the arguments of the method
     * @return a matching program method
     */
    public IProgramMethod getProgramMethod(KeYJavaType classType, String methodName,
            ProgramVariable[] args, KeYJavaType context) {
        List<KeYJavaType> types = new ArrayList<>(args.length);
        for (ProgramVariable arg : args) {
            types.add(arg.getKeYJavaType());
        }
        return getProgramMethod(classType, methodName, types, context);
    }

    public IProgramMethod getToplevelPM(KeYJavaType kjt, String methodName,
            ImmutableList<KeYJavaType> sig) {
        return findToplevelPM(kjt, methodName, sig, kjt);
    }

    /* This method has been introduced as bugfix to #1487 */
    private IProgramMethod findToplevelPM(KeYJavaType kjt, String methodName,
            ImmutableList<KeYJavaType> sig, KeYJavaType context) {

        List<KeYJavaType> allSupertypes = getAllSupertypes(kjt);
        allSupertypes.remove(kjt);
        for (KeYJavaType sup : allSupertypes) {
            final IProgramMethod result = findToplevelPM(sup, methodName, sig, context);
            if (result != null) {
                return result;
            }
        }
        return getProgramMethod(kjt, methodName, sig, context);
    }

    public IProgramMethod getToplevelPM(KeYJavaType kjt, IProgramMethod pm) {
        final String methodName = pm.getName();
        final ImmutableList<KeYJavaType> sig = ImmutableList.<KeYJavaType>nil()
                .append(pm.getParamTypes().toArray(new KeYJavaType[pm.getNumParams()]));
        return getToplevelPM(kjt, methodName, sig);
    }

    private List<List<KeYJavaType>> termArrayToSignature(JTerm[] args) {
        List<List<KeYJavaType>> signature = new LinkedList<>();
        for (JTerm arg : args) {
            signature.add(lookupSort2KJTCache(arg.sort()));
        }
        return signature;
    }

    public JTerm getStaticProgramMethodTerm(String methodName, JTerm[] args, String className) {
        List<List<KeYJavaType>> signature = termArrayToSignature(args);
        KeYJavaType classKJT = getTypeByClassName(className);
        IProgramMethod pm = getProgramMethod(classKJT, methodName, signature, classKJT);
        return getTermFromProgramMethod(pm, methodName, className, args, null);
    }

    public JTerm getProgramMethodTerm(JTerm prefix, String methodName, JTerm[] args,
            String className,
            boolean traverseHierarchy) {

        /*
         * This is just a safety measure. To avoid null pointers, try to call
         * getStaticProgramMethodTerm() directly, if possible.
         */
        if (prefix == null) {
            return getStaticProgramMethodTerm(methodName, args, className);
        }

        List<List<KeYJavaType>> signature = termArrayToSignature(args);
        IProgramMethod pm = null;
        KeYJavaType classKJT = getTypeByClassName(className);
        /*
         * Method is referenced from a non-static context.
         */
        if (traverseHierarchy) {
            /*
             * Traverse type hierarchy to find a method with the specified name.
             */
            List<KeYJavaType> allSupertypes = kpmi.getAllSupertypes(classKJT);
            for (int i = allSupertypes.size() - 1; i >= 0; i--) {
                KeYJavaType next = allSupertypes.get(i);
                var method = getProgramMethod(next, methodName, signature, next);
                if (method != null && !(method.isPrivate() && !next.equals(classKJT))) {
                    /*
                     * Private methods from supertypes are not visible in their subtypes. They will
                     * not be selected here.
                     */
                    pm = method;
                    break;
                }
            }
        } else {
            /*
             * Do not traverse type hierarchy. pm stays null in case classKJT does not contain a
             * method with the specified name.
             */
            pm = getProgramMethod(classKJT, methodName, signature, classKJT);
        }
        return getTermFromProgramMethod(pm, methodName, className, args, prefix);
    }

    public JTerm getTermFromProgramMethod(IProgramMethod pm, String methodName, String className,
            JTerm[] args, JTerm prefix) throws IllegalArgumentException {
        if (pm == null) {
            throw new IllegalArgumentException(
                "Program method " + methodName + " in " + className + " not found.");
        }
        JTerm[] subs = new JTerm[pm.getHeapCount(services) * pm.getStateCount() + args.length
                + (pm.isStatic() ? 0 : 1)];
        int offset = 0;
        for (LocationVariable heap : HeapContext.getModifiableHeaps(services, false)) {
            if (offset >= pm.getHeapCount(services)) {
                break;
            }
            subs[offset++] = services.getTermBuilder().var(heap);
        }
        if (!pm.isStatic()) {
            subs[offset++] = prefix;
        }
        for (int i = 0; offset < subs.length; i++, offset++) {
            subs[offset] = args[i];
        }
        className = translateArrayType(className);
        assert pm.getReturnType() != null;
        if (pm.isVoid()) {
            throw new IllegalArgumentException("Program method " + methodName + " in " + className
                + " must have" + " a non-void type.");
        }
        return services.getTermBuilder().tf().createTerm(pm, subs);
    }


    /**
     * retrieves the direct extended superclass for the given class
     *
     * @param type the KeYJavaType of the type whose superclass has to be determined
     * @return KeYJavaType of the extended supertype
     */
    public KeYJavaType getSuperclass(KeYJavaType type) {
        KeYJavaType result = null;
        final ClassType javaType = (ClassType) type.getJavaType();

        if (javaType.isInterface()) {
            return null;
        }

        final ImmutableList<KeYJavaType> localSupertypes = javaType.getSupertypes();
        final Iterator<KeYJavaType> it = localSupertypes.iterator();
        while (result == null && it.hasNext()) {
            final KeYJavaType keYType = it.next();
            if (!((ClassType) keYType.getJavaType()).isInterface()) {
                result = keYType;
            }
        }

        if (result == null && ((ClassDeclaration) javaType).isAnonymousClass()) {
            for (Sort sort : type.getSort().extendsSorts()) {
                Sort s = sort;
                if (!((ClassType) getKeYJavaType(s).getJavaType()).isInterface()) {
                    return getKeYJavaType(s);
                }
            }
        }

        if (result == null) {
            result = getJavaLangObject();
        }

        return result;
    }

    /**
     * gets an array of expression and returns a list of types
     */
    private ImmutableList<KeYJavaType> getKeYJavaTypes(ImmutableList<? extends Expression> args) {
        ImmutableList<KeYJavaType> result = ImmutableList.nil();
        if (args != null) {
            for (int i = args.size() - 1; i >= 0; i--) {
                final Expression argument = args.get(i);
                result = result.prepend(getTypeConverter().getKeYJavaType(argument));
            }
        }
        return result;
    }


    /**
     * retrieves the signature according to the given expressions
     *
     * @param arguments ArrayOf<Expression> of which we try to construct a signature
     * @return the signature
     */
    public ImmutableList<KeYJavaType> createSignature(
            ImmutableList<? extends Expression> arguments) {
        return getKeYJavaTypes(arguments);
    }

    /**
     * retrieves all attributes locally declared in class <tt>cl</tt> (inclusive the implicit
     * attributes) The returned list is in source code order.
     *
     * @param classDecl the ClassDeclaration whose attributes shall be collected
     * @return all attributes declared in class <tt>cl</tt>
     */
    public ImmutableList<Field> getAllFields(TypeDeclaration classDecl) {
        return filterLocalDeclaredFields(classDecl, Filter.TRUE);
    }

    /**
     * retrieves all attributes locally declared in class <tt>cl</tt> (inclusive the implicit
     * attributes) satisfying the given filter The returned list is in source code order.
     *
     * @param classDecl the ClassDeclaration whose attributes shall be collected
     * @param filter the Filter to be satisifed by the attributes to be returned
     * @return all attributes declared in class <tt>cl</tt> satisfying the given filter
     */
    private ImmutableList<Field> filterLocalDeclaredFields(TypeDeclaration classDecl,
            Filter filter) {
        ImmutableList<Field> fields = ImmutableList.nil();
        final ImmutableList<MemberDeclaration> members = classDecl.getMembers();
        for (int i = members.size() - 1; i >= 0; i--) {
            final MemberDeclaration member = members.get(i);
            if (member instanceof FieldDeclaration) {
                final ImmutableList<FieldSpecification> specs =
                    ((FieldDeclaration) member).getFieldSpecifications();
                for (int j = specs.size() - 1; j >= 0; j--) {
                    final FieldSpecification fieldSpec = specs.get(j);
                    if (filter.isSatisfiedBy(fieldSpec)) {
                        fields = fields.prepend(fieldSpec);
                    }
                }
            }
        }
        return fields;
    }

    // ----------------- parsing services --------------------------

    /**
     * reads a Java block given as a String
     */
    public JavaBlock readJavaBlock(String java) {
        return services.getJavaService().readBlockWithProgramVariables(java);
    }

    /**
     * retrieves a field with the given name out of the list
     *
     * @param programName a String with the name of the field to be looked for
     * @param fields the IList<Field> where we have to look for the field
     * @return the program variable of the given name or null if not found
     */
    private ProgramVariable find(String programName, Iterable<Field> fields) {
        for (Field field : fields) {
            if (programName.equals(field.getProgramName())) {
                return (ProgramVariable) field.getProgramVariable();
            }
        }
        return null;
    }

    /**
     * extracts all fields out of fielddeclaration
     *
     * @param field the FieldDeclaration of which the field specifications have to be extracted
     * @return a IList<Field> the includes all field specifications found int the field declaration
     *         of the given list
     */
    private ImmutableList<Field> getFields(FieldDeclaration field) {
        ImmutableList<Field> result = ImmutableList.nil();
        final ImmutableList<FieldSpecification> spec = field.getFieldSpecifications();
        for (int i = spec.size() - 1; i >= 0; i--) {
            result = result.prepend(spec.get(i));
        }
        return result;
    }

    /**
     * extracts all field specifications out of the given list. Therefore it descends into field
     * declarations.
     *
     * @param list the ArrayOf<MemberDeclaration> with the members of a type declaration
     * @return a IList<Field> the includes all field specifications found int the field declaration
     *         of the given list
     */
    private ImmutableList<Field> getFields(ImmutableList<MemberDeclaration> list) {
        ImmutableList<Field> result = ImmutableList.nil();
        for (int i = list.size() - 1; i >= 0; i--) {
            final MemberDeclaration pe = list.get(i);
            if (pe instanceof FieldDeclaration) {
                result = result.append(getFields((FieldDeclaration) pe));
            }
        }
        return result;
    }

    /**
     * returns the programvariable for the specified attribute. The attribute has to be fully
     * qualified, i.e. <tt>declarationType::attributeName</tt>
     *
     * @param fullyQualifiedName the String with the fully qualified attribute name
     * @return an attribute program variable of the given name
     * @throws IllegalArgumentException if the given name is not fully qualified
     */
    public ProgramVariable getAttribute(String fullyQualifiedName) {
        final JavaDLFieldNames.ParsedFieldName parsedName =
            JavaDLFieldNames.split(fullyQualifiedName);

        if (parsedName.scope() == null) {
            throw new IllegalArgumentException(
                fullyQualifiedName + " is not a fully qualified attribute name");
        }

        return getAttribute(parsedName.nameWithoutFieldPrefix(), parsedName.scope());
    }


    /**
     * returns the programvariable for the specified attribute declared in the specified class
     *
     * @param programName the String with the name of the attribute
     * @param qualifiedClassName the String with the full (inclusive package) qualified class name
     * @return the attribute program variable of the given name
     * @throws IllegalArgumentException if the qualified class name is empty or null
     * @throws UnknownJavaTypeException if the qualified name refers to an unknown type
     */
    public ProgramVariable getAttribute(String programName, String qualifiedClassName) {
        if (qualifiedClassName == null || qualifiedClassName.isEmpty()) {
            throw new IllegalArgumentException("Missing qualified classname");
        }

        KeYJavaType kjt = null;
        try {
            kjt = getTypeByClassName(qualifiedClassName);
        } catch (Exception e) {
            if (qualifiedClassName.endsWith("]")) {
                readJavaBlock("{" + qualifiedClassName + " k;}");
                kjt = getKeYJavaType(qualifiedClassName);
            }
        }

        if (kjt == null) {
            throw new UnknownJavaTypeException("Java type '" + qualifiedClassName + "' not known.");
        }

        return getAttribute(programName, kjt);
    }


    /**
     * returns the program variable representing the attribute of the given name declared locally in
     * class <tt>classType</tt>
     *
     * @param name String containing the name of the attribute
     * @param classType the KeYJavaType representing the class where to look for the attribute
     * @return the attribute of the given name declared in <tt>classType</tt>
     */
    public ProgramVariable getAttribute(final String name, KeYJavaType classType) {
        if (classType != null) {
            if (classType.getJavaType() instanceof ArrayDeclaration) {
                ProgramVariable res =
                    find(name,
                        getFields(((ArrayDeclaration) classType.getJavaType()).getMembers()));
                if (res == null) {
                    return getAttribute(name, getJavaLangObject());
                }
                return res;
            } else {
                for (Field field : kpmi.getAllFieldsLocallyDeclaredIn(classType)) {
                    if (field.getName().equals(name) || field.getProgramName().equals(name)) {
                        return (ProgramVariable) field.getProgramVariable();
                    }
                }
            }
        }
        return null;
    }

    /*
     * Traverses the type hierarchy to find the first {@link KeYJavaType} in which a field of name
     * {@code fieldName} is declared, starting from parameter {@code kjt}. And then returns a {@link
     * ProgramVariable} for that field/type combination.
     *
     * Type detection in this method is canonical, i.e. selecting a field of name {@code fieldName}
     * on an object of (dynamic) type {@code kjt} during Java program execution would end up in the
     * same type as the type of the returned {@link ProgramVariable}.
     */
    public ProgramVariable getCanonicalFieldProgramVariable(String fieldName, KeYJavaType kjt) {
        ImmutableList<ProgramVariable> allAttributes = getAllAttributes(fieldName, kjt, false);
        if (allAttributes.isEmpty()) {
            return null;
        } else if (kjt.getJavaType() instanceof ArrayType) {
            return allAttributes.head();
        } else {
            return allAttributes.reverse().head();
        }
    }

    public ImmutableList<ProgramVariable> getAllAttributes(String programName, KeYJavaType type) {
        return getAllAttributes(programName, type, true);
    }

    /**
     * returns a list of all attributes with the given program name declared in one of
     * <tt>type</tt>'s sub- or supertype including its own attributes <strong>Attention:</strong>
     * The type must not denote the null type
     * </ol>
     *
     * @param programName the String with name of the attribute as declared in a program
     * @param type the KeYJavaType specifying the part of the hierarchy where to look for
     * @param traverseSubtypes The method will visit subtypes of {@code type} while traversing its
     *        type hierarchy iff this is set to true. Otherwise only supertypes will be visited.
     * @return list of found attributes with name <tt>programName</tt>
     */
    public ImmutableList<ProgramVariable> getAllAttributes(String programName, KeYJavaType type,
            boolean traverseSubtypes) {
        ImmutableList<ProgramVariable> result = ImmutableList.nil();

        if (!(type.getSort().extendsTrans(objectSort()))) {
            return result;
        }

        if (type.getJavaType() instanceof ArrayType) {
            ProgramVariable var =
                find(programName, getFields(((ArrayDeclaration) type.getJavaType()).getMembers()));
            if (var != null) {
                result = result.prepend(var);
            }
            var = getAttribute(programName, getJavaLangObject());
            if (var != null) {
                result = result.prepend(var);
            }
            return result;
        }


        // the assert statements below are not for fun, some methods rely
        // on the correct order
        List<KeYJavaType> hierarchy = kpmi.getAllSupertypes(type);
        if (traverseSubtypes) {
            var subTypes = kpmi.getAllSubtypes(type);
            assert !subTypes.contains(type);
            hierarchy.addAll(subTypes);
        }

        // weigl: unclear assertion: assert hierarchy.head() == type;


        for (KeYJavaType st : hierarchy) {
            if (st != null) {
                final ProgramVariable var = getAttribute(programName, st);
                if (var != null) {
                    result = result.prepend(var);
                }
            }
        }

        return result;
    }

    public KeYJavaType getJavaLangObject() {
        return services.getJavaService().getTypeConverter().getObjectType();
    }


    /**
     * returns the KeYJavaType for class java.lang.Clonable
     */
    public KeYJavaType getJavaLangCloneable() {
        return services.getJavaService().getTypeConverter().getCloneableType();
    }

    /**
     * returns the KeYJavaType for class <tt>java.io.Serializable</tt>
     */
    public KeYJavaType getJavaIoSerializable() {
        return services.getJavaService().getTypeConverter().getSerializableType();
    }

    /**
     * returns the KeYJavaType for class java.lang.Object
     */
    public Sort objectSort() {
        if (getJavaLangObject() == null) {
            return services.getNamespaces().sorts().lookup("java.lang.Object");
        } else {
            return getJavaLangObject().getSort();
        }
    }

    /**
     * returns the KeYJavaType for class java.lang.Cloneable
     */
    public Sort cloneableSort() {
        if (getJavaLangCloneable() == null) {
            return services.getNamespaces().sorts().lookup("java.lang.Cloneable");
        } else {
            return getJavaLangCloneable().getSort();
        }
    }

    /**
     * returns the KeYJavaType for class java.io.Serializable
     */
    public Sort serializableSort() {
        if (getJavaIoSerializable() == null) {
            return services.getNamespaces().sorts().lookup("java.io.Serializable");
        } else {
            return getJavaIoSerializable().getSort();
        }
    }

    public Sort nullSort() {
        return getNullType().getSort();
    }

    /**
     * tests if sort represents java.lang.Object, java.lang.Cloneable or java.io.Serializable
     */
    public boolean isAJavaCommonSort(Sort sort) {
        return sort == getJavaLangObject().getSort() ||
                sort == getJavaLangCloneable().getSort() ||
                sort == getJavaIoSerializable().getSort();
    }

    /**
     * returns the KeYJavaType representing the type of 'null'
     */
    public KeYJavaType getNullType() {
        if (nullType == null) {
            nullType = getTypeByClassName("null");
            assert nullType != null : "we should already have the nulltype in the map";
        }
        return nullType;
    }


    /**
     * returns the default execution context. This is equivalent to executing the program in a
     * static method of a class placed in the default package
     *
     * @return the default execution context
     */
    public synchronized ExecutionContext getDefaultExecutionContext() {
        if (defaultExecutionContext == null) {
            // Register the synthetic __Default__ class only if it is not already in the (shared)
            // Java model. A copied Services shares its JavaService -- which owns the parsed model
            // --
            // so once any JavaInfo has registered __Default__ every copy can look it up rather than
            // re-parse it. Re-parsing per proof registers a type lazily on the proving path, which
            // races under the parallel prover (and repeats work needlessly). The single, load-time
            // registration is done by the ProblemInitializer warm-up.
            KeYJavaType kjt = getTypeByClassName(DEFAULT_EXECUTION_CONTEXT_CLASS);
            if (kjt == null) {
                services.getJavaService()
                        .readCompilationUnit("public class %s { void %s() {} }"
                                .formatted(DEFAULT_EXECUTION_CONTEXT_CLASS,
                                    DEFAULT_EXECUTION_CONTEXT_METHOD));
                kjt = getTypeByClassName(DEFAULT_EXECUTION_CONTEXT_CLASS);
            }
            // The synthetic __Default__ class is registered in the (shared) model -- now at load
            // time via the ProblemInitializer warm-up -- but it is not a user class. Mark it so it
            // is hidden from user-facing type enumerations (getAllKeYJavaTypes(false)); drop the
            // user-types cache in case it was built between registering and marking the type.
            kjt.markInternal();
            userTypesCache = null;
            defaultExecutionContext = new ExecutionContext(new TypeRef(kjt), getToplevelPM(kjt,
                DEFAULT_EXECUTION_CONTEXT_METHOD, ImmutableList.nil()), null);
        }
        return defaultExecutionContext;
    }

    /**
     * Seals the Java type model: any subsequent attempt to register a new type (via
     * {@link de.uka.ilkd.key.java.JavaService#readCompilationUnit}) throws. Used by the parallel
     * prover to fail fast if a lazy type registration reaches the proving path. Idempotent.
     */
    public void sealTypeRegistration() {
        typeRegistrationSealed = true;
    }

    /** Lifts a {@link #sealTypeRegistration() seal}; the model accepts new types again. */
    public void unsealTypeRegistration() {
        typeRegistrationSealed = false;
    }

    /** @return whether the type model is currently {@link #sealTypeRegistration() sealed} */
    public boolean isTypeRegistrationSealed() {
        return typeRegistrationSealed;
    }


    /**
     * returns all proper subtypes of a given type
     *
     * @param type the KeYJavaType whose subtypes are returned
     * @return list of all subtypes
     */
    public ImmutableList<KeYJavaType> getAllSubtypes(KeYJavaType type) {
        return ImmutableList.fromList(kpmi.getAllSubtypes(type));
    }

    /**
     * returns all supertypes of a given type
     *
     * @param type the KeYJavaType whose supertypes are returned
     * @return list of all supertypes
     */
    public List<KeYJavaType> getAllSupertypes(KeYJavaType type) {
        if (type.getJavaType() instanceof ArrayType) {
            return getSuperSorts(type.getSort())
                    .stream()
                    .map(this::getKeYJavaType)
                    .toList();
        }
        return kpmi.getAllSupertypes(type);
    }

    private List<Sort> getSuperSorts(Sort sort) {
        List<Sort> res = new ArrayList<>(0);
        final Sort object = getJavaLangObject().getSort();
        if (sort != object) {
            for (Sort exsort : sort.extendsSorts(services)) {
                res.addAll(getSuperSorts(exsort));
                res.add(exsort);
            }
        }
        return res;
    }

    /**
     * looks up for a field of the given program name visible <em>in</em> the specified class type
     * belonging to the type or one of its supertypes
     *
     * @param programName the String containing the name of the field to be looked up. The name is
     *        in short notation, i.e. not fully qualified
     * @param classType the KeYJavaType of the class used as context
     * @return the field of the given name
     */
    public ProgramVariable lookupVisibleAttribute(String programName, KeYJavaType classType) {
        return find(programName, kpmi.getAllVisibleFields(classType));
    }


    /**
     * returns the list of all common subtypes of types <tt>k1</tt> and <tt>k2</tt> (inclusive one
     * of them if they are equal or subtypes themselves) attention: <tt>Null</tt> is not a jav atype
     * only a logic sort, i.e. if <tt>null</tt> is the only element shared between <tt>k1</tt> and
     * <tt>k2</tt> the returned list will be empty
     *
     * @param k1 the first KeYJavaType denoting a class type
     * @param k2 the second KeYJavaType denoting a classtype
     * @return the list of common subtypes of types <tt>k1</tt> and <tt>k2</tt>
     */
    public ImmutableList<KeYJavaType> getCommonSubtypes(KeYJavaType k1, KeYJavaType k2) {
        final Pair<KeYJavaType, KeYJavaType> ck = new Pair<>(k1, k2);
        // commonSubtypeCache is a ConcurrentLruCache: get/put are internally synchronized (the
        // underlying access-ordered LRU reorders even on get). The value is a pure function of the
        // key, so a recomputed-after-eviction entry is always identical -- no proof dependence.
        ImmutableList<KeYJavaType> result = commonSubtypeCache.get(ck);

        if (result != null) {
            return result;
        }

        result = ImmutableList.nil();

        if (k1.getSort().extendsTrans(k2.getSort())) {
            result = getAllSubtypes(k1).prepend(k1);
        } else if (k2.getSort().extendsTrans(k1.getSort())) {
            result = getAllSubtypes(k2).prepend(k2);
        } else {
            final ImmutableList<KeYJavaType> l1 = getAllSubtypes(k1);
            final ImmutableList<KeYJavaType> l2 = getAllSubtypes(k2);

            for (KeYJavaType aL1 : l1) {
                final KeYJavaType next = aL1;
                if (l2.contains(next)) {
                    result = result.prepend(next);
                }
            }
        }

        commonSubtypeCache.put(ck, result);
        return result;
    }

    /**
     * returns the length attribute for arrays
     */
    public LocationVariable getArrayLength() {
        if (length == null) {
            final SuperArrayDeclaration sad =
                (SuperArrayDeclaration) rec2key().getSuperArrayType().getJavaType();
            length = (LocationVariable) sad.length().getVariables().get(0).getProgramVariable();
            assert "length".equals(length.name().toString()) : "Wrong array length";
        }

        return length;
    }

    /**
     * Returns the special symbol <code>&lt;inv&gt;</code> which stands for the class invariant of
     * an object.
     */
    public IObserverFunction getInv() {
        // TODO: Create function when source code is parsed and register it in namespace. Return
        // only function from namespace here. No lazy creation to ensure that all proofs of the same
        // proof environment have the same $inv symbol.
        // TODO: Why is the initial check with the heaps needed?
        if (inv == null
                || inv.getHeapCount(services) != HeapContext.getModifiableHeaps(services, false)
                        .size()) {
            inv =
                (ObserverFunction) services.getTypeConverter().getHeapLDT().getFieldSymbolForPV(
                    (LocationVariable) services.getJavaInfo().getCanonicalFieldProgramVariable(
                        PipelineConstants.IMPLICIT_OBJECT_INVARIANT, getJavaLangObject()),
                    services);
        }
        return inv;
    }


    /**
     * Returns the special symbol <code>&lt;inv_free&gt;</code> which stands for the free
     * class invariant of an object.
     */
    public IObserverFunction getInvFree() {
        if (invFree == null || invFree.getHeapCount(services) != HeapContext
                .getModifiableHeaps(services, false).size()) {
            invFree =
                (ObserverFunction) services.getTypeConverter().getHeapLDT().getFieldSymbolForPV(
                    (LocationVariable) services.getJavaInfo().getCanonicalFieldProgramVariable(
                        PipelineConstants.IMPLICIT_OBJECT_FREE_INVARIANT, getJavaLangObject()),
                    services);
        }
        return invFree;
    }


    /**
     * Returns the special symbol <code>&lt;$inv&gt;</code> which stands for the static
     * invariant of a type.
     */
    public IObserverFunction getStaticInv(KeYJavaType target) {
        // TODO: Create functions when source code is parsed and register them in namespace. Return
        // only functions from namespace here. No lazy creation to ensure that all proofs of the
        // same proof environment have the same $inv symbols.
        ObserverFunction inv = staticInvs.get(target);
        if (inv == null) {
            inv = (ObserverFunction) services.getTypeConverter().getHeapLDT().getFieldSymbolForPV(
                (LocationVariable) services.getJavaInfo().getCanonicalFieldProgramVariable(
                    PipelineConstants.IMPLICIT_CLASS_INVARIANT, target),
                services);
            staticInvs.put(target, inv);
        }
        return inv;
    }

    /**
     * Returns the special symbol {@code <$inv_free&>}, which stands for the static
     * invariant of a type.
     */
    public IObserverFunction getStaticInvFree(KeYJavaType target) {
        ObserverFunction inv = staticFreeInvs.get(target);
        if (inv == null) {
            inv = (ObserverFunction) services.getTypeConverter().getHeapLDT().getFieldSymbolForPV(
                (LocationVariable) services.getJavaInfo().getCanonicalFieldProgramVariable(
                    PipelineConstants.IMPLICIT_CLASS_FREE_INVARIANT, target),
                services);
            staticFreeInvs.put(target, inv);
        }
        return inv;
    }

    /**
     * This is used for pretty printing observer terms.
     *
     * @param method the program method.
     * @param context the KeYJavaType.
     * @return whether the program method is canonical.
     * @throws NullPointerException e.g., if the receiver of the observer happens to be replaced by
     *         "null".
     */
    public boolean isCanonicalProgramMethod(IProgramMethod method, KeYJavaType context)
            throws NullPointerException {
        String name = method.getName();
        ImmutableList<KeYJavaType> paramTypes = method.getParamTypes();
        IProgramMethod canonicalMethod = getProgramMethod(context, name, paramTypes, context);
        if (method.isPublic()) {
            /*
             * Canonical ProgramMmethod can be located in a supertype in case the method is public.
             */
            List<KeYJavaType> allSupertypes = kpmi.getAllSupertypes(context);
            Iterator<KeYJavaType> iterator = allSupertypes.iterator();
            iterator.next(); // skip first element (it equals context and was already processed
            // above)
            while (iterator.hasNext()) {
                KeYJavaType next = iterator.next();
                IProgramMethod programMethod = getProgramMethod(next, name, paramTypes, context);
                if (programMethod != null) {
                    canonicalMethod = programMethod;
                }
            }
        }
        return method.equals(canonicalMethod);
    }

    // -------------------------------------------------------------------------
    // Contracts stored on the Java AST
    // -------------------------------------------------------------------------

    private @Nullable ContractFactory contractFactory;

    private SpecificationStore contractStore() {
        return services.getJavaService().getSpecificationStore();
    }

    private ContractFactory contractFactory() {
        if (contractFactory == null) {
            contractFactory = new ContractFactory(services);
        }
        return contractFactory;
    }

    /**
     * Returns the Java AST declaration that owns the given contract target. Method contracts live
     * on the target method declaration; class-level (observer) contracts live on the type
     * declaration.
     */
    private @Nullable JavaDeclaration contractDeclaration(KeYJavaType kjt,
            IObserverFunction target) {
        if (target instanceof IProgramMethod pm) {
            return pm.getMethodDeclaration();
        }
        if (kjt.getJavaType() instanceof JavaDeclaration declaration) {
            return declaration;
        }
        return null;
    }

    private void collectAttachedContracts(JavaDeclaration declaration,
            Collection<Contract> result, Set<JavaDeclaration> visited) {
        if (declaration == null || !visited.add(declaration)) {
            return;
        }
        result.addAll(contractStore().getContracts(declaration));
        if (declaration instanceof TypeDeclaration td) {
            for (MemberDeclaration member : td.getMembers()) {
                if (member instanceof IProgramMethod pm) {
                    collectAttachedContracts(pm.getMethodDeclaration(), result, visited);
                } else if (member instanceof JavaDeclaration memberDeclaration) {
                    collectAttachedContracts(memberDeclaration, result, visited);
                }
            }
        }
    }

    /**
     * Returns all contracts attached to Java AST declarations of the loaded types.
     *
     * @return all attached contracts, including inherited copies
     */
    public ImmutableSet<Contract> getAllContracts() {
        Set<JavaDeclaration> visited =
            Collections.newSetFromMap(new IdentityHashMap<>());
        List<Contract> result = new ArrayList<>();
        for (KeYJavaType kjt : getAllKeYJavaTypes(true)) {
            if (kjt.getJavaType() instanceof JavaDeclaration declaration) {
                collectAttachedContracts(declaration, result, visited);
            }
        }
        return DefaultImmutableSet.fromSet(new LinkedHashSet<>(result));
    }

    /**
     * Returns all (atomic) contracts for the passed target.
     */
    public ImmutableSet<Contract> getContracts(KeYJavaType kjt, IObserverFunction target) {
        target = getCanonicalFormForKJT(Objects.requireNonNull(target),
            Objects.requireNonNull(kjt));
        final IObserverFunction canonicalTarget = target;
        final JavaDeclaration declaration = contractDeclaration(kjt, canonicalTarget);
        if (declaration == null) {
            return DefaultImmutableSet.nil();
        }
        ImmutableSet<Contract> result = DefaultImmutableSet.nil();
        for (Contract contract : contractStore().getContracts(declaration)) {
            if (contract.getKJT().equals(kjt)
                    && contract.getTarget().equals(canonicalTarget)) {
                result = result.add(contract);
            }
        }
        return result;
    }

    /**
     * Returns all (atomic) operation contracts for the passed operation.
     */
    public ImmutableSet<FunctionalOperationContract> getOperationContracts(KeYJavaType kjt,
            IProgramMethod pm) {
        ImmutableSet<FunctionalOperationContract> result = DefaultImmutableSet.nil();
        for (Contract contract : getContracts(kjt, pm)) {
            if (contract instanceof FunctionalOperationContract operationContract) {
                result = result.add(operationContract);
            }
        }
        return result;
    }

    /**
     * Returns all (atomic) operation contracts for the passed operation which refer to the passed
     * modality.
     */
    public ImmutableSet<FunctionalOperationContract> getOperationContracts(KeYJavaType kjt,
            IProgramMethod pm, JModality.JavaModalityKind modalityKind) {
        ImmutableSet<FunctionalOperationContract> result = getOperationContracts(kjt, pm);
        final boolean transactionModality = modalityKind.transaction();
        final JModality.JavaModalityKind matchModality = transactionModality
                ? ((modalityKind == JModality.JavaModalityKind.DIA_TRANSACTION)
                        ? JModality.JavaModalityKind.DIA
                        : JModality.JavaModalityKind.BOX)
                : modalityKind;
        for (FunctionalOperationContract contract : result) {
            if (!contract.getModalityKind().equals(matchModality)
                    || (transactionModality && !contract.transactionApplicableContract())) {
                result = result.remove(contract);
            }
        }
        return result;
    }

    /**
     * Returns all contracts registered for the passed type name, or the combination of the atomic
     * contracts named by a combination name.
     */
    public @Nullable Contract getContractByName(String name) {
        if (name == null || name.isEmpty()) {
            return null;
        }
        String[] baseNames = name.split(ContractFactory.CONTRACT_COMBINATION_MARKER);
        if (baseNames.length == 1) {
            for (Contract contract : getAllContracts()) {
                if (contract.getName().equals(baseNames[0])) {
                    return contract;
                }
            }
            return null;
        }
        ImmutableSet<FunctionalOperationContract> baseContracts = DefaultImmutableSet.nil();
        for (String baseName : baseNames) {
            Contract found = getContractByName(baseName);
            if (!(found instanceof FunctionalOperationContract baseContract)) {
                return null;
            }
            baseContracts = baseContracts.add(baseContract);
        }
        return combineOperationContracts(baseContracts);
    }

    /**
     * Returns a set encompassing the passed contract and all its versions inherited to overriding
     * methods.
     */
    public ImmutableSet<Contract> getInheritedContracts(Contract contract) {
        ImmutableSet<Contract> result = DefaultImmutableSet.<Contract>nil().add(contract);
        final ImmutableSet<Pair<KeYJavaType, IObserverFunction>> subs =
            getOverridingTargets(contract.getKJT(), contract.getTarget());
        for (Pair<KeYJavaType, IObserverFunction> sub : subs) {
            for (Contract subContract : getContracts(sub.first, sub.second)) {
                if (subContract.id() == contract.id()) {
                    result = result.add(subContract);
                    break;
                }
            }
        }
        return result;
    }

    /**
     * Returns a set encompassing the passed contracts and all their versions inherited to
     * overriding methods.
     */
    public ImmutableSet<Contract> getInheritedContracts(ImmutableSet<Contract> contractSet) {
        ImmutableSet<Contract> result = DefaultImmutableSet.nil();
        for (Contract c : contractSet) {
            result = result.union(getInheritedContracts(c));
        }
        return result;
    }

    /**
     * Returns all functions for which contracts are registered in the passed type.
     */
    public ImmutableSet<IObserverFunction> getContractTargets(KeYJavaType kjt) {
        ImmutableSet<IObserverFunction> result = DefaultImmutableSet.nil();
        for (Contract contract : getAllContracts()) {
            if (contract.getKJT().equals(kjt)) {
                result = result.add(contract.getTarget());
            }
        }
        return result;
    }

    /**
     * Returns the canonical form of the passed observer function for the passed type: the locally
     * declared {@link IProgramMethod} that corresponds to {@code obs} by name and parameter types
     * (so contracts of inherited methods are reachable from the subtype), or the unlimited
     * observer otherwise.
     */
    public IObserverFunction getCanonicalFormForKJT(IObserverFunction obs, KeYJavaType kjt) {
        assert obs != null;
        assert kjt != null;
        if (!(obs instanceof IProgramMethod pm) || obs.getContainerType().equals(kjt)) {
            return services.getLimitedObservers().unlimitObs(obs);
        }
        if (pm.isConstructor()) {
            assert pm.getContainerType().equals(kjt);
            return pm;
        }

        final String name = pm.getMethodDeclaration().getName();
        final int numParams = pm.getParameterDeclarationCount();
        final List<IProgramMethod> candidatePMs = getAllProgramMethods(kjt);
        outer: for (IProgramMethod candidatePM : candidatePMs) {
            if (candidatePM.getMethodDeclaration().getName().equals(name)
                    && candidatePM.getParameterDeclarationCount() == numParams) {
                for (int i = 0; i < numParams; i++) {
                    if (!candidatePM.getParameterType(i).equals(pm.getParameterType(i))) {
                        continue outer;
                    }
                }
                return candidatePM;
            }
        }

        final var allSupertypes = getAllSupertypes(kjt);
        allSupertypes.remove(kjt);
        for (KeYJavaType sup : allSupertypes) {
            final IProgramMethod result =
                (IProgramMethod) getCanonicalFormForKJT(obs, sup);
            if (result != null) {
                return result;
            }
        }

        assert false : "Could not find method " + pm.getName() + " in type " + kjt;
        return null;
    }

    private ImmutableSet<Pair<KeYJavaType, IObserverFunction>> getOverridingMethods(KeYJavaType kjt,
            IProgramMethod pm) {
        ImmutableList<Pair<KeYJavaType, IObserverFunction>> result = ImmutableList.nil();

        if (pm.isConstructor() || pm.isStatic()) {
            return DefaultImmutableSet.fromImmutableList(result);
        }

        assert kjt != null;
        for (KeYJavaType sub : getAllSubtypes(kjt)) {
            assert sub != null;
            final IProgramMethod subPM = (IProgramMethod) getCanonicalFormForKJT(pm, sub);
            result = result.prepend(new Pair<>(sub, subPM));
        }

        return DefaultImmutableSet.fromImmutableList(result);
    }

    /**
     * Returns all (type, method) pairs that override the passed target: the canonical forms of the
     * target in all subtypes of the target's type.
     */
    public ImmutableSet<Pair<KeYJavaType, IObserverFunction>> getOverridingTargets(
            KeYJavaType kjt, IObserverFunction target) {
        if (target instanceof IProgramMethod) {
            return getOverridingMethods(kjt, (IProgramMethod) target);
        } else {
            ImmutableSet<Pair<KeYJavaType, IObserverFunction>> result =
                DefaultImmutableSet.nil();
            for (KeYJavaType sub : getAllSubtypes(kjt)) {
                result = result.add(new Pair<>(sub, target));
            }
            return result;
        }
    }

    private Contract prepareContract(Contract contract) {
        assert getCanonicalFormForKJT(contract.getTarget(), contract.getKJT())
                .equals(contract.getTarget());
        JavaDeclaration declaration =
            contractDeclaration(contract.getKJT(), contract.getTarget());
        int nextId = declaration == null ? 0
                : contractStore().nextContractId(declaration, contract.getTypeName());
        return contract.setID(nextId);
    }

    private void attachContract(Contract contract, KeYJavaType kjt, IObserverFunction target) {
        JavaDeclaration declaration = contractDeclaration(kjt, target);
        if (declaration == null) {
            throw new IllegalArgumentException(
                "No Java AST declaration for contract target " + target + " in " + kjt);
        }
        contractStore().addContract(declaration, contract);
    }

    /**
     * Attaches the contract directly (no id allocation, inheritance or profile hook). Used by
     * profile-specific derived contracts such as well-definedness checks.
     */
    public void attachContractDirect(Contract contract, KeYJavaType kjt,
            IObserverFunction target) {
        attachContract(contract.setTarget(kjt, target), kjt, target);
    }

    /**
     * Removes the contract directly from its declaration without notifying profile hooks.
     */
    public void detachContractDirect(Contract contract) {
        final JavaDeclaration declaration =
            contractDeclaration(contract.getKJT(), contract.getTarget());
        if (declaration != null) {
            contractStore().removeContract(declaration, contract);
        }
    }

    /**
     * Registers the passed (atomic) contract for the given target pair.
     */
    public Contract registerContract(Contract contract,
            Pair<KeYJavaType, IObserverFunction> targetPair) {
        final KeYJavaType targetKJT = targetPair.first;
        final IObserverFunction targetMethod = targetPair.second;
        contract = contract.setTarget(targetKJT, targetMethod);
        final String name = contract.getName();
        final JavaDeclaration declaration = contractDeclaration(targetKJT, targetMethod);
        if (declaration != null) {
            for (Contract existing : contractStore().getContracts(declaration)) {
                if (existing.getName().equals(name)) {
                    LOGGER.error("Tried to add a contract with a non-unique name: {}", name);
                    return contract;
                }
            }
        }
        assert !name.contains(ContractFactory.CONTRACT_COMBINATION_MARKER)
                : "Tried to add a contract with a name containing the reserved character "
                    + ContractFactory.CONTRACT_COMBINATION_MARKER + ": " + name;
        assert contract.id() != Contract.INVALID_ID
                : "Tried to add a contract with an invalid id!";
        attachContract(contract, targetKJT, targetMethod);
        services.getProfile().contractRegistered(services, contract, targetPair);
        return contract;
    }

    /**
     * Registers the passed contract for all given target pairs.
     */
    public void registerContract(Contract contract,
            ImmutableSet<Pair<KeYJavaType, IObserverFunction>> targets) {
        for (Pair<KeYJavaType, IObserverFunction> impl : targets) {
            registerContract(contract, impl);
        }
    }

    /**
     * Removes the contract from its declaration, but keeps its target.
     */
    public void unregisterContract(Contract contract) {
        final JavaDeclaration declaration =
            contractDeclaration(contract.getKJT(), contract.getTarget());
        if (declaration != null) {
            contractStore().removeContract(declaration, contract);
        }
        services.getProfile().contractUnregistered(services, contract);
    }

    /**
     * Registers the passed (atomic) contract, and inherits it to all overriding methods.
     */
    public void addContract(Contract contract) {
        contract = prepareContract(contract);
        final ImmutableSet<Pair<KeYJavaType, IObserverFunction>> impls =
            getOverridingTargets(contract.getKJT(), contract.getTarget())
                    .add(new Pair<>(contract.getKJT(), contract.getTarget()));
        registerContract(contract, impls);
    }

    /**
     * Registers the passed (atomic) contract without inheriting it.
     */
    public void addContractNoInheritance(Contract contract) {
        final Contract prepared = prepareContract(contract);
        registerContract(prepared, new Pair<>(prepared.getKJT(), prepared.getTarget()));
    }

    /**
     * Registers the passed contracts.
     */
    public void addContracts(ImmutableSet<Contract> toAdd) {
        for (Contract contract : toAdd) {
            addContract(contract);
        }
    }

    /**
     * Creates a combined contract out of the passed atomic contracts.
     */
    public FunctionalOperationContract combineOperationContracts(
            ImmutableSet<FunctionalOperationContract> toCombine) {
        assert toCombine != null && !toCombine.isEmpty();
        for (Contract contract : toCombine) {
            assert !contract.getName().contains(ContractFactory.CONTRACT_COMBINATION_MARKER)
                    : "Please combine only atomic contracts!";
        }
        FunctionalOperationContract[] contractsArray =
            toCombine.toArray(new FunctionalOperationContract[toCombine.size()]);
        Arrays.sort(contractsArray, Comparator.comparing(SpecificationElement::getName));
        return contractFactory().union(contractsArray);
    }

    /**
     * Splits the passed contract into its atomic components.
     */
    public ImmutableSet<Contract> splitContract(Contract contract) {
        ImmutableSet<Contract> result = DefaultImmutableSet.nil();
        String[] atomicNames =
            contract.getName().split(ContractFactory.CONTRACT_COMBINATION_MARKER);
        for (String atomicName : atomicNames) {
            Contract atomicContract = getContractByName(atomicName);
            if (atomicContract == null) {
                return DefaultImmutableSet.nil();
            }
            assert atomicContract.getTarget().equals(contract.getTarget());
            result = result.add(atomicContract);
        }
        return result;
    }

    /**
     * Adds a new functional (auxiliary) contract derived from the given {@code BlockContract}.
     */
    public void addFunctionalBlockContract(
            de.uka.ilkd.key.speclang.BlockContract contract) {
        addContract(contractFactory().funcBlock(contract));
    }

    /**
     * Adds a new functional (auxiliary) contract derived from the given {@code LoopContract}.
     */
    public void addFunctionalLoopContract(de.uka.ilkd.key.speclang.LoopContract contract) {
        if (contract.isInternalOnly()) {
            addContract(contractFactory().funcBlock(contract.toBlockContract()));
        } else {
            addContract(contractFactory().funcLoop(contract));
        }
    }

    /**
     * Per-type post-processing hook called by the load pipeline after all specifications of a type
     * have been registered.
     */
    public void processJavaType(KeYJavaType kjt) {
        services.getProfile().processJavaType(services, kjt);
    }

    /**
     * inner class used to filter certain types of program elements
     */
    static abstract class Filter {

        /**
         * the universally satisfied filter
         */
        final static Filter TRUE = new Filter() {

            public boolean isSatisfiedBy(ProgramElement pe) {
                return true;
            }
        };

        /**
         * decides whether the given program element fulfills the filter condition or not
         *
         * @param pe the ProgramElement to be filtered
         * @return true iff program element <tt>pe</tt> satisfies the filter condition
         */
        public abstract boolean isSatisfiedBy(ProgramElement pe);
    }

    /**
     * retrieves the KeYJavaType of the given type name. If the type is not fully qualified, it is
     * looked for in the context of the <code>containerType</code> first and then in the
     * <code>java.lang</code> package.
     *
     * @param name the name of the type (if possible fully qualified)
     * @param containerType the KeYJavaType of the context in which the type should be resolved
     * @return the KeYJavaType of the given type or <code>null</code> if type name is unknown
     */
    public KeYJavaType getTypeByClassName(String name, KeYJavaType containerType) {
        return getTypeByClassName(name, containerType, null);
    }

    /**
     * Retrieves the KeYJavaType of a type name of a JML text, as by
     * {@link #getTypeByClassName(String, KeYJavaType)}. A name that the {@code .jml} file of the
     * container type writes is resolved with the imports of the {@code .jml} file (see
     * {@link KeYProgModelInfo#resolveType(String, KeYJavaType, String)}).
     *
     * @param name the name of the type (if possible fully qualified)
     * @param containerType the KeYJavaType of the context in which the type should be resolved
     * @param sourceName the source name of the JML text: the URI of its file, or {@code null}
     * @return the KeYJavaType of the given type or <code>null</code> if type name is unknown
     */
    public KeYJavaType getTypeByClassName(String name, KeYJavaType containerType,
            @Nullable String sourceName) {
        KeYJavaType result =
            containerType == null ? null : kpmi.resolveType(name, containerType, sourceName);
        if (result == null) {
            result = getTypeByName(name);

            if (result == null) {
                final int lastSep =
                    (containerType == null ? -1 : containerType.getFullName().lastIndexOf('.'));

                // try if class is in same package
                if (lastSep >= 0) {
                    assert containerType != null;
                    result = getTypeByClassName(
                        containerType.getFullName().substring(0, lastSep) + "." + name);
                }

                if (result == null) {
                    return getTypeByName("java.lang." + name);
                }
            }
        }
        return result;
    }
}
