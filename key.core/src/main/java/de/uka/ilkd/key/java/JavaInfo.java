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
import de.uka.ilkd.key.ldt.HeapLDT;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.JavaBlock;
import de.uka.ilkd.key.logic.JavaDLFieldNames;
import de.uka.ilkd.key.logic.op.*;
import de.uka.ilkd.key.speclang.HeapContext;
import de.uka.ilkd.key.speclang.SpecificationElement;

import org.key_project.logic.Name;
import org.key_project.logic.sort.Sort;
import org.key_project.util.ConcurrentLruCache;
import org.key_project.util.collection.ImmutableList;
import org.key_project.util.collection.Pair;

import org.jspecify.annotations.NullMarked;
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
@NullMarked
public final class JavaInfo {
    public static final Logger LOGGER = LoggerFactory.getLogger(JavaInfo.class);


    private final Services services;
    private final KeYProgModelInfo kpmi;
    // the enclosing-class view receives this model during construction; it only stores the
    // reference, which the EISOP initialization check cannot model
    @SuppressWarnings({ "argument.type.incompatible", "assignment.type.incompatible" })
    private final EnclosingClasses enclosingClasses = new EnclosingClasses(this);

    /**
     * the type of null
     */
    private @Nullable KeYJavaType nullType = null;

    // Caches for the getKeYJavaType methods. A single JavaInfo is shared across all parallel-prover
    // workers of a proof, so every access below is made thread-safe:
    // * sort2KJTCache / name2KJTCache are built-then-read. Each (re)build constructs a fresh map
    // locally and publishes it via the volatile field in one assignment, so a concurrent reader
    // never observes a half-populated map. Builds are serialized by cacheBuildLock.
    // * type2KJTCache also receives entries on the fly (getPrimitiveKeYJavaType), so it is a
    // ConcurrentHashMap; its lazy creation is serialized by cacheBuildLock.
    // * commonSubtypeCache is an access-ordered LRU (get() mutates), so all access synchronizes on
    // the cache instance.
    private volatile @Nullable HashMap<Sort, List<KeYJavaType>> sort2KJTCache = null;
    private volatile @Nullable ConcurrentHashMap<Type, KeYJavaType> type2KJTCache = null;
    private volatile @Nullable HashMap<String, KeYJavaType> name2KJTCache = null;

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
    private volatile @Nullable Collection<KeYJavaType> userTypesCache = null;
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
    private @Nullable ExecutionContext defaultExecutionContext;

    /**
     * caches the arrays' length attribute
     */
    private @Nullable LocationVariable length;

    /**
     * caches the observer for {@code $inv}
     */
    private @Nullable ObserverFunction inv;

    /**
     * caches the observer for {@code <inv_free>}
     */
    private @Nullable ObserverFunction invFree;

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
    public @Nullable KeYJavaType getTypeByName(String fullName) {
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
            var cached = name2KJTCache;
            if (cached != null && kpmi.rec2key().keYTypes().size() <= nameCachedSize) {
                return cached;
            }
            var types = kpmi.rec2key().keYTypes();
            var cache = new LinkedHashMap<String, KeYJavaType>();
            for (final KeYJavaType type : types) {
                if (type.getJavaType() instanceof ArrayType at) {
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
    public @Nullable KeYJavaType getTypeByClassName(String className) {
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


    public KeYJavaType getPrimitiveKeYJavaType(@Nullable PrimitiveType type) {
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
        if (nameCache != null) {
            final KeYJavaType cached = nameCache.get(type.getName());
            if (cached != null) {
                return cached;
            }
        }

        Name ldtName;
        if (type.getName().startsWith("\\dl_")) {
            ldtName = new Name(type.getName().substring(4)); // remove '\\dl_' prefix
        } else {
            ldtName = type.getCorrespondingLDTName();
        }

        Sort sort = services.getNamespaces().lookupSortOrAlias(
            Objects.requireNonNull(ldtName, "corresponding LDT name of " + type));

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
    public @Nullable KeYJavaType getPrimitiveKeYJavaType(String typename) {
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
     * @return the KeYJavaType for the given name or {@code null} if no such type is known
     */
    public @Nullable KeYJavaType getKeYJavaType(String fullName) {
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
            return isPrivate(Objects.requireNonNull(at.getBaseType().getKeYJavaType(),
                "array base type has no KeYJavaType"));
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

        if (ModifierKind.allowsInheritance(visibility == null ? JML_PACKAGE : visibility)) {
            final Sort visibleToSort = Objects.requireNonNull(visibleTo.getSort(),
                "sort of " + visibleTo);
            final Sort kjtSort = Objects.requireNonNull(kjt.getSort(), "sort of " + kjt);
            return visibleToSort.extendsTrans(kjtSort) || visibleToPackage;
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
            var cached = sort2KJTCache;
            if (cached != null && kpmi.rec2key().size() <= sortCachedSize) {
                return cached;
            }
            var newCache = new HashMap<Sort, List<KeYJavaType>>();
            for (final KeYJavaType oKJT : kpmi.allTypes()) {
                // every registered type has a sort; null would NPE inside computeIfAbsent anyway
                Sort s = Objects.requireNonNull(oKJT.getSort(), "sort of " + oKJT);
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

    public @Nullable List<KeYJavaType> lookupSort2KJTCache(Sort sort) {
        return updateSort2KJTCache().get(sort);
    }

    /**
     * returns the KeYJavaType belonging to the given Type t
     */
    public @Nullable KeYJavaType getKeYJavaType(Type t) {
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
    public @Nullable IProgramMethod getConstructor(KeYJavaType kjt,
            ImmutableList<KeYJavaType> signature, KeYJavaType invocationContext,
            boolean instanceCreation) {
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
        final ExecutionContext context =
            ec == null || ec.getTypeReference() == null ? getDefaultExecutionContext() : ec;
        return Objects.requireNonNull(context.getTypeReference().getKeYJavaType(),
            "type reference of the execution context has no type");
    }

    /**
     * Returns the normal form {@code $init} of a constructor. It has the parameters of the
     * constructor. In an inner class the enclosing instance is an additional first parameter.
     *
     * @param constructor the constructor
     * @return the normal form
     */
    public IProgramMethod getNormalForm(IProgramMethod constructor) {
        final KeYJavaType type =
            Objects.requireNonNull(constructor.getContainerType(), "constructor container type");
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
    public @Nullable IProgramMethod getNormalFormOfInstanceCreation(KeYJavaType classType,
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
    public @Nullable IProgramMethod getProgramMethod(KeYJavaType classType, String methodName,
            Iterable<KeYJavaType> signature, KeYJavaType context) {
        return kpmi.getProgramMethod(classType, methodName, signature, context);
    }

    private @Nullable IProgramMethod getProgramMethodFromPartialSignature(KeYJavaType classType,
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
    public @Nullable IProgramMethod getProgramMethod(KeYJavaType classType, String methodName,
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
    public @Nullable IProgramMethod getProgramMethod(KeYJavaType classType, String methodName,
            ProgramVariable[] args, KeYJavaType context) {
        List<KeYJavaType> types = new ArrayList<>(args.length);
        for (ProgramVariable arg : args) {
            // every program variable is always associated with a KeYJavaType
            types.add(Objects.requireNonNull(arg.getKeYJavaType(), "key java type of " + arg));
        }
        return getProgramMethod(classType, methodName, types, context);
    }

    public @Nullable IProgramMethod getToplevelPM(KeYJavaType kjt, String methodName,
            ImmutableList<KeYJavaType> sig) {
        return findToplevelPM(kjt, methodName, sig, kjt);
    }

    /* This method has been introduced as bugfix to #1487 */
    private @Nullable IProgramMethod findToplevelPM(KeYJavaType kjt, String methodName,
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

    public @Nullable IProgramMethod getToplevelPM(KeYJavaType kjt, IProgramMethod pm) {
        final String methodName = pm.getName();
        final ImmutableList<KeYJavaType> paramTypes =
            Objects.requireNonNull(pm.getParamTypes(), "param types of " + methodName);
        final ImmutableList<KeYJavaType> sig = ImmutableList.<KeYJavaType>nil()
                .append(paramTypes.toArray(new KeYJavaType[pm.getNumParams()]));
        return getToplevelPM(kjt, methodName, sig);
    }

    private List<List<KeYJavaType>> termArrayToSignature(JTerm[] args) {
        List<List<KeYJavaType>> signature = new LinkedList<>();
        for (JTerm arg : args) {
            // every well-formed term has at least one KeYJavaType registered for its sort
            signature.add(Objects.requireNonNull(lookupSort2KJTCache(arg.sort()),
                "no KeYJavaTypes registered for sort " + arg.sort()));
        }
        return signature;
    }

    public JTerm getStaticProgramMethodTerm(String methodName, JTerm[] args, String className) {
        List<List<KeYJavaType>> signature = termArrayToSignature(args);
        KeYJavaType classKJT = Objects.requireNonNull(getTypeByClassName(className),
            "class " + className + " not found");
        IProgramMethod pm = getProgramMethod(classKJT, methodName, signature, classKJT);
        return getTermFromProgramMethod(pm, methodName, className, args, null);
    }

    public JTerm getProgramMethodTerm(@Nullable JTerm prefix, String methodName, JTerm[] args,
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
        KeYJavaType classKJT = Objects.requireNonNull(getTypeByClassName(className),
            "class " + className + " not found");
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

    public JTerm getTermFromProgramMethod(@Nullable IProgramMethod pm, String methodName,
            String className,
            JTerm[] args, @Nullable JTerm prefix) throws IllegalArgumentException {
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
            subs[offset++] =
                Objects.requireNonNull(prefix, "receiver of non-static program method");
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
    public @Nullable KeYJavaType getSuperclass(KeYJavaType type) {
        KeYJavaType result = null;
        final ClassType javaType =
            (ClassType) Objects.requireNonNull(type.getJavaType(), "java type of " + type);

        if (javaType.isInterface()) {
            return null;
        }

        final ImmutableList<KeYJavaType> localSupertypes = javaType.getSupertypes();
        final Iterator<KeYJavaType> it = localSupertypes.iterator();
        while (result == null && it.hasNext()) {
            final KeYJavaType keYType = it.next();
            final ClassType keYTypeClass = (ClassType) Objects.requireNonNull(
                keYType.getJavaType(), "java type of supertype " + keYType);
            if (!keYTypeClass.isInterface()) {
                result = keYType;
            }
        }

        if (result == null && ((ClassDeclaration) javaType).isAnonymousClass()) {
            final Sort typeSort = Objects.requireNonNull(type.getSort(), "sort of " + type);
            for (Sort sort : typeSort.extendsSorts()) {
                Sort s = sort;
                final KeYJavaType superCandidate = Objects.requireNonNull(getKeYJavaType(s),
                    "KeYJavaType for sort " + s);
                final ClassType superCandidateClass = (ClassType) Objects.requireNonNull(
                    superCandidate.getJavaType(), "java type of sort " + s);
                if (!superCandidateClass.isInterface()) {
                    return superCandidate;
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
    private @Nullable ProgramVariable find(String programName, Iterable<Field> fields) {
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
    public @Nullable ProgramVariable getAttribute(String fullyQualifiedName) {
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
    public @Nullable ProgramVariable getAttribute(String programName,
            @Nullable String qualifiedClassName) {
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
    public @Nullable ProgramVariable getAttribute(final String name,
            @Nullable KeYJavaType classType) {
        if (classType != null) {
            var classJavaType = classType.getJavaType();
            if (classJavaType instanceof ArrayDeclaration) {
                ProgramVariable res =
                    find(name, getFields(((ArrayDeclaration) classJavaType).getMembers()));
                if (res == null) {
                    return getAttribute(name, getJavaLangObject());
                }
                return res;
            } else {
                for (Field field : kpmi.getAllFieldsLocallyDeclaredIn(classType)) {
                    if (Objects.requireNonNull(field.getName(), "field has no name").equals(name)
                            || field.getProgramName().equals(name)) {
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
    public @Nullable ProgramVariable getCanonicalFieldProgramVariable(String fieldName,
            KeYJavaType kjt) {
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

        final Sort typeSort = Objects.requireNonNull(type.getSort(), "sort of " + type);
        if (!(typeSort.extendsTrans(objectSort()))) {
            return result;
        }

        var typeJavaType = type.getJavaType();
        if (typeJavaType instanceof ArrayType) {
            ProgramVariable var =
                find(programName, getFields(((ArrayDeclaration) typeJavaType).getMembers()));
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
            return Objects.requireNonNull(
                services.getNamespaces().sorts().lookup("java.lang.Object"),
                "sort java.lang.Object not found");
        } else {
            return Objects.requireNonNull(getJavaLangObject().getSort(),
                "sort of java.lang.Object");
        }
    }

    /**
     * returns the KeYJavaType for class java.lang.Cloneable
     */
    public Sort cloneableSort() {
        if (getJavaLangCloneable() == null) {
            return Objects.requireNonNull(
                services.getNamespaces().sorts().lookup("java.lang.Cloneable"),
                "sort java.lang.Cloneable not found");
        } else {
            return Objects.requireNonNull(getJavaLangCloneable().getSort(),
                "sort of java.lang.Cloneable");
        }
    }

    /**
     * returns the KeYJavaType for class java.io.Serializable
     */
    public Sort serializableSort() {
        if (getJavaIoSerializable() == null) {
            return Objects.requireNonNull(
                services.getNamespaces().sorts().lookup("java.io.Serializable"),
                "sort java.io.Serializable not found");
        } else {
            return Objects.requireNonNull(getJavaIoSerializable().getSort(),
                "sort of java.io.Serializable");
        }
    }

    public Sort nullSort() {
        return Objects.requireNonNull(getNullType().getSort(), "sort of null type");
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
        return Objects.requireNonNull(nullType, "null type not found");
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
                kjt = Objects.requireNonNull(getTypeByClassName(DEFAULT_EXECUTION_CONTEXT_CLASS),
                    DEFAULT_EXECUTION_CONTEXT_CLASS + " was not registered");
            }
            // The synthetic __Default__ class is registered in the (shared) model -- now at load
            // time via the ProblemInitializer warm-up -- but it is not a user class. Mark it so it
            // is hidden from user-facing type enumerations (getAllKeYJavaTypes(false)); drop the
            // user-types cache in case it was built between registering and marking the type.
            kjt.markInternal();
            userTypesCache = null;
            defaultExecutionContext = new ExecutionContext(new TypeRef(kjt),
                Objects.requireNonNull(getToplevelPM(kjt, DEFAULT_EXECUTION_CONTEXT_METHOD,
                    ImmutableList.nil()),
                    DEFAULT_EXECUTION_CONTEXT_METHOD + " not found in "
                        + DEFAULT_EXECUTION_CONTEXT_CLASS),
                null);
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
            // every supertype sort of an existing type resolves to a known KeYJavaType; the null
            // guard never triggers and keeps the result free of nulls
            final List<KeYJavaType> result = new ArrayList<>();
            for (Sort s : getSuperSorts(
                Objects.requireNonNull(type.getSort(), "sort of " + type))) {
                final KeYJavaType kjt = getKeYJavaType(s);
                if (kjt != null) {
                    result.add(kjt);
                }
            }
            return result;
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
    public @Nullable ProgramVariable lookupVisibleAttribute(String programName,
            KeYJavaType classType) {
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

        final Sort k1Sort = Objects.requireNonNull(k1.getSort(), "sort of " + k1);
        final Sort k2Sort = Objects.requireNonNull(k2.getSort(), "sort of " + k2);
        if (k1Sort.extendsTrans(k2Sort)) {
            result = getAllSubtypes(k1).prepend(k1);
        } else if (k2Sort.extendsTrans(k1Sort)) {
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
            final KeYJavaType superArrayKJT = Objects.requireNonNull(rec2key().getSuperArrayType(),
                "super array type not found");
            final SuperArrayDeclaration sad = (SuperArrayDeclaration) Objects.requireNonNull(
                superArrayKJT.getJavaType(), "java type of super array");
            length = (LocationVariable) Objects.requireNonNull(sad.length(),
                "length declaration of super array").getVariables().get(0).getProgramVariable();
            assert "length".equals(length.name().toString()) : "Wrong array length";
        }

        return length;
    }

    /**
     * Returns the special symbol <code>&lt;inv&gt;</code> which stands for the class invariant of
     * an object.
     */
    /**
     * The lazy-initialised backing field is {@code @Nullable} (it is only guaranteed non-null
     * after this method returns); the difference is suppressed with a scoped key.
     */
    @SuppressWarnings("return.type.incompatible")
    public IObserverFunction getInv() {
        // TODO: Create function when source code is parsed and register it in namespace. Return
        // only function from namespace here. No lazy creation to ensure that all proofs of the same
        // proof environment have the same $inv symbol.
        // TODO: Why is the initial check with the heaps needed?
        if (inv == null
                || inv.getHeapCount(services) != HeapContext.getModifiableHeaps(services, false)
                        .size()) {
            final HeapLDT heapLDT = Objects.requireNonNull(services.getTypeConverter()
                    .getHeapLDT(),
                "heap LDT not initialised");
            inv = (ObserverFunction) heapLDT.getFieldSymbolForPV(
                (LocationVariable) Objects.requireNonNull(
                    services.getJavaInfo().getCanonicalFieldProgramVariable(
                        PipelineConstants.IMPLICIT_OBJECT_INVARIANT, getJavaLangObject()),
                    "field program variable for " + PipelineConstants.IMPLICIT_OBJECT_INVARIANT),
                services);
        }
        return inv;
    }


    /**
     * Returns the special symbol <code>&lt;inv_free&gt;</code> which stands for the free
     * class invariant of an object.
     */
    /**
     * The lazy-initialised backing field is {@code @Nullable} (it is only guaranteed non-null
     * after this method returns); the difference is suppressed with a scoped key.
     */
    @SuppressWarnings("return.type.incompatible")
    public IObserverFunction getInvFree() {
        if (invFree == null || invFree.getHeapCount(services) != HeapContext
                .getModifiableHeaps(services, false).size()) {
            final HeapLDT heapLDT = Objects.requireNonNull(services.getTypeConverter()
                    .getHeapLDT(),
                "heap LDT not initialised");
            invFree = (ObserverFunction) heapLDT.getFieldSymbolForPV(
                (LocationVariable) Objects.requireNonNull(
                    services.getJavaInfo().getCanonicalFieldProgramVariable(
                        PipelineConstants.IMPLICIT_OBJECT_FREE_INVARIANT, getJavaLangObject()),
                    "field program variable for "
                        + PipelineConstants.IMPLICIT_OBJECT_FREE_INVARIANT),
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
            final HeapLDT heapLDT = Objects.requireNonNull(services.getTypeConverter()
                    .getHeapLDT(),
                "heap LDT not initialised");
            inv = (ObserverFunction) heapLDT.getFieldSymbolForPV(
                (LocationVariable) Objects.requireNonNull(
                    services.getJavaInfo().getCanonicalFieldProgramVariable(
                        PipelineConstants.IMPLICIT_CLASS_INVARIANT, target),
                    "field program variable for " + PipelineConstants.IMPLICIT_CLASS_INVARIANT),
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
            final HeapLDT heapLDT = Objects.requireNonNull(services.getTypeConverter()
                    .getHeapLDT(),
                "heap LDT not initialised");
            inv = (ObserverFunction) heapLDT.getFieldSymbolForPV(
                (LocationVariable) Objects.requireNonNull(
                    services.getJavaInfo().getCanonicalFieldProgramVariable(
                        PipelineConstants.IMPLICIT_CLASS_FREE_INVARIANT, target),
                    "field program variable for "
                        + PipelineConstants.IMPLICIT_CLASS_FREE_INVARIANT),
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
        return canonicalMethod == null ? false : method.equals(canonicalMethod);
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
    // legacy AST node may be uninitialised; null means absent
    @SuppressWarnings({ "NullAway", "return.type.incompatible" })
    public KeYJavaType getTypeByClassName(String name, @Nullable KeYJavaType containerType) {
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
    // legacy AST node may be uninitialised; null means absent
    @SuppressWarnings({ "NullAway", "return.type.incompatible" })
    public KeYJavaType getTypeByClassName(String name, @Nullable KeYJavaType containerType,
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
                    final KeYJavaType containerTypeNonNull = Objects.requireNonNull(containerType,
                        "container type");
                    result = getTypeByClassName(
                        containerTypeNonNull.getFullName().substring(0, lastSep) + "." + name);
                }

                if (result == null) {
                    return getTypeByName("java.lang." + name);
                }
            }
        }
        return result;
    }
}
