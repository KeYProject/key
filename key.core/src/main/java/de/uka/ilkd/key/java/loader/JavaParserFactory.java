/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.loader;

import java.io.Reader;
import java.util.ArrayList;
import java.util.Collection;
import java.util.Collections;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Objects;
import java.util.Optional;
import java.util.Set;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.ResolvedLogicalType;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.rule.metaconstruct.ProgramTransformerRegistry;

import com.github.javaparser.JavaParser;
import com.github.javaparser.ParseResult;
import com.github.javaparser.ParserConfiguration;
import com.github.javaparser.Processor;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.body.TypeDeclaration;
import com.github.javaparser.ast.key.sv.KeyContextStatementBlock;
import com.github.javaparser.ast.stmt.BlockStmt;
import com.github.javaparser.ast.validator.postprocessors.Java10PostProcessor;
import com.github.javaparser.resolution.Navigator;
import com.github.javaparser.resolution.TypeSolver;
import com.github.javaparser.resolution.declarations.ResolvedReferenceTypeDeclaration;
import com.github.javaparser.resolution.model.SymbolReference;
import com.github.javaparser.symbolsolver.JavaSymbolSolver;
import com.github.javaparser.symbolsolver.javaparsermodel.JavaParserFacade;
import com.github.javaparser.symbolsolver.resolution.typesolvers.CombinedTypeSolver;
import com.google.common.cache.Cache;
import com.google.common.cache.CacheBuilder;
import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * @author Alexander Weigl
 * @version 1 (05.03.22)
 */
@NullMarked
public class JavaParserFactory {
    private @Nullable ParserConfiguration config;

    private final Services services;
    private final DynamicTypeSolver typeSolver = new DynamicTypeSolver();
    private final JavaSymbolSolver symbolResolver = new JavaSymbolSolver(typeSolver);
    private final List<CompilationUnit> bootClasses;
    private final List<CompilationUnit> libraryClasses;
    private final List<CompilationUnit> userClasses;


    public JavaParserFactory(Services services) {
        this.services = services;
        bootClasses = new ArrayList<>();
        libraryClasses = new ArrayList<>();
        userClasses = new ArrayList<>();
        typeSolver.lazyRebuild();
    }

    private JavaParserFactory(JavaParserFactory o, Services services) {
        this.services = services;
        // This is not a deep copy!
        // However, deep copying is pretty much impossible.
        // The KeyJPMapping has a reference to the old classes.
        // Therefore, doing a deep copy here "invalidates" all
        // existing KeyJavaTypes.
        bootClasses = new ArrayList<>(o.bootClasses);
        libraryClasses = new ArrayList<>(o.libraryClasses);
        userClasses = new ArrayList<>(o.userClasses);
        typeSolver.lazyRebuild();
    }

    public JavaParserFactory copy(Services services) {
        return new JavaParserFactory(this, services);
    }

    public void setBootClasses(Collection<CompilationUnit> classes) {
        bootClasses.clear();
        bootClasses.addAll(classes);
        typeSolver.lazyRebuild();
    }

    public void setLibraryClasses(Collection<CompilationUnit> classes) {
        libraryClasses.clear();
        libraryClasses.addAll(classes);
        typeSolver.lazyRebuild();
    }

    public void addUserClasses(Collection<CompilationUnit> classes) {
        userClasses.addAll(classes);
        typeSolver.lazyRebuild();
    }

    /**
     *
     * Removes compilation units from the user classes. The type solver no longer finds their
     * types.
     *
     * @param classes the units, compared by identity
     */
    public void removeUserClasses(Collection<CompilationUnit> classes) {
        Set<CompilationUnit> removed = Collections.newSetFromMap(new IdentityHashMap<>());
        removed.addAll(classes);
        userClasses.removeIf(removed::contains);
        typeSolver.lazyRebuild();
    }

    /**
     * Returns the compilation units of the boot class path.
     *
     * @return an unmodifiable view of the units
     */
    public List<CompilationUnit> getBootClasses() {
        return Collections.unmodifiableList(bootClasses);
    }

    /**
     * Returns the compilation units of the class path.
     *
     * @return an unmodifiable view of the units
     */
    public List<CompilationUnit> getLibraryClasses() {
        return Collections.unmodifiableList(libraryClasses);
    }

    /**
     * Returns the parser configuration of this factory, creating and configuring it on first use.
     * <p>
     * The configuration field is set in the guarded block below; the flow analysis cannot see
     * through the field assignment, hence the dereference of the (nullable) configuration is
     * suppressed with a scoped key.
     */
    @SuppressWarnings("dereference.of.nullable")
    private ParserConfiguration getConfiguration() {
        if (config == null) {
            config = new ParserConfiguration();
            config.setStoreTokens(true);
            // Only the names registered in ProgramTransformerRegistry are recognized as (possibly
            // supported) #name(...) meta-construct statements; everything else starting with '#'
            // is parsed as an ordinary method call and resolved as a schema variable.
            config.setKeyMetaConstructNames(ProgramTransformerRegistry.names());
            config.setLanguageLevel(ParserConfiguration.LanguageLevel.RAW);
            config.getProcessors().add(() -> new Processor() {
                @Override
                public void postProcess(ParseResult<? extends Node> result,
                        ParserConfiguration configuration) {
                    var pp = new Java10PostProcessor();
                    pp.postProcess(result, configuration);
                }
            });
            config.setSymbolResolver(getSymbolSolver());
        }
        return config;
    }

    public JavaParser createJavaParser() {
        return new JavaParser(getConfiguration());
    }

    public TypeSolver getTypeSolver() {
        return typeSolver;
    }

    /**
     * Drops the global {@link JavaParserFacade} resolution cache so that this factory's
     * {@link #typeSolver} (and through it the owning {@link Services} and its whole proof tree) can
     * be garbage-collected once the proof is disposed.
     *
     * <p>
     * {@link JavaParserFacade} keeps a {@code static WeakHashMap<TypeSolver, JavaParserFacade>}
     * ({@code JavaParserFacade.instances}) whose <em>value</em> strongly references its own
     * <em>key</em>: each value is created as {@code new JavaParserFacade(typeSolver)} and stores
     * that very type solver. A weak key that stays strongly reachable from its own value can never
     * become weakly reachable, so the entry is never evicted. Since our type solvers transitively
     * reference the owning {@link Services}, every disposed proof would otherwise be retained
     * forever through this cache — a long-standing, proof-sized memory leak.
     *
     * <p>
     * A single proof registers several short-lived type-solver keys (the {@code DynamicTypeSolver}
     * wrapper plus every {@code CombinedTypeSolver} produced by {@code rebuild()}), and the fork
     * exposes no per-key removal, so the only complete remedy is to drop the cache wholesale via
     * the
     * public {@link JavaParserFacade#clearInstances()}. This is safe: the facade is a pure
     * resolution cache that is only populated while parsing Java during loading and is rebuilt
     * lazily on the next {@code get}. We synchronize on the same monitor
     * {@code JavaParserFacade.get}
     * uses, because the backing map is a plain {@link java.util.WeakHashMap} and
     * {@code clearInstances()} is itself unsynchronized.
     */
    public void dispose() {
        synchronized (JavaParserFacade.class) {
            JavaParserFacade.clearInstances();
        }
    }

    public JavaSymbolSolver getSymbolSolver() {
        return symbolResolver;
    }

    public ParseResult<CompilationUnit> parseCompilationUnit(Reader reader) {
        return createJavaParser().parse(reader);
    }

    public ParseResult<BlockStmt> parseStatementBlock(String sr) {
        return createJavaParser().parseBlock(sr);
    }

    public ParseResult<KeyContextStatementBlock> parseContextBlock(String sr) {
        return createJavaParser().parseSchemaBlock(sr);
    }

    /**
     * A wrapper do make the type solver dynamic and aware of sourcePath changes.
     * The type solver is an attribute of {@link CompilationUnit} which are used to resolve types.
     * But it is rather a fixed value, that is set by the preprocessing in {@link JavaParser}. To
     * make the type solving
     * aware of changes to this instance without changing the behavior of JP, we introduce one
     * indirection with this class.
     * This class behaves like a {@link TypeSolver} because everything is delegated to an internal
     * {@link CombinedTypeSolver}, which is rebuild on changes on the outer instance.
     * <p>
     * Use {@link #rebuild()} to trigger a rebuild of the type solver on changing relevant setting
     * in the outer instance.
     *
     * @author Alexander Weigl
     */
    private class DynamicTypeSolver implements TypeSolver {
        private @Nullable TypeSolver delegate;
        private @Nullable TypeSolver parent;

        /**
         * rebuilds the type solver.
         */
        void rebuild() {
            CombinedTypeSolver ct = new CombinedTypeSolver();
            ct.add(new LogicalTypeSolver());
            ct.add(new ListTypeSolver(bootClasses));
            ct.add(new ListTypeSolver(libraryClasses));
            ct.add(new ListTypeSolver(userClasses));
            delegate = ct;
        }

        /**
         * The overridden declaration requires a non-null return type, but this implementation may
         * legitimately return {@code null}; the difference is suppressed with a scoped key.
         */
        @SuppressWarnings("override.return.invalid")
        @Override
        public @Nullable TypeSolver getParent() {
            return parent;
        }

        @Override
        public void setParent(TypeSolver parent) {
            this.parent = parent;
        }

        void lazyRebuild() {
            delegate = null;
        }

        @Override
        public SymbolReference<ResolvedReferenceTypeDeclaration> tryToSolveType(String name) {
            if (delegate == null) {
                rebuild();
            }
            return Objects.requireNonNull(delegate, "delegated type solver").tryToSolveType(name);
        }

        @Override
        public SymbolReference<ResolvedReferenceTypeDeclaration> tryToSolveTypeInModule(
                String qualifiedModuleName, String simpleTypeName) {
            if (delegate == null) {
                rebuild();
            }
            return Objects.requireNonNull(delegate, "delegated type solver")
                    .tryToSolveTypeInModule(qualifiedModuleName, simpleTypeName);
        }
    }

    /**
     * A type solver for the types declared in a collection of compilation units.
     */
    static class ListTypeSolver implements TypeSolver {
        private @Nullable TypeSolver parent;
        private final Collection<CompilationUnit> units;

        private final Cache<String, SymbolReference<ResolvedReferenceTypeDeclaration>> foundTypes =
            CacheBuilder.newBuilder().softValues()
                    .maximumSize(1024)
                    .build();

        public ListTypeSolver(Collection<CompilationUnit> units) {
            this.units = units;
        }

        /**
         * The overridden declaration requires a non-null return type, but this implementation may
         * legitimately return {@code null}; the difference is suppressed with a scoped key.
         */
        @SuppressWarnings("override.return.invalid")
        @Override
        public @Nullable TypeSolver getParent() {
            return parent;
        }

        @Override
        public void setParent(TypeSolver parent) {
            this.parent = parent;
        }

        @Override
        public SymbolReference<ResolvedReferenceTypeDeclaration> tryToSolveType(String name) {
            SymbolReference<ResolvedReferenceTypeDeclaration> cachedValue =
                foundTypes.getIfPresent(name);
            if (cachedValue != null) {
                return cachedValue;
            }

            // Otherwise load it
            SymbolReference<ResolvedReferenceTypeDeclaration> result = tryToSolveTypeUncached(name);
            foundTypes.put(name, result);
            return result;
        }

        @Override
        public SymbolReference<ResolvedReferenceTypeDeclaration> tryToSolveTypeInModule(
                String qualifiedModuleName, String simpleTypeName) {
            return tryToSolveType(simpleTypeName);
        }

        private SymbolReference<ResolvedReferenceTypeDeclaration> tryToSolveTypeUncached(
                String name) {
            for (CompilationUnit unit : units) {
                final Optional<TypeDeclaration<?>> primaryType = unit.getPrimaryType();
                if (primaryType.isPresent()) {
                    Optional<String> cname = primaryType.get().getFullyQualifiedName();
                    if (cname.isPresent() && cname.get().equals(name)) {
                        TypeDeclaration<?> typeDeclaration = primaryType.get();
                        JavaSymbolSolver symbolSolver = new JavaSymbolSolver(getRoot());
                        ResolvedReferenceTypeDeclaration solved =
                            symbolSolver.toTypeDeclaration(typeDeclaration);
                        return SymbolReference.solved(solved);
                    }
                }

                String packageName =
                    unit.getPackageDeclaration().map(p -> p.getName().asString()).orElse("");
                if (!name.startsWith(packageName)) {
                    continue;
                }
                // If we are looking in a compilation unit w/o a package name, we need to take the
                // whole name
                int packageNameStart = packageName.isEmpty() ? 0 : packageName.length() + 1;
                String localName =
                    name.substring(Math.min(name.length(), packageNameStart));
                Optional<TypeDeclaration<?>> astTypeDeclaration =
                    Navigator.findType(unit, localName);
                if (astTypeDeclaration.isPresent()) {
                    final var typeDeclaration = astTypeDeclaration.get();
                    JavaSymbolSolver symbolSolver = new JavaSymbolSolver(getRoot());
                    ResolvedReferenceTypeDeclaration solved =
                        symbolSolver.toTypeDeclaration(typeDeclaration);
                    return SymbolReference.solved(solved);
                }
            }
            return SymbolReference.unsolved();
        }
    }

    private class LogicalTypeSolver implements TypeSolver {

        private @Nullable TypeSolver parent;

        /**
         * The overridden declaration requires a non-null return type, but this implementation may
         * legitimately return {@code null}; the difference is suppressed with a scoped key.
         */
        @SuppressWarnings("override.return.invalid")
        @Override
        public @Nullable TypeSolver getParent() {
            return parent;
        }

        @Override
        public void setParent(TypeSolver parent) {
            this.parent = parent;
        }

        @Override
        public SymbolReference<ResolvedReferenceTypeDeclaration> tryToSolveType(String name) {
            if (name.contains("\\")) { // e.g., java.math.\bigint.
                name = "\\" + name.replaceFirst(".*\\\\", "");
                KeYJavaType kjt = services.getJavaInfo().getPrimitiveKeYJavaType(name);
                if (kjt != null) {
                    return SymbolReference.solved(new ResolvedLogicalType(kjt));
                }
            }
            return SymbolReference.unsolved();
        }

        @Override
        public SymbolReference<ResolvedReferenceTypeDeclaration> tryToSolveTypeInModule(
                String qualifiedModuleName, String simpleTypeName) {
            return tryToSolveType(simpleTypeName);
        }
    }
}
