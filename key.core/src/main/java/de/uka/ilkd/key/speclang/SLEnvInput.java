/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.*;

import de.uka.ilkd.key.java.JavaInfo;
import de.uka.ilkd.key.java.JavaService;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.ProgramElement;
import de.uka.ilkd.key.java.ast.StatementBlock;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.abstraction.Type;
import de.uka.ilkd.key.java.ast.declaration.ClassDeclaration;
import de.uka.ilkd.key.java.ast.declaration.InterfaceDeclaration;
import de.uka.ilkd.key.java.ast.declaration.TypeDeclaration;
import de.uka.ilkd.key.java.ast.statement.*;
import de.uka.ilkd.key.java.visitor.JavaASTCollector;
import de.uka.ilkd.key.java.visitor.JavaASTWalker;
import de.uka.ilkd.key.logic.op.IProgramMethod;
import de.uka.ilkd.key.logic.op.LocationVariable;
import de.uka.ilkd.key.proof.init.Profile;
import de.uka.ilkd.key.proof.init.ProofInputException;
import de.uka.ilkd.key.proof.io.AbstractEnvInput;
import de.uka.ilkd.key.proof.io.KeYFile;
import de.uka.ilkd.key.proof.io.RuleSource;
import de.uka.ilkd.key.proof.io.RuleSourceFactory;
import de.uka.ilkd.key.proof.mgt.SpecificationRepository;
import de.uka.ilkd.key.settings.GeneralSettings;
import de.uka.ilkd.key.settings.ProofIndependentSettings;
import de.uka.ilkd.key.speclang.jml.JMLSpecExtractor;
import de.uka.ilkd.key.speclang.jml.translation.JMLSpecFactory;

import org.key_project.util.collection.DefaultImmutableSet;
import org.key_project.util.collection.ImmutableList;
import org.key_project.util.collection.ImmutableSet;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;


/**
 * EnvInput for standalone specification language front ends.
 */
@NullMarked
public final class SLEnvInput extends AbstractEnvInput {
    private static final Logger LOGGER = LoggerFactory.getLogger(SLEnvInput.class);


    // -------------------------------------------------------------------------
    // constructors
    // -------------------------------------------------------------------------

    public SLEnvInput(@Nullable Path javaPath, List<Path> classPath, @Nullable Path bootClassPath,
            @Nullable Profile profile, List<Path> includes) {
        super(getLanguage() + " specifications", javaPath, classPath, bootClassPath, profile,
            includes);
    }


    // -------------------------------------------------------------------------
    // internal methods
    // -------------------------------------------------------------------------

    public static String getLanguage() {
        GeneralSettings gs = ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings();
        if (gs.isUseJML()) {
            return "JML";
        } else {
            return "no";
        }
    }

    private KeYJavaType[] sortKJTs(KeYJavaType[] kjts) {
        Arrays.sort(kjts, (o1, o2) -> {
            assert o1.getFullName() != null : "type without name: " + o1;
            assert o2.getFullName() != null : "type without name: " + o2;
            return o1.getFullName().compareTo(o2.getFullName());
        });
        return kjts;
    }


    private ImmutableSet<PositionedString> createDLLibrarySpecsHelper(
            Collection<KeYJavaType> allKJTs,
            Path basePath) throws ProofInputException {
        ImmutableSet<PositionedString> warnings = DefaultImmutableSet.nil();
        int i = 0;
        for (KeYJavaType kjt : allKJTs) {
            Type javaType = kjt.getJavaType();
            if (!(javaType instanceof TypeDeclaration)
                    || !((TypeDeclaration) javaType).isLibraryClass()) {
                continue;
            }

            final Path file = basePath.resolve(kjt.getFullName().replace(".", "/") + ".key");
            if (!Files.exists(file)) {
                continue;
            }
            RuleSource rs = RuleSourceFactory.initRuleFile(file);

            // read rule source found
            LOGGER.debug("Reading library specification file: {}", file);
            final KeYFile keyFile = new KeYFile(file.toString(), rs, null, getProfile());
            keyFile.setInitConfig(initConfig);
            warnings = warnings.union(keyFile.read());
            i += 1;
        }
        LOGGER.info("Read {} library specification files from {}", i, basePath);
        return warnings;
    }


    /**
     * For all library classes C, look for file C.key in same directory; if found, read
     * specifications from this file.
     */
    private ImmutableSet<PositionedString> createDLLibrarySpecs() throws ProofInputException {
        final Collection<KeYJavaType> allKJTs =
            initConfig.getServices().getJavaInfo().getAllKeYJavaTypes();
        ImmutableSet<PositionedString> warnings = DefaultImmutableSet.nil();
        JavaService javaService = initConfig.getServices().getJavaService();
        warnings =
            warnings.union(createDLLibrarySpecsHelper(allKJTs, javaService.getBootClassPath()));

        for (Path file : javaService.getLibraryPath()) {
            warnings =
                warnings.union(createDLLibrarySpecsHelper(allKJTs, file.toAbsolutePath()));
        }
        return warnings;
    }

    /**
     * The body of a schematic, abstract, or native method (such as {@code $allocate}) is
     * {@code null}. The AST walkers tolerate a null root: {@code walk(null)} falls through to
     * {@code doAction(null)}, whose type tests evaluate to {@code false}, so a bodyless method
     * contributes no collected elements. This restores the behaviour prior to the nullness
     * annotations; the violation of the walker's non-null root parameter is scoped to this
     * method.
     */
    @SuppressWarnings({ "return.type.incompatible", "NullAway" })
    private static StatementBlock collectorRoot(IProgramMethod pm) {
        return pm.getBody();
    }

    private void addLoopInvariants(SpecExtractor specExtractor,
            final SpecificationRepository specRepos, final KeYJavaType kjt, final IProgramMethod pm)
            throws ProofInputException {
        // Loop invariants.
        final JavaASTCollector collector = new JavaASTCollector(
            collectorRoot(pm),
            LoopStatement.class);
        collector.start();
        for (ProgramElement loop : collector.getNodes()) {
            LoopSpecification inv = specExtractor.extractLoopInvariant(pm, (LoopStatement) loop);
            if (inv != null) {
                specRepos.addLoopInvariant(inv.setTarget(kjt, pm));
            }
        }
    }

    private void addLoopContracts(SpecExtractor specExtractor,
            final SpecificationRepository specRepos, final IProgramMethod pm)
            throws ProofInputException {
        // Loop contracts on loops.
        // For loop contracts on blocks, see addBlockAndLoopContracts.
        final JavaASTCollector collector = new JavaASTCollector(
            collectorRoot(pm),
            LoopStatement.class);
        collector.start();

        for (ProgramElement loop : collector.getNodes()) {
            final ImmutableSet<LoopContract> loopContracts =
                specExtractor.extractLoopContracts(pm, (LoopStatement) loop);

            for (LoopContract specification : loopContracts) {
                specRepos.addLoopContract(specification, true);
            }
        }
    }

    private void addBlockAndLoopContracts(SpecExtractor specExtractor,
            final SpecificationRepository specRepos, final IProgramMethod pm)
            throws ProofInputException {
        // Block and loop contracts.
        final JavaASTCollector blockCollector = new JavaASTCollector(
            collectorRoot(pm),
            StatementBlock.class);
        blockCollector.start();
        for (ProgramElement block : blockCollector.getNodes()) {
            final ImmutableSet<BlockContract> blockContracts =
                specExtractor.extractBlockContracts(pm, (StatementBlock) block);

            for (BlockContract specification : blockContracts) {
                specRepos.addBlockContract(specification, true);
            }

            final ImmutableSet<LoopContract> loopContracts =
                specExtractor.extractLoopContracts(pm, (StatementBlock) block);

            for (LoopContract specification : loopContracts) {
                specRepos.addLoopContract(specification, true);
            }
        }
    }

    private void addMergePointStatements(SpecExtractor specExtractor,
            final SpecificationRepository specRepos, final IProgramMethod pm,
            final @Nullable ImmutableList<LocationVariable> methodParameters)
            throws ProofInputException {
        // merge point statements
        final JavaASTCollector mpsCollector = new JavaASTCollector(
            collectorRoot(pm),
            MergePointStatement.class);
        mpsCollector.start();
        for (ProgramElement mps : mpsCollector.getNodes()) {
            final ImmutableSet<MergeContract> mergeContracts = specExtractor
                    .extractMergeContracts(pm, (MergePointStatement) mps, methodParameters);
            mergeContracts.forEach(specRepos::addMergeContract);
        }
    }

    private void addLabeledBlockContracts(SpecExtractor specExtractor,
            final SpecificationRepository specRepos, final IProgramMethod pm)
            throws ProofInputException {
        final JavaASTCollector labeledCollector = new JavaASTCollector(
            collectorRoot(pm),
            LabeledStatement.class);
        labeledCollector.start();
        for (ProgramElement labeled : labeledCollector.getNodes()) {
            final ImmutableSet<BlockContract> blockContracts =
                specExtractor.extractBlockContracts(pm, (LabeledStatement) labeled);
            for (BlockContract specification : blockContracts) {
                specRepos.addBlockContract(specification, true);
            }
        }
    }

    private void addLabeledLoopContracts(SpecExtractor specExtractor,
            final SpecificationRepository specRepos, final IProgramMethod pm)
            throws ProofInputException {
        final JavaASTCollector labeledCollector = new JavaASTCollector(
            collectorRoot(pm),
            LabeledStatement.class);
        labeledCollector.start();
        for (ProgramElement labeled : labeledCollector.getNodes()) {
            final ImmutableSet<LoopContract> loopContracts =
                specExtractor.extractLoopContracts(pm, (LabeledStatement) labeled);
            for (LoopContract specification : loopContracts) {
                specRepos.addLoopContract(specification, true);
            }
        }
    }

    private void transformProgramElements(final IProgramMethod pm) throws ProofInputException {
        Services services = initConfig.getServices();
        JMLSpecFactory jsf = new JMLSpecFactory(services);
        var walker = new JavaASTWalker(collectorRoot(pm)) {
            public @Nullable ProofInputException exception = null;

            @Override
            protected void doAction(final ProgramElement node) {
                try {
                    if (node instanceof JmlAssert) {
                        jsf.translateJmlAssertCondition((JmlAssert) node, pm);
                    } else if (node instanceof SetStatement) {
                        jsf.translateSetStatement((SetStatement) node, pm);
                    }
                } catch (ProofInputException e) {
                    // Store the first exception that occurred
                    if (this.exception == null) {
                        this.exception = e;
                    }
                }
            }
        };
        walker.start();
        if (walker.exception != null) {
            throw walker.exception;
        }
    }

    private ImmutableSet<PositionedString> createSpecs(SpecExtractor specExtractor)
            throws ProofInputException {
        final JavaInfo javaInfo = initConfig.getServices().getJavaInfo();
        final SpecificationRepository specRepos =
            initConfig.getServices().getSpecificationRepository();

        // read DL library specs before any other specs
        ImmutableSet<PositionedString> warnings = createDLLibrarySpecs();

        // sort types alphabetically (necessary for deterministic names)
        final Collection<KeYJavaType> allKeYJavaTypes = javaInfo.getAllKeYJavaTypes();
        final KeYJavaType[] kjts =
            sortKJTs(allKeYJavaTypes.toArray(new KeYJavaType[0]));

        // create specifications for all types
        for (KeYJavaType kjt : kjts) {
            if (!(kjt.getJavaType() instanceof ClassDeclaration
                    || kjt.getJavaType() instanceof InterfaceDeclaration)) {
                continue;
            }

            // class invariants, represents clauses, ...
            final ImmutableSet<SpecificationElement> classSpecs =
                specExtractor.extractClassSpecs(kjt);
            specRepos.addSpecs(classSpecs);

            // Check whether a static invariant is present.
            // Later, we will only add static invariants to contracts per default if
            // there is an explicit static invariant present.
            boolean staticInvPresent = false;
            for (SpecificationElement s : classSpecs) {
                if (s instanceof ClassInvariant && ((ClassInvariant) s).isStatic()) {
                    staticInvPresent = true;
                    break;
                }
            }

            // contracts, loop invariants
            for (IProgramMethod pm : javaInfo.getAllProgramMethodsLocallyDeclared(kjt)) {
                // contracts
                final List<SpecificationElement> methodSpecs =
                    specExtractor.extractMethodSpecs(pm, staticInvPresent);
                ImmutableList<LocationVariable> params = null;
                if (!methodSpecs.isEmpty()) {
                    params = ((Contract) methodSpecs.getFirst()).getOrigVars().params;
                }
                specRepos.addSpecs(DefaultImmutableSet.fromCollection(methodSpecs));

                Type declaringType = Objects.requireNonNull(pm.getContainerType(),
                    "method without container type: " + pm.getName()).getJavaType();

                // Create default contracts for all methods except KeY default methods (like <init>)
                // and Object methods.
                if (methodSpecs.isEmpty()
                        && (declaringType instanceof TypeDeclaration decl && decl.isLibraryClass())
                        && !declaringType.getFullName().equals("java.lang.Object")
                        && !pm.isImplicit()) {
                    specRepos.addContract(specExtractor.createDefaultContract(pm,
                        initConfig.getActivatedChoices().exists(
                            choice -> choice.category().equals("soundDefaultContracts")
                                    && choice.name().toString()
                                            .equals("soundDefaultContracts:on"))));
                }

                // Block and loop contracts contain the local variables that the block or loop
                // modifies. Set statements modify ghost variables and are therefore translated
                // first.
                transformProgramElements(pm);
                addLoopInvariants(specExtractor, specRepos, kjt, pm);
                addLoopContracts(specExtractor, specRepos, pm);
                addBlockAndLoopContracts(specExtractor, specRepos, pm);
                addMergePointStatements(specExtractor, specRepos, pm, params);
                addLabeledBlockContracts(specExtractor, specRepos, pm);
                addLabeledLoopContracts(specExtractor, specRepos, pm);
            }

            // constructor contracts
            for (IProgramMethod constructor : javaInfo.getConstructors(kjt)) {
                assert constructor.isConstructor();
                final List<SpecificationElement> constructorSpecs =
                    specExtractor.extractMethodSpecs(constructor, staticInvPresent);
                specRepos.addSpecs(DefaultImmutableSet.fromCollection(constructorSpecs));
            }
            specRepos.processJavaType(kjt);
        }

        // add initially clauses to constructor contracts
        specRepos.createContractsFromInitiallyClauses();

        // update warnings to user
        final ImmutableSet<PositionedString> jmlWarnings =
            DefaultImmutableSet.fromImmutableList(specExtractor.getWarnings());
        warnings = warnings.union(jmlWarnings);
        return warnings;
    }


    // -------------------------------------------------------------------------
    // public interface
    // -------------------------------------------------------------------------

    @Override
    // read() has no specifications to read when JML is disabled (getLanguage() == "no"); null is
    // returned as the legacy "no input" marker for that mode (KeY's standard setup always enables
    // JML, so this branch is effectively unreachable in practice). Keep the honest @Nullable rather
    // than collapsing the explicit null with requireNonNull, which would change this contract.
    @SuppressWarnings({ "override.return.invalid", "NullAway" })
    public @Nullable ImmutableSet<PositionedString> read() throws ProofInputException {
        if (initConfig == null) {
            throw new IllegalStateException("InitConfig not set.");
        }

        final GeneralSettings gs = ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings();

        if (gs.isUseJML()) {
            return createSpecs(new JMLSpecExtractor(initConfig));
        } else {
            return null;
        }
    }

    @Override
    public @Nullable Path getInitialFile() {
        return null;
    }
}
