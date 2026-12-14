/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.util;

import java.lang.reflect.Field;
import java.nio.file.Path;
import java.util.HashMap;
import java.util.Map;
import java.util.Map.Entry;
import java.util.Objects;

import de.uka.ilkd.key.control.DefaultUserInterfaceControl;
import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.java.JavaInfo;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.logic.op.IObserverFunction;
import de.uka.ilkd.key.logic.op.IProgramMethod;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.proof.ProofAggregate;
import de.uka.ilkd.key.proof.init.*;
import de.uka.ilkd.key.proof.io.ProblemLoaderException;
import de.uka.ilkd.key.proof.io.RuleSourceFactory;
import de.uka.ilkd.key.rule.OneStepSimplifier;
import de.uka.ilkd.key.settings.ChoiceSettings;
import de.uka.ilkd.key.settings.ProofSettings;
import de.uka.ilkd.key.speclang.Contract;
import de.uka.ilkd.key.strategy.JavaStrategy;
import de.uka.ilkd.key.strategy.StrategyProperties;

import org.key_project.util.collection.ImmutableList;
import org.key_project.util.collection.ImmutableSet;
import org.key_project.util.helper.FindResources;
import org.key_project.util.java.CollectionUtil;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

import static de.uka.ilkd.key.proof.io.RuleSource.ldtFile;

@NullMarked
public class HelperClassForTests {
    public static final Path TESTCASE_DIRECTORY =
        Objects.requireNonNull(FindResources.getTestCasesDirectory());
    public static final Path DUMMY_KEY_FILE = TESTCASE_DIRECTORY.resolve("dummyTrue.key");


    @SuppressWarnings("unchecked") // the anonymous profile inherits the specialized goal-chooser
    // builders, see AbstractProfile
    private static final Profile profile = new JavaProfile() {
        // we do not want normal standard rules, but ruleSetsDeclarations is needed for string
        // library (HACK)
        @Override
        public RuleCollection getStandardRules() {
            final var ruleSource = RuleSourceFactory.fromDefaultLocation(ldtFile);
            return new RuleCollection(ImmutableList.of(ruleSource), ImmutableList.nil());
        }
    };

    public static ProofAggregate parse(Path file) {
        return parse(file, profile);
    }

    public static ProofAggregate parse(Path file, Profile profile) {
        try {
            return parseThrowException(file, profile);
        } catch (ProofInputException e) {
            throw new RuntimeException(e);
        }
    }

    public static ProofAggregate parseThrowException(Path file) throws ProofInputException {
        return parseThrowException(file, profile);
    }


    // A null monitor is allowed: KeYUserProblemFile's javadoc documents a "possibly null" monitor
    // that KeYFile stores in a @Nullable field; the constructor's @NonNull annotation lags the
    // runtime contract, so pass null through exactly as main does.
    @SuppressWarnings({ "NullAway", "return.type.incompatible" })
    public static ProofAggregate parseThrowException(Path file, Profile profile)
            throws ProofInputException {
        KeYUserProblemFile po =
            new KeYUserProblemFile("Test", file, null, profile);
        ProblemInitializer pi = new ProblemInitializer(profile);
        return pi.startProver(po, po);
    }

    /**
     * Checks if one step simplification is enabled in the given {@link Proof}.
     *
     * @param proof The {@link Proof} to read from or {@code null} to return the general settings
     *        value.
     * @return {@code true} one step simplification is enabled, {@code false} if disabled.
     */
    public static boolean isOneStepSimplificationEnabled(@Nullable Proof proof) {
        StrategyProperties props;
        if (proof != null && !proof.isDisposed()) {
            props = proof.getSettings().getStrategySettings().getActiveStrategyProperties();
        } else {
            props =
                ProofSettings.DEFAULT_SETTINGS.getStrategySettings().getActiveStrategyProperties();
        }

        return Objects.requireNonNull(props.get(StrategyProperties.OSS_OPTIONS_KEY), "OSS option")
                .equals(StrategyProperties.OSS_ON);
    }

    /**
     * Defines if one step simplification is enabled in general and within the {@link Proof}.
     *
     * @param proof The optional {@link Proof}.
     * @param enabled {@code true} use one step simplification, {@code false} do not use one step
     *        simplification.
     */
    public static void setOneStepSimplificationEnabled(@Nullable Proof proof, boolean enabled) {
        final String newVal = enabled ? StrategyProperties.OSS_ON : StrategyProperties.OSS_OFF;

        {
            final StrategyProperties newProps =
                ProofSettings.DEFAULT_SETTINGS.getStrategySettings().getActiveStrategyProperties();
            newProps.setProperty(StrategyProperties.OSS_OPTIONS_KEY, newVal);
            ProofSettings.DEFAULT_SETTINGS.getStrategySettings()
                    .setActiveStrategyProperties(newProps);
        }

        if (proof != null && !proof.isDisposed()) {
            final StrategyProperties newProps =
                proof.getSettings().getStrategySettings().getActiveStrategyProperties();
            newProps.setProperty(StrategyProperties.OSS_OPTIONS_KEY, newVal);

            JavaStrategy.updateStrategySettings(proof, newProps);
            OneStepSimplifier.refreshOSS(proof);
        }
    }

    /**
     * Ensures that the default taclet options are defined.
     *
     * @param baseDir The base directory which contains the java file.
     * @param javaPathInBaseDir The path in the base directory to the java file.
     * @return The original settings which are overwritten.
     * @throws ProblemLoaderException Occurred Exception.
     * @throws ProofInputException Occurred Exception.
     */
    public static Map<String, String> setDefaultTacletOptions(Path baseDir,
            String javaPathInBaseDir)
            throws ProblemLoaderException, ProofInputException {
        if (!ProofSettings.isChoiceSettingInitialised()) {
            // Make sure that required files exists
            Path javaFile = baseDir.resolve(javaPathInBaseDir);

            // Assert.assertTrue(javaFile.exists());
            // Load java file
            KeYEnvironment<DefaultUserInterfaceControl> environment =
                KeYEnvironment.load(javaFile, null, null, null);
            try {
                // Start proof
                ImmutableSet<Contract> contracts =
                    environment.getServices().getSpecificationRepository().getAllContracts();
                // Assert.assertFalse(contracts.isEmpty());
                Contract contract = contracts.iterator().next();
                ContractPO po = contract.createProofObl(environment.getInitConfig());
                Proof proof = environment.createProof(po);
                // Assert.assertNotNull(proof);
                proof.dispose();
            } finally {
                environment.dispose();
            }
        }
        return setDefaultTacletOptions();
    }

    /**
     * Ensures that the default taclet options are defined.
     *
     * @param javaFile The java file to load.
     * @param containerTypeName The type name which provides the target.
     * @param targetName The target to proof.
     * @return The original settings which are overwritten.
     */
    public static Map<String, String> setDefaultTacletOptionsForTarget(Path javaFile,
            String containerTypeName,
            final String targetName) {
        if (!ProofSettings.isChoiceSettingInitialised()) {
            KeYEnvironment<?> environment = null;
            Proof proof = null;
            try {
                // Load java file
                environment = KeYEnvironment.load(javaFile, null, null, null);
                // Search type
                KeYJavaType containerKJT = Objects.requireNonNull(
                    environment.getJavaInfo().getTypeByClassName(containerTypeName),
                    "container type " + containerTypeName + " not found");
                // Assert.assertNotNull(containerKJT);
                // Search observer function
                ImmutableSet<IObserverFunction> targets =
                    environment.getSpecificationRepository().getContractTargets(containerKJT);
                IObserverFunction target = Objects.requireNonNull(
                    CollectionUtil.search(targets,
                        element -> targetName.equals(element.toString())),
                    "observer target " + targetName + " not found");
                // Assert.assertNotNull(target);
                // Find first contract.
                ImmutableSet<Contract> contracts =
                    environment.getSpecificationRepository().getContracts(containerKJT, target);
                // Assert.assertFalse(contracts.isEmpty());
                Contract contract = contracts.iterator().next();
                // Start proof
                proof = environment.createProof(
                    contract.createProofObl(environment.getInitConfig(), contract));
                // Assert.assertNotNull(proof);
            } catch (Exception e) {
                if (proof != null) {
                    proof.dispose();
                }
                if (environment != null) {
                    environment.dispose();
                }
            }
        }
        return setDefaultTacletOptions();
    }

    /**
     * Ensures that the default taclet options are defined.
     *
     * @return The original settings which are overwritten.
     */
    public static Map<String, String> setDefaultTacletOptions() {
        // Assert.assertTrue(ProofSettings.isChoiceSettingInitialised());
        // Set default taclet options
        ChoiceSettings choiceSettings = ProofSettings.DEFAULT_SETTINGS.getChoiceSettings();
        var oldSettings = choiceSettings.getDefaultChoices();
        HashMap<String, String> newSettings = new HashMap<>(oldSettings);
        newSettings.putAll(MiscTools.getDefaultTacletOptions());
        choiceSettings.setDefaultChoices(newSettings);
        // Make sure that default taclet options are set
        var updatedChoiceSettings =
            ProofSettings.DEFAULT_SETTINGS.getChoiceSettings().getDefaultChoices();
        for (Entry<String, String> entry : newSettings.entrySet()) {
            // Assert.assertEquals(entry.getValue(), updatedChoiceSettings.get(entry.getKey()));
        }
        return oldSettings;
    }

    /**
     * Restores the given taclet options.
     *
     * @param options The taclet options to restore.
     */
    public static void restoreTacletOptions(@Nullable Map<String, String> options) {
        if (options != null) {
            // Assert.assertTrue(ProofSettings.isChoiceSettingInitialised());
            ProofSettings.DEFAULT_SETTINGS.getChoiceSettings().setDefaultChoices(options);
            // Make sure that taclet options are restored
            var updatedChoiceSettings =
                ProofSettings.DEFAULT_SETTINGS.getChoiceSettings().getDefaultChoices();
            for (Entry<String, String> entry : options.entrySet()) {
                // Assert.assertEquals(entry.getValue(), updatedChoiceSettings.get(entry.getKey()));
            }
        }
    }

    /**
     * Searches a {@link IProgramMethod} in the given {@link Services}.
     *
     * @param services The {@link Services} to search in.
     * @param containerTypeName The name of the type which contains the method.
     * @param methodFullName The method name to search.
     * @return The first found {@link IProgramMethod} in the type, or {@code null} if none matches.
     */
    public static @Nullable IProgramMethod searchProgramMethod(Services services,
            String containerTypeName, final String methodFullName) {
        JavaInfo javaInfo = services.getJavaInfo();
        KeYJavaType containerKJT = Objects.requireNonNull(
            javaInfo.getTypeByClassName(containerTypeName),
            "container type " + containerTypeName + " not found");
        // Assert.assertNotNull(containerKJT);
        Iterable<IProgramMethod> pms = javaInfo.getAllProgramMethods(containerKJT);
        IProgramMethod pm =
            CollectionUtil.search(pms, element -> methodFullName.equals(element.getFullName()));
        if (pm == null) {
            pms = javaInfo.getConstructors(containerKJT);
            pm = CollectionUtil.search(pms,
                element -> methodFullName.equals(element.getFullName()));
        }
        // Assert.assertNotNull(pm);
        return pm;
    }

    public static Services createServices(Path keyFile) {
        return Objects.requireNonNull(HelperClassForTests.parse(keyFile).getFirstProof(), "proof")
                .getServices();
    }

    public static Services createServices() {
        return createServices(DUMMY_KEY_FILE);
    }

    public static KeYEnvironment<DefaultUserInterfaceControl> createKeYEnvironment()
            throws ProblemLoaderException {
        return KeYEnvironment.load(DUMMY_KEY_FILE);
    }

    public static Field field(Object o, String fieldName) throws NoSuchFieldException {
        final Field field = o.getClass().getDeclaredField(fieldName);
        field.setAccessible(true);
        return field;
    }

    // reflection cannot be checked statically and the reflected value may be null; callers
    // declare the expected type via the type parameter
    @SuppressWarnings({ "unchecked", "return.type.incompatible" })
    public static <T> T get(Object o, String fieldName)
            throws NoSuchFieldException, IllegalAccessException {
        final Field field = field(o, fieldName);
        return (T) field.get(o);
    }

}
