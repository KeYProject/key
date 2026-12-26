/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.scripts;

import java.io.IOException;
import java.net.URISyntaxException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.ArrayList;
import java.util.List;
import java.util.Objects;
import java.util.Set;
import java.util.function.Predicate;

import de.uka.ilkd.key.control.DefaultUserInterfaceControl;
import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.nparser.KeyAst;
import de.uka.ilkd.key.nparser.ParsingFacade;
import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.smt.newsmt2.MasterHandlerTest;

import org.key_project.util.collection.ImmutableList;

import com.fasterxml.jackson.databind.ObjectMapper;
import com.fasterxml.jackson.dataformat.yaml.YAMLFactory;
import org.jspecify.annotations.Nullable;
import org.junit.jupiter.api.Assertions;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.Arguments;
import org.junit.jupiter.params.provider.MethodSource;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

import static org.assertj.core.api.Assertions.assertThat;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * see {@link MasterHandlerTest} from where I copied quite a bit.
 */
public class TestProofScriptCommand {

    private static final @Nullable String ONLY_CASES =
        System.getProperty("key.testProofScript.only");
    private static final Logger LOGGER = LoggerFactory.getLogger(TestProofScriptCommand.class);

    public record TestInstance(
            String name,
            String key,
            String script,
            @Nullable String exception,
            String[] goals,
            Integer selectedGoal) {
    }

    public static List<Arguments> data() throws IOException, URISyntaxException {
        var folder = Paths.get("src/test/resources/de/uka/ilkd/key/scripts/cases")
                .toAbsolutePath();

        Predicate<Path> filter;
        if (ONLY_CASES != null && !ONLY_CASES.isEmpty()) {
            // if ONLY_CASES is set, only run those cases (comma separated)
            Set<String> only = Set.of(ONLY_CASES.split(" *, *"));
            filter = p -> {
                final String fileName = Objects.requireNonNull(p.getFileName(),
                    "a listed case always has a name").toString();
                return only.contains(fileName.substring(0, fileName.length() - 4));
            };
        } else {
            filter = p -> true;
        }

        try (var walker = Files.walk(folder)) {
            List<Path> files = walker.filter(it -> Objects.requireNonNull(it.getFileName(),
                "a walked case always has a name").toString().endsWith(".yml")).toList();
            var objectMapper = new ObjectMapper(new YAMLFactory());
            objectMapper.findAndRegisterModules();

            List<Arguments> args = new ArrayList<>(files.size());
            for (Path path : files) {
                if (!filter.test(path)) {
                    continue;
                }
                try {
                    TestInstance instance =
                        objectMapper.readValue(path.toFile(), TestInstance.class);
                    final String fileName = Objects.requireNonNull(path.getFileName(),
                        "a listed case always has a name").toString();
                    var name = instance.name == null ? fileName.substring(0, fileName.length() - 4)
                            : instance.name;
                    args.add(Arguments.of(instance, name));
                } catch (Exception e) {
                    System.out.println(path);
                    e.printStackTrace();
                    throw e;
                }
            }
            return args;
        }
    }

    @ParameterizedTest(name = "{1}")
    @MethodSource("data")
    void testProofScript(TestInstance data, String name) throws Exception {
        Path tmpKey = Files.createTempFile("proofscript_key_" + name, ".key");
        LOGGER.info("Testing {} using file {}", name, tmpKey);
        Files.writeString(tmpKey, data.key());

        KeYEnvironment<DefaultUserInterfaceControl> env = KeYEnvironment.load(tmpKey);

        Proof proof = Objects.requireNonNull(env.getLoadedProof(), "no proof loaded");

        KeyAst.ProofScript script = ParsingFacade.parseScript(data.script());
        ProofScriptEngine pse = new ProofScriptEngine(proof);

        boolean hasException = data.exception() != null;
        try {
            pse.execute(env.getUi(), script);
        } catch (ScriptException ex) {
            ex.printStackTrace();
            final String expectedException = Objects.requireNonNull(data.exception,
                "an exception was not expected, but got " + ex.getMessage());
            assertTrue(!expectedException.isEmpty(),
                "An exception was not expected, but got " + ex.getMessage());
            // weigl: fix spurious error on Windows machine due to different file endings.
            String message =
                Objects.requireNonNull(ex.getMessage(), "exception message expected");
            String msg = message.trim().replaceAll("\r\n", "\n");
            assertThat(msg)
                    .containsIgnoringWhitespaces(data.exception.trim())
                    .as("Unexpected exception: %s\n expected: %s",
                        ex.getMessage(), data.exception.trim());
            return;
        }

        Assertions.assertFalse(hasException,
            "exception would have been expected");

        if (data.goals() != null) {
            ImmutableList<Goal> goals = proof.openGoals();
            int expected = data.goals().length;
            Assertions.assertEquals(expected, goals.size());

            for (String expectedGoal : data.goals()) {
                assertThat(normaliseSpace(goals.head().toString())).isEqualTo(expectedGoal);
                goals = goals.tail();
            }

            if (data.selectedGoal() != null) {
                Goal goal = pse.getStateMap().getFirstOpenAutomaticGoal();
                assertThat(normaliseSpace(goal.toString()))
                        .isEqualTo(data.goals()[data.selectedGoal()]);
            }
        }
    }

    // For some layout reasons the toString may add linebreaks and spaces
    private static String normaliseSpace(String str) {
        return str.replaceAll("\\s+", " ").trim();
    }

}
