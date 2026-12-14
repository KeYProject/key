/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.smt.newsmt2;

import java.io.FileNotFoundException;
import java.io.IOException;
import java.io.InputStream;
import java.net.URL;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.ArrayList;
import java.util.List;
import java.util.Objects;
import java.util.Properties;

import de.uka.ilkd.key.control.DefaultUserInterfaceControl;
import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.nparser.KeyIO;
import de.uka.ilkd.key.proof.Node;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.proof.io.ProofSaver;

import org.key_project.util.Streams;

import org.junit.jupiter.api.AfterAll;
import org.junit.jupiter.api.Assertions;
import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Tag;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.Arguments;
import org.junit.jupiter.params.provider.MethodSource;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

import static de.uka.ilkd.key.logic.equality.RenamingTermProperty.RENAMING_TERM_PROPERTY;

/**
 * This test case makes sure that all KeY formulas which are translated to axioms in SMT can
 * actually be proved in KeY.
 *
 * @author Mattias Ulbrich
 */
@Tag("slow")
// JUnit initializes this field once per class (@BeforeAll); the Initialization Checker
// cannot see that lifecycle.
@SuppressWarnings("initialization.static.field.uninitialized")
public class ProveSMTLemmasTest {
    private static final Logger LOGGER = LoggerFactory.getLogger(ProveSMTLemmasTest.class);
    private static String HEADER;

    @BeforeAll
    public static void setUpPreamble() throws IOException {
        HEADER =
            Streams.toString(Objects.requireNonNull(
                ProveSMTLemmasTest.class.getResourceAsStream("smt-lemma-header.key"),
                "the SMT lemma header must be a resource"));
    }

    @AfterAll
    @SuppressWarnings({ "NullAway", "assignment.type.incompatible" }) // deliberate null reset of
                                                                      // HEADER after all tests
    public static void tearDownClass() {
        HEADER = null;
    }

    @ParameterizedTest
    @MethodSource("data")
    public void testSMTLemmaSoundness(String name, String lemmaString) throws Exception {
        URL proofFile = getClass().getResource("SMT_lemma_" + name + ".proof");
        Path path;
        if (proofFile != null) {
            assert proofFile.getProtocol().equals("file");
            path = Paths.get(proofFile.toURI());
        } else {
            path = Files.createTempFile("SMT_lemma_" + name + "_", ".key");
            Files.writeString(path, HEADER + "\\problem { " + lemmaString + "}");
        }

        LOGGER.info("Now processing file {}", path);

        KeYEnvironment<DefaultUserInterfaceControl> env = KeYEnvironment.load(path);
        try {
            Proof loadedProof = Objects.requireNonNull(env.getLoadedProof(),
                "the proof must have been loaded");
            Objects.requireNonNull(env.getProofControl(), "the proof control must be available")
                    .startAndWaitForAutoMode(loadedProof);
            if (!loadedProof.closed()) {
                var saveFile = Paths.get(path.toAbsolutePath() + ".proof");
                ProofSaver saver = new ProofSaver(loadedProof, saveFile);
                saver.save();
                Assertions.fail("Proof does not close. See " + path + " and " + saveFile);
            } else {
                if (proofFile == null) {
                    // delete temp files
                    Files.delete(path);
                } else {
                    // and check if proofs are actually for the right theorem!
                    KeyIO io = new KeyIO(loadedProof.getServices());
                    JTerm parsedLemma = io.parseExpression(lemmaString);
                    Node actualRoot =
                        Objects.requireNonNull(loadedProof.root(), "the proof has a root");
                    var actual = actualRoot.sequent().succedent().get(0).formula();
                    if (!RENAMING_TERM_PROPERTY.equalsModThisProperty(actual, parsedLemma)) {
                        LOGGER.info("Stored : {}", parsedLemma);
                        LOGGER.warn("Proven : {}", actual);
                        Assertions.fail("The proven lemma is different from the stored one.");
                    }
                }

            }
        } finally {
            env.dispose();
        }
    }

    public static List<Arguments> data() throws IOException {
        URL url = DefinedSymbolsHandler.class.getResource("DefinedSymbolsHandler.preamble.xml");
        if (url == null) {
            throw new FileNotFoundException(
                "Cannot find resource file which should have been generated by gradle");
        }

        Properties props = new Properties();
        try (InputStream in = url.openStream()) {
            props.loadFromXML(in);
        }

        List<Arguments> result = new ArrayList<>();

        for (String name : props.stringPropertyNames()) {
            if (name.matches(".*\\.dl(\\.[0-9]+)?")) {
                result.add(Arguments.arguments(name, props.getProperty(name)));
            }
        }

        return result;
    }

}
