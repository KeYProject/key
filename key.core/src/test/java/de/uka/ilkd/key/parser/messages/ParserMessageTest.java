/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.parser.messages;

import java.io.IOException;
import java.nio.charset.Charset;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.Collection;
import java.util.LinkedList;
import java.util.List;
import java.util.Objects;
import java.util.stream.StreamSupport;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.proof.io.ProblemLoaderException;
import de.uka.ilkd.key.util.ExceptionTools;
import de.uka.ilkd.key.util.HelperClassForTests;

import org.key_project.util.parsing.Location;

import org.junit.jupiter.api.Disabled;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.provider.Arguments;

import static org.junit.jupiter.api.Assertions.*;

/**
 * Parameterized JUnit test suite intended for ensuring a certain quality for parser messages. Every
 * test case consists of an erroneous JML file that will be opened by JML parser during a test run.
 * The parser will throw an exception whose contents will be verified.
 * <p>
 * For further documentation, see: key/doc/README.parserMessageTest
 *
 * @author Kai Wallisch
 */
@Disabled("See issue #1500")
public class ParserMessageTest {
    private static final String DOC_FILE = "key/doc/README.parserMessageTest";

    private final List<String> lines;
    private final ProblemLoaderException exception;
    private final Location location;
    private Path javaFile;

    /**
     * Method for creating parameters for a parameterized test run. Returned collection is a set of
     * constructor parameters.
     */
    public static Collection<Arguments> data() throws IOException {
        Path testDataDir = HelperClassForTests.TESTCASE_DIRECTORY.resolve("parserMessageTest");
        var data = new LinkedList<Arguments>();
        final var files = Files.list(testDataDir).filter(Files::isDirectory).toList();
        for (Path file : files) {
            if (!Files.exists(file.resolve("IGNORE"))) {
                data.add(Arguments.of(file));
            }
        }
        return data;
    }

    // uses the deprecated Location#getFileURI() accessor of the legacy location API
    @SuppressWarnings("deprecation")
    public ParserMessageTest(Path sourceDir) throws Exception {
        // retrieve the Java file contained in the given source directory:

        try (var stream = Files.newDirectoryStream(sourceDir, "*.java")) {
            var javaFiles = StreamSupport.stream(stream.spliterator(), false)
                    .toList();
            if (javaFiles.size() >= 2) {
                fail("Found multiple Java files in directory " + sourceDir
                    + "\nCannot unambiguously determine Java source file.");
            }
            javaFile = javaFiles.getFirst();
        }
        assertNotEquals(null, javaFile, "No Java file found in directory " + sourceDir);

        /*
         * Retrieve information about expected parser message from given Java source file.
         */
        lines = Files.readAllLines(javaFile, Charset.defaultCharset());
        assertTrue(lines.size() >= 3,
            "Number of lines in file " + javaFile
                + " is less than required minimal number of lines."
                + "\nFirst three lines of tested Java source file must contain "
                + "information about expected parser message. " + "See file " + DOC_FILE
                + " for more information.");

        try {
            KeYEnvironment.load(javaFile);
            fail("Parsing unexpectedly did not throw a " + "ProblemLoaderException for file "
                + javaFile);
            throw new Error(); // to make the rest of the method unreachable
        } catch (ProblemLoaderException e) {
            exception = e;
        }

        location = Objects.requireNonNull(ExceptionTools.getLocation(exception),
            "Cannot recover error location from Exception: " + exception);

        assertNotNull(Objects.requireNonNull(location.getFileUri(),
            "Couldn't recreate file URL from received exception."));

        assertEquals(javaFile.toAbsolutePath(),
            Paths.get(Objects.requireNonNull(location.getFileUri())),
            "Filename retrieved from parser message "
                + "doesn't match filename of originally parsed file.");
    }

    @Test
    public void verifyMessage() {
        String firstLine = lines.get(0);
        assertTrue(firstLine.startsWith("//MSG "),
            "First line of file " + javaFile + " must start with \"//MSG *regexp*\", "
                + "to specify a regular expression for the " + "expected parser message.");
        String parserMessageRegExp = firstLine.substring(6);
        String message =
            Objects.requireNonNull(exception.getMessage(), "the exception has a message");

        assertTrue(message.matches(parserMessageRegExp),
            "Message of ProblemLoaderException doesn't match regular expression, "
                + "that was specified in file " + javaFile + "\nRequested regular expression: "
                + parserMessageRegExp + "\nRetrieved exception message: " + message);
    }

    @Test
    public void verifyLineNumber() {
        String secondLine = lines.get(1);
        assertTrue(secondLine.startsWith("//LINE "),
            "Second line of file " + javaFile + " must start with \"//LINE *number*\", "
                + "to specify the line number in which a parser error is " + "expected to occur.");
        int expectedLineNumber = Integer.parseInt(secondLine.substring(7));

        assertEquals(expectedLineNumber, location.getPosition().line(),
            "Line number " + location.getPosition().line() + " of retrieved parser message "
                + "doesn't match expected line number " + expectedLineNumber + ".");
    }

    @Test
    public void verifyColumnNumber() {
        String thirdLine = lines.get(2);
        assertTrue(thirdLine.startsWith("//COL "),
            "Third line of file " + javaFile + " must start with \"//COL *number*\", "
                + "to specify the column number in which a parser error is "
                + "expected to occur.");
        int expectedColumnNumber = Integer.parseInt(thirdLine.substring(6));

        assertEquals(expectedColumnNumber, location.getPosition().column(),
            "Column number of retrieved parser message " + "doesn't match expected column number.");
    }

}
