/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.njml;

import java.io.IOException;
import java.net.URISyntaxException;
import java.net.URL;
import java.nio.file.Path;
import java.util.Objects;
import java.util.Properties;
import java.util.stream.Stream;

import de.uka.ilkd.key.control.DefaultUserInterfaceControl;
import de.uka.ilkd.key.proof.init.AbstractProfile;
import de.uka.ilkd.key.proof.io.AbstractProblemLoader;
import de.uka.ilkd.key.proof.io.ProblemLoaderControl;
import de.uka.ilkd.key.proof.io.SingleThreadProblemLoader;
import de.uka.ilkd.key.util.ParserExceptionTest;

import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.Arguments;
import org.junit.jupiter.params.provider.MethodSource;

/**
 * This test case is used to ensure that errors in JML (and perhaps also in Java)
 * are reported with a reasonable error message and the right position pointing
 * into the file.
 *
 * To add a test case, locate the "exceptional" directory in the resources
 * (below the directory for this package here) and add your single Java file
 * that contains an error that should be presented to the user (like syntax
 * error, unresolved names, ...)
 *
 * See README.md in said directory for information on the meta-data inside
 * the Java files.
 *
 * @author Mattias Ulbrich
 */
public class JMLParserExceptionTest extends ParserExceptionTest {

    /*
     * Usually a directory is scanned for files to operate on.
     * If this here is not null, this file name (referring to the resources
     * directory) will be loaded.
     */
    // FIX_FILE is deliberately null; getFiles() then scans a directory
    @SuppressWarnings("assignment.type.incompatible")
    private static final String FIX_FILE = null; // "SomeSpecificFile.java";

    public static Stream<Arguments> getFiles() throws URISyntaxException, IOException {
        URL fileURL = Objects.requireNonNull(JMLParserExceptionTest.class.getResource(
            "exceptional"), "the exceptional test directory must be on the classpath");
        return getFiles(FIX_FILE, fileURL, ".java");
    }


    @ParameterizedTest(name = "case {1}")
    @MethodSource("getFiles")
    public void testParseAndInterpret(Path file, Path localFilename) throws Exception {
        parseAndInterpret(file);
    }

    @Override
    protected void tryLoadFile(Path file) throws Exception {
        ProblemLoaderControl control = new DefaultUserInterfaceControl(null);
        // unused loader options; null was always passed here
        @SuppressWarnings({ "NullAway", "argument.type.incompatible" })
        AbstractProblemLoader pl = new SingleThreadProblemLoader(file, null, null,
            null, AbstractProfile.getDefaultProfile(), false,
            control, false, new Properties());
        pl.setLoadSingleJavaFile(true);
        pl.load();
    }
}
