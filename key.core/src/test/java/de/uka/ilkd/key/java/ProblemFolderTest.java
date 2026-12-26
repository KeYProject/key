/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java;

import java.io.IOException;
import java.net.URISyntaxException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import java.util.Objects;
import java.util.stream.Stream;

import de.uka.ilkd.key.proof.runallproofs.GenerateUnitTestsUtil;
import de.uka.ilkd.key.proof.runallproofs.ProveTest;

import org.junit.jupiter.api.DynamicTest;
import org.junit.jupiter.api.Tag;

/**
 * Proves the problems in the subfolders of a test resource folder. A problem whose file name ends
 * in {@code Wrong} is not provable. Every other problem is provable. The global settings and the
 * reload of closed proofs are those of the regression proofs.
 */
@Tag("slow")
@Tag("owntest")
public abstract class ProblemFolderTest extends ProveTest {

    /** The resource folder that holds the subfolders. */
    private final String root;

    /**
     * @param root the resource folder that holds the subfolders, for example
     *        {@code /testcase/nestedTypes}
     */
    protected ProblemFolderTest(String root) throws IOException {
        this.root = root;
        globalSettings = GenerateUnitTestsUtil.loadFromFile("automaticJAVADL.properties");
        reloadEnabled = true;
        statisticsFile = "";
    }

    /** Returns one test for each problem file in the subfolder {@code folder} of the root. */
    protected Stream<DynamicTest> problems(String folder) throws IOException, URISyntaxException {
        Path dir = Path.of(Objects.requireNonNull(
            ProblemFolderTest.class.getResource(root + "/" + folder)).toURI());
        List<Path> files;
        try (Stream<Path> list = Files.list(dir)) {
            files = list
                    .filter(p -> Objects.requireNonNull(p.getFileName(),
                        "a listed problem file always has a name").toString().endsWith(".key"))
                    .sorted().toList();
        }
        return files.stream().map(file -> {
            String name = Objects.requireNonNull(file.getFileName(),
                "a listed problem file always has a name").toString();
            boolean provable = !name.endsWith("Wrong.key");
            return DynamicTest.dynamicTest(name, () -> {
                if (provable) {
                    assertProvability(file.toString());
                } else {
                    assertUnProvability(file.toString());
                }
            });
        });
    }
}
