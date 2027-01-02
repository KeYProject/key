/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.informationflow;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Objects;

import de.uka.ilkd.key.control.DefaultUserInterfaceControl;
import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.speclang.Contract;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

/// The proof obligation for an information flow contract of a constructor executes this
/// constructor. The private constructors of the class are not accessible from the class in the
/// unnamed package that contains the program of a proof obligation (JLS 6.6.1).
@SuppressWarnings("initialization.field.uninitialized")
public class ConstructorNonInterferenceTest {
    private static final String SOURCE = """
            package pk;

            public class A {
                public static int secret;
                public int f;

                /*@ private normal_behavior
                  @ determines f \\by x; @*/
                private A(int x) {
                    f = secret;
                }

                /*@ private normal_behavior
                  @ determines f \\by x; @*/
                private A(boolean x) {
                    f = 1;
                }

                /*@ public normal_behavior
                  @ determines f \\by x; @*/
                public A(long x) {
                    f = 0;
                }
            }
            """;

    @TempDir
    Path folder;

    /// Returns whether the automatic proof search proves the information flow contract of the
    /// constructor with the given parameter type.
    private boolean provesNonInterference(String parameterType) throws Exception {
        Files.createDirectories(folder.resolve("src/pk"));
        Files.writeString(folder.resolve("src/pk/A.java"), SOURCE);
        Files.writeString(folder.resolve("problem.key"),
            "\\profile \"java-infflow\";\n\\javaSource \"src\";\n\\problem { true }\n");
        KeYEnvironment<DefaultUserInterfaceControl> env =
            KeYEnvironment.load(folder.resolve("problem.key"), null, null, null);
        try {
            Contract contract = env.getSpecificationRepository().getAllContracts().stream()
                    .filter(it -> it.getName().startsWith("pk.A[pk.A::A(" + parameterType
                        + ")].Non-interference"))
                    .findFirst().orElseThrow();
            Proof proof = env.createProof(contract.createProofObl(env.getInitConfig()));
            Objects.requireNonNull(env.getProofControl(), "proof control")
                    .startAndWaitForAutoMode(proof);
            return proof.closed();
        } finally {
            env.dispose();
        }
    }

    @Test
    void privateConstructorThatLeaksASecretIsNotProved() throws Exception {
        assertFalse(provesNonInterference("int"),
            "the constructor A(int) assigns secret to f, so f depends on more than x");
    }

    @Test
    void privateConstructorWithoutLeakIsProved() throws Exception {
        assertTrue(provesNonInterference("boolean"), "the constructor A(boolean) assigns 1 to f");
    }

    @Test
    void publicConstructorIsProved() throws Exception {
        assertTrue(provesNonInterference("long"), "the constructor A(long) assigns 0 to f");
    }
}
