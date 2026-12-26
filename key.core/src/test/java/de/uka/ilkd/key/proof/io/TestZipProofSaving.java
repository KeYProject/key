/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.io;

import java.io.IOException;
import java.io.InputStream;
import java.io.OutputStream;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Objects;

import de.uka.ilkd.key.control.DefaultUserInterfaceControl;
import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.proof.Proof;

import org.junit.jupiter.api.Test;

public class TestZipProofSaving {

    @Test
    public void testZip() throws Exception {

        Path file = Files.createTempFile("keyZipTest", ".key");
        Path fileTarget = Files.createTempFile("keyZipTest", ".proof.gz");
        drain(Objects.requireNonNull(getClass().getResourceAsStream("keyZipTest.key"),
            "the test resource must be on the class path"), Files.newOutputStream(file));
        proveAndSaveZip(file, fileTarget);

        loadZip(fileTarget);
    }

    private void loadZip(Path fileTarget) throws Exception {
        KeYEnvironment<DefaultUserInterfaceControl> env = KeYEnvironment.load(fileTarget);
        Objects.requireNonNull(env.getProofControl(), "the proof control must be available")
                .startAndWaitForAutoMode(
                    Objects.requireNonNull(env.getLoadedProof(),
                        "the proof must have been loaded"));
    }

    private void proveAndSaveZip(Path file, Path fileTarget)
            throws ProblemLoaderException {
        KeYEnvironment<DefaultUserInterfaceControl> env = KeYEnvironment.load(file);
        Proof proof =
            Objects.requireNonNull(env.getLoadedProof(), "the proof must have been loaded");
        Objects.requireNonNull(env.getProofControl(), "the proof control must be available")
                .startAndWaitForAutoMode(proof);
        GZipProofSaver proofSaver = new GZipProofSaver(proof, fileTarget.toString(), "n/a");
        proofSaver.save();
    }

    private void drain(InputStream is, OutputStream os) throws IOException {
        try {
            byte[] buffer = new byte[4096];
            int read = is.read(buffer);
            while (read >= 0) {
                os.write(buffer, 0, read);
                read = is.read(buffer);
            }
        } finally {
            if (is != null) {
                is.close();
            }
            if (os != null) {
                os.close();
            }
        }
    }

}
