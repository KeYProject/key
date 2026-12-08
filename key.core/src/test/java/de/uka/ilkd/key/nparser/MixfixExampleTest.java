/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.nparser;

import java.nio.file.Path;

import de.uka.ilkd.key.control.KeYEnvironment;

import org.junit.jupiter.api.Assertions;
import org.junit.jupiter.api.Test;

class MixfixExampleTest {
    @Test
    void loadsMixfixExample() throws Exception {
        Path path = Path.of("../key.ui/examples/mixfix.key");
        KeYEnvironment<?> env = KeYEnvironment.load(path);
        Assertions.assertNotNull(env.getLoadedProof() == null ? env.getInitConfig() : env);
    }
}
