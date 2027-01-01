/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.runallproofs.rulecoverage;

import java.nio.file.Path;
import java.util.Objects;

import de.uka.ilkd.key.control.DefaultUserInterfaceControl;
import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.proof.init.InitConfig;
import de.uka.ilkd.key.rule.BuiltInRule;
import de.uka.ilkd.key.rule.Taclet;

import org.junit.jupiter.api.Test;

import static org.assertj.core.api.Assertions.assertThat;

/** Pins the rule key format and origin parsing. */
class RuleIdTest {
    @Test
    void parsesFileAndLineFromOrigin() {
        RuleId id = RuleId.taclet("applyEq", " /src/rules/javaRules.key:17#1");
        assertThat(id.key()).isEqualTo("applyEq:javaRules.key:17");
        assertThat(id.file()).isEqualTo("javaRules.key");
        assertThat(id.line()).isEqualTo(17);
        assertThat(id.builtIn()).isFalse();
    }

    @Test
    void extractsBasenameFromWindowsStylePath() {
        RuleId id = RuleId.taclet("applyEq", " C:\\src\\integerRules.key:5#12");
        assertThat(id.key()).isEqualTo("applyEq:integerRules.key:5");
        assertThat(id.file()).isEqualTo("integerRules.key");
        assertThat(id.line()).isEqualTo(5);
    }

    @Test
    void generatedTacletFallsBackToName() {
        assertThat(RuleId.taclet("generated", null).key()).isEqualTo("generated");
        assertThat(RuleId.taclet("generated", " pos n/a").key()).isEqualTo("generated");
        assertThat(RuleId.taclet("generated", "garbage").file()).isNull();
        assertThat(RuleId.taclet("generated", "garbage").line()).isNull();
    }

    @Test
    void sameNameInDifferentFilesOrLinesStaysDistinct() {
        var a = RuleId.taclet("try", " /x/a.key:9#1");
        var b = RuleId.taclet("try", " /x/b.key:9#1");
        var c = RuleId.taclet("try", " /x/a.key:10#1");
        assertThat(a.key()).isNotEqualTo(b.key()).isNotEqualTo(c.key());
    }

    @Test
    void builtInHasOwnNamespace() {
        RuleId id = RuleId.builtIn("One Step Simplification");
        assertThat(id.key()).isEqualTo("builtin:One Step Simplification");
        assertThat(id.builtIn()).isTrue();
        assertThat(id.key()).isNotEqualTo(RuleId.taclet("One Step Simplification", null).key());
    }

    @Test
    void ofIdentifiesParsedTacletAndBuiltInRule() throws Exception {
        Path key = Path.of(Objects.requireNonNull(
            RuleIdTest.class.getResource("/testcase/rulecoverage/logicTiny.key")).toURI());
        var env = KeYEnvironment.<DefaultUserInterfaceControl>load(key);
        try {
            Proof proof = Objects.requireNonNull(env.getLoadedProof(), "loaded proof");
            Services services = proof.getServices();
            InitConfig initConfig = proof.getInitConfig();

            Taclet parsedTaclet = null;
            for (Taclet taclet : initConfig.getTaclets()) {
                if (services.getNamespaces().docs().findOrigin(taclet) != null) {
                    parsedTaclet = taclet;
                    break;
                }
            }
            assertThat(parsedTaclet).as("parsed taclet with origin").isNotNull();
            RuleId tacletId = RuleId.of(parsedTaclet, services);
            assertThat(tacletId.builtIn()).isFalse();
            assertThat(tacletId.key()).startsWith(parsedTaclet.name() + ":");
            assertThat(tacletId.file()).isNotNull();
            assertThat(tacletId.line()).isNotNull();

            BuiltInRule builtInRule = initConfig.builtInRules().iterator().next();
            RuleId builtInId = RuleId.of(builtInRule, services);
            assertThat(builtInId.key()).isEqualTo("builtin:" + builtInRule.name());
            assertThat(builtInId.builtIn()).isTrue();
            assertThat(builtInId.name()).isEqualTo(builtInRule.name().toString());
        } finally {
            env.dispose();
        }
    }
}
