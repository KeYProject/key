/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package org.key_project.key.cli;

import java.util.Objects;

import org.junit.jupiter.api.Test;
import picocli.CommandLine;

import static org.assertj.core.api.Assertions.assertThat;

/**
 * Tests that the printed usage text is self-contained: it explains the commands and options
 * without relying on section numbers of the specification document.
 */
class HelpTextTest {

    @Test
    void usageDoesNotReferToSpecificationSections() {
        CommandLine cli = Main.createCommandLine();

        assertThat(cli.getUsageMessage()).doesNotContain("§");
        for (CommandLine subcommand : cli.getSubcommands().values()) {
            assertThat(subcommand.getUsageMessage())
                    .as("usage of %s", subcommand.getCommandName())
                    .doesNotContain("§");
        }
    }

    @Test
    void scriptUsageExplainsItsCommandLanguage() {
        CommandLine script = Objects.requireNonNull(
            Main.createCommandLine().getSubcommands().get("script"), "script subcommand");

        assertThat(script.getUsageMessage())
                .contains("proceed", "apply", "auto", "assert-closed", "print-open-goals");
    }

    @Test
    void settingsUsageExplainsTheFormatAndKeys() {
        CommandLine prove = Objects.requireNonNull(
            Main.createCommandLine().getSubcommands().get("prove"), "prove subcommand");

        assertThat(prove.getUsageMessage())
                .contains("flat JSON", "intRules", "integerSimplificationRules");
    }
}
