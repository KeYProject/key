/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.runallproofs.rulecoverage;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * Describes a rule in the universe of defined taclets and standard built-in rules.
 *
 * @param name the rule name
 * @param file the taclet source file basename, or {@code null} for generated taclets and built-ins
 * @param line the taclet source line, or {@code null} for generated taclets and built-ins
 * @param builtIn whether this describes a built-in rule
 */
@NullMarked
public record RuleDefinition(String name, @Nullable String file, @Nullable Integer line,
        boolean builtIn) {

    /**
     * Creates a rule definition from a rule identity.
     *
     * @param id the rule identity
     * @return the rule definition
     */
    public static RuleDefinition from(RuleId id) {
        return new RuleDefinition(id.name(), id.file(), id.line(), id.builtIn());
    }
}
