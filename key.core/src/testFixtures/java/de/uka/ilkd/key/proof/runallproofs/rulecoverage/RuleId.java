/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.runallproofs.rulecoverage;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.rule.Rule;
import de.uka.ilkd.key.rule.Taclet;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * Stable identity of an applied rule, either a taclet or a built-in rule.
 *
 * @param key unique key, of the form {@code <name>:<file>:<line>}, {@code <name>}, or
 *        {@code builtin:<name>}
 * @param name the rule name
 * @param file the taclet source file basename, or {@code null} for generated taclets and built-ins
 * @param line the taclet source line, or {@code null} for generated taclets and built-ins
 * @param builtIn whether this identifies a built-in rule
 */
@NullMarked
public record RuleId(String key, String name, @Nullable String file, @Nullable Integer line,
        boolean builtIn) {

    /**
     * Creates a taclet identity from its name and parser origin string ({@code " file:line#col"}).
     * Falls back to a name-only key when no file and line can be parsed.
     *
     * @param name the taclet name
     * @param origin the origin string, may be {@code null}
     * @return the rule identity
     */
    public static RuleId taclet(String name, @Nullable String origin) {
        if (origin != null) {
            String trimmed = origin.trim();
            int hash = trimmed.lastIndexOf('#');
            if (hash >= 0) {
                String beforeHash = trimmed.substring(0, hash);
                int colon = beforeHash.lastIndexOf(':');
                if (colon > 0) {
                    String source = beforeHash.substring(0, colon);
                    String filename = basename(source);
                    Integer parsedLine = parseLine(beforeHash.substring(colon + 1));
                    if (!filename.isEmpty() && parsedLine != null) {
                        return new RuleId(name + ":" + filename + ":" + parsedLine, name, filename,
                            parsedLine, false);
                    }
                }
            }
        }
        return new RuleId(name, name, null, null, false);
    }

    /**
     * Creates a built-in rule identity in its own {@code builtin:} namespace.
     *
     * @param name the built-in rule name
     * @return the rule identity
     */
    public static RuleId builtIn(String name) {
        return new RuleId("builtin:" + name, name, null, null, true);
    }

    /**
     * Derives the identity of a rule.
     *
     * @param rule the applied rule
     * @param services services used to look up the taclet origin
     * @return the rule identity
     */
    public static RuleId of(Rule rule, Services services) {
        if (rule instanceof Taclet taclet) {
            return taclet(taclet.name().toString(),
                services.getNamespaces().docs().findOrigin(taclet));
        }
        return builtIn(rule.name().toString());
    }

    private static @Nullable Integer parseLine(String text) {
        try {
            return Integer.parseInt(text);
        } catch (NumberFormatException e) {
            return null;
        }
    }

    private static String basename(String source) {
        int slash = Math.max(source.lastIndexOf('/'), source.lastIndexOf('\\'));
        return slash >= 0 ? source.substring(slash + 1) : source;
    }
}
