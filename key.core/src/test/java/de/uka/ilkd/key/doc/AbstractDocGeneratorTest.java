/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.doc;

import java.util.List;

import de.uka.ilkd.key.scripts.meta.ArgumentsLifter;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Tests the text processing and rendering shared by the documentation generators, as well as the
 * data collected by the generators themselves.
 */
class AbstractDocGeneratorTest {

    @Test
    void cleansHtmlTagsAndEntities() {
        assertEquals("`x` < y & z > 0", AbstractDocGenerator.cleanJavadoc(
            "<code>x</code> &lt; y &amp; z &gt; 0"));
    }

    @Test
    void convertsInlineCodeAndLiteralTags() {
        assertEquals("use `{a, b}` here", AbstractDocGenerator.cleanJavadoc(
            "use {@code {a, b}} here"));
        assertEquals("literal {x}", AbstractDocGenerator.cleanJavadoc("literal {@literal {x}}"));
    }

    @Test
    void reducesLinksToLabels() {
        assertEquals("the `SchemaVariable` type", AbstractDocGenerator.cleanJavadoc(
            "the {@link org.key_project.logic.op.sv.SchemaVariable} type"));

        assertEquals("the foo(int, String) method", AbstractDocGenerator.cleanJavadoc(
            "the {@link Foo#foo(int, String) foo(int, String)} method"));
        assertEquals("the custom label", AbstractDocGenerator.cleanJavadoc(
            "the {@linkplain Foo#bar(int) custom label}"));
    }

    @Test
    void rendersInlineSnippetAsFencedCodeBlock() {
        String result = AbstractDocGenerator.cleanJavadoc(
            "before{@snippet lang=\"java\" :\n  int x = 1;\n  x++;}after");
        assertTrue(result.contains("```java\nint x = 1;\nx++;\n```"), result);
        assertTrue(result.startsWith("before\n\n```java"), result);
        assertTrue(result.contains("```\n\nafter"), result);
    }

    @Test
    void keepsUnbalancedBracesAndUnclosedTags() {
        assertEquals("unbalanced } brace", AbstractDocGenerator.cleanJavadoc("unbalanced } brace"));
        assertEquals("unclosed {@code tag",
            AbstractDocGenerator.cleanJavadoc("unclosed {@code tag"));
    }

    @Test
    void rendersTypeOnlyForUnnamedParameters() {
        var item = new DocItem("\\hasSort", "", List.of(
            new DocSignature(List.of(
                new DocParameter("", "VARIABLE", null, null, false, null, false),
                new DocParameter("", "SORT", null, null, false, null, false)), "", false)),
            null, false, List.of());

        String markdown = AbstractDocGenerator.renderMarkdown(List.of(item));

        assertTrue(markdown.contains("* `\\hasSort(VARIABLE, SORT)`"), markdown);
        assertFalse(markdown.contains(": VARIABLE"), markdown);
    }

    @Test
    void stripUsageSectionKeepsProse() {
        String documentation = "Command prose.\n\n#### Usage: \n`cmd <arg>`\n\n#### Parameters:\n"
            + "* `arg` *positional*:<br>An argument.";
        assertEquals("Command prose.", ArgumentsLifter.stripUsageSection(documentation));

        String noUsage = "Only prose.";
        assertEquals(noUsage, ArgumentsLifter.stripUsageSection(noUsage));
    }

    @Test
    void scriptDocEmitsEachCommandOnceAndListsAliases() throws Exception {
        var items = new ScriptDoc().collectData();

        var names = items.stream().map(DocItem::name).toList();
        assertEquals(names.size(), names.stream().distinct().count(), "duplicate command names");
        assertTrue(item(items, "cut").aliases().contains("assert"));
        assertTrue(item(items, "let").aliases().contains("letf"));
        assertFalse(item(items, "let").signatures().getFirst().parameters().isEmpty());
    }

    @Test
    void varcondDocUsesDistinctOverridesAndResolvesParameterNames() throws Exception {
        var items = new VarcondDoc().collectData();

        var same = item(items, "\\same").documentation();
        var sub = item(items, "\\sub").documentation();
        var strict = item(items, "\\scrictSub").documentation();
        var disjoint = item(items, "\\disjointModuloNull").documentation();
        assertEquals(4, List.of(same, sub, strict, disjoint).stream().distinct().count());

        var hasSort = item(items, "\\hasSort").documentation();
        var hasElemSort = item(items, "\\hasElementarySort").documentation();
        assertFalse(hasSort.equals(hasElemSort));
        assertFalse(item(items, "\\subFormulas").documentation()
                .equals(item(items, "\\hasSubFormulas").documentation()));

        String markdown = AbstractDocGenerator.renderMarkdown(items);
        assertFalse(markdown.contains("arg0"), markdown);
        assertTrue(markdown.contains("* `\\hasSort(VARIABLE, SORT)`"), markdown);
    }

    @Test
    void codeTransformerDocIncludesClassDescriptions() throws Exception {
        var items = new CodeTransformerDoc().collectData();

        assertFalse(items.isEmpty());
        assertFalse(item(items, "#addCast").documentation().isBlank());
        assertFalse(item(items, "#add").documentation().isBlank());
        assertFalse(item(items, "#constructorCall").documentation()
                .equals(item(items, "#specialConstructorCall").documentation()));
    }

    private static DocItem item(List<DocItem> items, String name) {
        return items.stream().filter(it -> it.name().equals(name)).findFirst()
                .orElseThrow(() -> new AssertionError("Missing documentation item: " + name));
    }
}
