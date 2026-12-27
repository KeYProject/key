/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.gui.fx.sourceview;

import java.util.Collection;

import org.fxmisc.richtext.model.StyleSpans;
import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

/** Toolkit-free tests for the source syntax highlighter. */
class SourceHighlighterTest {

    @Test
    void highlightsNumberLiteralsAndFeatureJmlMarkers() {
        SourceHighlighter.Result result =
            SourceHighlighter.highlight("int x = 42;\n//+@ requires x > 0;");
        assertEquals(1, result.numbers());
        assertEquals(1, result.annotations());
        StyleSpans<Collection<String>> spans = result.spans();
        assertEquals(result.length(), spans.length());
    }

    @Test
    void highlightsJmlBlockFeatureListAsAnnotation() {
        SourceHighlighter.Result result =
            SourceHighlighter.highlight("/*+@ public normal_behavior */ int x;");
        assertTrue(result.annotations() >= 1);
        assertTrue(result.jmlKeywords() >= 1);
    }

    @Test
    void numberLiteralSpansCoverTextExactly() {
        String text = "a = 0xFF; b = 1_000L; c = 1.5e-3f;";
        SourceHighlighter.Result result = SourceHighlighter.highlight(text);
        assertEquals(3, result.numbers());
        assertEquals(text.length(), result.spans().length());
    }
}
