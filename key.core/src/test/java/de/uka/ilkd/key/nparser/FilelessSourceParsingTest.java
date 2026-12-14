/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.nparser;

import java.net.MalformedURLException;

import de.uka.ilkd.key.speclang.PositionedString;
import de.uka.ilkd.key.speclang.njml.PreParser;
import de.uka.ilkd.key.util.ExceptionTools;

import org.key_project.util.parsing.Location;
import org.key_project.util.parsing.Position;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.*;

/**
 * A {@link PositionedString} may carry no file, e.g. a script typed into the GUI or a JML comment
 * fragment passed to {@link PreParser} by the transformation pipeline. Parsing such input must
 * work, and a syntax error in it must be reported as an error with a position - not as a
 * {@link NullPointerException} from the lexer setup or the error reporter.
 */
public class FilelessSourceParsingTest {

    @Test
    public void parsesScriptWithoutSourceFile() {
        var script = ParsingFacade.parseScript(new PositionedString("rule;"));

        assertEquals(1, script.asAst().size(), "the single command should be parsed");
    }

    @Test
    public void reportsScriptSyntaxErrorWithoutSourceFile() throws MalformedURLException {
        var ex = assertThrows(RuntimeException.class,
            () -> ParsingFacade.parseScript(new PositionedString("rule")));

        assertFalse(ex instanceof NullPointerException,
            "a syntax error must not surface as a NullPointerException: " + ex);
        assertNotNull(ex.getMessage(), "a syntax error must carry a message");
        assertTrue(ex.getMessage().contains("';'"),
            "the message should name the missing semicolon, but is: " + ex.getMessage());

        var location = ExceptionTools.getLocation(ex);
        assertNotNull(location, "the syntax error should carry a position");
        assertNull(location.getFileUri(), "a fileless input has no file URI");
        assertEquals(1, location.getPosition().line(), "the error is on the first line");
    }

    @Test
    public void reportsJmlSyntaxErrorWithoutSourceFile() throws MalformedURLException {
        var ex = assertThrows(RuntimeException.class,
            () -> new PreParser().parseMethodLevel("assert ;", null, Position.newOneBased(1, 1)));

        assertFalse(ex instanceof NullPointerException,
            "a JML syntax error must not surface as a NullPointerException: " + ex);

        var location = ExceptionTools.getLocation(ex);
        assertNotNull(location, "the JML syntax error should carry a position");
        assertNull(location.getFileUri(), "a fileless comment has no file URI");
    }

    @Test
    public void scriptSyntaxErrorUsesTheGivenPosition() throws MalformedURLException {
        var start = new Location(null, Position.newOneBased(3, 7));
        var ex = assertThrows(RuntimeException.class,
            () -> ParsingFacade.parseScript(new PositionedString("rule", start)));

        var location = ExceptionTools.getLocation(ex);
        assertNotNull(location, "the syntax error should carry a position");
        assertEquals(3, location.getPosition().line(), "the given line must be kept");
        // "rule" starts at column 7 and is 4 characters long, so the missing ';' belongs at 11.
        assertEquals(11, location.getPosition().column(), "the given column must be kept");
    }
}
