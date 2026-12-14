/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.njml;

import java.io.*;
import java.nio.charset.StandardCharsets;
import java.util.*;
import java.util.stream.Collectors;

import org.antlr.v4.runtime.CharStreams;
import org.antlr.v4.runtime.CommonToken;
import org.antlr.v4.runtime.Token;
import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * This program is a little for debugging KeY Lexer.
 * <p>
 * You can start this problem via gradle: <code>
 * <pre>
 * gradle debugLexer
 * </pre>
 * </code>
 * <p>
 * This program ask for input, lexes it and shows the found token.
 *
 * @author weigl
 * @version 2019-12-09
 */
@NullMarked
public class DebugJmlLexer {
    private static final String DEFAULT_FORMAT = "%02d:%02d %15s %-40s [%d->%d] C:%d\n";
    private final PrintStream stream;
    private final String format;
    private final Collection<JmlLexer> lexer;

    public DebugJmlLexer(PrintStream stream, String format, Collection<JmlLexer> lexer) {
        this.stream = stream;
        this.format = format;
        this.lexer = lexer;
    }

    public DebugJmlLexer(List<File> files) {
        stream = System.out;
        final List<JmlLexer> lexers = new ArrayList<>();
        for (File file : files) {
            final JmlLexer created = createLexer(file, stream);
            if (created != null) {
                lexers.add(created);
            }
        }
        lexer = lexers;
        format = DEFAULT_FORMAT;
    }

    /** Creates a lexer for the given file, or {@code null} if the file cannot be read. */
    private static @Nullable JmlLexer createLexer(File file, PrintStream stream) {
        try {
            return JmlFacade.createLexer(CharStreams.fromPath(file.toPath()));
        } catch (IOException e) {
            e.printStackTrace(stream);
        }
        return null;
    }

    public static void main(String[] args) {
        if (args.length > 0) {
            new DebugJmlLexer(Arrays.stream(args).map(File::new).collect(Collectors.toList()))
                    .run();
        } else {
            try (BufferedReader input =
                new BufferedReader(new InputStreamReader(System.in, StandardCharsets.UTF_8))) {
                String tmp;
                do {
                    System.out.print(">>> ");
                    tmp = input.readLine();
                    if (tmp != null) {
                        debug(tmp);
                    } else {
                        break;
                    }
                } while (true);
            } catch (IOException e) {
                e.printStackTrace();
            }
        }
    }

    public static void debug(String content) {
        debug(JmlFacade.createLexer(CharStreams.fromString(content)));
    }

    public static void debug(JmlLexer lexer) {
        DebugJmlLexer dkl =
            new DebugJmlLexer(System.out, DEFAULT_FORMAT, Collections.singleton(lexer));
        dkl.run();
    }

    public void run() {
        for (JmlLexer l : lexer) {
            run(l);
        }
    }

    private void run(JmlLexer toks) {
        Token t;
        do {
            int modeBefore = toks._mode;
            t = toks.nextToken();
            stream.format(format, t.getLine(), t.getCharPositionInLine(),
                toks.getVocabulary().getSymbolicName(t.getType()), t.getText().replace("\n", "\\n"),
                modeBefore, toks._mode, t.getChannel());
            // if (t.getType() == JmlLexer.ERROR_CHAR) stream.println("!!ERROR!!");
        } while (t.getType() != CommonToken.EOF);
    }
}
