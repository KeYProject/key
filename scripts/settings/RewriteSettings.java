/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2
 * SPDX-License-Identifier: GPL-2.0-only */

import de.uka.ilkd.key.nparser.JavaKeYLexer;
import de.uka.ilkd.key.nparser.ParsingFacade;
import de.uka.ilkd.key.settings.ProofSettings;
import org.antlr.v4.runtime.CharStreams;
import org.antlr.v4.runtime.Token;
import org.key_project.util.java.StringUtil;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.Collections;
import java.util.List;
import java.util.zip.GZIPInputStream;
import java.util.zip.GZIPOutputStream;

/// Rewrites the settings of KeY files from the legacy properties-based format to the new
/// JSON-like configuration format.
///
/// The old format was a string containing a properties file (`key=value`). The new format is a
/// JSON-like tree structure. The rewrite loads the settings through the regular settings classes
/// and serializes them using the new format, so the resulting configuration represents the same
/// settings.
///
/// ## How to run the program
/// 1. Build a fat jar:
/// ```sh
/// key> ./gradlew assemble
/// ```
///
/// 2. Run this program using the shadow jar:
/// ```sh
/// java -cp ../../key.ui/build/libs/key-3.1.0-dev-exe.jar scripts/settings/RewriteSettings.java <files>
/// ```
///
/// @author Alexander Weigl
/// @version 2
public class RewriteSettings {
    private static final Logger LOGGER = LoggerFactory.getLogger(RewriteSettings.class);

    public static void main(String[] args) throws IOException {
        for (String arg : args) {
            Path path = Paths.get(arg);
            List<Path> files = Files.isDirectory(path)
                    ? Files.walk(path).filter(RewriteSettings::isKeyFile).toList()
                    : Collections.singletonList(path);
            for (Path file : files) {
                rewrite(file);
            }
        }
    }

    private static boolean isKeyFile(Path path) {
        if (!Files.isRegularFile(path)) {
            return false;
        }
        String name = path.getFileName().toString();
        if (name.endsWith(".gz")) {
            name = name.substring(0, name.length() - 3);
        }
        return name.endsWith(".key") || name.endsWith(".proof");
    }

    private static void rewrite(Path file) throws IOException {
        boolean isGzip = file.getFileName().toString().endsWith(".gz");
        LOGGER.info("Rewriting: {} (isGzip:{})", file.getFileName(), isGzip);

        String source = read(file, isGzip);
        String rewritten = rewriteSettings(source);
        if (rewritten == null) {
            LOGGER.warn("No legacy settings in file {} found", file);
            return;
        }

        write(file, isGzip, rewritten);
        LOGGER.info("File translated and written: {}", file);
    }

    private static String read(Path file, boolean isGzip) throws IOException {
        if (isGzip) {
            try (var in = new GZIPInputStream(Files.newInputStream(file))) {
                return new String(in.readAllBytes(), StandardCharsets.UTF_8);
            }
        }
        return Files.readString(file, StandardCharsets.UTF_8);
    }

    private static void write(Path file, boolean isGzip, String content) throws IOException {
        if (isGzip) {
            try (var out = new GZIPOutputStream(Files.newOutputStream(file))) {
                out.write(content.getBytes(StandardCharsets.UTF_8));
            }
        } else {
            Files.writeString(file, content, StandardCharsets.UTF_8);
        }
    }

    /// Replaces the legacy string-based `\settings` block with a configuration block. Returns
    /// `null` if the file does not contain a legacy settings block.
    static String rewriteSettings(String source) {
        JavaKeYLexer lexer = ParsingFacade.createLexer(CharStreams.fromString(source));
        // The lexer stops after `\proof` by default, but the settings block precedes the proof.
        List<? extends Token> tokens = lexer.getAllTokens();

        int settingsIdx = -1;
        for (int i = 0; i < tokens.size(); i++) {
            if (tokens.get(i).getType() == JavaKeYLexer.KEYSETTINGS) {
                settingsIdx = i;
                break;
            }
        }
        if (settingsIdx < 0) {
            return null;
        }

        int i = nextSignificant(tokens, settingsIdx + 1);
        if (i < 0 || tokens.get(i).getType() != JavaKeYLexer.LBRACE) {
            return null;
        }
        i = nextSignificant(tokens, i + 1);
        if (i < 0 || tokens.get(i).getType() != JavaKeYLexer.STRING_LITERAL) {
            // Already in the new configuration format.
            return null;
        }
        Token settingsString = tokens.get(i);
        i = nextSignificant(tokens, i + 1);
        if (i < 0 || tokens.get(i).getType() != JavaKeYLexer.RBRACE) {
            // A quoted key of a new-format block, rather than a legacy settings string.
            return null;
        }

        Token settingsKeyword = tokens.get(settingsIdx);
        Token closingBrace = tokens.get(i);

        String properties = StringUtil.trim(settingsString.getText(), '"')
                .replace("\\\\:", ":");
        ProofSettings settings = new ProofSettings(ProofSettings.DEFAULT_SETTINGS);
        settings.loadSettingsFromPropertyString(properties);

        String replacement = settingsKeyword.getText() + " " + settings.settingsToString();
        return source.substring(0, settingsKeyword.getStartIndex())
                + replacement
                + source.substring(closingBrace.getStopIndex() + 1);
    }

    private static int nextSignificant(List<? extends Token> tokens, int start) {
        for (int i = start; i < tokens.size(); i++) {
            Token token = tokens.get(i);
            if (token.getChannel() == Token.DEFAULT_CHANNEL
                    && token.getType() != Token.EOF) {
                return i;
            }
        }
        return -1;
    }
}
