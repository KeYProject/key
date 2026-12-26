/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.scripts;

import java.io.IOException;
import java.net.URI;
import java.nio.file.InvalidPathException;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.*;
import java.util.function.Consumer;
import java.util.stream.Collectors;

import de.uka.ilkd.key.control.AbstractUserInterfaceControl;
import de.uka.ilkd.key.nparser.JavaKeYParser;
import de.uka.ilkd.key.nparser.KeyAst;
import de.uka.ilkd.key.nparser.ParsingFacade;
import de.uka.ilkd.key.proof.Goal;
import de.uka.ilkd.key.proof.Node;
import de.uka.ilkd.key.proof.Proof;

import org.key_project.util.parsing.Location;

import org.antlr.v4.runtime.RuleContext;
import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

/// The central engine for executing proof scripts in KeY.
/// Manages command registration, loading, and execution on proofs.
/// Maintains an [EngineState] for tracking execution context.
///
/// @author Mattias Ulbrich
/// @author Alexander Weigl
public class ProofScriptEngine {
    private static final Logger LOGGER = LoggerFactory.getLogger(ProofScriptEngine.class);

    /**
     * The collection of known script commands.
     */
    private static final Map<String, ProofScriptCommand> COMMANDS = loadCommands();

    /**
     * The engine state map.
     */
    private EngineState stateMap;


    // the engine state receives this engine during construction; it only stores the reference
    @SuppressWarnings({ "argument.type.incompatible", "assignment.type.incompatible" })
    public ProofScriptEngine(Proof proof) {
        super();
        this.stateMap = new EngineState(proof, this);
    }


    public static Map<String, ProofScriptCommand> loadCommands() {
        Map<String, ProofScriptCommand> result = new HashMap<>();
        var loader = ServiceLoader.load(ProofScriptCommand.class);

        for (ProofScriptCommand cmd : loader) {
            for (var alias : cmd.getAliases()) {
                result.put(alias, cmd);
            }
        }

        return result;
    }

    public void setInitiallySelectedGoal(@Nullable Goal initiallySelectedGoal) {
        this.stateMap.setGoal(initiallySelectedGoal);
    }

    public void execute(AbstractUserInterfaceControl uiControl, ScriptBlock block)
            throws ScriptException, InterruptedException {
        execute(uiControl, block.commands());
    }

    public void execute(AbstractUserInterfaceControl uiControl, Path file)
            throws ScriptException, InterruptedException, IOException {
        KeyAst.ProofScript script = ParsingFacade.parseScript(file);
        execute(uiControl, script);
    }

    public void execute(AbstractUserInterfaceControl ui, KeyAst.ProofScript script)
            throws ScriptException, InterruptedException {
        execute(ui, script.asAst());
    }

    public void execute(AbstractUserInterfaceControl uiControl, List<ScriptCommandAst> commands)
            throws InterruptedException, ScriptException {
        if (commands.isEmpty()) { // no commands given, no work to do
            return;
        }

        Location start = commands.getFirst().location();
        Proof proof = stateMap.getProof();

        // add the filename (if available) to the statemap.
        try {
            URI url = Objects.requireNonNull(commands.getFirst().location(),
                "no location recorded for the first command").fileUri();
            stateMap.setBaseFileName(Paths.get(Objects.requireNonNull(url, "no file uri")));
        } catch (NullPointerException | InvalidPathException ignored) {
            // weigl: occurs on windows platforms, due to the fact
            // that the URI contains "<unknown>" from ANTLR4 when read by string
            // "<" is illegal on windows
        }

        int cnt = 0;
        for (ScriptCommandAst ast : commands) {
            if (Thread.interrupted()) {
                throw new InterruptedException();
            }

            String name = ast.commandName();

            String cmd = ast.asCommandLine();


            try {
                final Node firstNode = stateMap.getFirstOpenAutomaticGoal().node();
                final Consumer<ProofScriptEngine.Message> observer = stateMap.getObserver();
                if (observer != null && stateMap.isEchoOn()) {
                    observer.accept(new ExecuteInfo(cmd, start, firstNode.serialNr()));
                }

                ProofScriptCommand command = COMMANDS.get(name);
                if (command == null) {
                    throw new ScriptException("Unknown command " + name, ast.location());
                }

                if (stateMap.isEchoOn()) {
                    LOGGER.debug("[{}] goal: {}, source line: {}, command: {}", ++cnt,
                        firstNode.serialNr(), String.valueOf(ast.location()), cmd);
                }
                command.execute(uiControl, ast, stateMap);
                firstNode.getNodeInfo().setScriptRuleApplication(true);
                LOGGER.info("done with command {}", cmd);
            } catch (InterruptedException ie) {
                throw ie;
            } catch (ProofAlreadyClosedException e) {
                if (stateMap.isFailOnClosedOn()) {
                    throw new ScriptException(
                        String.format("""
                                        Proof already closed while trying to fetch next goal.
                                This error can be suppressed by setting '@failonclosed off'.

                                Command: %s
                                Position: %s
                                """,
                            ast.asCommandLine(), ast.location()));
                } else {
                    LOGGER.info(
                        "Proof already closed at command \"{}\" at line {}, terminating",
                        ast.commandName(),
                        String.valueOf(ast.location()));
                    break;
                }
            } catch (Exception e) {
                LOGGER.debug("GOALS: {}",
                    proof.getSubtreeGoals(Objects.requireNonNull(proof.root(),
                        "proof has no root node")).size());
                proof.getSubtreeGoals(Objects.requireNonNull(stateMap.getProof().root(),
                    "proof has no root node"))
                        .forEach(g -> LOGGER.debug("{}", g.sequent()));

                LOGGER.debug("Commands: {}", commands.stream()
                        .map(ScriptCommandAst::asCommandLine)
                        .collect(Collectors.joining("\n")));

                throw new ScriptException(
                    String.format("Error while executing script: %s%n%nCommand: %s%nPosition: %s%n",
                        e.getMessage(), ast.asCommandLine(), ast.location()),
                    e);
            }
        }
    }


    public static String prettyPrintCommand(JavaKeYParser.ProofScriptCommandContext ctx) {
        return ctx.cmd.getText() +
            (ctx.proofScriptParameters() != null
                    ? " " + ctx.proofScriptParameters().proofScriptParameter().stream()
                            .map(RuleContext::getText)
                            .collect(Collectors.joining(" "))
                    : "")
            + ";";
    }


    public EngineState getStateMap() {
        return stateMap;
    }

    /**
     * Set the routine that is executed before every successfully executed command.
     *
     * @param monitor the monitor to set, or null to disable command monitoring
     */
    public void setCommandMonitor(@Nullable Consumer<Message> monitor) {
        this.stateMap.setObserver(monitor);
    }

    public static @Nullable ProofScriptCommand getCommand(String commandName) {
        return COMMANDS.get(commandName);
    }

    public interface Message {
    }

    public record EchoMessage(String message) implements Message {
    }

    public record ExecuteInfo(String command, @Nullable Location location, int nodeSerial)
            implements Message {
    }
}
