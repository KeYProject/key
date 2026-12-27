/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package org.key_project.key.llm;

import java.util.ArrayList;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.concurrent.CancellationException;
import java.util.concurrent.CompletableFuture;
import java.util.concurrent.ExecutionException;
import java.util.concurrent.TimeUnit;
import java.util.concurrent.TimeoutException;

import de.uka.ilkd.key.proof.Node;
import de.uka.ilkd.key.proof.Proof;

import org.key_project.key.llm.AgentResult.Question;
import org.key_project.key.llm.AgentResult.ToolActivity;
import org.key_project.key.llm.AgentResult.ToolCallInfo;
import org.key_project.key.llm.LlmContext.LlmMessage;
import org.key_project.key.llm.mcp.AgentTool;
import org.key_project.key.llm.mcp.KeYAgentTools;
import org.key_project.key.llm.mcp.tools.ScriptingTools;

import com.google.gson.GsonBuilder;
import org.jspecify.annotations.Nullable;

/**
 * The KeY-Agent driver: runs one conversation turn as a bounded tool-calling loop and pauses for
 * user interaction (questions, tool approvals and user-initiated backgrounding of running calls).
 * <p>
 * Life cycle:
 * <ol>
 * <li>{@link #begin begin(...)} runs until a final answer ({@link AgentResult.Done}), a question
 * ({@link AgentResult.NeedsInput}), an approval request ({@link AgentResult.NeedsApproval}), a
 * background pause ({@link AgentResult.PausedForBackground}) or an error
 * ({@link AgentResult.Failed}) occurs.</li>
 * <li>On a question, the UI shows it and calls {@link #answerQuestion(String)}.</li>
 * <li>On an approval request, the UI asks the user and calls
 * {@link #decideApproval(boolean, boolean)}.</li>
 * <li>On a background pause, the running tool call continues on the {@link ToolDispatcher} pool;
 * its output is enqueued into the session's {@link TurnQueue} and this loop is resumed with
 * {@link #submitBackgroundOutput(String, String)}.</li>
 * </ol>
 * <p>
 * Every tool call is submitted to the {@link ToolDispatcher} and awaited on this loop's thread, so
 * the loop can honor {@link #cancel() cancellation} and {@link #requestBackground() backgrounding}
 * while the call runs. The messages of one round are staged (see {@code staged}) and committed to
 * the session's context only when the round resolves (a backgrounded round must not leave dangling
 * {@code tool_calls} in the context while other turns are built from it).
 *
 * @author Alexander Weigl
 */
public class AgentLoop {
    private final LlmSession session;
    private final ChatCompletionsClient completions;

    private final List<Map<String, Object>> thread = new ArrayList<>();
    /** The messages of the current round, committed to the context when the round resolves. */
    private final List<LlmMessage> staged = new ArrayList<>();
    private final List<ToolActivity> activities = new ArrayList<>();
    /**
     * Tool results for the calls of a batch that follow the call a pause stopped at: they are
     * appended when the turn resumes so every {@code tool_call} of the paused assistant message
     * has a matching tool result (strict OpenAI-compatible endpoints reject unpaired calls).
     */
    private final List<LlmMessage> pendingSkippedToolResults = new ArrayList<>();
    private AgentRequest request;
    /**
     * The skill effective for the current turn (from the {@code /skill:} directive of the message
     * or the session's active skill). A non-empty {@code allowedTools} whitelist restricts which
     * tool calls the loop may dispatch; {@code null} (or an empty whitelist) keeps all enabled
     * tools available.
     */
    private @Nullable Skill effectiveSkill;
    /**
     * The KeY-specific tool names (Proof/Taclets) the model loaded via {@code list_tools} in this
     * turn; they are advertised in the following rounds. Cleared when the turn ends.
     */
    private final Set<String> requestedKeYSpecificTools = new LinkedHashSet<>();
    private int rounds = 0;
    private boolean cancelled = false;
    private volatile boolean backgroundRequested = false;
    private @Nullable Pending pending;

    private interface Pending {
    }

    private record PendingApproval(String toolCallId, String name, String arguments)
            implements Pending {
    }

    private record PendingQuestion(String toolCallId, List<Question> questions) implements Pending {
    }

    private record PendingBackground(String jobId, String toolCallId, String name, String arguments)
            implements Pending {
    }

    /** The outcome of awaiting a dispatched tool call on this loop's thread. */
    private sealed interface AwaitResult permits AwaitDone, AwaitBackgrounded, AwaitCancelled {
    }

    /** The tool finished; {@code content} is the tool-result text (or an error message). */
    private record AwaitDone(String content) implements AwaitResult {
    }

    /** The user moved the call into the background (the {@link BackgroundJob} carries it). */
    private record AwaitBackgrounded(String jobId) implements AwaitResult {
    }

    /** The turn was cancelled while the call was running (the call itself keeps running). */
    private record AwaitCancelled() implements AwaitResult {
    }

    public AgentLoop(LlmSession session, ChatCompletionsClient completions) {
        this.session = session;
        this.completions = completions;
    }

    /**
     * Starts a new turn with the given raw user input. Resolves {@code $}, {@code @} and
     * {@code /} markup, assembles the request and runs the loop.
     */
    public AgentResult begin(String rawUserText, @Nullable Proof proof, @Nullable Node node,
            @Nullable Skill skill) {
        var resolver = new PromptResolver.Context() {
            @Override
            public @Nullable Proof proof() {
                return proof;
            }

            @Override
            public @Nullable Node node() {
                return node;
            }
        };
        var resolved = PromptResolver.resolve(rawUserText, session, resolver);

        // /skill: directive of this message wins; otherwise the session's active skill applies
        Skill effective =
            resolved.skillName() != null ? SkillLibrary.INSTANCE.get(resolved.skillName())
                    : skill;
        effectiveSkill = effective;
        requestedKeYSpecificTools.clear();
        request = ExtendedPrompt.build(session, proof, node, resolved.text(), effective);
        thread.clear();
        thread.addAll(request.messages());
        staged.clear();
        activities.clear();
        pendingSkippedToolResults.clear();
        rounds = 0;
        cancelled = false;
        backgroundRequested = false;
        pending = null;
        return loop();
    }

    /** Continues the turn after the user answered a question. */
    public AgentResult answerQuestion(String answer) {
        if (!(pending instanceof PendingQuestion q)) {
            return new AgentResult.Failed(new IllegalStateException("no pending question"));
        }
        pending = null;
        addToolResult(q.toolCallId(), "Answer: " + answer, false);
        appendSkippedToolResultsToContext();
        return loop();
    }

    /**
     * Continues the turn after an approval decision.
     *
     * @param allow whether the tool may run
     * @param always remember the decision without further prompts for this tool
     */
    public AgentResult decideApproval(boolean allow, boolean always) {
        if (!(pending instanceof PendingApproval p)) {
            return new AgentResult.Failed(new IllegalStateException("no pending approval"));
        }
        pending = null;
        if (!allow) {
            addToolResult(p.toolCallId(),
                "[Tool call denied by the user: " + p.name() + "]", false);
            appendSkippedToolResultsToContext();
            return loop();
        }
        if (always) {
            session.getMcpClient().allowWithoutApproval(p.name());
        }
        // the approved tool runs like any other: dispatched, so it can be backgrounded too
        var observer = session.getTurnObserver();
        if (observer != null) {
            observer.toolStarted(new ToolCallInfo(p.toolCallId(), p.name(), p.arguments()));
        }
        var future = dispatchApproved(p.name(), p.arguments());
        var outcome = await(future, p.toolCallId(), p.name(), p.arguments());
        if (observer != null) {
            observer.toolFinished(p.toolCallId(), outcome instanceof AwaitDone done
                    ? done.content()
                    : "[moved to background]");
        }
        return switch (outcome) {
            case AwaitDone d -> {
                addToolResult(p.toolCallId(), d.content(), true);
                appendSkippedToolResultsToContext();
                yield loop();
            }
            case AwaitBackgrounded bg -> new AgentResult.PausedForBackground(bg.jobId(),
                p.name(), p.arguments());
            case AwaitCancelled ignored -> {
                addToolResult(p.toolCallId(), "[Tool call cancelled by the user]", false);
                appendSkippedToolResultsToContext();
                yield done("(Turn cancelled by the user.)");
            }
        };
    }

    /**
     * The approval pause shared by ordinary tools and the intercepted ones ({@code subagent},
     * {@code execute}): consults the approval policy and, if the tool needs it, commits the
     * round and parks the turn. Returns the pause result, or {@code null} when the tool may
     * run right away.
     */
    private @Nullable AgentResult pauseForApproval(String id, String name, String arguments) {
        if (!session.getMcpClient().requiresApproval(name)) {
            return null;
        }
        commitRound();
        pending = new PendingApproval(id, name, arguments);
        return new AgentResult.NeedsApproval(new ToolCallInfo(id, name, arguments));
    }

    /**
     * Dispatches an approved tool call: the intercepted tools run their real task outside the
     * dispatch lock (their registered bodies are placeholders that cannot run; the snippets'
     * facade calls and the child loops acquire the lock themselves per call), while ordinary
     * tools are dispatched serialized.
     */
    private CompletableFuture<?> dispatchApproved(String name, String arguments) {
        return switch (name) {
            case KeYAgentTools.TOOL_EXECUTE -> session.getToolDispatcher()
                    .submitTask(() -> ScriptingTools.run(session, arguments));
            case KeYAgentTools.TOOL_SUBAGENT -> session.getToolDispatcher()
                    .submitTask(() -> SubagentRunner.run(session, completions, arguments,
                        this::isCancelled));
            default -> session.getToolDispatcher().submit(session, name, arguments);
        };
    }

    /**
     * Resumes this (parked) turn after a background tool call finished: validates that the job
     * belongs to this loop's pending background state, appends the tool result, commits the round
     * and continues the loop.
     */
    public AgentResult submitBackgroundOutput(String jobId, String content) {
        if (!(pending instanceof PendingBackground pb) || !pb.jobId().equals(jobId)) {
            return new AgentResult.Failed(
                new IllegalStateException("no pending background job " + jobId));
        }
        if (cancelled) {
            // the turn was stopped while the job was running; discard the round (it is staged
            // and therefore not part of the context)
            pending = null;
            return done("(Turn cancelled by the user.)");
        }
        pending = null;
        var msg = LlmMessage.tool(pb.toolCallId(), content);
        thread.add(msg.toOpenAiMap());
        staged.add(msg);
        for (var skipped : pendingSkippedToolResults) {
            thread.add(skipped.toOpenAiMap());
            staged.add(skipped);
        }
        pendingSkippedToolResults.clear();
        activities.add(new ToolActivity(pb.name(), pb.arguments(), content));
        commitRound();
        return loop();
    }

    /**
     * Requests that the currently running (foreground) tool call be moved into the background.
     * Takes effect on this loop's next await poll. The call keeps running on the dispatcher pool;
     * the loop parks with {@link AgentResult.PausedForBackground} and is resumed when the job's
     * output arrives.
     */
    public void requestBackground() {
        backgroundRequested = true;
    }

    /** Requests cancellation; takes effect after the current await poll or HTTP call returns. */
    public void cancel() {
        cancelled = true;
    }

    public boolean isCancelled() {
        return cancelled;
    }

    public boolean hasPendingQuestion() {
        return pending instanceof PendingQuestion;
    }

    public boolean hasPendingApproval() {
        return pending instanceof PendingApproval;
    }

    /** Whether a tool-calling round is in progress (used to enable/disable the stop button). */
    public boolean isRunning() {
        return !cancelled && pending == null;
    }

    // --------------------------------------------------------------------- core loop

    private AgentResult loop() {
        int maxRounds = Math.max(1, request.maxToolRounds());
        while (true) {
            if (cancelled || Thread.currentThread().isInterrupted()) {
                return done("(Turn cancelled by the user.)");
            }
            if (rounds >= maxRounds) {
                return done("(Stopped: the maximum number of tool rounds (" + maxRounds
                    + ") was reached without a final answer.)");
            }

            final Map<String, Object> response;
            try {
                response = completions.complete(session, new AgentRequest(request.model(),
                    List.copyOf(thread), currentTools(), request.temperature(),
                    request.maxOutputTokens(), request.maxToolRounds()));
            } catch (Exception e) {
                return new AgentResult.Failed(e);
            }

            final Map<?, ?> message;
            try {
                message = extractMessage(response);
            } catch (Exception e) {
                return new AgentResult.Failed(e);
            }

            var toolCalls = asList(message.get("tool_calls"));
            String content = contentText(message.get("content"));

            if (toolCalls == null || toolCalls.isEmpty()) {
                var answer = new LlmMessage("assistant", content);
                session.getContext().addMessage(answer);
                return new AgentResult.Done(content, List.copyOf(activities));
            }

            rounds++;
            var normalizedToolCalls = normalizeToolCalls(casts(toolCalls));
            var assistantMsg = LlmMessage.assistant(content, normalizedToolCalls);
            thread.add(assistantMsg.toOpenAiMap());
            staged.add(assistantMsg);

            var interrupted = processBatch(normalizedToolCalls);
            if (interrupted != null) {
                return interrupted; // NEEDS_INPUT, NEEDS_APPROVAL, PAUSED_FOR_BACKGROUND or
                                    // cancelled
            }
            // the round resolved: commit its messages to the context
            commitRound();
        }
    }

    /**
     * Executes a batch of tool calls (sequentially). Returns a non-null result when the turn must
     * pause for the user or stop; {@code null} when the turn can continue with the collected tool
     * results.
     */
    private @Nullable AgentResult processBatch(List<Map<String, Object>> toolCalls) {
        backgroundRequested = false;
        for (int i = 0; i < toolCalls.size(); i++) {
            var interrupted = processCall(toolCalls.get(i));
            if (interrupted != null) {
                if (interrupted instanceof AgentResult.NeedsInput
                        || interrupted instanceof AgentResult.NeedsApproval
                        || interrupted instanceof AgentResult.PausedForBackground) {
                    // the remaining calls of this batch will never run: record skipped results
                    // for them so the paused assistant message's tool_calls all stay paired
                    for (int j = i + 1; j < toolCalls.size(); j++) {
                        pendingSkippedToolResults.add(LlmMessage.tool(toolCallId(toolCalls.get(j)),
                            "[Tool call skipped: the turn paused for user input on a previous"
                                + " tool call; call this tool again if it is still needed]"));
                    }
                }
                return interrupted;
            }
        }
        return null;
    }

    private static String toolCallId(Map<String, Object> toolCall) {
        return String.valueOf(toolCall.get("id"));
    }

    /**
     * Gives every tool call a unique, non-blank id. Local or proxied models occasionally omit the
     * id or repeat it; two results with the same {@code tool_call_id} collide on strict endpoints.
     */
    private static List<Map<String, Object>> normalizeToolCalls(
            List<Map<String, Object>> toolCalls) {
        var result = new ArrayList<Map<String, Object>>(toolCalls.size());
        var usedIds = new HashSet<String>();
        int seq = 0;
        for (var call : toolCalls) {
            var copy = new LinkedHashMap<String, Object>(call);
            Object idObj = call.get("id");
            String id = idObj == null ? null : String.valueOf(idObj);
            if (id == null || id.isBlank() || "null".equals(id) || !usedIds.add(id)) {
                String candidate;
                do {
                    candidate = "call_" + (++seq);
                } while (!usedIds.add(candidate));
                id = candidate;
                copy.put("id", id);
            }
            result.add(copy);
        }
        return result;
    }

    /** Appends the skipped tool results of a paused batch to the thread and the context. */
    private void appendSkippedToolResultsToContext() {
        for (var msg : pendingSkippedToolResults) {
            thread.add(msg.toOpenAiMap());
            session.getContext().addMessage(msg);
        }
        pendingSkippedToolResults.clear();
    }

    private @Nullable AgentResult processCall(Map<String, Object> toolCall) {
        var id = String.valueOf(toolCall.get("id"));
        Object func = toolCall.get("function");
        var function = func instanceof Map<?, ?> f ? f : Map.of();
        var name = String.valueOf(function.get("name"));
        var arguments = function.get("arguments") == null ? "{}"
                : String.valueOf(function.get("arguments"));

        // the disabled set is a kill switch for every tool, including the intercepted ones
        // (execute/subagent/ask_llm) that bypass the generic dispatcher's check
        if (session.getMcpClient().isDisabled(name)) {
            stagedTool(id, "[Tool '" + name + "' is disabled in the settings]");
            return null;
        }

        // a skill with a tool whitelist binds the whole turn: calls outside the whitelist are
        // denied without being dispatched (mirrors the sub-agent whitelist, see SubagentRunner)
        final var skill = effectiveSkill;
        if (skill != null && !skill.allowedTools().isEmpty()
                && !skill.allowedTools().contains(name)) {
            stagedTool(id,
                "[Tool '" + name + "' is not in the whitelist of skill '" + skill.name() + "']");
            return null;
        }

        // KeY-specific tools (Proof/Taclets) must be loaded through list_tools first; a call
        // to a tool that was never advertised is denied so the advertised set stays the
        // ground truth of what the model may do this turn.
        if (isKeySpecificTool(name) && !requestedKeYSpecificTools.contains(name)) {
            stagedTool(id, "[Tool '" + name + "' is not loaded. Call list_tools with its "
                + "category (\"proof\" or \"taclets\") or its name to load it, then call it"
                + " again.]");
            return null;
        }

        // list_tools documents the tools and, when asked for a KeY-specific category or name,
        // loads those tools for the following rounds
        if (KeYAgentTools.TOOL_LIST_TOOLS.equals(name)) {
            rememberDiscoveredTools(arguments);
        }

        if (KeYAgentTools.TOOL_QUESTION.equals(name)) {
            if (!LlmSettings.INSTANCE.getAllowAgentQuestions()) {
                stagedTool(id, "[Asking the user is disabled in the settings]");
                return null;
            }
            // mid-batch pause: the messages up to here are part of the context (pre-existing
            // behaviour); the rest of the batch is aborted
            commitRound();
            var questions = parseQuestions(arguments);
            pending = new PendingQuestion(id, questions);
            return new AgentResult.NeedsInput(questions);
        }

        if (KeYAgentTools.TOOL_SKILL.equals(name)) {
            if (!LlmSettings.INSTANCE.getAgentCanUseSkills()) {
                stagedTool(id, "[Skills are disabled in the settings]");
                return null;
            }
            var skillName = parseSkillId(arguments);
            if (skillName == null || SkillLibrary.INSTANCE.get(skillName) == null) {
                stagedTool(id,
                    "[Unknown skill: " + (skillName == null ? "(missing id)" : skillName)
                        + "]");
                return null;
            }
            session.setActiveSkill(skillName);
            stagedTool(id, "[Skill '" + skillName + "' activated for subsequent turns]");
            return null;
        }

        if (KeYAgentTools.TOOL_SUBAGENT.equals(name)) {
            if (!LlmSettings.INSTANCE.getSubagentsEnabled()) {
                stagedTool(id, "[Spawning sub-agents is disabled in the settings]");
                return null;
            }
            // subagent is ask-approved by default: the approval is decided like for ordinary
            // tools, the approved delegation then runs outside the dispatch lock
            var pause = pauseForApproval(id, name, arguments);
            if (pause != null) {
                return pause;
            }
            long seqBefore = session.getSubagentLog().latestSeq();
            var observer = session.getTurnObserver();
            if (observer != null) {
                observer.toolStarted(new ToolCallInfo(id, name, arguments));
            }
            var future = dispatchApproved(name, arguments);
            var outcome = await(future, id, name, arguments);
            if (observer != null) {
                observer.toolFinished(id, outcome instanceof AwaitDone done
                        ? done.content()
                        : "[moved to background]");
            }
            return switch (outcome) {
                case AwaitDone d -> {
                    stagedTool(id, d.content());
                    activities.add(subagentActivity(name, arguments, d.content(), seqBefore));
                    yield null;
                }
                case AwaitBackgrounded bg -> new AgentResult.PausedForBackground(bg.jobId(),
                    name, arguments);
                case AwaitCancelled ignored -> done("(Turn cancelled by the user.)");
            };
        }

        if (KeYAgentTools.TOOL_ASK_LLM.equals(name)) {
            if (!LlmSettings.INSTANCE.getAskLlmEnabled()) {
                stagedTool(id, "[ask_llm is disabled in the settings]");
                return null;
            }
            var observer = session.getTurnObserver();
            if (observer != null) {
                observer.toolStarted(new ToolCallInfo(id, name, arguments));
            }
            // a fresh LLM query runs without the dispatch lock: an HTTP round-trip must not stall
            // parallel sub-agents or other sessions' tool calls (the query never dispatches tools,
            // so no nested locking is possible)
            var future = session.getToolDispatcher().submitTask(
                () -> AskLlmRunner.run(session, completions, arguments));
            var outcome = await(future, id, name, arguments);
            if (observer != null) {
                observer.toolFinished(id, outcome instanceof AwaitDone done
                        ? done.content()
                        : "[moved to background]");
            }
            return switch (outcome) {
                case AwaitDone d -> {
                    stagedTool(id, d.content());
                    activities.add(new ToolActivity(name, arguments, d.content()));
                    yield null;
                }
                case AwaitBackgrounded bg -> new AgentResult.PausedForBackground(bg.jobId(), name,
                    arguments);
                case AwaitCancelled ignored -> done("(Turn cancelled by the user.)");
            };
        }

        if (KeYAgentTools.TOOL_EXECUTE.equals(name)) {
            // execute is ask-approved by default: the approval is decided like for ordinary
            // tools, the approved snippet then runs outside the dispatch lock (the snippet's
            // facade calls acquire the lock per call; holding it across the whole snippet
            // would deadlock the facade)
            var pause = pauseForApproval(id, name, arguments);
            if (pause != null) {
                return pause;
            }
            var observer = session.getTurnObserver();
            if (observer != null) {
                observer.toolStarted(new ToolCallInfo(id, name, arguments));
            }
            var future = dispatchApproved(name, arguments);
            var outcome = await(future, id, name, arguments);
            if (observer != null) {
                observer.toolFinished(id, outcome instanceof AwaitDone done
                        ? done.content()
                        : "[moved to background]");
            }
            return switch (outcome) {
                case AwaitDone d -> {
                    stagedTool(id, d.content());
                    activities.add(new ToolActivity(name, arguments, d.content()));
                    yield null;
                }
                case AwaitBackgrounded bg -> new AgentResult.PausedForBackground(bg.jobId(), name,
                    arguments);
                case AwaitCancelled ignored -> done("(Turn cancelled by the user.)");
            };
        }

        var pause = pauseForApproval(id, name, arguments);
        if (pause != null) {
            return pause;
        }

        var observer = session.getTurnObserver();
        if (observer != null) {
            observer.toolStarted(new ToolCallInfo(id, name, arguments));
        }
        var future = session.getToolDispatcher().submit(session, name, arguments);
        var outcome = await(future, id, name, arguments);
        if (observer != null) {
            observer.toolFinished(id, outcome instanceof AwaitDone done
                    ? done.content()
                    : "[moved to background]");
        }
        return switch (outcome) {
            case AwaitDone d -> {
                stagedTool(id, d.content());
                activities.add(new ToolActivity(name, arguments, d.content()));
                yield null;
            }
            case AwaitBackgrounded bg -> new AgentResult.PausedForBackground(bg.jobId(), name,
                arguments);
            case AwaitCancelled ignored -> done("(Turn cancelled by the user.)");
        };
    }

    /**
     * Awaits the dispatched tool call on this loop's thread, polling so that cancellation and
     * user-initiated backgrounding take effect while the call runs. The call itself is never
     * cancelled (proof tools are not interruptible); a cancelled turn simply discards the staged
     * round.
     */
    private AwaitResult await(CompletableFuture<?> future, String toolCallId, String name,
            String arguments) {
        while (true) {
            if (cancelled || Thread.currentThread().isInterrupted()) {
                return new AwaitCancelled();
            }
            if (backgroundRequested && canBackground(name)) {
                backgroundRequested = false;
                String jobId = moveToBackground(future, toolCallId, name, arguments);
                return new AwaitBackgrounded(jobId);
            }
            try {
                Object value = future.get(100, TimeUnit.MILLISECONDS);
                backgroundRequested = false;
                return new AwaitDone(stringify(value));
            } catch (TimeoutException e) {
                // poll again: cancellation / background requests are checked at the loop head
            } catch (CancellationException e) {
                backgroundRequested = false;
                return new AwaitDone("(Tool call cancelled.)");
            } catch (ExecutionException e) {
                backgroundRequested = false;
                Throwable cause = e.getCause();
                String message = cause == null || cause.getMessage() == null ? "unknown error"
                        : cause.getMessage();
                return new AwaitDone("Error calling " + name + ": " + message);
            } catch (InterruptedException e) {
                Thread.currentThread().interrupt();
                return new AwaitCancelled();
            }
        }
    }

    private boolean canBackground(String name) {
        return session.isBackgroundAllowed(name)
                && session.getBackgroundJobs().canStartMore(
                    LlmSettings.INSTANCE.getMaxBackgroundJobs());
    }

    /** Registers the running call as a background job and parks this loop on it. */
    private String moveToBackground(CompletableFuture<?> future, String toolCallId, String name,
            String arguments) {
        var job = session.getBackgroundJobs().start(this, toolCallId, name, arguments, future);
        pending = new PendingBackground(job.jobId(), toolCallId, name, arguments);
        return job.jobId();
    }

    /**
     * Builds the tool activity of a {@code subagent} call with one indented child per task
     * of every run recorded since {@code seqBefore} (the runs of this call).
     */
    private ToolActivity subagentActivity(String name, String arguments, String outcome,
            long seqBefore) {
        var children = new ArrayList<ToolActivity>();
        for (var run : session.getSubagentLog().after(seqBefore)) {
            for (var task : run.tasks()) {
                children.add(new ToolActivity(run.role(), clip(task.task(), 100),
                    run.mode() + " · " + clip(task.outcome(), 400)));
            }
        }
        return new ToolActivity(name, arguments, outcome, children);
    }

    private static String clip(String s, int max) {
        if (s == null || s.length() <= max) {
            return s;
        }
        return s.substring(0, max) + "…";
    }

    private void stagedTool(String toolCallId, String content) {
        var msg = LlmMessage.tool(toolCallId, content);
        thread.add(msg.toOpenAiMap());
        staged.add(msg);
    }

    /** Appends the staged round to the session's context (called when the round resolves). */
    private void commitRound() {
        if (!staged.isEmpty()) {
            session.getContext().addMessages(staged);
            staged.clear();
        }
    }

    private AgentResult done(String content) {
        return new AgentResult.Done(content, List.copyOf(activities));
    }

    /**
     * The tool definitions advertised in the next round: the always-on standard tools plus the
     * KeY-specific tools loaded via {@code list_tools}, filtered by the skill whitelist.
     */
    private List<Map<String, Object>> currentTools() {
        return ToolSelection.advertisedTools(session, effectiveSkill, requestedKeYSpecificTools);
    }

    /** Whether the named tool is a KeY-specific (Proof/Taclets) tool. */
    private boolean isKeySpecificTool(String name) {
        return session.getMcpClient().getTools().stream()
                .filter(t -> t.function().name().equals(name))
                .anyMatch(t -> t.category().isKeySpecific());
    }

    /**
     * Records the KeY-specific tools requested through {@code list_tools} so they are advertised
     * from the next round on: the {@code category} loads all tools of that category, {@code names}
     * loads exactly the listed tools. Malformed arguments are ignored (the documentation tool
     * itself reports the error to the model).
     */
    private void rememberDiscoveredTools(String arguments) {
        final var requested = new LinkedHashSet<String>();
        var args = AgentTool.parseArgs(arguments);
        var enabled = session.getMcpClient().getTools();
        var category = AgentTool.stringArg(args, "category");
        if (category != null) {
            for (var t : enabled) {
                if (t.category().isKeySpecific()
                        && (t.category().name().equalsIgnoreCase(category.trim())
                                || t.category().label().equalsIgnoreCase(category.trim()))) {
                    requested.add(t.function().name());
                }
            }
        }
        Object names = args.get("names");
        if (names instanceof List<?> list) {
            for (Object item : list) {
                if (item == null) {
                    continue;
                }
                String wanted = String.valueOf(item);
                enabled.stream()
                        .filter(t -> t.category().isKeySpecific()
                                && t.function().name().equals(wanted))
                        .map(t -> t.function().name()).findFirst().ifPresent(requested::add);
            }
        }
        requestedKeYSpecificTools.addAll(requested);
    }

    private void addToolResult(String toolCallId, String content, boolean asActivity) {
        var msg = LlmMessage.tool(toolCallId, content);
        thread.add(msg.toOpenAiMap());
        session.getContext().addMessage(msg);
    }

    /**
     * Parses the {@code question} tool call arguments into the list of questions (OpenCode
     * schema: {@code questions: [{question, header?, options?: [{label, description?}],
     * multiple?}]}). Tolerant: options may be plain strings, a single flat question object is
     * accepted, and unparsable arguments degrade to one question with the raw text.
     */
    private static List<Question> parseQuestions(String arguments) {
        try {
            var parsed = com.google.gson.JsonParser.parseString(arguments);
            if (parsed.isJsonObject()) {
                var obj = parsed.getAsJsonObject();
                var result = new ArrayList<Question>();
                if (obj.has("questions") && obj.get("questions").isJsonArray()) {
                    for (var element : obj.getAsJsonArray("questions")) {
                        var question = questionOf(element);
                        if (question != null) {
                            result.add(question);
                        }
                    }
                } else {
                    var question = questionOf(parsed);
                    if (question != null) {
                        result.add(question);
                    }
                }
                if (!result.isEmpty()) {
                    return List.copyOf(result);
                }
            }
        } catch (Exception ignored) {
            // fall through to the raw-text fallback
        }
        return List.of(new Question(arguments));
    }

    /** Builds a {@link Question} from one (sub-)object of the {@code question} tool arguments. */
    private static @org.jspecify.annotations.Nullable Question questionOf(
            com.google.gson.JsonElement element) {
        if (!element.isJsonObject()) {
            return null;
        }
        var obj = element.getAsJsonObject();
        String text = stringField(obj, "question");
        if (text == null) {
            return null;
        }
        var header = stringField(obj, "header");
        var multiple = obj.has("multiple") && obj.get("multiple").isJsonPrimitive()
                && obj.get("multiple").getAsBoolean();
        var options = new ArrayList<Question.Option>();
        if (obj.has("options") && obj.get("options").isJsonArray()) {
            for (var option : obj.getAsJsonArray("options")) {
                if (option.isJsonPrimitive()) {
                    options.add(new Question.Option(option.getAsString(), null));
                } else if (option.isJsonObject()) {
                    var o = option.getAsJsonObject();
                    var label = stringField(o, "label");
                    if (label != null) {
                        options.add(new Question.Option(label, stringField(o, "description")));
                    }
                }
            }
        }
        return new Question(header, text, List.copyOf(options), multiple);
    }

    /** A string field of a JSON object, or {@code null} if absent or not a string. */
    private static @org.jspecify.annotations.Nullable String stringField(
            com.google.gson.JsonObject obj, String field) {
        return obj.has(field) && obj.get(field).isJsonPrimitive()
                ? obj.get(field).getAsString()
                : null;
    }

    /** The {@code id} parameter of a {@code skill} tool call, or {@code null}. */
    private static @Nullable String parseSkillId(String arguments) {
        try {
            var parsed = new GsonBuilder().create().fromJson(arguments, Map.class);
            if (parsed != null) {
                Object id = parsed.get("id");
                return id == null ? null : String.valueOf(id);
            }
        } catch (Exception e) {
            // fall through
        }
        return null;
    }

    static Map<?, ?> extractMessage(Map<String, Object> response) throws Exception {
        var choices = asList(response.get("choices"));
        if (choices == null || choices.isEmpty()) {
            throw new RuntimeException("The API response contains no choices.");
        }
        Object first = choices.get(0);
        if (!(first instanceof Map<?, ?> choice)) {
            throw new RuntimeException("Malformed choice in API response.");
        }
        Object message = choice.get("message");
        if (!(message instanceof Map<?, ?> m)) {
            throw new RuntimeException("Malformed message in API response.");
        }
        return m;
    }

    /** The maximum character count of a stringified tool result sent to the model. */
    static final int MAX_RESULT_CHARS = 200_000;

    public static String stringify(Object result) {
        if (result == null) {
            return "(no result)";
        }
        String text;
        if (result instanceof String s) {
            text = s;
        } else {
            try {
                text = new GsonBuilder().create().toJson(result);
            } catch (Exception e) {
                text = String.valueOf(result);
            }
        }
        if (text.length() > MAX_RESULT_CHARS) {
            return text.substring(0, MAX_RESULT_CHARS) + "\n... [result truncated at "
                + MAX_RESULT_CHARS + " characters]";
        }
        return text;
    }

    /** Extracts the text of an OpenAI message content, which may be a string or a parts array. */
    private static String contentText(@Nullable Object content) {
        if (content == null) {
            return "";
        }
        if (content instanceof List<?> parts) {
            var sb = new StringBuilder();
            for (var part : parts) {
                if (part instanceof Map<?, ?> map && map.get("text") != null) {
                    sb.append(map.get("text"));
                } else if (part instanceof String s) {
                    sb.append(s);
                }
            }
            return sb.toString();
        }
        return String.valueOf(content);
    }

    @SuppressWarnings("unchecked")
    static List<Map<String, Object>> casts(List<?> toolCalls) {
        List<Map<String, Object>> result = new ArrayList<>();
        for (Object o : toolCalls) {
            if (o instanceof Map<?, ?> m) {
                result.add((Map<String, Object>) m);
            }
        }
        return result;
    }

    @SuppressWarnings("unchecked")
    static List<?> asList(Object o) {
        return o instanceof List<?> l ? l : null;
    }
}
