/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package org.key_project.key.llm;

import java.util.ArrayList;
import java.util.List;
import java.util.Set;
import java.util.TreeSet;

import de.uka.ilkd.key.settings.AbstractPropertiesSettings;

import org.jspecify.annotations.Nullable;

/**
 * Proof-independent settings of the KeY LLM integration. All values are backed by
 * {@link AbstractPropertiesSettings.PropertyEntry} instances and are therefore persisted in the
 * {@code [llm]} section of the personal key settings.
 *
 * @author Alexander Weigl
 */
public class LlmSettings extends AbstractPropertiesSettings {

    /** Default blocklist injected into {@code shellBlockedPatterns} on first use. */
    public static final List<String> DEFAULT_SHELL_BLOCKED_PATTERNS = List.of(
        "\\brm\\s+(-\\w+\\s+)*(--recursive\\b|-\\w*r\\w*\\b)", "\\bmkfs(\\.[a-zA-Z0-9]+)?\\b",
        "\\bdd\\b[^\\n]*\\bof=/dev/",
        "\\bshutdown\\b", "\\breboot\\b", "\\bhalt\\b", "\\bpoweroff\\b", "\\bsudo\\b",
        "\\bdoas\\b",
        "\\bsu\\s+-", "\\bpkexec\\b",
        "(curl|wget).*(\\|\\s*(sh|bash|zsh)|&&\\s*(sh|bash|zsh)\\b)",
        "\\b(sh|bash|zsh)\\s+<\\(\\s*(curl|wget)\\b",
        "\\b:(\\s|{)+\\(\\)",
        "\\bchmod\\s+-R\\s+\\S*\\s+(/|/etc|/usr|/boot)");

    /** The default HTML search endpoint of the {@code websearch} tool (DuckDuckGo Lite). */
    public static final String DEFAULT_WEB_SEARCH_ENDPOINT =
        "https://lite.duckduckgo.com/lite/";

    public static final LlmSettings INSTANCE = new LlmSettings();
    private static final String CATEGORY = "llm";

    private final PropertyEntry<String> authToken = createStringProperty("authToken", "");
    private final PropertyEntry<String> apiEndpoint =
        createStringProperty("apiEndpoint", "https://ki-toolbox.scc.kit.edu");
    private final PropertyEntry<String> defaultModel =
        createStringProperty("defaultModel", KeYAgentPrompts.DEFAULT_MODEL);
    private final PropertyEntry<List<String>> availableModels =
        createStringListProperty("availableModels", KeYAgentPrompts.DEFAULT_AVAILABLE_MODELS);

    // --- agent behavior ---
    private final PropertyEntry<String> systemPrompt =
        createStringProperty("systemPrompt", KeYAgentPrompts.SYSTEM_PROMPT);
    private final PropertyEntry<Integer> maxToolRounds = createIntegerProperty("maxToolRounds", 8);
    private final PropertyEntry<Boolean> allowAgentQuestions =
        createBooleanProperty("allowAgentQuestions", true);
    private final PropertyEntry<Boolean> sendTemperature =
        createBooleanProperty("sendTemperature", false);
    private final PropertyEntry<Double> temperature = createDoubleProperty("temperature", 0.2);
    private final PropertyEntry<Boolean> sendMaxOutputTokens =
        createBooleanProperty("sendMaxOutputTokens", false);
    private final PropertyEntry<Integer> maxOutputTokens =
        createIntegerProperty("maxOutputTokens", 4096);
    private final PropertyEntry<Boolean> agentCanUseSkills =
        createBooleanProperty("agentCanUseSkills", false);
    /** Whether the agent may consult a fresh LLM instance ({@code ask_llm}). */
    private final PropertyEntry<Boolean> askLlmEnabled =
        createBooleanProperty("askLlmEnabled", true);

    // --- sub-agents ---
    private final PropertyEntry<Boolean> subagentsEnabled =
        createBooleanProperty("subagentsEnabled", false);
    private final PropertyEntry<Integer> maxSubagentTurns =
        createIntegerProperty("maxSubagentTurns", 8);
    private final PropertyEntry<Integer> maxSubagentDepth =
        createIntegerProperty("maxSubagentDepth", 2);
    private final PropertyEntry<Integer> maxParallelSubagents =
        createIntegerProperty("maxParallelSubagents", 4);

    // --- context & history ---
    private final PropertyEntry<Boolean> attachProofContext =
        createBooleanProperty("attachProofContext", false);
    private final PropertyEntry<Integer> proofContextMaxSequents =
        createIntegerProperty("proofContextMaxSequents", 3);
    private final PropertyEntry<Integer> proofContextMaxChars =
        createIntegerProperty("proofContextMaxChars", 8000);
    private final PropertyEntry<Integer> maxHistoryMessages =
        createIntegerProperty("maxHistoryMessages", 30);
    private final PropertyEntry<Integer> maxHistoryChars =
        createIntegerProperty("maxHistoryChars", 32000);

    // --- files ---
    private final PropertyEntry<Integer> maxFileAttachments =
        createIntegerProperty("maxFileAttachments", 10);
    private final PropertyEntry<Integer> maxFileSizeKB = createIntegerProperty("maxFileSizeKB", 64);
    private final PropertyEntry<Integer> maxFileContentChars =
        createIntegerProperty("maxFileContentChars", 8000);
    private final PropertyEntry<Integer> maxModelListingEntries =
        createIntegerProperty("maxModelListingEntries", 1000);

    // --- tools & security ---
    private final PropertyEntry<Boolean> shellEnabled = createBooleanProperty("shellEnabled", true);
    private final PropertyEntry<Integer> shellTimeoutSeconds =
        createIntegerProperty("shellTimeoutSeconds", 30);
    private final PropertyEntry<Integer> shellMaxOutputChars =
        createIntegerProperty("shellMaxOutputChars", 65536);
    private final PropertyEntry<List<String>> shellBlockedPatterns =
        createStringListProperty("shellBlockedPatterns",
            String.join(",", DEFAULT_SHELL_BLOCKED_PATTERNS));
    /**
     * Whether the {@code execute} snippet runs without the safety gate (full JVM and classpath
     * access). There is no true confinement either way; the gate only rejects the obvious escape
     * hatches (process spawning, exiting the JVM, reflection) and steers snippets to the
     * {@code tools} facade.
     */
    private final PropertyEntry<Boolean> unrestrictedExecute =
        createBooleanProperty("unrestrictedExecute", false);
    private final PropertyEntry<Integer> executeTimeoutSeconds =
        createIntegerProperty("executeTimeoutSeconds", 60);
    private final PropertyEntry<Integer> executeMaxOutputChars =
        createIntegerProperty("executeMaxOutputChars", 65536);
    /** The HTML search endpoint the {@code websearch} tool queries (no API key needed). */
    private final PropertyEntry<String> webSearchEndpoint =
        createStringProperty("webSearchEndpoint", DEFAULT_WEB_SEARCH_ENDPOINT);
    private final PropertyEntry<Set<String>> toolsDisabled =
        createStringSetProperty("toolsDisabled", new TreeSet<>());
    private final PropertyEntry<Set<String>> allowedToolsWithApproval =
        createStringSetProperty("allowedToolsWithApproval", new TreeSet<>());
    private final PropertyEntry<Set<String>> allowedToolsWithoutApproval =
        createStringSetProperty("allowedToolsWithoutApproval", new TreeSet<>());
    private final PropertyEntry<Set<String>> backgroundToolsEnabled =
        createStringSetProperty("backgroundToolsEnabled", new TreeSet<>());
    private final PropertyEntry<Set<String>> backgroundToolsDisabled =
        createStringSetProperty("backgroundToolsDisabled", new TreeSet<>());
    private final PropertyEntry<Integer> maxBackgroundJobs =
        createIntegerProperty("maxBackgroundJobs", 4);

    // --- prompt & skill libraries ---
    /**
     * Search path of the prompt library: the directories (in order) whose {@code <name>.md} files
     * hold the user-defined prompts. Empty means the default directory
     * {@code <key-config-dir>/llm/prompts}. Entries may use {@code ~} (home directory),
     * {@code $(pwd)} or relative paths (working directory).
     */
    private final PropertyEntry<List<String>> promptLibraryPaths =
        createStringListProperty("promptLibraryPaths", "");
    /** Search path of the skill library (see {@link #promptLibraryPaths}). */
    private final PropertyEntry<List<String>> skillLibraryPaths =
        createStringListProperty("skillLibraryPaths", "");

    // --- mcp server ---
    /** Whether the KeY MCP server (SSE) is currently enabled. */
    private final PropertyEntry<Boolean> mcpServerEnabled =
        createBooleanProperty("mcpServerEnabled", false);
    /** The host interface the KeY MCP server binds to (default: loopback only). */
    private final PropertyEntry<String> mcpServerHost =
        createStringProperty("mcpServerHost", "127.0.0.1");
    /** The port the KeY MCP server binds to; {@code 0} picks a free ephemeral port. */
    private final PropertyEntry<Integer> mcpServerPort = createIntegerProperty("mcpServerPort", 0);
    /**
     * Optional static bearer token required by the KeY MCP server ({@code Authorization: Bearer
     * <token>}); empty means no authentication.
     */
    private final PropertyEntry<String> mcpServerToken = createStringProperty("mcpServerToken", "");
    /** Tools the user explicitly exports to the MCP server (overrides the default rule). */
    private final PropertyEntry<Set<String>> mcpExportedTools =
        createStringSetProperty("mcpExportedTools", new TreeSet<>());
    /** Tools the user explicitly keeps out of the MCP server (overrides the default rule). */
    private final PropertyEntry<Set<String>> mcpNotExportedTools =
        createStringSetProperty("mcpNotExportedTools", new TreeSet<>());

    // --- ui ---
    private final PropertyEntry<Boolean> autoScrollOutput =
        createBooleanProperty("autoScrollOutput", true);
    private final PropertyEntry<Boolean> showToolActivity =
        createBooleanProperty("showToolActivity", true);

    public LlmSettings() {
        super(CATEGORY);
    }

    /** Copy constructor; copies all persisted values from {@code other}. */
    public LlmSettings(LlmSettings other) {
        this();
        applyFrom(other);
    }

    /**
     * Copies every persisted LLM setting from {@code other} into this instance. The settings
     * dialog applies its working copy with this method, so no field can be forgotten.
     */
    public void applyFrom(LlmSettings other) {
        setApiEndpoint(other.getApiEndpoint());
        setAuthToken(other.getAuthToken());
        setDefaultModel(other.getDefaultModel());
        setAvailableModels(new ArrayList<>(other.getAvailableModels()));
        setSystemPrompt(other.getSystemPrompt());
        setMaxToolRounds(other.getMaxToolRounds());
        setAllowAgentQuestions(other.getAllowAgentQuestions());
        setSendTemperature(other.getSendTemperature());
        setTemperature(other.getTemperature());
        setSendMaxOutputTokens(other.getSendMaxOutputTokens());
        setMaxOutputTokens(other.getMaxOutputTokens());
        setAgentCanUseSkills(other.getAgentCanUseSkills());
        setAskLlmEnabled(other.getAskLlmEnabled());
        setSubagentsEnabled(other.getSubagentsEnabled());
        setMaxSubagentTurns(other.getMaxSubagentTurns());
        setMaxSubagentDepth(other.getMaxSubagentDepth());
        setMaxParallelSubagents(other.getMaxParallelSubagents());
        setAttachProofContext(other.getAttachProofContext());
        setProofContextMaxSequents(other.getProofContextMaxSequents());
        setProofContextMaxChars(other.getProofContextMaxChars());
        setMaxHistoryMessages(other.getMaxHistoryMessages());
        setMaxHistoryChars(other.getMaxHistoryChars());
        setMaxFileAttachments(other.getMaxFileAttachments());
        setMaxFileSizeKB(other.getMaxFileSizeKB());
        setMaxFileContentChars(other.getMaxFileContentChars());
        setMaxModelListingEntries(other.getMaxModelListingEntries());
        setShellEnabled(other.getShellEnabled());
        setShellTimeoutSeconds(other.getShellTimeoutSeconds());
        setShellMaxOutputChars(other.getShellMaxOutputChars());
        setShellBlockedPatterns(new ArrayList<>(other.getShellBlockedPatterns()));
        setUnrestrictedExecute(other.getUnrestrictedExecute());
        setExecuteTimeoutSeconds(other.getExecuteTimeoutSeconds());
        setExecuteMaxOutputChars(other.getExecuteMaxOutputChars());
        setWebSearchEndpoint(other.getWebSearchEndpoint());
        setToolsDisabled(new TreeSet<>(other.getToolsDisabled()));
        setAllowedToolsWithApproval(new TreeSet<>(other.getAllowedToolsWithApproval()));
        setAllowedToolsWithoutApproval(new TreeSet<>(other.getAllowedToolsWithoutApproval()));
        setBackgroundToolsEnabled(new TreeSet<>(other.getBackgroundToolsEnabled()));
        setBackgroundToolsDisabled(new TreeSet<>(other.getBackgroundToolsDisabled()));
        setMaxBackgroundJobs(other.getMaxBackgroundJobs());
        setPromptLibraryPaths(new ArrayList<>(other.getPromptLibraryPaths()));
        setSkillLibraryPaths(new ArrayList<>(other.getSkillLibraryPaths()));
        setMcpServerEnabled(other.getMcpServerEnabled());
        setMcpServerHost(other.getMcpServerHost());
        setMcpServerPort(other.getMcpServerPort());
        setMcpServerToken(other.getMcpServerToken());
        setMcpExportedTools(new TreeSet<>(other.getMcpExportedTools()));
        setMcpNotExportedTools(new TreeSet<>(other.getMcpNotExportedTools()));
        setAutoScrollOutput(other.getAutoScrollOutput());
        setShowToolActivity(other.getShowToolActivity());
    }

    /**
     * Copies only the tool-related sets (permissions, backgrounding, MCP export overrides) from
     * {@code other}. Used by the "Tools" settings panel, which owns these sets but none of the
     * other settings.
     */
    public void applyToolSettingsFrom(LlmSettings other) {
        setToolsDisabled(new TreeSet<>(other.getToolsDisabled()));
        setAllowedToolsWithApproval(new TreeSet<>(other.getAllowedToolsWithApproval()));
        setAllowedToolsWithoutApproval(new TreeSet<>(other.getAllowedToolsWithoutApproval()));
        setBackgroundToolsEnabled(new TreeSet<>(other.getBackgroundToolsEnabled()));
        setBackgroundToolsDisabled(new TreeSet<>(other.getBackgroundToolsDisabled()));
        setMcpExportedTools(new TreeSet<>(other.getMcpExportedTools()));
        setMcpNotExportedTools(new TreeSet<>(other.getMcpNotExportedTools()));
    }

    // --- plain accessors ---

    public String getApiEndpoint() {
        return apiEndpoint.get();
    }

    public void setApiEndpoint(String apiEndpoint) {
        this.apiEndpoint.set(apiEndpoint);
    }

    public String getAuthToken() {
        return authToken.get();
    }

    public void setAuthToken(String authToken) {
        this.authToken.set(authToken);
    }

    public List<String> getAvailableModels() {
        return availableModels.get();
    }

    public void setAvailableModels(List<String> availableModels) {
        this.availableModels.set(availableModels);
    }

    public String getDefaultModel() {
        return defaultModel.get();
    }

    public void setDefaultModel(String defaultModel) {
        this.defaultModel.set(defaultModel);
    }

    // --- agent behavior ---

    public String getSystemPrompt() {
        return systemPrompt.get();
    }

    public void setSystemPrompt(String systemPrompt) {
        this.systemPrompt.set(systemPrompt);
    }

    public int getMaxToolRounds() {
        return maxToolRounds.get();
    }

    public void setMaxToolRounds(int maxToolRounds) {
        this.maxToolRounds.set(maxToolRounds);
    }

    public boolean getAllowAgentQuestions() {
        return allowAgentQuestions.get();
    }

    public void setAllowAgentQuestions(boolean allow) {
        this.allowAgentQuestions.set(allow);
    }

    public boolean getSendTemperature() {
        return sendTemperature.get();
    }

    public void setSendTemperature(boolean send) {
        this.sendTemperature.set(send);
    }

    public double getTemperature() {
        return temperature.get();
    }

    public void setTemperature(double temperature) {
        this.temperature.set(temperature);
    }

    public boolean getSendMaxOutputTokens() {
        return sendMaxOutputTokens.get();
    }

    public void setSendMaxOutputTokens(boolean send) {
        this.sendMaxOutputTokens.set(send);
    }

    public int getMaxOutputTokens() {
        return maxOutputTokens.get();
    }

    public void setMaxOutputTokens(int max) {
        this.maxOutputTokens.set(max);
    }

    public boolean getAgentCanUseSkills() {
        return agentCanUseSkills.get();
    }

    public void setAgentCanUseSkills(boolean v) {
        this.agentCanUseSkills.set(v);
    }

    /** Whether the agent may consult a fresh LLM instance via {@code ask_llm}. */
    public boolean getAskLlmEnabled() {
        return askLlmEnabled.get();
    }

    public void setAskLlmEnabled(boolean enabled) {
        this.askLlmEnabled.set(enabled);
    }

    /** Whether the agent may delegate tasks to sub-agents ({@code subagent}). */
    public boolean getSubagentsEnabled() {
        return subagentsEnabled.get();
    }

    public void setSubagentsEnabled(boolean enabled) {
        this.subagentsEnabled.set(enabled);
    }

    /** Global cap on tool-call rounds of a sub-agent (used when the role has no own budget). */
    public int getMaxSubagentTurns() {
        return maxSubagentTurns.get();
    }

    public void setMaxSubagentTurns(int turns) {
        this.maxSubagentTurns.set(turns);
    }

    /** Maximum nesting depth of sub-agent delegations (1 = children may not spawn children). */
    public int getMaxSubagentDepth() {
        return maxSubagentDepth.get();
    }

    public void setMaxSubagentDepth(int depth) {
        this.maxSubagentDepth.set(depth);
    }

    /**
     * Maximum number of sub-agents that run concurrently in one parallel {@code subagent}
     * call (the pool size; additional tasks queue and run as workers finish).
     */
    public int getMaxParallelSubagents() {
        return maxParallelSubagents.get();
    }

    public void setMaxParallelSubagents(int n) {
        this.maxParallelSubagents.set(n);
    }

    // --- context & history ---

    public boolean getAttachProofContext() {
        return attachProofContext.get();
    }

    public void setAttachProofContext(boolean v) {
        this.attachProofContext.set(v);
    }

    public int getProofContextMaxSequents() {
        return proofContextMaxSequents.get();
    }

    public void setProofContextMaxSequents(int v) {
        this.proofContextMaxSequents.set(v);
    }

    public int getProofContextMaxChars() {
        return proofContextMaxChars.get();
    }

    public void setProofContextMaxChars(int v) {
        this.proofContextMaxChars.set(v);
    }

    public int getMaxHistoryMessages() {
        return maxHistoryMessages.get();
    }

    public void setMaxHistoryMessages(int v) {
        this.maxHistoryMessages.set(v);
    }

    public int getMaxHistoryChars() {
        return maxHistoryChars.get();
    }

    public void setMaxHistoryChars(int v) {
        this.maxHistoryChars.set(v);
    }

    // --- files ---

    public int getMaxFileAttachments() {
        return maxFileAttachments.get();
    }

    public void setMaxFileAttachments(int v) {
        this.maxFileAttachments.set(v);
    }

    public int getMaxFileSizeKB() {
        return maxFileSizeKB.get();
    }

    public void setMaxFileSizeKB(int v) {
        this.maxFileSizeKB.set(v);
    }

    public int getMaxFileContentChars() {
        return maxFileContentChars.get();
    }

    public void setMaxFileContentChars(int v) {
        this.maxFileContentChars.set(v);
    }

    public int getMaxModelListingEntries() {
        return maxModelListingEntries.get();
    }

    public void setMaxModelListingEntries(int v) {
        this.maxModelListingEntries.set(v);
    }

    // --- tools & security ---

    public boolean getShellEnabled() {
        return shellEnabled.get();
    }

    public void setShellEnabled(boolean v) {
        this.shellEnabled.set(v);
    }

    public int getShellTimeoutSeconds() {
        return shellTimeoutSeconds.get();
    }

    public void setShellTimeoutSeconds(int v) {
        this.shellTimeoutSeconds.set(v);
    }

    public int getShellMaxOutputChars() {
        return shellMaxOutputChars.get();
    }

    public void setShellMaxOutputChars(int v) {
        this.shellMaxOutputChars.set(v);
    }

    public List<String> getShellBlockedPatterns() {
        return shellBlockedPatterns.get();
    }

    public void setShellBlockedPatterns(List<String> v) {
        this.shellBlockedPatterns.set(v);
    }

    /** Whether the {@code execute} snippet runs without the safety gate (full JVM access). */
    public boolean getUnrestrictedExecute() {
        return unrestrictedExecute.get();
    }

    public void setUnrestrictedExecute(boolean v) {
        this.unrestrictedExecute.set(v);
    }

    /** The timeout of an {@code execute} call in seconds. */
    public int getExecuteTimeoutSeconds() {
        return executeTimeoutSeconds.get();
    }

    public void setExecuteTimeoutSeconds(int v) {
        this.executeTimeoutSeconds.set(v);
    }

    /** The maximum number of characters returned by an {@code execute} call. */
    public int getExecuteMaxOutputChars() {
        return executeMaxOutputChars.get();
    }

    public void setExecuteMaxOutputChars(int v) {
        this.executeMaxOutputChars.set(v);
    }

    /** The HTML search endpoint the {@code websearch} tool queries. */
    public String getWebSearchEndpoint() {
        return webSearchEndpoint.get();
    }

    public void setWebSearchEndpoint(String v) {
        this.webSearchEndpoint.set(v);
    }

    public Set<String> getToolsDisabled() {
        return toolsDisabled.get();
    }

    public void setToolsDisabled(Set<String> v) {
        this.toolsDisabled.set(v);
    }

    public Set<String> getAllowedToolsWithApproval() {
        return allowedToolsWithApproval.get();
    }

    public void setAllowedToolsWithApproval(Set<String> val) {
        this.allowedToolsWithApproval.set(val);
    }

    public Set<String> getAllowedToolsWithoutApproval() {
        return allowedToolsWithoutApproval.get();
    }

    public void setAllowedToolsWithoutApproval(Set<String> val) {
        this.allowedToolsWithoutApproval.set(val);
    }

    /**
     * Tools that may run in the background although their metadata default says otherwise
     * (user override, see {@link #isBackgroundAllowed(String, boolean)}).
     */
    public Set<String> getBackgroundToolsEnabled() {
        return backgroundToolsEnabled.get();
    }

    public void setBackgroundToolsEnabled(Set<String> val) {
        this.backgroundToolsEnabled.set(val);
    }

    /**
     * Tools that must not run in the background although their metadata default allows it
     * (user override, see {@link #isBackgroundAllowed(String, boolean)}).
     */
    public Set<String> getBackgroundToolsDisabled() {
        return backgroundToolsDisabled.get();
    }

    public void setBackgroundToolsDisabled(Set<String> val) {
        this.backgroundToolsDisabled.set(val);
    }

    /** Maximum number of concurrently backgrounded tool calls (background jobs). */
    public int getMaxBackgroundJobs() {
        return maxBackgroundJobs.get();
    }

    public void setMaxBackgroundJobs(int n) {
        this.maxBackgroundJobs.set(Math.max(1, n));
    }

    /**
     * Effective background permission of a tool: the per-tool user overrides win, otherwise the
     * tool's metadata default applies.
     *
     * @param toolName the tool name
     * @param metadataDefault the tool's {@code backgroundable} metadata value
     */
    public boolean isBackgroundAllowed(String toolName, boolean metadataDefault) {
        if (backgroundToolsDisabled.get().contains(toolName)) {
            return false;
        }
        if (backgroundToolsEnabled.get().contains(toolName)) {
            return true;
        }
        return metadataDefault;
    }

    // --- prompt & skill libraries ---

    /**
     * Blank entries of a search path: {@link #parseStringList} yields {@code [""]} for an empty
     * default value, and stale settings files may carry such entries; they would show up as an
     * invisible blank row in the search-path list and hide the default-directory pseudo-entry.
     */
    private static List<String> withoutBlanks(@Nullable List<String> dirs) {
        return dirs == null ? List.of()
                : dirs.stream().filter(d -> d != null && !d.isBlank()).toList();
    }

    /** The raw (unexpanded) directories of the prompt library search path; empty = default. */
    public List<String> getPromptLibraryPaths() {
        return withoutBlanks(promptLibraryPaths.get());
    }

    public void setPromptLibraryPaths(List<String> v) {
        promptLibraryPaths.set(withoutBlanks(v));
    }

    /** The raw (unexpanded) directories of the skill library search path; empty = default. */
    public List<String> getSkillLibraryPaths() {
        return withoutBlanks(skillLibraryPaths.get());
    }

    public void setSkillLibraryPaths(List<String> v) {
        skillLibraryPaths.set(withoutBlanks(v));
    }

    // --- mcp server ---

    public boolean getMcpServerEnabled() {
        return mcpServerEnabled.get();
    }

    public void setMcpServerEnabled(boolean v) {
        this.mcpServerEnabled.set(v);
    }

    public String getMcpServerHost() {
        return mcpServerHost.get();
    }

    public void setMcpServerHost(String v) {
        this.mcpServerHost.set(v);
    }

    public int getMcpServerPort() {
        return mcpServerPort.get();
    }

    public void setMcpServerPort(int v) {
        this.mcpServerPort.set(v);
    }

    public String getMcpServerToken() {
        return mcpServerToken.get();
    }

    public void setMcpServerToken(String v) {
        this.mcpServerToken.set(v);
    }

    /**
     * Tools explicitly exported to the MCP server (user override, see {@link #isExportedToMCP}).
     */
    public Set<String> getMcpExportedTools() {
        return mcpExportedTools.get();
    }

    public void setMcpExportedTools(Set<String> v) {
        this.mcpExportedTools.set(v);
    }

    /**
     * Tools explicitly kept out of the MCP server (user override, see {@link #isExportedToMCP}).
     */
    public Set<String> getMcpNotExportedTools() {
        return mcpNotExportedTools.get();
    }

    public void setMcpNotExportedTools(Set<String> v) {
        this.mcpNotExportedTools.set(v);
    }

    /**
     * Effective MCP-server export permission of a tool: the per-tool user overrides win, otherwise
     * the tool's metadata default applies.
     *
     * @param toolName the tool name
     * @param metadataDefault whether the tool is exported to the MCP server by default
     */
    public boolean isExportedToMCP(String toolName, boolean metadataDefault) {
        if (getToolsDisabled().contains(toolName)) {
            return false; // a disabled tool is never exported, not even via an explicit override
        }
        if (mcpNotExportedTools.get().contains(toolName)) {
            return false;
        }
        if (mcpExportedTools.get().contains(toolName)) {
            return true;
        }
        return metadataDefault;
    }

    /**
     * The default MCP-server export decision of a tool without any per-tool export override: it is
     * exported when its metadata marks it as auto-approved and the approval settings do not
     * currently ask for a confirmation. Mirrors the effective approval rule used by the agent's
     * client, so the settings UI and the MCP server always agree.
     *
     * @param toolName the tool name
     * @param metadataAutoApproved whether the tool's metadata marks it as auto-approved
     */
    public boolean isExportedToMCPByDefault(String toolName, boolean metadataAutoApproved) {
        if (getToolsDisabled().contains(toolName)) {
            return false;
        }
        if (getAllowedToolsWithApproval().contains(toolName)) {
            return false;
        }
        if (getAllowedToolsWithoutApproval().contains(toolName)) {
            return true;
        }
        return metadataAutoApproved;
    }

    // --- ui ---

    public boolean getAutoScrollOutput() {
        return autoScrollOutput.get();
    }

    public void setAutoScrollOutput(boolean v) {
        this.autoScrollOutput.set(v);
    }

    public boolean getShowToolActivity() {
        return showToolActivity.get();
    }

    public void setShowToolActivity(boolean v) {
        this.showToolActivity.set(v);
    }

    /** Merges the user-defined blocklist with the built-in defaults. */
    public List<String> getEffectiveShellBlockedPatterns() {
        var all = new ArrayList<>(DEFAULT_SHELL_BLOCKED_PATTERNS);
        for (String p : getShellBlockedPatterns()) {
            if (p != null && !p.isBlank() && !all.contains(p)) {
                all.add(p);
            }
        }
        return all;
    }

    /**
     * Returns the convenience accessor with the given key, or {@code null}.
     *
     * @param key one of the Turkish-style settings keys (unused placeholder for future use)
     */
    public @Nullable Object settingsBucket(String key) {
        return null;
    }
}
