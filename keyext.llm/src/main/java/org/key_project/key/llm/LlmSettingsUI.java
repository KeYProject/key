/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package org.key_project.key.llm;

import java.awt.FlowLayout;
import java.awt.Font;
import java.awt.event.ActionEvent;
import java.awt.event.ComponentAdapter;
import java.awt.event.ComponentEvent;
import java.io.IOException;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.concurrent.ExecutionException;
import java.util.function.IntConsumer;
import java.util.function.IntSupplier;
import javax.swing.*;
import javax.swing.event.DocumentEvent;
import javax.swing.event.DocumentListener;

import de.uka.ilkd.key.gui.actions.KeyAction;
import de.uka.ilkd.key.gui.settings.SettingsPanel;

import net.miginfocom.layout.CC;
import org.apache.hc.client5.http.HttpResponseException;

/**
 * Settings UI of the KeY LLM integration: connection, agent behavior, prompt/context budgets,
 * file handling and shell security. The tool approval table and the prompt/skill libraries live
 * in their own panels ("Tools", "Prompts", "Skills") below "LLM Settings" in the settings tree.
 *
 * @author Alexander Weigl
 */
public class LlmSettingsUI extends SettingsPanel {
    private final LlmSettings model;
    private final JTextField txtApiBaseUrl;
    private final JTextField txtAuthToken;
    private final JComboBox<String> cboDefaultModel;
    private final JList<String> selAvailableModels;
    private final JButton btnFetchModels;

    public LlmSettingsUI(LlmSettings settings) {
        model = new LlmSettings(settings);

        setHeaderText("LLM Settings");
        setSubHeaderText("Connection, agent behavior, budgets, file handling, shell security"
            + " and chat appearance.");

        addSeparator("Connection");
        txtApiBaseUrl = addTextField("API Base URL", model.getApiEndpoint(), "",
            model::setApiEndpoint);
        addUrlPreview(txtApiBaseUrl);
        txtAuthToken = addTextField("Auth Token", model.getAuthToken(), "", model::setAuthToken);
        cboDefaultModel = addComboBox("Default model", "Select the default model", 0,
            model::setDefaultModel, model.getAvailableModels().toArray(new String[0]));

        model.addPropertyChangeListener("availableModels", evt -> {
            var seq = model.getAvailableModels().toArray(new String[0]);
            var cboModel = new DefaultComboBoxModel<>(seq);
            cboModel.setSelectedItem(cboDefaultModel.getSelectedItem());
            cboDefaultModel.setModel(cboModel);
        });

        selAvailableModels = addListBox("Available Models", "", model::setAvailableModels,
            model.getAvailableModels(), s -> s);

        btnFetchModels = new JButton(new FetchModelsAction());
        addTitledComponent("Model list", btnFetchModels,
            "Fetches the available models from the API base URL.");

        addSeparator("Agent behavior");
        addSystemPromptField();
        addCheckBox("Allow the agent to ask questions", "The agent may ask you a question "
            + "(question). Questioning pauses the turn until you answer.",
            model.getAllowAgentQuestions(), model::setAllowAgentQuestions);
        addCheckBox("Agent may use skills", "Give the agent a skill tool (default off).",
            model.getAgentCanUseSkills(), model::setAgentCanUseSkills);
        addCheckBox("Agent may consult the LLM (ask_llm)",
            "Give the agent an ask_llm tool: a fresh model context (clean, without conversation"
                + " history) to reflect on its own reasoning; the reply is delivered back to the"
                + " agent (default on).",
            model.getAskLlmEnabled(), model::setAskLlmEnabled);
        addCheckBox("Allow sub-agents (subagent)",
            "Give the agent a subagent tool that delegates bounded, role-whitelisted tool loops"
                + " to child agents (default off).",
            model.getSubagentsEnabled(), model::setSubagentsEnabled);
        addIntField("Max tool rounds",
            "Maximum number of tool-calling rounds in one agent turn.", model::getMaxToolRounds,
            model::setMaxToolRounds);
        // Send temperature: checkbox and value share one row, the value is only editable while the
        // checkbox is on.
        var cbSendTemperature =
            createCheckBox("Send temperature", model.getSendTemperature(),
                model::setSendTemperature);
        var spTemperature =
            new JSpinner(new SpinnerNumberModel(model.getTemperature(), 0.0, 2.0, 0.05));
        spTemperature.setEnabled(model.getSendTemperature());
        spTemperature.addChangeListener(
            e -> model.setTemperature(((Number) spTemperature.getValue()).doubleValue()));
        cbSendTemperature
                .addItemListener(e -> spTemperature.setEnabled(cbSendTemperature.isSelected()));
        var temperatureRow = new JPanel(new FlowLayout(FlowLayout.LEFT, 4, 0));
        temperatureRow.add(cbSendTemperature);
        temperatureRow.add(spTemperature);
        addRowWithHelp("Include a temperature value in requests.",
            new JLabel(), temperatureRow);
        addCheckBox("Send max output tokens", "Cap the number of generated tokens per response.",
            model.getSendMaxOutputTokens(), model::setSendMaxOutputTokens);
        addIntField("Max output tokens", "", model::getMaxOutputTokens, model::setMaxOutputTokens);

        addSeparator("Context and history");
        addCheckBox("Attach proof context by default",
            "Whether a block describing the current proof state is attached to every prompt.",
            model.getAttachProofContext(), model::setAttachProofContext);
        addIntField("Max proof-context sequents", "", model::getProofContextMaxSequents,
            model::setProofContextMaxSequents);
        addIntField("Max proof-context chars", "", model::getProofContextMaxChars,
            model::setProofContextMaxChars);
        addIntField("Max history messages", "", model::getMaxHistoryMessages,
            model::setMaxHistoryMessages);
        addIntField("Max history chars", "", model::getMaxHistoryChars, model::setMaxHistoryChars);

        addSeparator("Files");
        addIntField("Max attached files", "", model::getMaxFileAttachments,
            model::setMaxFileAttachments);
        addIntField("Max file size (KB)", "", model::getMaxFileSizeKB, model::setMaxFileSizeKB);
        addIntField("Max file content chars", "", model::getMaxFileContentChars,
            model::setMaxFileContentChars);
        addIntField("Max model listing entries", "", model::getMaxModelListingEntries,
            model::setMaxModelListingEntries);

        addSeparator("Shell commands");
        addCheckBox("Enable shell commands (shell)",
            "Whether the agent may run shell commands at all (approval is still required).",
            model.getShellEnabled(), model::setShellEnabled);
        addIntField("Shell timeout (seconds)", "", model::getShellTimeoutSeconds,
            model::setShellTimeoutSeconds);
        addIntField("Shell max output chars", "", model::getShellMaxOutputChars,
            model::setShellMaxOutputChars);
        addTextArea("Blocked shell patterns",
            String.join("\n", model.getShellBlockedPatterns()),
            "Regular expressions of commands that are refused regardless of approval; one per line.",
            s -> model.setShellBlockedPatterns(
                Arrays.stream(s.split("\n")).map(String::strip).filter(x -> !x.isBlank())
                        .toList()));

        addSeparator("Web & scripting");
        addTextField("Web search endpoint", model.getWebSearchEndpoint(),
            "The HTML search endpoint the websearch tool queries (no API key needed;"
                + " default: DuckDuckGo Lite).",
            model::setWebSearchEndpoint);
        addIntField("Execute timeout (seconds)", "", model::getExecuteTimeoutSeconds,
            model::setExecuteTimeoutSeconds);
        addIntField("Execute max output chars", "", model::getExecuteMaxOutputChars,
            model::setExecuteMaxOutputChars);
        addCheckBox("Unrestricted execute",
            "Let the execute tool run snippets without the safety gate: full JVM and classpath"
                + " access instead of only the tools facade. There is no true confinement either"
                + " way; approval is still required for every call.",
            model.getUnrestrictedExecute(), model::setUnrestrictedExecute);

        addSeparator("MCP server");
        addCheckBox("Enable MCP server (SSE)",
            "Expose the KeY-Agent tool set to other processes over the Model Context Protocol"
                + " (HTTP + Server-Sent Events). The status line shows the endpoint while the"
                + " server runs; which tools are exported can be chosen per tool in the \"Tools\""
                + " panel.",
            model.getMcpServerEnabled(), model::setMcpServerEnabled);
        addTextField("Host", model.getMcpServerHost(),
            "The network interface to bind to. Keep 127.0.0.1 (loopback) unless clients on"
                + " other machines must connect.",
            model::setMcpServerHost);
        addIntField("Port", "0 (default) picks a free ephemeral port; a fixed port is useful"
            + " for stable client configurations.", model::getMcpServerPort,
            model::setMcpServerPort);
        addTextField("Auth token", model.getMcpServerToken(),
            "Optional static bearer token that every request must carry"
                + " (Authorization: Bearer <token>); empty means unauthenticated access.",
            model::setMcpServerToken);

        addSeparator("User interface");
        addCheckBox("Auto-scroll output", "Automatically scroll to the newest messages.",
            model.getAutoScrollOutput(), model::setAutoScrollOutput);
        addCheckBox("Show tool activity", "Show a summary of tool calls in the conversation.",
            model.getShowToolActivity(), model::setShowToolActivity);
    }

    /**
     * Shows the URLs that {@link ApiUrls} derives from the API base URL — chat completions and
     * model listing — directly below the field, updated on every keystroke. This lets the user
     * check (and, by adjusting the base URL, choose) which URL convention is used before anything
     * is sent.
     */
    private void addUrlPreview(JTextField baseUrlField) {
        // a wrapping text area: the preview must not inflate the grid — a JLabel (or any
        // non-wrapping component) spanning all three columns would distribute its preferred
        // width over the spanned columns and widen the label column
        var preview = new JTextArea();
        preview.setEditable(false);
        preview.setFocusable(false);
        preview.setOpaque(false);
        preview.setLineWrap(true);
        preview.setWrapStyleWord(true);
        preview.setColumns(50);
        preview.setFont(preview.getFont().deriveFont(Font.PLAIN,
            Math.max(9f, preview.getFont().getSize2D() - 1f)));
        preview.setForeground(UIManager.getColor("Label.disabledForeground"));
        preview.setBorder(BorderFactory.createEmptyBorder(0, 2, 6, 0));

        Runnable update = () -> {
            String base = baseUrlField.getText();
            preview.setText(
                "derived endpoints \u2192 chat completions: " + ApiUrls.chatCompletions(base)
                    + ", models: " + ApiUrls.models(base));
        };
        var listener = new DocumentListener() {
            @Override
            public void insertUpdate(DocumentEvent e) {
                update.run();
            }

            @Override
            public void removeUpdate(DocumentEvent e) {
                update.run();
            }

            @Override
            public void changedUpdate(DocumentEvent e) {
                update.run();
            }
        };
        baseUrlField.getDocument().addDocumentListener(listener);
        update.run();

        pCenter.add(preview, new CC().span(3).growX().minWidth("0").wrap());
    }

    /** Adds an integer spinner bound immediately to the settings model. */
    private void addIntField(String title, String info, IntSupplier get, IntConsumer set) {
        var spinner = new JSpinner(new SpinnerNumberModel(Math.max(0, get.getAsInt()), 0,
            Integer.MAX_VALUE, 1));
        addTitledComponent(title, spinner, info);
        spinner.addChangeListener(
            e -> set.accept(((Number) spinner.getValue()).intValue()));
    }

    /** Smallest/largest number of rows of the auto-growing system prompt text area. */
    private static final int MIN_PROMPT_ROWS = 4;
    private static final int MAX_PROMPT_ROWS = 24;

    /**
     * Adds the system prompt field. Unlike the ordinary {@link #addTextArea} fields it grows with
     * its (line-wrapped) content so the whole prompt stays visible while editing; beyond
     * {@link #MAX_PROMPT_ROWS} the text area scrolls again.
     */
    private void addSystemPromptField() {
        var area = new JTextArea(model.getSystemPrompt());
        area.setLineWrap(true);
        area.setWrapStyleWord(true);
        DocumentListener grow = new DocumentListener() {
            @Override
            public void insertUpdate(DocumentEvent e) {
                model.setSystemPrompt(area.getText());
                autoGrowToContent(area);
            }

            @Override
            public void removeUpdate(DocumentEvent e) {
                model.setSystemPrompt(area.getText());
                autoGrowToContent(area);
            }

            @Override
            public void changedUpdate(DocumentEvent e) {
                model.setSystemPrompt(area.getText());
                autoGrowToContent(area);
            }
        };
        area.getDocument().addDocumentListener(grow);
        area.addComponentListener(new ComponentAdapter() {
            @Override
            public void componentResized(ComponentEvent e) {
                // re-count wrapped lines when the dialog is resized
                autoGrowToContent(area);
            }
        });
        autoGrowToContent(area);
        addTitledComponent("System prompt", new JScrollPane(area),
            "The system prompt of the KeY-Agent (skills are appended while active).");
    }

    /**
     * Sets the row count of {@code area} to the number of lines the current text occupies when
     * wrapped to the area's current width, clamped to {@link #MIN_PROMPT_ROWS}..{@link
     * #MAX_PROMPT_ROWS}.
     */
    private static void autoGrowToContent(JTextArea area) {
        int width = area.getWidth() - area.getInsets().left - area.getInsets().right;
        int rows = 1;
        if (width > 0) {
            var fontMetrics = area.getFontMetrics(area.getFont());
            for (String line : area.getText().split("\n", -1)) {
                rows += Math.max(0, (fontMetrics.stringWidth(line) + width - 1) / width - 1);
            }
        } else {
            // not laid out yet: at least show every logical line
            rows = Math.max(rows, area.getLineCount());
        }
        area.setRows(Math.max(MIN_PROMPT_ROWS, Math.min(MAX_PROMPT_ROWS, rows)));
    }

    public LlmSettings getModel() {
        return model;
    }

    private class FetchModelsAction extends KeyAction {
        public FetchModelsAction() {
            setName("Fetch Models");
        }

        @Override
        public void actionPerformed(ActionEvent e) {
            var baseUrl = txtApiBaseUrl.getText().strip();
            while (baseUrl.endsWith("/")) {
                baseUrl = baseUrl.substring(0, baseUrl.length() - 1);
            }
            if (baseUrl.isEmpty()) {
                JOptionPane.showMessageDialog(LlmSettingsUI.this,
                    "Please enter an API base URL first.", "Fetch Models",
                    JOptionPane.WARNING_MESSAGE);
                return;
            }
            var url = ApiUrls.models(baseUrl);
            setEnabled(false);
            var worker = new SwingWorker<List<String>, Void>() {
                @Override
                protected List<String> doInBackground() throws Exception {
                    var data = Util.httpGet(url, txtAuthToken.getText());
                    if (data == null) {
                        throw new IOException("The server returned an empty response.");
                    }
                    if (!data.has("data") || !data.get("data").isJsonArray()) {
                        throw new IOException("Unexpected response (no 'data' array): " + data);
                    }
                    var result = new ArrayList<String>(32);
                    for (var model : data.getAsJsonArray("data")) {
                        if (model.isJsonObject() && model.getAsJsonObject().has("id")) {
                            result.add(model.getAsJsonObject().get("id").getAsString());
                        }
                    }
                    return result;
                }

                @Override
                protected void done() {
                    try {
                        var seq = get();
                        if (seq.isEmpty()) {
                            JOptionPane.showMessageDialog(LlmSettingsUI.this,
                                "The server returned no models.", "Fetch Models",
                                JOptionPane.WARNING_MESSAGE);
                            return;
                        }
                        selAvailableModels.clearSelection();
                        var listModel = (DefaultListModel<String>) selAvailableModels.getModel();
                        listModel.clear();
                        listModel.addAll(seq);
                        cboDefaultModel.setSelectedItem(listModel.get(0));
                        var sorted = new ArrayList<>(seq);
                        sorted.sort(String::compareTo);
                        model.setAvailableModels(sorted);
                    } catch (Exception ex) {
                        JOptionPane.showMessageDialog(LlmSettingsUI.this,
                            "Could not fetch models from\n" + url + ".\n\n" + reasonOf(ex),
                            "Fetch Models failed", JOptionPane.ERROR_MESSAGE);
                    } finally {
                        setEnabled(true);
                    }
                }

                /**
                 * A readable reason for a failed fetch: the root cause of a worker failure
                 * (e.g. the HTTP status), or the exception's own message.
                 */
                private String reasonOf(Exception ex) {
                    var cause = ex instanceof ExecutionException execution ? execution.getCause()
                            : ex;
                    if (cause == null) {
                        cause = ex;
                    }
                    if (cause instanceof HttpResponseException http) {
                        return "HTTP " + http.getStatusCode() + ": " + http.getMessage()
                            + "\n(check the API base URL and the auth token)";
                    }
                    var message = cause.getMessage();
                    return message != null && !message.isBlank() ? message : cause.toString();
                }
            };
            worker.execute();
        }
    }
}
