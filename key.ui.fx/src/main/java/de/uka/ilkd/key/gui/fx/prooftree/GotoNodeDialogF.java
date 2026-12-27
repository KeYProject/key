/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.gui.fx.prooftree;

import java.util.ArrayList;
import java.util.Comparator;
import java.util.Iterator;
import java.util.List;
import javafx.geometry.Insets;
import javafx.geometry.Pos;
import javafx.scene.Scene;
import javafx.scene.control.Alert;
import javafx.scene.control.Alert.AlertType;
import javafx.scene.control.Button;
import javafx.scene.control.ButtonType;
import javafx.scene.control.Label;
import javafx.scene.control.ListCell;
import javafx.scene.control.ListView;
import javafx.scene.control.TextField;
import javafx.scene.input.MouseButton;
import javafx.scene.layout.BorderPane;
import javafx.scene.layout.HBox;
import javafx.scene.layout.Priority;
import javafx.stage.Modality;
import javafx.stage.Stage;
import javafx.stage.Window;

import de.uka.ilkd.key.core.fx.KeYSelectionModel;
import de.uka.ilkd.key.gui.fx.theme.ThemeManager;
import de.uka.ilkd.key.proof.Node;
import de.uka.ilkd.key.proof.Proof;

import org.jspecify.annotations.Nullable;

/**
 * JavaFX counterpart of Swing {@code ProofTreeView.showGotoNodeDialog}: selects a proof node by
 * serial number and lists the nodes bookmarked with notes. Mirrors the combined Swing dialog
 * ({@code 8c2b1d9d3a} and {@code 4bda09e893}).
 */
public final class GotoNodeDialogF {

    private final Stage stage = new Stage();
    private final KeYSelectionModel selectionModel;
    private final TextField serialField = new TextField();
    private final @Nullable ListView<Node> notedList;

    /**
     * @param selectionModel the selection model to select the node in
     * @param owner the owner window, may be {@code null}
     */
    public GotoNodeDialogF(KeYSelectionModel selectionModel, @Nullable Window owner) {
        this.selectionModel = selectionModel;
        List<Node> notedNodes = collectNotedNodes(selectionModel.getSelectedProof());

        Label inputLabel = new Label("Node number:");
        serialField.setPromptText("Serial number");
        HBox.setHgrow(serialField, Priority.ALWAYS);
        HBox inputPanel = new HBox(8, inputLabel, serialField);
        inputPanel.setAlignment(Pos.CENTER_LEFT);

        if (!notedNodes.isEmpty()) {
            notedList = new ListView<>();
            notedList.getItems().setAll(notedNodes);
            notedList.setPrefHeight(Math.min(220, 26 + notedNodes.size() * 44));
            notedList.setCellFactory(view -> new ListCell<>() {
                @Override
                protected void updateItem(Node node, boolean empty) {
                    super.updateItem(node, empty);
                    if (empty || node == null) {
                        setText(null);
                        return;
                    }
                    String rule = node.getAppliedRuleApp() == null ? "Root"
                            : node.getAppliedRuleApp().rule().name().toString();
                    String note = node.getNodeInfo().getNotes();
                    if (note == null) {
                        note = "";
                    }
                    int newline = note.indexOf('\n');
                    String firstLine = newline >= 0 ? note.substring(0, newline) : note;
                    if (firstLine.length() > 40) {
                        firstLine = firstLine.substring(0, 40) + " …";
                    }
                    setText(node.serialNr() + ": " + rule + "\n" + firstLine);
                }
            });
            notedList.setOnMouseClicked(e -> {
                Node selected = notedList.getSelectionModel().getSelectedItem();
                if (selected == null) {
                    return;
                }
                if (e.getButton() == MouseButton.PRIMARY) {
                    serialField.setText(Integer.toString(selected.serialNr()));
                    if (e.getClickCount() >= 2) {
                        selectionModel.setSelectedNode(selected);
                        stage.close();
                    }
                }
            });
        } else {
            notedList = null;
        }

        Label info = new Label("Nodes that have been bookmarked using the node context menu "
            + "will be listed here.");
        info.setWrapText(true);
        info.setPadding(new Insets(8, 0, 0, 0));

        BorderPane content = new BorderPane();
        content.setTop(inputPanel);
        content.setCenter(notedList != null ? notedList : info);
        BorderPane.setMargin(inputPanel, new Insets(0, 0, 8, 0));

        Button okButton = new Button("OK");
        okButton.setDefaultButton(true);
        okButton.setOnAction(e -> requestOk());
        Button cancelButton = new Button("Cancel");
        cancelButton.setCancelButton(true);
        cancelButton.setOnAction(e -> stage.close());
        HBox buttons = new HBox(8, okButton, cancelButton);
        buttons.setAlignment(Pos.CENTER_RIGHT);
        buttons.setPadding(new Insets(8, 0, 0, 0));
        content.setBottom(buttons);

        BorderPane root = new BorderPane(content);
        root.setPadding(new Insets(10));
        Scene scene = new Scene(root, 460, notedList == null ? 180 : 330);
        ThemeManager.getInstance().style(scene);
        stage.setTitle("Go to proof node");
        stage.setScene(scene);
        if (owner != null) {
            stage.initOwner(owner);
        }
        stage.initModality(Modality.APPLICATION_MODAL);
        stage.setOnShowing(e -> serialField.requestFocus());
    }

    private static List<Node> collectNotedNodes(@Nullable Proof proof) {
        List<Node> nodes = new ArrayList<>();
        if (proof != null) {
            for (Iterator<Node> it = proof.root().subtreeIterator(); it.hasNext();) {
                Node node = it.next();
                String notes = node.getNodeInfo().getNotes();
                if (notes != null) {
                    nodes.add(node);
                }
            }
        }
        nodes.sort(Comparator.comparingInt(Node::serialNr));
        return nodes;
    }

    /** Shows the dialog non-blocking on the FX thread. */
    public void show() {
        stage.show();
    }

    /**
     * Applies the current input/selection: a selected bookmark wins over the text field.
     *
     * @return an error message when nothing was selected, {@code null} on success
     */
    public @Nullable String applySelection() {
        if (notedList != null) {
            Node selected = notedList.getSelectionModel().getSelectedItem();
            if (selected != null) {
                selectionModel.setSelectedNode(selected);
                stage.close();
                return null;
            }
        }
        String text = serialField.getText();
        if (text == null || text.isEmpty()) {
            return null;
        }
        try {
            int serialNr = Integer.parseUnsignedInt(text);
            if (!selectionModel.setSelectedNodeBySerialNr(serialNr)) {
                return "Node not found: " + text;
            }
            stage.close();
            return null;
        } catch (NumberFormatException ex) {
            return "Invalid node number: " + text;
        }
    }

    private void requestOk() {
        String error = applySelection();
        if (error != null) {
            Alert alert = new Alert(AlertType.ERROR, error, ButtonType.OK);
            alert.setTitle("Error");
            alert.setHeaderText(null);
            if (stage.getOwner() != null) {
                alert.initOwner(stage.getOwner());
            }
            alert.showAndWait();
        }
    }

    /** @return the stage (verification harness) */
    public Stage getStage() {
        return stage;
    }

    /** @return the serial-number field (verification harness) */
    public TextField getSerialField() {
        return serialField;
    }

    /** @return the bookmarked-nodes list, or {@code null} when there are no bookmarks */
    public @Nullable ListView<Node> getNotedList() {
        return notedList;
    }
}
