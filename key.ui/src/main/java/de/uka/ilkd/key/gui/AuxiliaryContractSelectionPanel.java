/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.gui;

import java.awt.*;
import java.awt.event.MouseListener;
import java.util.List;
import java.util.Objects;
import javax.swing.*;
import javax.swing.border.TitledBorder;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.rule.AbstractAuxiliaryContractRule;
import de.uka.ilkd.key.speclang.AuxiliaryContract;
import de.uka.ilkd.key.speclang.BlockContractImpl;
import de.uka.ilkd.key.speclang.LoopContractImpl;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * This panel used to select which {@code T}(s) to use for a {@link AbstractAuxiliaryContractRule}.
 *
 * @param <T>
 *
 * @see AuxiliaryContractConfigurator
 * @see BlockContractImpl#combine(org.key_project.util.collection.ImmutableSet, Services)
 * @see LoopContractImpl#combine(org.key_project.util.collection.ImmutableSet, Services)
 */
@NullMarked
public abstract class AuxiliaryContractSelectionPanel<T extends AuxiliaryContract> extends JPanel {

    private static final long serialVersionUID = 129743953718747490L;

    protected final Services services;
    protected final JList<T> contractList;
    private final TitledBorder border;

    /**
     * The {@link BoxLayout} constructor receives {@code this} while the panel is still under
     * initialization (EISOP initialization check); the layout is only computed when the panel is
     * displayed, i.e. after construction completes, suppressed with a scoped key.
     */
    @SuppressWarnings("argument.type.incompatible")
    protected AuxiliaryContractSelectionPanel(final Services services,
            final boolean multipleSelection) {
        setLayout(new BoxLayout(this, BoxLayout.Y_AXIS));
        this.services = services;

        // create scroll pane
        JScrollPane scrollPane = new JScrollPane();
        border = new TitledBorder("Contracts");
        scrollPane.setBorder(border);
        Dimension scrollPaneDim = new Dimension(700, 500);
        scrollPane.setPreferredSize(scrollPaneDim);
        scrollPane.setMinimumSize(scrollPaneDim);
        add(scrollPane);

        // create contract list
        contractList = new JList<>();
        contractList
                .setSelectionMode(multipleSelection ? ListSelectionModel.MULTIPLE_INTERVAL_SELECTION
                        : ListSelectionModel.SINGLE_SELECTION);
        contractList.addListSelectionListener(e -> {
            if (contractList.isSelectionEmpty()) {
                contractList.setSelectedIndex(e.getFirstIndex());
            }
        });
        final Services serv = services;
        contractList.setCellRenderer(new DefaultListCellRenderer() {
            private static final long serialVersionUID = 9088858130231994408L;
            @SuppressWarnings("initialization.method.invocation.invalid")
            // the renderer gets its font from the look and feel during construction
            private final Font PLAINFONT = Objects.requireNonNull(getFont(),
                "the renderer has a font").deriveFont(Font.PLAIN);

            public Component getListCellRendererComponent(JList<?> list, @Nullable Object value,
                    int index, boolean isSelected, boolean cellHasFocus) {
                @SuppressWarnings("unchecked")
                T contract = (T) Objects.requireNonNull(value,
                    "the contract list has no null entries");
                Component supComp = super.getListCellRendererComponent(list, value, index,
                    isSelected, cellHasFocus);

                // create label and enclosing panel
                JLabel label = new JLabel();
                label.setText(contract.getHtmlText(serv));
                label.setFont(PLAINFONT);
                FlowLayout lay = new FlowLayout();
                lay.setAlignment(FlowLayout.LEFT);
                JPanel result = new JPanel(lay);
                result.add(label);
                label.setVerticalAlignment(TOP);

                // set background color
                result.setBackground(supComp.getBackground());

                // set border
                TitledBorder border =
                    new TitledBorder(BorderFactory.createEtchedBorder(), contract.getDisplayName());

                Font borderFont = border.getTitleFont();
                if (borderFont == null) { // MS Windows issues
                    borderFont = result.getFont();
                    if (borderFont == null) {
                        borderFont = PLAINFONT;
                    }
                }
                border.setTitleFont(borderFont.deriveFont(Font.BOLD));
                result.setBorder(border);

                return result;
            }
        });
        scrollPane.setViewportView(contractList);
    }

    /**
     * Derives the plain variant of the given font, falling back to a regular dialog font when the
     * look and feel has not assigned one yet.
     *
     * @param font the base font, may be {@code null}
     * @return the plain font to use for the contract list entries
     */
    private static Font plainFont(@Nullable Font font) {
        Font base = font == null ? new Font(Font.DIALOG, Font.PLAIN, 12) : font;
        return base.deriveFont(Font.PLAIN);
    }

    public synchronized void addMouseListener(final MouseListener ml) {
        contractList.addMouseListener(ml);
    }

    public void setContracts(final T[] contracts, final @Nullable String title) {
        contractList.setListData(contracts);
        contractList.setSelectedIndex(0);
        if (title != null) {
            border.setTitle(title);
        }
        updateUI();
    }

    public @Nullable T getContract() {
        final List<T> selection = contractList.getSelectedValuesList();
        return computeContract(services, selection);
    }

    public abstract @Nullable T computeContract(Services services2, List<T> selection);
}
