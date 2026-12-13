/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.gui.utilities;

import java.awt.*;
import java.awt.geom.Rectangle2D;
import javax.swing.text.BadLocationException;
import javax.swing.text.Highlighter;
import javax.swing.text.JTextComponent;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * Swing highlighter that highlights the current line in a JTextComponent.
 *
 * It delegates all other methods to the standard Highlighter such that it can be used as a drop-in
 * replacement.
 *
 * @author Mattias Ulbrich
 */
@NullMarked
public class CurrentLineHighlighter implements Highlighter {
    private static final Color DEFAULT_COLOR = new Color(0, 0, 0, 15);

    private final Highlighter delegate;
    private final Color color;

    private @Nullable JTextComponent component;

    public CurrentLineHighlighter(Highlighter delegate) {
        this(delegate, DEFAULT_COLOR);
    }

    public CurrentLineHighlighter(Highlighter delegate, Color color) {
        this.delegate = delegate;
        this.color = color;
    }

    @Override
    public void install(JTextComponent jTextComponent) {
        delegate.install(jTextComponent);
        this.component = jTextComponent;
        jTextComponent.addCaretListener(e -> jTextComponent.repaint());
    }

    @Override
    public void deinstall(JTextComponent jTextComponent) {
        delegate.deinstall(jTextComponent);
    }

    @Override
    public void paint(Graphics graphics) {
        delegate.paint(graphics);
        JTextComponent comp = component;
        if (comp != null) {
            int caretPosition = comp.getCaretPosition();
            int currentRow =
                comp.getDocument().getDefaultRootElement().getElementIndex(caretPosition);
            try {
                Rectangle2D modelToView =
                    java.util.Objects.requireNonNull(component)
                            .modelToView2D(component.getDocument()
                                    .getDefaultRootElement().getElement(currentRow)
                                    .getStartOffset());
                graphics.setColor(color);
                graphics.fillRect(0, (int) modelToView.getY(), component.getWidth(),
                    (int) modelToView.getHeight());
            } catch (BadLocationException e) {
                e.printStackTrace();
            }
        }
    }

    @Override
    public Object addHighlight(int i, int i1, HighlightPainter highlightPainter)
            throws BadLocationException {
        return delegate.addHighlight(i, i1, highlightPainter);
    }

    @Override
    public void removeHighlight(Object o) {
        delegate.removeHighlight(o);
    }

    @Override
    public void removeAllHighlights() {
        delegate.removeAllHighlights();
    }

    @Override
    public void changeHighlight(Object o, int i, int i1) throws BadLocationException {
        delegate.changeHighlight(o, i, i1);
    }

    @Override
    public Highlight[] getHighlights() {
        return delegate.getHighlights();
    }
}
