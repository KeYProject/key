/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.visitor;

import java.util.ArrayList;
import java.util.Collections;
import java.util.List;

import de.uka.ilkd.key.java.ast.PositionInfo;
import de.uka.ilkd.key.java.ast.ProgramElement;

import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * Collects the transformed children of one AST node while a {@link CreatingASTVisitor} walks it.
 * Child results stay in traversal order and are accessed by explicit index and type.
 */
@NullMarked
public final class ChangeFrame {

    private final ProgramElement original;
    private final PositionInfo position;
    private final List<@Nullable ProgramElement> children = new ArrayList<>();
    private boolean changed;

    /**
     * Creates a frame for the given original node.
     *
     * @param original the node being visited
     * @param position the node's original position information
     */
    public ChangeFrame(ProgramElement original, PositionInfo position) {
        this.original = original;
        this.position = position;
    }

    public ProgramElement original() {
        return original;
    }

    public PositionInfo position() {
        return position;
    }

    public void addChild(@Nullable ProgramElement child) {
        if (child != null) {
            children.add(child);
        }
    }

    public void addChildren(ImmutableList<ProgramElement> newChildren) {
        for (int i = 0; i < newChildren.size(); i++) {
            addChild(newChildren.get(i));
        }
    }

    /**
     * Returns an immutable snapshot of the child results in traversal order.
     */
    public List<@Nullable ProgramElement> children() {
        return Collections.unmodifiableList(new ArrayList<>(children));
    }

    /**
     * Returns the child at the given index if it has the expected type.
     *
     * @throws IllegalStateException if the index is out of range or the child has the wrong type
     */
    public <T extends ProgramElement> T child(int index, Class<T> type) {
        if (index < 0 || index >= children.size()) {
            throw new IllegalStateException("Expected child " + index + " of type " + type.getName()
                + " in frame for " + original.getClass().getName() + ", but found "
                + children.size() + " children");
        }
        ProgramElement child = children.get(index);
        if (child == null) {
            throw new IllegalStateException("Expected child " + index + " of type " + type.getName()
                + " in frame for " + original.getClass().getName() + ", but found null");
        }
        if (!type.isInstance(child)) {
            throw new IllegalStateException("Expected child " + index + " of type " + type.getName()
                + " in frame for " + original.getClass().getName() + ", but found "
                + child.getClass().getName());
        }
        return type.cast(child);
    }

    /**
     * Returns the child at the given index if it is present and has the expected type; a null child
     * or a missing trailing child yields null, any other mismatch throws.
     *
     * @throws IllegalStateException if the child has the wrong type
     */
    public <T extends ProgramElement> @Nullable T optionalChild(int index, Class<T> type) {
        if (index < 0 || index >= children.size()) {
            return null;
        }
        ProgramElement child = children.get(index);
        if (child == null) {
            return null;
        }
        if (!type.isInstance(child)) {
            throw new IllegalStateException("Expected child " + index + " of type " + type.getName()
                + " in frame for " + original.getClass().getName() + ", but found "
                + child.getClass().getName());
        }
        return type.cast(child);
    }

    public boolean isChanged() {
        return changed;
    }

    public void markChanged() {
        changed = true;
    }

    public int childCount() {
        return children.size();
    }
}
