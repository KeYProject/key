/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.ast.statement;

import java.util.List;
import java.util.Objects;

import de.uka.ilkd.key.java.*;
import de.uka.ilkd.key.java.ast.*;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLConstruct;

import org.key_project.util.ExtList;
import org.key_project.util.collection.ImmutableList;
import org.key_project.util.parsing.Position;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

/**
 * Loop statement.
 *
 */

@NullMarked
public abstract class LoopStatement extends JavaStatement
        implements StatementContainer, ExpressionContainer {


    /**
     * Inits.
     */
    protected final @Nullable ILoopInit inits;

    /**
     * Updates.
     */
    protected final @Nullable IForUpdates updates;


    /**
     * Guard.
     */
    protected final IGuard guard;


    /**
     * Body.
     */
    protected final Statement body;

    protected final ImmutableList<TextualJMLConstruct> attachedJml;

    /**
     * Loop statement.
     *
     * @param body
     *        a statement.
     */
    public LoopStatement(Expression guard, Statement body, ExtList comments) {
        super(comments);
        this.body = body;
        this.updates = null;
        this.inits = null;
        this.guard = new Guard(guard);
        this.attachedJml = ImmutableList.nil();
    }

    public LoopStatement(Expression guard, Statement body, ExtList comments,
            PositionInfo pos) {
        super(add(comments, pos));
        this.body = body;
        this.updates = null;
        this.inits = null;
        this.guard = new Guard(guard);
        this.attachedJml = ImmutableList.nil();
    }

    public LoopStatement(Expression guard, Statement body) {
        this.body = body;
        this.updates = null;
        this.inits = null;
        this.guard = new Guard(guard);
        this.attachedJml = ImmutableList.nil();
    }

    public LoopStatement(Expression guard, Statement body, PositionInfo pos) {
        super(pos);
        this.body = body;
        this.updates = null;
        this.inits = null;
        this.guard = new Guard(guard);
        this.attachedJml = ImmutableList.nil();
    }


    /**
     * Loop statement. This constructor is used for the transformation of Recoder to KeY.
     *
     * @param inits
     *        the initializers of the loop
     * @param guard
     *        the guard of the loop
     * @param updates
     *        the updates of the loop
     * @param body
     *        the body of the loop
     */
    public LoopStatement(LoopInitializer[] inits, Expression guard, Expression[] updates,
            Statement body) {
        this.body = body;
        if (updates != null) {
            this.updates = new ForUpdates(ImmutableList.ofFixedSize(updates));
        } else {
            this.updates = new ForUpdates(ImmutableList.ofFixedSize(new Expression[0]));
        }
        this.inits = new LoopInit(inits);
        this.guard = new Guard(guard);
        this.attachedJml = ImmutableList.nil();
    }

    /**
     * Loop statement. This constructor is used for the transformation of Recoder to KeY.
     *
     * @param inits
     *        the initializers of the loop
     * @param guard
     *        the guard of the loop
     * @param updates
     *        the updates of the loop
     * @param body
     *        the body of the loop
     * @param comments
     *        the comments attached to this statement.
     */
    public LoopStatement(@Nullable ILoopInit inits, IGuard guard, @Nullable IForUpdates updates,
            Statement body,
            ExtList comments) {
        super(comments);
        this.body = body;
        this.updates = updates;
        this.inits = inits;
        this.guard = guard;
        this.attachedJml = ImmutableList.nil();
    }


    public LoopStatement(ILoopInit inits, IGuard guard, IForUpdates updates,
            Statement body,
            ExtList comments, PositionInfo pos) {
        super(add(comments, pos));
        this.body = body;
        this.updates = updates;
        this.inits = inits;
        this.guard = guard;
        this.attachedJml = ImmutableList.nil();
    }


    /**
     * Loop statement. This constructor is used for the transformation of Recoder to KeY.
     *
     * @param inits
     *        the initializers of the loop
     * @param guard
     *        the guard of the loop
     * @param updates
     *        the updates of the loop
     * @param body
     *        the body of the loop
     * @param pos
     *        the position of the loop
     */
    public LoopStatement(ILoopInit inits, IGuard guard, IForUpdates updates,
            Statement body,
            PositionInfo pos) {
        super(pos);
        this.body = body;
        this.updates = updates;
        this.inits = inits;
        this.guard = guard;
        this.attachedJml = ImmutableList.nil();
    }


    /**
     * Loop statement. This constructor is used for the transformation of Recoder to KeY.
     *
     * @param inits
     *        the initializers of the loop
     * @param guard
     *        the guard of the loop
     * @param updates
     *        the updates of the loop
     * @param body
     *        the body of the loop
     */
    public LoopStatement(@Nullable ILoopInit inits, IGuard guard, IForUpdates updates,
            Statement body) {
        this.body = body;
        this.updates = updates;
        this.inits = inits;
        this.guard = guard;
        this.attachedJml = ImmutableList.nil();
    }

    public LoopStatement(PositionInfo pi, @Nullable List<Comment> comments,
            @Nullable ILoopInit inits,
            @Nullable IForUpdates updates, IGuard guard, Statement body,
            ImmutableList<TextualJMLConstruct> attachedJml) {
        super(pi, comments);
        this.inits = inits;
        this.updates = updates;
        this.guard = guard;
        this.body = body;
        this.attachedJml = attachedJml;
    }

    static private ExtList add(ExtList e, Object o) {
        e.add(o);
        return e;
    }

    @Override
    public ImmutableList<TextualJMLConstruct> getAttachedJml() {
        return attachedJml;
    }


    /**
     * Returns the number of children of this node.
     *
     * @return an int giving the number of children of this node
     */
    public int getChildCount() {
        int result = 0;
        if (inits != null) {
            result++;
        }
        if (guard != null) {
            result++;
        }
        if (updates != null) {
            result++;
        }
        if (body != null) {
            result++;
        }
        return result;
    }

    /**
     * Returns the child at the specified index in this node's "virtual" child array
     *
     * @param index
     *        an index into this node's "virtual" child array
     * @return the program element at the given position
     * @exception ArrayIndexOutOfBoundsException
     *            if <tt>index</tt> is out of bounds
     */
    public ProgramElement getChildAt(int index) {
        if (inits != null) {
            if (index == 0) {
                return inits;
            }
            index--;
        }
        if (isCheckedBeforeIteration()) {
            if (guard != null) {
                if (index == 0) {
                    return guard;
                }
                index--;
            }
        }
        if (updates != null) {
            if (index == 0) {
                return updates;
            }
            index--;
        }
        if (body != null) {
            if (index == 0) {
                return body;
            }
            index--;
        }
        if (!isCheckedBeforeIteration()) {
            if (guard != null) {
                if (index == 0) {
                    return guard;
                }
                index--;
            }
        }
        throw new ArrayIndexOutOfBoundsException();
    }

    /**
     * Get the number of expressions in this container.
     *
     * @return the number of expressions.
     */
    public int getExpressionCount() {
        int result = 0;
        if (guard != null) {
            result += 1;
        }
        if (inits != null) {
            result += 1;
        }
        if (updates != null) {
            result += updates.size();
        }
        return result;
    }

    /*
     * Return the expression at the specified index in this node's "virtual" expression array.
     *
     * @param index an index for an expression.
     *
     * @return the expression with the given index.
     *
     * @exception ArrayIndexOutOfBoundsException if <tt>index</tt> is out of bounds.
     */
    public Expression getExpressionAt(int index) {
        if (guard != null) {
            if (index == 0) {
                return (Expression) guard.getChildAt(0);
            }
            index -= 1;
        }
        if (inits != null) {
            final ImmutableList<LoopInitializer> inits2 =
                Objects.requireNonNull(inits.getInits(), "loop inits are mandatory");
            int s = inits2.size();
            for (int i = 0; i < s && index >= 0; i++) {
                final LoopInitializer ii = inits.getInits().get(i);
                if (ii instanceof Expression) {
                    if (index == 0) {
                        return (Expression) ii;
                    }
                    index -= 1;
                }
            }
        }
        if (updates != null) {
            return updates.getExpressionAt(index);
        }
        throw new ArrayIndexOutOfBoundsException();
    }

    /**
     * Get guard.
     *
     * @return the expression.
     */
    public IGuard getGuard() {
        return guard;
    }

    /**
     * Get guard.
     *
     * @return the expression.
     */
    public @Nullable Expression getGuardExpression() {
        return (Expression) guard.getChildAt(0);
    }

    /**
     * Get body.
     *
     * @return the statement.
     */
    public Statement getBody() {
        return body;
    }

    /**
     * Get the number of statements in this container.
     *
     * @return the number of statements.
     */
    public int getStatementCount() {
        return (body != null) ? 1 : 0;
    }

    /*
     * Return the statement at the specified index in this node's "virtual" statement array.
     *
     * @param index an index for a statement.
     *
     * @return the statement with the given index.
     *
     * @exception ArrayIndexOutOfBoundsException if <tt>index</tt> is out of bounds.
     */
    public Statement getStatementAt(int index) {
        if (body != null && index == 0) {
            return body;
        }
        throw new ArrayIndexOutOfBoundsException();
    }

    /**
     * Get initializers.
     *
     * @return the loop initializer array wrapper .
     */
    // null means "not applicable" here
    @SuppressWarnings({ "NullAway", "return.type.incompatible" })
    public ImmutableList<LoopInitializer> getInitializers() {
        if (inits != null) {
            return inits.getInits();
        }
        return null;
    }


    /**
     * Get updates.
     *
     * @return the expression mutable list.
     */
    // null means "not applicable" here
    @SuppressWarnings({ "NullAway", "return.type.incompatible" })
    public ImmutableList<Expression> getUpdates() {
        if (updates != null) {
            return updates.getUpdates();
        }
        return null;
    }

    /**
     * Get updates as IForUpdates
     *
     * @return the expression mutable list.
     */
    public @Nullable IForUpdates getIForUpdates() {
        return updates;
    }

    /**
     * get the loop initializer as ILoopInit
     *
     * @return the loop initializer
     */
    public @Nullable ILoopInit getILoopInit() {
        return inits;
    }

    /**
     * Is checked before iteration.
     *
     * @return the boolean value.
     */
    public abstract boolean isCheckedBeforeIteration();

    @Override
    public boolean equals(@Nullable Object o) {
        if (!(o instanceof LoopStatement cmp)) {
            return false;
        }

        return super.equals(cmp) && (this.getStartPosition().equals(Position.UNDEFINED)
                || cmp.getStartPosition().equals(Position.UNDEFINED)
                || this.getStartPosition().line() == cmp.getStartPosition().line());
    }

}
