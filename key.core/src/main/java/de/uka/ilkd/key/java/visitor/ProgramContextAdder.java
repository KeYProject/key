/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.visitor;

import java.rmi.UnexpectedException;

import de.uka.ilkd.key.java.ast.JavaNonTerminalProgramElement;
import de.uka.ilkd.key.java.ast.ProgramElement;
import de.uka.ilkd.key.java.ast.Statement;
import de.uka.ilkd.key.java.ast.StatementBlock;
import de.uka.ilkd.key.java.ast.declaration.LocalVariableDeclaration;
import de.uka.ilkd.key.java.ast.statement.Exec;
import de.uka.ilkd.key.java.ast.statement.LabeledStatement;
import de.uka.ilkd.key.java.ast.statement.LoopScopeBlock;
import de.uka.ilkd.key.java.ast.statement.LoopStatement;
import de.uka.ilkd.key.java.ast.statement.MethodFrame;
import de.uka.ilkd.key.java.ast.statement.SynchronizedBlock;
import de.uka.ilkd.key.java.ast.statement.Try;
import de.uka.ilkd.key.logic.PosInProgram;
import de.uka.ilkd.key.rule.inst.ContextStatementBlockInstantiation;

import org.key_project.logic.IntIterator;
import org.key_project.util.collection.ImmutableList;

/**
 * A context given as {@link ContextStatementBlockInstantiation} is wrapped around a given
 * {@link ProgramElement}.
 */
public class ProgramContextAdder {

    /**
     * singleton instance of the program context adder
     */
    public final static ProgramContextAdder INSTANCE = new ProgramContextAdder();

    /**
     * an empty private constructor to ensure the singleton property
     */
    private ProgramContextAdder() {}

    /**
     * wraps the context around the statements found in the putIn block
     */
    public JavaNonTerminalProgramElement start(JavaNonTerminalProgramElement context,
            StatementBlock putIn, ContextStatementBlockInstantiation ct) {

        return wrap(context, putIn, ct.prefix().iterator(), ct.prefix().depth(), ct.prefix(),
            ct.suffix());
    }

    protected JavaNonTerminalProgramElement wrap(JavaNonTerminalProgramElement context,
            StatementBlock putIn, IntIterator prefixPos, int prefixDepth, PosInProgram prefix,
            PosInProgram suffix) {

        JavaNonTerminalProgramElement body = null;

        ProgramElement next = prefixPos.hasNext() ? context.getChildAt(prefixPos.next()) : null;

        if (!prefixPos.hasNext()) {
            body = createWrapperBody(context, putIn, suffix);
            // special case labeled statement as a label must not be
            // succeeded by a statement block
            if (context instanceof LabeledStatement) {
                body = createLabeledStatementWrapper((LabeledStatement) context, body);
            }
            return body;
        } else {
            body = wrap((JavaNonTerminalProgramElement) next, putIn, prefixPos, prefixDepth, prefix,
                suffix);
            if (context instanceof StatementBlock) {
                return createStatementBlockWrapper((StatementBlock) context, body);
            } else if (context instanceof Try) {
                return createTryStatementWrapper((StatementBlock) body, (Try) context);
            } else if (context instanceof MethodFrame) {
                return createMethodFrameWrapper((MethodFrame) context, (StatementBlock) body);
            } else if (context instanceof LabeledStatement) {
                return createLabeledStatementWrapper((LabeledStatement) context, body);
            } else if (context instanceof LoopScopeBlock) {
                return createLoopScopeBlockWrapper((LoopScopeBlock) context, (StatementBlock) body);
            } else if (context instanceof SynchronizedBlock) {
                return createSynchronizedBlockWrapper((SynchronizedBlock) context,
                    (StatementBlock) body);
            } else if (context instanceof Exec) {
                return createExecStatementWrapper((StatementBlock) body, (Exec) context);
            } else {
                throw new RuntimeException(
                    new UnexpectedException("Unexpected block type: " + context.getClass()));
            }
        }
    }

    /**
     * inserts the content of the statement block <code>putIn</code> and adds succeeding children of
     * the innermost non terminal element (usually statement block) in the context.
     *
     * @param wrapper
     *        the JavaNonTerminalProgramElement with the context that has to be wrapped
     *        around the content of <code>putIn</code>
     * @param putIn
     *        the StatementBlock with content that has to be wrapped by the elements hidden in
     *        the context
     * @param suffix
     *        the PosInProgram describing the position of the first element before the suffix
     *        of the context
     * @return the StatementBlock which encloses the content of <code>putIn</code> together with the
     *         succeeding context elements of the innermost context statement block (attention: in a
     *         case like <code>{{{oldStmnt; list of further stmnt;}} moreStmnts; }</code> only the
     *         underscored part is returned <code>{{ __{putIn;....}__ }moreStmnts;}</code> adding
     *         the other braces including the <code>moreStmnts;</code> part has to be done
     *         elsewhere.
     */
    private final StatementBlock createWrapperBody(JavaNonTerminalProgramElement wrapper,
            StatementBlock putIn, PosInProgram suffix) {

        final int putInLength = putIn.getChildCount();

        // ATTENTION: may be -1
        final int lastChild = suffix.last();

        final int childLeft = wrapper.getChildCount() - lastChild;

        final int childrenToAdd = putInLength + childLeft;

        if (childLeft == 0 || lastChild == -1) {
            return putIn;
        }

        final Statement[] body = new Statement[childrenToAdd];

        int idx = 0;
        for (Statement s : putIn.getBody()) {
            body[idx++] = s;
        }

        for (int i = putInLength; i < childrenToAdd; i++) {
            body[i] = (Statement) wrapper.getChildAt(lastChild + (i - putInLength));
        }

        /*
         * Example: In <code>{{{oldStmnt; list of further stmnt;}} moreStmnts; }</code> where
         * <code>oldStmnt;</code> has to be replaced by the content of <code>putIn</code>. Up to
         * here (including the return statement) the underscored part has been created: <code>{{
         * __{putIn;....}__ }moreStmnts;}</code> Attention: we have not yet added the enclosing
         * braces or even the <code>moreStmnts</code>
         */
        return new StatementBlock(ImmutableList.of(body));
    }

    /**
     * Replaces the first statement in the wrapper block. The replacement is optimized as it just
     * returns the replacement block if it is the only child of the statement block to be
     * constructed and the chld is a statementblock too.
     *
     * @param wrapper
     *        the StatementBlock where to replace the first statement
     * @param replacement
     *        the StatementBlock that replaces the first statement of the block
     * @return the resulting statement block
     */
    protected StatementBlock createStatementBlockWrapper(StatementBlock wrapper,
            JavaNonTerminalProgramElement replacement) {
        int childrenCount = wrapper.getStatementCount();
        if (childrenCount <= 1 && replacement instanceof StatementBlock) {
            return (StatementBlock) replacement;
        } else {
            Statement[] body = new Statement[childrenCount > 0 ? childrenCount : 1];
            /* reconstruct block */
            body[0] = (Statement) replacement;
            if (childrenCount - 1 > 0) {
                for (int i = 1; i < childrenCount; i++) {
                    body[i] = wrapper.getBody().get(i);
                }
            }
            return new StatementBlock(ImmutableList.of(body));
        }
    }

    protected Try createTryStatementWrapper(StatementBlock body, Try old) {
        return new Try(body, old.getBranchList());
    }

    protected Exec createExecStatementWrapper(StatementBlock body, Exec old) {
        return new Exec(body, old.getBranchList());
    }

    protected MethodFrame createMethodFrameWrapper(MethodFrame old, StatementBlock body) {
        return new MethodFrame(old.getProgramVariable(), old.getExecutionContext(), body,
            old.getPositionInfo());
    }

    protected JavaNonTerminalProgramElement createLabeledStatementWrapper(LabeledStatement old,
            JavaNonTerminalProgramElement body) {
        if (body instanceof StatementBlock block && block.getChildCount() > 1) {
            // Some transformations replace a labeled loop by a block of fresh local declarations
            // followed by a loop. Keep the label on the loop so labeled continue/break still
            // target the loop, and put the declarations before the label.
            int declarations = 0;
            while (declarations < block.getChildCount() - 1
                    && block.getChildAt(declarations) instanceof LocalVariableDeclaration) {
                declarations++;
            }
            if (declarations > 0 && declarations == block.getChildCount() - 1
                    && endsWithLoop(block.getChildAt(declarations))) {
                Statement[] statements = new Statement[declarations + 1];
                for (int i = 0; i < declarations; i++) {
                    statements[i] = (Statement) block.getChildAt(i);
                }
                statements[declarations] = new LabeledStatement(old.getLabel(),
                    (Statement) block.getChildAt(declarations), old.getPositionInfo());
                return new StatementBlock(ImmutableList.of(statements));
            }
        }
        return new LabeledStatement(old.getLabel(),
            body instanceof StatementBlock && body.getChildCount() == 1
                    && !(body.getChildAt(0) instanceof LocalVariableDeclaration)
                            ? (Statement) body.getChildAt(0)
                            : (Statement) body,
            old.getPositionInfo());
    }

    private static boolean endsWithLoop(ProgramElement element) {
        while (element instanceof LabeledStatement labeled) {
            element = labeled.getBody();
        }
        return element instanceof LoopStatement;
    }

    protected LoopScopeBlock createLoopScopeBlockWrapper(LoopScopeBlock old, StatementBlock body) {
        return new LoopScopeBlock(old.getIndexPV(), body);
    }

    protected SynchronizedBlock createSynchronizedBlockWrapper(SynchronizedBlock old,
            StatementBlock body) {
        return new SynchronizedBlock(old.getExpression(), body);
    }

}
