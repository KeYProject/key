/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule.metaconstruct;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.ProgramElement;
import de.uka.ilkd.key.java.ast.StatementBlock;
import de.uka.ilkd.key.rule.inst.SVInstantiations;

import org.key_project.util.collection.ImmutableList;

/// Splices a statement into the statement list surrounding it: a block contributes its
/// statements, any other statement contributes itself. This lets a taclet insert a branch body
/// into a surrounding statement sequence without adding a block level, regardless of whether the
/// branch was written with braces. Like the Lisp `,@` (comma-at), it splices the elements instead
/// of nesting them.
@TransformerMeta(name = "#spliceStatements")
public final class SpliceStatements extends ProgramTransformer {

    public SpliceStatements(ProgramElement body) {
        super("#spliceStatements", body);
    }

    @Override
    public ProgramElement[] transform(ProgramElement pe, Services services,
            SVInstantiations svInst) {
        if (pe instanceof StatementBlock block) {
            var statements = block.getBody();
            var result = new ProgramElement[statements.size()];
            for (int i = 0; i < statements.size(); i++) {
                result[i] = statements.get(i);
            }
            return result;
        }
        return new ProgramElement[] { pe };
    }

    @Override
    public ImmutableList<ProgramElement> getArguments() {
        return ImmutableList.of(body());
    }
}
