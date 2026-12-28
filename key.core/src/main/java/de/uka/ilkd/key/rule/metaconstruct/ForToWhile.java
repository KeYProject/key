/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule.metaconstruct;

import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.Map;
import java.util.Set;

import de.uka.ilkd.key.java.JavaTools;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.ProgramElement;
import de.uka.ilkd.key.java.ast.SourceElement;
import de.uka.ilkd.key.java.ast.Statement;
import de.uka.ilkd.key.java.ast.StatementBlock;
import de.uka.ilkd.key.java.ast.statement.EnhancedFor;
import de.uka.ilkd.key.java.ast.statement.LoopStatement;
import de.uka.ilkd.key.java.visitor.JavaASTCollector;
import de.uka.ilkd.key.logic.JavaBlock;
import de.uka.ilkd.key.logic.ProgramElementName;
import de.uka.ilkd.key.logic.op.ProgramVariable;
import de.uka.ilkd.key.rule.inst.SVInstantiations;
import de.uka.ilkd.key.speclang.LoopSpecification;

import org.key_project.logic.op.sv.SchemaVariable;
import org.key_project.util.collection.ImmutableList;

import org.jspecify.annotations.Nullable;

/**
 * converts a for-loop to a while loop. Invariant and other rules cannot be performed on for but
 * only on while loops.
 *
 * It makes uses of the {@link ForToWhileTransformation} to create a transformed loop body which is
 * then put into the corresponding context.
 *
 * <h2>Example</h2>
 *
 * <pre>
 * for (int i = 0; i &lt; 100; i++) {
 *     if (i == 2)
 *         continue;
 *     if (i == 3)
 *         break;
 * }
 * </pre>
 *
 * is translated to
 *
 * <pre>
 * _label1: {
 *     int i = 0;
 *     while (i &lt; 100) {
 *         _label0: {
 *             if (i == 2)
 *                 break _label0;
 *             if (i == 3)
 *                 break _label1;
 *         }
 *         i++;
 *     }
 * }
 * </pre>
 *
 * @see ForToWhileTransformation
 * @author MU
 */

@TransformerMeta(name = "#forToWhile")
public class ForToWhile extends ProgramTransformer {

    /**
     * the outer label that is used to leave the while loop ('l1')
     */
    private final SchemaVariable outerLabel;

    /**
     * the inner label ('l2')
     */
    private final SchemaVariable innerLabel;

    /**
     * creates an loop to while - ProgramTransformer
     *
     * @param loop the LoopStatement contained by the meta construct
     * @param innerLabel the label used to handle continue
     * @param outerLabel the label used to handle break (only needed for do-while-loops)
     */
    public ForToWhile(SchemaVariable innerLabel, SchemaVariable outerLabel, Statement loop) {
        super("#forToWhile", loop);
        this.innerLabel = innerLabel;
        this.outerLabel = outerLabel;

    }

    @Override
    public ImmutableList<ProgramElement> getArguments() {
        final ProgramElement inner = (ProgramElement) innerLabel;
        final ProgramElement outer = (ProgramElement) outerLabel;
        if (inner != null) {
            return outer == null ? ImmutableList.of(inner, body())
                    : ImmutableList.of(inner, outer, body());
        }
        return outer == null ? ImmutableList.of(body()) : ImmutableList.of(outer, body());
    }

    /**
     * Recovers the loop specification of a loop that lost its attached specification while it was
     * reconstructed from a taclet pattern. The pattern is re-parsed from text without JML, so the
     * specification has to be looked up in the original method declaration. Method-frame parameter
     * renaming adds a leading {@code _} to parameter names, which is ignored for the match.
     *
     * @param loop the loop whose specification is missing
     * @param svInst the current instantiations, used to find the enclosing method
     * @return the matching specification, or {@code null} if there is none or the match is
     *         ambiguous
     */
    private static @Nullable LoopSpecification findSourceLoopInvariant(
            LoopStatement loop,
            SVInstantiations svInst, Services services) {
        var context = svInst.getContextInstantiation();
        if (context == null || context.activeStatementContext() == null) {
            return null;
        }
        var method = context.activeStatementContext().getMethodContext();
        if (method == null || method.getMethodDeclaration() == null
                || method.getMethodDeclaration().getBody() == null) {
            return null;
        }

        String key = loopKey(loop);
        LoopStatement match = null;
        var collector = new JavaASTCollector(method.getMethodDeclaration().getBody(),
            LoopStatement.class);
        collector.start();
        for (var node : collector.getNodes()) {
            var candidate = (LoopStatement) node;
            var specs = services.getSpecificationStore();
            if ((specs.getLoopInvariant(candidate) != null
                    || specs.getExpandedLoopInvariant(candidate) != null)
                    && loopKey(candidate).equals(key)) {
                if (match != null) {
                    return null;
                }
                match = candidate;
            }
        }
        if (match == null) {
            return null;
        }
        var specs = services.getSpecificationStore();
        return specs.getExpandedLoopInvariant(match) != null
                ? specs.getExpandedLoopInvariant(match)
                : specs.getLoopInvariant(match);
    }

    /**
     * Returns the specification attached to the active loop of the program currently being
     * transformed. This preserves specifications that were attached by an earlier transformer
     * (for example, an enhanced-for elimination) but are lost when the rule pattern rebuilds the
     * loop.
     *
     * @param svInst the current instantiations
     * @return the active loop specification, or {@code null} if there is none
     */
    private static @Nullable LoopSpecification activeLoopInvariant(SVInstantiations svInst,
            Services services) {
        var context = svInst.getContextInstantiation();
        if (context == null || !(context.program() instanceof StatementBlock program)) {
            return null;
        }
        SourceElement active = JavaTools.getActiveStatement(JavaBlock.createJavaBlock(program));
        if (active instanceof LoopStatement loop) {
            return services.getSpecificationStore().getLoopInvariant(loop);
        }
        return null;
    }

    /**
     * Returns the invariant of the sole enhanced-for loop in the active method that carries an
     * invariant, or {@code null} if there is none or it is ambiguous.
     *
     * @param svInst the current instantiations
     * @return the enhanced-for invariant, or {@code null}
     */
    private static @Nullable LoopSpecification sourceEnhancedForInvariant(
            SVInstantiations svInst, Services services) {
        var context = svInst.getContextInstantiation();
        if (context == null || context.activeStatementContext() == null) {
            return null;
        }
        var method = context.activeStatementContext().getMethodContext();
        if (method == null || method.getBody() == null) {
            return null;
        }
        var collector = new JavaASTCollector(method.getBody(), EnhancedFor.class);
        collector.start();
        LoopSpecification result = null;
        for (var node : collector.getNodes()) {
            var inv = services.getSpecificationStore()
                    .getLoopInvariant((EnhancedFor) node);
            if (inv != null) {
                if (result != null) {
                    return null;
                }
                result = inv;
            }
        }
        return result;
    }

    /**
     * Structural key of a loop that ignores the method-frame parameter renaming.
     */
    private static String loopKey(LoopStatement loop) {
        String guard =
            loop.getGuardExpression() == null ? "" : loop.getGuardExpression().toString();
        String body = loop.getBody() == null ? "" : loop.getBody().toString();
        return (guard + "|" + body).replaceAll("\\b_", "");
    }

    @Override
    public ProgramElement[] transform(ProgramElement pe, Services services,
            SVInstantiations svInst) {

        LoopSpecification sourceInvariant = null;
        ProgramVariable arraySource = null;
        Map<String, ProgramVariable> targetVariables = new LinkedHashMap<>();
        if (svInst.getContextInstantiation() != null
                && svInst.getContextInstantiation().activeStatementContext() != null) {
            if (svInst.getContextInstantiation().program() != null) {
                var prog = svInst.getContextInstantiation().program();
                var cols = new JavaASTCollector(prog, ProgramVariable.class);
                cols.start();
                for (var node : cols.getNodes()) {
                    var pv = (ProgramVariable) node;
                    targetVariables.put(pv.name().toString(), pv);
                }
            }
        }
        if (pe instanceof LoopStatement loop) {
            if (services.getSpecificationStore().getLoopInvariant(loop) == null) {
                sourceInvariant = activeLoopInvariant(svInst, services);
                if (sourceInvariant == null) {
                    sourceInvariant = findSourceLoopInvariant(loop, svInst, services);
                }
            } else {
                // Enhanced-for elimination can attach an invariant whose terms still refer to
                // the source array variable. Remember that variable so the for-to-while
                // remapping can translate it to the generated array copy.
                var enhancedForInvariant = sourceEnhancedForInvariant(svInst, services);
                if (enhancedForInvariant != null
                        && enhancedForInvariant.getLoop() instanceof EnhancedFor ef
                        && ef.getGuardExpression() instanceof ProgramVariable pv) {
                    arraySource = pv;
                }
            }
        }
        Set<String> parameterNames = new LinkedHashSet<>();
        String methodName = null;
        var context = svInst.getContextInstantiation();
        if (context != null && context.activeStatementContext() != null) {
            var method = context.activeStatementContext().getMethodContext();
            if (method != null) {
                methodName = method.getName();
                for (var parameter : method.getParameters()) {
                    parameterNames.add(parameter.getVariableSpecification().getProgramVariable()
                            .name().toString());
                }
            }
        }
        WhileLoopTransformation w = new ForToWhileTransformation(pe,
            (ProgramElementName) svInst.getInstantiation(outerLabel),
            (ProgramElementName) svInst.getInstantiation(innerLabel), services, sourceInvariant,
            targetVariables, arraySource, parameterNames, methodName);

        w.start();
        return new ProgramElement[] { w.result() };
    }

    /**
     * return a list of the SV that are relevant to this UnwindLoop
     *
     * @param svInst the instantiations so far - ignored
     * @return a list of 0 to 2 schema variables (outer/inner label)
     */
    @Override
    public ImmutableList<SchemaVariable> neededInstantiations(SVInstantiations svInst) {
        ImmutableList<SchemaVariable> ret = ImmutableList.nil();

        if (innerLabel != null) {
            ret = ret.prepend(innerLabel);
        }

        if (outerLabel != null) {
            ret = ret.prepend(outerLabel);
        }

        return ret;
    }
}
