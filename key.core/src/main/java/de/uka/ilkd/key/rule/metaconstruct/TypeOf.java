/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.rule.metaconstruct;

import de.uka.ilkd.key.java.KeYJavaASTFactory;
import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.java.ast.ProgramElement;
import de.uka.ilkd.key.java.ast.abstraction.ArrayType;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.abstraction.PrimitiveType;
import de.uka.ilkd.key.java.ast.annotation.Annotation;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.ast.reference.ExecutionContext;
import de.uka.ilkd.key.java.ast.reference.TypeRef;
import de.uka.ilkd.key.rule.inst.SVInstantiations;

import org.key_project.util.collection.ImmutableList;

/**
 * Metaoperator that turns an expression or a type reference into a type reference for its type,
 * preserving array dimensions and annotations.
 */
@TransformerMeta(name = "#typeof")
public class TypeOf extends ProgramTransformer {

    /**
     * Creates the type-of metaoperator.
     *
     * @param pe the expression or type reference contained by the meta construct
     */
    public TypeOf(ProgramElement pe) {
        super("#typeof", pe);

    }

    @Override
    public ProgramElement[] transform(ProgramElement pe, Services services,
            SVInstantiations insts) {

        ExecutionContext ec = null;

        if (insts.getContextInstantiation() != null) {
            ec = insts.getContextInstantiation().activeStatementContext();
        }
        KeYJavaType kjt = null;
        ImmutableList<Annotation> annotations = null;
        if (pe instanceof Expression) {
            kjt = services.getTypeConverter().getKeYJavaType((Expression) pe, ec);
        } else {
            kjt = ((TypeRef) pe).getKeYJavaType();
            annotations = ((TypeRef) pe).getAnnotations();
        }

        annotations = annotations == null ? ImmutableList.of() : annotations;

        assert kjt != null;

        if (!(kjt.getJavaType() instanceof PrimitiveType)) {
            if (kjt.getJavaType() instanceof ArrayType) {
                return new ProgramElement[] { KeYJavaASTFactory.typeRef(kjt,
                    ((ArrayType) kjt.getJavaType()).getDimension(), annotations) };
            }
        }

        return new ProgramElement[] { KeYJavaASTFactory.typeRef(kjt, 0, annotations) };
    }

    @Override
    public ImmutableList<ProgramElement> getArguments() {
        return ImmutableList.of(body());
    }
}
