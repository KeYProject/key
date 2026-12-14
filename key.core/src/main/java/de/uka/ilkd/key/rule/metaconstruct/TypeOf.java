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

import org.jspecify.annotations.NullMarked;

@TransformerMeta(name = "#typeof")
@NullMarked
public class TypeOf extends ProgramTransformer {

    /**
     * creates a typeof ProgramTransformer
     *
     * @param pe the instance of expression contained by the meta construct
     */
    public TypeOf(ProgramElement pe) {
        super("#typeof", pe);

    }

    @Override
    // EISOP: this legacy code path carries null in slots declared non-null
    @SuppressWarnings("dereference.of.nullable")
    public ProgramElement[] transform(ProgramElement pe, Services services,
            SVInstantiations insts) {

        ExecutionContext ec = null;

        if (insts.getContextInstantiation() != null) {
            ec = insts.getContextInstantiation().activeStatementContext();
        }
        KeYJavaType kjt = null;
        ImmutableList<Annotation> annotations = null;
        if (pe instanceof Expression) {
            kjt = services.getTypeConverter().getKeYJavaType((Expression) pe,
                java.util.Objects.requireNonNull(ec));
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
