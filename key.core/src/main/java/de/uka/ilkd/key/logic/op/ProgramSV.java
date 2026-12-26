/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.logic.op;

import java.util.ArrayList;
import java.util.Objects;

import de.uka.ilkd.key.java.*;
import de.uka.ilkd.key.java.ast.*;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.annotation.Annotation;
import de.uka.ilkd.key.java.ast.declaration.*;
import de.uka.ilkd.key.java.ast.expression.Expression;
import de.uka.ilkd.key.java.ast.reference.ExecutionContext;
import de.uka.ilkd.key.java.ast.reference.PackageReference;
import de.uka.ilkd.key.java.ast.reference.ReferencePrefix;
import de.uka.ilkd.key.java.ast.reference.TypeReference;
import de.uka.ilkd.key.java.visitor.Visitor;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.ProgramConstruct;
import de.uka.ilkd.key.logic.ProgramElementName;
import de.uka.ilkd.key.logic.sort.ProgramSVSort;
import de.uka.ilkd.key.rule.MatchConditions;
import de.uka.ilkd.key.rule.inst.SVInstantiations;
import de.uka.ilkd.key.speclang.HeapContext;

import org.key_project.logic.Name;
import org.key_project.logic.SyntaxElement;
import org.key_project.logic.op.UpdateableOperator;
import org.key_project.util.collection.ImmutableList;
import org.key_project.util.collection.ImmutableListArray;
import org.key_project.util.parsing.Position;

import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

/**
 * Objects of this class are schema variables matching program constructs within modal operators.
 * The particular construct being matched is determined by the ProgramSVSort of the schema variable.
 */
@NullMarked
public final class ProgramSV extends JOperatorSV
        implements ProgramConstruct, UpdateableOperator {
    public static final Logger LOGGER = LoggerFactory.getLogger(ProgramSV.class);

    private static final ImmutableListArray<ProgramElement> EMPTY_LIST_INSTANTIATION =
        ImmutableList.asArray(new ProgramElement[0]);

    private final boolean isListSV;

    /**
     * creates a new SchemaVariable used as a placeholder for program constructs
     *
     * @param name the Name of the SchemaVariable allowed to match a list of program constructs
     */
    ProgramSV(Name name, ProgramSVSort s, boolean isListSV) {
        super(name, s, false, false);
        this.isListSV = isListSV;
    }

    public boolean isListSV() {
        return isListSV;
    }

    /**
     * @return comments if the schemavariable stands for programm construct and has comments
     *         attached to it (not supported yet)
     */
    @Override
    public Comment[] getComments() {
        return new Comment[0];
    }


    @Override
    public SourceElement getFirstElement() {
        return this;
    }

    @Override
    public SourceElement getFirstElementIncludingBlocks() {
        return getFirstElement();
    }

    @Override
    public SourceElement getLastElement() {
        return this;
    }

    @Override
    public Position getStartPosition() {
        return Position.UNDEFINED;
    }

    @Override
    public Position getEndPosition() {
        return Position.UNDEFINED;
    }

    @Override
    public PositionInfo getPositionInfo() {
        return PositionInfo.UNDEFINED;
    }

    @Override
    public @Nullable ReferencePrefix getReferencePrefix() {
        return null;
    }

    @Override
    public ImmutableList<Annotation> getAnnotations() {
        return ImmutableList.of();
    }

    @Override
    public int getDimensions() {
        return 0;
    }

    @Override
    public int getTypeReferenceCount() {
        return 0;
    }

    @Override
    public TypeReference getTypeReferenceAt(int index) {
        return this;
    }

    @Override
    public @Nullable PackageReference getPackageReference() {
        return null;
    }

    @Override
    public int getExpressionCount() {
        return 0;
    }

    /**
     * The overridden declaration requires a non-null return type, but this implementation may
     * legitimately return {@code null}; the difference is suppressed with a scoped key.
     */
    @SuppressWarnings("override.return.invalid")
    @Override
    public @Nullable Expression getExpressionAt(int index) {
        return null;
    }

    @Override
    public ProgramElement getChildAt(int index) {
        return this;
    }

    @Override
    public SyntaxElement getChild(int n) {
        throw new IndexOutOfBoundsException("ProgramSV " + this + " has no children");
    }

    @Override
    public int getChildCount() {
        return 0;
    }

    @Override
    public int getStatementCount() {
        return 0;
    }

    @Override
    public int size() {
        return 0;
    }

    @Override
    public ImmutableList<Expression> getUpdates() {
        return ImmutableList.nil();
    }

    @Override
    public ImmutableList<LoopInitializer> getInits() {
        return ImmutableList.nil();
    }

    @Override
    public Statement getStatementAt(int i) {
        return this;
    }

    @Override
    public ProgramElementName getProgramElementName() {
        return new ProgramElementName(toString());
    }

    @Override
    public String getName() {
        return name().toString();
    }

    @Override
    public void visit(Visitor v) {
        v.performActionOnSchemaVariable(this);
    }

    @Override
    public @Nullable KeYJavaType getKeYJavaType() {
        return null;
    }

    @Override
    public @Nullable KeYJavaType getKeYJavaType(Services javaServ) {
        return null;
    }

    @Override
    public @Nullable KeYJavaType getKeYJavaType(Services javaServ, @Nullable ExecutionContext ec) {
        return null;
    }

    /**
     * adds a found mapping from schema variable <code>var</code> to program element <code>pe</code>
     * and returns the updated match conditions or null if mapping is not possible because of
     * violating some variable condition
     *
     * @param pe the ProgramElement <code>var</code> is mapped to
     * @param matchCond the MatchConditions to be updated
     * @param services the Services provide access to the Java model
     * @return the updated match conditions including mapping <code>var</code> to <code>pe</code> or
     *         null if some variable condition would be hurt by the mapping
     */
    private @Nullable MatchConditions addProgramInstantiation(ProgramElement pe,
            @Nullable MatchConditions matchCond,
            Services services) {
        if (matchCond == null) {
            return null;
        }

        SVInstantiations insts = matchCond.getInstantiations();

        final Object foundInst = insts.getInstantiation(this);

        if (foundInst != null) {
            final Object newInst;
            if (foundInst instanceof JTerm) {
                newInst = services.getTypeConverter().convertToLogicElement(pe,
                    insts.getExecutionContext());
            } else {
                newInst = pe;
            }

            if (foundInst.equals(newInst)) {
                return matchCond;
            } else {
                return null;
            }
        }

        insts = insts.add(this, pe, services);
        return insts == null ? null : matchCond.setInstantiations(insts);
    }

    /**
     * adds a found mapping from schema variable <code>var</code> to the list of program elements
     * <code>list</code> and returns the updated match conditions or null if mapping is not possible
     * because of violating some variable condition
     *
     * @param list the ProgramList <code>var</code> is mapped to
     * @param matchCond the MatchConditions to be updated
     * @param services the Services provide access to the Java model
     * @return the updated match conditions including mapping <code>var</code> to <code>list</code>
     *         or null if some variable condition would be hurt by the mapping
     */
    @SuppressWarnings("unchecked") // the stored instantiation was put with this schema variable's
    // element type; the runtime element type of insts cannot be checked statically
    private @Nullable MatchConditions addProgramInstantiation(ImmutableList<ProgramElement> list,
            MatchConditions matchCond,
            Services services) {
        if (matchCond == null) {
            return null;
        }

        SVInstantiations insts = matchCond.getInstantiations();
        final var pl = (ImmutableList<ProgramElement>) insts.getInstantiation(this);
        if (pl != null) {
            if (pl.equals(list)) {
                return matchCond;
            } else {
                return null;
            }
        }

        insts = insts.add(this, list, ProgramElement.class, services);
        return insts == null ? null : matchCond.setInstantiations(insts);
    }

    private @Nullable MatchConditions matchListSV(SourceData source, MatchConditions matchCond) {
        final Services services = source.getServices();
        ProgramElement src = source.getSource();

        if (src == null) {
            return addProgramInstantiation(EMPTY_LIST_INSTANTIATION, matchCond, services);
        }

        SVInstantiations instantiations = matchCond.getInstantiations();

        final ExecutionContext ec = instantiations.getExecutionContext();

        final ArrayList<ProgramElement> matchedElements =
            new ArrayList<>();

        while (src != null) {
            if (!check(src, ec, services)) {
                break;
            }
            matchedElements.add(src);
            source.next();
            src = source.getSource();
        }

        return addProgramInstantiation(ImmutableList.fromList(matchedElements), matchCond,
            services);
    }

    /**
     * returns true, if the given SchemaVariable can stand for the ProgramElement
     *
     * @param match the ProgramElement to be matched
     * @param services the Services object encapsulating information about the java datastructures
     *        like (static)types etc.
     * @return true if the SchemaVariable can stand for the given element
     */
    private boolean check(@Nullable ProgramElement match, @Nullable ExecutionContext ec,
            Services services) {
        if (match == null) {
            return false;
        }
        // the execution context may be absent (e.g. matching outside an enclosing program);
        // canStandFor does not require it
        return ((ProgramSVSort) sort()).canStandFor(match, ec, services);
    }

    @Override
    public @Nullable MatchConditions match(SourceData source, MatchConditions matchCond) {
        if (isListSV()) {
            return matchListSV(source, matchCond);
        }

        final Services services = source.getServices();
        final ProgramElement src = source.getSource();

        final SVInstantiations instantiations = matchCond.getInstantiations();

        final ExecutionContext ec = instantiations.getExecutionContext();

        if (!check(src, ec, services)) {
            return null;
        }

        final Object instant = instantiations.getInstantiation(this);
        if (instant == null || instant.equals(src)
                || (instant instanceof JTerm && ((JTerm) instant).op().equals(src))) {

            final @Nullable MatchConditions newMatchCond = addProgramInstantiation(
                Objects.requireNonNull(src, "no matched program element"), matchCond,
                services);

            if (newMatchCond == null) {
                // FAILED due to incompatibility with already found matchings
                // (e.g. generic sorts)
                return null;
            }
            matchCond = newMatchCond;
        } else {
            LOGGER.debug("Match failed: Former match of "
                + " SchemaVariable incompatible with " + " the current match.");
            return null; // FAILED mismatch
        }
        source.next();
        return matchCond;
    }

    @Override
    @SuppressWarnings({ "NullAway", "return.type.incompatible" }) // null means "not applicable"
                                                                  // here
    public MethodDeclaration getMethodDeclaration() {
        return null;
    }

    @Override
    public @Nullable KeYJavaType getParameterType(int i) {
        return null;
    }

    @Override
    public @Nullable StatementBlock getBody() {
        return null;
    }

    @Override
    public boolean isConstructor() {
        return false;
    }

    @Override
    public boolean isModel() {
        return false;
    }

    @Override
    public int getStateCount() {
        return 1;
    }

    @Override
    public int getHeapCount(Services services) {
        return HeapContext.getModifiableHeaps(services, false).size();
    }

    @Override
    public boolean isVoid() {
        return false;
    }

    @Override
    public @Nullable KeYJavaType getReturnType() {
        return null;
    }

    @Override
    public String getUniqueName() {
        return sort().declarationString() + " " + name();
    }

    @Override
    public @Nullable String getFullName() {
        return null;
    }

    @Override
    public boolean isAbstract() {
        return false;
    }

    @Override
    public boolean isImplicit() {
        return false;
    }

    @Override
    public boolean isNative() {
        return false;
    }

    @Override
    public boolean isFinal() {
        return false;
    }

    @Override
    public boolean isSynchronized() {
        return false;
    }

    @Override
    public @Nullable Throws getThrown() {
        return null;
    }

    @Override
    public @Nullable ParameterDeclaration getParameterDeclarationAt(int index) {
        return null;
    }

    @Override
    public @Nullable VariableSpecification getVariableSpecification(int index) {
        return null;
    }

    @Override
    public int getParameterDeclarationCount() {
        return 0;
    }

    @Override
    public ImmutableList<ParameterDeclaration> getParameters() {
        return ImmutableList.nil();
    }

    @Override
    public @Nullable ImmutableList<LocationVariable> collectParameters() {
        return null;
    }

    @Override
    public boolean isPrivate() {
        return false;
    }

    @Override
    public boolean isProtected() {
        return false;
    }

    @Override
    public boolean isPublic() {
        return false;
    }

    @Override
    public boolean isStatic() {
        return false;
    }

    @Override
    public boolean isStrictFp() {
        return false;
    }

    @Override
    public ImmutableList<Modifier> getModifiers() {
        return ImmutableList.nil();
    }

    @Override
    public ImmutableList<KeYJavaType> getParamTypes() {
        return ImmutableList.nil();
    }

    @Override
    public @Nullable KeYJavaType getType() {
        return null;
    }

    @Override
    public @Nullable KeYJavaType getContainerType() {
        return null;
    }

    @Override
    public int getNumParams() {
        return 0;
    }

    @Override
    public @Nullable KeYJavaType getParamType(int i) {
        return null;
    }

    @Override
    public @Nullable TypeReference getTypeReference() {
        return null;
    }

    @Override
    public @Nullable IProgramMethod getMethodContext() {
        return null;
    }

    @Override
    public @Nullable ReferencePrefix getRuntimeInstance() {
        return null;
    }
}
