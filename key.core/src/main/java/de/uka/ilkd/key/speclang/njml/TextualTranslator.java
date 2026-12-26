/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.speclang.njml;

import java.util.ArrayList;
import java.util.List;
import java.util.Objects;

import de.uka.ilkd.key.java.transformations.pipeline.JMLTransformer;
import de.uka.ilkd.key.ldt.HeapLDT;
import de.uka.ilkd.key.logic.label.OriginTermLabel;
import de.uka.ilkd.key.nparser.KeyAst;
import de.uka.ilkd.key.speclang.jml.pretranslation.*;

import org.key_project.logic.Name;
import org.key_project.util.collection.ImmutableList;

import org.antlr.v4.runtime.ParserRuleContext;
import org.antlr.v4.runtime.Token;
import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;

import static de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLLoopSpec.ClauseHd.INVARIANT;
import static de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLLoopSpec.ClauseHd.INVARIANT_FREE;
import static de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLSpecCase.Clause.*;
import static de.uka.ilkd.key.speclang.jml.pretranslation.TextualJMLSpecCase.ClauseHd.*;
import static de.uka.ilkd.key.speclang.njml.Translator.raiseError;

/**
 * Helper class for the {@link PreParser} {@link JMLTransformer} that translates a token stream
 * (represented by {@link JmlParser}'s inner classes) to a list of {@link TextualJMLConstruct}s.
 * The list can be retrieved after parsing from {@link #constructs}.
 *
 * <p>
 * In addition, any dangling modifiers at the end of the stream are in {@link #mods}. The PreParser
 * turns these
 * into a {@link TextualJMLModifierList} construct,
 * which is then attached to the appropriate element by the {@link JMLTransformer}.
 */
@NullMarked
// NullAway: the parser visitor must be able to return {@code null} for absent/unmatched
// constructs, but a @Nullable type argument cannot be expressed because the (generated)
// JmlParserBaseVisitor's type variable has no @Nullable upper bound
@SuppressWarnings({ "NullAway", "argument.type.incompatible", "dereference.of.nullable",
    "return.type.incompatible" })
class TextualTranslator extends JmlParserBaseVisitor<@Nullable Object> {

    private final boolean attachOriginLabel;

    public ImmutableList<TextualJMLConstruct> constructs = ImmutableList.nil();
    public ImmutableList<JMLModifier> mods = ImmutableList.nil();
    /** The parse trees of the modifiers in {@link #mods} that {@link #visitModifier} appended. */
    public final List<JmlParser.ModifierContext> modContexts = new ArrayList<>();
    private @Nullable TextualJMLSpecCase methodContract;
    private @Nullable TextualJMLLoopSpec loopContract;

    /**
     * Translates a token to a JMLModifier
     *
     * @param token
     *        the token
     * @return the modifier
     */
    public static @Nullable JMLModifier modifierFromToken(@Nullable Token token) {
        if (token == null) {
            return null;
        }

        return switch (token.getType()) {
            case JmlLexer.ABSTRACT -> JMLModifier.ABSTRACT;
            case JmlLexer.FINAL -> JMLModifier.FINAL;
            case JmlLexer.GHOST -> JMLModifier.GHOST;
            case JmlLexer.HELPER -> JMLModifier.HELPER;
            case JmlLexer.INSTANCE -> JMLModifier.INSTANCE;
            case JmlLexer.MODEL -> JMLModifier.MODEL;
            case JmlLexer.NON_NULL -> JMLModifier.NON_NULL;
            case JmlLexer.NULLABLE -> JMLModifier.NULLABLE;
            case JmlLexer.NULLABLE_BY_DEFAULT -> JMLModifier.NULLABLE_BY_DEFAULT;
            case JmlLexer.PRIVATE -> JMLModifier.PRIVATE;
            case JmlLexer.PROTECTED -> JMLModifier.PROTECTED;
            case JmlLexer.PUBLIC -> JMLModifier.PUBLIC;
            case JmlLexer.PURE -> JMLModifier.PURE;
            case JmlLexer.STRICTLY_PURE -> JMLModifier.STRICTLY_PURE;
            case JmlLexer.SPEC_PROTECTED -> JMLModifier.SPEC_PROTECTED;
            case JmlLexer.SPEC_PUBLIC -> JMLModifier.SPEC_PUBLIC;
            case JmlLexer.STATIC -> JMLModifier.STATIC;
            case JmlLexer.TWO_STATE -> JMLModifier.TWO_STATE;
            case JmlLexer.NO_STATE -> JMLModifier.NO_STATE;
            case JmlLexer.SPEC_JAVA_MATH -> JMLModifier.SPEC_JAVA_MATH;
            case JmlLexer.SPEC_SAFE_MATH -> JMLModifier.SPEC_SAFE_MATH;
            case JmlLexer.SPEC_BIGINT_MATH -> JMLModifier.SPEC_BIGINT_MATH;
            case JmlLexer.CODE_JAVA_MATH -> JMLModifier.CODE_JAVA_MATH;
            case JmlLexer.CODE_SAFE_MATH -> JMLModifier.CODE_SAFE_MATH;
            case JmlLexer.CODE_BIGINT_MATH -> JMLModifier.CODE_BIGINT_MATH;
            default -> throw new IllegalStateException("Illegal token is given");
        };
    }

    public TextualTranslator(boolean attachOriginLabel) {
        this.attachOriginLabel = attachOriginLabel;
    }

    /**
     * Adds the construct to our list.
     * Then resets the collected modifiers and the current contract, so that we don't accidentally
     * keep
     * any state from the construct when parsing the next construct.
     *
     * You usually want to use this method instead of calling {@code constructs.append(construct)}
     * directly.
     *
     * @param construct
     */
    protected void finishConstruct(TextualJMLConstruct construct) {
        constructs = constructs.append(construct);
        mods = ImmutableList.nil();
        methodContract = null;
        loopContract = null;
    }

    @Override
    public @Nullable Object visitModifier(JmlParser.ModifierContext ctx) {
        if (mods.isEmpty()) {
            modContexts.clear();
        }
        mods = mods.append(Objects.requireNonNull(modifierFromToken(ctx.mod),
            "unrecognized modifier token"));
        modContexts.add(ctx);
        return null;
    }

    @Override
    public @Nullable Object visitMethodlevel_comment(JmlParser.Methodlevel_commentContext ctx) {
        return super.visitMethodlevel_comment(ctx);
    }

    @Override
    public @Nullable Object visitSpec_case(JmlParser.Spec_caseContext ctx) {
        // read contract modifier and behavior ID
        if (ctx.modifiers() != null) {
            for (JmlParser.ModifierContext mod : ctx.modifiers().modifier()) {
                mods = mods.append(Objects.requireNonNull(modifierFromToken(mod.mod),
                    "unrecognized modifier token"));
            }
        }
        Behavior behaviour = getBehavior(ctx.behavior);

        methodContract = new TextualJMLSpecCase(mods, behaviour);
        loopContract = null;
        constructs = constructs.append(methodContract);
        accept(ctx.spec_body());
        methodContract = null;
        mods = ImmutableList.nil();
        return null;
    }

    private Behavior getBehavior(@Nullable Token behavior) {
        if (behavior == null) {
            return Behavior.NONE; // lightweight specification
        }
        return switch (behavior.getType()) {
            case JmlLexer.BEHAVIOR -> Behavior.BEHAVIOR;
            case JmlLexer.NORMAL_BEHAVIOR -> Behavior.NORMAL_BEHAVIOR;
            case JmlLexer.BREAK_BEHAVIOR -> Behavior.BREAK_BEHAVIOR;
            case JmlLexer.EXCEPTIONAL_BEHAVIOUR -> Behavior.EXCEPTIONAL_BEHAVIOR;
            case JmlLexer.MODEL_BEHAVIOUR -> Behavior.MODEL_BEHAVIOR;
            case JmlLexer.RETURN_BEHAVIOR -> Behavior.RETURN_BEHAVIOR;
            case JmlLexer.CONTINUE_BEHAVIOR -> Behavior.CONTINUE_BEHAVIOR;
            default -> throw new IllegalStateException("No behavior is given");
        };
    }

    /**
     * Translates a (possibly nested) specification body.
     * <p>
     * JML allows a specification case to be nested: the clauses before the nesting are shared by
     * all nested cases, and the bare outer case is not a specification case of its own. Each
     * nested body therefore gets a copy of the clauses collected so far and the outer construct is
     * dropped again (see issue #220).
     */
    @Override
    public @Nullable Object visitSpec_body(JmlParser.Spec_bodyContext ctx) {
        acceptAll(ctx.a);
        if (ctx.NEST_START() != null) {
            final TextualJMLSpecCase base = methodContract;
            assert base != null;

            // the bare outer case is not a contract, its clauses go to the nested cases
            if (!constructs.isEmpty() && constructs.skip(constructs.size() - 1).head() == base) {
                constructs = constructs.take(constructs.size() - 1);
            }

            if (!ctx.inner.isEmpty()) {
                methodContract = base.copy();
                constructs = constructs.append(methodContract);
                acceptAll(ctx.inner);
            }

            for (JmlParser.Spec_bodyContext it : ctx.spec_body()) {
                methodContract = base.copy();
                constructs = constructs.append(methodContract);
                accept(it);
            }
        }
        return null;
    }

    @Override
    public Name[] visitTargetHeap(JmlParser.@Nullable TargetHeapContext ctx) {
        if (ctx == null || ctx.SPECIAL_IDENT().isEmpty()) {
            return new Name[] { HeapLDT.BASE_HEAP_NAME };
        }
        Name[] heaps = new Name[ctx.SPECIAL_IDENT().size()];
        for (int i = 0; i < ctx.SPECIAL_IDENT().size(); i++) {
            String t = ctx.SPECIAL_IDENT(i).getText();
            heaps[i] = new Name(t.substring(1, t.length() - 1));
        }
        return heaps;
    }

    @Override
    public @Nullable Object visitEnsures_clause(JmlParser.Ensures_clauseContext ctx) {
        final TextualJMLSpecCase methodContract = Objects.requireNonNull(this.methodContract,
            "clause used outside of a method contract");
        Name[] heaps = visitTargetHeap(ctx.targetHeap());
        final boolean isFree = ctx.ENSURES().getText().endsWith("_free");
        final LabeledParserRuleContext ctx2 =
            LabeledParserRuleContext.createLabeledParserRuleContext(ctx,
                isFree ? OriginTermLabel.SpecType.ENSURES_FREE : OriginTermLabel.SpecType.ENSURES,
                attachOriginLabel);
        for (Name heap : heaps) {
            methodContract.addClause(isFree ? ENSURES_FREE : ENSURES, heap, ctx2);
        }
        return null;
    }

    @Override
    public @Nullable Object visitRequires_clause(JmlParser.Requires_clauseContext ctx) {
        final TextualJMLSpecCase methodContract = Objects.requireNonNull(this.methodContract,
            "clause used outside of a method contract");
        Name[] heaps = visitTargetHeap(ctx.targetHeap());
        for (Name heap : heaps) {
            final boolean isFree = ctx.REQUIRES().getText().endsWith("_free");

            LabeledParserRuleContext ctx2 =
                LabeledParserRuleContext.createLabeledParserRuleContext(ctx,
                    isFree ? OriginTermLabel.SpecType.REQUIRES_FREE
                            : OriginTermLabel.SpecType.REQUIRES,
                    attachOriginLabel);

            methodContract.addClause(isFree ? REQUIRES_FREE : REQUIRES, heap, ctx2);
        }
        return null;
    }

    @Override
    public @Nullable Object visitMeasured_by_clause(JmlParser.Measured_by_clauseContext ctx) {
        final TextualJMLSpecCase methodContract = Objects.requireNonNull(this.methodContract,
            "clause used outside of a method contract");
        methodContract.addClause(MEASURED_BY,
            LabeledParserRuleContext.createLabeledParserRuleContext(ctx,
                OriginTermLabel.SpecType.MEASURED_BY, attachOriginLabel));
        return null;
    }

    @Override
    public @Nullable Object visitCaptures_clause(JmlParser.Captures_clauseContext ctx) {
        raiseError("Captures clauses are not supported by KeY.", ctx);
        return null;
    }

    @Override
    public @Nullable Object visitDiverges_clause(JmlParser.Diverges_clauseContext ctx) {
        final TextualJMLSpecCase methodContract = Objects.requireNonNull(this.methodContract,
            "clause used outside of a method contract");
        methodContract.addClause(DIVERGES, ctx);
        return null;
    }

    @Override
    public @Nullable Object visitWorking_space_clause(JmlParser.Working_space_clauseContext ctx) {
        raiseError("working space clauses are not supported by KeY.", ctx);
        return null;
    }

    @Override
    public @Nullable Object visitDuration_clause(JmlParser.Duration_clauseContext ctx) {
        raiseError("Duration clauses are not supported by KeY.", ctx);
        return null;
    }

    @Override
    public @Nullable Object visitWhen_clause(JmlParser.When_clauseContext ctx) {
        raiseError("When clauses are not supported by KeY.", ctx);
        return null;
    }

    @Override
    public Object visitAccessible_clause(JmlParser.Accessible_clauseContext ctx) {
        assert methodContract != null;
        Name[] heaps = visitTargetHeap(ctx.targetHeap());
        final LabeledParserRuleContext ctx2 =
            LabeledParserRuleContext.createLabeledParserRuleContext(ctx,
                OriginTermLabel.SpecType.ACCESSIBLE, attachOriginLabel);
        for (Name heap : heaps) {
            methodContract.addClause(ACCESSIBLE, heap, ctx2);
        }
        return null;
    }

    @Override
    public Object visitDepends_clause(JmlParser.Depends_clauseContext ctx) {
        Name[] heaps = visitTargetHeap(ctx.targetHeap());
        final LabeledParserRuleContext ctx2 =
            LabeledParserRuleContext.createLabeledParserRuleContext(ctx,
                OriginTermLabel.SpecType.ACCESSIBLE, attachOriginLabel);
        for (Name heap : heaps) {
            TextualJMLDepends d = new TextualJMLDepends(mods, heaps, ctx2);
            finishConstruct(d);
        }
        return null;
    }

    @Override
    public @Nullable Object visitAssignable_clause(JmlParser.Assignable_clauseContext ctx) {
        Name[] heaps = visitTargetHeap(ctx.targetHeap());
        final boolean isFree =
            ctx.ASSIGNABLE() != null && ctx.ASSIGNABLE().getText().endsWith("_free");
        final LabeledParserRuleContext ctx2 =
            LabeledParserRuleContext.createLabeledParserRuleContext(ctx, isFree
                    ? OriginTermLabel.SpecType.ASSIGNABLE_FREE
                    : OriginTermLabel.SpecType.ASSIGNABLE,
                attachOriginLabel);
        for (Name heap : heaps) {
            if (methodContract != null) {
                methodContract.addClause(isFree ? ASSIGNABLE_FREE : ASSIGNABLE, heap, ctx2);
            }
            if (loopContract != null) {
                loopContract.addClause(
                    isFree ? TextualJMLLoopSpec.ClauseHd.ASSIGNABLE_FREE
                            : TextualJMLLoopSpec.ClauseHd.ASSIGNABLE,
                    heap, ctx2);
            }
        }
        return null;
    }

    @Override
    public @Nullable Object visitLoop_assignable_clause(
            JmlParser.Loop_assignable_clauseContext ctx) {
        Name[] heaps = visitTargetHeap(ctx.targetHeap());
        final boolean isFree =
            (ctx.LOOP_ASSIGNABLE() != null && ctx.LOOP_ASSIGNABLE().getText().endsWith("_free"))
                    || (ctx.ASSIGNABLE() != null && ctx.ASSIGNABLE().getText().endsWith("_free"));
        final LabeledParserRuleContext ctx2 =
            LabeledParserRuleContext.createLabeledParserRuleContext(ctx, isFree
                    ? OriginTermLabel.SpecType.ASSIGNABLE_FREE
                    : OriginTermLabel.SpecType.ASSIGNABLE,
                attachOriginLabel);
        for (Name heap : heaps) {
            if (loopContract != null) {
                loopContract.addClause(
                    isFree ? TextualJMLLoopSpec.ClauseHd.ASSIGNABLE_FREE
                            : TextualJMLLoopSpec.ClauseHd.ASSIGNABLE,
                    heap, ctx2);
            }
        }
        return null;
    }

    @Override
    public @Nullable Object visitVariant_function(JmlParser.Variant_functionContext ctx) {
        final LabeledParserRuleContext ctx2 =
            LabeledParserRuleContext.createLabeledParserRuleContext(ctx,
                OriginTermLabel.SpecType.DECREASES, attachOriginLabel);
        if (loopContract != null) {
            loopContract.setVariant(ctx2);
        } else {
            final TextualJMLSpecCase methodContract = Objects.requireNonNull(this.methodContract,
                "clause used outside of a method contract");
            methodContract.addClause(DECREASES, ctx2);
        }
        return null;
    }

    @Override
    public @Nullable Object visitInitially_clause(JmlParser.Initially_clauseContext ctx) {
        TextualJMLInitially initially =
            new TextualJMLInitially(mods, new LabeledParserRuleContext(ctx));
        finishConstruct(initially);
        return null;
    }

    @Override
    public @Nullable Object visitRepresents_clause(JmlParser.Represents_clauseContext ctx) {
        TextualJMLRepresents represents =
            new TextualJMLRepresents(mods, new LabeledParserRuleContext(ctx));
        finishConstruct(represents);
        return super.visitRepresents_clause(ctx);
    }

    @Override
    public @Nullable Object visitSeparates_clause(JmlParser.Separates_clauseContext ctx) {
        final TextualJMLSpecCase methodContract = Objects.requireNonNull(this.methodContract,
            "clause used outside of a method contract");
        methodContract.addClause(INFORMATION_FLOW, ctx);
        return null;
    }

    @Override
    public @Nullable Object visitLoop_separates_clause(JmlParser.Loop_separates_clauseContext ctx) {
        final TextualJMLLoopSpec loopContract = Objects.requireNonNull(this.loopContract,
            "clause used outside of a loop contract");
        loopContract.addClause(TextualJMLLoopSpec.ClauseHd.INFORMATION_FLOW,
            new LabeledParserRuleContext(ctx));
        return null;
    }

    @Override
    public @Nullable Object visitDetermines_clause(JmlParser.Determines_clauseContext ctx) {
        if (methodContract != null) {
            methodContract.addClause(INFORMATION_FLOW, ctx);
        } else if (loopContract != null) {
            loopContract.addClause(TextualJMLLoopSpec.ClauseHd.INFORMATION_FLOW,
                HeapLDT.BASE_HEAP_NAME, new LabeledParserRuleContext(ctx));
        }
        return null;
    }

    @Override
    public @Nullable Object visitLoop_determines_clause(
            JmlParser.Loop_determines_clauseContext ctx) {
        raiseError("Loop determines clauses are not supported by KeY.", ctx);
        return null;
    }

    @Override
    public @Nullable Object visitSignals_clause(JmlParser.Signals_clauseContext ctx) {
        final TextualJMLSpecCase methodContract = Objects.requireNonNull(this.methodContract,
            "clause used outside of a method contract");
        methodContract.addClause(SIGNALS,
            LabeledParserRuleContext.createLabeledParserRuleContext(ctx,
                OriginTermLabel.SpecType.SIGNALS, attachOriginLabel));
        return this;
    }

    @Override
    public @Nullable Object visitSignals_only_clause(JmlParser.Signals_only_clauseContext ctx) {
        final TextualJMLSpecCase methodContract = Objects.requireNonNull(this.methodContract,
            "clause used outside of a method contract");
        methodContract.addClause(SIGNALS_ONLY,
            LabeledParserRuleContext.createLabeledParserRuleContext(ctx,
                OriginTermLabel.SpecType.SIGNALS_ONLY, attachOriginLabel));
        return null;
    }

    @Override
    public @Nullable Object visitBreaks_clause(JmlParser.Breaks_clauseContext ctx) {
        final TextualJMLSpecCase methodContract = Objects.requireNonNull(this.methodContract,
            "clause used outside of a method contract");
        methodContract.addClause(BREAKS,
            LabeledParserRuleContext.createLabeledParserRuleContext(ctx,
                OriginTermLabel.SpecType.BREAKS, attachOriginLabel));
        return null;
    }

    @Override
    public @Nullable Object visitContinues_clause(JmlParser.Continues_clauseContext ctx) {
        final TextualJMLSpecCase methodContract = Objects.requireNonNull(this.methodContract,
            "clause used outside of a method contract");
        methodContract.addClause(CONTINUES,
            LabeledParserRuleContext.createLabeledParserRuleContext(ctx,
                OriginTermLabel.SpecType.CONTINUES, attachOriginLabel));
        return null;
    }

    @Override
    public @Nullable Object visitReturns_clause(JmlParser.Returns_clauseContext ctx) {
        final TextualJMLSpecCase methodContract = Objects.requireNonNull(this.methodContract,
            "clause used outside of a method contract");
        methodContract.addClause(RETURNS,
            LabeledParserRuleContext.createLabeledParserRuleContext(ctx,
                OriginTermLabel.SpecType.RETURNS, attachOriginLabel));
        return null;
    }

    @Override
    public @Nullable Object visitName_clause(JmlParser.Name_clauseContext ctx) {
        raiseError("Name clauses are not supported by KeY.", ctx);
        return null;
    }

    private void acceptAll(Iterable<? extends ParserRuleContext> ctxs) {
        for (ParserRuleContext ctx : ctxs) {
            accept(ctx);
        }
    }

    @SuppressWarnings({ "NullAway", "return.type.incompatible", "unchecked" })
    // NullAway: generic helper must be able to return null for absent (nullable) contexts
    private <T> T accept(@Nullable ParserRuleContext ctx) {
        if (ctx == null) {
            return null;
        }
        return (T) ctx.accept(this);
    }

    @Override
    public @Nullable Object visitMethodlevel_element(JmlParser.Methodlevel_elementContext ctx) {
        return super.visitMethodlevel_element(ctx);
    }

    @Override
    public @Nullable Object visitModifiers(JmlParser.ModifiersContext ctx) {
        return super.visitModifiers(ctx);
    }

    @Override
    public @Nullable Object visitClass_invariant(JmlParser.Class_invariantContext ctx) {
        final boolean isFree = ctx.INVARIANT().getText().endsWith("_free");
        TextualJMLClassInv inv = new TextualJMLClassInv(mods, ctx, isFree);
        finishConstruct(inv);
        return null;
    }

    @Override
    public @Nullable Object visitClass_axiom(JmlParser.Class_axiomContext ctx) {
        TextualJMLClassAxiom inv =
            new TextualJMLClassAxiom(mods, new LabeledParserRuleContext(ctx));
        finishConstruct(inv);
        return null;
    }


    @Override
    public @Nullable Object visitField_declaration(JmlParser.Field_declarationContext ctx) {
        assert !mods.isEmpty();
        // one declaration may declare several fields: `model int a, b;`
        for (JmlParser.DeclaratorContext declarator : ctx.declarator()) {
            constructs = constructs.append(new TextualJMLFieldDecl(mods, ctx, declarator));
        }
        mods = ImmutableList.nil();
        methodContract = null;
        loopContract = null;
        return null;
    }


    @Override
    public @Nullable Object visitMethod_declaration(JmlParser.Method_declarationContext ctx) {
        TextualJMLMethodDecl decl = new TextualJMLMethodDecl(mods, ctx);
        finishConstruct(decl);
        return null;
    }

    @Override
    public @Nullable Object visitSet_statement(JmlParser.Set_statementContext ctx) {
        TextualJMLSetStatement inv = new TextualJMLSetStatement(mods, ctx);
        finishConstruct(inv);
        return null;
    }

    @Override
    public @Nullable Object visitLoop_specification(JmlParser.Loop_specificationContext ctx) {
        loopContract = new TextualJMLLoopSpec(mods);
        methodContract = null;
        super.visitLoop_specification(ctx);
        finishConstruct(loopContract);
        return null;
    }

    @Override
    public @Nullable Object visitMerge_point_statement(JmlParser.Merge_point_statementContext ctx) {
        TextualJMLMergePointDecl mergePointDecl = new TextualJMLMergePointDecl(mods, ctx);
        finishConstruct(mergePointDecl);
        return null;
    }

    @Override
    public @Nullable Object visitLoop_invariant(JmlParser.Loop_invariantContext ctx) {
        final TextualJMLLoopSpec loopContract = Objects.requireNonNull(this.loopContract,
            "clause used outside of a loop contract");
        final boolean isFree = ctx.LOOP_INVARIANT().getText().endsWith("_free");
        TextualJMLLoopSpec.ClauseHd type = isFree ? INVARIANT_FREE : INVARIANT;
        Name[] heaps = visitTargetHeap(ctx.targetHeap());
        for (Name heap : heaps) {
            loopContract.addClause(type, heap,
                LabeledParserRuleContext.createLabeledParserRuleContext(ctx,
                    isFree ? OriginTermLabel.SpecType.LOOP_INVARIANT_FREE
                            : OriginTermLabel.SpecType.LOOP_INVARIANT,
                    attachOriginLabel));
        }
        return null;
    }


    @Override
    public @Nullable Object visitAssume_statement(JmlParser.Assume_statementContext ctx) {
        TextualJMLAssertStatement b =
            new TextualJMLAssertStatement(TextualJMLAssertStatement.Kind.ASSUME,
                new KeyAst.Expression(ctx.expression()));
        finishConstruct(b);
        return null;
    }


    @Override
    public @Nullable Object visitAssert_statement(JmlParser.Assert_statementContext ctx) {
        TextualJMLAssertStatement b =
            new TextualJMLAssertStatement(TextualJMLAssertStatement.Kind.ASSERT,
                new KeyAst.Expression(ctx.expression()),
                KeyAst.JMLProofScript.fromContext(ctx.assertionProof()),
                ctx.label == null ? null : ctx.label.getText());
        finishConstruct(b);
        return null;
    }

    @Override
    public @Nullable Object visitBlock_specification(JmlParser.Block_specificationContext ctx) {
        accept(ctx.method_specification());
        return null;
    }

    @Override
    public @Nullable Object visitBlock_loop_specification(
            JmlParser.Block_loop_specificationContext ctx) {
        acceptAll(ctx.spec_case());
        for (TextualJMLConstruct construct : constructs) {
            construct.setLoopContract(true);
        }
        return null;
    }
}
