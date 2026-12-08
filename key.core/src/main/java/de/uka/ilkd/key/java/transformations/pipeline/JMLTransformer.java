/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.transformations.pipeline;

import java.net.URI;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Comparator;
import java.util.EnumSet;
import java.util.List;
import java.util.Set;

import de.uka.ilkd.key.java.loader.CompilationUnitMerger;
import de.uka.ilkd.key.java.loader.JmlScope;
import de.uka.ilkd.key.java.transformations.MarkerStatementHelper;
import de.uka.ilkd.key.settings.ProofIndependentSettings;
import de.uka.ilkd.key.speclang.jml.pretranslation.JMLModifier;
import de.uka.ilkd.key.speclang.njml.JmlFacade;
import de.uka.ilkd.key.speclang.njml.JmlProofScriptSupport;
import de.uka.ilkd.key.util.parsing.BuildingExceptions;
import de.uka.ilkd.key.util.parsing.BuildingIssue;

import org.key_project.util.collection.ImmutableList;
import org.key_project.util.parsing.Position;

import com.github.javaparser.StaticJavaParser;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.DataKey;
import com.github.javaparser.ast.Modifier;
import com.github.javaparser.ast.Node;
import com.github.javaparser.ast.NodeList;
import com.github.javaparser.ast.body.BodyDeclaration;
import com.github.javaparser.ast.body.CallableDeclaration;
import com.github.javaparser.ast.body.ClassOrInterfaceDeclaration;
import com.github.javaparser.ast.body.ConstructorDeclaration;
import com.github.javaparser.ast.body.FieldDeclaration;
import com.github.javaparser.ast.body.InitializerDeclaration;
import com.github.javaparser.ast.body.MethodDeclaration;
import com.github.javaparser.ast.body.Parameter;
import com.github.javaparser.ast.body.TypeDeclaration;
import com.github.javaparser.ast.body.VariableDeclarator;
import com.github.javaparser.ast.expr.AssignExpr;
import com.github.javaparser.ast.expr.NameExpr;
import com.github.javaparser.ast.expr.StringLiteralExpr;
import com.github.javaparser.ast.expr.VariableDeclarationExpr;
import com.github.javaparser.ast.jml.body.JmlClassLevelDeclaration;
import com.github.javaparser.ast.jml.body.JmlFieldDeclaration;
import com.github.javaparser.ast.jml.body.JmlLemmaDeclaration;
import com.github.javaparser.ast.jml.body.JmlMethodDeclaration;
import com.github.javaparser.ast.jml.doc.JmlDoc;
import com.github.javaparser.ast.jml.doc.JmlDocDeclaration;
import com.github.javaparser.ast.jml.doc.JmlDocStmt;
import com.github.javaparser.ast.jml.stmt.JmlExpressionStmt;
import com.github.javaparser.ast.jml.stmt.JmlExpressionStmt.JmlStmtKind;
import com.github.javaparser.ast.jml.stmt.JmlGhostStmt;
import com.github.javaparser.ast.jml.stmt.JmlMergePointStmt;
import com.github.javaparser.ast.nodeTypes.NodeWithBody;
import com.github.javaparser.ast.nodeTypes.NodeWithModifiers;
import com.github.javaparser.ast.stmt.BlockStmt;
import com.github.javaparser.ast.stmt.IfStmt;
import com.github.javaparser.ast.stmt.LabeledStmt;
import com.github.javaparser.ast.stmt.Statement;
import com.github.javaparser.ast.type.ArrayType;
import com.github.javaparser.ast.type.ClassOrInterfaceType;
import com.github.javaparser.ast.type.PrimitiveType;
import com.github.javaparser.ast.type.Type;
import com.github.javaparser.resolution.UnsolvedSymbolException;
import org.jspecify.annotations.NonNull;
import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

import static de.uka.ilkd.key.java.transformations.MarkerStatementHelper.KEY_ASSERT;
import static de.uka.ilkd.key.java.transformations.MarkerStatementHelper.KEY_ASSIGN;
import static de.uka.ilkd.key.java.transformations.MarkerStatementHelper.KEY_REFINING_BLOCK;

/// JMLTransformer translates the JML annotation comments into the JML AST that is attached to
/// the Java AST nodes.
///
/// The actual JML parsing is done by JMLtk (see `JmlProcessor`): class-level contracts and
/// declarations, method-level statements (assert/assume/set, ghost variables) and loop
/// specifications are attached to the corresponding Java AST nodes directly. This transformer
/// only needs to
///
/// * re-process the bodies of (model) methods for method level JML statements,
/// * self-mark JML statements (`JmlExpressionStmt`, `JmlGhostStmt`)
/// so that the [de.uka.ilkd.key.java.loader.JP2KeYConverter] can recognize them.
///
/// The JMLtk wrapper declarations (`JmlMethodDeclaration`, `JmlFieldDeclaration`) and the class
/// level specifications (`JmlClassExprDeclaration`, `JmlRepresentsDeclaration`,
/// `JmlClassAccessibleDeclaration`) stay in the JMLtk type: the
/// [de.uka.ilkd.key.java.loader.JP2KeYConverter] converts the contained Java declarations and
/// the [de.uka.ilkd.key.speclang.jml.JMLSpecExtractor] reads the specifications directly from
/// the JMLtk AST via `KeYJPMapping`.
///
/// The removal of the raw `JmlDoc*` nodes is left to [JmlDocRemoval].
///
/// @author weigl
/// @author drodt
/// @author lanzinger
/// @author bubel
/// @author pfeifer
/// @author ulbrich
public final class JMLTransformer extends JavaTransformerAbstract {

    private static final Logger LOGGER = LoggerFactory.getLogger(JMLTransformer.class);

    public static final EnumSet<JMLModifier> JAVA_MODS =
        EnumSet.of(JMLModifier.ABSTRACT, JMLModifier.FINAL, JMLModifier.PRIVATE,
            JMLModifier.PROTECTED, JMLModifier.PUBLIC, JMLModifier.STATIC);

    /**
     * Data key for the {@link JmlMethodDeclaration}/{@link JmlFieldDeclaration} wrapper that the
     * pipeline unwraps from a (model) method or (ghost/model) field. The wrapper remains the
     * carrier of the parsed JML specification (contract, method definition); it is remembered
     * on the contained declaration so that the converter can register the reverse mapping and
     * the {@code JMLSpecExtractor} can read the specification back via {@code KeYJPMapping}.
     */
    public static final DataKey<JmlClassLevelDeclaration<?>> KEY_JML_WRAPPER = new DataKey<>() {
    };

    /// KEY for the parameter names that the specification cases of a method or constructor refer
    /// to. The merger of a Java file and a `.jml` file stores the names of the `.jml` declaration
    /// here. The merged declaration has the parameter names of the Java file.
    public static final DataKey<ImmutableList<String>> KEY_SPEC_PARAMETER_NAMES =
        new DataKey<>() {
        };

    /// KEY for the file that a JML comment or a JML modifier was read from, if it differs from
    /// the file of its compilation unit. The merger of a Java file and a `.jml` file stores the
    /// `.jml` file here for the JML comments and JML modifiers it inserts.
    public static final DataKey<URI> KEY_SOURCE_FILE = new DataKey<>() {
    };

    /// KEY for the fields of the `.jml` field declaration before which a JML comment stands, if
    /// the Java file declares these fields in another field declaration. The JML modifiers of the
    /// comment then do not apply to the Java field declaration.
    public static final DataKey<List<String>> KEY_FIELD_GROUP = new DataKey<>() {
    };

    /**
     * Class level "field-like" JML clauses that JMLtk represents as {@link JmlFieldDeclaration}
     * whose inner {@code FieldDeclaration} carries the keyword as a bogus type. The datagroup
     * family is not supported by KeY; unwrapping it would silently install a spurious field, so
     * these are rejected loudly. {@code repr} is the historical shorthand of
     * {@code represents}-style declarations and likewise must not become a field.
     */
    private static final Set<String> DATAGROUP_FAMILY = Set.of(
        "datagroup", "in_group", "maps_into", "monitors_for",
        "readable_if", "writable_if", "mapped_by", "repr");

    /**
     * Legacy, deprecated class level clauses that are accepted as drops ("deprecated crap").
     * They are removed without leaving a spurious field behind and without a guard.
     */
    private static final Set<String> LEGACY_DROPPED_TAGS = Set.of(
        "captures", "duration", "working_space");

    /**
     * Creates a transformation that adds JML specific elements, for example
     * ghost fields and model method declarations.
     *
     * @param services the CrossReferenceServiceConfiguration to access model
     *        information
     */
    public JMLTransformer(TransformationPipelineServices services) {
        super(services);
    }

    @Override
    public void apply(@NonNull CompilationUnit cu) {
        // abort if JML is disabled
        if (!ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings().isUseJML()) {
            return;
        }

        try {
            // JMLtk accepts more JML than KeY translates. Rewrite the supported element-quantifier
            // domains into KeY's classic index form first, then reject the constructs that have no
            // translation at all instead of dropping them silently (JMLTK_GAPS §26/§27).
            // Lower JML datatype declarations and eliminate \match/selectors first, then the
            // element quantifiers, and finally reject what KeY cannot translate at all.
            var datatypes =
                de.uka.ilkd.key.speclang.jml.translation.JmlDatatypes.collect(List.of(cu));
            JmlMatchElimination.eliminate(cu,
                de.uka.ilkd.key.speclang.jml.translation.JmlDatatypes
                        .constructorSelectors(datatypes));
            JmlElementQuantifiers.desugar(cu);
            JmlUnsupportedFeatureChecker.check(cu);

            for (TypeDeclaration<?> td : new ArrayList<>(cu.getTypes())) {
                transformType(td);
            }
        } catch (RuntimeException e) {
            // Wrap the exception into a runtime exception because recoder does
            // not allow otherwise. It will be unwrapped later ...
            throw e;
        }
    }

    /**
     * Transform all class level JML constructs of the given type declaration. JMLtk already
     * attached the parsed JML to the Java AST: contracts sit on {@code NodeWithContracts} nodes,
     * model/ghost methods and fields are wrapped in {@code JmlMethodDeclaration}/
     * {@code JmlFieldDeclaration} wrappers, and class level specifications are
     * {@code JmlClassExprDeclaration}/{@code JmlRepresentsDeclaration}/
     * {@code JmlClassAccessibleDeclaration} members of the type.
     * <p>
     * The wrapper declarations are unwrapped into their contained real declarations so that the
     * Java symbol solver sees the (model) methods and (ghost/model) fields again — Javaparser's
     * resolution ignores nodes that are not direct {@code MethodDeclaration}/
     * {@code FieldDeclaration} members. The wrapper is remembered on the contained declaration
     * via {@link #KEY_JML_WRAPPER}; the
     * {@link de.uka.ilkd.key.java.loader.JP2KeYConverter} registers it as the reverse mapping
     * target of the resulting KeY declaration and the
     * {@link de.uka.ilkd.key.speclang.jml.JMLSpecExtractor} reads the specifications from it via
     * {@code KeYJPMapping}. Class level specifications stay on the JMLtk type.
     *
     * @param td the given type declaration (typically a class declaration)
     */
    private void transformType(TypeDeclaration<?> td) {
        // the .jml specifications of members that exist only after the preceding steps
        CompilationUnitMerger.attachPendingJml(td);
        restoreGroupedFieldModifiers(td);
        restoreSourceOrderOfJmlFields(td);
        moveJmlFieldsToTheirComments(td);
        for (BodyDeclaration<?> member : new ArrayList<>(td.getMembers())) {
            switch (member) {
                // The JMLtk wrapper for a (model) method declaration: contains the "real"
                // method declaration plus the contract (wrapper.getContract()). Unwrap it and
                // remember the wrapper, which remains the carrier of the specification.
                case JmlMethodDeclaration methodDecl -> {
                    var method = methodDecl.getMethodDeclaration();
                    method.setData(KEY_JML_WRAPPER, methodDecl);
                    transformCallableBody(method);
                    replaceMember(td, methodDecl, method);
                    setSourceFile(method, methodDecl);
                    qualifyTypes(method, td);
                    checkNoMethodOfSameErasure(td, method);
                }
                // Ghost/model field declarations: unwrap and remember the wrapper.
                //
                // JMLtk also models the class level "field-like" clauses (datagroup family and
                // the legacy captures/duration/working_space) as JmlFieldDeclaration with the
                // keyword as a bogus type. None of them is a field; unwrapping would turn them
                // into spurious Java fields. The datagroup family is rejected loudly, the
                // legacy clauses are accepted drops.
                case JmlFieldDeclaration fieldDecl -> {
                    String tag = fieldDecl.getDecl().getVariables().isEmpty() ? ""
                            : fieldDecl.getDecl().getVariables().get(0).getType().asString();
                    if (DATAGROUP_FAMILY.contains(tag)) {
                        throw new IllegalArgumentException(
                            "JML '" + tag + "' clauses (datagroup family) are not supported by "
                                + "KeY and must not silently become spurious fields; remove or "
                                + "migrate the clause"
                                + fieldDecl.getRange().map(r -> " at line " + r.begin.line)
                                        .orElse(""));
                    }
                    if (LEGACY_DROPPED_TAGS.contains(tag)) {
                        // Accepted drops: deprecated legacy clauses without a KeY counterpart.
                        LOGGER.debug("Dropping legacy JML '{}' clause{}", tag,
                            fieldDecl.getRange().map(r -> " at line " + r.begin.line)
                                    .orElse(""));
                        fieldDecl.remove();
                    } else {
                        var decl = fieldDecl.getDecl();
                        decl.setData(KEY_JML_WRAPPER, fieldDecl);
                        // a JML field of an interface is static unless it is declared instance
                        // (JML RM 9.1.7)
                        if (td instanceof ClassOrInterfaceDeclaration type && type.isInterface()
                                && !decl.hasModifier(Modifier.DefaultKeyword.JML_INSTANCE)
                                && !decl.hasModifier(Modifier.DefaultKeyword.STATIC)) {
                            decl.addModifier(Modifier.DefaultKeyword.STATIC);
                        }
                        replaceMember(td, fieldDecl, decl);
                        setSourceFile(decl, fieldDecl);
                        qualifyTypes(decl, td);
                        // JMLtk reads class level statements, such as set, as declarations
                        if (decl.hasModifier(Modifier.DefaultKeyword.JML_GHOST)
                                || decl.hasModifier(Modifier.DefaultKeyword.JML_MODEL)) {
                            checkNoFieldOfSameName(td, decl);
                        }
                        initialize(td, decl);
                    }
                }
                // JML lemma declarations are class-level in JMLtk, but KeY verifies them as
                // boolean model methods whose contract is the lemma.
                case JmlLemmaDeclaration lemma -> replaceMember(td, lemma, transformLemma(lemma));
                // Class level specifications: invariants, initially clauses, axioms,
                // represents clauses and accessible-clauses. They stay on the JMLtk type and
                // are read by the JMLSpecExtractor. Since the JmlMethodDeclaration and
                // JmlFieldDeclaration arms above come first, this catches exactly
                // JmlClassExprDeclaration, JmlRepresentsDeclaration and
                // JmlClassAccessibleDeclaration.
                case JmlClassLevelDeclaration<?> ignored -> {
                }
                // Regular Java declarations with attached JML contracts
                case CallableDeclaration<?> callable -> transformCallableBody(callable);
                case TypeDeclaration<?> inner -> transformType(inner);
                case InitializerDeclaration init -> transformMethodLevelCommentsAt(init.getBody());
                default -> {
                    // Fields, enums, records: JML is handled by JmlProcessor already
                }
            }
        }
    }

    /**
     * Workaround for jmltk#167: JMLtk groups two adjacent JML comments into one
     * {@code JmlDocDeclaration} (e.g. an invariant comment directly followed by a field modifier
     * comment). Since jmltk's lemma-contract fix, the modifiers of the later comment are attached
     * to the class-level declaration produced by the earlier one instead of the following field,
     * so the field silently loses e.g. {@code spec_public}. Move those modifiers back to the
     * field they precede.
     *
     * @see <a href="https://github.com/jmltoolkit/jmltk/issues/167">jmltk#167</a>
     */
    private static void restoreGroupedFieldModifiers(TypeDeclaration<?> td) {
        for (JmlDocDeclaration docDeclaration : td.findAll(JmlDocDeclaration.class)) {
            var docs = docDeclaration.getJmlComments();
            if (docs.size() < 2) {
                continue;
            }
            FieldDeclaration field = nextFieldOf(td, docDeclaration);
            if (field == null) {
                continue;
            }
            int producedLine = docs.get(0).getRange().map(r -> r.begin.line).orElse(-1);
            for (int k = 1; k < docs.size(); k++) {
                JmlDoc doc = docs.get(k);
                if (!endsDirectlyBefore(doc, field)) {
                    continue;
                }
                for (Modifier.DefaultKeyword keyword : fieldModifiersOf(doc.getContent())) {
                    if (field.getModifiers().stream()
                            .anyMatch(modifier -> modifier.getKeyword() == keyword)) {
                        continue;
                    }
                    // the produced class-level declaration starts where the first doc starts
                    td.getMembers().stream()
                            .filter(member -> member.getRange()
                                    .map(range -> range.begin.line == producedLine)
                                    .orElse(false))
                            .filter(NodeWithModifiers.class::isInstance)
                            .forEach(member -> ((NodeWithModifiers<?>) member).getModifiers()
                                    .removeIf(modifier -> modifier.getKeyword() == keyword));
                    field.addModifier(keyword);
                }
            }
        }
    }

    private static FieldDeclaration nextFieldOf(TypeDeclaration<?> td,
            JmlDocDeclaration docDeclaration) {
        boolean after = false;
        for (BodyDeclaration<?> member : td.getMembers()) {
            if (member == docDeclaration) {
                after = true;
            } else if (after && member instanceof FieldDeclaration field) {
                return field;
            }
        }
        return null;
    }

    private static boolean endsDirectlyBefore(JmlDoc doc, FieldDeclaration field) {
        var docRange = doc.getRange().orElse(null);
        var fieldRange = field.getRange().orElse(null);
        return docRange != null && fieldRange != null
                && (docRange.end.line == fieldRange.begin.line
                        || docRange.end.line == fieldRange.begin.line - 1);
    }

    /** The JML modifiers of a modifier-only comment that belong to a field declaration. */
    private static List<Modifier.DefaultKeyword> fieldModifiersOf(String content) {
        String text = content.replace("//@", " ").replace("/*@", " ").replace("*/", " ");
        List<Modifier.DefaultKeyword> result = new ArrayList<>();
        for (String token : text.split("[\\s;]+")) {
            switch (token) {
                case "spec_public" -> result.add(Modifier.DefaultKeyword.JML_SPEC_PUBLIC);
                case "spec_protected" -> result.add(Modifier.DefaultKeyword.JML_SPEC_PROTECTED);
                case "spec_package" -> result.add(Modifier.DefaultKeyword.JML_SPEC_PACKAGE);
                case "spec_private" -> result.add(Modifier.DefaultKeyword.JML_SPEC_PRIVATE);
                case "nullable" -> result.add(Modifier.DefaultKeyword.JML_NULLABLE);
                case "non_null" -> result.add(Modifier.DefaultKeyword.JML_NON_NULL);
                default -> {
                }
            }
        }
        return result;
    }

    /**
     * JMLtk appends the class-level JML field declarations in reverse source order. The field order
     * determines the heap-store order in constructor proofs, so restore the source order before
     * the members are unwrapped and converted. Only JML field declarations are reordered; their
     * positions relative to ordinary members are preserved.
     *
     * @see <a href="https://github.com/jmltoolkit/jmltk/issues/116">jmltk#116</a>
     */
    private static void restoreSourceOrderOfJmlFields(TypeDeclaration<?> td) {
        var members = td.getMembers();
        var indices = new ArrayList<Integer>();
        var fields = new ArrayList<JmlFieldDeclaration>();
        for (int i = 0; i < members.size(); i++) {
            if (members.get(i) instanceof JmlFieldDeclaration field) {
                indices.add(i);
                fields.add(field);
            }
        }
        if (fields.size() < 2) {
            return;
        }
        fields.sort(Comparator
                .comparingInt((JmlFieldDeclaration field) -> field.getRange()
                        .map(range -> range.begin.line).orElse(Integer.MAX_VALUE))
                .thenComparingInt(field -> field.getRange()
                        .map(range -> range.begin.column).orElse(Integer.MAX_VALUE)));
        for (int i = 0; i < indices.size(); i++) {
            members.set(indices.get(i), fields.get(i));
        }
    }

    /**
     * Moves the JML field declarations behind the JML comments that declare them. The textual
     * position of a field orders its initializer among the others (JLS 12.4.2, 12.5); JMLtk
     * appends these declarations to the end of the type.
     */
    private static void moveJmlFieldsToTheirComments(TypeDeclaration<?> td) {
        var members = td.getMembers();
        var fields = members.stream().filter(JmlFieldDeclaration.class::isInstance).toList();
        BodyDeclaration<?> previousComment = null;
        BodyDeclaration<?> previous = null;
        for (BodyDeclaration<?> field : fields) {
            var begin = field.getRange().map(range -> range.begin).orElse(null);
            var comment = members.stream()
                    .filter(member -> member instanceof JmlDocDeclaration doc && begin != null
                            && doc.getJmlComments().stream().anyMatch(it -> it.getRange()
                                    .map(range -> range.contains(begin)).orElse(false)))
                    .findFirst().orElse(null);
            if (comment == null) {
                continue;
            }
            members.remove(indexOf(td, field));
            var after = comment == previousComment ? previous : comment;
            members.add(indexOf(td, after) + 1, field);
            previousComment = comment;
            previous = field;
        }
    }

    /** Returns the index of a member of a type, compared by identity, or -1. */
    private static int indexOf(TypeDeclaration<?> td, Node member) {
        for (int index = 0; index < td.getMembers().size(); index++) {
            if (td.getMembers().get(index) == member) {
                return index;
            }
        }
        return -1;
    }

    /**
     * Turns the initializers of a JML field declaration into their execution (JML RM 7.5). The
     * initializer of a ghost field is a JML expression, which a set statement assigns to the
     * field. The class initialization executes the statement of a static field, see
     * {@link TransformationPipelineServices#KEY_GHOST_INITIALIZER}. The constructors execute the
     * statement of an instance field. A model field has no initializer (JML RM 17.2).
     *
     * @param td the type
     * @param field the JML field, a member of the type
     */
    private static void initialize(TypeDeclaration<?> td, FieldDeclaration field) {
        NodeList<Statement> assignments = new NodeList<>();
        for (VariableDeclarator variable : field.getVariables()) {
            var initializer = variable.getInitializer().orElse(null);
            if (initializer == null) {
                continue;
            }
            if (field.hasModifier(Modifier.DefaultKeyword.JML_MODEL)) {
                throw jmlError(td, field, "The model field " + variable.getNameAsString()
                    + " has an initializer. A model field has no initializer (JML RM 17.2).");
            }
            var target = new NameExpr(variable.getNameAsString());
            var assign = new AssignExpr(target, initializer.clone(), AssignExpr.Operator.ASSIGN);
            setSourceFile(assign, field);
            var set = new JmlExpressionStmt(new NodeList<>(), JmlStmtKind.SET, assign);
            variable.getRange().ifPresent(range -> {
                target.setRange(range);
                assign.setRange(range);
                set.setRange(range);
            });
            markExpressionStatement(set);
            assignments.add(set);
            variable.removeInitializer();
        }
        if (assignments.isEmpty()) {
            return;
        }
        if (field.hasModifier(Modifier.DefaultKeyword.STATIC)) {
            field.setData(TransformationPipelineServices.KEY_GHOST_INITIALIZER,
                assignments.size() == 1 ? assignments.get(0) : new BlockStmt(assignments));
        } else if (td instanceof ClassOrInterfaceDeclaration type && type.isInterface()) {
            throw jmlError(td, field, "KeY does not support the initializer of the instance ghost"
                + " field " + field.getVariable(0).getNameAsString() + " of an interface.");
        } else {
            addToNormalForms(td, field, TransformationPipelineServices.objectInitializer(td,
                field, new BlockStmt(assignments)));
        }
    }

    /**
     * Adds the statement that executes the initializer of an instance ghost field to the normal
     * forms {@code $init} of the constructors of its class, after the initializers of the members
     * that precede the field (JLS 12.5). The JML transformation adds the ghost fields after the
     * normal forms exist.
     */
    private static void addToNormalForms(TypeDeclaration<?> td, FieldDeclaration field,
            Statement initializer) {
        int position = indexOf(td, field);
        for (MethodDeclaration normalForm : td
                .getMethodsByName(PipelineConstants.CONSTRUCTOR_NORMALFORM_IDENTIFIER)) {
            BlockStmt body = normalForm.getBody().orElse(null);
            if (body == null
                    || !body.containsData(TransformationPipelineServices.KEY_INITIALIZERS_AT)) {
                continue;
            }
            int index = body.getData(TransformationPipelineServices.KEY_INITIALIZERS_AT);
            for (Statement statement : body.getStatements()) {
                if (statement.containsData(TransformationPipelineServices.KEY_INITIALIZER_OF)
                        && indexOf(td, statement.getData(
                            TransformationPipelineServices.KEY_INITIALIZER_OF)) < position) {
                    index++;
                }
            }
            body.addStatement(index, initializer.clone());
        }
    }

    private static void setSourceFile(Node node, Node origin) {
        if (origin.containsData(KEY_SOURCE_FILE)) {
            node.setData(KEY_SOURCE_FILE, origin.getData(KEY_SOURCE_FILE));
        }
    }

    /**
     * Qualifies the types of a ghost or model declaration that the {@code .jml} file of a type
     * writes: their names are resolved with the imports of the {@code .jml} file, not with those
     * of the {@code .java} file, of whose declaration they become a member (JLS 7.5).
     */
    private static void qualifyTypes(BodyDeclaration<?> declaration, TypeDeclaration<?> td) {
        if (!declaration.containsData(KEY_SOURCE_FILE) || !td.containsData(JmlScope.KEY)) {
            return;
        }
        JmlScope scope = td.getData(JmlScope.KEY);
        if (!scope.isScopeOf(declaration.getData(KEY_SOURCE_FILE).toString())) {
            return;
        }
        scope.qualifyTypes(declaration, td);
        String type = scope.unresolvableType(declaration);
        if (type != null) {
            // located at the declared name
            Node written = declaration instanceof FieldDeclaration field
                    ? field.getVariable(0).getName()
                    : declaration instanceof MethodDeclaration method ? method.getName()
                            : declaration;
            setSourceFile(written, declaration);
            throw jmlError(td, written, "The type " + type + " of a ghost or model declaration"
                + " cannot be resolved with the package declaration and the imports of the .jml"
                + " file (JLS 7.5).");
        }
    }

    /**
     * Java forbids two fields of one name in a type (JLS 8.3), JML forbids a JML declaration that
     * Java would forbid (JML RM 4.4).
     */
    private static void checkNoFieldOfSameName(TypeDeclaration<?> td, FieldDeclaration field) {
        for (VariableDeclarator variable : field.getVariables()) {
            String name = variable.getNameAsString();
            long count = td.getFields().stream().flatMap(it -> it.getVariables().stream())
                    .filter(it -> it.getNameAsString().equals(name)).count();
            if (count > 1) {
                throw jmlError(td, field, "The type " + td.getNameAsString() + " already declares"
                    + " a field " + name + ". A ghost or model field needs a name that no other"
                    + " field of its type has.");
            }
        }
    }

    /**
     * Java forbids two methods with the same name and the same erasures of the parameter types
     * (JLS 8.4.2, 8.4.8.3), JML forbids a JML declaration that Java would forbid (JML RM 4.4).
     */
    private static void checkNoMethodOfSameErasure(TypeDeclaration<?> td,
            MethodDeclaration method) {
        List<String> erasures = parameterErasures(method);
        if (erasures == null) {
            return;
        }
        for (MethodDeclaration other : td.getMethodsByName(method.getNameAsString())) {
            if (other != method && erasures.equals(parameterErasures(other))) {
                throw jmlError(td, method, "The type " + td.getNameAsString() + " already declares"
                    + " a method " + method.getNameAsString() + " with the parameter types "
                    + erasures + ". A model method needs a signature that no other method of its"
                    + " type has.");
            }
        }
    }

    /**
     * Returns the erasures of the parameter types of a method, or {@code null} if a type cannot be
     * resolved.
     */
    private static @Nullable List<String> parameterErasures(MethodDeclaration method) {
        List<String> result = new ArrayList<>();
        for (Parameter parameter : method.getParameters()) {
            String erasure = erasure(parameter.getType());
            if (erasure == null) {
                return null;
            }
            result.add(parameter.isVarArgs() ? erasure + "[]" : erasure);
        }
        return result;
    }

    private static @Nullable String erasure(Type type) {
        if (type instanceof ArrayType array) {
            String component = erasure(array.getComponentType());
            return component == null ? null : component + "[]";
        }
        if (type instanceof ClassOrInterfaceType named
                && named.getNameAsString().startsWith("\\")) {
            return named.getNameAsString();
        }
        try {
            return type.resolve().erasure().describe();
        } catch (UnsolvedSymbolException e) {
            return null;
        }
    }

    private static BuildingExceptions jmlError(TypeDeclaration<?> td, Node node, String message) {
        var position = node.getRange()
                .map(range -> Position.newOneBased(range.begin.line, range.begin.column))
                .orElse(Position.UNDEFINED);
        var source = node.containsData(KEY_SOURCE_FILE)
                ? Path.of(node.getData(KEY_SOURCE_FILE)).toString()
                : td.findCompilationUnit().flatMap(CompilationUnit::getStorage)
                        .map(storage -> storage.getPath().toString()).orElse("<unknown>");
        return new BuildingExceptions(
            List.of(new BuildingIssue(message, null, false, position, source)));
    }

    /**
     * Replaces the given wrapper member by the contained declaration within {@code td}.
     */
    /**
     * Turns a JML {@code \lemma} declaration into the boolean model method that KeY verifies:
     * its contract is the lemma's contract, and the {@code \by} script is kept on the method for
     * the lemma-script macro. The following member does not inherit the lemma's contract or
     * modifiers (JMLtk already models that separation).
     *
     * @param lemma the lemma declaration
     * @return the synthesized model method
     */
    private static MethodDeclaration transformLemma(JmlLemmaDeclaration lemma) {
        MethodDeclaration method = new MethodDeclaration();
        method.setName(lemma.getName());
        method.setType(new PrimitiveType(PrimitiveType.Primitive.BOOLEAN));
        method.addModifier(Modifier.DefaultKeyword.JML_MODEL);
        for (Modifier modifier : lemma.getModifiers()) {
            method.addModifier(modifier.getKeyword());
        }
        for (Parameter parameter : lemma.getParameters()) {
            method.addParameter(parameter.getType().clone(), parameter.getNameAsString());
        }
        lemma.getContract()
                .ifPresent(contract -> method.setContracts(new NodeList<>(contract.clone())));
        lemma.getRange().ifPresent(method::setRange);
        method.setData(MarkerStatementHelper.KEY_LEMMA, Boolean.TRUE);
        method.setData(MarkerStatementHelper.KEY_LEMMA_SCRIPT,
            JmlProofScriptSupport.toProofScript(lemma, lemma.getScript()));
        return method;
    }

    private static void replaceMember(TypeDeclaration<?> td, BodyDeclaration<?> oldMember,
            BodyDeclaration<?> newMember) {
        if (!td.replace(oldMember, newMember)) {
            LOGGER.error("Could not replace JML declaration wrapper {} in {}",
                oldMember.getClass().getSimpleName(), td.getNameAsString());
        }
    }

    private void transformCallableBody(CallableDeclaration<?> callable) {
        if (callable instanceof MethodDeclaration method) {
            method.getBody().ifPresent(this::transformMethodLevelCommentsAt);
        } else if (callable instanceof ConstructorDeclaration constructor) {
            constructor.getBody().ifPresent(this::transformMethodLevelCommentsAt);
        }
    }

    /**
     * Processes the statements of the given block. JMLtk already attached method level JML
     * constructs: contracts (loop invariants and loop contracts) were attached to the following
     * statement, assert/assume/set statements and ghost variables were inserted as statements.
     * Here we only self-mark these nodes so that the
     * {@link de.uka.ilkd.key.java.loader.JP2KeYConverter} can translate them.
     *
     * @param block the given block
     */
    private void transformMethodLevelCommentsAt(BlockStmt block) {
        transformMethodLevelCommentsAt(block.getStatements());
    }

    private void transformMethodLevelCommentsAt(
            com.github.javaparser.ast.NodeList<Statement> stmts) {
        for (Statement stmt : new ArrayList<>(stmts)) {
            // JMLtk attaches contracts to the innermost statement after a JML comment,
            // ignoring labels.
            var inner = unwrapLabels(stmt);
            if (inner instanceof BlockStmt bs) {
                transformMethodLevelCommentsAt(bs);
            } else if (inner instanceof com.github.javaparser.ast.jml.stmt.JmlRefiningStmt refining) {
                // JavaParser's symbol resolver only understands real block scopes, so a refining
                // block is replaced by a BlockStmt. The refining node stays reachable through the
                // marker and remains the mapping target of the KeY block (and its contract).
                BlockStmt synthetic = new BlockStmt();
                synthetic.setStatements(
                    new NodeList<>(new ArrayList<>(refining.getStatements())));
                refining.getRange().ifPresent(synthetic::setRange);
                synthetic.setData(KEY_REFINING_BLOCK, refining);
                refining.replace(synthetic);
                transformMethodLevelCommentsAt(synthetic.getStatements());
            } else if (inner instanceof IfStmt ifStmt) {
                transformIf(ifStmt);
            } else if (inner instanceof NodeWithBody<?> nodeWithBody) {
                if (nodeWithBody.getBody().isBlockStmt()) {
                    transformMethodLevelCommentsAt(nodeWithBody.getBody().asBlockStmt());
                }
            } else if (inner instanceof JmlGhostStmt ghost) {
                // Ghost local variable: unwrap the statement and mark the declared
                // variables as ghost.
                Statement ghostStatement = ghost.getStatement();
                ghostStatement.findAll(VariableDeclarationExpr.class)
                        .forEach(var -> var.addModifier(Modifier.DefaultKeyword.JML_GHOST));
                ghost.replace(ghostStatement);
            } else if (inner instanceof JmlExpressionStmt expr) {
                markExpressionStatement(expr);
            } else if (inner instanceof JmlDocStmt docStmt) {
                transformLegacyMergePoint(stmts, stmt, docStmt);
            }
        }
    }

    private static void transformLegacyMergePoint(NodeList<Statement> stmts, Statement stmt,
            JmlDocStmt docStmt) {
        String text = normalizeJmlDocContent(docStmt).strip();
        if (!text.startsWith("merge_point") || (!text.contains("merge_proc")
                && !text.contains("merge_params"))) {
            return;
        }
        JmlMergePointStmt mp = parseLegacyMergePoint(text);
        if (mp == null) {
            return;
        }
        docStmt.getRange().ifPresent(mp::setRange);
        int idx = stmts.indexOf(stmt);
        if (idx >= 0) {
            stmts.set(idx, mp);
        }
    }

    private static @Nullable JmlMergePointStmt parseLegacyMergePoint(String text) {
        try {
            String rest = text.substring("merge_point".length()).strip();
            StringLiteralExpr by = null;
            java.util.regex.Matcher byM = java.util.regex.Pattern
                    .compile("merge_proc\\s+\"([^\"]+)\"")
                    .matcher(rest);
            if (byM.find()) {
                by = new StringLiteralExpr(byM.group(1));
            }
            StringLiteralExpr lattice = null;
            Parameter predicateVariable = null;
            NodeList<com.github.javaparser.ast.expr.Expression> preds = null;
            java.util.regex.Matcher paramsM = java.util.regex.Pattern.compile(
                "merge_params\\s*\\{\\s*([A-Za-z_][A-Za-z0-9_]*)\\s*:\\s*\\(\\s*([^)]+?)\\s*\\)\\s*->\\s*\\{([^}]*)\\}\\s*\\}")
                    .matcher(rest);
            if (paramsM.find()) {
                lattice = new StringLiteralExpr(paramsM.group(1).strip());
                String decl = paramsM.group(2).strip();
                int sp = decl.lastIndexOf(' ');
                if (sp <= 0) {
                    return null;
                }
                String type = decl.substring(0, sp).strip();
                String name = decl.substring(sp + 1).strip();
                predicateVariable = new Parameter(StaticJavaParser.parseType(type), name);
                preds = new NodeList<>();
                for (String pred : splitTopLevelCommas(paramsM.group(3))) {
                    if (!pred.isBlank()) {
                        preds.add(JmlFacade.parseExpr(pred.strip()));
                    }
                }
            }
            return new JmlMergePointStmt(new NodeList<>(), by, lattice, predicateVariable, preds);
        } catch (RuntimeException e) {
            return null;
        }
    }

    private static List<String> splitTopLevelCommas(String text) {
        List<String> result = new ArrayList<>();
        int depth = 0;
        int start = 0;
        for (int i = 0; i < text.length(); i++) {
            char c = text.charAt(i);
            if (c == '(' || c == '[' || c == '{') {
                depth++;
            } else if (c == ')' || c == ']' || c == '}') {
                depth--;
            } else if (c == ',' && depth == 0) {
                result.add(text.substring(start, i));
                start = i + 1;
            }
        }
        result.add(text.substring(start));
        return result;
    }

    private static String normalizeJmlDocContent(JmlDocStmt docStmt) {
        StringBuilder sb = new StringBuilder();
        for (JmlDoc doc : docStmt.getJmlComments()) {
            String content = doc.getContent().strip();
            if (content.startsWith("/*")) {
                int at = content.indexOf('@');
                if (at >= 0) {
                    content = content.substring(at + 1);
                }
                if (content.endsWith("*/")) {
                    content = content.substring(0, content.length() - 2);
                }
            }
            for (String line : content.split("\n")) {
                String l = line.strip();
                if (l.startsWith("//")) {
                    int at = l.indexOf('@');
                    if (at >= 0) {
                        l = l.substring(at + 1).stripLeading();
                    }
                } else if (l.startsWith("*") && !l.startsWith("*/")) {
                    l = l.substring(1).stripLeading();
                }
                if (!l.isBlank()) {
                    sb.append(l).append('\n');
                }
            }
        }
        return sb.toString();
    }

    private void transformIf(IfStmt ifStmt) {
        if (ifStmt.getThenStmt().isBlockStmt()) {
            transformMethodLevelCommentsAt(ifStmt.getThenStmt().asBlockStmt());
        }
        Statement elseStmt = ifStmt.getElseStmt().orElse(null);
        if (elseStmt != null) {
            if (elseStmt.isBlockStmt()) {
                transformMethodLevelCommentsAt(elseStmt.asBlockStmt());
            } else if (elseStmt.isIfStmt()) {
                transformIf(elseStmt.asIfStmt());
            }
        }
    }

    private static Statement unwrapLabels(Statement stmt) {
        while (stmt instanceof LabeledStmt labeledStmt) {
            stmt = labeledStmt.getStatement();
        }
        return stmt;
    }

    /**
     * Self-marks the given JML statement: `set` statements as assignments, everything else
     * (assert, assume) as assertions.
     */
    private static void markExpressionStatement(JmlExpressionStmt expr) {
        if (expr.getKind() == JmlStmtKind.SET) {
            expr.setData(KEY_ASSIGN, expr);
        } else {
            expr.setData(KEY_ASSERT, expr);
        }
    }
}
