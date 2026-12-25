/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.nparser;

import java.io.IOException;
import java.net.MalformedURLException;
import java.net.URL;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.LinkedList;
import java.util.List;

import de.uka.ilkd.key.java.Services;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.logic.NamespaceSet;
import de.uka.ilkd.key.nparser.builder.*;
import de.uka.ilkd.key.pp.AbbrevMap;
import de.uka.ilkd.key.proof.init.JavaProfile;
import de.uka.ilkd.key.proof.init.ProblemInitializer;
import de.uka.ilkd.key.rule.Taclet;
import de.uka.ilkd.key.util.parsing.BuildingException;
import de.uka.ilkd.key.util.parsing.BuildingIssue;

import org.key_project.logic.Namespace;
import org.key_project.logic.op.sv.SchemaVariable;
import org.key_project.prover.sequent.Sequent;

import edu.kit.kastel.formal.mixfix.MixFixException;
import org.antlr.v4.runtime.CharStream;
import org.antlr.v4.runtime.CharStreams;
import org.antlr.v4.runtime.Token;
import org.jspecify.annotations.NonNull;
import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

import static de.uka.ilkd.key.nparser.ParsingFacade.parseFiles;

/**
 * This facade provides high level access to parse and interpret key files or input strings into
 * declarations, proof, problem, terms.
 * <p>
 * This classes encapsulates the {@link Services}, {@link NamespaceSet} for {@link SchemaVariable}s.
 * <b>It also modifies them during interpretation.</b>
 *
 * @author Alexander Weigl
 * @version 1 (17.10.19)
 */
public class KeyIO {
    private static final Logger LOGGER = LoggerFactory.getLogger(KeyIO.class);

    private final Services services;
    private final NamespaceSet nss;
    private @Nullable Namespace<SchemaVariable> schemaNamespace;
    private List<BuildingIssue> warnings = new LinkedList<>();
    private AbbrevMap abbrevMap;

    public KeyIO(@NonNull Services services, @NonNull NamespaceSet nss) {
        this.services = services;
        this.nss = nss;
    }

    public KeyIO(Services services) {
        this(services, services.getNamespaces());
    }

    public KeyIO() {
        this(new Services(new JavaProfile()));
    }


    /**
     * Given an input string, this function returns a term if parsable.
     *
     * @param expr a valid stream
     * @return a valid term
     * @throws BuildingException if an unrecoverable error during construction or parsing happened
     */
    public @NonNull JTerm parseExpression(@NonNull String expr) {
        return parseExpression(CharStreams.fromString(expr));
    }

    /**
     * Given an input stream, this function returns an term if parsable.
     *
     * @param stream a valid stream
     * @return a valid term
     * @throws BuildingException if an unrecoverable error during construction or parsing happened
     */
    public @NonNull JTerm parseExpression(@NonNull CharStream stream) {
        List<Token> tokens = ParsingFacade.lexTokens(stream);
        return parseExpression(tokens);
    }

    /**
     * Parses an expression from an already lexed token list using the mixfix parser. If the
     * expression uses a construct the mixfix parser does not handle, the same tokens are parsed by
     * the ANTLR grammar instead.
     *
     * @param tokens the tokens to parse
     * @return the parsed term
     */
    public @NonNull JTerm parseExpression(@NonNull List<Token> tokens) {
        ExpressionBuilder visitor = createExpressionBuilder();
        try {
            JTerm t = visitor.parseExpressionWithMixFix(tokens);
            warnings = visitor.getBuildingIssues();
            return t;
        } catch (MixFixException | MixFixFallbackException e) {
            KeyAst.Term ctx = ParsingFacade.parseExpression(tokens);
            return interpretExpression(ctx);
        }
    }

    /**
     * Parses an expression strictly through the mixfix parser without falling back to the ANTLR
     * expression grammar.
     *
     * @param expr the expression text
     * @return the parsed term
     * @throws MixFixException if the mixfix parser does not accept the input
     */
    public @NonNull JTerm parseExpressionWithMixFix(@NonNull String expr) throws MixFixException {
        List<Token> tokens = ParsingFacade.lexTokens(CharStreams.fromString(expr));
        return parseExpressionWithMixFix(tokens);
    }

    /**
     * Parses an already lexed token list strictly through the mixfix parser and its expression
     * translator.
     *
     * @param tokens the tokens to parse
     * @return the parsed term
     * @throws MixFixException if the mixfix parser does not accept the token list
     */
    public @NonNull JTerm parseExpressionWithMixFix(@NonNull List<Token> tokens)
            throws MixFixException {
        ExpressionBuilder visitor = createExpressionBuilder();
        JTerm term;
        try {
            term = visitor.parseExpressionWithMixFix(tokens);
        } catch (MixFixFallbackException e) {
            throw new MixFixException(e.getMessage(), null);
        }
        warnings = visitor.getBuildingIssues();
        return term;
    }

    /**
     * Parses an expression through the ANTLR expression grammar and the existing visitor, bypassing
     * the mixfix parser. Intended as reference path for validation and benchmarks.
     *
     * @param expr the expression text
     * @return the parsed term
     */
    public @NonNull JTerm parseExpressionWithAntlr(@NonNull String expr) {
        return interpretExpression(ParsingFacade.parseExpression(CharStreams.fromString(expr)));
    }

    private ExpressionBuilder createExpressionBuilder() {
        ExpressionBuilder visitor = new ExpressionBuilder(services, nss);
        visitor.setAbbrevMap(abbrevMap);
        if (schemaNamespace != null) {
            visitor.setSchemaVariables(schemaNamespace);
        }
        return visitor;
    }

    private JTerm interpretExpression(KeyAst.Term ctx) {
        ExpressionBuilder visitor = createExpressionBuilder();
        JTerm t = (JTerm) ctx.accept(visitor);
        warnings = visitor.getBuildingIssues();
        return t;
    }


    /**
     * Given an input stream, this function returns a sequent if parsable.
     *
     * @param stream a valid stream
     * @return a valid sequent
     * @throws BuildingException if an unrecoverable error during construction or parsing happened
     */
    public @NonNull Sequent parseSequent(@NonNull CharStream stream) {
        KeyAst.Seq ctx = ParsingFacade.parseSequent(stream);
        ExpressionBuilder visitor = new ExpressionBuilder(services, nss);
        visitor.setAbbrevMap(abbrevMap);
        if (schemaNamespace != null) {
            visitor.setSchemaVariables(schemaNamespace);
        }
        Sequent seq = (Sequent) ctx.accept(visitor);
        warnings = visitor.getBuildingIssues();
        return seq;
    }

    public Sequent parseSequent(String sequent) {
        return parseSequent(CharStreams.fromString(sequent));
    }

    public Services getServices() {
        return services;
    }

    /**
     * Create a loader instance for the given path.
     *
     * @param file
     * @return
     */
    public Loader load(Path file) {
        try {
            return new Loader(file.toUri().toURL());
        } catch (MalformedURLException e) {
            throw new RuntimeException(e);
        }
    }


    public Loader load(CharStream content) {
        return new Loader(content, null);
    }

    public Loader load(String content) {
        return load(CharStreams.fromString(content));
    }


    /**
     * Create a loader instance for the given path.
     *
     * @param u
     * @return
     */
    public Loader load(URL u) {
        return new Loader(u);
    }


    /**
     * @param ctx
     * @return
     */
    public List<Taclet> findTaclets(KeyAst.File ctx) {
        TacletPBuilder visitor = new TacletPBuilder(services, nss);
        ctx.accept(visitor);
        warnings.addAll(visitor.getBuildingIssues());
        return visitor.getTopLevelTaclets();
    }

    /**
     * @param ctx
     * @return
     */
    public List<BuildingIssue> evalDeclarations(KeyAst.File ctx) {
        DeclarationBuilder declBuilder = new DeclarationBuilder(services, nss);
        ctx.accept(declBuilder);
        warnings.addAll(declBuilder.getBuildingIssues());
        return declBuilder.getBuildingIssues();
    }

    /**
     * @param ctx
     */
    public List<BuildingIssue> evalFuncAndPred(KeyAst.File ctx) {
        FunctionPredicateBuilder visitor = new FunctionPredicateBuilder(services, nss);
        ctx.accept(visitor);
        warnings.addAll(visitor.getBuildingIssues());
        return visitor.getBuildingIssues();
    }


    public void setSchemaNamespace(Namespace<SchemaVariable> ns) {
        schemaNamespace = ns;
    }

    public void setAbbrevMap(AbbrevMap abbrevMap) {
        this.abbrevMap = abbrevMap;
    }

    public AbbrevMap getAbbrevMap() {
        return abbrevMap;
    }

    public List<BuildingIssue> getWarnings() {
        return warnings;
    }

    public @Nullable List<BuildingIssue> resetWarnings() {
        var w = warnings;
        warnings = new LinkedList<>();
        return w;
    }

    /**
     * Loading of complete KeY files into the given schema. Supports recursive loading, but does not
     * provide support for Java and Java type informations.
     * <p>
     * Little sister of {@link ProblemInitializer}.
     */
    public class Loader {
        private final URL resource;
        private final CharStream content;
        private List<KeyAst.File> ctx = new LinkedList<>();
        private Namespace<SchemaVariable> schemaNamespace;

        Loader(URL resource) {
            this(null, resource);
        }

        Loader(CharStream content, URL url) {
            resource = url;
            this.content = content;
        }

        public Namespace<SchemaVariable> getSchemaNamespace() {
            return schemaNamespace;
        }

        public List<Taclet> loadComplete() throws IOException {
            if (ctx.isEmpty()) {
                parseFile();
            }
            loadDeclarations();
            loadSndDegreeDeclarations();
            activateLDTs();
            return loadTaclets();
        }

        public Loader activateLDTs() {
            services.getTypeConverter().init();
            return this;
        }

        public ProblemFinder loadCompleteProblem() throws IOException {
            if (ctx.isEmpty()) {
                parseFile();
            }
            loadDeclarations();
            loadSndDegreeDeclarations();
            activateLDTs();
            loadTaclets();
            return loadProblem();
        }

        public Loader parseFile() throws IOException {
            if (!ctx.isEmpty()) {
                return this;
            }
            long start = System.currentTimeMillis();
            if (resource != null) {
                ctx = parseFiles(resource);
            } else {
                KeyAst.File c = ParsingFacade.parseFile(content);
                ctx.add(c);
            }
            long stop = System.currentTimeMillis();
            LOGGER.info("Parsing took {} ms", stop - start);
            return this;
        }

        public ProblemInformation getProblemInformation() {
            if (ctx.isEmpty()) {
                throw new IllegalStateException("No files loaded.");
            }
            return ctx.get(0).getProblemInformation();
        }

        public ChoiceInformation loadChoices() {
            if (ctx.isEmpty()) {
                throw new IllegalStateException("No files loaded.");
            }
            return ParsingFacade.getChoices(ctx);
        }

        public Loader loadDeclarations() {
            DeclarationBuilder declBuilder = new DeclarationBuilder(services, nss);
            long start = System.currentTimeMillis();
            for (int i = ctx.size() - 1; i >= 0; --i) {
                var file = ctx.get(i);
                LOGGER.debug("Load declarations of {}", file);
                file.accept(declBuilder);
            }
            long stop = System.currentTimeMillis();
            LOGGER.info("MODE: {} took {} ms", "declarations", stop - start);
            return this;
        }

        public Loader loadSndDegreeDeclarations() {
            FunctionPredicateBuilder visitor = new FunctionPredicateBuilder(services, nss);
            long start = System.currentTimeMillis();
            for (int i = ctx.size() - 1; i >= 0; --i) {
                KeyAst.File s = ctx.get(i);
                s.accept(visitor);
            }
            long stop = System.currentTimeMillis();
            LOGGER.debug("MODE: {} took {}", "2nd degree decls", stop - start);
            return this;
        }

        public ProblemFinder loadProblem() {
            if (ctx.isEmpty()) {
                throw new IllegalStateException();
            }
            ProblemFinder pf = new ProblemFinder(services, nss);
            ctx.get(0).accept(pf);
            return pf;
        }

        public List<Taclet> loadTaclets() {
            if (ctx.isEmpty()) {
                throw new IllegalStateException();
            }
            List<TacletPBuilder> parsers = ctx.stream().map(it -> new TacletPBuilder(services, nss))
                    .toList();
            long start = System.currentTimeMillis();
            List<Taclet> taclets = new ArrayList<>(2048);
            for (int i = 0; i < ctx.size(); i++) {
                KeyAst.File s = ctx.get(i);
                TacletPBuilder p = parsers.get(i);
                if (KeyIO.this.schemaNamespace != null) {
                    p.setSchemaVariables(new Namespace<>(KeyIO.this.schemaNamespace));
                }
                s.accept(p);
                taclets.addAll(p.getTopLevelTaclets());
                schemaNamespace = p.schemaVariables();
            }
            long stop = System.currentTimeMillis();
            LOGGER.debug("MODE: {} took {}ms", "taclets", stop - start);
            return taclets;
        }

        public JTerm getProblem() {
            // TODO weigl tbd
            return null;
        }
    }
}
