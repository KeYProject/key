/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.init;

import java.io.IOException;
import java.net.URISyntaxException;
import java.nio.file.Path;
import java.util.List;
import java.util.Objects;

import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.logic.UserInputValidator;
import de.uka.ilkd.key.nparser.*;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.proof.ProofAggregate;
import de.uka.ilkd.key.proof.io.IProofFileParser;
import de.uka.ilkd.key.proof.io.KeYFile;
import de.uka.ilkd.key.proof.io.consistency.FileRepo;
import de.uka.ilkd.key.settings.Configuration;
import de.uka.ilkd.key.settings.ProofSettings;
import de.uka.ilkd.key.speclang.PositionedString;
import de.uka.ilkd.key.speclang.SLEnvInput;
import de.uka.ilkd.key.util.ProgressMonitor;
import de.uka.ilkd.key.util.parsing.BuildingExceptions;
import de.uka.ilkd.key.util.parsing.BuildingIssue;

import org.key_project.prover.sequent.Sequent;
import org.key_project.util.collection.DefaultImmutableSet;
import org.key_project.util.collection.ImmutableSet;

import org.antlr.v4.runtime.CharStream;
import org.antlr.v4.runtime.ParserRuleContext;
import org.antlr.v4.runtime.Token;
import org.jspecify.annotations.NullMarked;
import org.jspecify.annotations.Nullable;


/**
 * Represents an input from a .key user problem file producing an environment as well as a proof
 * obligation.
 */
@NullMarked
public final class KeYUserProblemFile extends KeYFile implements ProofOblInput {
    private @Nullable Sequent problem = null;

    // -------------------------------------------------------------------------
    // constructors
    // -------------------------------------------------------------------------

    /**
     * Creates a new representation of a KeYUserFile with the given name, a rule source representing
     * the physical source of the input, and a graphical representation to call back in order to
     * report the progress while reading.
     *
     * @param name the name of the file
     * @param file the file to read from
     * @param monitor the possibly <tt>null</tt> monitor for progress
     * @param profile the KeY profile under which to load
     */
    public KeYUserProblemFile(String name, Path file, @Nullable ProgressMonitor monitor,
            Profile profile) {
        this(name, file, monitor, profile, false);
    }

    /**
     * Instantiates a new user problem file.
     *
     * @param name the name of the file
     * @param file the file to read from
     * @param monitor the possibly <tt>null</tt> monitor for progress
     * @param profile the KeY profile under which to load
     * @param compressed {@code true} iff the file is compressed
     */
    public KeYUserProblemFile(String name, Path file, @Nullable ProgressMonitor monitor,
            Profile profile, boolean compressed) {
        super(name, file, monitor, profile, compressed);
    }

    /**
     * Instantiates a new user problem file.
     *
     * @param name the name of the file
     * @param file the file tp read from
     * @param fileRepo the fileRepo which will store the file
     * @param monitor the possibly <tt>null</tt> monitor for progress
     * @param profile the KeY profile under which to load, or {@code null} to respect the profile
     *        declared in the file (see {@link #getProfile()})
     * @param compressed {@code true} iff the file is compressed
     */
    public KeYUserProblemFile(String name, Path file, FileRepo fileRepo,
            @Nullable ProgressMonitor monitor, @Nullable Profile profile, boolean compressed) {
        super(name, file, fileRepo, monitor, profile, compressed);
    }

    // -------------------------------------------------------------------------
    // public interface
    // -------------------------------------------------------------------------

    /**
     * Reads the key file, its in-code specifications, contracts and rules, accumulating warnings.
     * <p>
     * The init config of a fully opened problem file is asserted present below, and the settings
     * and preference lookups in between do not change it; the dereferences of the (nullable) init
     * config are suppressed with a scoped key.
     */
    @Override
    @SuppressWarnings("dereference.of.nullable")
    public ImmutableSet<PositionedString> read() throws ProofInputException {
        if (initConfig == null) {
            throw new IllegalStateException("InitConfig not set.");
        }
        ProofSettings settings = Objects.requireNonNull(getPreferences(),
            "KeYUserProblemFile: preferences not set.");
        initConfig.setSettings(settings);

        ChoiceInformation ci = getParseContext().getChoices();
        initConfig.computeDefaults(ci);

        ImmutableSet<PositionedString> warnings = DefaultImmutableSet.nil();

        // read key file itself (except contracts)
        warnings = warnings.union(super.readExtendedSignature());

        // read in-code specifications
        // A user problem file declares no \include files: pass an empty list (as previously null).
        SLEnvInput slEnvInput = new SLEnvInput(readJavaPath(), readClassPath(), readBootClassPath(),
            getProfile(), List.of());
        slEnvInput.setInitConfig(Objects.requireNonNull(initConfig, "InitConfig not set."));
        warnings = warnings.union(Objects.requireNonNull(slEnvInput.read(),
            "SLEnvInput returned no warnings."));

        // read contracts
        warnings = warnings.union(readContracts());

        // read taclets
        warnings = warnings.add(getPositionedStrings(readRules()));

        return warnings;
    }

    @Override
    public void readProblem() throws ProofInputException {
        if (initConfig == null) {
            throw new IllegalStateException("KeYUserProblemFile: InitConfig not set.");
        }

        try {
            problem = getProblemFinder().getProblem();
            if (problem == null) {
                boolean chooseDLContract = chooseContract() != null;
                boolean proofObligation = getProofObligation() != null;
                if (!chooseDLContract && !proofObligation) {
                    throw new ProofInputException(
                        "No \\problem or \\chooseContract or \\proofObligation in the input file!");
                }
            }
        } catch (Exception e) {
            throw new ProofInputException(e);
        }

        // Validate the user-supplied problem (e.g. reject generic sorts that must not occur in a
        // concrete sequent, see issue #3409). The set of checks lives in UserInputValidator.
        List<String> issues = UserInputValidator.validate(problem, "a \\problem");
        if (!issues.isEmpty()) {
            // Bundle into a BuildingExceptions so that ExceptionTools#getMessages (used by both the
            // GUI IssueDialog and the console) reports each rejected sort as its own entry.
            throw new ProofInputException(new BuildingExceptions(issues.stream()
                    .map(msg -> BuildingIssue.createError(msg, (ParserRuleContext) null, null))
                    .toList()));
        }
    }

    @Override
    public @Nullable String chooseContract() {
        return getProblemFinder().getChooseContract();
    }

    @Override
    public @Nullable Configuration getProofObligation() {
        return getProblemFinder().getProofObligation();
    }

    /**
     * Builds and returns the proof aggregate for this problem file.
     * <p>
     * The init config of a fully opened problem file is asserted present and set before the proof
     * is constructed; the dereference of the (nullable) init config is suppressed with a scoped
     * key.
     */
    @Override
    @SuppressWarnings({ "NullAway", "dereference.of.nullable" })
    public ProofAggregate getPO() {
        final Sequent sequent = Objects.requireNonNull(problem, "no problem sequent");
        String name = name();
        ProofSettings settings = Objects.requireNonNull(getPreferences(),
            "KeYUserProblemFile: preferences not set.");
        initConfig.setSettings(settings);
        Proof proof = new Proof(name, sequent,
            Objects.requireNonNull(getParseContext().getProblemHeader(), "no problem header"),
            initConfig.createTacletIndex(), initConfig.createBuiltInRuleIndex(), initConfig);
        proof.setProofFile(file.file());
        return ProofAggregate.createProofAggregate(proof, name);
    }


    @Override
    public boolean implies(ProofOblInput po) {
        return equals(po);
    }


    /**
     * True iff a {@link ProofScriptEntry} is present
     *
     * @see #readProofScript()
     */
    public boolean hasProofScript() {
        return readProofScript() != null;
    }

    /**
     * Returns the {@link ProofScriptEntry} in this resource
     *
     * @return {@link ProofScriptEntry} if present otherwise null
     */
    public KeyAst.@Nullable ProofScript readProofScript() {
        return getParseContext().findProofScript();
    }

    /**
     * Reads a saved proof of a .key file.
     */
    public void readProof(IProofFileParser prl) throws IOException {
        KeyAst.File ctx = getParseContext();
        Token token = ctx.findProof();
        if (token != null) {
            CharStream stream = file.getCharStream();
            // also pass the file to be able to produce exceptions with locations
            try {
                ProofReplayer.run(token, stream, prl, file.url().toURI());
            } catch (URISyntaxException e) {
                throw new RuntimeException(e);
            }
        }
    }


    @Override
    public boolean equals(@Nullable Object o) {
        if (o == null || o.getClass() != this.getClass()) {
            return false;
        }
        final KeYUserProblemFile kf = (KeYUserProblemFile) o;
        return kf.file.file().toAbsolutePath().equals(file.file().toAbsolutePath());
    }


    @Override
    public int hashCode() {
        return file.file().toAbsolutePath().hashCode();
    }

    /**
     * {@inheritDoc}
     *
     * <p>
     * A {@link Profile} passed at construction time is <em>enforced</em>: the {@code \profile}
     * declaration of the loaded file is not even read then. Pass {@code null} at construction to
     * respect the file's declaration (with {@link #getDefaultProfile()} as fallback).
     * </p>
     */
    @Override
    public Profile getProfile() {
        if (profile != null) {
            return profile; // enforced profile
        }
        try {
            profile = readProfileFromFile();
        } catch (Exception e) {
        }

        if (profile == null) {
            profile = getDefaultProfile();
        }
        return profile;
    }

    /**
     * Tries to read the {@link Profile} from the file to load.
     *
     * @return The {@link Profile} defined by the file to load or {@code null} if no {@link Profile}
     *         is defined by the file.
     */
    private @Nullable Profile readProfileFromFile() {
        ProblemInformation pi = getProblemInformation();
        String profileName = pi.getProfile();
        if (profileName != null && !profileName.isEmpty()) {
            return ProofInitServiceUtil.getDefaultProfile(profileName);
        } else {
            return null;
        }
    }


    /// returns the user-local definition given in the file.
    public KeyAst.@Nullable Declarations getProblemHeader() {
        return getParseContext().getProblemHeader();
    }

    /**
     * {@inheritDoc}
     */
    @Override
    public @Nullable KeYJavaType getContainerType() {
        return null;
    }
}
