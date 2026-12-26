/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.mgt;

import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.HashMap;
import java.util.List;
import java.util.Map;

import de.uka.ilkd.key.speclang.Contract;

import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;

/**
 * Enforces a user-defined partial order on the contracts that may be used while proving a
 * contract.
 * <p>
 * The order is read from the file named by the system property {@value #KEY_CONTRACT_ORDER}. The
 * file contains one fully qualified contract name per line. Empty lines separate levels; contracts
 * in a lower level may use contracts in a higher level without further ado. Within the same level
 * (or when using a contract in a lower level), the used contract must carry a
 * {@code measured_by} clause. Contract names that do not occur in the file are assigned the
 * highest level plus one.
 * <p>
 * This is a re-introduction of the facility that was available in KeY 2.11 (and used by the
 * {@code ips4o-verify} case study).
 */
public final class ContractOrderManager {
    private static final Logger LOGGER = LoggerFactory.getLogger(ContractOrderManager.class);

    public static final String KEY_CONTRACT_ORDER = "key.contractOrder";

    /** How a contract may be used by another contract. */
    public enum ContractMode {
        /** The contract may be used only if it has a {@code measured_by} clause. */
        WITH_MEASURED_BY,
        /** The contract may be used without restrictions. */
        UNRESTRICTED,
        /** The contract may not be used. */
        FORBIDDEN
    }

    private static @Nullable String loadedFile;
    private static @Nullable ContractOrderManager instance;

    private final Map<String, Integer> levels;
    private final int defaultLevel;

    private ContractOrderManager(Map<String, Integer> levels, int defaultLevel) {
        this.levels = levels;
        this.defaultLevel = defaultLevel;
    }

    /**
     * Returns the configured contract-order manager, or {@code null} if no order file is
     * configured (or the file cannot be read). The result is cached per configured file name.
     */
    public static synchronized @Nullable ContractOrderManager tryGetInstance() {
        String fileName = System.getProperty(KEY_CONTRACT_ORDER);
        if (fileName == null || fileName.isBlank()) {
            return null;
        }
        if (instance == null || !fileName.equals(loadedFile)) {
            try {
                instance = fromFile(Path.of(fileName));
                loadedFile = fileName;
                LOGGER.info("Using contract order file {} with {} contracts", fileName,
                    instance.levels.size());
            } catch (IOException | RuntimeException e) {
                LOGGER.warn("Could not read contract order file '{}'", fileName, e);
                instance = null;
                loadedFile = fileName;
            }
        }
        return instance;
    }

    static ContractOrderManager fromFile(Path file) throws IOException {
        return fromLines(Files.readAllLines(file));
    }

    /**
     * Parses the lines of a contract-order file. Visible for testing.
     */
    static ContractOrderManager fromLines(List<String> lines) {
        int level = 0;
        Map<String, Integer> levels = new HashMap<>();
        for (String rawLine : lines) {
            String line = rawLine.strip();
            if (line.isEmpty()) {
                level++;
            } else if (!line.startsWith("#")) {
                levels.put(line, level);
            }
        }
        // Contracts that are not listed are the most general ones and may use everything.
        return new ContractOrderManager(levels, level + 1);
    }

    /**
     * Returns whether {@code user} may use {@code used} under the configured order.
     */
    public ContractMode mayUse(Contract user, Contract used) {
        return mayUse(user.getName(), used.getName());
    }

    ContractMode mayUse(@Nullable String user, @Nullable String used) {
        if (user == null || used == null) {
            return ContractMode.FORBIDDEN;
        }
        return levelOf(user) > levelOf(used)
                ? ContractMode.UNRESTRICTED
                : ContractMode.WITH_MEASURED_BY;
    }

    int levelOf(String contractName) {
        Integer level = levels.get(contractName);
        if (level == null) {
            LOGGER.debug("Contract '{}' is not listed in the contract order file; "
                + "using the highest level", contractName);
            return defaultLevel;
        }
        return level;
    }
}
