/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.proof.init;

import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Objects;
import java.util.stream.Stream;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.java.ast.StatementBlock;
import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.ast.declaration.FieldDeclaration;
import de.uka.ilkd.key.java.ast.declaration.FieldSpecification;
import de.uka.ilkd.key.java.ast.declaration.MemberDeclaration;
import de.uka.ilkd.key.java.ast.declaration.MethodDeclaration;
import de.uka.ilkd.key.java.ast.declaration.TypeDeclaration;
import de.uka.ilkd.key.logic.op.IProgramMethod;

import org.jspecify.annotations.Nullable;
import org.junit.jupiter.api.DynamicTest;
import org.junit.jupiter.api.TestFactory;
import org.junit.jupiter.api.io.TempDir;

import static org.junit.jupiter.api.Assertions.assertEquals;

/**
 * A {@code .jml} file supplies specifications only (JML RM §17.3): KeY's model of the Java
 * program is the same with and without the {@code .jml} files of a problem. The model of a type
 * consists of its modifiers and its members in order, with their access, types and bodies;
 * ghost and model members and the initialization of ghost fields are JML.
 */
@SuppressWarnings("initialization.field.uninitialized")
class JmlFileModelInvarianceTest {
    @TempDir
    Path copies;

    @TestFactory
    Stream<DynamicTest> jmlFilesDoNotChangeTheJavaProgram() throws Exception {
        Path cases = Path.of(Objects.requireNonNull(
            JmlFileModelInvarianceTest.class.getResource("/testcase/issues/779"),
            "test resources").toURI());
        List<Path> withJml;
        try (Stream<Path> folders = Files.list(cases)) {
            withJml = folders.filter(it -> Files.exists(it.resolve("problem.key")))
                    .filter(JmlFileModelInvarianceTest::hasJmlFile).sorted().toList();
        }
        return withJml.stream().map(folder -> DynamicTest.dynamicTest(
            Objects.requireNonNull(folder.getFileName(), "folder name").toString(),
            () -> sameModel(folder)));
    }

    private void sameModel(Path folder) throws Exception {
        String withJml = model(folder);
        if (withJml == null) {
            // an error case: the .jml file is rejected
            return;
        }
        final Path folderName = Objects.requireNonNull(folder.getFileName(), "folder name");
        Path copy = copies.resolve(folderName);
        try (Stream<Path> files = Files.walk(folder)) {
            for (Path file : files.toList()) {
                Path target = copy.resolve(folder.relativize(file).toString());
                if (Files.isDirectory(file)) {
                    Files.createDirectories(target);
                } else if (!file.toString().endsWith(".jml")) {
                    Files.copy(file, target);
                }
            }
        }
        assertEquals(model(copy), withJml,
            "the .jml files of " + folder.getFileName() + " change KeY's model of the program");
    }

    /**
     * Returns KeY's model of the program of a problem, or {@code null} if the problem does not
     * load.
     */
    private static @Nullable String model(Path folder) throws Exception {
        KeYEnvironment<?> env;
        try {
            env = KeYEnvironment.load(folder.resolve("problem.key"), null, null, null);
        } catch (Exception e) {
            return null;
        }
        try (env) {
            List<String> types = new ArrayList<>();
            for (KeYJavaType type : env.getJavaInfo().getAllKeYJavaTypes()) {
                String name = type.getFullName();
                if (type.getJavaType() instanceof TypeDeclaration declaration
                        && !name.startsWith("java.") && !name.startsWith("javax.")) {
                    types.add(describe(name, declaration));
                }
            }
            types.sort(null);
            return String.join("\n", types);
        }
    }

    private static String describe(String name, TypeDeclaration declaration) {
        List<String> ghosts = new ArrayList<>();
        // the methods that execute the initializer of a ghost field
        List<String> ghostInitializers = new ArrayList<>();
        for (MemberDeclaration member : declaration.getMembers()) {
            if (member instanceof FieldDeclaration field && (field.isGhost() || field.isModel())) {
                field.getFieldSpecifications().forEach(it -> ghosts.add(it.getProgramName()));
            } else if (member instanceof IProgramMethod method) {
                StatementBlock body = Objects
                        .requireNonNull(method.getMethodDeclaration(), "method declaration")
                        .getBody();
                String text = body == null ? "none" : body.toString().replaceAll("\\s+", " ");
                if (text.matches("\\{ //@ set [^;]*; }")) {
                    ghostInitializers.add(method.getName());
                }
            }
        }
        StringBuilder out = new StringBuilder("type " + name + access(declaration));
        for (MemberDeclaration member : declaration.getMembers()) {
            if (member instanceof FieldDeclaration field && !field.isGhost() && !field.isModel()) {
                out.append("\n  field ").append(field.getFieldSpecifications().stream()
                        .map(FieldSpecification::getProgramName).toList())
                        .append(" : ")
                        .append(Objects.requireNonNull(field.getTypeReference(),
                            "field type reference").getName())
                        .append(access(field));
            } else if (member instanceof IProgramMethod method) {
                MethodDeclaration body = Objects
                        .requireNonNull(method.getMethodDeclaration(), "method declaration");
                if (!body.isModel() && !ghostInitializers.contains(method.getName())) {
                    StatementBlock bodyBlock = body.getBody();
                    String text = bodyBlock == null ? "none"
                            : bodyBlock.toString().replaceAll("\\s+", " ")
                                    .replaceAll("//@ set [^;]*; ", "");
                    for (String ghost : ghosts) {
                        text = text.replaceAll("this\\." + ghost + " = [^;]*; ", "");
                    }
                    for (String initializer : ghostInitializers) {
                        text = text.replace(initializer + "(); ", "");
                    }
                    out.append("\n  method ").append(method.getName())
                            .append(method.getParamTypes()).append(access(body))
                            .append(body.isFinal() ? " final" : "")
                            .append(body.isAbstract() ? " abstract" : "").append(" body=")
                            .append(text);
                }
                out.append("\n  method ").append(method.getName()).append(method.getParamTypes())
                        .append(access(body)).append(body.isFinal() ? " final" : "")
                        .append(body.isAbstract() ? " abstract" : "").append(" body=").append(text);
            }
        }
        return out.toString();
    }

    private static String access(MemberDeclaration member) {
        return (member.isPublic() ? " public"
                : member.isProtected() ? " protected" : member.isPrivate() ? " private" : "")
                + (member.isStatic() ? " static" : "");
    }

    private static boolean hasJmlFile(Path folder) {
        try (Stream<Path> files = Files.walk(folder)) {
            return files.anyMatch(it -> it.toString().endsWith(".jml"));
        } catch (IOException e) {
            throw new IllegalStateException(e);
        }
    }
}
