/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java.ast;

import java.io.IOException;
import java.lang.reflect.Field;
import java.lang.reflect.Method;
import java.lang.reflect.Modifier;
import java.net.URISyntaxException;
import java.net.URL;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.ArrayList;
import java.util.Enumeration;
import java.util.List;
import java.util.stream.Stream;

import de.uka.ilkd.key.java.ast.statement.EmptyStatement;
import de.uka.ilkd.key.java.ast.statement.Then;
import de.uka.ilkd.key.logic.ProgramElementName;
import de.uka.ilkd.key.rule.metaconstruct.ProgramTransformer;

import org.key_project.util.parsing.Position;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Guards that Java AST nodes are immutable: all state fields are final and non-array, no public
 * void setters exist, and comments cannot mutate the AST through their input or output.
 */
public class AstImmutabilityTest {

    @Test
    void astFieldsAreFinal() {
        for (Class<?> type : astClasses()) {
            for (Field field : type.getDeclaredFields()) {
                if (Modifier.isStatic(field.getModifiers()) || field.isSynthetic()) {
                    continue;
                }
                assertTrue(Modifier.isFinal(field.getModifiers()),
                    () -> "AST field must be final: " + type.getName() + "." + field.getName());
            }
        }
    }

    @Test
    void astFieldsAreNotArrays() {
        for (Class<?> type : astClasses()) {
            for (Field field : type.getDeclaredFields()) {
                if (Modifier.isStatic(field.getModifiers()) || field.isSynthetic()) {
                    continue;
                }
                assertTrue(!field.getType().isArray(),
                    () -> "AST field must not be an array: " + type.getName() + "."
                        + field.getName());
            }
        }
    }

    @Test
    void astHasNoPublicVoidSetters() {
        for (Class<?> type : astClasses()) {
            for (Method method : type.getMethods()) {
                if (Modifier.isStatic(method.getModifiers()) || method.isSynthetic()
                        || method.isBridge()) {
                    continue;
                }
                assertTrue(!(method.getName().startsWith("set")
                        && method.getReturnType() == void.class),
                    () -> "AST must not expose public void setter: " + type.getName() + "."
                        + method.getName());
            }
        }
    }

    @Test
    void commentsAreDefensivelyCopied() {
        Comment first = new SingleLineComment("first");
        Comment second = new SingleLineComment("second");

        Comment[] input = { first };
        ProgramElementName name = new ProgramElementName("name", input);
        input[0] = second;
        assertEquals(List.of(first), name.getComments().toList());

        List<Comment> comments = new ArrayList<>();
        comments.add(first);
        Then then = new Then(PositionInfo.UNDEFINED, comments, new EmptyStatement());
        comments.clear();
        assertEquals(List.of(first), then.getComments().toList());

        PositionInfo position = new PositionInfo(Position.UNDEFINED, Position.UNDEFINED);
        EmptyStatement empty = new EmptyStatement(position, List.of(first));
        assertSame(position, empty.getPositionInfo());
        assertEquals(List.of(first), empty.getComments().toList());
    }

    private static List<Class<?>> astClasses() {
        Path root = findMainAstDirectory();
        List<Class<?>> result = new ArrayList<>();
        try (Stream<Path> paths = Files.walk(root)) {
            paths.filter(path -> path.toString().endsWith(".class"))
                    .forEach(path -> addAstClass(root, path, result));
        } catch (IOException e) {
            throw new IllegalStateException("Cannot scan AST classes under " + root, e);
        }
        addIfMissing(result, ProgramElementName.class);
        addIfMissing(result, ProgramTransformer.class);
        return result;
    }

    private static void addAstClass(Path root, Path classFile, List<Class<?>> result) {
        String relative = root.relativize(classFile).toString();
        String binaryName = relative.substring(0, relative.length() - ".class".length())
                .replace(java.io.File.separatorChar, '.');
        if (binaryName.contains("$")) {
            return;
        }
        String className = "de.uka.ilkd.key.java.ast." + binaryName;
        if (className.equals("de.uka.ilkd.key.java.ast.abstraction.KeYJavaType")
                || className.equals("de.uka.ilkd.key.java.ast.SourceData")) {
            return;
        }
        try {
            Class<?> type = Class.forName(className, false,
                AstImmutabilityTest.class.getClassLoader());
            if (type.isInterface() || type.isEnum() || type.isAnnotation()
                    || type.getName().contains("$")) {
                return;
            }
            if (SourceElement.class.isAssignableFrom(type)
                    || ProgramTransformer.class.isAssignableFrom(type)) {
                addIfMissing(result, type);
            }
        } catch (ClassNotFoundException e) {
            throw new IllegalStateException("Cannot load AST class " + className, e);
        }
    }

    private static void addIfMissing(List<Class<?>> result, Class<?> type) {
        if (!result.contains(type)) {
            result.add(type);
        }
    }

    private static Path findMainAstDirectory() {
        try {
            Enumeration<URL> resources = AstImmutabilityTest.class.getClassLoader()
                    .getResources("de/uka/ilkd/key/java/ast");
            while (resources.hasMoreElements()) {
                Path candidate = Paths.get(resources.nextElement().toURI());
                if (Files.exists(candidate.resolve("JavaProgramElement.class"))) {
                    return candidate;
                }
            }
        } catch (IOException | URISyntaxException e) {
            throw new IllegalStateException("Cannot locate AST class directory", e);
        }
        throw new IllegalStateException("Main AST class directory not found on classpath");
    }
}
