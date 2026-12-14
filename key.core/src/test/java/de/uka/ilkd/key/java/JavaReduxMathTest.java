/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java;

import java.net.URLClassLoader;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import javax.tools.ToolProvider;

import com.github.javaparser.StaticJavaParser;
import com.github.javaparser.ast.CompilationUnit;
import com.github.javaparser.ast.body.MethodDeclaration;
import org.jspecify.annotations.NonNull;
import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

import static org.junit.jupiter.api.Assertions.*;

/** Regression test for #4068: compare JavaRedux floating-point min/max with the JDK. */
// directory and model are set up in @BeforeAll; the Initialization Checker cannot see that.
@SuppressWarnings("initialization.static.field.uninitialized")
class JavaReduxMathTest {
    @TempDir
    static Path directory;

    private static Class<?> model;

    @BeforeAll
    static void compileModel() throws Exception {
        String resource = "/de/uka/ilkd/key/java/JavaRedux/java/lang/Math.java";
        CompilationUnit redux;
        try (var source = JavaReduxMathTest.class.getResourceAsStream(resource)) {
            assertNotNull(source, "the JavaRedux Math model is a resource");
            redux = StaticJavaParser.parse(source);
        }
        var executable = new CompilationUnit();
        var modelClass = executable.addClass("JavaReduxMath");
        // Compile the actual model methods, without the java.lang package or bodyless stubs.
        for (var method : redux.findAll(MethodDeclaration.class)) {
            String name = method.getNameAsString();
            String type = method.getTypeAsString();
            if ((name.equals("min") || name.equals("max"))
                    && (type.equals("double") || type.equals("float"))) {
                modelClass.addMember(method.clone());
            }
        }
        Path sourceFile = directory.resolve("JavaReduxMath.java");
        Files.writeString(sourceFile, executable.toString(), StandardCharsets.UTF_8);
        var compiler = ToolProvider.getSystemJavaCompiler();
        assertNotNull(compiler, "A JDK is required to compile the JavaRedux model");
        assertEquals(0, compiler.run(null, null, null, "-d", directory.toString(),
            sourceFile.toString()));
        try (var loader = new URLClassLoader(new java.net.URL[] { directory.toUri().toURL() },
            JavaReduxMathTest.class.getClassLoader())) {
            model = loader.loadClass("JavaReduxMath");
        }
    }

    @Test
    void doubleMinMaxAgreeWithJdk() throws Exception {
        Double[] values = { Double.NaN, Double.NEGATIVE_INFINITY, -Double.MAX_VALUE, -1.0,
            -Double.MIN_VALUE, -0.0, 0.0, Double.MIN_VALUE, 1.0, Double.MAX_VALUE,
            Double.POSITIVE_INFINITY };
        compareWithJdk(double.class, values);
    }

    @Test
    void floatMinMaxAgreeWithJdk() throws Exception {
        Float[] values = { Float.NaN, Float.NEGATIVE_INFINITY, -Float.MAX_VALUE, -1.0f,
            -Float.MIN_VALUE, -0.0f, 0.0f, Float.MIN_VALUE, 1.0f, Float.MAX_VALUE,
            Float.POSITIVE_INFINITY };
        compareWithJdk(float.class, values);
    }

    @SuppressWarnings("argument.type.incompatible")
    // A reflective static invocation passes null as the receiver, which the JDK declares
    // non-null; there is no way to satisfy that signature.
    private static <T extends @NonNull Object> void compareWithJdk(Class<?> type, T[] values)
            throws Exception {
        for (String operation : new String[] { "min", "max" }) {
            var actual = model.getMethod(operation, type, type);
            var expected = Math.class.getMethod(operation, type, type);
            for (T a : values) {
                for (T b : values) {
                    // Float/Double equality distinguishes signed zeros and treats NaNs as equal.
                    // static methods ignore the receiver; pass the type instead of null
                    assertEquals(expected.invoke(type, a, b), actual.invoke(type, a, b),
                        () -> operation + "(" + a + ", " + b + ")");
                }
            }
        }
    }
}
