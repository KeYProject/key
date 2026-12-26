/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java;

import java.io.ByteArrayOutputStream;
import java.io.PrintStream;
import java.lang.reflect.InvocationTargetException;
import java.net.URL;
import java.net.URLClassLoader;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Comparator;
import java.util.List;
import java.util.stream.Stream;
import javax.tools.JavaCompiler;
import javax.tools.ToolProvider;

import de.uka.ilkd.key.control.KeYEnvironment;
import de.uka.ilkd.key.logic.op.IProgramMethod;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.settings.Configuration;
import de.uka.ilkd.key.settings.ProofIndependentSettings;
import de.uka.ilkd.key.settings.ProofSettings;
import de.uka.ilkd.key.speclang.Contract;
import de.uka.ilkd.key.strategy.StrategyProperties;
import de.uka.ilkd.key.util.ProofStarter;

import org.junit.jupiter.api.AfterAll;
import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.DynamicTest;
import org.junit.jupiter.api.TestFactory;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Runs a corpus of boxing and unboxing programs through KeY and through the JDK. Each case is a
 * complete Java class with a JML contract for {@code m} and a {@code main} that prints the value
 * observed at run time. KeY must prove or split the contract as recorded, and the JDK run must
 * print the recorded output, so the transformation can be compared against Java's own semantics
 * without an external script or data file.
 */
class AutoboxingSemanticsTest {
    private static final String PROVABLE = "PROVABLE";
    private static final String SPLIT = "SPLIT";
    /** The contract is false in Java, so its proof must not close. */
    private static final String UNPROVABLE = "UNPROVABLE";

    private static Configuration proofSettings;
    private static boolean useJml;

    @BeforeAll
    static void enableJml() {
        proofSettings = ProofSettings.DEFAULT_SETTINGS.asConfiguration();
        useJml = ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings().isUseJML();
        var properties = new StrategyProperties();
        properties.setProperty(StrategyProperties.LOOP_OPTIONS_KEY,
            StrategyProperties.LOOP_SCOPE_EXPAND);
        ProofSettings.DEFAULT_SETTINGS.getStrategySettings()
                .setActiveStrategyProperties(properties);
        ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings().setUseJML(true);
    }

    @AfterAll
    static void restoreSettings() {
        ProofSettings.DEFAULT_SETTINGS.readSettings(proofSettings);
        ProofIndependentSettings.DEFAULT_INSTANCE.getGeneralSettings().setUseJML(useJml);
    }

    private record SemanticCase(String name, String className, String kind,
            String expectedOutput, String source) {
    }

    private static final List<SemanticCase> CASES = List.of(
        new SemanticCase("explicit-int", "ExplicitInt", PROVABLE, "int=42", """
                public class ExplicitInt {
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static int m() {
                        Integer a = Integer.valueOf(42);
                        int i = a.intValue();
                        //@ assert i == 42;
                        return i;
                    }

                    public static void main(String[] args) {
                        System.out.println("int=" + m());
                    }
                }
                """),
        new SemanticCase("explicit-long", "ExplicitLong", PROVABLE, "long=42", """
                public class ExplicitLong {
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static long m() {
                        Long a = Long.valueOf(42L);
                        long i = a.longValue();
                        //@ assert i == 42L;
                        return i;
                    }

                    public static void main(String[] args) {
                        System.out.println("long=" + m());
                    }
                }
                """),
        new SemanticCase("explicit-null", "ExplicitNull", SPLIT, "npe", """
                public class ExplicitNull {
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static int m() {
                        Integer a = null;
                        int i = a.intValue();
                        return i;
                    }

                    public static void main(String[] args) {
                        try {
                            m();
                            System.out.println("no-npe");
                        } catch (NullPointerException e) {
                            System.out.println("npe");
                        }
                    }
                }
                """),
        new SemanticCase("uniform-int", "UniformInt", PROVABLE, "int=42", """
                public class UniformInt {
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static int m() {
                        Integer a = 42;
                        int i = a;
                        //@ assert i == 42;
                        return i;
                    }

                    public static void main(String[] args) {
                        System.out.println("int=" + m());
                    }
                }
                """),
        new SemanticCase("uniform-long", "UniformLong", PROVABLE, "long=42", """
                public class UniformLong {
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static long m() {
                        Long a = 42L;
                        long i = a;
                        //@ assert i == 42L;
                        return i;
                    }

                    public static void main(String[] args) {
                        System.out.println("long=" + m());
                    }
                }
                """),
        new SemanticCase("null-int", "NullInt", SPLIT, "npe", """
                public class NullInt {
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static int m() {
                        Integer a = null;
                        int i = a;
                        return i;
                    }

                    public static void main(String[] args) {
                        try {
                            m();
                            System.out.println("no-npe");
                        } catch (NullPointerException e) {
                            System.out.println("npe");
                        }
                    }
                }
                """),
        new SemanticCase("field-int", "FieldInt", PROVABLE, "field=42", """
                public class FieldInt {
                    Integer f;

                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public int m() {
                        f = 42;
                        int i = f;
                        //@ assert i == 42;
                        return i;
                    }

                    public static void main(String[] args) {
                        System.out.println("field=" + new FieldInt().m());
                    }
                }
                """),
        new SemanticCase("return-int", "ReturnInt", PROVABLE, "return=42", """
                public class ReturnInt {
                    static Integer box() {
                        return 42;
                    }

                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static int m() {
                        int i = box();
                        //@ assert i == 42;
                        return i;
                    }

                    public static void main(String[] args) {
                        System.out.println("return=" + m());
                    }
                }
                """),
        new SemanticCase("arg-int", "ArgInt", PROVABLE, "arg=42", """
                public class ArgInt {
                    static int id(Integer x) {
                        return x;
                    }

                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static int m() {
                        int i = id(42);
                        //@ assert i == 42;
                        return i;
                    }

                    public static void main(String[] args) {
                        System.out.println("arg=" + m());
                    }
                }
                """),
        new SemanticCase("arg-null", "ArgNull", SPLIT, "npe", """
                public class ArgNull {
                    static int id(int x) {
                        return x;
                    }

                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static int m() {
                        Integer a = null;
                        return id(a);
                    }

                    public static void main(String[] args) {
                        try {
                            m();
                            System.out.println("no-npe");
                        } catch (NullPointerException e) {
                            System.out.println("npe");
                        }
                    }
                }
                """),
        new SemanticCase("varargs-int", "VarargsInt", PROVABLE, "varargs=42", """
                public class VarargsInt {
                    static int first(Integer... xs) {
                        return xs[0];
                    }

                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static int m() {
                        int i = first(42);
                        //@ assert i == 42;
                        return i;
                    }

                    public static void main(String[] args) {
                        System.out.println("varargs=" + m());
                    }
                }
                """),
        new SemanticCase("promotion-int", "PromotionInt", PROVABLE, "promotion=43", """
                public class PromotionInt {
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static int m() {
                        Integer a = 42;
                        int i = a + 1;
                        //@ assert i == 43;
                        return i;
                    }

                    public static void main(String[] args) {
                        System.out.println("promotion=" + m());
                    }
                }
                """),
        new SemanticCase("promotion-long", "PromotionLong", PROVABLE, "long=43", """
                public class PromotionLong {
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static long m() {
                        Integer a = 42;
                        long v = a + 1L;
                        //@ assert v == 43L;
                        return v;
                    }

                    public static void main(String[] args) {
                        System.out.println("long=" + m());
                    }
                }
                """),
        new SemanticCase("condition-bool", "ConditionBool", PROVABLE, "condition=1", """
                public class ConditionBool {
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static int m() {
                        Boolean z = true;
                        int i = 0;
                        if (z) {
                            i = 1;
                        }
                        //@ assert i == 1;
                        return i;
                    }

                    public static void main(String[] args) {
                        System.out.println("condition=" + m());
                    }
                }
                """),
        new SemanticCase("index-int", "IndexInt", PROVABLE, "index=6", """
                public class IndexInt {
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static int m() {
                        Integer idx = 1;
                        int[] values = new int[] { 5, 6, 7 };
                        int x = values[idx];
                        //@ assert x == 6;
                        return x;
                    }

                    public static void main(String[] args) {
                        System.out.println("index=" + m());
                    }
                }
                """),
        new SemanticCase("switch-int", "SwitchInt", PROVABLE, "switch=2", """
                public class SwitchInt {
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static int m() {
                        Integer a = 2;
                        int r = 0;
                        switch (a) {
                            case 1: r = 1; break;
                            case 2: r = 2; break;
                            default: r = 0; break;
                        }
                        //@ assert r == 2;
                        return r;
                    }

                    public static void main(String[] args) {
                        System.out.println("switch=" + m());
                    }
                }
                """),
        new SemanticCase("compound-int", "CompoundInt", PROVABLE, "compound=43", """
                public class CompoundInt {
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static int m() {
                        Integer a = 42;
                        a += 1;
                        int i = a;
                        //@ assert i == 43;
                        return i;
                    }

                    public static void main(String[] args) {
                        System.out.println("compound=" + m());
                    }
                }
                """),
        new SemanticCase("postfix-int", "PostfixInt", PROVABLE, "postfix=85", """
                public class PostfixInt {
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static int m() {
                        Integer a = 42;
                        int i = a++;
                        int j = a;
                        //@ assert i == 42;
                        //@ assert j == 43;
                        return i + j;
                    }

                    public static void main(String[] args) {
                        System.out.println("postfix=" + m());
                    }
                }
                """),
        new SemanticCase("prefix-int", "PrefixInt", PROVABLE, "prefix=43", """
                public class PrefixInt {
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static int m() {
                        Integer a = 42;
                        int i = ++a;
                        //@ assert i == 43;
                        return i;
                    }

                    public static void main(String[] args) {
                        System.out.println("prefix=" + m());
                    }
                }
                """),
        new SemanticCase("increment-sum", "IncrementSum", PROVABLE, "sum=129", """
                public class IncrementSum {
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static int m() {
                        Integer a = 42;
                        int i = a++ + a++;
                        int j = a;
                        //@ assert i == 85;
                        //@ assert j == 44;
                        return i + j;
                    }

                    public static void main(String[] args) {
                        System.out.println("sum=" + m());
                    }
                }
                """),
        new SemanticCase("postfix-call", "PostfixCall", PROVABLE, "call=85", """
                public class PostfixCall {
                    static int id(int x) {
                        return x;
                    }

                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static int m() {
                        Integer a = 42;
                        int i = id(a++);
                        int j = a;
                        //@ assert i == 42;
                        //@ assert j == 43;
                        return i + j;
                    }

                    public static void main(String[] args) {
                        System.out.println("call=" + m());
                    }
                }
                """),
        new SemanticCase("cast-unbox", "CastUnbox", PROVABLE, "cast=42", """
                public class CastUnbox {
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static int m() {
                        Integer a = 42;
                        int i = (int) a;
                        //@ assert i == 42;
                        return i;
                    }

                    public static void main(String[] args) {
                        System.out.println("cast=" + m());
                    }
                }
                """),
        new SemanticCase("cast-object", "CastObject", PROVABLE, "object=nonnull", """
                public class CastObject {
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static void m() {
                        Object o = (Object) 42;
                        //@ assert o != null;
                    }

                    public static void main(String[] args) {
                        m();
                        System.out.println("object=nonnull");
                    }
                }
                """),
        new SemanticCase("number-int", "NumberInt", PROVABLE, "number=nonnull", """
                public class NumberInt {
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static void m() {
                        Number n = 42;
                        //@ assert n != null;
                    }

                    public static void main(String[] args) {
                        m();
                        System.out.println("number=nonnull");
                    }
                }
                """),
        new SemanticCase("conditional-int", "ConditionalInt", PROVABLE, "cond=42", """
                public class ConditionalInt {
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static int m() {
                        Integer a = 42;
                        boolean f = true;
                        int i = f ? a : 0;
                        //@ assert i == 42;
                        return i;
                    }

                    public static void main(String[] args) {
                        System.out.println("cond=" + m());
                    }
                }
                """),
        new SemanticCase("conditional-box", "ConditionalBox", PROVABLE, "box=42", """
                public class ConditionalBox {
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static int m() {
                        boolean f = false;
                        Integer a = f ? 1 : Integer.valueOf(42);
                        int i = a;
                        //@ assert i == 42;
                        return i;
                    }

                    public static void main(String[] args) {
                        System.out.println("box=" + m());
                    }
                }
                """),
        new SemanticCase("array-literal", "ArrayLiteral", PROVABLE, "array=2", """
                public class ArrayLiteral {
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static int m() {
                        Integer[] xs = { 1, 2 };
                        int i = xs[1];
                        //@ assert i == 2;
                        return i;
                    }

                    public static void main(String[] args) {
                        System.out.println("array=" + m());
                    }
                }
                """),
        new SemanticCase("array-store", "ArrayStore", PROVABLE, "store=42", """
                public class ArrayStore {
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static int m() {
                        Integer[] xs = new Integer[2];
                        xs[0] = 42;
                        int i = xs[0];
                        //@ assert i == 42;
                        return i;
                    }

                    public static void main(String[] args) {
                        System.out.println("store=" + m());
                    }
                }
                """),
        new SemanticCase("array-unbox-store", "ArrayUnboxStore", PROVABLE, "unboxstore=42", """
                public class ArrayUnboxStore {
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static int m() {
                        int[] a = new int[1];
                        Integer x = 42;
                        a[0] = x;
                        //@ assert a[0] == 42;
                        return a[0];
                    }

                    public static void main(String[] args) {
                        System.out.println("unboxstore=" + m());
                    }
                }
                """),
        new SemanticCase("foreach-box", "ForeachBox", PROVABLE, "foreachbox=6", """
                public class ForeachBox {
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static int m() {
                        int[] a = { 1, 2, 3 };
                        int s = 0;
                        for (Integer x : a) {
                            s += x;
                        }
                        //@ assert s == 6;
                        return s;
                    }

                    public static void main(String[] args) {
                        System.out.println("foreachbox=" + m());
                    }
                }
                """),
        new SemanticCase("foreach-unbox", "ForeachUnbox", PROVABLE, "foreachunbox=6", """
                public class ForeachUnbox {
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static int m() {
                        Integer[] a = { 1, 2, 3 };
                        int s = 0;
                        for (int x : a) {
                            s += x;
                        }
                        //@ assert s == 6;
                        return s;
                    }

                    public static void main(String[] args) {
                        System.out.println("foreachunbox=" + m());
                    }
                }
                """),
        new SemanticCase("foreach-unbox-label", "ForeachUnboxLabel", PROVABLE, "r=4", """
                public class ForeachUnboxLabel {
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures \\result == 4;
                      @*/
                    public static int m() {
                        Integer[] a = { 1, 2, 3 };
                        int s = 0;
                        outer: for (int x : a) {
                            if (x == 2) {
                                continue outer;
                            }
                            s += x;
                        }
                        return s;
                    }

                    public static void main(String[] args) {
                        System.out.println("r=" + m());
                    }
                }
                """),
        new SemanticCase("foreach-unbox-label-wrong", "ForeachUnboxLabelWrong", UNPROVABLE, "r=4",
            """
                    public class ForeachUnboxLabelWrong {
                        /*@ normal_behavior
                          @ requires true;
                          @ ensures \\result == 1;
                          @*/
                        public static int m() {
                            Integer[] a = { 1, 2, 3 };
                            int s = 0;
                            outer: for (int x : a) {
                                if (x == 2) {
                                    continue outer;
                                }
                                s += x;
                            }
                            return s;
                        }

                        public static void main(String[] args) {
                            System.out.println("r=" + m());
                        }
                    }
                    """),
        new SemanticCase("conditional-byte", "ConditionalByte", PROVABLE, "Byte", """
                public class ConditionalByte {
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static Object m() {
                        byte b = 7;
                        boolean f = true;
                        Object o = f ? b : 2;
                        //@ assert o != null;
                        return o;
                    }

                    public static void main(String[] args) {
                        Object o = m();
                        System.out.println(o.getClass().getSimpleName());
                    }
                }
                """),
        new SemanticCase("conditional-short", "ConditionalShort", PROVABLE, "Short", """
                public class ConditionalShort {
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static Object m() {
                        Byte x = Byte.valueOf((byte) 1);
                        Short y = Short.valueOf((short) 2);
                        boolean f = true;
                        Object o = f ? x : y;
                        //@ assert o != null;
                        return o;
                    }

                    public static void main(String[] args) {
                        Object o = m();
                        System.out.println(o.getClass().getSimpleName());
                    }
                }
                """),
        new SemanticCase("conditional-character", "ConditionalCharacter", PROVABLE, "Character", """
                public class ConditionalCharacter {
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static Object m() {
                        boolean f = true;
                        Object o = f ? ',' : ';';
                        //@ assert o != null;
                        return o;
                    }

                    public static void main(String[] args) {
                        Object o = m();
                        System.out.println(o.getClass().getSimpleName());
                    }
                }
                """),
        new SemanticCase("conditional-long", "ConditionalLong", PROVABLE, "Long", """
                public class ConditionalLong {
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static Object m() {
                        Integer x = Integer.valueOf(1);
                        Long y = Long.valueOf(2L);
                        boolean f = false;
                        Object o = f ? x : y;
                        //@ assert o != null;
                        return o;
                    }

                    public static void main(String[] args) {
                        Object o = m();
                        System.out.println(o.getClass().getSimpleName());
                    }
                }
                """),
        new SemanticCase("foreach-no-block", "ForeachNoBlock", PROVABLE, "foreachblock=6", """
                public class ForeachNoBlock {
                    /*@ normal_behavior
                      @ requires true;
                      @ ensures true;
                      @*/
                    public static int m() {
                        int[] a = { 1, 2, 3 };
                        int s = 0;
                        boolean f = true;
                        if (f)
                            for (Integer x : a) {
                                s += x;
                            }
                        //@ assert s == 6;
                        return s;
                    }

                    public static void main(String[] args) {
                        System.out.println("foreachblock=" + m());
                    }
                }
                """),
        new SemanticCase("for-init-increment", "ForInitIncrement", PROVABLE, "s=2", """
                public class ForInitIncrement {
                    /*@ public normal_behavior
                      @ requires true;
                      @ ensures \\result == 2;
                      @*/
                    public static int m() {
                        int s = 0;
                        Integer i = 0;
                        for (i++; i < 3; i++) { s++; }
                        return s;
                    }

                    public static void main(String[] args) {
                        System.out.println("s=" + m());
                    }
                }
                """),
        new SemanticCase("constant-char-string", "ConstantCharString", PROVABLE, "char=a", """
                public class ConstantCharString {
                    static final char C = 97;

                    /*@ public normal_behavior
                      @ requires true;
                      @ ensures \\result == "a";
                      @*/
                    public static String m() {
                        return "" + C;
                    }

                    public static void main(String[] args) {
                        System.out.println("char=" + m());
                    }
                }
                """),
        new SemanticCase("constant-int-string", "ConstantIntString", PROVABLE, "int=97", """
                public class ConstantIntString {
                    static final int K = 'a';

                    /*@ public normal_behavior
                      @ requires true;
                      @ ensures \\result == "97";
                      @*/
                    public static String m() {
                        return "" + K;
                    }

                    public static void main(String[] args) {
                        System.out.println("int=" + m());
                    }
                }
                """),
        new SemanticCase("cast-char-string", "CastCharString", PROVABLE, "cast=b", """
                public class CastCharString {
                    /*@ public normal_behavior
                      @ requires true;
                      @ ensures \\result == "b";
                      @*/
                    public static String m() {
                        return "" + (char) 98;
                    }

                    public static void main(String[] args) {
                        System.out.println("cast=" + m());
                    }
                }
                """),
        new SemanticCase("cast-int-string", "CastIntString", PROVABLE, "cast=97", """
                public class CastIntString {
                    /*@ public normal_behavior
                      @ requires true;
                      @ ensures \\result == "97";
                      @*/
                    public static String m() {
                        return "" + (int) 'a';
                    }

                    public static void main(String[] args) {
                        System.out.println("cast=" + m());
                    }
                }
                """),
        new SemanticCase("conditional-char-string", "ConditionalCharString", PROVABLE, "s=b", """
                public class ConditionalCharString {
                    /*@ public normal_behavior
                      @ requires true;
                      @ ensures \\result == "b";
                      @*/
                    public static String m() {
                        return "" + (false ? 'a' : 98);
                    }

                    public static void main(String[] args) {
                        System.out.println("s=" + m());
                    }
                }
                """),
        new SemanticCase("qualified-constant-string", "QualifiedConstantString", PROVABLE, "s=ab",
            """
                    public class QualifiedConstantString {
                        static final String S = "b";

                        /*@ public normal_behavior
                          @ requires true;
                          @ ensures \\result == "ab";
                          @*/
                        public static String m() {
                            return "a" + QualifiedConstantString.S;
                        }

                        public static void main(String[] args) {
                            System.out.println("s=" + m());
                        }
                    }
                    """),
        new SemanticCase("conditional-nonconstant-branch", "ConditionalNonConstantBranch",
            UNPROVABLE, "r=false", """
                    public class ConditionalNonConstantBranch {
                        static String s = "z";

                        /*@ public normal_behavior
                          @ requires true;
                          @ ensures \\result;
                          @*/
                        public static boolean m() {
                            return ("x" + (true ? "a" : s)) == "xa";
                        }

                        public static void main(String[] args) {
                            System.out.println("r=" + m());
                        }
                    }
                    """),
        new SemanticCase("object-field-string", "ObjectFieldString", UNPROVABLE, "r=false", """
                public class ObjectFieldString {
                    static final Object O = "b";

                    /*@ public normal_behavior
                      @ requires true;
                      @ ensures \\result;
                      @*/
                    public static boolean m() {
                        return ("a" + ObjectFieldString.O) == "ab";
                    }

                    public static void main(String[] args) {
                        System.out.println("r=" + m());
                    }
                }
                """),
        new SemanticCase("concat-call-side-effect", "ConcatCallSideEffect", UNPROVABLE, "count=1",
            """
                    public class ConcatCallSideEffect {
                        static int count;

                        /*@ public normal_behavior
                          @ ensures \\result == s && count == \\old(count) + 1;
                          @ assignable count;
                          @*/
                        static String tick(String s) {
                            count++;
                            return s;
                        }

                        /*@ public normal_behavior
                          @ ensures count == \\old(count);
                          @ assignable count;
                          @*/
                        public static void m() {
                            String r = "a" + tick("b");
                        }

                        public static void main(String[] args) {
                            m();
                            System.out.println("count=" + count);
                        }
                    }
                    """),
        new SemanticCase("postfix-old-reference", "PostfixOldReference", PROVABLE, "r=true", """
                public class PostfixOldReference {
                    /*@ public normal_behavior
                      @ requires true;
                      @ ensures \\result;
                      @*/
                    public static boolean m() {
                        Integer y = 1000;
                        Integer old = y;
                        Integer r = y++;
                        return r == old;
                    }

                    public static void main(String[] args) {
                        System.out.println("r=" + m());
                    }
                }
                """),
        new SemanticCase("postfix-equality-other-object", "PostfixEqualityOtherObject", UNPROVABLE,
            "r=false", """
                    public class PostfixEqualityOtherObject {
                        /*@ public normal_behavior
                          @ requires true;
                          @ ensures \\result;
                          @*/
                        public static boolean m() {
                            Integer x = new Integer(1000);
                            Integer y = new Integer(1000);
                            return x == y++;
                        }

                        public static void main(String[] args) {
                            System.out.println("r=" + m());
                        }
                    }
                    """),
        new SemanticCase("prefix-equality-other-object", "PrefixEqualityOtherObject", UNPROVABLE,
            "r=false", """
                    public class PrefixEqualityOtherObject {
                        /*@ public normal_behavior
                          @ requires true;
                          @ ensures \\result;
                          @*/
                        public static boolean m() {
                            Integer x = new Integer(1001);
                            Integer y = new Integer(1000);
                            return x == ++y;
                        }

                        public static void main(String[] args) {
                            System.out.println("r=" + m());
                        }
                    }
                    """),
        new SemanticCase("conditional-postfix-null", "ConditionalPostfixNull", PROVABLE, "r=null",
            """
                    public class ConditionalPostfixNull {
                        /*@ public normal_behavior
                          @ requires true;
                          @ ensures \\result == null;
                          @*/
                        public static /*@ nullable @*/ Integer m() {
                            boolean c = false;
                            Integer y = 1;
                            Integer z = null;
                            return c ? y++ : z;
                        }

                        public static void main(String[] args) {
                            System.out.println("r=" + m());
                        }
                    }
                    """),
        new SemanticCase("equality-null-conditional", "EqualityNullConditional", PROVABLE,
            "r=false", """
                    public class EqualityNullConditional {
                        /*@ public normal_behavior
                          @ requires true;
                          @ ensures !\\result;
                          @*/
                        public static boolean m() {
                            boolean c = false;
                            Integer x = 5;
                            return x == (c ? 1 : null);
                        }

                        public static void main(String[] args) {
                            System.out.println("r=" + m());
                        }
                    }
                    """),
        new SemanticCase("equality-boxed-conditional-other-object",
            "EqualityBoxedConditionalOtherObject", UNPROVABLE, "r=false", """
                    public class EqualityBoxedConditionalOtherObject {
                        /*@ public normal_behavior
                          @ requires true;
                          @ ensures \\result;
                          @*/
                        public static boolean m() {
                            boolean c = true;
                            Integer x = new Integer(1);
                            return x == (c ? 1 : null);
                        }

                        public static void main(String[] args) {
                            System.out.println("r=" + m());
                        }
                    }
                    """),
        new SemanticCase("array-initializer-null-conditional", "ArrayInitializerNullConditional",
            PROVABLE, "r=null", """
                    public class ArrayInitializerNullConditional {
                        /*@ public normal_behavior
                          @ requires true;
                          @ ensures \\result == null;
                          @*/
                        public static /*@ nullable @*/ Object m() {
                            boolean c = false;
                            Integer[] a = { c ? 1 : null };
                            return a[0];
                        }

                        public static void main(String[] args) {
                            System.out.println("r=" + m());
                        }
                    }
                    """),
        new SemanticCase("nested-conditional-null", "NestedConditionalNull", PROVABLE, "r=null", """
                public class NestedConditionalNull {
                    /*@ public normal_behavior
                      @ requires true;
                      @ ensures \\result == null;
                      @*/
                    public static /*@ nullable @*/ Integer m() {
                        boolean c1 = true;
                        boolean c2 = false;
                        return c1 ? c2 ? 1 : null : null;
                    }

                    public static void main(String[] args) {
                        System.out.println("r=" + m());
                    }
                }
                """),
        new SemanticCase("nested-conditional-unboxes-against-int",
            "NestedConditionalUnboxesAgainstInt", SPLIT, "npe", """
                    public class NestedConditionalUnboxesAgainstInt {
                        /*@ public normal_behavior
                          @ requires true;
                          @ ensures true;
                          @*/
                        public static /*@ nullable @*/ Integer m() {
                            boolean c1 = true;
                            boolean c2 = false;
                            Integer r = c1 ? (c2 ? 1 : null) : 5;
                            return r;
                        }

                        public static void main(String[] args) {
                            try {
                                m();
                                System.out.println("no-npe");
                            } catch (NullPointerException e) {
                                System.out.println("npe");
                            }
                        }
                    }
                    """),
        new SemanticCase("shadowed-wrapper-name", "ShadowedWrapperName", PROVABLE, "r=43", """
                public class ShadowedWrapperName {
                    static class Integer {
                    }

                    /*@ public normal_behavior
                      @ requires true;
                      @ ensures \\result == 43;
                      @*/
                    public static int m() {
                        java.lang.Integer a = 42;
                        a++;
                        int i = a;
                        return i;
                    }

                    public static void main(String[] args) {
                        System.out.println("r=" + m());
                    }
                }
                """),
        new SemanticCase("array-initializer-nested", "ArrayInitializerNested", PROVABLE, "r=2", """
                public class ArrayInitializerNested {
                    /*@ public normal_behavior
                      @ requires true;
                      @ ensures \\result == 2;
                      @*/
                    public static int m() {
                        int[][] a = { { 1 }, { 2, 3 } };
                        return a[1].length;
                    }

                    public static void main(String[] args) {
                        System.out.println("r=" + m());
                    }
                }
                """),
        new SemanticCase("array-initializer-nested-box", "ArrayInitializerNestedBox", PROVABLE,
            "r=3", """
                    public class ArrayInitializerNestedBox {
                        /*@ public normal_behavior
                          @ requires true;
                          @ ensures \\result == 3;
                          @*/
                        public static int m() {
                            Integer[][] a = { { 1 }, { 2, 3 } };
                            return a[1][1];
                        }

                        public static void main(String[] args) {
                            System.out.println("r=" + m());
                        }
                    }
                    """),
        new SemanticCase("array-initializer-nested-unbox", "ArrayInitializerNestedUnbox", PROVABLE,
            "r=3", """
                    public class ArrayInitializerNestedUnbox {
                        /*@ public normal_behavior
                          @ requires true;
                          @ ensures \\result == 3;
                          @*/
                        public static int m() {
                            Integer x = 3;
                            int[][] a = { { 1 }, { 2, x } };
                            return a[1][1];
                        }

                        public static void main(String[] args) {
                            System.out.println("r=" + m());
                        }
                    }
                    """),
        new SemanticCase("array-annotated-dimension", "ArrayAnnotatedDimension", PROVABLE, "r=1",
            """
                    public class ArrayAnnotatedDimension {
                        @java.lang.annotation.Target(java.lang.annotation.ElementType.TYPE_USE)
                        @interface A { }

                        /*@ public normal_behavior
                          @ requires true;
                          @ ensures \\result == 1;
                          @*/
                        public static int m() {
                            java.lang.Integer @A [] a = { 1 };
                            return a[0];
                        }

                        public static void main(String[] args) {
                            System.out.println("r=" + m());
                        }
                    }
                    """),
        new SemanticCase("assert-boxed-condition", "AssertBoxedCondition", PROVABLE, "r=1", """
                public class AssertBoxedCondition {
                    /*@ public normal_behavior
                      @ requires true;
                      @ ensures \\result == 1;
                      @*/
                    public static int m() {
                        Boolean b = true;
                        assert b;
                        return 1;
                    }

                    public static void main(String[] args) {
                        System.out.println("r=" + m());
                    }
                }
                """),
        new SemanticCase("condition-loop-boxed", "ConditionLoopBoxed", PROVABLE, "r=0", """
                public class ConditionLoopBoxed {
                    /*@ public normal_behavior
                      @ requires true;
                      @ ensures \\result == 0;
                      @*/
                    public static int m() {
                        Boolean z = false;
                        int i = 0;
                        while (z) {
                            i++;
                        }
                        return i;
                    }

                    public static void main(String[] args) {
                        System.out.println("r=" + m());
                    }
                }
                """),
        new SemanticCase("array-dimension-boxed", "ArrayDimensionBoxed", PROVABLE, "r=5", """
                public class ArrayDimensionBoxed {
                    /*@ public normal_behavior
                      @ requires true;
                      @ ensures \\result == 5;
                      @*/
                    public static int m() {
                        Integer n = 2;
                        int[] a = new int[n];
                        Integer m = 3;
                        Integer[] b = new Integer[m];
                        return a.length + b.length;
                    }

                    public static void main(String[] args) {
                        System.out.println("r=" + m());
                    }
                }
                """));

    @TestFactory
    Stream<DynamicTest> corpus() {
        return CASES.stream()
                .map(c -> DynamicTest.dynamicTest(c.name(), () -> runCase(c)));
    }

    private static void runCase(SemanticCase c) throws Exception {
        Path dir = Files.createTempDirectory("autoboxing-" + c.name());
        try {
            runInKey(c, dir);
            runOnJdk(c, dir);
        } finally {
            deleteRecursively(dir);
        }
    }

    private static void runInKey(SemanticCase c, Path dir) throws Exception {
        Path file = dir.resolve(c.className() + ".java");
        Files.writeString(file, c.source());
        KeYEnvironment<?> env = KeYEnvironment.load(file);
        try {
            Contract contract = env.getProofContracts().stream()
                    .filter(candidate -> candidate.getTarget() instanceof IProgramMethod method
                            && method.getMethodDeclaration().getName().equals("m"))
                    .findFirst()
                    .orElseThrow(() -> new AssertionError(
                        "no contract for method m in " + c.name()));
            Proof proof = env.createProof(contract.createProofObl(env.getInitConfig()));
            ProofStarter starter = new ProofStarter(false);
            starter.init(proof);
            starter.start();

            switch (c.kind()) {
                case PROVABLE -> assertTrue(proof.closed(),
                    () -> c.name() + " must be provable, open goals: " + proof.openGoals());
                case SPLIT -> {
                    assertFalse(proof.closed(), () -> c.name() + " must split, but closed");
                    assertTrue(anyOpenGoalMentionsNull(proof),
                        () -> c.name() + " must leave a null obligation, open goals: "
                            + proof.openGoals());
                }
                case UNPROVABLE -> assertFalse(proof.closed(),
                    () -> c.name() + " is false in Java, but its proof closed");
                default -> throw new AssertionError("unknown corpus kind: " + c.kind());
            }
        } finally {
            env.dispose();
        }
    }

    private static boolean anyOpenGoalMentionsNull(Proof proof) {
        for (var goal : proof.openGoals()) {
            String label = goal.node().getNodeInfo().getBranchLabel();
            if (label != null && label.contains("Null")) {
                return true;
            }
            if (goal.sequent().succedent().isEmpty()
                    || goal.sequent().toString().contains("null")) {
                return true;
            }
        }
        return false;
    }

    /**
     * Compiles and runs the case with the JDK in this process, so the expected output is checked
     * against the real Java semantics instead of being trusted as a literal.
     */
    private static void runOnJdk(SemanticCase c, Path dir) throws Exception {
        JavaCompiler compiler = ToolProvider.getSystemJavaCompiler();
        assertNotNull(compiler, "a JDK is required to run the Java baseline");
        Path classes = Files.createDirectories(dir.resolve("classes"));
        Path file = dir.resolve(c.className() + ".java");
        Files.writeString(file, c.source());
        int status = compiler.run(null, null, null, "--release", "21", "-proc:none",
            "-d", classes.toString(), file.toString());
        assertEquals(0, status, () -> c.name() + " must compile with javac");
        assertEquals(c.expectedOutput(), runMain(c.className(), classes),
            () -> c.name() + " must print the recorded output");
    }

    private static String runMain(String className, Path classes) throws Exception {
        URL[] classPath = { classes.toUri().toURL() };
        try (URLClassLoader loader =
            new URLClassLoader(classPath, ClassLoader.getPlatformClassLoader())) {
            Class<?> mainClass = loader.loadClass(className);
            ByteArrayOutputStream captured = new ByteArrayOutputStream();
            PrintStream original = System.out;
            try (PrintStream out = new PrintStream(captured, true, StandardCharsets.UTF_8)) {
                System.setOut(out);
                try {
                    mainClass.getMethod("main", String[].class)
                            .invoke(null, (Object) new String[0]);
                } catch (InvocationTargetException e) {
                    throw new AssertionError(className + " threw " + e.getCause(), e.getCause());
                }
            } finally {
                System.setOut(original);
            }
            return captured.toString(StandardCharsets.UTF_8).strip();
        }
    }

    private static void deleteRecursively(Path dir) throws Exception {
        try (var paths = Files.walk(dir)) {
            paths.sorted(Comparator.reverseOrder()).forEach(path -> {
                try {
                    Files.deleteIfExists(path);
                } catch (Exception e) {
                    // Best effort: the temp directory is outside the repository.
                }
            });
        }
    }
}
