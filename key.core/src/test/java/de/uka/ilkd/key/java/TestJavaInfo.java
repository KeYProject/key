/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.java;

import java.io.File;
import java.nio.file.Paths;
import java.util.Collection;
import java.util.List;
import java.util.Objects;

import de.uka.ilkd.key.java.ast.abstraction.KeYJavaType;
import de.uka.ilkd.key.java.transformations.pipeline.PipelineConstants;
import de.uka.ilkd.key.proof.Proof;
import de.uka.ilkd.key.proof.ProofAggregate;
import de.uka.ilkd.key.util.HelperClassForTests;

import org.key_project.util.collection.ImmutableList;

import com.github.javaparser.ast.Node;
import com.github.javaparser.resolution.declarations.AssociableToAST;
import org.junit.jupiter.api.AfterEach;
import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.*;


/**
 * This class tests several methods of the JavaInfo class
 */
// The fixtures are assigned in @BeforeAll; the Initialization Checker cannot see that lifecycle.
@SuppressWarnings("initialization.static.field.uninitialized")
public class TestJavaInfo {

    public static final String testfile = HelperClassForTests.TESTCASE_DIRECTORY + File.separator
        + "javainfo" + File.separator + "testJavaInfo.key";

    private static Services services;
    private static JavaInfo javaInfo;

    @BeforeAll
    static void setUp() {
        if (services == null || javaInfo == null) {
            final ProofAggregate agg = HelperClassForTests.parse(Paths.get(testfile));
            final Proof firstProof = Objects.requireNonNull(agg.getFirstProof(),
                "the parsed test file must contain at least one proof");
            services = firstProof.getServices();
            javaInfo = services.getJavaInfo();
        }
    }

    @AfterEach
    public void tearDown() {}

    @Test
    public void testRetrieveArrayTypeByJLSName() {
        assertNotNull(javaInfo.getKeYJavaType("[I"), "Did not find [I");

        assertNotNull(javaInfo.getKeYJavaType("[Ljava.lang.Object"),
            "Did not find [java.lang.Object");
    }

    @Test
    public void testRetrieveArrayTypeByAlternativeName() {
        assertNotNull(javaInfo.getKeYJavaType("int[]"), "Did not find int[]");

        assertNotNull(javaInfo.getKeYJavaType("java.lang.Object[]"),
            "Did not find java.lang.Object[]");
    }

    @Test
    public void testGetAllSubtypes() {
        assertNotNull(javaInfo.getAllSubtypes(services.getJavaInfo().getJavaLangObject()),
            "No subtypes of java.lang.Object?");
        // attention this test is not for fun, there are some methods deoending on
        // this property
        assertFalse(
            javaInfo.getAllSubtypes(services.getJavaInfo().getJavaLangObject())
                    .contains(javaInfo.getJavaLangObject()),
            "The method getAllSubtypes must not contain the type itself");
    }

    @Test
    public void testGetAllSupertypes() {
        KeYJavaType rte = javaInfo.getKeYJavaType("java.lang.RuntimeException");
        assertNotNull(rte, "Did not find class java.lang.RuntimeException");
        final List<KeYJavaType> allSupertypes = javaInfo.getAllSupertypes(rte);

        assertNotNull(allSupertypes, "No supertypes of java.lang.RuntimeException?");

        assertTrue(allSupertypes.contains(rte),
            "The method getAllSupertypes must contain the type itself");
    }

    @Test
    public void testFindArrayLength() {
        KeYJavaType intarray = javaInfo.getKeYJavaType("int[]");
        assertNotNull(javaInfo.getAttribute("length", intarray),
            "Could not find length attribute for arrays: ");

    }

    private static final String[] implictFieldsClassOnly = {
        PipelineConstants.IMPLICIT_CLASS_ERRONEOUS,
        PipelineConstants.IMPLICIT_CLASS_INIT_IN_PROGRESS,
        PipelineConstants.IMPLICIT_CLASS_INITIALIZED, PipelineConstants.IMPLICIT_CLASS_PREPARED };

    private static final String[] generalImplicitFields = {
        PipelineConstants.IMPLICIT_CREATED, PipelineConstants.IMPLICIT_INITIALIZED };


    @Test
    public void testFindImplicitAttributesForClassTypesOnly() {
        KeYJavaType obj = Objects.requireNonNull(javaInfo.getKeYJavaType("java.lang.Object"),
            "type java.lang.Object must be known");
        for (String generalImplicitField : generalImplicitFields) {
            assertNotNull(javaInfo.lookupVisibleAttribute(generalImplicitField, obj),
                "Could not find " + generalImplicitField + "attribute for arrays.");
        }
        for (String anImplictFieldsClassOnly : implictFieldsClassOnly) {
            assertNotNull(javaInfo.lookupVisibleAttribute(anImplictFieldsClassOnly, obj),
                "Could not find " + anImplictFieldsClassOnly + "attribute for arrays.");
        }
    }

    /**
     * Important getAttribute methods of javaInfo must return only local declared attributes
     */
    @Test
    public void testFindAttributesLocallyDeclaredOnly() {
        KeYJavaType obj = javaInfo.getKeYJavaType("java.lang.Object");

        KeYJavaType rte = javaInfo.getKeYJavaType("java.lang.RuntimeException");


        assertNotNull(javaInfo.getAttribute(PipelineConstants.IMPLICIT_CREATED, obj),
            "Did not find locally declared attribute " + PipelineConstants.IMPLICIT_CREATED);

        assertNull(javaInfo.getAttribute(PipelineConstants.IMPLICIT_CREATED, rte),
            "Attribute " + PipelineConstants.IMPLICIT_CREATED
                + " is locally declared in class java.lang.Object and should not be "
                + "returned by this method for type java.lang.RuntimeException");

    }

    /**
     * tests if the common subtypes of two sorts are correctly determined
     */
    @Test
    public void testGetCommonSubtypes() {

        final KeYJavaType ae = Objects.requireNonNull(
            javaInfo.getKeYJavaType("java.lang.ArithmeticException"),
            "type java.lang.ArithmeticException must be known");
        final KeYJavaType npe = Objects.requireNonNull(
            javaInfo.getKeYJavaType("java.lang.NullPointerException"),
            "type java.lang.NullPointerException must be known");

        assertEquals(0, javaInfo.getCommonSubtypes(ae, npe).size());

        final KeYJavaType obj = Objects.requireNonNull(javaInfo.getKeYJavaType("java.lang.Object"),
            "type java.lang.Object must be known");
        final KeYJavaType rte = Objects.requireNonNull(
            javaInfo.getKeYJavaType("java.lang.RuntimeException"),
            "type java.lang.RuntimeException must be known");

        long start = System.currentTimeMillis();

        final ImmutableList<KeYJavaType> commons = javaInfo.getCommonSubtypes(obj, rte);
        assertEquals(commons, javaInfo.getAllSubtypes(rte).prepend(rte));


        long end = System.currentTimeMillis();
        final long duration = end - start;

        // test caching
        long durationCache = 0;
        for (int i = 0; i < 1000; i++) {
            start = System.currentTimeMillis();
            final ImmutableList<KeYJavaType> commonsCache = javaInfo.getCommonSubtypes(obj, rte);
            end = System.currentTimeMillis();
            assertEquals(commonsCache, commons, "Cache inconsistence");
            durationCache += end - start;
        }
        assertTrue(durationCache / 1000 < duration | duration == 0 && durationCache / 1000 == 0,
            "Performance problem with caching common subsorts");


    }

    /**
     * test getPrimtiveKeYJavaType
     */
    @Test
    public void testGetPrimitiveKJT() {
        final String[] primitiveTypeNames =
            { "long", "int", "short", "byte", "char", "boolean" };

        for (String primitiveTypeName : primitiveTypeNames) {
            assertNotNull(javaInfo.getPrimitiveKeYJavaType(primitiveTypeName),
                "Type" + primitiveTypeName + " not found");
        }

        assertNull(javaInfo.getPrimitiveKeYJavaType("java.lang.Object"),
            "Ooops, non primitive type found");
        assertNull(javaInfo.getPrimitiveKeYJavaType("myOwnType"), "Ooops, non existing type found");
    }

    @Test
    public void resolvingATypeNameLeavesTheClassDeclarationUnchanged() {
        KeYJavaType object = javaInfo.getJavaLangObject();
        Node declaration = javaInfo.getKeYProgModelInfo().rec2key().resolveType(object)
                .asReferenceType().getTypeDeclaration().flatMap(AssociableToAST::toAst)
                .orElseThrow();
        int children = declaration.getChildNodes().size();
        assertNotNull(javaInfo.getTypeByClassName("String", object));
        assertEquals(children, declaration.getChildNodes().size(),
            "the temporary type of the resolution must not stay in the class declaration");
    }

    /**
     * The synthetic {@code __Default__} execution-context class is registered in the type model but
     * must not leak into user-facing type enumerations: {@link JavaInfo#getAllKeYJavaTypes()} (i.e.
     * {@code getAllKeYJavaTypes(false)}) has to hide it, while
     * {@link JavaInfo#getAllKeYJavaTypes(boolean) getAllKeYJavaTypes(true)} still exposes it.
     */
    @Test
    public void testInternalTypesHiddenFromEnumeration() {
        // materialize + mark the synthetic __Default__ class
        javaInfo.getDefaultExecutionContext();
        final KeYJavaType def =
            javaInfo.getTypeByClassName(JavaInfo.DEFAULT_EXECUTION_CONTEXT_CLASS);
        assertNotNull(def, "__Default__ should be registered by getDefaultExecutionContext()");
        assertTrue(def.isInternal(), "__Default__ must be marked internal");

        final Collection<KeYJavaType> userTypes = javaInfo.getAllKeYJavaTypes(); // == (false)
        final Collection<KeYJavaType> allTypes = javaInfo.getAllKeYJavaTypes(true);

        assertTrue(allTypes.contains(def),
            "getAllKeYJavaTypes(true) must include the synthetic __Default__ class");
        assertFalse(userTypes.contains(def),
            "getAllKeYJavaTypes() must hide the synthetic __Default__ class");

        // the default view is exactly the non-internal types: a subset of the full view that
        // contains no internal type and differs from it by precisely the one hidden type.
        assertTrue(allTypes.containsAll(userTypes), "user types must be a subset of all types");
        for (final KeYJavaType kjt : userTypes) {
            assertFalse(kjt.isInternal(),
                "getAllKeYJavaTypes() must not contain any internal type: " + kjt.getName());
        }
        assertEquals(allTypes.size() - 1, userTypes.size(),
            "exactly the one internal type (__Default__) should be filtered out");
    }

}
