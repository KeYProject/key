/**
 * This package provides the functionality of translating JML constructs into KeY constructs.
 * {@link de.uka.ilkd.key.speclang.njml.JmlIO} is the entry facade for the end-developer.
 * <p>
 * JML is parsed by JMLtk together with the surrounding Java file; the parsed specifications stay
 * in the JMLtk AST (contracts on {@code NodeWithContracts} nodes, class-level constructs as
 * members of the JMLtk type) and are consumed by the KeY front-end via
 * {@code KeYJPMapping}. {@link de.uka.ilkd.key.speclang.njml.JmlAstTranslator} translates the
 * typed JMLtk AST nodes directly into KeY terms using
 * {@link de.uka.ilkd.key.speclang.njml.JmlTermFactory}.
 *
 * @author Alexander Weigl
 * @version 1 (6/2/21)
 */
package de.uka.ilkd.key.speclang.njml;
