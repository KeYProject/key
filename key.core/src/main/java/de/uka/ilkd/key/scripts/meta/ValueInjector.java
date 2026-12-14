/* This file is part of KeY - https://key-project.org
 * KeY is licensed under the GNU General Public License Version 2, 
 * or (at your option) any later version.
 * SPDX-License-Identifier: GPL-2.0-or-later */
package de.uka.ilkd.key.scripts.meta;

import java.util.*;
import java.util.stream.Collectors;

import de.uka.ilkd.key.scripts.ProofScriptCommand;
import de.uka.ilkd.key.scripts.ScriptCommandAst;

import org.key_project.util.java.IntegerUtil;

import org.checkerframework.checker.nullness.qual.MonotonicNonNull;
import org.jspecify.annotations.NonNull;
import org.jspecify.annotations.Nullable;

/// Injects values from script arguments into annotated parameter objects.
/// Handles type conversion using registered [Converter] instances and validates
/// parameters that implement [VerifyableParameters].
///
/// @author Alexander Weigl
/// @version 1 (29.03.17)
public class ValueInjector {
    /**
     * A default instance
     *
     * @see #getInstance()
     */
    private static @MonotonicNonNull ValueInjector instance;

    /**
     * A mapping between desired types and suitable @{@link Converter}.
     * <p>
     * Should be
     *
     * <pre>
     * T --> StringConverter<T>
     * </pre>
     */
    private final Map<ConverterKey<?, ?>, Converter<?, ?>> converters = new HashMap<>();

    /**
     * @param source
     * @param target
     * @param <S>
     * @param <T>
     */
    private record ConverterKey<S extends @Nullable Object, T extends @Nullable Object>(
            Class<S> source, Class<T> target) {
    }

    public interface VerifyableParameters {
        void verifyParameters() throws IllegalArgumentException, InjectionException;
    }

    /**
     * Injects the given {@code arguments} in the {@code obj}. For more details see
     * {@link #inject(Object, ScriptCommandAst)}
     *
     * @param command a proof script command
     * @param obj a parameter class with annotation
     * @param arguments a non-null map of string pairs
     * @param <T> an arbitrary type
     * @return the same object as {@code obj}
     * @throws ArgumentRequiredException a required argument was not given in {@code arguments}
     * @throws InjectionReflectionException an access on some reflection methods occurred
     * @throws NoSpecifiedConverterException unknown type for the current converter map
     * @throws ConversionException an converter could not translate the given value in arguments
     */
    public static <T> T injection(ProofScriptCommand command, @NonNull T obj,
            ScriptCommandAst arguments) throws InjectionException {
        return getInstance().inject(obj, arguments);
    }

    /**
     * Returns the default instance of a {@link ValueInjector} Use with care. No multi-threading.
     *
     * @return a static reference to the default converter.
     * @see #createDefault()
     */
    public static ValueInjector getInstance() {
        if (instance == null) {
            instance = createDefault();
        }
        return instance;
    }

    /**
     * Returns a fresh instance of a {@link ValueInjector} with the support for basic primitive data
     * types.
     *
     * @return a fresh instance
     */
    public static ValueInjector createDefault() {
        ValueInjector vi = new ValueInjector();
        vi.addConverter(Integer.class, String.class, Integer::parseInt);
        vi.addConverter(Long.class, String.class, Long::parseLong);
        vi.addConverter(Boolean.class, String.class, Boolean::parseBoolean);
        vi.addConverter(Double.class, String.class, Double::parseDouble);
        vi.addConverter(String.class, String.class, (String s) -> s);
        vi.addConverter(Boolean.TYPE, String.class, Boolean::parseBoolean);
        vi.addConverter(Byte.TYPE, String.class, Byte::parseByte);
        vi.addConverter(Character.TYPE, String.class, (String s) -> s.charAt(0));
        vi.addConverter(Short.TYPE, String.class, Short::parseShort);
        vi.addConverter(Integer.TYPE, String.class, Integer::parseInt);
        vi.addConverter(Long.TYPE, String.class, Long::parseLong);
        vi.addConverter(Double.TYPE, String.class, Double::parseDouble);
        vi.addConverter(Float.TYPE, String.class, Float::parseFloat);
        vi.addConverter(Integer.TYPE, Integer.class, (Integer i) -> (int) i);
        vi.addConverter(Double.TYPE, Double.class, d -> d);
        vi.addConverter(Boolean.TYPE, Boolean.class, b -> b);

        return vi;
    }

    /**
     * Injects the converted version of the given {@code arguments} in the given {@code obj}.
     *
     * @param <T> type safety
     * @param obj a non-null instance of a parameter class (with annotation)
     * @param arguments a non-null string map
     * @return the same object as {@code obj}
     * @throws ArgumentRequiredException a required argument was not given in {@code arguments}
     * @throws InjectionReflectionException an access on some reflection methods occurred
     * @throws NoSpecifiedConverterException unknown type for the current converter map
     * @throws ConversionException an converter could not translate the given value in arguments
     * @see Option
     * @see Flag
     */
    public <T> T inject(T obj, ScriptCommandAst arguments)
            throws InjectionException {
        List<ProofScriptArgument> meta = ArgumentsLifter.inferScriptArguments(obj.getClass());

        Set<Object> handledOptions = new HashSet<>();
        for (ProofScriptArgument arg : meta) {
            for (Object handled : injectIntoField(arg, arguments, obj)) {
                handledOptions.add(Objects.requireNonNull(handled, "handled argument"));
            }
        }

        Optional<String> unhandled = arguments.namedArgs().keySet().stream()
                .filter(it -> !handledOptions.contains(it))
                .findAny();
        if (unhandled.isPresent()) {
            throw new UnknownArgumentException(String.format(
                "Unknown option %s (with value %s) was provided. For command: '%s'",
                unhandled.get(),
                arguments.namedArgs().get(unhandled.get()),
                arguments.commandName()));
        }

        Optional<Integer> unhandledPos = IntegerUtil.indexRangeOf(arguments.positionalArgs())
                .stream()
                .filter(it -> !handledOptions.contains(it))
                .findAny();
        if (unhandledPos.isPresent()) {
            throw new UnknownArgumentException(String.format(
                "Unexpected positional argument or flag provided: %s",
                arguments.positionalArgs().get(unhandledPos.get())));
        }

        if (obj instanceof VerifyableParameters vp) {
            try {
                vp.verifyParameters();
            } catch (IllegalArgumentException e) {
                throw new InjectionException(e);
            }
        }

        return obj;
    }

    @SuppressWarnings("unchecked")
    private Map<String, Object> getStringMap(Object obj, ProofScriptArgument vararg)
            throws InjectionReflectionException {
        try {
            Map<String, Object> map = (Map<String, Object>) vararg.getField().get(obj);
            if (map == null) {
                map = new HashMap<>();
                vararg.getField().set(obj, map);
            }
            return map;
        } catch (IllegalAccessException e) {
            throw new InjectionReflectionException(
                "Error on using reflection on class " + obj.getClass(), e);
        }
    }

    private List<?> injectIntoField(ProofScriptArgument meta, ScriptCommandAst args, Object obj)
            throws InjectionReflectionException, ArgumentRequiredException, ConversionException,
            NoSpecifiedConverterException {
        Object val = null;
        List<?> handled = List.of();
        if (meta.isPositional()) {
            final var idx = meta.getArgumentPosition();
            if (idx < args.positionalArgs().size()) {
                val = args.positionalArgs().get(idx);
                handled = List.of(idx);
            }
        }

        if (meta.isPositionalVarArgs()) {
            val = args.positionalArgs();
            handled = IntegerUtil.indexRangeOf(args.positionalArgs());
        }

        if (meta.isOptionalVarArgs()) {
            OptionalVarargs ov = Objects.requireNonNull(meta.getOptionalVarArgs());
            // the annotation declares the value class of the map; the wildcard is erased here
            @SuppressWarnings("unchecked")
            final Class<Object> targetType = (Class<Object>) ov.as();
            Map<String, Object> result = new TreeMap<>();
            for (var entry : args.namedArgs().entrySet()) {
                if (entry.getKey().startsWith(ov.prefix())) {
                    result.put(entry.getKey(),
                        convert(entry.getValue(), targetType));
                }
            }
            val = result;
            handled = new ArrayList<>(result.keySet());
        }

        if (meta.isOption()) {
            val = args.namedArgs().get(meta.getName());
            handled = List.of(meta.getName());
        }

        if (meta.isFlag()) {
            val = args.namedArgs().get(meta.getName());
            if (val == null) {
                // can also be given w/o colon or equal sign, e.g., "command hide;"
                int argNo = 0;
                for (Object arg : args.positionalArgs()) {
                    String s = convert(arg, String.class);
                    if (s.equals(meta.getName())) {
                        val = Boolean.TRUE;
                        handled = List.of(argNo);
                        break;
                    }
                    argNo++;
                }
            } else {
                handled = List.of(meta.getName());
            }
        }

        try {
            meta.getField().setAccessible(true);
            if (val == null) {
                if (meta.isRequired() && meta.getField().get(obj) == null) {
                    throw new ArgumentRequiredException(String.format(
                        "Argument %s (of type %s) is required, but %s was given. For command class: '%s'",
                        meta.getName(), meta.getField().getType().getSimpleName(), null,
                        meta.getField().getDeclaringClass()));
                }
            } else {
                Object value = convert(meta, val);
                meta.getField().set(obj, value);
            }
        } catch (IllegalAccessException e) {
            throw new InjectionReflectionException("Could not inject values via reflection", e);
        }
        return handled;
    }

    @SuppressWarnings("unchecked") // the values are injected reflectively; the cast reflects the
    // caller-declared collection types
    private Object convert(ProofScriptArgument meta, Object val)
            throws NoSpecifiedConverterException, ConversionException {
        if (meta.isPositionalVarArgs()) {
            var source = (List<?>) val;
            var seq = new ArrayList<>();
            // the annotation declares the element class; the wildcard is erased here
            @SuppressWarnings("unchecked")
            final Class<Object> targetType =
                (Class<Object>) Objects.requireNonNull(meta.getPositionalVarargs()).as();
            for (var o : source) {
                seq.add(convert(Objects.requireNonNull(o, "vararg value"), targetType));
            }
            return seq;
        }

        if (meta.isOptionalVarArgs()) {
            var source = (Map<String, ?>) val;
            var seq = new TreeMap<String, Object>();
            // the annotation declares the value class of the map; the wildcard is erased here
            @SuppressWarnings("unchecked")
            final Class<Object> targetType =
                (Class<Object>) Objects.requireNonNull(meta.getOptionalVarArgs()).as();
            for (var o : source.entrySet()) {
                seq.put(o.getKey(),
                    convert(Objects.requireNonNull(o.getValue(), "vararg value"), targetType));
            }
            return seq;
        }

        // the field's declared class is erased to a non-null Object here
        @SuppressWarnings("unchecked")
        final Class<Object> targetType = (Class<Object>) meta.getField().getType();
        return convert(targetType, val);
    }

    @SuppressWarnings("unchecked")
    public <T> T convert(Class<T> targetType, Object val)
            throws NoSpecifiedConverterException, ConversionException {
        var converter = (Converter<Object, Object>) getConverter(targetType, val.getClass());
        try {
            return (T) converter.convert(val);
        } catch (Exception e) {
            throw new ConversionException(
                String.format("Could not convert value '%s' from type '%s' to type '%s'",
                    ScriptCommandAst.asReadableString(val),
                    val.getClass().getSimpleName(), targetType.getSimpleName()),
                e);
        }
    }

    public <T> T convert(Object val, Class<T> type)
            throws NoSpecifiedConverterException, ConversionException {
        @SuppressWarnings("unchecked")
        var converter = (Converter<T, Object>) getConverter(type, val.getClass());

        try {
            return converter.convert(val);
        } catch (Exception e) {
            throw new ConversionException(
                String.format("Could not convert value %s (%s) to type %s", val, val.getClass(),
                    type),
                e);
        }
    }

    /**
     * Registers the given converter for the specified class.
     *
     * @param ret a class
     * @param conv a converter for the given class
     * @param <T> an arbitrary type
     */
    public <R, T> void addConverter(Class<R> ret, Class<T> arg, Converter<R, T> conv) {
        converters.put(new ConverterKey<>(arg, ret), conv);
    }

    public <R, T> void addConverter(Converter<R, T> conv) {
        var m = conv.getClass().getMethods()[0];
        converters.put(new ConverterKey<>(m.getReturnType(), m.getParameterTypes()[0]), conv);
    }

    /**
     * Finds a converter for the given class.
     *
     * @param <R> the result type
     * @param <T> the source type
     * @param ret the result type class
     * @param arg the source type class
     * @return a suitable converter (registered) converter for the requested class. null if no such
     *         converter is known.
     */
    @SuppressWarnings("unchecked")
    public <R, T> @NonNull Converter<R, T> getConverter(Class<R> ret, Class<T> arg)
            throws NoSpecifiedConverterException {
        if (ret.isAssignableFrom(arg)) {
            return (T it) -> (R) it;
        }
        Converter<R, T> result = (Converter<R, T>) converters.get(new ConverterKey<>(arg, ret));
        if (result == null) {
            throw new NoSpecifiedConverterException(
                "No converter registered for class: " + ret.getName() + " from " + arg.getName());
        }
        return result;
    }

    @Override
    public String toString() {
        return "%s(%s)".formatted(
            getClass().getName(),
            converters.keySet().stream().map(Record::toString).collect(Collectors.joining(",\n")));
    }
}
