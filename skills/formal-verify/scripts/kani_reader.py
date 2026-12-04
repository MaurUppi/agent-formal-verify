# Copyright (c) 2026 Michael Denyer
# SPDX-License-Identifier: GPL-3.0-only
"""Read a Kani harness file's surface and match its harnesses to those that Kani compiles from it."""
import functools
import re
import sys
import tempfile
from collections import Counter
from pathlib import Path
from typing import NamedTuple

sys.dont_write_bytecode = True
import kani
import runner
import storage
from rust_source import after_closing, normalized, rust_masks
from surface import Surface, collapse

# A harness's owner is its qualified function name, and a module item's owner is the module's path, or `crate` for the
# file's root. A Kani form outside those modules has no owner.
KANI_KEY = re.compile(r"(harness |module )(.+?)( #\d+)?", re.DOTALL)
KANI_FORM = ("assume ", "cover ", "stub ")


class RustFunction(NamedTuple):
    name: str
    start: int
    keyword: int
    body: int
    end: int
    method: bool = False


RUST_ITEM = re.compile(r"\b(fn|mod)\s+((?:r#)?\w+)\b|\b(impl|trait)\b")


def rust_functions(source):
    """Locate free functions, methods in `impl` and trait blocks outside function bodies and inline modules, and leave
    macro and other item bodies opaque.

    A method's name puts its block's header between angle brackets, such as `proofs::<impl kani::Arbitrary for
    State>::any`.
    """
    mask = source.without_comments_or_strings
    functions, modules, opaque, counts = [], [], [], {}

    def walk(start, end, namespace=(), in_function=False, in_body=False, in_block=False):
        i, boundary, item = start, start, None
        while i < end:
            if match := RUST_ITEM.match(mask, i):
                # An `impl` after a pending item, such as `fn f() -> impl Trait`, is a type, not a block.
                if match[3] is None:
                    item = (match[1], match[2], match.start())
                elif item is None and not in_body:
                    item = (match[3], None, match.start())
                i = match.end()
            elif mask[i] in "([":
                stop = after_closing(mask, i)
                header = mask[boundary:i].rstrip()
                if header.endswith("!"):
                    opaque.append((i, stop))
                i = stop
            elif mask[i] == "{":
                stop = after_closing(mask, i)
                header = mask[boundary:i].rstrip()
                macro = re.search(r"\b(?:\w+\s*!|macro_rules\s*!\s*\w+)$", header)
                if item and item[0] == "fn":
                    # A const argument sits between generic delimiters. A braced type macro names its macro before !.
                    # Both belong to the signature; the brace after a never return type opens the function body.
                    const_argument = header.endswith(("<", ",", "=")) and re.compile(r"\s*[,>]").match(mask, stop)
                    if macro or const_argument:
                        if macro:
                            opaque.append((i, stop))
                        i = stop
                        continue
                if item and item[0] in ("impl", "trait"):
                    # A braced const argument in the header ends before the next generic argument or closing angle.
                    if re.compile(r"\s*[,>]").match(mask, stop):
                        i = stop
                        continue
                    walk(i + 1, stop - 1, (*namespace, f"<{normalized(source.uncommented[item[2]:i])}>"), in_body=True, in_block=True)
                elif item and not macro:
                    kind, name, keyword = item
                    qualified = (*namespace, name)
                    if kind == "fn":
                        owner = "::".join(qualified)
                        counts[owner] = counts.get(owner, 0) + 1
                        suffix = f"[{counts[owner]}]" if counts[owner] > 1 else ""
                        functions.append(RustFunction(owner + suffix, boundary, keyword, i, stop, method=in_block))
                    else:
                        modules.append(RustFunction("::".join(qualified), boundary, keyword, i, stop))
                    walk(i + 1, stop - 1, qualified, kind == "fn", in_body or kind == "fn")
                elif in_function and not macro and not re.search(r"\b(?:impl|trait|struct|enum|union|extern|macro)\b", header):
                    walk(i + 1, stop - 1, namespace, True, True)
                else:
                    opaque.append((i, stop))
                i = boundary = stop
                item = None
            else:
                if mask[i] == ";":
                    boundary, item = i + 1, None
                i += 1

    walk(0, len(mask))
    return functions, modules, opaque


KANI_ATTRIBUTE = r"#\s*\[\s*(?:cfg_attr\s*\(\s*kani\s*,\s*)?kani\s*::\s*"
MACROS = (
    ("assume", re.compile(r"\bkani\s*::\s*assume\s*\(")),
    ("any_where", re.compile(r"\bkani\s*::\s*any_where\s*(?:::\s*<[^<>]*(?:<[^<>]*>[^<>]*)*>\s*)?\(")),
    ("cover", re.compile(r"\bkani\s*::\s*cover\s*!\s*\(")),
    ("stub", re.compile(KANI_ATTRIBUTE + r"stub\s*\(")),
)
PROOF = re.compile(KANI_ATTRIBUTE + r"proof(?:_for_contract\s*\([^)]*\))?\s*\)?\s*\]")
HARNESS_ATTRIBUTE = re.compile(r"kani::(?:should_panic(?:\(\)|\[\]|\{\})?|unwind(?:\([^()]*\)|\[[^\[\]]*\]|\{[^{}]*\}))")
KANI_TOKEN = re.compile(r"\bkani\s*::\s*(?:assume|any_where|cover|stub|proof|should_panic|unwind)\w*\b")
ATTRIBUTE = re.compile(r"#\s*(!\s*)?\[")
INNER_ATTRIBUTE = re.compile(r"[\s\ufeff]*#\s*!\s*\[")
RENAMING_IMPORT = re.compile(r"\buse\s+[^;]*?(?<![\w:])(?:::\s*)?kani\b[^;]*?(?:\bas\b|\*|\b(?:assume|any_where|cover|stub|proof|should_panic|unwind)\w*\b)|\bextern\s+crate\s+kani\s+as\b")


def applies_cfg(attribute):
    """Return whether a compact `cfg_attr(predicate, attribute, ...)` applies a cfg in its own attribute list."""
    arguments, depth, start = [], 0, len("cfg_attr(")
    for i in range(start, len(attribute) - 1):
        depth += (attribute[i] in "([{") - (attribute[i] in ")]}")
        if attribute[i] == "," and not depth:
            arguments.append(attribute[start:i])
            start = i + 1
    arguments.append(attribute[start:-1])
    return any(argument.startswith("cfg(") or argument.startswith("cfg_attr(") and applies_cfg(argument) for argument in arguments[1:])


def outer_attributes(source, start, keyword):
    """Yield the contents of each top-level outer attribute between start and keyword; skip inner attributes."""
    mask = source.without_comments_or_strings
    while attribute := ATTRIBUTE.search(mask, start, keyword):
        opener = attribute.end() - 1
        start = after_closing(mask, opener)
        if not attribute[1]:
            yield rust_masks(source.uncommented[opener + 1:start - 1])


CFG_ATTR_KANI = re.compile(r"\s*cfg_attr\s*\(\s*kani\s*,")


def applied_attributes(mask):
    """Yield the span of each attribute that an outer attribute in mask applies when Kani compiles it: the whole
    attribute, or each argument after the condition of a `#[cfg_attr(kani, ...)]`."""
    for attribute in ATTRIBUTE.finditer(mask):
        if attribute[1]:
            continue
        opener = attribute.end() - 1
        close = after_closing(mask, opener) - 1
        if (condition := CFG_ATTR_KANI.match(mask, opener + 1, close)) is None:
            yield opener + 1, close
            continue
        start, depth = condition.end(), 0
        for i in range(start, close):
            depth += (mask[i] in "([{") - (mask[i] in ")]}")
            if depth < 0 or mask[i] == "," and not depth:
                yield start, i
                if depth < 0:
                    break
                start = i + 1


def cfg_guards(source, items):
    """Return the cfg attributes other than cfg(kani), and the cfg_attr ones whose attribute list applies a cfg, on
    each (start, keyword, body) item, between its start and its fn or mod keyword, and at the start of its body.

    A body of -1 stands for the file, which has only inner attributes. An attribute nested inside another attribute's
    tokens is not read.
    """
    text, mask = source.uncommented, source.without_comments_or_strings
    guards = []

    def read(attribute):
        compact = re.sub(r"\s+", "", attribute.without_comments_or_strings)
        if compact.startswith("cfg(") and compact != "cfg(kani)" or compact.startswith("cfg_attr(") and applies_cfg(compact):
            guards.append(collapse(attribute.uncommented, attribute.literals))

    for start, keyword, body in items:
        if body >= 0:
            for attribute in outer_attributes(source, start, keyword):
                read(attribute)
        inner = body + 1
        while attribute := INNER_ATTRIBUTE.match(mask, inner):
            opener = attribute.end() - 1
            inner = after_closing(mask, opener)
            read(rust_masks(text[opener + 1:inner - 1]))
    return " ".join(guards)


def kani_surface(path, omit=()):
    """Return the surface of a Kani harness file: each harness, the text of each module that holds one, and each Kani
    form outside those modules.

    A module's text runs from its attributes to the end of its block, without the words `mod <name>`, or covers the
    whole file when a harness sits at its root. It leaves out the modules inside it that hold a harness, which have
    texts of their own, and each harness that omit names.
    """
    raw = path.read_text(encoding="utf-8")
    source = rust_masks(raw)
    text, mask = source.uncommented, source.without_comments_or_strings
    if renaming := RENAMING_IMPORT.search(mask):
        raise ValueError(f"{path}: '{collapse(renaming[0])}' brings a Kani assumption, cover, stub, harness or harness attribute in under another name; write each as kani::<name> so the record can read it")
    functions, modules, opaque = rust_functions(source)

    def harness_at(position):
        if not any(start <= position < end for start, end in opaque):
            for function in reversed(functions):
                if function.start <= position < function.body:
                    if function.method:
                        break
                    return function
        line = mask.count("\n", 0, position) + 1
        raise ValueError(f"{path}:{line}: cannot identify a function owner; put #[kani::proof], #[kani::should_panic] and #[kani::unwind] on free functions outside macro definitions")

    surface = Surface()
    spans, read = [], []
    # Kani refuses these attributes on a function that is not a harness, so only a harness's are recorded.
    attributes = {}
    for start, end in applied_attributes(mask):
        if HARNESS_ATTRIBUTE.fullmatch(item := re.sub(r"\s+", "", mask[start:end])):
            read.append((start, end))
            attributes.setdefault(harness_at(start), []).append(item)
    harnesses = []
    for match in PROOF.finditer(mask):
        read.append(match.span())
        harness = harness_at(match.start())
        harnesses.append(harness)
        enclosing = sorted((item for item in functions + modules if item.start <= harness.start and harness.end <= item.end), key=lambda item: item.start)
        guards = cfg_guards(source, [(0, 0, -1)] + [(item.start, item.keyword, item.body) for item in enclosing])
        value = " ".join(filter(None, (guards, *sorted(attributes.get(harness, ())))))
        spans.append((match.start(), f"harness {harness.name}", value))
    # Everything in a module that holds a harness can change what the harness checks: a helper, a `use`, a `const` or a
    # macro call can shadow a name that a glob import brings in.
    def innermost(harness):
        return max((module for module in modules if module.start <= harness.start < module.end), key=lambda module: module.start, default=None)

    def encloses(outer, inner):
        # None is the file's root, which encloses every module.
        return outer is None or inner is not None and outer.start <= inner.start and inner.end <= outer.end

    kept = {innermost(harness) for harness in harnesses if harness.name not in omit}
    # An omitted harness inside a kept harness's module stays in that module's text, cut out, so adding it there leaves
    # the text as recorded.
    scopes = kept | {scope for harness in harnesses if harness.name in omit
                     for scope in [innermost(harness)] if not any(encloses(module, scope) for module in kept)}
    nested = sorted(scopes - {None}, key=lambda module: module.start)

    def opening(module):
        return re.compile(r"[\s\ufeff]*").match(mask, module.start).end()

    recorded = [("crate", 0, len(raw), [(0, len(raw))], None)] if None in scopes else []
    recorded += [(module.name, module.start, module.end, [(opening(module), module.keyword), (module.body, module.end)], module)
                 for module in nested]
    for name, start, end, pieces, own in recorded:
        # Each module that holds a harness has its own text, without the ones inside it, so a harness added around a
        # module leaves that module's text comparable. A cut inside another cut falls away below.
        cuts = sorted([(opening(module), module.end) for module in nested if module is not own and start <= module.start and module.end <= end]
                      + [(harness.start, harness.end) for harness in harnesses if harness.name in omit and start <= harness.start and harness.end <= end])
        kept = []
        for begin, stop in pieces:
            for cut, after in cuts:
                if begin <= cut and after <= stop:
                    kept.append(raw[begin:cut])
                    begin = after
            kept.append(raw[begin:stop])
        spans.append((start, f"module {name}", "".join(kept)))
    covered = [(start, end) for _, start, end, *_ in recorded]
    for kind, pattern in MACROS:
        for match in pattern.finditer(mask):
            end = after_closing(mask, match.end() - 1)
            read.append((match.start(), end))
            if any(start <= match.start() < stop for start, stop in covered):
                continue
            # The generator's explicit type arguments constrain its domain alongside its predicate.
            if kind == "any_where":
                item_kind, expression = "assume", text[match.start():end]
            else:
                item_kind, expression = kind, text[match.end():end - 1]
            argument = rust_masks(expression)
            spans.append((match.start(), f"{item_kind} {collapse(argument.uncommented, argument.literals)}", ""))
    for token in KANI_TOKEN.finditer(mask):
        if not any(start <= token.start() < end for start, end in read + covered):
            line = mask.count("\n", 0, token.start()) + 1
            raise ValueError(f"{path}:{line}: '{collapse(token[0])}' is in a form the record cannot read; write kani::assume(...), kani::any_where(...), kani::cover!(...), #[kani::stub(...)], #[kani::proof], #[kani::should_panic] or #[kani::unwind(...)], alone or under #[cfg_attr(kani, ...)]")
    for _, item, value in sorted(spans):
        surface.add(item, value)
    return surface


@functools.cache
def checker():
    return kani.Kani()


@functools.cache
def compiled_in(package):
    """Return each harness that Kani compiles in the Cargo package at package.

    Raises:
        ValueError: Kani is not installed, or cannot compile the package.
    """
    try:
        with tempfile.TemporaryDirectory(prefix="baseline-kani-", dir=storage.ensure_temp_root()) as work:
            return tuple(kani.compiled(package, Path(work), checker()))
    except (kani.CheckError, runner.Unavailable) as error:
        raise ValueError(f"cannot ask Kani which harnesses it compiles in {package}: {error}") from error


# A closure or a `const _` block puts an anonymous segment in Kani's name for a harness inside it.
ANONYMOUS = re.compile(r"\{\w+#\d+\}|_")


def item_path(name):
    return "::".join(part.removeprefix("r#") for part in name.split("::") if not ANONYMOUS.fullmatch(part))


def cargo_package(path):
    """Return the folder of the Cargo package nearest to path, or None when no folder above it holds a Cargo.toml."""
    return next((folder for folder in path.parents if (folder / "Cargo.toml").is_file()), None)


def compiled_problems(path, surface, recorded=None, copies=None):
    """Return the lines on which the harnesses that Kani compiles from path disagree with surface, recorded and copies,
    an item `harness <owner>` for each copy of surface's harnesses that it compiles, sorted, and Kani's names for the
    copies of each item, or None for both when no Cargo package holds path.

    Kani names the file and line of each harness that it compiles. The line must fall in the header of one of surface's
    harnesses, from its attributes to its body, whose qualified name ends Kani's name. Kani compiles a file that two
    module declarations or two targets load once for each, under the module path that each gives, so a harness can
    have several copies. A copy in recorded that Kani no longer compiles was switched off. When copies holds the names
    that Kani gave each item's copies at record, a copy that Kani now compiles under another name also changed, as
    when one declaration that loads the file replaces another.

    Raises:
        ValueError: Kani is not installed, or cannot compile the package.
    """
    package = cargo_package(path)
    if package is None:
        return [f"  not compiled {item}" for item in sorted(recorded or ())], None, None
    # rustc counts lines by \n alone, so the file is read without newline translation.
    source = rust_masks(path.read_bytes().decode("utf-8"))
    mask = source.without_comments_or_strings
    owners = {KANI_KEY.fullmatch(item)[2] for item in surface if item.startswith("harness ")}

    def line(position):
        return mask.count("\n", 0, position) + 1

    # Each harness's owner, the item path that Kani's name must end with, and the lines of its header.
    headers = [(function.name, "::" + item_path(re.sub(r"\[\d+\]$", "", function.name)),
                line(re.compile(r"[\s\ufeff]*").match(mask, function.start).end()), line(function.body))
               for function in rust_functions(source)[0] if function.name in owners]
    lines, named = [], []
    for harness in compiled_in(package):
        if harness.source != path:
            continue
        name = "::" + item_path(harness.name)
        found = [owner for owner, ending, first, last in headers if first <= harness.line <= last and name.endswith(ending)]
        if len(found) == 1:
            # Adding a closure renumbers the {closure#n} segments after it, so a copy's name keeps none of them.
            named.append((f"harness {found[0]}", item_path(harness.name)))
        elif found:
            lines.append(f"  FAIL Kani compiles {harness.name} from line {harness.line} of this file, where more than one "
                         "harness that the record reads matches that name; put each harness on lines of its own")
        else:
            lines.append(f"  FAIL Kani compiles {harness.name} from line {harness.line} of this file, where the record reads "
                         "no harness of that name; put #[kani::proof] on a free function outside macro definitions")
    compiled = sorted(item for item, _ in named)
    now = {item: sorted(name for owner, name in named if owner == item) for item in compiled}
    if copies is not None:
        recorded = [item for item, names in copies.items() for _ in names]
        for item in sorted(copies.keys() | now.keys()):
            before, after = Counter(copies.get(item, ())), Counter(now.get(item, ()))
            gone, came = sorted((before - after).elements()), sorted((after - before).elements())
            # Kani's names do not say which new copy replaced which old one, so the line names all of each.
            if gone and came:
                lines.append(f"  compiled {item} as {', '.join(came)} instead of {', '.join(gone)}")
    lines += [f"  not compiled {item}" for item in sorted((Counter(recorded or ()) - Counter(compiled)).elements())]
    return lines, compiled, now
