#!/usr/bin/env python3
# Copyright (c) 2026 Michael Denyer
# SPDX-License-Identifier: GPL-3.0-only
"""Model-check TLA+ specs with TLC over a matrix of constants read from a matrix file.

Prints one PASS or FAIL line per run with its distinct state count, then a
SUMMARY line with the totals. A failing run prints TLC's error and its error
trace reduced to the variables each step changed (tlc_trace.py). The line of a
run or reach check under a symmetry line says "under symmetry <Operator>": after
the state count when a run passes, and before the colon otherwise. A PASS line
of a run ends with its wall time as " in <seconds>s", and a FAIL line gives it
before the colon, after any symmetry words. Reach lines have none, and nor has
a run whose spec is missing.

Matrix file, one directive per line (# starts a comment):
  spec <path.tla>             the spec for the runs below, relative to the file;
                              TLC checks the formula it names Spec
  check <cfg line>            an INVARIANTS or PROPERTIES line, kept until the next spec
  reach <Operator> | <label-substring>   a witness in the first matching run
  symmetry <Operator>         at most one per spec section: adds SYMMETRY <Operator> to the
                              cfg of each run and reach check of the section, wherever the
                              line stands in it; refused, with no symmetry applied, in a
                              section that checks a PROPERTY or PROPERTIES
  run <label> | <Name=Value ...>   one TLC run with those CONSTANTS

A malformed directive prints a FAIL line and the runner goes on to the next.
A line that could change the cfg beyond itself stops the runner before any run
with a FAIL <matrix>:<line>: line for each and status 2: a check name, reach or
symmetry operator or constant name that is not a TLA+ identifier or is a TLA+
reserved word; a check name, symmetry operator or constant name that is a cfg
keyword; and a constant value that holds a comment opener, a string that it does
not close, or a cfg keyword outside a string that is not the whole value or a
whole set element. So does a constant value with a backslash inside a string,
which TLC and everystate read differently.

Usage: tlc-matrix.sh <matrix-file> [label-substring]
  TLC_ENGINE=<name>  TLA+ engine: tlc (default) or everystate
  TLC_JAR=<path>     use this existing tla2tools.jar (tlc engine)
  TLC_CACHE=<dir>    where the pinned jar lives (default ~/.cache/tla, tlc engine)
  JAVA=<path>        the java binary (default: java on PATH, tlc engine)
  EVERYSTATE=<path>  the everystate binary (default: everystate on PATH, everystate engine)
  TLC_WORKERS=<n>    worker threads (default auto)
  TLC_TIMEOUT=<lim>  per-run time limit, e.g. 90s, 30m, 1h (default 60m)
  TLC_HTML_REPORT=<path>  write a self-contained HTML report to this path

Usage: tlc.py ready
  Checks TLC_ENGINE, TLC_TIMEOUT, and the selected engine (Java and the pinned or supplied JAR for tlc,
  then a one-state model that TLC can check only where it may listen on a local port; everystate 0.4.6
  or later for everystate), then reports the temporary directory's free space as storage.py report does.
  setup.sh tla runs it.
"""
from __future__ import annotations

import signal

if __name__ == "__main__":
    # Python's SIGINT handler raises KeyboardInterrupt, which prints a traceback when it arrives during the imports.
    # Until runner.run installs its own handlers, the default action ends the process by the signal instead.
    if signal.getsignal(signal.SIGINT) is signal.default_int_handler:
        signal.signal(signal.SIGINT, signal.SIG_DFL)

import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
import uuid
from dataclasses import dataclass, replace
from enum import Enum
from pathlib import Path

sys.dont_write_bytecode = True
import processes
import runner
import storage
import tlc_trace

CHECK_KINDS = ("INVARIANT", "INVARIANTS", "PROPERTY", "PROPERTIES")
REACH = re.compile(r"([^\s|]+)\s*\|\s*(.*\S)\s*")
# The words that start a cfg statement: TLC's (tla2tools 1.7.4, with ALIAS and POSTCONDITION from later TLC) and everystate's.
CFG_KEYWORDS = frozenset({
    "ACTION_CONSTRAINT", "ACTION_CONSTRAINTS", "ALIAS", "CHECK_DEADLOCK", "CONSTANT", "CONSTANTS", "CONSTRAINT",
    "CONSTRAINTS", "INIT", "INVARIANT", "INVARIANTS", "NEXT", "POSTCONDITION", "POSTCONDITIONS", "PROPERTIES",
    "PROPERTY", "SPECIFICATION", "SYMMETRY", "TYPE", "TYPE_CONSTRAINT", "VIEW", "_PERIODIC", "_POSSIBLE", "_RL_REWARD",
})
# TLA+'s reserved words. IDENTIFIER rejects the prefixes WF_ and SF_.
RESERVED_WORDS = frozenset({
    "ACTION", "ASSUME", "ASSUMPTION", "AXIOM", "BY", "CASE", "CHOOSE", "CONSTANT", "CONSTANTS", "COROLLARY", "DEF",
    "DEFINE", "DEFS", "DOMAIN", "ELSE", "ENABLED", "EXCEPT", "EXTENDS", "HAVE", "HIDE", "IF", "IN", "INSTANCE", "LAMBDA",
    "LEMMA", "LET", "LOCAL", "MODULE", "NEW", "OBVIOUS", "OMITTED", "ONLY", "OTHER", "PICK", "PROOF", "PROPOSITION",
    "PROVE", "QED", "RECURSIVE", "STATE", "SUBSET", "SUFFICES", "TAKE", "TEMPORAL", "THEN", "THEOREM", "UNCHANGED",
    "UNION", "USE", "VARIABLE", "VARIABLES", "WITH", "WITNESS",
})
IDENTIFIER = re.compile(r"(?!WF_|SF_)[A-Za-z0-9_]*[A-Za-z][A-Za-z0-9_]*")
# A constant's value split as both engines' cfg readers split it here: a closed string, a word, or one other character.
VALUE_TOKEN = re.compile(r'"(?:[^"\\]|\\.)*"|[A-Za-z0-9_]+|.', re.DOTALL)
COMMENT_OPENERS = ("(*", "\\*")
# Text whose every double quote opens a string that a later quote closes, where a backslash escapes the next character.
CLOSED_STRINGS = re.compile(r'(?:[^"]|"(?:[^"\\]|\\.)*")*')


def read_raw(path):
    """Return a file's text as bash reads it: line ends untouched, a byte that is not UTF-8 replaced."""
    with open(path, encoding="utf-8", errors="replace", newline="") as stream:
        return stream.read()


@dataclass(frozen=True)
class Spec:
    path: str


@dataclass(frozen=True)
class Check:
    line: str
    kind: str
    names: tuple


@dataclass(frozen=True)
class Reach:
    operator: str
    match: str


@dataclass(frozen=True)
class Symmetry:
    operator: str


@dataclass(frozen=True)
class Run:
    label: str
    bindings: tuple[tuple[str, str], ...]

    @property
    def constants(self):
        return " ".join(f"{name}={value}" for name, value in self.bindings)


@dataclass(frozen=True)
class Malformed:
    message: str


@dataclass(frozen=True)
class Rejected:
    """A matrix line whose name or value could change the cfg beyond itself."""
    line: int
    message: str


class MatrixError(ValueError):
    """A matrix holds lines that could change the cfg beyond themselves; each problem names its file and line."""

    def __init__(self, problems):
        super().__init__("\n".join(problems))
        self.problems = tuple(problems)


def operator_problem(name):
    """Return why a name cannot name a TLA+ operator, or None."""
    if not IDENTIFIER.fullmatch(name):
        return "is not a TLA+ identifier"
    if name in RESERVED_WORDS:
        return "is a TLA+ reserved word"
    return None


def name_problem(name):
    """Return why a name cannot go into a cfg statement, or None for a TLA+ identifier that no engine reads as a keyword."""
    return "is a cfg keyword" if name in CFG_KEYWORDS else operator_problem(name)


def value_problem(value):
    """Return why a constant's value could end early and start a cfg statement, hide the ones after it, or give
    TLC and everystate different models, or None.

    TLC 1.7.4 and everystate 0.4.6 read a closed string as one token, and a cfg keyword that is the whole value or
    a whole set element as a model value, so a keyword counts only in any other place.
    """
    tokens = ["", *VALUE_TOKEN.findall(value), ""]
    depth = 0
    for before, token, after in zip(tokens, tokens[1:], tokens[2:]):
        depth += (token == "{") - (token == "}")
        whole = before == after == ""
        element = depth > 0 and before in ("{", ",") and after in (",", "}")
        if token in CFG_KEYWORDS and not (whole or element):
            return f"holds the cfg keyword {token} outside a whole value or set element"
    opener = next((opener for opener in COMMENT_OPENERS if opener in value), None)
    if opener:
        return f"holds the comment opener {opener}"
    if not CLOSED_STRINGS.fullmatch(value):
        return "opens a string that it does not close"
    # TLC 1.7.4 keeps a string's backslash and the character after it, and everystate 0.4.6 reads the pair as one escape.
    if any(token.startswith('"') and "\\" in token for token in tokens):
        return "holds a backslash inside a string, which TLC and everystate read differently"
    return None


def _binding_problem(label, name, value):
    problem = name_problem(name)
    if problem:
        return f"constant name '{name}' in run '{label}' {problem}"
    problem = value_problem(value)
    if problem:
        return f"constant '{name}={value}' in run '{label}' {problem}"
    return None


def _parse_run(number, label, constants):
    bindings = []
    for token in constants.split():
        name, _, value = token.partition("=")
        if not name or not value:
            yield Malformed(f"malformed constant {token!r} in run {label!r}: expected Name=Value")
            return
        bindings.append((name, value))
    problems = [_binding_problem(label, name, value) for name, value in bindings]
    yield from [Rejected(number, problem) for problem in problems if problem] or [Run(label, tuple(bindings))]


def _directives(lines):
    """Yield each directive of a matrix in file order, with a Malformed or Rejected in place of a line it rejects."""
    seen_spec = False
    for number, raw in enumerate(lines, 1):
        line = raw.split("#", 1)[0]
        if not line.strip():
            continue
        keyword, rest = (line.split(None, 1) + [""])[:2]
        rest = rest.strip()
        if keyword == "spec":
            seen_spec = bool(rest)
            yield Spec(rest)
        elif keyword == "check":
            kind, names = (rest.split(None, 1) + ["", ""])[:2]
            if not seen_spec:
                yield Malformed(f"check '{rest}' before any spec line")
            elif kind not in CHECK_KINDS or not names.strip():
                yield Malformed(f"malformed check '{rest}'")
            else:
                problems = [(name, name_problem(name)) for name in names.split()]
                yield from ([Rejected(number, f"check name '{name}' {problem}") for name, problem in problems if problem]
                            or [Check(rest, kind, tuple(names.split()))])
        elif keyword == "reach":
            match = REACH.fullmatch(rest)
            if not seen_spec:
                yield Malformed(f"reach '{rest}' before any spec line")
            elif not match:
                yield Malformed(f"malformed reach '{rest}': expected reach <Operator> | <label-substring>")
            else:
                # The reach check names its operator in a wrapper module, not in the cfg.
                problem = operator_problem(match[1])
                yield Rejected(number, f"reach operator '{match[1]}' {problem}") if problem else Reach(match[1], match[2])
        elif keyword == "symmetry":
            if not seen_spec:
                yield Malformed(f"symmetry '{rest}' before any spec line")
            elif not rest:
                yield Malformed("malformed symmetry '': expected symmetry <Operator>")
            else:
                problem = name_problem(rest)
                yield Rejected(number, f"symmetry operator '{rest}' {problem}") if problem else Symmetry(rest)
        elif keyword == "run":
            label, bar, constants = rest.partition("|")
            if not bar:
                yield Malformed(f"run '{rest}' has no | before its constants")
            elif not seen_spec:
                yield Malformed(f"run '{label.rstrip()}' before any spec line")
            else:
                yield from _parse_run(number, label.rstrip(), constants)
        else:
            yield Malformed(f"unknown directive: {line}")


DEFAULT_TIMEOUT = "60m"
PROGRESS_DELAY = 15.0
PROGRESS_INTERVAL = 30.0


def _read_progress(log_path, offset, partial):
    """Read newly written complete lines from tlc.log and return (new_offset, new_partial, latest_progress)."""
    latest = ""
    try:
        with log_path.open("r", encoding="utf-8", errors="replace") as stream:
            stream.seek(offset)
            chunk = stream.read()
            new_offset = stream.tell()
    except OSError:
        return offset, partial, ""
    if not chunk:
        return new_offset, partial, ""
    text = partial + chunk
    lines = text.splitlines(keepends=True)
    if lines and not lines[-1].endswith(("\n", "\r")):
        new_partial = lines.pop()
    else:
        new_partial = ""
    for line in lines:
        stripped = line.strip()
        if "Progress(" in stripped:
            latest = stripped
    return new_offset, new_partial, latest


EVERYSTATE_VERSION = re.compile(r"^everystate (\d+)\.(\d+)\.(\d+)$")


class _Engine:
    """Shared timeout, worker, disk-warning and watched-run logic for TLA+ engines."""
    name = "TLC"
    log_tag = "tlc"
    summary_suffix = ""
    label = ""
    ready_line = ""

    def __init__(self):
        timeout_raw = os.environ.get("TLC_TIMEOUT", "").strip() or DEFAULT_TIMEOUT
        self.limit, self.timeout_seconds = runner.parse_limit("TLC_TIMEOUT", timeout_raw, "run time limit", "sixty minutes")
        self.workers = os.environ.get("TLC_WORKERS") or "auto"
        self._warned_disk = False

    def preflight(self):
        """Check, before setup reports the engine ready, what its version probe cannot show; nothing by default."""

    def _run_watched(self, command, log, progress_label=""):
        if not self._warned_disk:
            self._warned_disk = True
            storage.warn_runtime()
        start = time.monotonic()
        deadline = start + self.timeout_seconds

        def watch(process):
            """Wait for the checker, report its progress and stop it at the deadline; return its status and whether it timed out."""
            next_report = start + PROGRESS_DELAY
            offset, partial, latest = 0, "", ""
            while True:
                now = time.monotonic()
                remaining = deadline - now
                if remaining <= 0:
                    processes.stop_process(process)
                    return process.returncode, True
                if now >= next_report:
                    offset, partial, found = _read_progress(log, offset, partial)
                    if found:
                        latest = found
                    elapsed = int(now - start)
                    prefix = f"[{self.log_tag}] {progress_label}: " if progress_label else f"[{self.log_tag}] "
                    body = f"{elapsed}s elapsed: {latest}" if latest else f"{elapsed}s elapsed"
                    processes.report_progress(f"{prefix}{body}")
                    next_report = now + PROGRESS_INTERVAL
                wait_for = min(remaining, max(0.05, next_report - time.monotonic()))
                try:
                    process.wait(timeout=wait_for)
                    return process.returncode, False
                except subprocess.TimeoutExpired:
                    continue

        with log.open("w", encoding="utf-8") as stream:
            returncode, timed_out = processes.guarded(command, watch, stdout=stream, stderr=subprocess.STDOUT)
        return returncode, read_raw(log), timed_out


class Tlc(_Engine):
    """The pinned TLC, checked once. Nothing here downloads it."""
    version = "v1.7.4"
    sha256 = "936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88"
    release = f"https://github.com/tlaplus/tlaplus/releases/tag/{version}"

    @classmethod
    def cached_jar(cls):
        """Return the path where the pinned JAR must be saved, under TLC_CACHE."""
        return Path(os.environ.get("TLC_CACHE") or Path.home() / ".cache/tla") / f"tla2tools-{cls.version}.jar"

    def __init__(self):
        super().__init__()
        self.java = os.environ.get("JAVA") or "java"
        try:
            # The JVM prints in the platform encoding, which need not be UTF-8.
            runtime = processes.run_captured([self.java, "-version"], errors="replace").returncode
        except OSError:
            runtime = 127
        if runtime:
            raise runner.Unavailable(f"UNAVAILABLE {self.java} has no runtime; install a JDK and set JAVA to its java binary")
        # A JAR the user supplies is trusted; the cached one must match the pin.
        supplied = os.environ.get("TLC_JAR")
        self.jar = supplied or str(self.cached_jar())
        if not supplied:
            self._check_pinned_jar()
        elif not Path(supplied).is_file():
            raise runner.Unavailable(f"UNAVAILABLE supplied TLC_JAR {supplied} does not exist")
        try:
            probe = processes.run_captured([self.java, "-cp", self.jar, "tlc2.TLC", "-help"], errors="replace")
            status, output = probe.returncode, probe.stdout + probe.stderr
        except OSError as error:
            status, output = 127, str(error)
        if status and "TLC - provides model checking" not in output:
            raise runner.Unavailable(f"UNAVAILABLE tlc2.TLC cannot run from {self.jar}; save a working JAR from {self.release} "
                                     f"or set TLC_JAR\n{output.rstrip()}")
        # The TLC version in the help banner and the tla2tools release tag use different numbering.
        banner = re.search(r"^\s*(?:TLC - provides model checking[^\n]*? - Version |TLC2 Version )([0-9][\w.+-]*)", output, re.MULTILINE)
        checker = f"TLC {banner[1]}" if banner else "TLC"
        jar_source = "custom JAR" if supplied else f"tla2tools {self.version}"
        if supplied and not banner:
            jar_source += f", version unreported, sha256 {self._jar_digest()}"
        self.label = f"{checker} ({jar_source})"
        self.ready_line = f"READY TLC {self.jar}"

    def _jar_digest(self):
        try:
            return hashlib.sha256(Path(self.jar).read_bytes()).hexdigest()
        except OSError as error:
            raise runner.Unavailable(f"UNAVAILABLE cannot read {self.jar}; check its permissions") from error

    def _check_pinned_jar(self):
        if not Path(self.jar).is_file():
            raise runner.Unavailable(f"UNAVAILABLE {self.jar} is missing; save tla2tools.jar from {self.release} there, or set TLC_JAR")
        got = self._jar_digest()
        if got != self.sha256:
            raise runner.Unavailable(f"UNAVAILABLE {self.jar} has sha256 {got}, want {self.sha256}")

    def preflight(self):
        """Check a one-state model, so that a sandbox that denies TLC its local port stops setup instead of the first model run."""
        with tempfile.TemporaryDirectory(dir=storage.ensure_temp_root()) as work:
            directory = Path(work)
            (directory / "Preflight.tla").write_text("---- MODULE Preflight ----\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\n====\n", encoding="utf-8")
            # run raises Unavailable when TLC cannot listen; any other outcome is left for the model runs to report.
            # Setup reports free space after this, so the run's own low-space warning would repeat it.
            self._warned_disk = True
            self.run(directory, "Preflight", "INIT Init\nNEXT Next\n", reach=False, workers="1")

    def run(self, directory, module, config, reach, workers=None, progress_label=""):
        """Run TLC on module in directory with config; return (exit_status, log, timed_out)."""
        log = directory / "tlc.log"
        (directory / "MC.cfg").write_text(config, encoding="utf-8")
        chosen_workers = workers if workers is not None else ("1" if reach else self.workers)
        # TLC unpacks its standard modules into java.io.tmpdir and deletes them on exit, so concurrent runs must not share it.
        java_tmp = directory / "java"
        java_tmp.mkdir(exist_ok=True)
        command = [self.java, "-XX:+UseParallelGC", f"-Djava.io.tmpdir={java_tmp}", "-cp", self.jar, "tlc2.TLC", "-workers", chosen_workers,
                   *(["-deadlock"] if reach else []), "-cleanup", "-metadir", str(directory / "states"),
                   "-config", str(directory / "MC.cfg"), str(directory / f"{module}.tla")]
        status, output, timed_out = self._run_watched(command, log, progress_label)
        # TLC's fingerprint set is an RMI object, so every run exports it on a local port, even on one machine.
        if "java.rmi.server.ExportException: Listen failed on port" in output:
            raise runner.Unavailable("UNAVAILABLE TLC could not listen on a local port (java.rmi.server.ExportException), which it needs even on one machine; "
                                     "run the check where processes may listen on localhost, such as outside a sandbox that denies network binding, "
                                     "or with TLC_ENGINE=everystate, which opens no port")
        return status, output, timed_out


class Everystate(_Engine):
    """The native everystate engine, checked once. Nothing here downloads it."""
    name = "everystate"
    log_tag = "everystate"
    min_version = (0, 4, 6)
    min_version_text = "0.4.6"
    release = "https://github.com/mattzcarey/everystate/releases/tag/v0.4.6"
    remedy = (
        f"install everystate {min_version_text} or later from {release} "
        "(or with Homebrew, Cargo or npm) and set EVERYSTATE if it is not on PATH"
    )

    def __init__(self):
        super().__init__()
        self.binary = os.environ.get("EVERYSTATE", "").strip() or "everystate"
        try:
            probe = processes.run_captured([self.binary, "--version"], errors="replace")
            status, stdout, stderr = probe.returncode, probe.stdout, probe.stderr
        except OSError as error:
            raise runner.Unavailable(f"UNAVAILABLE {self.binary} cannot run: {error}; {self.remedy}") from error
        output = (stdout + stderr).strip()
        if status:
            detail = f"\n{output}" if output else ""
            raise runner.Unavailable(f"UNAVAILABLE {self.binary} --version failed; {self.remedy}{detail}")
        first_line = next((line.strip() for line in stdout.splitlines() if line.strip()), "")
        match = EVERYSTATE_VERSION.fullmatch(first_line)
        if not match:
            detail = f"\n{output}" if output else ""
            raise runner.Unavailable(f"UNAVAILABLE {self.binary} did not report an everystate version; {self.remedy}{detail}")
        parsed = tuple(int(part) for part in match.groups())
        self.version = ".".join(match.groups())
        if parsed < self.min_version:
            raise runner.Unavailable(f"UNAVAILABLE {self.binary} is everystate {self.version}, want {self.min_version_text} or later; {self.remedy}")
        self.resolved_binary = shutil.which(self.binary) or self.binary
        self.label = f"everystate {self.version}"
        self.summary_suffix = f" ({self.label})"
        self.ready_line = f"READY everystate {self.version} {self.resolved_binary}"

    def run(self, directory, module, config, reach, workers=None, progress_label=""):
        """Run everystate on module in directory with config; return (exit_status, log, timed_out)."""
        log = directory / "tlc.log"
        (directory / "MC.cfg").write_text(config, encoding="utf-8")
        chosen_workers = workers if workers is not None else ("1" if reach else self.workers)
        # -lncheck final checks temporal properties once on the complete graph instead of at periodic checkpoints.
        command = [
            self.binary, "-workers", chosen_workers,
            *(["-deadlock"] if reach else []),
            "-lncheck", "final",
            "-config", str(directory / "MC.cfg"),
            str(directory / f"{module}.tla"),
        ]
        return self._run_watched(command, log, progress_label)


def engine():
    """Return the selected TLA+ engine from TLC_ENGINE (default: tlc)."""
    raw = os.environ.get("TLC_ENGINE", "").strip()
    if not raw or raw == "tlc":
        return Tlc()
    if raw == "everystate":
        return Everystate()
    raise runner.Unavailable(f"UNAVAILABLE TLC_ENGINE={raw!r} is not supported; use 'tlc' or 'everystate'")


class Outcome(Enum):
    PASS = "pass"
    FAIL = "fail"
    MISSING = "missing"
    WITNESS = "witness"
    UNREACHED = "unreached"
    INCOMPLETE = "incomplete"
    NO_RUN = "no run"
    MALFORMED = "malformed"


@dataclass(frozen=True)
class Violation:
    """A property violation as TLC's first error line names it."""
    kind: str
    name: str | None
    initial: bool


# TLC 2.19 prints "Temporal properties were violated."; newer TLC names the violated property or properties.
VIOLATION = re.compile(r"Error: (?:(Invariant|Property|Action property) (.+) is violated(\.| by the initial state:)"
                       r"|(Temporal) propert(?:ies(?: .+)? were|y .+ was) violated\.)")


def violation(error):
    """Return the violation that TLC's error line reports, or None for any other error."""
    match = VIOLATION.fullmatch(error)
    if not match:
        return None
    return Violation(match[1] or match[4], match[2], match[3] == " by the initial state:")


@dataclass(frozen=True)
class Result:
    """One line of the runner's report and the output printed under it.

    detail is the text printed after the label; states and violation hold what callers count and match on.
    symmetry is the operator of the section's symmetry line that the run used, or "".
    """
    outcome: Outcome
    name: str = ""
    label: str = ""
    operator: str = ""
    detail: str = ""
    lines: tuple = ()
    states: int = 0
    violation: Violation | None = None
    constants: str = ""
    checks: tuple[str, ...] = ()
    duration_s: float = 0.0
    trace: tlc_trace.Trace | None = None
    symmetry: str = ""

    @property
    def under_symmetry(self):
        """Return the words that name the run's symmetry in its lines, or "" for a run without one."""
        return f" under symmetry {self.symmetry}" if self.symmetry else ""


@dataclass(frozen=True)
class Task:
    spec: str
    run: Run
    checks: tuple = ()
    reach: Reach | None = None
    check_deadlock: bool = True
    symmetry: str = ""


class _Section:
    """A spec occurrence owns its declared checks and the runs to which each applies."""

    def __init__(self, spec, directives):
        self.spec = spec
        self.properties = set()
        self.reaches = set()
        self.tasks = []
        checks, reaches, runs, symmetries = [], [], [], []
        for directive in directives:
            if isinstance(directive, Check):
                checks.append(directive)
                self.properties.update(directive.names)
            elif isinstance(directive, Reach):
                reaches.append(directive)
                self.reaches.add(f"reach:{directive.operator}")
            elif isinstance(directive, Symmetry):
                symmetries.append(directive.operator)
            elif isinstance(directive, Run):
                runs.append(directive)
                self.tasks.append(Task(spec, directive, tuple(checks)))
            else:
                self.tasks.append(Result(Outcome.MALFORMED, detail=directive.message))
        for reach in reaches:
            run = next((run for run in runs if reach.match in run.label), None)
            if run is None:
                self.tasks.append(Result(Outcome.NO_RUN, Path(spec).name.removesuffix(".tla"), operator=reach.operator, detail=reach.match))
            else:
                self.tasks.append(Task(spec, run, reach=reach))
        if not symmetries:
            return
        liveness = [check.line for check in checks if check.kind.startswith("PROPERT")]
        if len(symmetries) > 1:
            refusal = f"symmetry lines {', '.join(symmetries)} in one {spec} section, which runs without symmetry; give it one symmetry line"
        elif liveness:
            refusal = (f"symmetry {symmetries[0]} in the {spec} section, which checks {'; '.join(liveness)}: TLC can miss "
                       "a liveness violation under symmetry, so the section runs without it; check the properties in a section without symmetry")
        else:
            self.tasks = [replace(task, symmetry=symmetries[0]) if isinstance(task, Task) else task for task in self.tasks]
            return
        self.tasks.insert(0, Result(Outcome.MALFORMED, detail=refusal))


class MatrixPlan:
    """Compile a matrix once for execution, specification recording or mutation selection."""

    def __init__(self, path):
        """Read the matrix at path; raise MatrixError naming each line it rejects, after reading every line."""
        self.path = Path(path)
        self._sections = []
        spec, body, rejected = None, [], []
        for directive in _directives(read_raw(self.path).split("\n")):
            if isinstance(directive, Rejected):
                rejected.append(f"{self.path}:{directive.line}: {directive.message}")
            elif isinstance(directive, Spec):
                self._sections.append(_Section(spec, body))
                spec, body = directive.path, []
            else:
                body.append(directive)
        if rejected:
            raise MatrixError(rejected)
        self._sections.append(_Section(spec, body))

    def __iter__(self):
        for section in self._sections:
            yield from section.tasks

    @property
    def specs(self):
        return [section.spec for section in self._sections if section.spec is not None]

    def checked_tasks(self):
        """A baseline needs every task to be resolved, including every reach."""
        errors = ["; ".join(render(task)) for task in self if isinstance(task, Result)]
        if errors:
            raise ValueError(f"{self.path}: {'; '.join(errors)}")
        if "" in self.specs:
            raise ValueError(f"{self.path}: spec line has no path")
        return iter(self)

    def mutations_for(self, spec):
        spec = Path(spec).resolve()
        for task in self:
            if isinstance(task, Result) and task.outcome is Outcome.MALFORMED:
                raise ValueError(f"{self.path}: {task.detail}")
        sections = [section for section in self._sections
                    if section.spec and (self.path.parent / section.spec).resolve() == spec]
        return MutationPlan(spec, sections)


class MutationPlan:
    """Run a named detector on exactly the tasks selected for a copied spec."""

    def __init__(self, spec, sections):
        self._spec = spec
        self.properties = {name for section in sections for name in section.properties}
        self.detectors = self.properties | {name for section in sections for name in section.reaches}
        self._tasks = [task for section in sections for task in section.tasks]

    def _select(self, detector):
        for task in self._tasks:
            if isinstance(task, Result):
                if f"reach:{task.operator}" == detector:
                    yield task
            elif task.reach:
                if f"reach:{task.reach.operator}" == detector:
                    yield replace(task, spec=self._spec.name)
            else:
                checks = tuple(Check(f"{check.kind} {detector}", check.kind, (detector,))
                               for check in task.checks if detector in check.names)
                if checks:
                    yield replace(task, spec=self._spec.name, checks=checks,
                                  check_deadlock=not any(check.kind.startswith("PROPERT") for check in checks))

    def selected(self, detector, only):
        """Return the tasks that check a mutation naming detector and only; raise ValueError when none can."""
        tasks = list(self._select(detector))
        unresolved = [line for task in tasks if isinstance(task, Result) for line in render(task)]
        if unresolved:
            raise ValueError("\n".join(unresolved))
        tasks = [task for task in tasks if only in task.run.label]
        if not tasks:
            raise ValueError(f"no run matches '{only}' for '{detector}'")
        return tasks

    def check_originals(self, checker, selections, work):
        """Run every task that the (detector, only) selections name on the unmutated spec, each once.

        Raise ValueError when a task does not pass, and before running any task when a selection has none to run.
        """
        chosen = [(detector, task) for detector, only in selections for task in self.selected(detector, only)]
        passed = set()
        for detector, task in chosen:
            if task in passed:
                continue
            original = run_task(checker, self._spec.parent, task, work)
            if original.outcome not in (Outcome.PASS, Outcome.WITNESS):
                raise ValueError(f"unmutated model did not pass {detector}: " + "\n".join(render(original)))
            passed.add(task)

    def check(self, checker, detector, only, source, work):
        """Return whether a run confirms a detection, with the text for the verdict's line, or raise on inconclusive evidence.

        A detection names the first run that fails; a miss names each run that passed under symmetry, or nothing.
        The caller has passed the same detector and only to check_originals.
        """
        results = [(run_task(checker, self._spec.parent, task, work, source),
                    any(check.kind.startswith("PROPERT") for check in task.checks))
                   for task in self.selected(detector, only)]
        detections, errors = [], []
        for result, temporal in results:
            if result.outcome is Outcome.UNREACHED:
                detections.append((result, "the model never reaches this state"))
            elif result.outcome is Outcome.FAIL and result.violation and detects(result.violation, detector, temporal):
                detections.append((result, result.detail.removeprefix("Error: ").rstrip(".")))
            elif result.outcome not in (Outcome.PASS, Outcome.WITNESS):
                errors.extend(render(result))
        if errors:
            raise ValueError("\n".join(errors))
        if detections:
            result, reason = detections[0]
            return True, f"{detector} fails in run '{result.label}'{result.under_symmetry} ({reason})"
        return False, "; ".join(f"run '{result.label}' passes{result.under_symmetry}" for result, _ in results if result.symmetry)


def detects(found, detector, temporal):
    """Return whether TLC's violation shows the detector failing, in the forms TLC reports for each kind."""
    if found.kind == "Temporal":
        return True
    if found.kind == "Invariant":
        # TLC checks a property such as []P as the invariant P and names P. The config holds only the detector.
        return found.name == detector or temporal
    if found.kind == "Property":
        return found.name == detector and found.initial
    return found.name == detector and not found.initial


def render(result, timed=False):
    """Return the lines the matrix runner prints for one result.

    With timed, a run's line (not a reach check's) also gives its wall time. The mutation runner's
    messages quote results untimed, so that two runs of one mutation print the same text.
    """
    name, label, operator, under = result.name, result.label, result.operator, result.under_symmetry
    took = f" in {result.duration_s:.1f}s" if timed else ""
    head = {
        Outcome.PASS: f"PASS {name} {label} {result.detail}{under}{took}",
        Outcome.FAIL: f"FAIL {name} {label}{under}{took}: {result.detail}",
        Outcome.MISSING: f"FAIL {name} {label}: spec {result.detail} not found",
        Outcome.WITNESS: f"PASS {name} reach {operator} {label}{under}: shortest trace {result.detail}",
        Outcome.UNREACHED: f"FAIL {name} reach {operator} {label}{under}: the model never reaches this state",
        Outcome.INCOMPLETE: f"FAIL {name} reach {operator} {label}{under}: {result.detail or 'TLC did not complete the reach check'}",
        Outcome.NO_RUN: f"FAIL {name} reach {operator}: no run matching '{result.detail}'",
        Outcome.MALFORMED: f"FAIL {result.detail}",
    }[result.outcome]
    return [head, *result.lines]


def reduced_trace(log):
    """Return the error trace reduced to what each step changed, or the end of the log when it holds no trace."""
    lines = tlc_trace.reduce(re.split(r"\r\n|\r|\n", log))
    return lines if lines is not None else [line for line in log.split("\n") if line.strip()][-40:]


def run_task(checker, matrix_dir, task, work, source=None, traces=False):
    """Execute a resolved matrix task, optionally replacing its spec in the private run directory.

    With traces, a FAIL or WITNESS result holds the parsed trace for the HTML report.
    """
    spec, run = task.spec, task.run
    operator = task.reach.operator if task.reach else ""
    name = Path(spec).name.removesuffix(".tla")
    run_constants = run.constants
    run_checks = tuple(check.line for check in task.checks)
    if not (matrix_dir / spec).is_file():
        return Result(Outcome.MISSING, name, run.label, detail=spec, constants=run_constants, checks=run_checks)
    directory = Path(tempfile.mkdtemp(prefix="run.", dir=work))
    try:
        for module in (matrix_dir / spec).parent.glob("*.tla"):
            dest = directory / module.name
            if source is not None and module.name == Path(spec).name:
                dest.write_text(source, encoding="utf-8")
            else:
                dest.write_bytes(module.read_bytes())
        constants = "".join(f"  {name} = {value}\n" for name, value in run.bindings)
        config = f"CONSTANTS\n{constants}SPECIFICATION Spec\n"
        if task.symmetry:
            config += f"SYMMETRY {task.symmetry}\n"
        if not task.check_deadlock:
            config += "CHECK_DEADLOCK FALSE\n"
        engine_name = getattr(checker, "name", "TLC")
        if not operator:
            start = time.monotonic()
            status, log, timed_out = checker.run(
                directory, name, config + "\n".join(check.line for check in task.checks) + "\n",
                reach=False, progress_label=f"{name} {run.label}",
            )
            elapsed = time.monotonic() - start
            shutil.rmtree(directory / "states", ignore_errors=True)
            result = ordinary(name, run, status, log, checker.limit if timed_out else None, traces, engine_name=engine_name)
            return replace(result, constants=run_constants, checks=run_checks, duration_s=elapsed, symmetry=task.symmetry)
        wrapper = f"Reach{uuid.uuid4().hex}"
        invariant = f"{wrapper}Negated"
        (directory / f"{wrapper}.tla").write_text(f"---- MODULE {wrapper} ----\nEXTENDS {name}\n{invariant} == ~{operator}\n====\n", encoding="utf-8")
        # Exhaustive UNREACHED checks in reach: mutations do not depend on shortest-trace determinism.
        reach_workers = checker.workers if source is not None else "1"
        start = time.monotonic()
        status, log, timed_out = checker.run(
            directory, wrapper, config + f"INVARIANT {invariant}\n",
            reach=True, workers=reach_workers, progress_label=f"{name} reach {operator} {run.label}",
        )
        elapsed = time.monotonic() - start
        result = witness(name, run, operator, invariant, status, log, checker.limit if timed_out else None, traces, engine_name=engine_name)
        return replace(result, constants=run_constants, checks=run_checks, duration_s=elapsed, symmetry=task.symmetry)
    finally:
        shutil.rmtree(directory, ignore_errors=True)



def ordinary(name, run, status, log, timeout_limit=None, traces=False, *, engine_name="TLC"):
    if timeout_limit:
        tail = tuple(line for line in log.split("\n") if line.strip())[-10:]
        return Result(Outcome.FAIL, name, run.label,
                      detail=f"{engine_name} timed out after {timeout_limit}; set TLC_TIMEOUT to change the limit", lines=tail)
    if status == 0 and "No error has been found" in log:
        found = re.findall(r"[0-9,]* distinct states found", log)
        states = found[-1] if found else ""
        return Result(Outcome.PASS, name, run.label, detail=states, states=int(states.partition(" ")[0].replace(",", "") or 0))
    errors = [line for line in log.split("\n") if line.startswith("Error:")]
    first = errors[0] if errors else ""
    return Result(Outcome.FAIL, name, run.label, detail=first, lines=(*errors[1:5], *reduced_trace(log)),
                  violation=violation(first), trace=tlc_trace.parse(re.split(r"\r\n|\r|\n", log)) if traces else None)


def witness(name, run, operator, invariant, status, log, timeout_limit=None, traces=False, *, engine_name="TLC"):
    incomplete = f"{engine_name} did not complete the reach check"
    if timeout_limit:
        tail = tuple(line for line in log.split("\n") if line.strip())[-10:]
        return Result(Outcome.INCOMPLETE, name, run.label, operator, detail=incomplete,
                      lines=(f"{engine_name} timed out after {timeout_limit}; set TLC_TIMEOUT to change the limit", *tail))
    lines = log.split("\n")
    length = 0
    if status == 12 and f"Error: Invariant {invariant} is violated by the initial state:" in lines:
        length = 1
    elif status == 12 and f"Error: Invariant {invariant} is violated." in lines:
        length = sum(1 for line in lines if re.match(r"State [0-9]+:", line))
    if length:
        return Result(Outcome.WITNESS, name, run.label, operator, f"{length} states ({length - 1} transitions)",
                      trace=tlc_trace.parse(re.split(r"\r\n|\r|\n", log)) if traces else None)
    if status == 0 and "No error has been found" in log:
        return Result(Outcome.UNREACHED, name, run.label, operator)
    return Result(Outcome.INCOMPLETE, name, run.label, operator, detail=incomplete,
                  lines=tuple(log.removesuffix("\n").split("\n")) if log else ())


class Runner:
    """Run the selected tasks and report each result to emit."""

    def __init__(self, tlc, matrix_dir, only, emit, work, keep_results=False):
        self.tlc, self.matrix_dir, self.only, self.emit, self.work = tlc, matrix_dir, only, emit, work
        self.runs_total = self.passed = self.states = self.reach_total = self.reached = 0
        self.failed = False
        # Only the HTML report reads the results and their traces.
        self.results = [] if keep_results else None

    def report(self, result):
        if self.results is not None:
            self.results.append(result)
        self.failed |= result.outcome not in (Outcome.PASS, Outcome.WITNESS)
        self.emit(result)

    def check(self, task):
        if isinstance(task, Result):
            self.reach_total += task.outcome is Outcome.NO_RUN
            self.report(task)
            return
        if self.only not in task.run.label:
            return
        if task.reach:
            self.reach_total += 1
        else:
            self.runs_total += 1
        result = run_task(self.tlc, self.matrix_dir, task, self.work, traces=self.results is not None)
        if result.outcome is Outcome.PASS:
            self.passed += 1
            self.states += result.states
        elif result.outcome is Outcome.WITNESS:
            self.reached += 1
        self.report(result)


REPORT_REMEDY = "set it to a file in an existing directory that you can write to, or unset it to write no report"


def validate_report_path(raw: str) -> Path | None:
    """Return the TLC_HTML_REPORT path, checked before TLC starts, or None when it is unset.

    Raise runner.Unavailable naming the setting when the report cannot be written there.
    """
    trimmed = raw.strip()
    if not trimmed:
        return None

    def unavailable(problem):
        return runner.Unavailable(f"UNAVAILABLE TLC_HTML_REPORT={trimmed!r} {problem}; {REPORT_REMEDY}")

    seps = tuple(dict.fromkeys(s for s in ("/", os.sep, os.altsep) if s))
    dot_suffixes = tuple(f"{sep}." for sep in seps) + tuple(f"{sep}.." for sep in seps)
    if trimmed in (".", "..") or trimmed.endswith(seps + dot_suffixes):
        raise unavailable("is a directory")
    path = Path(trimmed)
    try:
        is_dir = path.is_dir()
        parent_is_dir = path.parent.is_dir()
        exists = path.exists()
        is_file = path.is_file() if exists else False
    except OSError as error:
        raise unavailable(f"is not accessible: {error}") from error
    if is_dir:
        raise unavailable("is a directory")
    if not parent_is_dir:
        raise unavailable("is not in an existing directory")
    if exists and not is_file:
        raise unavailable("is not a regular file")
    try:
        fd, temp_path = tempfile.mkstemp(dir=path.parent, prefix=f".{path.name}.")
    except OSError as error:
        raise unavailable(f"is not writable: {error}") from error
    try:
        os.close(fd)
    finally:
        Path(temp_path).unlink(missing_ok=True)
    return path


def main():
    if sys.argv[1:] == ["ready"]:
        checker = engine()
        checker.preflight()
        print(checker.ready_line)
        storage.report()
        return 0
    if not 2 <= len(sys.argv) <= 3:
        print("usage: tlc-matrix.sh <matrix-file> [label-substring]")
        return 2
    matrix, only = sys.argv[1], sys.argv[2] if len(sys.argv) == 3 else ""
    if not Path(matrix).is_file():
        print(f"FAIL {matrix} does not exist")
        return 1
    try:
        plan = MatrixPlan(matrix)
    except MatrixError as error:
        print("\n".join(f"FAIL {problem}" for problem in error.problems))
        return 2
    checker = engine()
    report_path = validate_report_path(os.environ.get("TLC_HTML_REPORT", ""))
    with tempfile.TemporaryDirectory(dir=storage.ensure_temp_root()) as work:
        print(f"ENGINE {checker.label}", flush=True)
        matrix_runner = Runner(checker, Path(matrix).resolve().parent, only, lambda result: print("\n".join(render(result, timed=True)), flush=True), Path(work),
                               keep_results=report_path is not None)
        for task in plan:
            matrix_runner.check(task)
    if matrix_runner.runs_total == 0:
        matching = f"matching '{only}' " if only else ""
        print(f"FAIL no run {matching}in {matrix}")
        return 1
    summary = f"SUMMARY {matrix_runner.passed} of {matrix_runner.runs_total} runs passed"
    if matrix_runner.reach_total:
        summary += f", {matrix_runner.reached} of {matrix_runner.reach_total} reach checks passed"
    summary_line = f"{summary}, {matrix_runner.states} distinct states in total{checker.summary_suffix}"
    print(summary_line)
    if report_path is not None:
        import tlc_report

        try:
            tlc_report.write_html(report_path, Path(matrix).name, matrix_runner.results, summary_line, only=only, engine=checker.label)
        except OSError as error:
            # A failed run's status wins over a report that could not be written.
            print(f"UNAVAILABLE TLC_HTML_REPORT={str(report_path)!r} could not be written: {error}; {REPORT_REMEDY}")
            return 1 if matrix_runner.failed else 3
    return int(matrix_runner.failed)


if __name__ == "__main__":
    runner.run(main)
