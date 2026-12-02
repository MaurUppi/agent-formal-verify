#!/usr/bin/env python3
# Copyright (c) 2026 Michael Denyer
# SPDX-License-Identifier: GPL-3.0-only
"""Stage the pinned TLC for an eval home, or prepare a suite before the CLI strips environment overrides."""
import hashlib
import importlib
import json
import os
import shutil
import sys
import tempfile
from datetime import UTC, datetime
from pathlib import Path

sys.dont_write_bytecode = True
suite = Path(__file__).resolve().parents[1]
root = suite.parent
sys.path.insert(0, str(root / "skills/formal-verify/scripts"))
Tlc = importlib.import_module("tlc").Tlc


def source_jar(home):
    supplied = os.environ.get("TLC_JAR")
    cache = os.environ.get("TLC_CACHE")
    if supplied:
        return Path(supplied)
    if cache:
        return Path(cache) / filename
    staged = suite / ".tools/tla" / filename
    return staged if staged.parent.exists() else home / ".cache/tla" / filename


def copy_jar(source, destination):
    data = source.read_bytes()
    if hashlib.sha256(data).hexdigest() != Tlc.sha256:
        raise ValueError(f"eval fixtures require the pinned TLC {Tlc.version}; {source} does not match its SHA256")
    destination.mkdir(parents=True, exist_ok=True)
    (destination / filename).write_bytes(data)


def prepare():
    source = source_jar(Path.home()).resolve()
    stage = Path(tempfile.mkdtemp(prefix="evals-tlc.", dir=root))
    try:
        tools = stage / ".tools/tla"
        copy_jar(source, tools)
        for directory in suite.iterdir():
            if directory.name == "lib" or (directory / "case.yaml").is_file():
                shutil.copytree(directory, stage / directory.name)
        (tools / "provenance.json").write_text(json.dumps({
            "source": str(source), "version": Tlc.version, "sha256": Tlc.sha256,
            "prepared_at": datetime.now(UTC).isoformat(),
        }, indent=2) + "\n")
    except Exception:
        shutil.rmtree(stage)
        raise
    print(stage.name)


filename = f"tla2tools-{Tlc.version}.jar"
if __name__ == "__main__":
    try:
        if sys.argv[1:] == ["prepare"]:
            prepare()
        elif len(sys.argv) == 4 and sys.argv[1] == "provide":
            copy_jar(source_jar(Path(sys.argv[2])), Path(sys.argv[3]) / ".cache/tla")
        else:
            raise ValueError("usage: tlc-fixture.py prepare | provide <operator-home> <run-home>")
    except (OSError, ValueError) as error:
        print(f"TLC fixture: {error}", file=sys.stderr)
        sys.exit(1)
