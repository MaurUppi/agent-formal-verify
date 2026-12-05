#!/usr/bin/env python3
# Copyright (c) 2026 Michael Denyer
# SPDX-License-Identifier: GPL-3.0-only
"""Read an agent's event stream into harness-neutral calls, text and token usage.

One reader per harness turns the stream that harness writes (Claude Code stream-json, `opencode run --format json`,
`pi -p --mode json`) into the same Run, so one set of checks grades all three.
"""
from __future__ import annotations

import json
import os
import posixpath
import re
from dataclasses import dataclass


@dataclass(frozen=True)
class Call:
    """One tool call and its result.

    kind is shell, edit, read, skill or other. name is the harness's own tool name. path is relative to the
    workspace when inside it. ok is False for an error result, a nonzero shell exit or no result. issued and
    answered order calls within one run: event positions for Claude and Pi, the tool's start and end times for
    OpenCode. answered is None for a call with no result.
    """

    kind: str
    name: str
    command: str
    path: str
    skill: str
    output: str
    ok: bool
    issued: int | float | None
    answered: int | float | None


@dataclass(frozen=True)
class Usage:
    """Model requests and tokens. input counts uncached, cache-read and cache-write tokens together."""

    requests: int
    input: int
    output: int


@dataclass(frozen=True)
class Run:
    """text is all assistant text joined by newlines, reply the last assistant text.

    roots are the directories that paths are made relative to: the workspace given, then the stream's own cwd.
    """

    workspace: str | None
    roots: tuple[str, ...]
    calls: tuple[Call, ...]
    text: str
    reply: str
    usage: Usage


def events(lines):
    """Parse JSON lines, skipping blank and malformed ones."""
    for line in lines:
        line = line.strip()
        if not line:
            continue
        try:
            event = json.loads(line)
        except ValueError:
            continue
        if isinstance(event, dict):
            yield event


def relative(path, *workspaces):
    """Return path relative to the first workspace that holds it, else path without a leading ./.

    A relative path starts from the first workspace, as the harness's tools take it from their working directory.
    """
    path = path or ""
    first = next((workspace for workspace in workspaces if workspace), None)
    if path and first and not path.startswith("/"):
        path = posixpath.join(os.path.abspath(first), path)
    if path.startswith("/"):
        path = posixpath.normpath(path)
        for workspace in workspaces:
            if not workspace:
                continue
            spellings = {os.path.abspath(workspace), os.path.realpath(workspace)}
            for root in spellings | {re.sub(r"^/private(?=/)", "", root) for root in spellings}:
                root = root.rstrip("/")
                if path.startswith(root + "/"):
                    return path[len(root) + 1:]
    while path.startswith("./"):
        path = path[2:]
    return path


def skill_of_path(path):
    """Return the skill name when path is a skills/<name>/SKILL.md file, else an empty string."""
    match = re.search(r"(?:^|/)skills/([^/]+)/SKILL\.md$", path or "")
    return match.group(1) if match else ""


def _text_of(content):
    if isinstance(content, str):
        return content
    if isinstance(content, list):
        return "".join(part.get("text", "") for part in content if isinstance(part, dict) and part.get("type") == "text")
    return ""


def _run(roots, entries, texts, usage):
    """Freeze the call dicts, relativising paths against each root. The first root is the run's workspace."""
    roots = tuple(root for root in roots if root)
    calls = tuple(Call(**{**entry, "path": relative(entry["path"], *roots)}) for entry in entries)
    texts = [text for text in texts if text]
    return Run(roots[0] if roots else None, roots, calls, "\n".join(texts), texts[-1] if texts else "", usage)


def _entry(kind, name, command="", path="", skill="", output="", ok=False):
    return {"kind": kind, "name": name, "command": command, "path": path, "skill": skill, "output": output, "ok": ok,
            "issued": None, "answered": None}


CLAUDE_EDITS = {"Edit", "Write", "MultiEdit", "NotebookEdit"}


def read_claude(lines, workspace=None):
    """Read Claude Code stream-json. Assistant events repeat per content block under one message id.

    A shell run sent to the background ends with a task notification, which says whether it completed. Each Read of
    its output file after that notification adds a copy of the shell call with that Read's text as its output.
    """
    pending, entries, texts, message_ids = {}, [], [], []
    results, fallback = [], {}
    finished = {}  # output file of a background run that has ended -> its shell call
    stream_cwd = None
    for position, event in enumerate(events(lines)):
        kind = event.get("type")
        if kind == "system" and event.get("subtype") == "init":
            stream_cwd = stream_cwd or event.get("cwd")
        elif kind == "system" and event.get("subtype") == "task_notification":
            call = pending.get(event.get("tool_use_id"))
            if call is not None and call["kind"] == "shell" and event.get("output_file"):
                call["ok"] = event.get("status") == "completed"
                finished[event["output_file"]] = call
        elif kind == "result" and isinstance(event.get("usage"), dict):
            results.append(event["usage"])
        elif kind == "assistant":
            message = event.get("message") or {}
            if message.get("id") and message["id"] not in message_ids:
                message_ids.append(message["id"])
            if isinstance(message.get("usage"), dict) and message.get("id"):
                fallback[message["id"]] = message["usage"]
            for block in message.get("content") or []:
                if block.get("type") == "text":
                    texts.append(block.get("text", ""))
                elif block.get("type") == "tool_use":
                    entries.append({**_claude_call(block), "issued": position})
                    pending[block.get("id")] = entries[-1]
        elif kind == "user":
            content = (event.get("message") or {}).get("content")
            for block in content if isinstance(content, list) else []:
                call = pending.get(block.get("tool_use_id")) if block.get("type") == "tool_result" else None
                if call is not None:
                    call.update(output=_text_of(block.get("content")), ok=not block.get("is_error"), answered=position)
                    owner = finished.get(call["path"]) if call["kind"] == "read" and call["ok"] else None
                    if owner is not None:
                        # The Read numbers each line, and Claude Code ends the file with the run's exit line.
                        text = re.sub(r"(?m)^ *\d+\t", "", call["output"])
                        text = re.sub(r"\n*\[exited with code -?\d+\]\n*\Z", "\n", text)
                        entries.append({**owner, "output": text, "answered": position})
    usages = results or list(fallback.values())
    tokens_in = sum(u.get("input_tokens", 0) + u.get("cache_read_input_tokens", 0) + u.get("cache_creation_input_tokens", 0) for u in usages)
    tokens_out = sum(u.get("output_tokens", 0) for u in usages)
    usage = Usage(len(message_ids), tokens_in, tokens_out)
    return _run((workspace, stream_cwd), entries, texts, usage)


def _claude_call(block):
    name, args = block.get("name", ""), block.get("input") or {}
    path = args.get("file_path") or args.get("notebook_path") or ""
    if name == "Bash":
        return _entry("shell", name, command=args.get("command", ""))
    if name in CLAUDE_EDITS:
        return _entry("edit", name, path=path)
    if name == "Read":
        return _entry("read", name, path=path)
    if name == "Skill":
        return _entry("skill", name, skill=str(args.get("skill", "")).split(":", 1)[-1])
    return _entry("other", name)


OPENCODE_EDITS = {"edit", "write", "multiedit", "patch", "apply_patch"}


def read_opencode(lines, workspace=None):
    """Read `opencode run --format json`. Events carry no cwd, so the workspace is passed in.

    A tool part arrives when its tool has finished, so its start and end times order the calls. If any part lacks
    them, every call takes its place in the order of the parts instead.
    """
    entries, texts = [], []
    requests = tokens_in = tokens_out = 0
    for event in events(lines):
        part = event.get("part") or {}
        if event.get("type") == "text":
            texts.append(part.get("text", ""))
        elif event.get("type") == "step_finish":
            counts = part.get("tokens") or {}
            cache = counts.get("cache") or {}
            requests += 1
            tokens_in += counts.get("input", 0) + cache.get("read", 0) + cache.get("write", 0)
            tokens_out += counts.get("output", 0) + counts.get("reasoning", 0)
        elif event.get("type") == "tool_use":
            entries.extend(_opencode_calls(part))
    if not all(isinstance(e["issued"], (int, float)) and isinstance(e["answered"], (int, float)) for e in entries):
        for index, entry in enumerate(entries):
            entry["issued"] = entry["answered"] = index
    return _run((workspace,), entries, texts, Usage(requests, tokens_in, tokens_out))


# A patch names each file it changes on a line of its own text, as `*** Update File: src/lib.rs`.
PATCH_FILE = re.compile(r"(?m)^\*\*\* (?:(?:Add|Update|Delete) File|Move to): (.+?)\s*$")


def _opencode_calls(part):
    """Return the calls of one tool part: one edit for each file that a patch names, else one call."""
    state = part.get("state") or {}
    args, time = state.get("input") or {}, state.get("time") or {}
    call = {**_opencode_call(part), "issued": time.get("start"), "answered": time.get("end")}
    if call["kind"] != "edit" or call["path"]:
        return [call]
    return [{**call, "path": path} for path in PATCH_FILE.findall(args.get("patchText") or "")] or [call]


def _opencode_call(part):
    name, state = part.get("tool", ""), part.get("state") or {}
    args = state.get("input") or {}
    failed = state.get("status") != "completed"
    output = state.get("error") if failed else state.get("output")
    output = output if isinstance(output, str) else ""
    path = args.get("path") or args.get("filePath") or ""
    if name == "shell":
        exit_code = ((state.get("metadata") or {}).get("metadata") or {}).get("exit")
        return _entry("shell", name, command=args.get("command", ""), output=output, ok=not failed and exit_code in (None, 0))
    if name in OPENCODE_EDITS:
        return _entry("edit", name, path=path, output=output, ok=not failed)
    if name == "read":
        return _entry("read", name, path=path, output=output, ok=not failed)
    if name == "skill":
        return _entry("skill", name, skill=str(args.get("id", "")), output=output, ok=not failed)
    return _entry("other", name, output=output, ok=not failed)


PI_EDITS = {"edit", "write"}


def read_pi(lines, workspace=None):
    """Read `pi -p --mode json`, using only message_end events."""
    pending, entries, texts = {}, [], []
    requests = tokens_in = tokens_out = 0
    stream_cwd = None
    for position, event in enumerate(events(lines)):
        if event.get("type") == "session":
            stream_cwd = stream_cwd or event.get("cwd")
        if event.get("type") != "message_end":
            continue
        message = event.get("message") or {}
        if message.get("role") == "assistant":
            usage = message.get("usage") or {}
            requests += 1
            tokens_in += usage.get("input", 0) + usage.get("cacheRead", 0) + usage.get("cacheWrite", 0)
            tokens_out += usage.get("output", 0)
            for part in message.get("content") or []:
                if part.get("type") == "text":
                    texts.append(part.get("text", ""))
                elif part.get("type") == "toolCall":
                    entries.append({**_pi_call(part), "issued": position})
                    pending[part.get("id")] = entries[-1]
        elif message.get("role") == "toolResult" and message.get("toolCallId") in pending:
            pending[message["toolCallId"]].update(output=_text_of(message.get("content")), ok=not message.get("isError"),
                                                  answered=position)
    return _run((workspace, stream_cwd), entries, texts, Usage(requests, tokens_in, tokens_out))


def _pi_call(part):
    name, args = part.get("name", ""), part.get("arguments") or {}
    path = (args.get("path") or "").removeprefix("@")  # Pi's file tools drop one leading @
    if name == "bash":
        return _entry("shell", name, command=args.get("command") or "")
    if name in PI_EDITS:
        return _entry("edit", name, path=path)
    if name == "read":
        skill = skill_of_path(path)
        return _entry("skill" if skill else "read", name, path=path, skill=skill)
    return _entry("other", name)


READERS = {"claude": read_claude, "opencode": read_opencode, "pi": read_pi}
