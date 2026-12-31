#!/usr/bin/env python3
"""Shared Challenge source slicing, supplement, and configuration utilities.

Strict dependency processing uses CoreClosure.lean, OriginalGraph.lean, and
strict_selection.py. Original blocks and interstitial commands remain exact byte
slices; no declaration ownership is guessed from Lean text.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from dataclasses import dataclass
from pathlib import Path
import re
import sys
from typing import Iterable

EXPECTED_ORIGINAL_LINES = 37_779
EXPECTED_TARGET_COUNT = 46
EXPECTED_HELPERS = 41
EXPECTED_ORIGINAL_SHA256 = "7192667d9446d5714487fb3907e57df3184e74b949f0810ab0477fc7f0b54e1d"
CORE_BASE_COMMIT = "72f39a6adb58827fabdda2243c1a9d2ece2d7a04b9fbef7eb70427f0d835bd1e"
CATEGORIES_SOURCE_PATH = "GaussianModel/Foundations/CategoriesAndStructures/Defs.lean"
CATEGORIES_SOURCE_SHA256 = "7e70bd3e121483463f7931dfe7d327cdb270e5468d5efc1c6f8c4d7b4f2f7340"
CATEGORIES_NAME = "GaussianFoundations.Statement.CategoriesGiveWeil"
# Inclusive source lines; declaration slices include their original following blank line.
SUPPLEMENT_DECLARATIONS = {
    "GaussianFoundations.Statement.IsCode": (9, 18),
    "GaussianFoundations.Statement.IsLipschitz": (19, 21),
    "GaussianFoundations.Statement.IsFaithful": (22, 23),
    "GaussianFoundations.Statement.HasCode": (24, 27),
    CATEGORIES_NAME: (28, 32),
}
THEOREM_NAMES = [
    "Core.riemann", "Core.points", "Core.scalars", "Core.presentations", "Core.categories",
]
STUBS = """namespace Core
theorem riemann : _root_.RiemannHypothesis := sorry
theorem points : GaussianFoundations.Points.PointsAreZeros ∧ GaussianFoundations.Points.ZerosArePoints ∧ GaussianFoundations.Points.HardExampleExists := sorry
theorem scalars : GaussianFoundations.Points.ScalarsExist := sorry
theorem presentations : MainClauses.ArithmeticGeometry.Zeros.PresentationsExist := sorry
theorem categories : GaussianFoundations.Statement.CategoriesGiveWeil := sorry
end Core
""".encode("utf-8")


class ChallengeError(ValueError):
    """A fail-closed source, range, selection, or supplement error."""


@dataclass(frozen=True)
class Block:
    ordinal: int
    raw: bytes
    byte_start: int
    byte_end: int
    line_start: int
    line_end: int
    marker: str | None

    @property
    def anonymous(self) -> bool:
        return self.marker is None

    @property
    def sha256(self) -> str:
        return hashlib.sha256(self.raw).hexdigest()


@dataclass(frozen=True)
class Interstitial:
    before_ordinal: int
    raw: bytes
    byte_start: int
    byte_end: int
    line_start: int
    line_end: int

    @property
    def sha256(self) -> str:
        return hashlib.sha256(self.raw).hexdigest()


@dataclass(frozen=True)
class ChallengeSource:
    preamble: bytes
    blocks: tuple[Block, ...]
    interstitials: tuple[Interstitial, ...] = ()
    trailing: bytes = b""


@dataclass(frozen=True)
class CategoriesSupplement:
    raw: bytes
    manifest: dict


@dataclass(frozen=True)
class _Command:
    start: int
    end: int
    line: int
    keyword: str
    argument: str


def _line_count(data: bytes) -> int:
    return len(data.splitlines())


def _sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def require_pinned_original(data: bytes) -> None:
    actual_lines = _line_count(data)
    if actual_lines != EXPECTED_ORIGINAL_LINES:
        raise ChallengeError(f"expected {EXPECTED_ORIGINAL_LINES} original lines, got {actual_lines}")
    actual_sha = _sha(data)
    if actual_sha != EXPECTED_ORIGINAL_SHA256:
        raise ChallengeError(
            f"pinned original SHA256 mismatch: expected {EXPECTED_ORIGINAL_SHA256}, got {actual_sha}"
        )


def _sanitize(source: bytes) -> bytes:
    """Blank comments and strings while retaining byte offsets and newlines."""
    out = bytearray(source)
    normal, line_comment, block_comment, string = range(4)
    state = normal
    depth = 0
    escaped = False
    i = 0
    while i < len(source):
        c = source[i]
        pair = source[i:i + 2]
        if state == normal:
            if pair == b"--":
                out[i] = out[i + 1] = 32
                state = line_comment
                i += 2
                continue
            if pair == b"/-":
                out[i] = out[i + 1] = 32
                depth = 1
                state = block_comment
                i += 2
                continue
            if c == 34:
                out[i] = 32
                escaped = False
                state = string
            i += 1
            continue
        if state == line_comment:
            if c in (10, 13):
                state = normal
            else:
                out[i] = 32
            i += 1
            continue
        if state == block_comment:
            if pair == b"/-":
                out[i] = out[i + 1] = 32
                depth += 1
                i += 2
                continue
            if pair == b"-/":
                out[i] = out[i + 1] = 32
                depth -= 1
                i += 2
                if depth == 0:
                    state = normal
                continue
            if c not in (10, 13):
                out[i] = 32
            i += 1
            continue
        if c not in (10, 13):
            out[i] = 32
        if escaped:
            escaped = False
        elif c == 92:
            escaped = True
        elif c == 34:
            state = normal
        i += 1
    if state == block_comment:
        raise ChallengeError("unclosed block comment")
    if state == string:
        raise ChallengeError("unclosed string literal")
    return bytes(out)


def _commands(source: bytes) -> list[_Command]:
    clean = _sanitize(source)
    commands: list[_Command] = []
    offset = 0
    pattern = re.compile(
        rb"^[ \t]*(noncomputable[ \t]+section|section|namespace|mutual|new_file|end)"
        rb"(?:[ \t]+([^\r\n]*))?[ \t]*(?=\r?$)"
    )
    for line_number, line in enumerate(clean.splitlines(keepends=True), 1):
        body = line.rstrip(b"\r\n")
        match = pattern.match(body)
        if match:
            raw_keyword = match.group(1)
            keyword = "section" if raw_keyword.startswith(b"noncomputable") else raw_keyword.decode("ascii")
            argument_match = pattern.match(source[offset:offset + len(body)]) if keyword == "new_file" else match
            argument = (argument_match.group(2) or b"").strip().decode("utf-8")
            commands.append(_Command(offset, offset + len(line), line_number, keyword, argument))
        offset += len(line)
    return commands


def _scopes(command: _Command) -> int:
    """Dotted namespaces open and dotted ends close one scope per component."""
    return max(1, len(command.argument.split("."))) if command.keyword in {"namespace", "end"} else 1


def split_challenge(source: bytes) -> ChallengeSource:
    """Preserve preamble, marked blocks, and top-level content between blocks."""
    if not source:
        raise ChallengeError("empty Challenge.lean")
    commands = _commands(source)
    blocks: list[Block] = []
    interstitials: list[Interstitial] = []
    preamble: bytes | None = None
    cursor = 0
    previous_line_end = 0
    i = 0
    openers = {"section", "namespace", "mutual"}
    while i < len(commands):
        outer = commands[i]
        if outer.keyword not in openers:
            i += 1
            continue
        depth = 0
        markers: list[_Command] = []
        while i < len(commands):
            command = commands[i]
            if command.keyword in openers:
                depth += _scopes(command)
            elif command.keyword == "end":
                depth -= _scopes(command)
                if depth < 0:
                    raise ChallengeError(f"unmatched end at byte {command.start}")
            elif command.keyword == "new_file":
                markers.append(command)
            i += 1
            if depth == 0:
                break
        if depth != 0:
            raise ChallengeError(f"unclosed {outer.keyword} at byte {outer.start}")
        if not markers:
            if preamble is not None:
                raise ChallengeError(f"unmarked outer {outer.keyword} after blocks at byte {outer.start}")
            continue
        if outer.keyword != "section":
            raise ChallengeError(f"new_file marker outside outer section at byte {outer.start}")
        if len(markers) != 1:
            raise ChallengeError(f"multiple new_file markers in block at byte {outer.start}")
        if preamble is None:
            preamble = source[:outer.start]
        else:
            gap = source[cursor:outer.start]
            if gap.strip():
                interstitials.append(Interstitial(
                    before_ordinal=len(blocks), raw=gap, byte_start=cursor, byte_end=outer.start,
                    line_start=previous_line_end + 1, line_end=outer.line - 1,
                ))
        end = commands[i - 1]
        blocks.append(Block(
            ordinal=len(blocks), raw=source[outer.start:end.end],
            byte_start=outer.start, byte_end=end.end,
            line_start=outer.line, line_end=end.line, marker=markers[0].argument or None,
        ))
        cursor = end.end
        previous_line_end = end.line
    if preamble is None or not blocks:
        raise ChallengeError("no section/new_file/end blocks found")
    trailing = source[cursor:]
    if trailing.strip():
        raise ChallengeError("non-whitespace content after final block")
    return ChallengeSource(preamble, tuple(blocks), tuple(interstitials), trailing)


def selected_interstitials(source: ChallengeSource, selected: Iterable[Block]) -> list[Interstitial]:
    """Defer each gap until the first selected block following its original site."""
    selected_ordinals = {block.ordinal for block in selected}
    gaps = {gap.before_ordinal: gap for gap in source.interstitials}
    pending: list[Interstitial] = []
    emitted: list[Interstitial] = []
    for ordinal in range(len(source.blocks)):
        if ordinal in gaps:
            pending.append(gaps[ordinal])
        if ordinal in selected_ordinals:
            emitted.extend(pending)
            pending.clear()
    return emitted


def _line_slice(lines: list[bytes], start: int, end: int) -> bytes:
    return b"".join(lines[start - 1:end])


def build_categories_supplement(path: Path, presence: dict[str, bool]) -> CategoriesSupplement:
    """Copy exact pinned core slices for declarations absent from ChallengeOriginal."""
    try:
        data = path.read_bytes()
    except OSError as exc:
        raise ChallengeError(f"cannot read categories source {path}: {exc}") from exc
    if _sha(data) != CATEGORIES_SOURCE_SHA256:
        raise ChallengeError(f"categories source SHA256 mismatch for {path}: {_sha(data)}")
    if set(presence) != set(SUPPLEMENT_DECLARATIONS):
        raise ChallengeError(f"incomplete categories presence input: {presence}")
    if presence[CATEGORIES_NAME]:
        raise ChallengeError("CategoriesGiveWeil already exists in original; supplement would duplicate it")
    lines = data.splitlines(keepends=True)
    if len(lines) != 33:
        raise ChallengeError(f"categories source expected 33 lines, got {len(lines)}")
    included = [name for name in SUPPLEMENT_DECLARATIONS if not presence[name]]
    context = _line_slice(lines, 4, 7)
    end = _line_slice(lines, 33, 33)
    slices = {name: _line_slice(lines, *SUPPLEMENT_DECLARATIONS[name]) for name in included}
    slice_description = ", ".join(
        f"{name}:{SUPPLEMENT_DECLARATIONS[name][0]}-{SUPPLEMENT_DECLARATIONS[name][1]}" for name in included
    )
    header = (
        "/- PHASE 6 CORE-ONLY SUPPLEMENT - NOT PART OF THE PINNED ORIGINAL CHALLENGE.\n"
        "Source repository: ghgit/gln-gaussian-core\n"
        f"Base commit: {CORE_BASE_COMMIT}\n"
        f"Source file: {CATEGORIES_SOURCE_PATH}\n"
        f"Source SHA256: {CATEGORIES_SOURCE_SHA256}\n"
        "Exact context: lines 4-7 and namespace end line 33.\n"
        f"Included declaration slices: {slice_description}.\n"
        "Original Challenge lacks CategoriesGiveWeil; no statement is hand-restated.\n"
        "-/\n\n"
    ).encode("utf-8")
    raw = header + context + b"\n" + b"".join(slices.values()) + end + b"\n/- END PHASE 6 CORE-ONLY SUPPLEMENT. -/\n\n"
    manifest = {
        "deviation": "core-only supplement required because CategoriesGiveWeil is absent from pinned Challenge",
        "source_repository": "ghgit/gln-gaussian-core",
        "base_commit": CORE_BASE_COMMIT,
        "source_file": CATEGORIES_SOURCE_PATH,
        "source_sha256": CATEGORIES_SOURCE_SHA256,
        "context": {"lines": "4-7", "sha256": _sha(context)},
        "namespace_end": {"line": 33, "sha256": _sha(end)},
        "declarations": {},
        "raw_sha256": _sha(raw),
    }
    for name, (start, finish) in SUPPLEMENT_DECLARATIONS.items():
        manifest["declarations"][name] = {
            "present_in_original": presence[name], "included": name in included,
            "source_lines": f"{start}-{finish}",
            "source_slice_sha256": _sha(_line_slice(lines, start, finish)),
        }
    return CategoriesSupplement(raw, manifest)


def generated_bytes(
    source: ChallengeSource, selected: Iterable[Block], supplement: bytes = b"",
) -> bytes:
    parts = [source.preamble]
    if source.preamble and not source.preamble.endswith((b"\n", b"\r")):
        parts.append(b"\n")
    selected_ordinals = {block.ordinal for block in selected}
    gaps = {gap.before_ordinal: gap for gap in source.interstitials}
    pending: list[Interstitial] = []
    for block in source.blocks:
        if block.ordinal in gaps:
            pending.append(gaps[block.ordinal])
        if block.ordinal not in selected_ordinals:
            continue
        for gap in pending:
            parts.append(gap.raw)
            if gap.raw and not gap.raw.endswith((b"\n", b"\r")):
                parts.append(b"\n")
        pending.clear()
        parts.append(block.raw)
        if not block.raw.endswith((b"\n", b"\r")):
            parts.append(b"\n")
        parts.append(b"\n")
    parts.append(supplement)
    parts.append(STUBS)
    return b"".join(parts)


def _atomic_write(path: Path, data: bytes) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + ".tmp")
    temporary.write_bytes(data)
    os.replace(temporary, path)


def write_split(source: bytes, output: Path, *, pinned: bool = True) -> ChallengeSource:
    if pinned:
        require_pinned_original(source)
    parsed = split_challenge(source)
    if output.exists() and any(output.iterdir()):
        raise ChallengeError(f"split output directory is not empty: {output}")
    output.mkdir(parents=True, exist_ok=True)
    _atomic_write(output / "preamble.lean", parsed.preamble)
    manifest = {
        "source_sha256": _sha(source), "source_lines": _line_count(source),
        "preamble": {
            "file": "preamble.lean", "bytes": len(parsed.preamble),
            "lines": _line_count(parsed.preamble), "sha256": _sha(parsed.preamble),
        },
        "blocks": [], "interstitials": [],
    }
    for block in parsed.blocks:
        filename = f"{block.ordinal:06d}.lean"
        _atomic_write(output / filename, block.raw)
        manifest["blocks"].append({
            "ordinal": block.ordinal, "file": filename,
            "byte_start": block.byte_start, "byte_end": block.byte_end,
            "line_start": block.line_start, "line_end": block.line_end,
            "anonymous": block.anonymous, "marker": block.marker,
            "lines": _line_count(block.raw), "sha256": block.sha256,
        })
    for gap in parsed.interstitials:
        filename = f"interstitial-{gap.before_ordinal:06d}.lean"
        _atomic_write(output / filename, gap.raw)
        manifest["interstitials"].append({
            "before_ordinal": gap.before_ordinal, "file": filename,
            "byte_start": gap.byte_start, "byte_end": gap.byte_end,
            "line_start": gap.line_start, "line_end": gap.line_end,
            "has_content": bool(gap.raw.strip()), "sha256": gap.sha256,
        })
    _atomic_write(output / "manifest.json", (json.dumps(manifest, indent=2, sort_keys=True) + "\n").encode())
    return parsed


def validate_config(path: Path) -> dict:
    try:
        config = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        raise ChallengeError(f"cannot read comparator config {path}: {exc}") from exc
    expected_static = {
        "challenge_module": "ChallengeCore", "solution_module": "CoreSolution",
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"], "enable_nanoda": True,
    }
    names = config.get("theorem_names")
    valid_names = isinstance(names, list) and len(names) == EXPECTED_TARGET_COUNT
    if valid_names:
        helpers = names[len(THEOREM_NAMES):]
        valid_names = (
            names[:len(THEOREM_NAMES)] == THEOREM_NAMES and
            helpers == sorted(helpers) and len(set(helpers)) == EXPECTED_HELPERS and
            all(isinstance(name, str) and name and not name.startswith("Core.") for name in helpers)
        )
    static_match = all(config.get(key) == value for key, value in expected_static.items())
    if set(config) != {"challenge_module", "solution_module", "theorem_names", "permitted_axioms", "enable_nanoda"} \
            or not static_match or not valid_names:
        raise ChallengeError("comparator config is not the generated five-main/41-helper Phase 6 contract")
    return config


def _read(path: Path) -> bytes:
    try:
        return path.read_bytes()
    except OSError as exc:
        raise ChallengeError(f"cannot read {path}: {exc}") from exc


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    subparsers = parser.add_subparsers(dest="command", required=True)
    split_parser = subparsers.add_parser("split")
    split_parser.add_argument("--input", type=Path, required=True)
    split_parser.add_argument("--output-dir", type=Path, required=True)
    generate_parser = subparsers.add_parser("generate")
    generate_parser.add_argument("--input", type=Path, required=True)
    generate_parser.add_argument("--core-closure", type=Path, required=True)
    generate_parser.add_argument("--original-graph", type=Path, required=True)
    generate_parser.add_argument("--core-root", type=Path, default=Path("."))
    generate_parser.add_argument("--supplement-manifest", type=Path, required=True)
    generate_parser.add_argument("--output", type=Path, required=True)
    config_parser = subparsers.add_parser("check-config")
    config_parser.add_argument("config", type=Path)
    config_parser.add_argument("--helpers", type=Path)
    write_config_parser = subparsers.add_parser("write-config")
    write_config_parser.add_argument("--helpers", type=Path, required=True)
    write_config_parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args(argv)
    try:
        if args.command == "split":
            source = _read(args.input)
            parsed = write_split(source, args.output_dir)
            anonymous = sum(block.anonymous for block in parsed.blocks)
            content_gaps = sum(bool(gap.raw.strip()) for gap in parsed.interstitials)
            print(
                f"split {len(parsed.blocks)} blocks ({anonymous} anonymous), "
                f"{len(parsed.interstitials)} interstitials ({content_gaps} with content), "
                f"{_line_count(source)} lines, sha256 {_sha(source)}"
            )
        elif args.command == "generate":
            source = _read(args.input)
            sys.modules.setdefault("challenge", sys.modules[__name__])
            sys.path.append(str(Path(__file__).resolve().parent))
            import strict_selection
            output, manifest, selected = strict_selection.generate_strict(
                source, args.core_closure, args.original_graph, args.core_root,
                enforce_real_count=True,
            )
            _atomic_write(args.output, output)
            _atomic_write(
                args.supplement_manifest,
                (json.dumps(manifest, indent=2, sort_keys=True) + "\n").encode("utf-8"),
            )
            print(
                f"strict selection {len(selected)} original blocks, "
                f"{manifest['selected_original_lines']} original block lines; "
                f"core {manifest['core_constants']} ({manifest['core_absent']} absent); "
                f"generated {manifest['generated_lines']} lines, sha256 {manifest['generated_sha256']}"
            )
        elif args.command == "write-config":
            sys.modules.setdefault("challenge", sys.modules[__name__])
            sys.path.append(str(Path(__file__).resolve().parent))
            import helper_targets
            helpers = helper_targets.read_helpers(args.helpers)
            config = helper_targets.write_config(helpers, args.output)
            print(f"wrote {len(config['theorem_names'])} targets: 5 main + {len(helpers)} generated helpers")
        else:
            config = validate_config(args.config)
            if args.helpers:
                sys.modules.setdefault("challenge", sys.modules[__name__])
                sys.path.append(str(Path(__file__).resolve().parent))
                import helper_targets
                expected = helper_targets.config_dict(helper_targets.read_helpers(args.helpers))
                if config != expected:
                    raise ChallengeError("comparator config differs from generated helper output")
            print("OK: comparator.json has 5 main + 41 generated helper targets")
    except ChallengeError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.dont_write_bytecode = True
    raise SystemExit(main())
