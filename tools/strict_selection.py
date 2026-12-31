"""Strict Phase 6 selection from the core closure and all-original Lean graph."""
from __future__ import annotations

import bisect
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import re
from typing import Iterable

import challenge as c

EXPECTED_REAL_CORE = 561
EXPECTED_REAL_ABSENT = 32
CATEGORY_TOPLEVEL = {
    "GaussianFoundations.Statement.Numbers",
    "GaussianFoundations.Statement.IsBundle",
    "GaussianFoundations.Statement.IsSubbundle",
    "GaussianFoundations.Statement.IsConstant",
    "GaussianFoundations.Statement.Rules",
    "GaussianFoundations.Statement.twist",
    "GaussianFoundations.Statement.Twists",
    "GaussianFoundations.Statement.height",
    "GaussianFoundations.Statement.distance",
    "GaussianFoundations.Statement.Twists.distance",
}
CODE_DECLARATIONS = {
    "GaussianFoundations.Primes.Independent": (17, 17),
    "GaussianFoundations.Primes.Weil": (41, 43),
    "GaussianFoundations.Primes.WeilInequality": (44, 46),
}
CATEGORY_FILE = "GaussianModel/Foundations/Statement/Category.lean"
CATEGORY_SHA = "e419355e219db302b32ae2e23113fe006f2c797281437c038241a20e9c7d4778"
CODE_FILE = "GaussianModel/Foundations/Defs/Code.lean"
CODE_SHA = "5f142bd3538d7686b1431b26a4babb59d6d56368652d5b08f358af26b4bc8e91"


@dataclass(frozen=True)
class CorePresence:
    name: str
    present: bool
    line: int


@dataclass(frozen=True)
class GraphEntry:
    line: int
    dependencies: tuple[str, ...]


@dataclass
class StrictData:
    graph: dict[str, GraphEntry]
    core: dict[str, CorePresence]
    category_presence: dict[str, bool]


def _sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def read_core_closure(path: Path) -> dict[str, str]:
    result: dict[str, str] = {}
    try:
        text = path.read_text(encoding="utf-8")
    except OSError as exc:
        raise c.ChallengeError(f"cannot read core closure {path}: {exc}") from exc
    for line_number, line in enumerate(text.splitlines(), 1):
        fields = line.split("\t")
        if len(fields) != 2 or not all(fields):
            raise c.ChallengeError(f"malformed core closure line {line_number}")
        module, name = fields
        if name in result:
            raise c.ChallengeError(f"duplicate core closure name {name}")
        result[name] = module
    if not result:
        raise c.ChallengeError("empty core closure")
    return result


def read_original_graph(path: Path) -> StrictData:
    graph: dict[str, GraphEntry] = {}
    core: dict[str, CorePresence] = {}
    categories: dict[str, bool] = {}
    try:
        text = path.read_text(encoding="utf-8")
    except OSError as exc:
        raise c.ChallengeError(f"cannot read original graph {path}: {exc}") from exc
    for line_number, line in enumerate(text.splitlines(), 1):
        fields = line.split("\t")
        try:
            if fields[0] == "G" and len(fields) == 4:
                name = fields[1]
                if name in graph:
                    raise c.ChallengeError(f"duplicate original graph declaration {name}")
                line_value = int(fields[2])
                if line_value < 0:
                    raise ValueError("negative line")
                dependencies = tuple(sorted(set(fields[3].split()))) if fields[3] else ()
                graph[name] = GraphEntry(line_value, dependencies)
            elif fields[0] == "P" and len(fields) == 4:
                name = fields[1]
                if name in core or fields[2] not in {"0", "1"}:
                    raise c.ChallengeError(f"duplicate/invalid original presence {name}")
                core[name] = CorePresence(name, fields[2] == "1", int(fields[3]))
            elif fields[0] == "C" and len(fields) == 3 and fields[1] in c.SUPPLEMENT_DECLARATIONS:
                if fields[1] in categories or fields[2] not in {"0", "1"}:
                    raise c.ChallengeError(f"duplicate/invalid category presence {fields[1]}")
                categories[fields[1]] = fields[2] == "1"
            else:
                raise c.ChallengeError(f"malformed original graph record at line {line_number}")
        except c.ChallengeError:
            raise
        except ValueError as exc:
            raise c.ChallengeError(f"invalid original graph number at line {line_number}") from exc
    if not graph or not core:
        raise c.ChallengeError("original graph/core presence output is incomplete")
    if set(categories) != set(c.SUPPLEMENT_DECLARATIONS):
        raise c.ChallengeError("original graph lacks complete five-category presence records")
    return StrictData(graph, core, categories)


def _slice(lines: list[bytes], start: int, end: int) -> bytes:
    return b"".join(lines[start - 1:end])


def _source(core_root: Path, relative: str, expected_sha: str, expected_lines: int) -> tuple[bytes, list[bytes]]:
    data = (core_root / relative).read_bytes()
    if _sha(data) != expected_sha:
        raise c.ChallengeError(f"supplement source hash mismatch: {relative}: {_sha(data)}")
    lines = data.splitlines(keepends=True)
    if len(lines) != expected_lines:
        raise c.ChallengeError(f"supplement source line mismatch: {relative}: {len(lines)}")
    return data, lines


def build_strict_supplement(core_root: Path, data: StrictData, instance_control: bytes = b"") -> c.CategoriesSupplement:
    """Build exact Category/Code/Categories slices after original blocks."""
    category_present = {name: data.core[name].present for name in CATEGORY_TOPLEVEL if name in data.core}
    if set(category_present) != set(CATEGORY_TOPLEVEL):
        raise c.ChallengeError(f"missing Statement/Category presence: {category_present}")
    if any(category_present.values()):
        raise c.ChallengeError(f"Statement/Category mixed presence needs finer slices: {category_present}")
    category_data, category_lines = _source(core_root, CATEGORY_FILE, CATEGORY_SHA, 60)
    category_slice = _slice(category_lines, 3, 60)
    category_raw = b"section\n" + instance_control + b"set_option autoImplicit false\n" + category_slice + b"\nend\nend\n\n"

    code_data, code_lines = _source(core_root, CODE_FILE, CODE_SHA, 51)
    code_presence = {name: data.core[name].present for name in CODE_DECLARATIONS if name in data.core}
    if set(code_presence) != set(CODE_DECLARATIONS):
        raise c.ChallengeError(f"missing Code declaration presence: {code_presence}")
    code_parts = []
    for name, (start, end) in CODE_DECLARATIONS.items():
        if not code_presence[name]:
            code_parts.append(_slice(code_lines, start, end))
    code_raw = b""
    if code_parts:
        code_raw = (
            b"section\n" + instance_control + b"set_option autoImplicit false\n" + _slice(code_lines, 4, 7) + b"\n\n" +
            b"\n".join(code_parts) + b"\nend GaussianFoundations\nend\nend\n\n"
        )

    categories = c.build_categories_supplement(
        core_root / c.CATEGORIES_SOURCE_PATH, data.category_presence,
    )
    categories_raw = b"section\n" + instance_control + b"set_option autoImplicit false\n" + categories.raw + b"end\n\n"
    raw = category_raw + code_raw + categories_raw
    manifest = {
        "placement": "after all selected original blocks and before Core stubs",
        "instance_control": {"sha256": _sha(instance_control), "copied_from_original": bool(instance_control)},
        "files": {
            CATEGORY_FILE: {
                "sha256": CATEGORY_SHA, "lines": "3-60", "slice_sha256": _sha(category_slice),
                "presence": category_present,
            },
            CODE_FILE: {
                "sha256": CODE_SHA,
                "context_lines": "4-7", "namespace_end_line": 51,
                "declarations": {
                    name: {"present": code_presence[name], "lines": f"{span[0]}-{span[1]}"}
                    for name, span in CODE_DECLARATIONS.items()
                },
            },
            c.CATEGORIES_SOURCE_PATH: categories.manifest,
        },
        "raw_sha256": _sha(raw),
        "source_repository": "ghgit/gln-gaussian-core",
        "base_commit": c.CORE_BASE_COMMIT,
    }
    return c.CategoriesSupplement(raw, manifest)


class StrictSelector:
    def __init__(self, source: c.ChallengeSource, data: StrictData):
        self.source = source
        self.data = data
        self.starts = [block.line_start for block in source.blocks]
        self.reasons: dict[str, list] = {"dep": [], "attr": [], "open": [], "namespace": []}

    def block_for_line(self, line: int) -> int | None:
        if line <= 0:
            return None
        index = bisect.bisect_right(self.starts, line) - 1
        if index >= 0 and line <= self.source.blocks[index].line_end:
            return index
        return None

    def owner_line(self, name: str) -> int:
        candidate = name
        while candidate:
            entry = self.data.graph.get(candidate)
            if entry and entry.line:
                return entry.line
            candidate = candidate.rpartition(".")[0]
        return 0

    def block_for_name(self, name: str, required: bool = True) -> int | None:
        line = self.owner_line(name)
        block = self.block_for_line(line)
        if required and block is None:
            raise c.ChallengeError(f"no original block for {name}, ranged owner line {line}")
        return block

    def resolve(self, token: str) -> list[str]:
        if token in self.data.graph:
            return [token]
        suffix = token.rpartition(".")[2]
        return [name for name in self.data.graph if name.rpartition(".")[2] == suffix and name.endswith("." + token)]

    def namespace_provider(self, before: int, namespace: str, have: set[int]) -> int | None:
        candidates = []
        pattern = re.compile(r"^namespace (\S+\.)?" + re.escape(namespace) + r"(\.|\s|$)", re.M)
        for block in self.source.blocks[:before]:
            if pattern.search(block.raw.decode("utf-8")):
                candidates.append(block.ordinal)
        if not candidates or any(ordinal in have for ordinal in candidates):
            return None
        return min(candidates, key=lambda ordinal: self.source.blocks[ordinal].line_end - self.source.blocks[ordinal].line_start)

    def select(self, enforce_real_count: bool = False) -> tuple[list[c.Block], dict]:
        core_names = set(self.data.core)
        if not core_names:
            raise c.ChallengeError("no core presence records")
        have: set[int] = set()
        for presence in self.data.core.values():
            if presence.present:
                line = presence.line or self.owner_line(presence.name)
                ordinal = self.block_for_line(line)
                if ordinal is None:
                    raise c.ChallengeError(f"present core declaration outside original blocks: {presence.name}, line {line}")
                have.add(ordinal)
        if not have:
            raise c.ChallengeError("core presence selected no original blocks")

        declarations: dict[int, list[str]] = {}
        for name in self.data.graph:
            ordinal = self.block_for_name(name, required=False)
            if ordinal is not None:
                declarations.setdefault(ordinal, []).append(name)
        todo = list(sorted(have))
        unresolved_attributes = []
        while todo:
            ordinal = todo.pop()
            block = self.source.blocks[ordinal]
            text = block.raw.decode("utf-8")
            needed: list[tuple[str, str]] = []
            for name in declarations.get(ordinal, []):
                needed.extend((dep, "dep") for dep in self.data.graph[name].dependencies)
            for names in re.findall(r"^attribute \[-instance\] (.+)$", text, re.M):
                for token in names.split():
                    resolved = self.resolve(token)
                    if not resolved:
                        unresolved_attributes.append((ordinal, token))
                    needed.extend((name, "attr") for name in resolved)
            for match in re.finditer(r"^open (?!scoped)(.*)$", text, re.M):
                for namespace in re.sub(r"\(.*?\)", "", match.group(1)).split():
                    provider = self.namespace_provider(ordinal, namespace, have)
                    if provider is not None and provider not in have:
                        have.add(provider)
                        todo.append(provider)
                        self.reasons["namespace"].append((provider, namespace))
            for gap in c.selected_interstitials(self.source, [self.source.blocks[i] for i in have]):
                match = re.search(r"\((.*?)\)", gap.raw.decode("utf-8"), re.S)
                if match:
                    for token in match.group(1).split():
                        for name in self.resolve("IsDedekindDomain.HeightOneSpectrum." + token):
                            needed.append((name, "open"))
            for name, reason in needed:
                provider = self.block_for_name(name)
                if provider not in have:
                    have.add(provider)
                    todo.append(provider)
                    self.reasons[reason].append((provider, name))
        if unresolved_attributes:
            raise c.ChallengeError(f"unresolved attribute dependencies: {unresolved_attributes}")
        selected = [block for block in self.source.blocks if block.ordinal in have]
        original_lines = sum(block.line_end - block.line_start + 1 for block in selected)
        manifest = {
            "selected_ordinals": sorted(have),
            "selected_original_lines": original_lines,
            "reasons": self.reasons,
            "core_constants": len(self.data.core),
            "core_present": sum(item.present for item in self.data.core.values()),
            "core_absent": sum(not item.present for item in self.data.core.values()),
        }
        return selected, manifest


def generate_strict(
    original: bytes, core_closure_path: Path, original_graph_path: Path,
    core_root: Path, enforce_real_count: bool = True,
) -> tuple[bytes, dict, list[c.Block]]:
    c.require_pinned_original(original)
    source = c.split_challenge(original)
    closure = read_core_closure(core_closure_path)
    data = read_original_graph(original_graph_path)
    if set(data.core) != set(closure):
        raise c.ChallengeError("core closure and original presence names differ")
    if enforce_real_count and (
        len(data.core) != EXPECTED_REAL_CORE or
        sum(not item.present for item in data.core.values()) != EXPECTED_REAL_ABSENT
    ):
        raise c.ChallengeError("strict pinned input must have 561 core constants and 32 absent")
    selected, selection_manifest = StrictSelector(source, data).select(enforce_real_count)
    original_lines = original.splitlines(keepends=True)
    instance_control = b"".join(original_lines[10772:10776])
    if len(instance_control.splitlines()) != 4 or any(
        not line.startswith(b"attribute [-instance] ") for line in instance_control.splitlines()
    ):
        raise c.ChallengeError("original instance-control slice 10773-10776 is not four attribute lines")
    supplement = build_strict_supplement(core_root, data, instance_control)
    supplement.manifest["instance_control"] = {
        "original_sha256": c.EXPECTED_ORIGINAL_SHA256,
        "original_lines": "10773-10776",
        "slice_sha256": _sha(instance_control),
        "source_block_ordinal": next(
            block.ordinal for block in source.blocks if block.line_start <= 10773 <= block.line_end
        ),
        "line_count": 4,
    }
    output = c.generated_bytes(source, selected, supplement.raw)
    helpers = sum(1 for item in data.core.values() if item.present and item.line == 0)
    manifest = {
        **selection_manifest,
        "original_sha256": c.EXPECTED_ORIGINAL_SHA256,
        "original_blocks": len(source.blocks),
        "original_anonymous": sum(block.anonymous for block in source.blocks),
        "interstitials": len(source.interstitials),
        "emitted_interstitials": [gap.before_ordinal for gap in c.selected_interstitials(source, selected)],
        "range_less_core_helpers": helpers,
        "generated_lines": len(output.splitlines()),
        "generated_sha256": _sha(output),
        "supplement": supplement.manifest,
    }
    return output, manifest, selected
