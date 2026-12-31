"""Parse generated comparator helper records and build the 46-target config."""
from __future__ import annotations

import json
from pathlib import Path
import challenge as c

EXPECTED_HELPERS = 41
EXPECTED_SORRY = 39
EXPECTED_INTERNAL = 2


def read_helpers(path: Path) -> list[dict]:
    helpers: dict[str, dict] = {}
    for line_number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        fields = line.split("\t")
        if fields[0] in {"DEFINITION", "MAIN", "ERROR"}:
            raise c.ChallengeError(f"non-helper comparison record at line {line_number}: {line}")
        if fields[0] == "HELPER" and len(fields) == 4 and fields[3] in {"true", "false"}:
            name, module, sorry = fields[1], fields[2], fields[3] == "true"
        else:
            raise c.ChallengeError(f"malformed helper record at line {line_number}")
        if not name or name.startswith("Core.") or not module:
            raise c.ChallengeError(f"invalid helper name/module at line {line_number}")
        if name in helpers:
            raise c.ChallengeError(f"duplicate helper target {name}")
        helpers[name] = {"name": name, "module": module, "sorry": sorry}
    result = [helpers[name] for name in sorted(helpers)]
    validate_current_helpers(result)
    return result


def validate_current_helpers(helpers: list[dict]) -> None:
    if len(helpers) != EXPECTED_HELPERS:
        raise c.ChallengeError(f"expected {EXPECTED_HELPERS} generated helpers, got {len(helpers)}")
    sorry = sum(helper["sorry"] for helper in helpers)
    if sorry != EXPECTED_SORRY or len(helpers) - sorry != EXPECTED_INTERNAL:
        raise c.ChallengeError("expected 39 original-sorry helpers and two internal proof mismatches")
    names = [helper["name"] for helper in helpers]
    if names != sorted(names) or len(set(names)) != len(names):
        raise c.ChallengeError("helper targets are not sorted and unique")


def config_dict(helpers: list[dict]) -> dict:
    validate_current_helpers(helpers)
    return {
        "challenge_module": "ChallengeCore",
        "solution_module": "CoreSolution",
        "theorem_names": list(c.THEOREM_NAMES) + [helper["name"] for helper in helpers],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }


def write_config(helpers: list[dict], output: Path) -> dict:
    config = config_dict(helpers)
    output.write_text(json.dumps(config, indent=2) + "\n", encoding="utf-8")
    return config
