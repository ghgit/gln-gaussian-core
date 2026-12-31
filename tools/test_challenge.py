#!/usr/bin/env python3
"""Local tests for Phase 6 splitting, Lean-range selection, and configuration."""
from __future__ import annotations

import importlib.util
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
import importlib

TOOLS = Path(__file__).resolve().parent
ROOT = TOOLS.parent
SPEC = importlib.util.spec_from_file_location("phase6_challenge", TOOLS / "challenge.py")
challenge = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = challenge
assert SPEC.loader is not None
SPEC.loader.exec_module(challenge)
sys.modules["challenge"] = challenge
sys.path.append(str(TOOLS))
strict = importlib.import_module("strict_selection")
helper_targets = importlib.import_module("helper_targets")


def optional_file(environment_name: str) -> Path | None:
    value = os.environ.get(environment_name)
    path = Path(value) if value else None
    return path if path and path.is_file() else None


OPTIONAL_ORIGINAL = optional_file("PHASE6_TEST_ORIGINAL")
OPTIONAL_CLOSURE = optional_file("PHASE6_TEST_CORE_CLOSURE")
OPTIONAL_GRAPH = optional_file("PHASE6_TEST_ORIGINAL_GRAPH")
OPTIONAL_HELPERS = optional_file("PHASE6_TEST_HELPERS")
REAL_INPUTS_READY = all((OPTIONAL_ORIGINAL, OPTIONAL_CLOSURE, OPTIONAL_GRAPH))

PREAMBLE = b"""import Mathlib
set_option maxHeartbeats 0
set_option linter.all false
section
syntax "new_file" : command
elab "new_file" : command => pure ()
end
"""


def make_block(marker: str | None = None, body: bytes = b"def demo : Nat := 1\n") -> bytes:
    marker_line = "new_file" + (f" {marker}" if marker is not None else "")
    return (
        "section\n"
        "set_option maxHeartbeats 0\n"
        "namespace Demo\n"
        f"{marker_line}\n"
    ).encode() + body + b"noncomputable section Inner\ndef nested : Nat := 2\nend Inner\nend Demo\nend\n"


def make_source(*markers: str | None) -> challenge.ChallengeSource:
    return challenge.split_challenge(PREAMBLE + b"".join(make_block(marker) for marker in markers))


class SplitterTests(unittest.TestCase):
    def test_preamble_and_anonymous_blocks_are_exact(self) -> None:
        first = make_block()
        second = make_block(body=b"namespace Nested\ndef demo : Nat := 3\nend Nested\n")
        parsed = challenge.split_challenge(PREAMBLE + first + second)
        self.assertEqual(parsed.preamble, PREAMBLE)
        self.assertEqual([block.raw for block in parsed.blocks], [first, second])
        self.assertEqual([block.ordinal for block in parsed.blocks], [0, 1])
        self.assertTrue(all(block.anonymous for block in parsed.blocks))
        self.assertIn(b"noncomputable section Inner", parsed.blocks[0].raw)
        self.assertEqual(parsed.blocks[0].line_start, len(PREAMBLE.splitlines()) + 1)
        self.assertEqual(parsed.blocks[1].byte_start, len(PREAMBLE) + len(first))

    def test_named_markers_are_labels_not_module_identity(self) -> None:
        parsed = make_source("same", "same")
        self.assertEqual([block.marker for block in parsed.blocks], ["same", "same"])
        self.assertEqual([block.ordinal for block in parsed.blocks], [0, 1])

    def test_malformed_and_unclosed_inputs_fail(self) -> None:
        valid = PREAMBLE + make_block()
        cases = {
            "empty": b"",
            "no_blocks": PREAMBLE,
            "trailing": valid + b"theorem bad : True := trivial\n",
            "unmarked_after_blocks": valid + b"section\ndef bad : Nat := 1\nend\n",
            "double_marker": valid.replace(b"new_file\n", b"new_file\nnew_file other\n", 1),
            "unclosed_section": valid.rsplit(b"end\n", 1)[0],
            "unclosed_comment": valid + b"/- unclosed",
            "unclosed_string": PREAMBLE + make_block(body=b'def bad := "unterminated\n'),
        }
        for label, raw in cases.items():
            with self.subTest(label=label), self.assertRaises(challenge.ChallengeError):
                challenge.split_challenge(raw)

    def test_split_files_manifest_and_preamble_are_deterministic(self) -> None:
        raw = PREAMBLE + make_block() + make_block("named")
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            challenge.write_split(raw, root / "one", pinned=False)
            challenge.write_split(raw, root / "two", pinned=False)
            names = sorted(path.name for path in (root / "one").iterdir())
            self.assertEqual(names, sorted(path.name for path in (root / "two").iterdir()))
            self.assertIn("preamble.lean", names)
            for name in names:
                self.assertEqual((root / "one" / name).read_bytes(), (root / "two" / name).read_bytes())
            self.assertEqual((root / "one" / "preamble.lean").read_bytes(), PREAMBLE)
            manifest = json.loads((root / "one" / "manifest.json").read_text())
            self.assertEqual([entry["ordinal"] for entry in manifest["blocks"]], [0, 1])
            self.assertEqual([entry["anonymous"] for entry in manifest["blocks"]], [True, False])

    def test_pinned_line_count_and_sha_are_enforced(self) -> None:
        with self.assertRaisesRegex(challenge.ChallengeError, "37779"):
            challenge.require_pinned_original(PREAMBLE + make_block())
        with self.assertRaisesRegex(challenge.ChallengeError, "SHA256 mismatch"):
            challenge.require_pinned_original(b"\n" * challenge.EXPECTED_ORIGINAL_LINES)


class GenerationTests(unittest.TestCase):
    def setUp(self) -> None:
        raw = PREAMBLE + make_block(body=b"def demoA : Nat := 1\n") + \
            make_block(body=b"def demoB : Nat := 2\n") + \
            make_block("named", body=b"def demoC : Nat := 3\n")
        self.source = challenge.split_challenge(raw)
        self.a, self.b, self.c = self.source.blocks

    def test_interstitial_open_is_emitted_at_boundary_before_next_selected_block(self) -> None:
        a = make_block(body=b"def demoA : Nat := 1\n")
        b = make_block(body=b"def demoB : Nat := 2\n")
        c = make_block(body=b"def demoC : Nat := 3\n")
        scoped_open = b"open IsDedekindDomain.HeightOneSpectrum (point)\n"
        parsed = challenge.split_challenge(PREAMBLE + a + b"\n" + b + scoped_open + c)
        selected = [parsed.blocks[0], parsed.blocks[2]]
        emitted = challenge.selected_interstitials(parsed, selected)
        self.assertEqual([gap.before_ordinal for gap in emitted], [2])
        output = challenge.generated_bytes(parsed, selected)
        self.assertLess(output.index(a), output.index(scoped_open))
        self.assertLess(output.index(scoped_open), output.index(c))
        self.assertNotIn(b, output)
        self.assertNotIn(scoped_open, parsed.preamble)

    def test_generation_preserves_preamble_once_and_selected_bytes(self) -> None:
        selected = [self.a, self.c]
        first = challenge.generated_bytes(self.source, selected)
        second = challenge.generated_bytes(self.source, selected)
        self.assertEqual(first, second)
        self.assertTrue(first.startswith(PREAMBLE))
        self.assertEqual(first.count(b"import Mathlib"), 1)
        self.assertIn(self.a.raw, first)
        self.assertIn(self.c.raw, first)
        self.assertNotIn(self.b.raw, first)
        self.assertTrue(first.endswith(challenge.STUBS))
        self.assertEqual(first.count(b" := sorry"), 5)


class CategoriesSupplementTests(unittest.TestCase):
    def setUp(self) -> None:
        self.path = ROOT / challenge.CATEGORIES_SOURCE_PATH
        self.absent = {name: False for name in challenge.SUPPLEMENT_DECLARATIONS}

    def test_exact_source_slices_and_manifest_for_absent_declarations(self) -> None:
        supplement = challenge.build_categories_supplement(self.path, self.absent)
        source = self.path.read_bytes().splitlines(keepends=True)
        for name, (start, end) in challenge.SUPPLEMENT_DECLARATIONS.items():
            self.assertIn(b"".join(source[start - 1:end]), supplement.raw)
            entry = supplement.manifest["declarations"][name]
            self.assertTrue(entry["included"])
            self.assertEqual(entry["source_lines"], f"{start}-{end}")
        self.assertNotIn(b"import GaussianModel", supplement.raw)
        self.assertEqual(supplement.manifest["base_commit"], challenge.CORE_BASE_COMMIT)
        self.assertEqual(supplement.manifest["source_sha256"], challenge.CATEGORIES_SOURCE_SHA256)

    def test_present_original_declarations_are_not_duplicated(self) -> None:
        presence = {name: True for name in challenge.SUPPLEMENT_DECLARATIONS}
        presence[challenge.CATEGORIES_NAME] = False
        supplement = challenge.build_categories_supplement(self.path, presence)
        self.assertNotIn(b"structure IsCode", supplement.raw)
        source = self.path.read_bytes().splitlines(keepends=True)
        categories = b"".join(source[27:32])
        self.assertIn(categories, supplement.raw)
        parsed = make_source(None)
        output = challenge.generated_bytes(parsed, [parsed.blocks[0]], supplement.raw)
        self.assertLess(output.index(parsed.blocks[0].raw), output.index(categories))

    def test_existing_categories_or_wrong_source_hash_fails(self) -> None:
        present = dict(self.absent, **{challenge.CATEGORIES_NAME: True})
        with self.assertRaisesRegex(challenge.ChallengeError, "would duplicate"):
            challenge.build_categories_supplement(self.path, present)
        with tempfile.TemporaryDirectory() as temporary:
            wrong = Path(temporary) / "Defs.lean"
            wrong.write_bytes(b"wrong source\n")
            with self.assertRaisesRegex(challenge.ChallengeError, "SHA256 mismatch"):
                challenge.build_categories_supplement(wrong, self.absent)


class StrictSelectionTests(unittest.TestCase):
    def test_semantic_attribute_and_namespace_dependencies_close_recursively(self) -> None:
        provider = make_block(body=b"def Provided : Nat := 1\n").replace(
            b"namespace Demo", b"namespace PadicHodge"
        ).replace(b"end Demo", b"end PadicHodge")
        attribute = make_block(body=b"attribute [-instance] Provided\ndef User : Nat := 2\n")
        opener = make_block(body=b"open PadicHodge\ndef OpenUser : Nat := 3\n")
        semantic = make_block(body=b"def Semantic : Nat := 4\n")
        parsed = challenge.split_challenge(PREAMBLE + provider + attribute + opener + semantic)
        lines = [block.line_start + 4 for block in parsed.blocks]
        graph = {
            "Provided": strict.GraphEntry(lines[0], ()),
            "User": strict.GraphEntry(lines[1], ("Semantic",)),
            "OpenUser": strict.GraphEntry(lines[2], ()),
            "Semantic": strict.GraphEntry(lines[3], ()),
        }
        core = {
            "User": strict.CorePresence("User", True, lines[1]),
            "OpenUser": strict.CorePresence("OpenUser", True, lines[2]),
        }
        data = strict.StrictData(graph, core, {name: False for name in challenge.SUPPLEMENT_DECLARATIONS})
        selected, manifest = strict.StrictSelector(parsed, data).select()
        self.assertEqual([block.ordinal for block in selected], [0, 1, 2, 3])
        self.assertTrue(manifest["reasons"]["dep"])
        self.assertTrue(manifest["reasons"]["namespace"])

    def test_attribute_dependency_adds_provider(self) -> None:
        provider = make_block(body=b"def Provided : Nat := 1\n")
        user = make_block(body=b"attribute [-instance] Provided\ndef User : Nat := 2\n")
        parsed = challenge.split_challenge(PREAMBLE + provider + user)
        provided_line = parsed.blocks[0].line_start + 4
        user_line = parsed.blocks[1].line_start + 4
        data = strict.StrictData(
            {"Provided": strict.GraphEntry(provided_line, ()), "User": strict.GraphEntry(user_line, ())},
            {"User": strict.CorePresence("User", True, user_line)},
            {name: False for name in challenge.SUPPLEMENT_DECLARATIONS},
        )
        selected, manifest = strict.StrictSelector(parsed, data).select()
        self.assertEqual([block.ordinal for block in selected], [0, 1])
        self.assertEqual(manifest["reasons"]["attr"], [(0, "Provided")])

    def test_every_name_on_an_attribute_line_adds_its_provider(self) -> None:
        first = make_block(body=b"def FirstName : Nat := 1\n")
        second = make_block(body=b"def SecondName : Nat := 1\n")
        user = make_block(body=b"attribute [-instance] FirstName SecondName\ndef User : Nat := 2\n")
        parsed = challenge.split_challenge(PREAMBLE + first + second + user)
        lines = [block.line_start + 4 for block in parsed.blocks]
        data = strict.StrictData(
            {name: strict.GraphEntry(line, ()) for name, line in zip(("FirstName", "SecondName", "User"), lines)},
            {"User": strict.CorePresence("User", True, lines[2])},
            {name: False for name in challenge.SUPPLEMENT_DECLARATIONS},
        )
        selected, manifest = strict.StrictSelector(parsed, data).select()
        self.assertEqual([block.ordinal for block in selected], [0, 1, 2])
        self.assertEqual(manifest["reasons"]["attr"], [(0, "FirstName"), (1, "SecondName")])

    def test_existing_namespace_provider_prevents_duplicate_block(self) -> None:
        first = make_block().replace(b"namespace Demo", b"namespace PadicHodge").replace(b"end Demo", b"end PadicHodge")
        second = make_block().replace(b"namespace Demo", b"namespace Other.PadicHodge").replace(b"end Demo", b"end Other.PadicHodge")
        user = make_block(body=b"open PadicHodge\ndef User : Nat := 1\n")
        parsed = challenge.split_challenge(PREAMBLE + first + second + user)
        data = strict.StrictData({"User": strict.GraphEntry(parsed.blocks[2].line_start + 4, ())}, {}, {})
        selector = strict.StrictSelector(parsed, data)
        self.assertIsNone(selector.namespace_provider(2, "PadicHodge", {1}))

    @unittest.skipUnless(REAL_INPUTS_READY, "set the optional PHASE6_TEST_* input paths")
    def test_strict_generation_and_instance_control(self) -> None:
        original = OPTIONAL_ORIGINAL.read_bytes()
        output, manifest, selected = strict.generate_strict(
            original, OPTIONAL_CLOSURE, OPTIONAL_GRAPH, ROOT,
        )
        self.assertEqual(len(selected), 104)
        self.assertEqual(manifest["selected_original_lines"], 6519)
        self.assertEqual(manifest["generated_lines"], 6798)
        self.assertEqual(manifest["generated_sha256"], "e373cc2b6ef1afb75e8aa8bc21aba1d2cb3b1de0d60419537c4430fdafbdaf0e")
        control = b"".join(original.splitlines(keepends=True)[10772:10776])
        graph_data = strict.read_original_graph(OPTIONAL_GRAPH)
        supplement = strict.build_strict_supplement(ROOT, graph_data, control)
        self.assertEqual(supplement.raw.count(control), 3)
        self.assertEqual(
            manifest["supplement"]["instance_control"]["slice_sha256"],
            "24a882be7a909821e7638d5121596841cf572f5cde8c07c6255c765e62068824",
        )
        for snippet in (
            b"def Primes.Weil ", b"def Primes.WeilInequality", b"structure IsCode",
            b"def IsLipschitz", b"def IsFaithful", b"def CategoriesGiveWeil",
        ):
            self.assertIn(snippet, output)

    def test_stdout_prose_is_not_accepted_as_graph_tsv(self) -> None:
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / "graph.tsv"
            path.write_text("Phase 6 original graph: 1 declarations\n", encoding="utf-8")
            with self.assertRaisesRegex(challenge.ChallengeError, "malformed original graph record"):
                strict.read_original_graph(path)

    def test_three_file_supplement_uses_exact_source_slices(self) -> None:
        core = {name: strict.CorePresence(name, False, 0) for name in strict.CATEGORY_TOPLEVEL}
        core.update({name: strict.CorePresence(name, False, 0) for name in strict.CODE_DECLARATIONS})
        data = strict.StrictData(
            {"Unused": strict.GraphEntry(1, ())}, core,
            {name: False for name in challenge.SUPPLEMENT_DECLARATIONS},
        )
        supplement = strict.build_strict_supplement(ROOT, data)
        category = (ROOT / strict.CATEGORY_FILE).read_bytes().splitlines(keepends=True)
        self.assertIn(b"".join(category[2:60]), supplement.raw)
        self.assertIn(b"def Primes.Independent", supplement.raw)
        self.assertIn(b"def Primes.WeilInequality", supplement.raw)
        self.assertIn(b"def CategoriesGiveWeil", supplement.raw)
        self.assertNotIn(b"import GaussianModel", supplement.raw)
        self.assertEqual(set(supplement.manifest["files"]), {
            strict.CATEGORY_FILE, strict.CODE_FILE, challenge.CATEGORIES_SOURCE_PATH,
        })

    @unittest.skipUnless(REAL_INPUTS_READY, "set the optional PHASE6_TEST_* input paths")
    def test_original_source_and_dependency_counts(self) -> None:
        original = OPTIONAL_ORIGINAL.read_bytes()
        challenge.require_pinned_original(original)
        parsed = challenge.split_challenge(original)
        self.assertEqual(len(parsed.blocks), 643)
        self.assertEqual(sum(block.anonymous for block in parsed.blocks), 641)
        self.assertEqual(len(parsed.interstitials), 1)
        self.assertIn(b"open IsDedekindDomain.HeightOneSpectrum", parsed.interstitials[0].raw)
        closure = strict.read_core_closure(OPTIONAL_CLOSURE)
        graph = strict.read_original_graph(OPTIONAL_GRAPH)
        self.assertEqual(len(closure), 561)
        self.assertEqual(len(graph.core), 561)
        self.assertEqual(sum(item.present for item in graph.core.values()), 529)
        self.assertEqual(sum(not item.present for item in graph.core.values()), 32)


@unittest.skipUnless(OPTIONAL_HELPERS is not None, "set PHASE6_TEST_HELPERS for generated-helper regression")
class HelperTargetConfigTests(unittest.TestCase):
    def test_generated_helpers_produce_46_target_config(self) -> None:
        helpers = helper_targets.read_helpers(OPTIONAL_HELPERS)
        self.assertEqual(len(helpers), 41)
        self.assertEqual(sum(helper["sorry"] for helper in helpers), 39)
        config = helper_targets.config_dict(helpers)
        self.assertEqual(len(config["theorem_names"]), 46)
        self.assertEqual(config["theorem_names"][:5], challenge.THEOREM_NAMES)
        self.assertEqual(config["theorem_names"][5:], sorted(config["theorem_names"][5:]))

    def test_maintained_helper_records_round_trip(self) -> None:
        expected = helper_targets.read_helpers(OPTIONAL_HELPERS)
        text = "".join(
            f"HELPER\t{helper['name']}\t{helper['module']}\t{str(helper['sorry']).lower()}\n"
            for helper in expected
        )
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / "helpers.tsv"
            path.write_text(text, encoding="utf-8")
            self.assertEqual(helper_targets.read_helpers(path), expected)

    def test_duplicate_and_definition_records_are_rejected(self) -> None:
        records = OPTIONAL_HELPERS.read_text(encoding="utf-8")
        first = records.splitlines()[0]
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / "helpers.tsv"
            path.write_text(records + first + "\n", encoding="utf-8")
            with self.assertRaisesRegex(challenge.ChallengeError, "duplicate helper"):
                helper_targets.read_helpers(path)
            path.write_text("DEFINITION\tBad.Definition\tsame statement: false\tModule\n", encoding="utf-8")
            with self.assertRaisesRegex(challenge.ChallengeError, "non-helper comparison"):
                helper_targets.read_helpers(path)


class ConfigTests(unittest.TestCase):
    def test_committed_config_matches_contract(self) -> None:
        config = challenge.validate_config(ROOT / "comparator.json")
        self.assertEqual(config["theorem_names"][:5], challenge.THEOREM_NAMES)
        self.assertEqual(len(config["theorem_names"]), 46)
        self.assertIs(config["enable_nanoda"], True)

    def test_wrong_configs_fail(self) -> None:
        valid = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
        cases = []
        wrong_selection = dict(valid, theorem_names=["Core.riemann"])
        cases.append(wrong_selection)
        cases.append(dict(valid, permitted_axioms=valid["permitted_axioms"] + ["Phase6Disallowed"]))
        cases.append(dict(valid, enable_nanoda=False))
        cases.append(dict(valid, solution_module="SolutionRiemann"))
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / "comparator.json"
            for config in cases:
                path.write_text(json.dumps(config), encoding="utf-8")
                with self.assertRaises(challenge.ChallengeError):
                    challenge.validate_config(path)

    def test_active_lean_producers_emit_tsv_and_include_constructors(self) -> None:
        closure = (TOOLS / "CoreClosure.lean").read_text(encoding="utf-8")
        graph = (TOOLS / "OriginalGraph.lean").read_text(encoding="utf-8")
        helpers = (TOOLS / "HelperTargets.lean").read_text(encoding="utf-8")
        self.assertIn(".inductInfo", closure)
        self.assertIn(".inductInfo", graph)
        self.assertIn('graphRecords := s!"G\\t', graph)
        self.assertIn("IO.println record", graph)
        invocation = "lake env lean --run tools/HelperTargets.lean Core.riemann Core.points Core.scalars Core.presentations Core.categories"
        for public_file in (ROOT / "docs/phase6_heavy_runner.md",):
            text = public_file.read_text(encoding="utf-8")
            self.assertIn(invocation, text)
            self.assertNotIn("HelperTargets.lean --", text)
        self.assertIn('IO.println s!"P\\t', graph)
        self.assertIn('IO.println s!"C\\t', graph)
        self.assertNotIn("IO.eprintln", graph)
        self.assertNotIn("IO.eprintln", helpers)
        self.assertIn('s!"HELPER\\t', helpers)
        self.assertIn('s!"DEFINITION\\t', helpers)
        self.assertNotIn("unless info.isTheorem", graph)
        self.assertIn("unless info.isTheorem", closure)



if __name__ == "__main__":
    unittest.main(verbosity=2)
