# Phase 6 generation and verification

The generated `ChallengeCore.lean` is the human-auditable definition layer. The
strict selection uses 104 exact original blocks, a disclosed exact core
supplement, and five Core theorem stubs. `selection-manifest.json` records source
ranges, hashes, dependency reasons, and supplement decisions.

Inputs are the pinned original Challenge (37,779 lines, SHA256
`7192667d9446d5714487fb3907e57df3184e74b949f0810ab0477fc7f0b54e1d`), Lean
4.34.1, and the pinned comparator tools. Do not execute upstream scripts.

## Generate

Set `ORIGINAL` to the original Challenge and `ORIGINAL_PROJECT` to a Lake project
containing it as `ChallengeOriginal.lean`.

```bash
cd "$REPO"
run_dir=$(mktemp -d)

test "$(wc -l < "$ORIGINAL")" -eq 37779
test "$(sha256sum "$ORIGINAL" | cut -d' ' -f1)" = \
  7192667d9446d5714487fb3907e57df3184e74b949f0810ab0477fc7f0b54e1d

lake build CoreAudit
lake env lean tools/CoreClosure.lean > "$run_dir/core-closure.tsv"
cut -f2 "$run_dir/core-closure.tsv" > "$run_dir/core.names"

cp tools/OriginalGraph.lean "$ORIGINAL_PROJECT/OriginalGraph.lean"
(
  cd "$ORIGINAL_PROJECT"
  lake build ChallengeOriginal
  PHASE6_CORE_NAMES="$run_dir/core.names" \
    lake env lean OriginalGraph.lean > "$run_dir/original-graph.tsv"
)

python3 -I tools/challenge.py split \
  --input "$ORIGINAL" --output-dir "$run_dir/challenge-blocks"
python3 -I tools/challenge.py generate \
  --input "$ORIGINAL" \
  --core-closure "$run_dir/core-closure.tsv" \
  --original-graph "$run_dir/original-graph.tsv" \
  --core-root "$REPO" \
  --supplement-manifest selection-manifest.json \
  --output ChallengeCore.lean

lake build ChallengeCore CoreSolution
```

The core closure includes constructors but skips theorem proof bodies. The
original graph includes proof bodies because selected original blocks require
cross-block helper theorems. Both producers emit TSV records only. Selection
recursively follows declaration ranges, constructors, attributes, interstitial
opens, and namespace-providing blocks. Dotted namespace/end names adjust scope by
component count. Existing selected namespace providers are reused.

Generate twice and require byte-identical `ChallengeCore.lean` and manifest files. Current
output is 104 blocks, 6,519 original block lines, 6,798 total lines, SHA256
`e373cc2b6ef1afb75e8aa8bc21aba1d2cb3b1de0d60419537c4430fdafbdaf0e`.
Compilation, not the block count, validates the selection.

## Exact supplement

The original omits 32 declarations required by the six-statement core closure.
The supplement follows all selected original blocks and precedes the Core stubs:

- `Statement/Category.lean`: lines 3-60, SHA256
  `e419355e219db302b32ae2e23113fe006f2c797281437c038241a20e9c7d4778`.
- `Defs/Code.lean`: context 4-7, Independent line 17, Weil lines 41-43,
  WeilInequality lines 44-46, and namespace end 51; SHA256
  `5f142bd3538d7686b1431b26a4babb59d6d56368652d5b08f358af26b4bc8e91`.
- `CategoriesAndStructures/Defs.lean`: context 4-7, declaration slices 9-18,
  19-21, 22-23, 24-27, 28-32, and end 33; SHA256
  `7e70bd3e121483463f7931dfe7d327cdb270e5468d5efc1c6f8c4d7b4f2f7340`.

Each wrapper receives the exact four `attribute [-instance]` lines from original
lines 10773-10776, SHA256
`24a882be7a909821e7638d5121596841cf572f5cde8c07c6255c765e62068824`.
Their section ends are balanced so instance selection matches the core. Presence
checks prevent duplicate declarations. There are no core imports or hand-restated
types. This exact supplement is a deviation from the original extraction guide.

## Helper targets and comparator

The comparator also compares proof terms of non-target helper theorems. Thirty-
nine are sorry in the original and two internal proofs differ, so 41 generated
helpers are explicit targets in addition to the five Core theorems. This checks
their statements and permitted axioms without changing original proofs or adding
helper stubs to CoreSolution.

```bash
cd "$REPO"
lake env lean --run tools/HelperTargets.lean Core.riemann Core.points Core.scalars Core.presentations Core.categories > "$run_dir/helper-targets.tsv"
python3 -I tools/challenge.py write-config \
  --helpers "$run_dir/helper-targets.tsv" --output comparator.json
python3 -I tools/challenge.py check-config \
  comparator.json --helpers "$run_dir/helper-targets.tsv"

set -o pipefail
lake env comparator comparator.json 2>&1 | tee comparator.log
grep -qx 'Your solution is okay!' comparator.log
```

Definition mismatches and invalid/duplicate helper records fail config generation.
The current contract is 46 unique targets, only propext, Quot.sound, and
Classical.choice, with nanoda enabled. The 46-target contract is the second guide
deviation. Final comparator success is not claimed by generation or preview tools.

The Recheck workflow runs the comparator's own accept and reject tests before this
comparison, so there is no separate script for them here. A run that could not start
is not a rejection.

The checksums and counts in these scripts are for the Lean 4.34.1 sources. They have
to be updated before the scripts can be used on a port.
