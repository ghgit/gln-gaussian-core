# Extracting the "Gaussian core" (Theta / Code / Point) from `constantterm/gln`

Instructions for a separate Claude Code session. The goal is to pull out the small, self-contained part of the anonymous GL_n library that defines **Theta, Code, Flow and Point**, proves that a model with a Theta exists, and derives the Riemann hypothesis for ζ from codes. The RH proof does not use the `Theta` structure or the model: it builds the codes it needs directly (see "What the core is"). That part becomes its own Lean package and its own GitHub repo, so it can be built, axiom-checked and read without the other ~18 million lines.

> **Revised 2026-12-29.** The first version of this plan is in the git history. Main changes: the repo already exists and is public; builds run mainly in GitHub Actions; there are two branches (Lean 4.34.1 and 4.36.0); the Lake configuration is corrected; the closure script now reports imports it can't resolve. A later revision the same day added how the RH piece relates to `Theta` and to the `Foundations` folder. The port in progress is now `lean-v4.37.1`, with `lean-v4.36.0` paused; Phase 8 applies to both, with the versions changed.

## Branches and versions

| | `main` | `lean-v4.36.0` |
|---|---|---|
| Lean | 4.34.1 | 4.36.0 |
| Mathlib | tag `v4.34.1` = `d13f23b723b8a846827a245b89c10fc7d3f11612` | tag `v4.36.0` = `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| Source files | Byte-identical to upstream | Minimal edits allowed, each recorded in `PORTING.md` |
| Comparator | Standalone [`leanprover/comparator`](https://github.com/leanprover/comparator) with `landrun` and `lean4export` | Built in: `lake comparator` and `lake check` (since Lean 4.35.0) |

Finish `main` through Phase 5 before starting the port (Phase 8).

## Where things run

GitHub Actions is the main build environment. Standard Linux runners on public repos have 4 CPUs, 16 GB RAM and 14 GB SSD, with free minutes. See GitHub's [runner](https://docs.github.com/en/actions/reference/runners/github-hosted-runners) and [limits](https://docs.github.com/en/actions/reference/limits) pages.

- **6 hours per job.** Stop the build step early enough to save its output, then resume in another run. Lake skips modules that are already built.
- **10 GB of cache per repo.** Cache only this package's `.lake/build`; get Mathlib with `lake exe cache get` each time. Key caches by branch and toolchain.
- **Disk.** GitHub documents 14 GB, but the runner used on 2026-12-29 had 86 GB free, so the workflow doesn't clear space (doing so took 157 seconds). It logs `df -h` in case that changes. A toolchain plus a built Mathlib needs about 10 GB.
- **Untrusted code.** Use `permissions: contents: read`, no secrets, and `persist-credentials: false` on checkout. Never run a build in a job that holds a write token.
- **Final checks start clean.** Run the final audit and comparator without restoring a cache that an earlier run of the untrusted code wrote, if the build fits in one job. If it doesn't, say so in the log.

`tools/sandbox_build.sh` builds locally with no network access and the home directory hidden. It needs a machine that can hold all of Mathlib in memory. The current local machine can't, so all builds of the core run in Actions. Timings are in `EXTRACTION_LOG.md`.

## Source

| Item | Value |
|---|---|
| Original repo | https://github.com/constantterm/gln |
| Pinned commit | `9924a353b78b2920c20fdf585ae0e302d6206451` (Tue Dec 29 2026, 01:49 −0500) |
| License | Apache-2.0 (redistribution allowed; keep `LICENSE`, add a NOTICE, mark changes) |
| Toolchain | `leanprover/lean4:v4.34.1` |
| Mathlib | `d13f23b723b8a846827a245b89c10fc7d3f11612` (exact versions of all dependencies are pinned in the original `lake-manifest.json`) |
| Independent check of the full library | https://math.mit.edu/~drew/gln/ (Andrew Sutherland, MIT) |

## What the core is

Measured by following each target file's imports (local files only, Mathlib excluded):

| Piece | Entry module | Modules | Lines |
|---|---|---|---|
| Core definitions | `GaussianModel.Foundations.Defs.Code`, `GaussianModel.Foundations.Statement.Category` | 9 | ~1,100 |
| Model exists (`hardExampleExists`) | `GaussianModel.Arakelov.Spectrum.Points.HardSubspaces.Main` | 1,140 | ~148,000 |
| RH for ζ from Codes | `GaussianModel.Foundations.RiemannHypothesisAndCodes` | 649 | ~89,000 |
| Points ⇄ zeros, plus existence | `GaussianModel.RationalPoints.Main` | 1,954 | ~248,000 |
| Categorical form (`categoriesGiveWeil`) | `GaussianModel.Foundations.CategoriesAndStructures.Main` | (inside the core) | |
| **Whole core (all of the above)** | | **~2,015** | **~254,000 (≈1.4%)** |
| Optional: shtukas over ℤ | `Results.Clauses.Shtukas.OverIntegers` | 496 | ~66,000 (mostly overlaps the core) |

Facts the session can rely on, all checked against the pinned commit:

- The RH piece (`GaussianModel.Foundations.RiemannHypothesisAndCodes`, 649 modules, 89,110 lines) lies entirely in `GaussianModel/Foundations` and imports no module that defines the `Theta` structure, `Hard`, `HardExampleExists` or `ScalarsExist`. The `Theta` structure (`GaussianFoundations.Integers.Theta`, in `Foundations/Statement/Codes.lean`) is used only outside the RH piece: in the existence results and in the points ⇄ zeros theorems, which take a `Theta` as input.
- Don't confuse that structure with the namespace `GaussianFoundations.Theta` (folder `Foundations/Theta/`). The RH piece does use the namespace: `Main.riemann` goes through `Theta.weilBound`. It holds the construction of the codes, not the structure.
- The folder `GaussianModel/Foundations` has 2,161 files and about 272,000 lines, but only 1,121 of those files (about 146,000 lines) are in the core's import closure. The explanation document quotes the folder size; this package is the closure. State both numbers in the README, and don't copy the rest of the folder.
- Every core module is under `GaussianModel/{Foundations,RationalPoints,MaassForms,Arakelov}`. None imports `ForMathlib`, `Reciprocity` or `Results`.
- No core module has its own options block in the original `lakefile.toml`. All of them build with the `s3_L0` options: `autoImplicit = false`, `linter.all = false`.
- The one-line theorem `presentationsExist_holds` lives in `Results/AllFields/Covers/ExistenceOfData.lean` (20 lines). It built with the `s15_L0` options: `autoImplicit = false`, `maxSynthPendingDepth = 3`.
- Key theorem names:
  - `GaussianFoundations.Main.riemann : _root_.RiemannHypothesis` (Mathlib's own statement)
  - `GaussianFoundations.Points.main : PointsAreZeros ∧ ZerosArePoints ∧ HardExampleExists`
  - `GaussianFoundations.Points.scalarsExist`
  - `GaussianFoundations.Points.hardExampleExists`
  - `GaussianFoundations.Bridge.categoriesGiveWeil` (takes an instance argument `[CodesGiveWeil]`; that instance comes from `codesGiveWeil` with `codesGiveCurves`, and `CurvesHaveGraphs` is supplied in `Assembly/RiemannHypothesis.lean`)
  - `MainClauses.ArithmeticGeometry.Zeros.presentationsExist_holds`

## Ground rules for the session

1. **Never change proof content on `main`.** Files are copied byte for byte. New files are limited to those listed in `NOTICE`, which covers the explanation PDF the user will supply for `docs/`. If any source file must be edited to build, stop and report it; don't work around it. The rules for the port are in Phase 8.
2. **No new `sorry`, `axiom`, `admit` or `native_decide`** anywhere. Grep for them before every commit. The one exception is `Challenge.lean`, whose appended theorems are `sorry` by design; exclude it from the grep.
3. **Treat the source as untrusted.** Building Lean runs compile-time code (macros, elaborators). Build in GitHub Actions, or locally only inside a sandbox. Don't run any scripts that ship with the source repo.
4. Use the existing elan, lake and gh setup. Only Lean 4.36.0 is installed locally; ask before adding others.
5. Record every command and its outcome in `EXTRACTION_LOG.md`.

## Phase 0: Preflight

```bash
gh auth status && git --version
df -h .            # the source checkout is up to about 2 GB
```

For local builds, install Lean 4.34.1 (about 2.9 GB) and run `lake exe cache get` for its Mathlib (about 7 GB). Actions fetches its own copies.

## Phase 1: Clone the source at the pinned commit

Clone outside this repo, and check out only what's needed. Below, `$WORK` is a scratch directory and `$REPO` is this repo.

```bash
cd "$WORK"
git clone --filter=blob:none --no-checkout https://github.com/constantterm/gln.git gln-src
cd gln-src
git sparse-checkout set GaussianModel Results     # root files are always included
git checkout 9924a353b78b2920c20fdf585ae0e302d6206451
git log -1 --format='%H %cd'   # must print the pinned hash
```

If the commit can't be found (the repo was force-pushed or deleted), stop and report. Don't substitute another commit.

## Phase 2: Compute the core module list

Save this as `tools/closure.py` in this repo.

```python
import os, re, sys, json
root, out = sys.argv[1], sys.argv[2]
starts = json.loads(sys.argv[3])
imp = re.compile(r'^\s*import\s+(.+)$')
mods = {}
for dp, dn, fn in os.walk(root):
    if '/.git' in dp or '/.lake' in dp:
        continue
    for f in fn:
        if f.endswith('.lean'):
            p = os.path.join(dp, f)
            name = os.path.relpath(p, root)[:-5].replace(os.sep, '.')
            imps, n = [], 0
            with open(p, encoding='utf-8', errors='replace') as h:
                for line in h:
                    n += 1
                    m = imp.match(line)
                    if m:
                        imps += m.group(1).split()
            mods[name] = (imps, n)
seen, stack = set(), list(starts)
for s in starts:
    assert s in mods, f"missing entry module {s}"
while stack:
    m = stack.pop()
    if m in seen:
        continue
    seen.add(m)
    stack += [i for i in mods[m][0] if i in mods and i not in seen]
lines = sum(mods[m][1] for m in seen)
with open(out, 'w') as h:
    for m in sorted(seen):
        h.write(m.replace('.', '/') + '.lean\n')
print(f"{len(seen)} modules, {lines} lines")
ext = {i for m in seen for i in mods[m][0] if i not in mods}
print("external import prefixes:", sorted({i.split('.')[0] for i in ext}))
```

Run it:

```bash
cd "$WORK"
python3 -I "$REPO/tools/closure.py" gln-src core-files.txt '[
 "GaussianModel.RationalPoints.Main",
 "GaussianModel.Foundations.RiemannHypothesisAndCodes",
 "GaussianModel.Foundations.CategoriesAndStructures.Main",
 "GaussianModel.Foundations.Defs.Code",
 "GaussianModel.Foundations.Statement.Category",
 "GaussianModel.Arakelov.Spectrum.Points.HardSubspaces.Main",
 "Results.AllFields.Covers.ExistenceOfData"]'
```

Expect about **2,016 modules and 254,000 lines**. If the count is off by more than a few percent, stop and investigate before copying.

The external prefixes must all be Mathlib, its dependencies or Lean itself. Any other name is a source directory the sparse checkout left out: add it and rerun. Also check that the import pattern catches every import form used, such as `public import` or `import all`.

## Phase 3: Scaffold the new package

```bash
cd "$REPO"                                     # existing repo, on main
cp "$WORK/gln-src/lean-toolchain" .
cp "$WORK/gln-src/lake-manifest.json" .        # pins every dependency exactly
rsync -a --files-from="$WORK/core-files.txt" "$WORK/gln-src/" ./
# Confirm every copied file is identical to the source
while read -r f; do cmp "$WORK/gln-src/$f" "$f" || echo "DIFFERS: $f"; done < "$WORK/core-files.txt"
```

Create `lakefile.toml`. Make sure `name` matches the `name` field in the copied `lake-manifest.json`, or change the manifest's `name` to match:

```toml
name = "gln"
defaultTargets = ["GaussianCore", "ResultsCore", "CoreAudit"]
weakLeanArgs = ["-j4"]

[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4"
rev = "d13f23b723b8a846827a245b89c10fc7d3f11612"

[[lean_lib]]
name = "GaussianCore"
roots = ["GaussianModel"]
globs = ["GaussianModel.+"]   # every module below GaussianModel; there is no GaussianModel.lean
leanOptions = [{name = "autoImplicit", value = false}, {name = "linter.all", value = false}]

[[lean_lib]]
name = "ResultsCore"
roots = ["Results"]
globs = ["Results.+"]
leanOptions = [{name = "autoImplicit", value = false}, {name = "maxSynthPendingDepth", value = 3}]

[[lean_lib]]
name = "CoreAudit"
roots = ["CoreAudit"]
```

The globs cover exactly the copied files, because only the import closure is copied. Listing just the entry modules as `roots` failed in a small test package on Lean 4.36.0: Lake didn't build their imports. The glob form worked there; confirm it on 4.34.1 in the first Actions run.

`.gitignore`, `NOTICE` and `LICENSE` are already in place.

Sanity checks before building:

```bash
grep -rnwE --include=*.lean --exclude=Challenge.lean 'sorry|admit|native_decide' . | head    # expect nothing
grep -rnE --include=*.lean '^\s*(private |protected )?axiom ' . | head   # expect nothing
```

## Phase 4: Build

Run this from a manually triggered workflow (`workflow_dispatch`) that follows "Where things run" above. Before the full build, build only `GaussianModel.Foundations.Defs.Code` to check the configuration.

```bash
lake exe cache get        # Mathlib prebuilt files; if the network blocks it, Mathlib builds from source (slow)
lake build GaussianModel.Foundations.RiemannHypothesisAndCodes 2>&1 | tee build-rh.log   # RH piece alone first: a quick checkpoint
lake build GaussianCore ResultsCore 2>&1 | tee build.log
```

- Expect a long build. Watch memory. `-j` in `weakLeanArgs` sets threads per Lean process, not how many processes Lake runs at once, so running out of memory may need a limit on both.
- If an import is missing, the closure script missed one. Rerun Phase 2 with the missing module as an extra entry point, copy it in, and log it.
- Don't set `LEAN_ABORT_ON_PANIC`. Sutherland's full build saw harmless panics, and the kernel check afterwards is what counts.

## Phase 5: Axiom audit

Create `CoreAudit.lean`:

```lean
import GaussianModel.RationalPoints.Main
import GaussianModel.Foundations.RiemannHypothesisAndCodes
import GaussianModel.Foundations.CategoriesAndStructures.Main
import GaussianModel.Arakelov.Spectrum.Points.HardSubspaces.Main
import Results.AllFields.Covers.ExistenceOfData

-- The statement must be Mathlib's own RH, not a local copy
#print RiemannHypothesis
#check (GaussianFoundations.Main.riemann : _root_.RiemannHypothesis)

theorem audit_categoriesGiveWeil : GaussianFoundations.Statement.CategoriesGiveWeil :=
  GaussianFoundations.Bridge.categoriesGiveWeil

#print axioms GaussianFoundations.Main.riemann
#print axioms GaussianFoundations.Points.main
#print axioms GaussianFoundations.Points.scalarsExist
#print axioms GaussianFoundations.Points.hardExampleExists
#print axioms audit_categoriesGiveWeil
#print axioms MainClauses.ArithmeticGeometry.Zeros.presentationsExist_holds
```

```bash
lake build CoreAudit 2>&1 | tee audit.log
```

Pass condition: every `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`, and `#print RiemannHypothesis` shows Mathlib's definition. Then re-check the built core with `leanchecker`, which ships with both toolchains. `nanoda_bin` ships with 4.36.0 but not 4.34.1, so on `main` it has to be built separately.

## Phase 6: Trimmed challenge and comparator

The original `Challenge.lean` (37,779 lines) is a concatenation of `section … new_file … end` blocks. Build a small challenge from only the blocks the core needs.

1. **Split.** Write a script that splits `gln-src/Challenge.lean` into its sections in order, keeping each section's header (`set_option`, `attribute [-instance]`, `open`, `namespace`) intact.
2. **Find the needed declarations.** Use the built core to list every non-Mathlib constant that the target statements depend on: walk `Expr.getUsedConstants` transitively from the types and bodies of the definitions, skipping constants whose module begins with `Mathlib`, `Batteries` or `Init`. The targets are `PointsAreZeros`, `ZerosArePoints`, `HardExampleExists`, `ScalarsExist`, `PresentationsExist`, `Statement.CategoriesGiveWeil` and `RiemannHypothesis`.
3. **Keep the matching sections.** Keep every section that declares any constant from that list, in the original order. Prepend `import Mathlib`. Append:

   ```lean
   namespace Core
   theorem riemann : _root_.RiemannHypothesis := sorry
   theorem points : GaussianFoundations.Points.PointsAreZeros ∧ GaussianFoundations.Points.ZerosArePoints ∧ GaussianFoundations.Points.HardExampleExists := sorry
   theorem scalars : GaussianFoundations.Points.ScalarsExist := sorry
   theorem presentations : MainClauses.ArithmeticGeometry.Zeros.PresentationsExist := sorry
   theorem categories : GaussianFoundations.Statement.CategoriesGiveWeil := sorry
   end Core
   ```

4. **Compile against Mathlib alone.** Build the trimmed `Challenge.lean` with no core imports. On "unknown identifier or constant" errors, add the section that declares the missing name and repeat. Don't edit section contents.
5. **Write the solution module.** Create `CoreSolution.lean`, which imports the core and proves each `Core.*` theorem from the theorems listed above. Add it as its own `lean_lib`.
6. **Write `comparator.json`** in the same format as the original:

   ```json
   {"challenge_module": "Challenge", "solution_module": "CoreSolution",
    "theorem_names": ["Core.riemann", "Core.points", "Core.scalars", "Core.presentations", "Core.categories"],
    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"], "enable_nanoda": true}
   ```

7. **Run the comparator.** Record the results in the log.
   - On `main` (4.34.1), build the standalone comparator, `lean4export`, `landrun` and `nanoda`. The comparator repo has a `v4.34.0` tag but none for 4.34.1; check that it works with 4.34.1.
   - On `lean-v4.36.0`, use `lake comparator`. Check its documentation for the config format, which may differ from the one above.

Report the line count of the trimmed challenge. It's the human-auditable definition layer, and the main deliverable for checking whether the definitions mean what their names say.

## Phase 7: Git and GitHub

```bash
cd "$REPO"
git status --short          # review before staging
git add GaussianModel Results lakefile.toml lake-manifest.json lean-toolchain tools EXTRACTION_LOG.md
git commit -m "Extract Gaussian core (Theta/Code/Point) from constantterm/gln@9924a35"
git push
git tag -a extracted-9924a35 -m "Unmodified subset of constantterm/gln@9924a35"
git push origin extracted-9924a35
```

- The commit has to be pushed before Phase 4, because Actions builds what is pushed.
- The repo is public by choice, like the source repo. The README must say that it isn't affiliated with the original author.
- Commit the audit and comparator results as follow-up commits once they're done.

**README.md contents:**
- Provenance: URL, commit, license, a link to https://math.mit.edu/~drew/gln/
- A link to the explanation PDF in `docs/` (once the user adds it)
- What's included, with the table from this document and the actual counts, including the closure-versus-folder note above
- Exact build and audit commands, and the results (axioms, comparator outcome)
- Caveats:
  - A successful build shows only that the proofs are valid for these definitions, not that the definitions capture their intended meaning.
  - The model is built with ultrafilters, so it's non-constructive. The RH proof does not import the model, but the RH piece uses ultrafilters in its own constructions, so it is non-constructive too.
  - abc and the Langlands results are **not** in this package.

## Phase 8: Port to Lean 4.36.0

Start once `main` builds and passes the audit.

1. Branch `lean-v4.36.0` from `main`. Set `lean-toolchain` to `leanprover/lean4:v4.36.0` and the Mathlib `rev` to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, then regenerate the manifest with `lake update`.
2. Build it unmodified first and log every failure. The size of that list decides whether the port is practical; report it before starting on fixes.
3. Prefer fixes that leave the source alone, such as compatibility options in `lakefile.toml`. Otherwise make the smallest edit to the proof that works.
4. Don't change definitions or theorem statements without asking. If one must change, explain why it still means the same thing.
5. Record each edit in `PORTING.md` (file, reason, before and after) and add a change notice to the file, as Apache-2.0 section 4(b) requires.
6. Repeat Phases 5 and 6 on this branch. Compare its `Challenge.lean` with the one on `main`: any difference is a difference in definitions and needs review.
7. Tag the result `extracted-9924a35-lean-v4.36.0`.

## Phase 9: Report back

Give the user:
1. The repo URL and the tags, with results for each branch.
2. Module and line counts actually extracted, for the whole core and for the RH piece alone, and confirmation that the RH piece defines no `Theta` structure, `Hard`, `HardExampleExists` or `ScalarsExist`.
3. Build outcome: wall time, peak memory, any warnings.
4. Axiom-audit output for each key theorem.
5. Comparator and kernel-checker results.
6. The trimmed challenge's size and a list of its top-level definitions (`Lin`, `World`, `Theta`, `Code`, `Flow`, `Point`, `Hard` and so on).
7. Anything that needed an exception, such as a missed import or a build problem.

## Optional Phase 10: Add the shtukas layer

To include the "absolute shtukas" statement too, rerun Phase 2 adding `Results.Clauses.Shtukas.OverIntegers` (about 496 modules, 66,000 lines, mostly already in the core). The `Results/*` files it pulls in built with the `s15_L0` options (`autoImplicit = false`, `maxSynthPendingDepth = 3`), so give them their own `lean_lib` with those options. Add `AbelianMotives.Shtukas` to the challenge targets. Look up which theorem in the source proves `shtukas_definition` (`Results/Definitions.lean`) before adding it.
