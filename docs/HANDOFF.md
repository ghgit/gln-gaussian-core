# Handoff: where things stand

Written 2026-12-29. Read `CLAUDE.md` first, then this. History is in `EXTRACTION_LOG.md`;
each port edit is explained in `PORTING.md` on the port branch.

## Check first (morning of 2026-12-30)

Written the night before. Commits and log entries made after this note take precedence.

1. **Did the full build finish?** `gh run list --limit 5`. The one to read is the full build of
   `deff210`, the first with all of round 6 in it. It will be red, because later files still
   fail; the module count is what matters. The build before it reached 1,157 of 2,016 modules
   (60% of lines), with some of round 6 still missing
   ([run 52668390956](https://github.com/ghgit/gln-gaussian-core/actions/runs/52668390956)).
2. **Did round 7 land?** `git log origin/lean-v4.37.1`. That build listed 28 newly failing files.
   If the last commit is still "Document round 6", round 7 has not been pushed.
3. **Look over two definition edits**, both in section 7 of `PORTING.md` on the port branch:
   - `RationalPoints/TestFunctions/ClassesAndDivisors.lean`: the matrix norm now uses Mathlib's
     renamed path to the same norm. This is the one worth reading.
   - `Foundations/CodesAndCurves/Divisors/Defs.lean`: parentheses around `given P a`.
4. **Was anything left as a question?** Work stops if a definition or theorem would change
   meaning, or a proof needs new mathematics. Nothing had when this was written.

The "State" and "41 failing files" sections below are from before round 6. All 41 now build.

## State

| Branch | State |
|---|---|
| `main` (Lean 4.34.1) | Done and checked: full build, axiom audit, `leanchecker`, `nanoda`, and the comparator for the Riemann hypothesis theorem. Tag `extracted-9924a35`. |
| `lean-v4.37.1` | Port in progress: 924 of 2,016 modules build (49% of lines), 41 files fail, 1,051 are blocked. Everything is pushed. |
| `lean-v4.36.0` | Paused until 4.37.1 is finished. |

Last full port build: [run 52637487453](https://github.com/ghgit/gln-gaussian-core/actions/runs/52637487453),
at commit `52d1a96` (later commits only change notes). Nothing is running.

## What the user has decided

- Carry the 4.37.1 port through to the end, round by round, without checking in after each.
- Edits that only change how something is written, with the same meaning, don't need asking,
  even inside a definition. Record each in `PORTING.md`.
- Stop and ask if a definition or theorem would change meaning, or a proof needs new
  mathematics rather than a repair.
- An earlier condition was to stop if the failure rate climbed. It rose from 13% to 21% in the
  last layer, which was reported with a recommendation to drop that condition. The user then
  said to write these notes and keep going.
- The repo stays public. Builds run in Actions, because the local machine can't build the core.

## The working loop

```bash
git worktree add ../gln-port lean-v4.37.1     # work on the port here, tools stay on main
tools/port/run.sh lean-v4.37.1 "$PWD/../gln-port" /tmp/port full     # run in the background
```

1. Read `/tmp/port/RUN.errors`. `>|` marks the exact failing line.
2. Fix the files. Put this line at the top of each newly edited one:
   `/- Modified from constantterm/gln@9924a35 for Lean 4.37.1; see PORTING.md. -/`
3. Check `git diff` for changed `theorem`, `def`, `structure` or `instance` lines.
4. Commit and push, then test only those files:
   `tools/port/run.sh lean-v4.37.1 "$PWD/../gln-port" /tmp/port FILE.lean ...`
5. When they all pass, add a section to `PORTING.md`, run `full`, and add the totals to
   `EXTRACTION_LOG.md` on `main`.

A test of 30 to 40 files has taken 2 to 6 minutes to build, and a full build about 10, plus
about 4 minutes of setup.

- For names and signatures, a shallow clone of Mathlib at tag `v4.37.1` (151 MB) is much
  quicker than guessing.
- A plain text replacement that checks how many times the old text occurs catches most slips.
- Before relying on a line number, look at the `>|` line. One fix went to the wrong theorem.

## Fixes that keep coming up

| Symptom | Fix |
|---|---|
| `Invalid projection ... ?m.1 x`, or `has type ∀ x, ... but is expected ?m ⊆ ?m` | `Set` is now a structure and Lean can't guess the set. Name it: `closure_minimal (s := ...) (t := ...) (fun x h => ...)`, or `le_trans (measure_mono ...) _` instead of `(measure_mono ...).trans _` |
| `This extensionality tactic only applies to equalities` after `convert` | `convert ... using 1` (or `using 2` under one more function) |
| `propext` where `↔` is expected | Drop the `propext` |
| `1 i j` or `(M * N) i j` left unsimplified | `Matrix.one_apply`, `Matrix.mul_apply` |
| `LE.le.eventuallyLE` on sets | `.eventuallySubset` |
| `mt (h x)` where `x ∈ support` is expected | `(s := Function.support ...)` |
| Reals shown as `{ cauchy := ... }`, or `linarith` fails on something obvious | Lean unfolded real arithmetic. State the term or goal in full with `have` or `show` |
| Timeout at `whnf` or `isDefEq` | Usually a statement with an unknown function. State it in full with `have` first; replace `congrArg _` with the named function; replace `▸` with `.trans_le` |
| Timeout blamed on a whole theorem | Put `set_option trace.profiler true in` and `set_option trace.profiler.threshold 5000 in` above it for one run, and remove them afterwards |
| `expected forbidden token` near `given` | `(given ...)` in parentheses |
| `ambiguous term` | Write the full name |

## The 41 failing files

These are suggestions from reading the errors, not tested fixes. `F` is
`GaussianModel/Foundations`, `M` is `GaussianModel/MaassForms`, `R` is
`GaussianModel/RationalPoints`.

**Check with care: this one defines instances.** `R/TestFunctions/ClassesAndDivisors` builds a
norm structure on matrices from `SeminormedAddGroup.toContinuousENorm`, which no longer exists.
The errors show Lean now finds it through `SeminormedAddGroup.toESeminormedAddMonoid`. The
replacement must agree with that path and with the matrix topology; most of the file's other
errors follow from the mismatch. If it can't be shown to be the same structure, ask.

| Group | Files |
|---|---|
| Name the set or predicate | `F/Zeros/Margin/PositiveTrace` (`support`), `F/CodesAndCurves/Symmetry/Liouville`, `F/Integers/Interpolation/CrossingRuleLimit`, `F/Integers/ExtensionPlaces`, `F/Zeros/ExplicitFormula/Strips`, `F/Curve/GenericPointExistence`, `F/Theta/CountLimit`, `F/Galois/CompactGaloisGroups/Main`, `R/TestFunctions/BumpFunctions`, `R/Construction/Instability/CoolingProperties` |
| `using 1`, or drop `propext` | `R/Construction/Instability/Basic`, `F/Integers/ExtensionPlaces` (line 102), `M/HardSubspace/Charges/GradingAlongMesh` (line 39) |
| Matrix lemma names | `M/HardSubspace/NeutralFlag/LocalModules`, `F/Cube/Centre/ConstantLengths`, `R/Elliptic/Algebra/LocalSplitting` |
| `eventuallySubset` | `F/Zeros/RiemannZeta/FiniteLoss`, `R/Construction/Reading/SplitFlagLabel`, `M/RichFields/Stack` |
| Ambiguous or renamed | `F/Zeros/RiemannZeta/NarrowProfileEnergy` (`LFun.up`), `R/Scalars/GaloisCocycle` (`Lin.Map.mul_apply`), `R/Elliptic/CommutingPairs/CoordinateSubstitution` (`Polynomial.coeff`), `F/Hecke/LFunctions/Continuation` (cases are now `zero` and `succ`), `F/Assembly/GatesAndCharges` (`mapDomain_congr` takes an extra `rfl` first) |
| `given` | `F/CodesAndCurves/Divisors/Defs` (a definition file; parentheses only) |
| Index order in an `if` | `F/CostComplexityMeasures/ComplexityCalculus/GatesAndShifts` (`eq_comm`) |
| Real arithmetic unfolded; state terms in full | `F/Places/Orders/SmithSheafOrder`, `M/HardSubspace/Scales/FlagDifferenceLaw`, `F/Integers/GaloisExtensions/Lemmas`, `F/Integers/Covers`, `F/Zeros/ThetaDivisor/LayerDescent`, `F/Zeros/EulerProduct/Chebotarev` |
| Same fix as `Cube/InfinitelyManySites/FiniteStage` | `M/AdicConstants/OneNumberField/FiniteStage` |
| Type to supply, or scope to open | `F/ArtinReciprocity/FirstInequality`, `F/LargeExtensions/Roots/DirectImage` (`Pointwise`) |
| Timeouts | `M/HardSubspace/Cost/CostInequalities`, `R/Construction/FlatSheaf/WeightedChains/Piece`, `F/Galois/Polynomials`, `R/Construction/GradedFibre/Gap/Basic`, `F/Motives/FlagGeometry/Basic`, `M/HardSubspace/Volume/Main` (`grind`) |

Several files have a second error of another kind. Expect about 140 to 220 more files after
these. That is an estimate from the failure rates so far.

## After the port builds

1. Merge `main` into `lean-v4.37.1`; its README and docs are older. Keep the port's README
   header, `lakefile.toml`, `lake-manifest.json` and `lean-toolchain`.
2. Run the full build with `resume` off, then the axiom audit.
3. Adapt `.github/workflows/recheck.yml`, which is written for 4.34.1: it pins `lean4export`,
   the comparator and nanoda to matching versions. Lean 4.35 and later include `leanexport`
   and `lake comparator`, and 4.37 also includes `nanoda_bin`.
4. Compare the port's definitions with `main`, update `PORTING.md` and the README, and tag it.
5. Go back to `lean-v4.36.0`. Its Mathlib already has the `Set` change, so many fixes should
   carry over.

## Still open on `main`

- Phase 6 of the plan: the trimmed `Challenge.lean` and the comparator for the other five
  theorems. This is also what makes the definitions practical to review.
- The user will add an explanation PDF to `docs/`; the README should then link to it.
