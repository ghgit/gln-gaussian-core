# Handoff: where things stand

Updated 2026-12-30. Read `CLAUDE.md` first, then this. History is in `EXTRACTION_LOG.md`;
each port edit is explained in `PORTING.md` on the port branch.

## Resume here

Paused 2026-12-30 at the user's request, partway through round 8. Nothing is running and
everything is pushed.

1. **Fix two files.** Both fixes are suggestions, not tested.
   - `RationalPoints/Isotropic/SymmetryBreaking.lean`, theorem `exists_windows`: times out. The
     profile puts 58 of 61 seconds in one step near the end,
     `refine (setIntegral_map (f := fun x => star x.1 ⬝ᵥ x.2) ...).symm.trans ?_`. Lean unfolds
     the integral while matching it to the goal. State that equation in full with `have`, then
     use it.
   - `Foundations/Motives/FlagGeometry/Height.lean`, line 67: `convert` goes into the set. Use
     `convert ... using 1`, as in the table below.
2. **Remove the temporary profiling.** Two `set_option trace.profiler` lines sit above each of
   three theorems: `exchangeable_gibbs` in `Nullstellensatz/MeanField/GibbsState.lean`,
   `predicts_diag` in `Construction/Poincare/DiagonalSlopes.lean`, and `exists_windows` in
   `SymmetryBreaking.lean`. Find them with `git grep "trace.profiler true" -- GaussianModel`.
3. Test those four files, then run a full build. It will be the first with round 8 in it, so
   expect a new list of failures.
4. Finish section 9 of `PORTING.md`, and log the totals in `EXTRACTION_LOG.md`.

For the user to look over: the two definition edits in section 7 of `PORTING.md` on the port
branch, mainly the matrix norm in `ClassesAndDivisors.lean`. There are no open questions.

## State

| Branch | State |
|---|---|
| `main` (Lean 4.34.1) | Done and checked: full build, axiom audit, `leanchecker`, `nanoda`, and the comparator for the Riemann hypothesis theorem. Tag `extracted-9924a35`. |
| `lean-v4.37.1` | Port in progress: 1,522 of 2,016 modules build (77% of lines) without round 8. Rounds 1 to 7 are done. In round 8, 25 of 26 files pass their test. |
| `lean-v4.36.0` | Paused until 4.37.1 is finished. |

Last full port build: [run 52751168900](https://github.com/ghgit/gln-gaussian-core/actions/runs/52751168900),
at commit `5bb48fa`, before round 8: 27 files failed and 467 were blocked. Of the 27, 26 are the
round 8 files and one is `Height.lean`.

Round 8 test: [run 52751485591](https://github.com/ghgit/gln-gaussian-core/actions/runs/52751485591),
at commit `05fb277`.

## What the user has decided

- Carry the 4.37.1 port through to the end, round by round, without checking in after each.
- Edits that only change how something is written, with the same meaning, don't need asking,
  even inside a definition. Record each in `PORTING.md`.
- Stop and ask if a definition or theorem would change meaning, or a proof needs new
  mathematics rather than a repair.
- An earlier condition was to stop if the failure rate climbed. It rose from 13% to 21% in the
  third layer, which was reported with a recommendation to drop that condition. The user then
  said to write these notes and keep going. It has since fallen.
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
| `unfold Matrix.rank`, or a rank where a `finrank` is expected | `Matrix.finrank_range_mulVecLin`, in either direction |
| `Unknown constant Membership.mem.inl` | Write `Or.inl`, `Set.mem_union_right` or similar |
| An `f.symm` or other equivalence where `→ₜ*` is expected | `.toContinuousMonoidHom` |

To save a round, run the file test and a full build at the same time: the full build reaches
new files while the test checks the fixes.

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
