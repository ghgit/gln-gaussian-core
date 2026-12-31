# Extraction log

Commands run and what happened, oldest first. Failures are recorded too. Phases refer
to [the plan](docs/gln_core_extraction_instructions.md).

## 2026-12-29: Preflight and setup (Phase 0)

No upstream Lean code has been built or run yet.

**Source**
- `gh api repos/constantterm/gln/commits/9924a353…`: the pinned commit exists, dated
  2026-12-29T06:49:26Z. GitHub reports the license as Apache-2.0.
- Upstream `lean-toolchain` is `leanprover/lean4:v4.34.1`. The Mathlib revision,
  `d13f23b7…`, is also Mathlib's `v4.34.1` tag.
- Upstream has no `NOTICE` file. `LICENSE` here is now an exact copy of upstream's; the
  previous one differed by a blank line.
- `lakefile.toml` checked for separate options on `GaussianModel` modules. They exist for
  `AbcAndZeta`, `RankTwo.*`, `Signature` and `FormsAsCovers.*`, all outside the
  directories the plan names for the core.

**Local tools**
- elan 4.4.0 with Lean 4.36.0 only. About 15 GB of disk free, 6 GB RAM, no swap.
- Lean 4.34.1 unpacks to 2,926 MiB. Measured by streaming the release archive, without
  installing it. It includes `leanchecker` but not `nanoda_bin`; 4.36.0 has both.
- Standalone `comparator` not found locally. It has been part of Lean since 4.35.0, as
  `lake comparator`.

**Lake configuration test** (three-line toy package, Lean 4.36.0)

| Configuration | Result |
|---|---|
| Entry module as `roots` (original plan) | Failed: imported module not built |
| `roots = ["A"]`, `globs = ["A.Main"]` | Failed: same error |
| `roots = ["A"]`, no globs | Failed: no `A.lean` |
| `roots = ["A"]`, `globs = ["A"]` | Failed: no `A.lean` |
| `roots = ["A"]`, all modules listed in `globs` | Built |
| `roots = ["A"]`, `globs = ["A.+"]` | Built; adopted |

Not yet tested on 4.34.1.

**Decisions**
- The repo stays public, and GitHub Actions is the main build environment.
- `main` holds the unmodified source on Lean 4.34.1. `lean-v4.36.0` will hold a port.

**Not yet checked:** module and line counts, the import closure, and any build.

## 2026-12-29: Extraction (Phases 1 to 3)

- Sparse clone of upstream at the pinned commit: 432 MB, 59 s.
- `tools/closure.py`: **2,016 modules, 254,486 lines**. The only external imports are from
  Mathlib. By directory: `Foundations` 1,121, `RationalPoints` 759, `MaassForms` 123,
  `Arakelov` 12, `Results` 1.
- All 2,016 copies match the source by SHA-256.
- No `sorry`, `admit`, `native_decide`, `sorryAx` or `axiom` declarations.
- No `#eval`, `run_cmd`, `IO`, `initialize`, `unsafe`, `implemented_by`, `extern`, kernel
  bypass options or `Lean.Meta`/`Lean.Elab` code. There are tactic macros and notation.
  This was a text search, not a proof of safety.

## 2026-12-29: First builds and timings (Phase 4)

**Core definitions on Actions: passed.** `Defs.Code` and `Statement.Category`, 9 modules,
1,083 lines, Lean 4.34.1
([run](https://github.com/ghgit/gln-gaussian-core/actions/runs/52555990361)). This confirms
the glob configuration on 4.34.1.

**Core definitions locally: failed (timed out).** Stopped after 420 s with no module built.

| | GitHub Actions | Local |
|---|---|---|
| Machine | 4 CPUs, 16 GB RAM | 10 CPUs, 6 GB RAM, no swap |
| Queue and startup | 13 s | none |
| Clear disk space | 157 s (step since removed) | none |
| Install Lean | 13 s, every run | 232 s, once (alongside the source clone) |
| Get Mathlib | 92 s, every run | 416 s, once |
| Build 9 modules | **32 s** | **not finished in 420 s** (3 threads, sandboxed) |
| Peak memory used | 3,963 MiB | 1,640 MiB |
| Total | 317 s; about 160 s without the disk step | |

Why local is slow:
- Mathlib's compiled files are 6.1 GB. Locally the file cache stays at about 2 GB even with
  3.9 GB free, so files are evicted and re-read continuously (about 170 MB/s).
- It is not the sandbox: a bare `import Mathlib` outside it didn't finish in 200 s, twice.
- No cgroup limit is set. The cause is probably the host VM reclaiming memory; unconfirmed.
- A small import (`Mathlib.Data.Nat.Basic`) takes 7.6 s the first time and 1.6 s after.

**Which to use:** Actions for anything that builds the core. Local for editing, scanning,
and Lean files with small imports.

Other notes:
- The runner had 86 GB free before any cleanup, so the cleanup step was removed.
- The first local attempt failed because Lake writes hash files beside its dependencies.
  `tools/sandbox_build.sh --prepare` now does that once, building only Mathlib.

**Local cleanup:** removed Lean 4.34.1, its Mathlib (`.lake`) and the matching download
cache, since local builds of the core aren't practical. This freed about 11 GB.

## 2026-12-29: Full build and axiom audit (Phases 4 and 5)

**Passed** on Lean 4.34.1, GitHub Actions
([run](https://github.com/ghgit/gln-gaussian-core/actions/runs/52555996729)). All 2,016
modules compiled unmodified, with one linter warning (a missing doc string).

Axiom audit: each of these depends only on `propext`, `Classical.choice` and `Quot.sound`.
- `GaussianFoundations.Main.riemann`
- `GaussianFoundations.Points.main`
- `GaussianFoundations.Points.scalarsExist`
- `GaussianFoundations.Points.hardExampleExists`
- `GaussianFoundations.Bridge.categoriesGiveWeil`, through `audit_categoriesGiveWeil`
- `MainClauses.ArithmeticGeometry.Zeros.presentationsExist_holds`

`Main.riemann` has type `_root_.RiemannHypothesis`, and the printed definition matches the
one in Mathlib's `RiemannZeta.lean` at the pinned revision. The core also defines its own
`Statement.RiemannHypothesis` for Hecke characters, which is a different statement.

This audit ran in the same environment that compiled the code, so it is not an independent
check. That is what `.github/workflows/recheck.yml` is for.

**From scratch compared with cached** (second run: nothing changed, `resume` on,
[run](https://github.com/ghgit/gln-gaussian-core/actions/runs/52581905746))

| Step | From scratch | Cached |
|---|---|---|
| Queue and startup | 14 s | 14 s |
| Clear disk space (step since removed) | 84 s | none |
| Install Lean | 11 s | 12 s |
| Restore build output | none | 54 s |
| Get Mathlib | 90 s | 99 s |
| Build | 7,273 s | 10 s |
| Save build output | 49 s | 49 s (now skipped when nothing was rebuilt) |
| Axiom audit | 13 s | 33 s |
| **Total** | **2 h 5 min 38 s** | **4 min 35 s (96% less)** |

Peak memory 5,021 MiB. Build output is 16 GB on disk and 1.19 GiB as a saved cache; GitHub
keeps up to 10 GB of caches per repo.

## 2026-12-29: Independent re-check (Phase 5)

Workflow: `.github/workflows/recheck.yml`, on the compiled modules saved by the full build,
on Lean 4.34.1.

**nanoda: passed** ([run](https://github.com/ghgit/gln-gaussian-core/actions/runs/52584774049)).
nanoda is a separate type checker written in Rust. It checked the six key theorems and
everything they depend on, including the parts of Mathlib they use.

- **180,358 declarations checked with no errors**, in 3 min 7 s, using 3.0 GiB.
- Only `propext`, `Classical.choice` and `Quot.sound` were permitted; any other axiom in the
  export would have stopped the check.
- Self-test first: a small valid proof was accepted, and the same proof was rejected when
  `Classical.choice` was not permitted.
- It printed `Main.riemann : RiemannHypothesis`, with a definition that matches Mathlib's.
- Versions: lean4export `v4.34.0` (`076e8e57`) built with Lean 4.34.1, and nanoda 0.4.33
  (`7aa17cf6`). The export was 2.9 GB and took 188 s.

**leanchecker: passed** ([run](https://github.com/ghgit/gln-gaussian-core/actions/runs/52584700364)).
It replays every declaration in each module through Lean's own kernel, trusting Mathlib.

| Group | Modules passed | Time |
|---|---|---|
| `Foundations` | 1,121 of 1,121 | 2,145 s |
| `RationalPoints` | 759 of 759 | 1,457 s |
| `MaassForms`, `Arakelov`, `Results`, `CoreAudit` | 137 of 137 | 581 s |

That is all 2,016 modules plus the audit file. Peak memory 2.7 GiB per job.

**Comparator, Riemann hypothesis only: passed**
([run](https://github.com/ghgit/gln-gaussian-core/actions/runs/52589152577)).
`ChallengeRiemann.lean` states the theorem using only Mathlib. The comparator confirmed that
`SolutionRiemann.lean` proves that same statement with only the three standard axioms, and
both nanoda and Lean's kernel accepted the exported proof. It took 7 min 15 s and 8.1 GiB.
The comparator's own 20 accept and reject tests passed first. It ran without the extra
`systemd-run` restriction that its README recommends.

What this doesn't cover: the other five key theorems have not been through the comparator,
because their statements use the core's own definitions (the trimmed `Challenge.lean`, Phase
6). No checker can tell whether those definitions mean what their names suggest.

Earlier attempts failed because of mistakes in the workflow, before any proof was checked: a
module count that stopped the script, a file copied onto a folder of the same name, a
self-test run from the wrong folder, and `leanchecker` loading too many modules at once
(the runner was shut down within 45 s, most likely out of memory).

## 2026-12-29: Port to Lean 4.37.1, first layer

Branch `lean-v4.37.1`. Each edit is described in `PORTING.md` there.

- The first full build with only the `ofSetLike` change: 264 modules built, 52 failed, 1,700 were
  blocked by those failures.
- All 52 now build
  ([last three](https://github.com/ghgit/gln-gaussian-core/actions/runs/52622510041)). No
  definition or theorem statement changed meaning.
- A complete build before the last three fixes: 462 modules build, 27 new files fail, 1,524
  are blocked
  ([run](https://github.com/ghgit/gln-gaussian-core/actions/runs/52613999753)).
- Main cause: Mathlib made `Set` a structure
  ([#41506](https://github.com/leanprover-community/mathlib4/pull/41506)). Lean 4.36.0's
  Mathlib has this change too.
- Two builds were lost to crashes. Lake repeats a module-system warning for every transitive
  import, over 100,000 times for one module. One build ended with a stack overflow; the
  other lost its runner, probably for the same reason. Fixed with `allowNonModules = true`.

The 4.36.0 port is paused. Its small build failed on the same `ofSetLike` change.

**Second layer (28 files): fixed**
([test](https://github.com/ghgit/gln-gaussian-core/actions/runs/52627238975)). Full rebuild
afterwards ([run](https://github.com/ghgit/gln-gaussian-core/actions/runs/52627250411), build
step 589 s with the cache): 738 of 2,016 modules build (39% of the lines), 36 new files fail,
and 1,242 are blocked.

| Full build after | Modules building | New files failing |
|---|---|---|
| `ofSetLike` change only | 264 | 52 |
| First layer (52 files) | 468 | 28 |
| Second layer (28 files) | 738 | 36 |

So far 116 of the 774 files Lean could try have needed edits (15%).

## 2026-12-29: Plan update

Applied a set of edits to the plan, after checking them against the pinned source:
- RH piece: 649 modules, 89,110 lines, all in `GaussianModel/Foundations`. None of its files
  declares the `Theta` structure, `Hard`, `HardExampleExists` or `ScalarsExist`.
- `GaussianModel/Foundations` upstream: 2,161 files, 271,932 lines. In the core: 1,121 files,
  145,665 lines.

Two statements were narrowed. The `Theta` structure is also used by the points ⇄ zeros
theorems, not only the existence results. The RH piece uses ultrafilters itself.

**Third layer (36 files): fixed**
([last three](https://github.com/ghgit/gln-gaussian-core/actions/runs/52637459512)). Full
rebuild ([run](https://github.com/ghgit/gln-gaussian-core/actions/runs/52637487453), build step
579 s): 924 of 2,016 modules build (49% of the lines), 41 new files fail, 1,051 are blocked.
Of the 191 files tried for the first time, 41 failed (21%), against 36 of 278 (13%) in the
layer before.

**Round 6 of the 4.37.1 port (41 files): fixed**
([last file](https://github.com/ghgit/gln-gaussian-core/actions/runs/52669836770)). Full rebuild
([run](https://github.com/ghgit/gln-gaussian-core/actions/runs/52670338009), build step 492 s):
1,249 of 2,016 modules build (64% of the lines), 36 new files fail, 731 are blocked. Of the 320
files tried for the first time, 36 failed (11%), down from 21%.

**Round 7 (45 files): fixed**
([first 16 of the last 17](https://github.com/ghgit/gln-gaussian-core/actions/runs/52748654232),
[last file](https://github.com/ghgit/gln-gaussian-core/actions/runs/52750399154)). The full build
just before the last file was fixed
([run](https://github.com/ghgit/gln-gaussian-core/actions/runs/52748654411)): 1,520 of 2,016
modules build (77% of the lines), 26 new files fail besides that one, 469 are blocked.

**Round 8 (26 files): 25 fixed, one left**
([test](https://github.com/ghgit/gln-gaussian-core/actions/runs/52751485591)).
`RationalPoints/Isotropic/SymmetryBreaking.lean` still times out. A full build of round 7,
without round 8 ([run](https://github.com/ghgit/gln-gaussian-core/actions/runs/52751168900),
build step 340 s): 1,522 of 2,016 modules build (77% of the lines), 27 files fail (the 26 of
round 8 and `Foundations/Motives/FlagGeometry/Height.lean`), 467 are blocked. There has been no
full build with round 8 in it. Paused here.

**Round 8 (26 files, then `Height.lean`): fixed**
([last files](https://github.com/ghgit/gln-gaussian-core/actions/runs/52827087970)). Full rebuild
([run](https://github.com/ghgit/gln-gaussian-core/actions/runs/52821833029), build step 504 s):
1,656 of 2,016 modules build (83% of the lines), 15 new files fail, 345 are blocked. Of the 122
files tried for the first time, 15 failed (12%). Both runs waited hours for a machine because of
a GitHub Actions incident on 2026-12-30.

**Round 9 (15 files): fixed**
([last files](https://github.com/ghgit/gln-gaussian-core/actions/runs/52869075909)). Full build
with the first round 9 fixes, three files short
([run](https://github.com/ghgit/gln-gaussian-core/actions/runs/52868001600), build step 608 s):
1,785 of 2,016 modules build (90% of the lines), 10 new files fail, 218 are blocked.

**Round 10 (12 files): fixed**
([last files](https://github.com/ghgit/gln-gaussian-core/actions/runs/52877250883)). Full rebuild
([run](https://github.com/ghgit/gln-gaussian-core/actions/runs/52877250918), build step 308 s):
1,931 of 2,016 modules build (97% of the lines), 6 new files fail, 79 are blocked.

**Round 11 (6 files): fixed**
([first 5](https://github.com/ghgit/gln-gaussian-core/actions/runs/52878710851),
[last file](https://github.com/ghgit/gln-gaussian-core/actions/runs/52879445554)). Full build
one file short ([run](https://github.com/ghgit/gln-gaussian-core/actions/runs/52878710931),
build step 227 s): 1,978 of 2,016 modules build (99% of the lines), 4 new files fail, 33 are
blocked.

**Round 12 (4 files) and the last file: fixed. All 2,016 modules build**
([run](https://github.com/ghgit/gln-gaussian-core/actions/runs/52880881480), commit `a50ff60`).
This build reused earlier output for modules that had not changed. The full build before it had
2,010 modules and one failure
([run](https://github.com/ghgit/gln-gaussian-core/actions/runs/52879903293)).

A text comparison with `main` (`tools/port/compare_decls.py`) covered 36,183 declarations. No
theorem statement differs. 24 definitions, structures or instances do: 18 only in a proof inside
them, and 6 in ways explained in `PORTING.md`.

Still to do: a build from scratch, the axiom audit, `leanchecker`, `nanoda` and the comparator.

**Build from scratch and axiom audit: passed**
([run](https://github.com/ghgit/gln-gaussian-core/actions/runs/52880885379), commit `a50ff60`,
no earlier build output reused except prebuilt Mathlib). All 2,016 modules in 48 minutes, peak
memory 3.6 GiB. The six key theorems depend only on `propext`, `Classical.choice` and
`Quot.sound`.

**Independent checks of the 4.37.1 port: all passed.** They used the compiled modules saved by
the build from scratch, with the checkers that ship with Lean 4.37.1.

| Check | Result |
|---|---|
| `leanchecker` ([run](https://github.com/ghgit/gln-gaussian-core/actions/runs/52887409095)) | All 2,016 modules and the audit file: `Foundations` 1,121 in 2,366 s, `RationalPoints` 759 in 2,818 s, the rest 137 in 443 s |
| `nanoda`, six key theorems and all they depend on ([same run](https://github.com/ghgit/gln-gaussian-core/actions/runs/52887409095)) | 183,546 declarations, no errors, 3 min 14 s, 3.1 GiB |
| Comparator, Riemann hypothesis only ([run](https://github.com/ghgit/gln-gaussian-core/actions/runs/52887960450)) | Same statement as `ChallengeRiemann.lean`; accepted by `nanoda` and Lean's kernel; 8 min 49 s |

The first run is marked failed because its comparator job could not find `nanoda_bin`, a mistake
in the workflow; no proof was checked in that job. The second run is the corrected one. Its
self-test accepted a correct proof and rejected a wrong statement and an extra axiom.

The comparator's documentation recommends starting with no `.lake` folder. These runs restored
the saved build instead, after removing any compiled copy of the challenge and solution files.

**Pull request 1 (trimmed `Challenge.lean`) on the branch `test/pr-1`, Lean 4.34.1: all checks
passed.** It is not merged. The proposed `Challenge.lean`, `CoreSolution.lean`,
`comparator.json` and `selection-manifest.json` were tested unchanged; we edited the scripts,
their tests and the guide.

| Check | Result |
|---|---|
| Core build ([run](https://github.com/ghgit/gln-gaussian-core/actions/runs/52888652007)) | Passed, 1 h 57 min |
| Comparator, 46 targets: 5 main statements and 41 helpers ([run](https://github.com/ghgit/gln-gaussian-core/actions/runs/52958878595), commit `abc475a`) | Accepted by `nanoda` and Lean's kernel; 23 min 48 s, 11.1 GiB |
| Generating the files again from the original ([run](https://github.com/ghgit/gln-gaussian-core/actions/runs/52959485393), commit `dcf08e7`) | `Challenge.lean`, `comparator.json` and the manifest all identical; script tests passed |

A first attempt at the last check ([run](https://github.com/ghgit/gln-gaussian-core/actions/runs/52958922374)) failed on a mistake in our job, before
comparing anything.

**Pull request 2 merged (2026-12-31).** By nickfast2025. `tools/port/status.py` counted modules
that an interrupted build never reached as built. It now compares its count with the build's own
summary and reports "unknown" when the build stopped early or the two disagree. Its Python was
read line by line first. In Actions
([run](https://github.com/ghgit/gln-gaussian-core/actions/runs/52963758120)) its three tests
passed, the old script failed them (11 failures), and the counts were right on the real source
tree. The progress figures recorded above are unchanged; the contributor reports that two early
interrupted runs would now show as unknown.

**Pull request 1 merged (2026-12-31).** By ama-newt-bot. Its `Challenge.lean` was first renamed
to `ChallengeCore.lean`, because it covers only the core; the contents did not change. Both checks
were run again with the new name, on `test/pr-1` at commit `4d00572`:

| Check | Result |
|---|---|
| Comparator, Riemann hypothesis ([run](https://github.com/ghgit/gln-gaussian-core/actions/runs/52963633950)) | Accepted, 9 min 58 s |
| Comparator, 46 targets ([same run](https://github.com/ghgit/gln-gaussian-core/actions/runs/52963633950)) | Accepted by `nanoda` and Lean's kernel; 24 min 50 s, 11.1 GiB |
| Generating the files again ([run](https://github.com/ghgit/gln-gaussian-core/actions/runs/52963637472)) | All three identical; script tests passed |

The merge has the tested files, without the job that generates them again, which stays on
`test/pr-1`. Left out of the merge: the author's run logs, review comment file and comparator
shell script. The 46-target check has not been run on the Lean 4.37.1 port.

**The 46-target check on the Lean 4.37.1 port: passed (2026-12-31).** `main` was merged into
`lean-v4.37.1` first; no core source file changed. `ChallengeCore.lean` needed edits to 16 lines
to compile, with no statement changed (`PORTING.md`, section 14).

| Step | Result |
|---|---|
| First compile ([run](https://github.com/ghgit/gln-gaussian-core/actions/runs/53002237421)) | Failed; stopped at 100 errors, from about ten places |
| Second compile ([run](https://github.com/ghgit/gln-gaussian-core/actions/runs/53002822889)) | Failed; one error |
| Target list ([run](https://github.com/ghgit/gln-gaussian-core/actions/runs/53003751694)) | The same 41 helpers as on 4.34.1; every definition compared is identical |
| Comparator ([run](https://github.com/ghgit/gln-gaussian-core/actions/runs/53004561388)) | Riemann hypothesis accepted. `ChallengeCore.lean` stopped on an internal Lean error, before anything was compared |
| Target list again, commit `4249c1e` ([run](https://github.com/ghgit/gln-gaussian-core/actions/runs/53006891822)) | Same result, now also stopping on internal errors |
| Comparator again, commit `4249c1e` ([run](https://github.com/ghgit/gln-gaussian-core/actions/runs/53006895269)) | **Accepted by `nanoda` and Lean's kernel:** Riemann hypothesis in 7 min 14 s; the 46 targets in 17 min 34 s, 5.1 GiB |

The internal error came from a command in `ChallengeCore.lean` that clears Lean's caches: Lean
4.37 wants one of those writes marked. It had appeared in the two builds before and was missed.
