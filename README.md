# gln-gaussian-core

A self-contained extraction of the "Gaussian core" (the definitions of **Theta**,
**Code**, **Flow** and **Point**, and the results built directly on them) from the
anonymous Lean 4 library [`constantterm/gln`](https://github.com/constantterm/gln).

The aim is a package small enough to build, axiom-check and read without the rest
of the original library, which is about 18 million lines.

> **Status: builds and passes machine checking on Lean 4.34.1.** All 2,016 modules are
> identical to the original, and the key theorems use only Lean's three standard axioms.
> - `leanchecker` accepts every module.
> - `nanoda`, an independent checker, accepts the six key theorems and all they depend on.
> - The comparator confirms that the Riemann hypothesis theorem proves exactly the statement
>   written using only Mathlib ([ChallengeRiemann.lean](ChallengeRiemann.lean)).
> - The comparator also confirms the core's five main statements and 41 helper lemmas against
>   [ChallengeCore.lean](ChallengeCore.lean), which gives the definitions they need in one file.
>
> **A port to Lean 4.37.1 is complete and passes the same checks, except the last one, which
> has not been run on it.** It is on the
> [`lean-v4.37.1`](https://github.com/ghgit/gln-gaussian-core/tree/lean-v4.37.1) branch,
> tagged [`port-lean-v4.37.1`](https://github.com/ghgit/gln-gaussian-core/tree/port-lean-v4.37.1).
> Some source files had to be edited for the newer Lean and Mathlib, so they are not identical
> to the original, but no theorem statement was changed. Every edit is explained in
> [PORTING.md](https://github.com/ghgit/gln-gaussian-core/blob/lean-v4.37.1/PORTING.md).
>
> On both versions, these are automated checks. The core's own definitions have not been
> reviewed. Details are in [EXTRACTION_LOG.md](EXTRACTION_LOG.md).

## Provenance

| | |
|---|---|
| Source | https://github.com/constantterm/gln |
| Pinned commit | `9924a353b78b2920c20fdf585ae0e302d6206451` |
| License | Apache-2.0 (see [LICENSE](LICENSE) and [NOTICE](NOTICE)) |
| Independent check of the full library | https://math.mit.edu/~drew/gln/ |

This repository is not affiliated with the original author.

## Branches

| Branch | Lean | Mathlib | Contents |
|---|---|---|---|
| `main` | 4.34.1 | `v4.34.1` (`d13f23b7`) | Source files byte-for-byte identical to the original |
| [`lean-v4.37.1`](https://github.com/ghgit/gln-gaussian-core/tree/lean-v4.37.1) | 4.37.1 | `v4.37.1` (`58f6e1ab`) | Port; builds and passes the same checks, except the comparator against `ChallengeCore.lean`. Changes to source files are listed in `PORTING.md` |
| [`lean-v4.36.0`](https://github.com/ghgit/gln-gaussian-core/tree/lean-v4.36.0) (paused) | 4.36.0 | `v4.36.0` (`fc4f59e5`) | Port, to resume next |

## Contents

The whole-core and Riemann hypothesis rows are measured; the others are estimates from the plan.

| Piece | Modules | Lines |
|---|---|---|
| Core definitions | 9 | ~1,100 |
| Model exists (`hardExampleExists`) | 1,140 | ~148,000 |
| Riemann hypothesis for ζ from Codes (`Main.riemann`) | 649 | 89,110 |
| Points ⇄ zeros, plus existence (`Points.main`) | 1,954 | ~248,000 |
| **Whole core** (the pieces overlap) | **2,016** | **254,486** |

Two things that are easy to misread:

- **The Riemann hypothesis piece does not use the `Theta` structure or the model.** It
  imports no module that defines `Integers.Theta`, `Hard`, `HardExampleExists` or
  `ScalarsExist`; it builds the codes it needs directly. It does use a *namespace* called
  `GaussianFoundations.Theta`, which is where those codes are built.
- **This package is an import closure, not a whole folder.** The original
  `GaussianModel/Foundations` folder has 2,161 files and about 272,000 lines. Only 1,121 of
  those files (about 146,000 lines) are needed here.

### `ChallengeCore.lean`

This file states the core's main results on top of Mathlib alone. It is 6,798 lines: 104 blocks
copied from the original library's `Challenge.lean`, some definitions copied from three core
files because the original leaves them out, and the five main statements. Those five and 39
helper lemmas have `sorry` in place of a proof, by design; the comparator checks them against the
real proofs, through `CoreSolution.lean`. The file covers **only the Gaussian core**, not the original
library's other results. Contributed by ama-newt-bot in
[#1](https://github.com/ghgit/gln-gaussian-core/pull/1); the
[guide](docs/phase6_heavy_runner.md) explains how it is generated and checked.

## What a successful check would and would not show

- It would show that the proofs are valid *for these definitions*. It would not show
  that the definitions mean what their names suggest; that takes human reading, which
  [ChallengeCore.lean](ChallengeCore.lean) is meant to make practical.
- The model is built with ultrafilters, so it is non-constructive. The Riemann hypothesis
  proof does not use the model, but it uses ultrafilters in its own constructions.
- The original library's abc and Langlands results are **not** in this package.

## Documentation

- [A motivated explanation of the definitions](docs/A_motivated_explanation_of_the_definitions_at_the_core_of_the_gln_formalization.pdf) (PDF, unsigned draft; [TeX source](docs/A_motivated_explanation_of_the_definitions_at_the_core_of_the_gln_formalization.tar.gz))
- [Extraction plan](docs/gln_core_extraction_instructions.md)
- [Extraction log](EXTRACTION_LOG.md)

## Building

You need [elan](https://github.com/leanprover/elan), about 30 GB of free disk and, going by
our runs, a machine with 16 GB of RAM. Building Lean code runs code from the source, so use
a sandbox or a disposable machine.

```bash
lake exe cache get                      # prebuilt Mathlib
lake build GaussianCore ResultsCore     # about 2 hours on 4 CPUs
lake build CoreAudit                    # prints the axioms each key theorem uses
```

On GitHub, run the **Build** workflow, then **Recheck proofs**.
