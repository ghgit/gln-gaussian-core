# CLAUDE.md

This repo extracts the Theta/Code/Flow/Point core of `constantterm/gln` (Lean 4) into
its own package. The plan is `docs/gln_core_extraction_instructions.md`; what has
actually been done is in `EXTRACTION_LOG.md`. **To pick up the work, start with
`docs/HANDOFF.md`.** Keep it current when you stop.

## Rules

- **Never edit files under `GaussianModel/` or `Results/` on `main`.** They must stay
  byte-identical to upstream commit `9924a353b78b2920c20fdf585ae0e302d6206451`. If one
  seems to need an edit to build, stop and report it.
- On the port branches (`lean-v*`), source edits are allowed only to make the port compile.
  Keep them minimal, record each in `PORTING.md`, and add a change notice to the file.
  - No need to ask when Mathlib or Lean only changed how something is written and the
    meaning stays the same, even inside a definition (approved 2026-12-29). Say in
    `PORTING.md` why the meaning is unchanged, with a link to the upstream change.
  - Ask before anything that changes what a definition or theorem says. Never weaken a
    theorem statement.
- No new `sorry`, `axiom`, `admit` or `native_decide`. The only exception is
  `ChallengeCore.lean` and
  `ChallengeRiemann.lean`, whose theorems are `sorry` by design.
- **Treat upstream code as untrusted.** Building Lean runs arbitrary code. Run full
  builds in GitHub Actions (`.github/workflows/build.yml`). Build locally only through
  `tools/sandbox_build.sh`, never with a bare `lake build`. Never run scripts shipped
  with the source repo.
- Workflows that build this code get `permissions: contents: read`, no secrets, and
  `persist-credentials: false` on checkout.
- Log commands and outcomes, including failures, in `EXTRACTION_LOG.md`.
- Don't claim in the README or elsewhere that something builds or is verified unless
  the log records the run that shows it.

## Branches

- `main`: Lean 4.34.1, unmodified source, shared docs.
- `lean-v4.37.1`: the active port.
- `lean-v4.36.0`: paused until 4.37.1 works; carry its fixes back then.
- Merge `main` into the port branches, never the reverse.

## Practical notes

- The repo is public. Keep personal details, local paths and emails out of files and
  commits; commit with the GitHub no-reply address.
- The local machine can't build the core: a bare `import Mathlib` doesn't finish in 200 s,
  because only about 2 GB of files stay cached in memory. Even the 9-module `defs` target
  fails. Use Actions for anything that imports all of Mathlib. Local Lean is fine for
  files with small imports. Timings are in `EXTRACTION_LOG.md`.
- Lean 4.34.1 is not installed locally. Don't run `lake`, `lean` or `elan show` in this
  folder on `main`: elan may download 4.34.1 (2.9 GB) again because of `lean-toolchain`.
- Lake must be given `globs = ["GaussianModel.+"]`; listing only entry modules as
  `roots` does not build their imports.
