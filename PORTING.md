# Port to Lean 4.37.1

This branch moves the core from Lean 4.34.1 to 4.37.1. The unmodified original is on `main`.

| | `main` | This branch |
|---|---|---|
| Lean | 4.34.1 | 4.37.1 |
| Mathlib | `d13f23b723b8a846827a245b89c10fc7d3f11612` (`v4.34.1`) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` (`v4.37.1`) |

Definitions and theorem statements are not changed without review. Each source edit is
listed below with its reason, and the edited file carries a change notice.

## Build configuration

- `lean-toolchain`, the Mathlib revision in `lakefile.toml`, and `lake-manifest.json`. The
  manifest's other packages are the ones pinned by Mathlib's own `v4.37.1` manifest.

## Source changes

None so far.
