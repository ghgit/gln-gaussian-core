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

- `maxHeartbeats` raised from the default 200,000 to 1,000,000 for `GaussianCore`. In the
  first full build, 12 of the 52 failing files failed only by running out of heartbeats. The
  setting limits how long Lean may work on a proof; it does not affect what is accepted.

## Source changes

Every edited file starts with a one-line change notice.

### 1. `PartialOrder.ofSetLike` takes one explicit argument

| File | Before | After |
|---|---|---|
| `Foundations/LinearAlgebra/Basic.lean` | `.ofSetLike (L.Sub ι) (ι → L.M)` | `.ofSetLike (L.Sub ι)` |
| `Foundations/CategoriesAndStructures/CategoryOfStructure/SymmetricFamilies.lean` | `.ofSetLike (Fam L s) (Vec L s)` | `.ofSetLike (Fam L s)` |

**Touches a definition; meaning unchanged.** The order is still "every element of the first
is in the second". The element type is now inferred from the `SetLike` instance.

- Mathlib made the argument implicit in
  [#42705](https://github.com/leanprover-community/mathlib4/pull/42705), which made this
  same edit to its own instances.
- Others did the same:
  [cslib](https://github.com/leanprover/downstream-lean4/pull/86),
  [Mathematics in Lean](https://github.com/leanprover-community/mathematics_in_lean/pull/24),
  [TauCeti](https://github.com/TauCetiProject/TauCeti/pull/8856).
