# Port to Lean 4.37.1

This branch moves the core from Lean 4.34.1 to 4.37.1. The unmodified original is on `main`.

| | `main` | This branch |
|---|---|---|
| Lean | 4.34.1 | 4.37.1 |
| Mathlib | `d13f23b723b8a846827a245b89c10fc7d3f11612` (`v4.34.1`) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` (`v4.37.1`) |

**Status: complete.** It builds from scratch and passes the axiom audit, `leanchecker`, `nanoda`
and the comparator, both for the Riemann hypothesis theorem and for the 46 targets of
`ChallengeCore.lean`. The runs are listed in the
[README](README.md) and `EXTRACTION_LOG.md`.

Definitions and theorem statements are not changed without review. Each source edit is
listed below with its reason, and the edited file carries a change notice.

## Build configuration

- `lean-toolchain`, the Mathlib revision in `lakefile.toml`, and `lake-manifest.json`. The
  manifest's other packages are the ones pinned by Mathlib's own `v4.37.1` manifest.

- `maxHeartbeats` raised from the default 200,000 to 1,000,000 for `GaussianCore`. In the
  first full build, 12 of the 52 failing files failed only by running out of heartbeats. The
  setting limits how long Lean may work on a proof; it does not affect what is accepted.

- `allowNonModules = true`. The core doesn't use Lean's module system, so Lake warned about
  each file importing Mathlib and repeated the warning for every transitive import. One module
  printed 113,568 of them, and Lake crashed. This is Lake's own opt-out.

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

### 2. Proof repairs, round 1 (40 files)

All of these are inside proofs. No definition or theorem statement changes. See the commit
"Port: proof repairs, round 1" for each edit.

| Upstream change | Fix |
|---|---|
| `Set` is now a structure ([#41506](https://github.com/leanprover-community/mathlib4/pull/41506)), so Lean no longer infers a set from a bare predicate | Name the set explicitly, or limit how deep `convert` goes with `using` |
| `Matrix.one_apply` and `Matrix.mul_apply` are protected | Write the full name |
| `AddSubgroup.dense_or_cyclic` and `cyclic_of_isolated_zero` return `IsAddCyclic` | Derive the old "multiples of `a`" form |
| `Ideal.absNorm` is no longer the cardinality by definition | Rewrite with `Ideal.absNorm_eq_natCard` |
| `FreeAddMonoid` is a structure | Prove countability through `toList` |
| `ContinuousLinearMap.smulRightL` takes more explicit arguments | Supply them |
| `Polynomial.coeff_monomial` states equality of functions | Use `coeff_monomial_apply` |
| `Real.exp_nat_mul` renamed, arguments reordered | Use `exp_natCast_mul` |
| `AlgHom` has an extra field with a default value | Build it with named fields |
| `Sym2` induction case renamed from `h` to `mk` | Rename |
| Changed unification or `simp` results | Give the intermediate goal or implicit argument explicitly |

### 3. Proof repairs, round 2 (10 files)

All inside proofs. These files ran out of heartbeats even with the larger limit: with some
arguments left for Lean to infer, it unfolded real or complex arithmetic while matching
terms. The fix is to give the argument, or the continuity proof, explicitly. The larger
limit was enough on its own for `EulerFactors.lean` and `GramMatrix.lean`. In
`VerticalIntegrals.lean`, a local definition is replaced by an opaque function with a
defining equation, so that Lean stops expanding it.

### 4. Proof repairs, round 3 (7 files)

All inside proofs, or in private helper lemmas used by them. `Moves.lean` needed its side
goals reordered, and `Admissible.lean` a different `simp` set. The other five timed out:
`ConvexDuality`, `LatticeBuilding`, `Density`, `Moments` and `VerticalIntegrals`. In
`LatticeBuilding.lean`, three proof fields of the `Building (Lim α)` instance moved into
private lemmas; its data fields (`vl`, `tw`) are unchanged.

**Pattern to check first when a proof times out.** Lean may be matching a statement such as
`Integrable ?f` or `ContinuousOn ?f` before it knows the function. When the match fails, it
unfolds measures, filters and `Set` membership, which can take minutes. State the fact in
full with `have` first, then use it. `set_option trace.profiler true` shows where the time
goes.

### 5. Repairs, round 4 (28 files)

| Upstream change | Fix |
|---|---|
| `Set` is a structure; `convert` descends into it | `using 1`, or name the set |
| `Matrix.one_apply` and `Matrix.mul_apply` are protected | Write the full name |
| `Ideal.absNorm` is no longer the cardinality by definition | `Ideal.absNorm_eq_natCard`; `frob_iff` is now proved by it instead of by `rfl` |
| `dense_or_cyclic` returns `IsAddCyclic` | Derive the old form |
| `MemLp.indicator` takes a null-measurable set | `nullMeasurableSet_Iic` |
| `Set` inclusions have their own "eventually" relation | `eventuallySubset` |
| `mem_sup_right` is ambiguous | `Submodule.mem_sup_right` |
| Lean unfolds real arithmetic, `Set.indicator` or suprema while matching | State the goal or the fact in full; try the simple case first |

**One of these touches a definition; meaning unchanged.** `onto` in `Ideles/Main.lean`
packages the map `toFlow K : Class K ≃ₜ* flow K` as a homomorphism. Lean used to insert that
conversion automatically. It is now written as `(toFlow K).toContinuousMonoidHom`, which is
the same function, and the surrounding facts still hold by `rfl`. All other edits are inside
proofs or private helper lemmas.

- Mathlib removed the automatic conversion in [#46439](https://github.com/leanprover-community/mathlib4/pull/46439), which made this same edit
  to its own definitions, such as `ContinuousMulEquiv.toProfiniteGrpIso`.
- Others did the same:
  [TauCeti](https://github.com/TauCetiProject/TauCeti/commit/a902a033f1a28b2ffdb026083f09cf49c24b80f6)
  (for example in `GroupTheory/Amenable/Basic.lean`).

### 6. Repairs, round 5 (36 files)

Mostly the causes listed above (sets, matrix lemma names, terms Lean has to guess). New ones:

| Upstream change | Fix |
|---|---|
| `given` is a specification keyword in Lean 4.37 | Write `(given)` where it is an argument |
| `PMF.uniformOfFintype` now builds a measure from a finset | Build the same uniform distribution with `PMF.ofFintype` |
| `Matrix.rank` is no longer the rank of `mulVecLin` by definition | `Matrix.finrank_range_mulVecLin` |
| `LFun.up` is ambiguous with `Set.up` | Write `LFun.up` |
| `Finsupp.single_apply` and `AddMonoidAlgebra` coefficients compare indices the other way round | Split on equality, or `eq_comm` |

**One of these touches a definition; meaning unchanged.** In `Statement/Codes.lean`, the
structure `Classes` has a field named `given`. Two later fields use it as an argument, and
now write `(given)`. The parentheses only affect parsing.

- Lean reserved the word in signatures in
  [#14825](https://github.com/leanprover/lean4/pull/14825).
- Others hit the same problem:
  [Nerodia, in downstream-lean4](https://github.com/leanprover/downstream-lean4/commit/93f75da51f2a177dc25b40e5172834cd6eedc353)
  escaped an argument of that name as `«given»`. That is another way to write the same name.

### 7. Repairs, round 6 (41 files)

Mostly the causes listed above: sets and predicates to name, `eventuallySubset`, matrix lemma
names, `(given ...)`, and statements to give in full so that Lean doesn't unfold real
arithmetic. New ones:

| Upstream change | Fix |
|---|---|
| `SeminormedAddGroup.toContinuousENorm` was merged into `toESeminormedAddMonoid` | Use the new path (see below) |
| `Polynomial.coeff` is no longer a constant, and its values are finitely supported functions | Write `q.coeff n`; simplify with `Finsupp.single_apply` |
| `Nat.case_strong_induction_on` cases are named `zero` and `succ` | Rename |
| `Finsupp.mapDomain_congr` also takes an equality of the two functions being mapped | Supply `rfl` |
| `Lin.Map.mul_apply` is ambiguous with Mathlib's `mul_apply` | Write the full name |
| `continuous_add_left` renamed | `continuous_const_add` |

**Two of these touch definitions; meaning unchanged.**

- `RationalPoints/TestFunctions/ClassesAndDivisors.lean` defines the extended norm on complex
  matrices. It was `SeminormedAddGroup.toContinuousENorm` and is now
  `SeminormedAddGroup.toESeminormedAddMonoid.toContinuousENorm`. Mathlib removed the first
  instance and builds the second from the same norm with the same continuity proof. The
  extra fields of the larger structure are proofs and the existing addition on matrices.
  - Mathlib replaced the instance in [#43172](https://github.com/leanprover-community/mathlib4/pull/43172).
  - Others did the same: TauCeti had the
    [same expression](https://github.com/TauCetiProject/TauCeti/pull/5745) for the extended norm on real symmetric matrices, and
    [changed it](https://github.com/TauCetiProject/TauCeti/commit/1f9b4414105d86e487a4ac4c3d3397076a44d0d2) to
    `ESeminormedAddMonoid.toContinuousENorm`, leaving Lean to find the first step. It writes
    [the full path](https://github.com/TauCetiProject/TauCeti/commit/8a39203840796a3b4d02667bbd86b4e4a4a762d8), as here, for
    operators.
- `Foundations/CodesAndCurves/Divisors/Defs.lean`: two fields of the structure `Spread` now
  write `(given P a)`. The parentheses only affect parsing. The cause, and the other project
  that hit it, are the same as for `Classes` in section 6.

### 8. Repairs, round 7 (45 files)

All inside proofs. Mostly the causes listed above. New ones:

| Upstream change | Fix |
|---|---|
| `Matrix.rank` is defined through the column rank | Convert with `Matrix.finrank_range_mulVecLin` instead of unfolding |
| Equality "almost everywhere" of sets is stated with `↔` | Give an `Iff`; drop `propext` |
| `Nat.pow_pred_clog_lt_self` no longer asks for `1 < b` and takes `b` explicitly | Pass the base |
| Continuity on `NNReal` is no longer that of a subtype by definition | `Measurable.real_toNNReal` |
| `rw` leaves a local definition as `have` | `dsimp only` before rewriting further |

Three timeouts came from Lean matching a term before it knew the function, with the time
spent unfolding integrals: a `▸` in `Graphs/Boxes/Main.lean`, a composition with `Prod.swap`
in `Motives/FlagGeometry/Moments.lean`, and a congruence in `Zeros/RiemannZeta/XiFunction.lean`.
Each is now stated in full first.

### 9. Repairs, round 8 (27 files)

All edits are inside proofs. New causes:

| Upstream change | Fix |
|---|---|
| `Module.Baer.of_divisible` deprecated; `ℚ` no longer has the instance it needs | `Module.Baer.of_isDivisibleBy` |
| `injective_pair_iff_ne` exists both at the root and in `Matrix` | Write `_root_.injective_pair_iff_ne` |
| `LinearIndependent.rank_matrix` no longer matches the rank of `mulVecLin` | Go through `Matrix.finrank_range_mulVecLin` |
| An equivalence is not converted to `→ₜ*` automatically | `.toContinuousMonoidHom` |

### 10. Repairs, round 9 (15 files)

All inside proofs. Mostly the causes listed above. New ones:

| Upstream change | Fix |
|---|---|
| `PMF.uniformOfFinset` is replaced by the measure `Measure.uniformOfFinset`, with the same values | Use the measure, and prove it is a probability measure |

Two more timeouts came from `congrArg _` and from arguments left for Lean to work out while
it compared large expressions.

### 11. Repairs, round 10 (12 files)

All inside proofs. Mostly the causes listed above, and mostly timeouts:

- `fun_prop` can spend minutes checking whether one function is another that looks similar
  (`Restriction/Piece.lean`, `SquareVolumes/HodgeInequality.lean`). Continuity is now proved
  term by term there.
- `rw` with an induction hypothesis tried to match it against a similar term first
  (`Configurations/Bonds.lean`). The step is now an explicit `congrArg₂`.
- An anonymous constructor inside an argument is worked out late, so Lean compares large
  expressions before it knows the value (`Poincare/WidthBounds.lean`, and
  `Poincare/BellInequalityValue.lean` in round 9). The result is now stated first with every
  value given.

### 12. Repairs, rounds 11 and 12 (10 files)

All inside proofs, with the causes listed above: sets, functions or values to name, `convert`
going into a set, and statements to give in full so that Lean doesn't unfold real arithmetic.

### 13. Last file, and a comparison with the original

`Isotropic/Powers/Pairing.lean` needed two sets named, inside a proof.

`tools/port/compare_decls.py` compares every declaration's text with `main`, leaving out the
proofs of theorems. Over 2,016 files and 36,183 declarations:

- **No theorem statement differs.**
- Four private helper lemmas were added: one in `ArtinReciprocity/FrobeniusArtinMap.lean` and
  three in `Cube/Centre/LatticeBuilding.lean`.
- 24 definitions, structures or instances differ. In 18 of them only a proof inside the
  definition changed. The other six are explained above: the two uses of
  `PartialOrder.ofSetLike` (section 1), `onto` (5), `Classes` (6), and the matrix norm and
  `Spread` (7).

This compares text. Where Mathlib or Lean changed the meaning of something the core uses, the
text here would look the same; the sections above list the changes that were noticed.

### 14. `ChallengeCore.lean`

This file is not part of the core. It restates the core's main results on top of Mathlib alone,
and came from `main` after the port was finished. It needed edits to 16 lines. No statement
changed.

Three kinds of edit touch definitions; meaning unchanged.

- **`instPartialOrder`** has the edit of section 1.
- **Five algebra homomorphisms** (`σA`, `φA`, `ainfToWittTilt`, `σW`, `φW`) were built as `⟨f, h⟩`
  and are now `{ toRingHom := f, commutes' := h }`. The structure has a new field, which Lean fills
  in from the other two.
  - Mathlib added the field in [#46255](https://github.com/leanprover-community/mathlib4/pull/46255).
  - Others did the same: [TauCeti](https://github.com/TauCetiProject/TauCeti/commit/a902a033f1a28b2ffdb026083f09cf49c24b80f6)
    (for example in `HopfIdeal/Quotient/Kernel/Epi.lean`).
- **`TensorAinfIdeal`** is the image of an ideal under `includeRight`. The map is now written
  `includeRight.toRingHom`, the same function seen as a ring homomorphism.
  - Mathlib made `Ideal.map` take a ring homomorphism in [#46278](https://github.com/leanprover-community/mathlib4/pull/46278), and changed its own
    uses to match.
  - Others did the same: [TauCeti](https://github.com/TauCetiProject/TauCeti/commit/c7c4564a2d2b8569c6b0b754ab2de02515355909)
    writes the map in the ways Mathlib offers, `includeRightRingHom` or `RingHomClass.toRingHom`.

These are inside proofs: full names for `Matrix.one_apply`, `Matrix.mul_apply`,
`Ideal.mem_sup_left` and `Ideal.mem_sup_right`, one more `.toRingHom`, and a leftover `rfl`.

One edit is to a helper command, `new_file`, which clears three of Lean's caches between blocks.
Clearing the `casesOn` cache is now marked `(log := .unlogged)`, as in Lean's own
[write to it](https://github.com/leanprover/lean4/blob/v4.37.1/src/Lean/Meta/Constructions/SparseCasesOn.lean#L138).
Without the mark Lean printed an internal error and carried on, but the comparator stops on one.

On `main` this file can be generated again from the original and compared. Here it is an edited
copy, so the scripts that generate it don't apply. What ties it to the core is the comparator, which passed
([run](https://github.com/ghgit/gln-gaussian-core/actions/runs/53006895269)): the definitions the
main statements rely on are identical in both, and the proofs are accepted.
