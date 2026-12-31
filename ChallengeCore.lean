/- Modified from the file of the same name on `main` for Lean 4.37.1; see PORTING.md. -/
import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option linter.all false

section
open Lean Meta
open private Match.matcherExt from Lean.Meta.Match.Match
open private sparseCasesOnCacheExt from Lean.Meta.Constructions.SparseCasesOn

elab "new_file" m:(ppSpace ident)? : command => do
  if let some m := m then modifyEnv (·.setMainModule m.getId)
  modifyEnv (auxLemmasExt.setState · {})
  modifyEnv (Match.matcherExt.setState · {})
  modifyEnv (sparseCasesOnCacheExt.setState (log := .unlogged) · {})
end

section
new_file
set_option autoImplicit true
set_option maxSynthPendingDepth 1

open NumberField IsDedekindDomain Matrix

noncomputable section

namespace AdelicSymplecticBasics

variable (F : Type) [Field F] [NumberField F] [IsTotallyReal F]

abbrev Pl := HeightOneSpectrum (𝓞 F)

abbrev Fv (v : Pl F) := v.adicCompletion F

end AdelicSymplecticBasics

end
end

section
new_file
set_option autoImplicit true
set_option maxSynthPendingDepth 1

open Complex MeasureTheory MvPolynomial

namespace LocalFactorsTheory

def IsLaurentPolynomialInPower (q : ℝ) (f : ℂ → ℂ) : Prop :=
  ∃ (P : Polynomial ℂ) (N : ℕ), ∀ s, f s * ((q : ℂ) ^ s) ^ N = P.eval ((q : ℂ) ^ s)

end LocalFactorsTheory

end

section
new_file
set_option autoImplicit true
set_option maxSynthPendingDepth 1

open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open scoped RestrictedProduct
set_option linter.unusedSectionVars false

noncomputable section

namespace SymplecticTransfer

open AdelicSymplecticBasics

section gen

variable {A : Type} [CommRing A] {n : ℕ}

instance (priority := high) glMeas {ι : Type} [Fintype ι] [DecidableEq ι] [TopologicalSpace A] :
    MeasurableSpace (GL ι A) := borel _

def normalizedHaar (H : Type) [Group H] [TopologicalSpace H] [MeasurableSpace H] (B : Set H) : Measure H :=
  Classical.epsilon fun μ : Measure H => μ.IsHaarMeasure ∧ μ B = 1

def normalizedAddHaar (H : Type) [AddGroup H] [TopologicalSpace H] [MeasurableSpace H] (B : Set H) : Measure H :=
  Classical.epsilon fun μ : Measure H => μ.IsAddHaarMeasure ∧ μ B = 1

def dg (t : Fin n → Aˣ) : GL (Fin n) A :=
  ⟨diagonal fun i => (t i).val, diagonal fun i => ((t i)⁻¹).val, by simp, by simp⟩

def Rad {ι : Type} [DecidableEq ι] (wt : ι → ℤ) (g : Matrix ι ι A) : Prop :=
  ∀ a b, wt a ≤ wt b → g a b = (1 : Matrix ι ι A) a b

def unipotentRadicalGL {ι : Type} [Fintype ι] [DecidableEq ι] (wt : ι → ℤ) (A : Type) [CommRing A] :
    Subgroup (GL ι A) := Subgroup.closure {g | Rad wt g.val}

def supA {ι : Type} [Fintype ι] [LinearOrder ι] (u : Matrix ι ι A) : A :=
  open Classical in ∑ i, ∑ j, if i ⋖ j then u i j else 0

def eA (n : ℕ) (A : Type) [CommRing A] : Fin n → A := fun i => if (i : ℕ) + 1 = n then 1 else 0

def UniT {ι : Type} [Fintype ι] [LinearOrder ι] (u : GL ι A) : Prop :=
  ∀ i j, j ≤ i → u.val i j = (1 : Matrix ι ι A) i j

def starGL (a : GL (Fin n) A) : GL (Fin n) A :=
  ⟨(a⁻¹).valᵀ.submatrix Fin.rev Fin.rev, a.valᵀ.submatrix Fin.rev Fin.rev,
    by
      refine (submatrix_mul_equiv _ _ Fin.rev Fin.revPerm Fin.rev).trans ?_
      rw [← Matrix.transpose_mul]; simp [submatrix_one_equiv Fin.revPerm, ← Fin.revPerm_apply]; exact submatrix_one_equiv Fin.revPerm,
    by
      refine (submatrix_mul_equiv _ _ Fin.rev Fin.revPerm Fin.rev).trans ?_
      rw [← Matrix.transpose_mul]; simp [submatrix_one_equiv Fin.revPerm, ← Fin.revPerm_apply]; exact submatrix_one_equiv Fin.revPerm⟩

end gen

section rep

variable {H : Type} [Group H] [TopologicalSpace H] {V : Type} [AddCommGroup V] [Module ℂ V]

def Smooth (π : Representation ℂ H V) : Prop := ∀ ξ, IsOpen {h | π h ξ = ξ}

def Irred (π : Representation ℂ H V) : Prop := Nontrivial V ∧
  ∀ W : Submodule ℂ V, (∀ h, ∀ ξ ∈ W, π h ξ ∈ W) → W = ⊥ ∨ W = ⊤

def Admis (π : Representation ℂ H V) : Prop := Smooth π ∧ ∀ J : Subgroup H, IsOpen (J : Set H) →
  ∃ W : Submodule ℂ V, FiniteDimensional ℂ W ∧ ∀ ξ, (∀ j ∈ J, π j ξ = ξ) → ξ ∈ W

def rt {X : Type} (h : H) (f : H → X) : H → X := fun g => f (g * h)

def IsRightInvariantSpace {X : Type} [AddCommGroup X] [Module ℂ X] (𝒲 : Submodule ℂ (H → X)) : Prop :=
  ∀ h, ∀ f ∈ 𝒲, rt h f ∈ 𝒲

def FSmooth {X : Type} (f : H → X) : Prop := IsOpen {h | rt h f = f}

end rep

section aut

variable {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H]

def IsQ (Γ U : Subgroup H) (ν : Measure U) (E : Set U) : Prop :=
  ν.IsHaarMeasure ∧ IsFundamentalDomain (Γ.subgroupOf U) E ν ∧ ν E = 1 ∧ ∃ K, IsCompact K ∧ E ⊆ K

def Cuspidal (Γ : Subgroup H) (𝒩 : Set (Subgroup H)) (φ : H → ℂ) : Prop :=
  ∀ U ∈ 𝒩, ∀ ν E, IsQ Γ U ν E → ∀ g, ∫ u in E, φ (u.1 * g) ∂ν = 0

def C2 (Γ : Subgroup H) (𝒩 : Set (Subgroup H)) (μ : Measure H) (D : Set H) : Set (H → ℂ) :=
  {φ | Continuous φ ∧ (∀ γ ∈ Γ, ∀ g, φ (γ * g) = φ g) ∧ MemLp φ 2 (μ.restrict D) ∧ Cuspidal Γ 𝒩 φ}

def ClosedInv (Γ : Subgroup H) (𝒩 : Set (Subgroup H)) (μ : Measure H) (D : Set H)
    (σ : Submodule ℂ (H → ℂ)) : Prop := (σ : Set (H → ℂ)) ⊆ C2 Γ 𝒩 μ D ∧ IsRightInvariantSpace σ ∧
  ∀ φ ∈ C2 Γ 𝒩 μ D, (∀ ε : ENNReal, 0 < ε → ∃ φ' ∈ σ, eLpNorm (φ - φ') 2 (μ.restrict D) < ε) → φ ∈ σ

def CuspRep (Γ : Subgroup H) (𝒩 : Set (Subgroup H)) (μ : Measure H) (D : Set H)
    (σ : Submodule ℂ (H → ℂ)) : Prop := ClosedInv Γ 𝒩 μ D σ ∧ σ ≠ ⊥ ∧
  ∀ σ' ≤ σ, ClosedInv Γ 𝒩 μ D σ' → σ' = ⊥ ∨ σ' = σ

structure URep (H : Type) [Group H] [TopologicalSpace H] where
  E : Type
  [nac : NormedAddCommGroup E]
  [innerProductStructure : InnerProductSpace ℂ E]
  [cpl : CompleteSpace E]
  ρ : H →* (E ≃ₗᵢ[ℂ] E)
  cont : ∀ x, Continuous fun g => ρ g x
  nontriv : Nontrivial E
  irr : ∀ W : Submodule ℂ E, IsClosed (W : Set E) → (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤

attribute [instance] URep.nac URep.innerProductStructure URep.cpl

def URep.IsKFiniteVector (σ : URep H) (K : Set H) (u : σ.E) : Prop :=
  FiniteDimensional ℂ (Submodule.span ℂ ((fun k => σ.ρ k u) '' K))

def URep.co (σ : URep H) (u u' : σ.E) (g : H) : ℂ := inner ℂ u' (σ.ρ g u)

end aut

section loc

variable {F : Type} [Field F] [NumberField F] (n : ℕ) (v : Pl F)

instance (priority := high) fvMeas : MeasurableSpace (Fv F v) := borel _

def qv : ℝ := Ideal.absNorm v.asIdeal

def unif : (Fv F v)ˣ := Classical.epsilon fun x => ‖x.val‖ = (qv v)⁻¹

def IsIntegralMatrix₃ {ι κ : Type} (g : Matrix ι κ (Fv F v)) : Prop := ∀ i j, ‖g i j‖ ≤ 1

def IntegralGLSubgroup (ι : Type) [Fintype ι] [DecidableEq ι] : Subgroup (GL ι (Fv F v)) :=
  Subgroup.closure {g | IsIntegralMatrix₃ v g.val ∧ IsIntegralMatrix₃ v (g⁻¹).val}

def tμ (μ : Fin n → ℤ) : GL (Fin n) (Fv F v) := dg fun i => unif v ^ μ i

def SchwartzBruhatSpace : Submodule ℂ ((Fin n → Fv F v) → ℂ) where
  carrier := {Φ | IsLocallyConstant Φ ∧ HasCompactSupport Φ}
  zero_mem' := ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩
  add_mem' := fun a b => ⟨a.1.add b.1, a.2.add b.2⟩
  smul_mem' := fun c _ a => ⟨a.1.comp (c • ·), a.2.smul_left⟩

def integralVectorHaar : Measure (Fin n → Fv F v) := normalizedAddHaar _ {x | ‖x‖ ≤ 1}

end loc

structure Blocks (n : ℕ) where
  r : ℕ
  blk : Fin n → Fin r
  mono : Monotone blk
  surj : Function.Surjective blk

abbrev Blocks.B {n : ℕ} (β : Blocks n) (i : Fin β.r) := {a : Fin n // β.blk a = i}

def Blocks.HasLeviComponent {n : ℕ} (β : Blocks n) {A : Type} [CommRing A] (l : ∀ i, GL (β.B i) A)
    (p : GL (Fin n) A) : Prop := (∀ a b, β.blk b < β.blk a → p.val a b = 0) ∧
  ∀ i (a b : β.B i), p.val a.1 b.1 = (l i).val a b

def Blocks.rho {n : ℕ} (β : Blocks n) (i : Fin β.r) : ℂ :=
  (((Finset.univ.filter fun a => i < β.blk a).card : ℂ) - (Finset.univ.filter fun a => β.blk a < i).card) / 2

def Ind {n : ℕ} (β : Blocks n) {A : Type} [CommRing A] [TopologicalSpace A] (ab : A → ℝ) {Y : Type}
    [AddCommGroup Y] [Module ℂ Y] (ρ : (∀ i, GL (β.B i) A) → Module.End ℂ Y) (z : Fin β.r → ℂ) :
    Set (GL (Fin n) A → Y) := {φ | FSmooth φ ∧ ∀ l p g, β.HasLeviComponent l p →
      φ (p * g) = (∏ i, (ab (l i).val.det : ℂ) ^ (z i + β.rho i)) • ρ l (φ g)}

end SymplecticTransfer

end
end

section
new_file
set_option autoImplicit true
set_option maxSynthPendingDepth 1

open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open scoped RestrictedProduct
set_option linter.unusedSectionVars false

noncomputable section

namespace SymplecticTransfer

open AdelicSymplecticBasics
variable (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) (n : ℕ)
variable {F S0 n}

def IsSubgroupFundamentalDomain {H : Type} [Group H] [MeasurableSpace H] (Γ : Subgroup H) (D : Set H) (μ : Measure H) : Prop :=
  IsFundamentalDomain Γ D μ

end SymplecticTransfer

end
end

section
new_file
set_option autoImplicit true
set_option maxSynthPendingDepth 1

open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false

noncomputable section

namespace SymplecticTransfer

open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {b0 κ : ℝ}

def δnh (v : Pl F) (μ : Fin n → ℤ) : ℝ := ∏ i : Fin n, qv v ^ (-(((n : ℝ) - 1) / 2 - i) * μ i)

end SymplecticTransfer

end
end

section
new_file
set_option autoImplicit true
set_option maxSynthPendingDepth 1

open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false

noncomputable section

namespace SymplecticTransfer

open AdelicSymplecticBasics

section loc

variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}

def Jn (n : ℕ) (A : Type) [CommRing A] : GL (Fin n) A :=
  Classical.epsilon fun g => ∀ i j, g.val i j = if j = i.rev then 1 else 0

end loc

end SymplecticTransfer

end
end

section
new_file
set_option autoImplicit true
set_option maxSynthPendingDepth 1

open NumberField IsDedekindDomain Filter

namespace SymmetricPowerDeduction

structure Loc where
  Irr : Type
  dim : Irr → ℕ
  one : Irr
  dual : Irr → Irr
  ten : Irr → Irr → Multiset Irr
  cu : Irr → Irr
  len : Irr → ℕ
  unr : Irr → Prop
  ev : Irr → ℂ
  q : ℝ
  Linv : Irr → ℂ → ℂ
  eps : Irr → ℂ → ℂ

namespace Loc

variable {l : Loc}

abbrev Par (l : Loc) : Type := Multiset (l.Irr × ℝ)

def tenP (φ ψ : l.Par) : l.Par :=
  φ.bind fun a => ψ.bind fun b => (l.ten a.1 b.1).map fun c => (c, a.2 + b.2)

def dualP (φ : l.Par) : l.Par := φ.map fun a => (l.dual a.1, -a.2)

def parameterDim (φ : l.Par) : ℕ := (φ.map fun a => l.dim a.1).sum

def shift (x : ℝ) (φ : l.Par) : l.Par := φ.map fun a => (a.1, a.2 + x)

noncomputable def sup (φ : l.Par) : l.Par := φ.bind fun a =>
  (Multiset.range (l.len a.1)).map fun j : ℕ => (l.cu a.1, a.2 + (((l.len a.1 : ℝ) - 1) / 2 - j))

noncomputable def ParameterLFactorInv (φ : l.Par) (s : ℂ) : ℂ := (φ.map fun a => l.Linv a.1 (s + a.2)).prod

noncomputable def parameterEpsilon (φ : l.Par) (s : ℂ) : ℂ := (φ.map fun a => l.eps a.1 (s + a.2)).prod

def Unr (φ : l.Par) : Prop := ∀ a ∈ φ, l.unr a.1

noncomputable def sat (φ : l.Par) : Multiset ℂ :=
  φ.map fun a => l.ev a.1 * (l.q : ℂ) ^ (-(a.2 : ℂ))

def ZelevinskySegmentPrecedes (a b : l.Irr × ℝ) : Prop := l.cu a.1 = l.cu b.1 ∧ ∃ k : ℕ, 1 ≤ k ∧ k ≤ l.len a.1 ∧
  b.2 - ((l.len b.1 : ℝ) - 1) / 2 = a.2 - ((l.len a.1 : ℝ) - 1) / 2 + k ∧ l.len a.1 < k + l.len b.1

structure Laws (l : Loc) : Prop where
  tensorComm₂ : ∀ φ ψ : l.Par, tenP φ ψ = tenP ψ φ
  tensorAssoc₂ : ∀ φ ψ χ : l.Par, tenP (tenP φ ψ) χ = tenP φ (tenP ψ χ)
  oneTensor : ∀ a, l.ten l.one a = {a}
  dimTensor : ∀ a b, ((l.ten a b).map l.dim).sum = l.dim a * l.dim b
  dim_one : l.dim l.one = 1
  dual_one : l.dual l.one = l.one
  dual_dual : ∀ a, l.dual (l.dual a) = a
  dim_dual : ∀ a, l.dim (l.dual a) = l.dim a
  dual_tensor₂ : ∀ a b, (l.ten a b).map l.dual = l.ten (l.dual a) (l.dual b)
  frob : ∀ a b c, c ∈ l.ten a b → b ∈ l.ten (l.dual a) c
  len_pos : ∀ a, 1 ≤ l.len a
  len_le : ∀ a, l.len a ≤ l.dim a
  length_cuspidalPart : ∀ a, l.len (l.cu a) = 1
  cuspidalPart_eq_self : ∀ a, l.len a = 1 → l.cu a = a
  supTensor : ∀ φ ψ : l.Par, sup (tenP φ ψ) = tenP (sup φ) (sup ψ)
  sup_dual : ∀ φ : l.Par, sup (dualP φ) = dualP (sup φ)
  L_diff : ∀ a, Differentiable ℂ (l.Linv a) ∧ ∃ s, l.Linv a s ≠ 0
  eps_diff : ∀ a, Differentiable ℂ (l.eps a) ∧ ∀ s, l.eps a s ≠ 0
  gam : ∀ (φ : l.Par) s, parameterEpsilon φ s * ParameterLFactorInv φ s * ParameterLFactorInv (dualP (sup φ)) (1 - s)
    = parameterEpsilon (sup φ) s * ParameterLFactorInv (sup φ) s * ParameterLFactorInv (dualP φ) (1 - s)
  unr_dim : ∀ a, l.unr a → l.dim a = 1 ∧ ‖l.ev a‖ = 1
  unramifiedTensor₂ : ∀ a b, l.unr a → l.unr b → ∃ c, l.ten a b = {c} ∧ l.unr c ∧ l.ev c = l.ev a * l.ev b
  unr_dual : ∀ a, l.unr a → l.unr (l.dual a) ∧ l.ev (l.dual a) = (l.ev a)⁻¹

end Loc

abbrev RI : Type := (Bool × ℝ) ⊕ (ℕ+ × ℝ)

def RI.D (k : ℕ) (t : ℝ) : Multiset RI :=
  if h : 0 < k then {.inr (⟨k, h⟩, t)} else {.inl (false, t), .inl (true, t)}

def RI.realWeilTensorDecomposition : RI → RI → Multiset RI
  | .inl a, .inl b => {.inl (xor a.1 b.1, a.2 + b.2)}
  | .inl a, .inr b => {.inr (b.1, a.2 + b.2)}
  | .inr a, .inl b => {.inr (a.1, a.2 + b.2)}
  | .inr a, .inr b => RI.D (a.1 + b.1) (a.2 + b.2) + RI.D (((a.1 : ℕ) : ℤ) - (b.1 : ℕ)).natAbs (a.2 + b.2)

def RI.dual : RI → RI := Sum.map (fun a => (a.1, -a.2)) (fun a => (a.1, -a.2))

def RI.dim : RI → ℕ := Sum.elim (fun _ => 1) (fun _ => 2)

noncomputable def RI.RealWeilLFactorInv : RI → ℂ → ℂ
  | .inl a, s => (Complex.Gammaℝ (s + a.2 * Complex.I + a.1.toNat))⁻¹
  | .inr a, s => (Complex.Gammaℂ (s + a.2 * Complex.I + ((a.1 : ℕ) : ℂ) / 2))⁻¹

def detSign (φ : Multiset (RI × ℝ)) : ZMod 2 :=
  (φ.map fun a => Sum.elim (fun c => (c.1.toNat : ZMod 2)) (fun c => ((c.1 : ℕ) : ZMod 2) + 1) a.1).sum

abbrev Om : Type := AlgebraicClosure ℚ

structure TotallyRealSubfield where
  K : IntermediateField ℚ Om
  fd : FiniteDimensional ℚ K
  tr : IsTotallyReal K

instance instNumberFieldSubtypeOmMemIntermediateFieldRatK (F : TotallyRealSubfield) : NumberField F.K := sorry

noncomputable instance instPreorderTotallyRealSubfield : Preorder TotallyRealSubfield := Preorder.lift TotallyRealSubfield.K

abbrev TotallyRealFieldFinitePlace (F : TotallyRealSubfield) : Type := HeightOneSpectrum (𝓞 F.K)

abbrev TotallyRealFieldInfinitePlace (F : TotallyRealSubfield) : Type := InfinitePlace F.K

abbrev Pl (F : TotallyRealSubfield) : Type := TotallyRealFieldFinitePlace F ⊕ TotallyRealFieldInfinitePlace F

noncomputable def incl {F K : TotallyRealSubfield} (h : F ≤ K) : F.K →+* K.K :=
  (IntermediateField.inclusion (show F.K ≤ K.K from h)).toRingHom

noncomputable def finitePlaceBelow {F K : TotallyRealSubfield} (h : F ≤ K) (w : TotallyRealFieldFinitePlace K) : TotallyRealFieldFinitePlace F :=
  letI := (incl h).toAlgebra
  w.under (𝓞 F.K)

noncomputable def qv {F : TotallyRealSubfield} (v : TotallyRealFieldFinitePlace F) : ℕ := Ideal.absNorm v.asIdeal

noncomputable def placeRamificationIdx {F K : TotallyRealSubfield} (h : F ≤ K) (w : TotallyRealFieldFinitePlace K) : ℕ :=
  sSup {n | (finitePlaceBelow h w).asIdeal.map (RingOfIntegers.mapRingHom (incl h)) ≤ w.asIdeal ^ n}

noncomputable def placeResidueDeg {F K : TotallyRealSubfield} (h : F ≤ K) (w : TotallyRealFieldFinitePlace K) : ℕ := Nat.log (qv (finitePlaceBelow h w)) (qv w)

noncomputable def deg {F K : TotallyRealSubfield} (h : F ≤ K) : Pl K → ℕ :=
  Sum.elim (fun w => placeRamificationIdx h w * placeResidueDeg h w) fun _ => 1

noncomputable abbrev GG (F : TotallyRealSubfield) : Subgroup (Om ≃ₐ[ℚ] Om) := F.K.fixingSubgroup

structure PrimeWithPadicComplexIso where
  l : ℕ
  pr : Fact l.Prime
  e : @PadicAlgCl l pr ≃+* ℂ

instance instFactPrimeL (ι : PrimeWithPadicComplexIso) : Fact ι.l.Prime := sorry

abbrev PrimeWithPadicComplexIso.k (ι : PrimeWithPadicComplexIso) : Type := PadicAlgCl ι.l

structure MatrixGaloisRep (ι : PrimeWithPadicComplexIso) (F : TotallyRealSubfield) where
  n : ℕ
  ρ : GG F →* Matrix (Fin n) (Fin n) ι.k

namespace MatrixGaloisRep

variable {ι : PrimeWithPadicComplexIso} {F K : TotallyRealSubfield}

def IsContinuousRep (r : MatrixGaloisRep ι F) : Prop := Continuous r.ρ

def Iso (r r' : MatrixGaloisRep ι F) : Prop := ∃ (A : Matrix (Fin r.n) (Fin r'.n) ι.k)
  (B : Matrix (Fin r'.n) (Fin r.n) ι.k), A * B = 1 ∧ B * A = 1 ∧ ∀ g, r.ρ g * A = A * r'.ρ g

end MatrixGaloisRep

end SymmetricPowerDeduction

end

section
new_file
set_option autoImplicit true
set_option maxSynthPendingDepth 1

open NumberField IsDedekindDomain Matrix Filter
open scoped TensorProduct
set_option linter.unusedSectionVars false

noncomputable section

namespace AutomorphicComparison

open SymmetricPowerDeduction SymmetricPowerDeduction.Loc

structure Rp (H : Type) [Group H] where
  Y : Type
  [addCommGroup₂ : AddCommGroup Y]
  [mod : Module ℂ Y]
  π : Representation ℂ H Y

attribute [instance] Rp.addCommGroup₂ Rp.mod

section rep

variable {H X : Type} [Group H] [AddCommGroup X] [Module ℂ X]

def Rp.Good [TopologicalSpace H] (ρ : Rp H) : Prop := SymplecticTransfer.Smooth ρ.π ∧ SymplecticTransfer.Irred ρ.π

def Quo (A : Submodule ℂ (H → X)) (ρ : Rp H) : Prop := ∃ T : (H → X) →ₗ[ℂ] ρ.Y,
  A.map T = ⊤ ∧ ∀ g, ∀ f ∈ A, T (SymplecticTransfer.rt g f) = ρ.π g (T f)

def IsSubquotientRep (P : Submodule ℂ (H → X)) (ρ : Rp H) : Prop := ∃ A ≤ P, SymplecticTransfer.IsRightInvariantSpace A ∧ Quo A ρ

end rep

section loc

variable {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev GLv (ι : Type) [Fintype ι] [DecidableEq ι] (v : AdelicSymplecticBasics.Pl F) := GL ι (AdelicSymplecticBasics.Fv F v)

def Rp.tw (ρ : Rp (GLv ι v)) (z : ℂ) : Rp (GLv ι v) where
  Y := ρ.Y
  π := { toFun := fun g => (‖g.val.det‖ : ℂ) ^ z • ρ.π g
         map_one' := by simp
         map_mul' := fun g h => by
           simp only [Units.val_mul, det_mul, norm_mul, map_mul, Complex.ofReal_mul,
             Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _), smul_mul_smul_comm] }

def Rp.Sph (ρ : Rp (GLv ι v)) : Prop := ∃ y : ρ.Y, y ≠ 0 ∧ ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v ι, ρ.π k y = y

def ParabolicInducedSpace {n : ℕ} (β : SymplecticTransfer.Blocks n) (π : ∀ i, Rp (GLv (β.B i) v)) (z : Fin β.r → ℂ) :
    Submodule ℂ (GLv (Fin n) v → ⨂[ℂ] i, (π i).Y) :=
  Submodule.span ℂ (SymplecticTransfer.Ind β (fun x => ‖x‖) (fun l => PiTensorProduct.map fun i => (π i).π (l i)) z)

end loc

end AutomorphicComparison

end
end

section
new_file
set_option autoImplicit true
set_option maxSynthPendingDepth 1

open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false

noncomputable section

namespace AutomorphicRepresentationsGL

open AdelicSymplecticBasics (Pl Fv)
variable (K : Type) [Field K] [NumberField K]

abbrev RP := {w : InfinitePlace K // w.IsReal}

abbrev CP := {w : InfinitePlace K // w.IsComplex}

abbrev FiniteAdeles₄ := FiniteAdeleRing (𝓞 K) K

variable {K}

def ev (v : Pl K) : FiniteAdeles₄ K →+* Fv K v where
  toFun a := a v
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem ext_ev {a b : FiniteAdeles₄ K} (h : ∀ v, ev v a = ev v b) : a = b := sorry

instance instFintypeRP : Fintype (RP K) := Fintype.ofFinite _

instance instFintypeCP : Fintype (CP K) := Fintype.ofFinite _

def reE (w : RP K) : K →+* ℝ := InfinitePlace.embedding_of_isReal w.2

def coE (w : CP K) : K →+* ℂ := w.1.embedding

variable (K)

abbrev IdeleGroup₃ := ((RP K → ℝˣ) × (CP K → ℂˣ)) × (FiniteAdeles₄ K)ˣ

def principalIdele₂ : Kˣ →* IdeleGroup₃ K :=
  ((MonoidHom.pi fun w => Units.map (reE w).toMonoidHom).prod
    (MonoidHom.pi fun w => Units.map (coE w).toMonoidHom)).prod (FiniteAdeleRing.unitEmbedding (𝓞 K) K)

structure Hecke where
  χ : IdeleGroup₃ K →* ℂˣ
  cont : Continuous χ
  triv : ∀ a, χ (principalIdele₂ K a) = 1

variable {K}

def abI (x : IdeleGroup₃ K) : ℝ := (∏ w, |(x.1.1 w : ℝ)|) * (∏ w, ‖(x.1.2 w : ℂ)‖ ^ 2) * ∏ᶠ v, ‖ev v x.2.val‖

open Classical in
def upd (v : Pl K) (a : FiniteAdeles₄ K) (x : Fv K v) : FiniteAdeles₄ K := ⟨Function.update (fun w => a w) v x, by
  filter_upwards [a.2, (Set.finite_singleton v).eventually_cofinite_notMem] with w h h'
  rw [Function.update_of_ne h']; exact h⟩

theorem ev_update_self (v : Pl K) (a : FiniteAdeles₄ K) (x : Fv K v) : ev v (upd v a x) = x := sorry

theorem ev_update_ne {v w : Pl K} (h : w ≠ v) (a : FiniteAdeles₄ K) (x : Fv K v) : ev w (upd v a x) = ev w a := sorry

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def jM (v : Pl K) : Matrix ι ι (Fv K v) →* Matrix ι ι (FiniteAdeles₄ K) where
  toFun g := of fun a b => upd v ((1 : Matrix ι ι (FiniteAdeles₄ K)) a b) (g a b)
  map_one' := by
    refine Matrix.ext fun a b => ext_ev fun w => ?_
    by_cases h : w = v
    · subst h; simp [ev_update_self, Matrix.one_apply, apply_ite (ev w)]
    · simp [ev_update_ne h]
  map_mul' g g' := by
    refine Matrix.ext fun a b => ext_ev fun w => ?_
    by_cases h : w = v
    · subst h; simp [ev_update_self, Matrix.mul_apply]
    · simp [ev_update_ne h, Matrix.mul_apply, Matrix.one_apply, apply_ite (ev w)]

def localIdeleEmbedding₂ (v : Pl K) (x : (Fv K v)ˣ) : IdeleGroup₃ K := (1, ⟨upd v 1 x.val, upd v 1 x⁻¹.val,
  ext_ev fun w => by
    by_cases h : w = v
    · subst h; simp [ev_update_self]
    · simp [ev_update_ne h],
  ext_ev fun w => by
    by_cases h : w = v
    · subst h; simp [ev_update_self]
    · simp [ev_update_ne h]⟩)

variable (K ι)

abbrev GA := ((RP K → GL ι ℝ) × (CP K → GL ι ℂ)) × GL ι (FiniteAdeles₄ K)

def rationalToAdelicGL₄ : GL ι K →* GA K ι :=
  ((MonoidHom.pi fun w => GeneralLinearGroup.map (reE w)).prod
    (MonoidHom.pi fun w => GeneralLinearGroup.map (coE w))).prod
    (GeneralLinearGroup.map (algebraMap K (FiniteAdeles₄ K)))

variable {K ι}

def adelicDet (g : GA K ι) : IdeleGroup₃ K :=
  ((fun w => GeneralLinearGroup.det (g.1.1 w), fun w => GeneralLinearGroup.det (g.1.2 w)),
    GeneralLinearGroup.det g.2)

def scA (z : IdeleGroup₃ K) : GA K ι :=
  ((fun w => GeneralLinearGroup.scalar ι (z.1.1 w), fun w => GeneralLinearGroup.scalar ι (z.1.2 w)),
    GeneralLinearGroup.scalar ι z.2)

def aI (t : ℝ) : IdeleGroup₃ K := ((fun _ => Units.mk0 (Real.exp t) (Real.exp_ne_zero t),
  fun _ => Units.mk0 (Complex.exp t) (Complex.exp_ne_zero t)), 1)

def finitePlaceEmbeddingGL (v : Pl K) : GL ι (Fv K v) →* GA K ι := (MonoidHom.inr _ _).comp (Units.map (jM v))

open Classical in
def jR (w : RP K) : GL ι ℝ →* GA K ι :=
  (MonoidHom.inl _ _).comp ((MonoidHom.inl _ _).comp (MonoidHom.mulSingle (fun _ => GL ι ℝ) w))

open Classical in
def jC (w : CP K) : GL ι ℂ →* GA K ι :=
  (MonoidHom.inl _ _).comp ((MonoidHom.inr _ _).comp (MonoidHom.mulSingle (fun _ => GL ι ℂ) w))

variable (K ι)

def G1 : Subgroup (GA K ι) := Subgroup.closure {g | abI (adelicDet g) = 1}

instance (priority := high) g1Meas : MeasurableSpace (G1 K ι) := borel _

def Γ1 : Subgroup (G1 K ι) := (rationalToAdelicGL₄ K ι).range.subgroupOf _

def adelicUnipotentRadical (wt : ι → ℤ) : Subgroup (GA K ι) := Subgroup.closure
  {g | (∀ w, SymplecticTransfer.Rad wt (g.1.1 w).val) ∧ (∀ w, SymplecticTransfer.Rad wt (g.1.2 w).val) ∧ SymplecticTransfer.Rad wt g.2.val}

variable [LinearOrder ι]

def 𝒩 : Set (Subgroup (G1 K ι)) := {U | ∃ c : ι, (∃ b, c < b) ∧
  U = (adelicUnipotentRadical K ι fun a => if a ≤ c then 1 else 0).subgroupOf _}

variable {K ι}

def res1 : (GA K ι → ℂ) →ₗ[ℂ] (G1 K ι → ℂ) := LinearMap.funLeft ℂ ℂ Subtype.val

def Cen (V : Submodule ℂ (GA K ι → ℂ)) (s : ℂ) : Prop :=
  ∀ φ ∈ V, ∀ (t : ℝ) g, φ (scA (aI t) * g) = Complex.exp (s * t) * φ g

def IsCusp (V : Submodule ℂ (GA K ι → ℂ)) : Prop := (∃ s, Cen V s) ∧
  ∃ (μ : Measure (G1 K ι)) (D : Set (G1 K ι)), μ.IsHaarMeasure ∧ SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K ι) D μ ∧
    SymplecticTransfer.CuspRep (Γ1 K ι) (𝒩 K ι) μ D (V.map res1)

def Cusp (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] [DecidableEq ι] [LinearOrder ι] :
    Type := {V : Submodule ℂ (GA K ι → ℂ) // IsCusp V}

open Classical in
def Cusp.orElse (π : Cusp K ι) (V : Submodule ℂ (GA K ι → ℂ)) : Cusp K ι :=
  if h : IsCusp V then ⟨V, h⟩ else π

def Cusp.Unitary (π : Cusp K ι) : Prop := ∃ s : ℂ, s.re = 0 ∧ Cen π.1 s

def Cusp.IsLoc (π : Cusp K ι) (v : Pl K) (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv ι v)) : Prop := ρ.Good ∧
  ∃ j : ρ.Y →ₗ[ℂ] (GA K ι → ℂ), j ≠ 0 ∧ (∀ y, j y ∈ π.1) ∧ ∀ g y, j (ρ.π g y) = SymplecticTransfer.rt (finitePlaceEmbeddingGL v g) (j y)

instance instNonemptyRp {H : Type} [Group H] : Nonempty (AutomorphicComparison.Rp H) := sorry

def Cusp.loc (π : Cusp K ι) (v : Pl K) : AutomorphicComparison.Rp (AutomorphicComparison.GLv ι v) := Classical.epsilon (π.IsLoc v)

def Cusp.IsCC (π : Cusp K ι) (ω : Hecke K) : Prop := ∀ φ ∈ π.1, ∀ z g, φ (scA z * g) = ω.χ z * φ g

def mulFn {X : Type} (c : X → ℂ) : (X → ℂ) →ₗ[ℂ] (X → ℂ) where
  toFun f x := c x * f x
  map_add' f g := by ext; simp [mul_add]
  map_smul' a f := by ext; simp [mul_left_comm]

def Cusp.tw (π : Cusp K ι) (χ : Hecke K) : Cusp K ι :=
  π.orElse (π.1.map (mulFn fun g => χ.χ (adelicDet g)))

def Cusp.twAbs (π : Cusp K ι) (z : ℂ) : Cusp K ι :=
  π.orElse (π.1.map (mulFn fun g => (abI (adelicDet g) : ℂ) ^ z))

def adelicOuterInvolution {n : ℕ} (g : GA K (Fin n)) : GA K (Fin n) :=
  ((fun w => SymplecticTransfer.starGL (g.1.1 w), fun w => SymplecticTransfer.starGL (g.1.2 w)), SymplecticTransfer.starGL g.2)

def Cusp.dual {n : ℕ} (π : Cusp K (Fin n)) : Cusp K (Fin n) :=
  π.orElse (π.1.map (LinearMap.funLeft ℂ ℂ adelicOuterInvolution))

section conj

variable {L : Type} [Field L] [NumberField L]

def Along (σ : K ≃+* L) (e : GA K ι ≃ₜ* GA L ι) : Prop :=
  (∀ γ, e ((rationalToAdelicGL₄ K ι γ).1, 1) = ((rationalToAdelicGL₄ L ι (GeneralLinearGroup.map σ.toRingHom γ)).1, 1)) ∧
  ∃ c : FiniteAdeles₄ K ≃+* FiniteAdeles₄ L, Continuous c ∧ (∀ a, c (algebraMap K _ a) = algebraMap L _ (σ a)) ∧
    ∀ h, e (1, h) = (1, GeneralLinearGroup.map c.toRingHom h)

def IsConj (σ : K ≃+* L) (π' : Cusp K ι) (π : Cusp L ι) : Prop :=
  ∃ e, Along σ e ∧ π'.1 = π.1.map (LinearMap.funLeft ℂ ℂ e)

open Classical in
def Cusp.cj (π : Cusp K ι) (σ : K ≃+* K) : Cusp K ι :=
  if h : ∃ π', IsConj σ π' π then h.choose else π

end conj

end AutomorphicRepresentationsGL

end
end

section
new_file
set_option autoImplicit true
set_option maxSynthPendingDepth 1

open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false

noncomputable section

namespace AutomorphicRepresentationsGL

open AdelicSymplecticBasics (Pl Fv)

section gk

variable {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] [DecidableEq ι]

def matrixExpGL (X : Matrix ι ι 𝕜) (t : ℝ) : GL ι 𝕜 := (Matrix.isUnit_exp ((t : 𝕜) • X)).unit

def UnitaryMaximalCompact (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] [DecidableEq ι] : Subgroup (GL ι 𝕜) :=
  Subgroup.closure {k | k.valᴴ * k.val = 1}

def lieDerivativeAlong {H : Type} [Group H] (j : GL ι 𝕜 →* H) (X : Matrix ι ι 𝕜) (f : H → ℂ) (g : H) : ℂ :=
  deriv (fun t : ℝ => f (g * j (matrixExpGL X t))) 0

def SmoothG (f : GL ι 𝕜 → ℂ) : Prop := ∃ F : (ι → ι → 𝕜) → ℂ,
  ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F {x | (Matrix.of x).det ≠ 0} ∧ ∀ g, f g = F fun a b => g.val a b

def IsRightTranslationFinite {H : Type} [Group H] (S : Set H) (f : H → ℂ) : Prop :=
  FiniteDimensional ℂ (Submodule.span ℂ ((fun k => SymplecticTransfer.rt k f) '' S))

def IsGKModuleMap {H : Type} [Group H] (j : GL ι 𝕜 →* H) (P : Submodule ℂ (GL ι 𝕜 → ℂ))
    (V : Submodule ℂ (H → ℂ)) (T : (GL ι 𝕜 → ℂ) →ₗ[ℂ] (H → ℂ)) : Prop := ∀ f ∈ P, T f ∈ V ∧
  (∀ k ∈ UnitaryMaximalCompact 𝕜 ι, T (SymplecticTransfer.rt k f) = SymplecticTransfer.rt (j k) (T f)) ∧ ∀ X g,
    HasDerivAt (fun t : ℝ => T f (g * j (matrixExpGL X t))) (T (lieDerivativeAlong (MonoidHom.id _) X f) g) 0

def Maps {H : Type} [Group H] (j : GL ι 𝕜 →* H) (P : Submodule ℂ (GL ι 𝕜 → ℂ))
    (V : Submodule ℂ (H → ℂ)) : Prop := ∃ T, IsGKModuleMap j P V T ∧ ∃ f ∈ P, T f ≠ 0

variable {n : ℕ}

def rhoB (n : ℕ) (a : Fin n) : ℂ := ((n : ℂ) - 1) / 2 - a

def principalSeriesKFinite (χ : Fin n → 𝕜 → ℂ) : Set (GL (Fin n) 𝕜 → ℂ) := {f | SmoothG f ∧ IsRightTranslationFinite (UnitaryMaximalCompact 𝕜 (Fin n)) f ∧
  ∀ b g : GL (Fin n) 𝕜, b.val.BlockTriangular id → f (b * g) =
    (∏ a, χ a (b.val a a) * (‖b.val a a‖ : ℂ) ^ ((Module.finrank ℝ 𝕜 : ℂ) * rhoB n a)) * f g}

end gk

section std

variable {n : ℕ}

def chR (e : ℕ) (u : ℂ) (x : ℝ) : ℂ := ((SignType.sign x : ℝ) : ℂ) ^ e * (|x| : ℝ) ^ u

def chC (k : ℤ) (u : ℂ) (z : ℂ) : ℂ := (z / ‖z‖) ^ k * (‖z‖ : ℂ) ^ (2 * u)

def IsRot (a b : Fin n) (θ : ℝ) (r : GL (Fin n) ℝ) : Prop := ∀ i j, r.val i j =
  if i = a ∧ j = b then Real.sin θ else if i = b ∧ j = a then -Real.sin θ else
  if i = j then (if i = a ∨ i = b then Real.cos θ else 1) else 0

open Classical in
def realInducingCharacter (β : SymplecticTransfer.Blocks n) (φ : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (ε : Fin β.r → ℕ) (a : Fin n) : ℝ → ℂ :=
  match φ (β.blk a) with
  | (.inl c, x) => chR c.1.toNat (x + c.2 * Complex.I)
  | (.inr c, x) => if ∃ b, a < b ∧ β.blk b = β.blk a then
      chR ((c.1 : ℕ) + 1 + ε (β.blk a)) (x + c.2 * Complex.I + ((c.1 : ℕ) : ℂ) / 2)
    else chR (ε (β.blk a)) (x + c.2 * Complex.I - ((c.1 : ℕ) : ℂ) / 2)

def realStandardModule (β : SymplecticTransfer.Blocks n) (φ : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (ε : Fin β.r → ℕ) : Submodule ℂ (GL (Fin n) ℝ → ℂ) :=
  Submodule.span ℂ {f | f ∈ principalSeriesKFinite (realInducingCharacter β φ ε) ∧ ∀ a b c x, a < b → β.blk a = β.blk b →
    φ (β.blk a) = (.inr c, x) → ∀ r : ℝ → GL (Fin n) ℝ, (∀ θ, IsRot a b θ (r θ)) →
    ∀ (m : ℤ) g, |m| ≤ (c.1 : ℕ) →
      ∫ θ in (0 : ℝ)..2 * Real.pi, f (r θ * g) * Complex.exp (-(m * θ * Complex.I)) = 0}

def HasRealParameter {H : Type} [Group H] (j : GL (Fin n) ℝ →* H) (V : Submodule ℂ (H → ℂ))
    (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) : Prop := ∃ (β : SymplecticTransfer.Blocks n) (a : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (ε : Fin β.r → ℕ),
  (∀ i, Fintype.card (β.B i) = (a i).1.dim) ∧ (Antitone fun i => (a i).2) ∧
  φ = Finset.univ.val.map a ∧ Maps j (realStandardModule β a ε) V

def HasComplexParameter {H : Type} [Group H] (j : GL (Fin n) ℂ →* H) (V : Submodule ℂ (H → ℂ))
    (φ : Multiset (ℤ × ℂ)) : Prop := ∃ a : Fin n → ℤ × ℂ, (Antitone fun i => (a i).2.re) ∧
  φ = Finset.univ.val.map a ∧ Maps j (Submodule.span ℂ (principalSeriesKFinite fun i => chC (a i).1 (a i).2)) V

def restrictRealParameterToComplex (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) : Multiset (ℤ × ℂ) := φ.bind fun a =>
  match a.1 with
  | .inl c => {(0, a.2 + c.2 * Complex.I)}
  | .inr c => {(((c.1 : ℕ) : ℤ), a.2 + c.2 * Complex.I), (-((c.1 : ℕ) : ℤ), a.2 + c.2 * Complex.I)}

def pz (φ : Multiset (ℤ × ℂ)) : Multiset ℂ := φ.map fun a => a.2 + (a.1 : ℂ) / 2

def antiholomorphicExponents (φ : Multiset (ℤ × ℂ)) : Multiset ℂ := φ.map fun a => a.2 - (a.1 : ℂ) / 2

end std

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def Cusp.parR (π : Cusp K (Fin n)) (w : RP K) : Multiset (SymmetricPowerDeduction.RI × ℝ) :=
  Classical.epsilon (HasRealParameter (jR w) π.1)

def Cusp.parC (π : Cusp K (Fin n)) (w : CP K) : Multiset (ℤ × ℂ) := Classical.epsilon (HasComplexParameter (jC w) π.1)

open Classical in
def Cusp.inf (π : Cusp K (Fin n)) (τ : K →+* ℂ) : Multiset ℂ :=
  if h : (InfinitePlace.mk τ).IsReal then pz (restrictRealParameterToComplex (π.parR ⟨_, h⟩)) else
  if τ = (InfinitePlace.mk τ).embedding then
    pz (π.parC ⟨_, InfinitePlace.not_isReal_iff_isComplex.1 h⟩)
  else antiholomorphicExponents (π.parC ⟨_, InfinitePlace.not_isReal_iff_isComplex.1 h⟩)

def Cusp.Wt (π : Cusp K (Fin n)) (a : (K →+* ℂ) → Fin n → ℤ) : Prop := ∀ τ, Antitone (a τ) ∧
  π.inf τ = Finset.univ.val.map fun i => -((a τ i : ℂ) + rhoB n i)

def Cusp.IsRegularAlgebraic (π : Cusp K (Fin n)) : Prop := ∃ a, π.Wt a

def StandardMaximalCompactAdelic (K : Type) [Field K] [NumberField K] (n : ℕ) : Subgroup (GA K (Fin n)) := Subgroup.closure
  {g | (∀ w, g.1.1 w ∈ UnitaryMaximalCompact ℝ _) ∧ (∀ w, g.1.2 w ∈ UnitaryMaximalCompact ℂ _) ∧
    ∀ v, GeneralLinearGroup.map (ev v) g.2 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n)}

def Cusp.fin (π : Cusp K (Fin n)) : Set (GA K (Fin n) → ℂ) := {φ | φ ∈ π.1 ∧ IsRightTranslationFinite (StandardMaximalCompactAdelic K n) φ}

end AutomorphicRepresentationsGL

end
end

section
new_file
set_option autoImplicit true
set_option maxSynthPendingDepth 1

open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false

noncomputable section

namespace AutomorphicRepresentationsGL

open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
variable {K : Type} [Field K] [NumberField K] {v : Pl K}

section gen

variable {H : Type} [Group H]

def IsIsomorphicRep (ρ ρ' : Rp H) : Prop := ∃ e : ρ.Y ≃ₗ[ℂ] ρ'.Y, ∀ g y, e (ρ.π g y) = ρ'.π g (e y)

def IsDual (ρ ρ' : Rp H) : Prop :=
  ∃ B : ρ.Y →ₗ[ℂ] ρ'.Y →ₗ[ℂ] ℂ, B ≠ 0 ∧ ∀ g y y', B (ρ.π g y) (ρ'.π g y') = B y y'

def twC (ρ : Rp H) (c : H →* ℂˣ) : Rp H where
  Y := ρ.Y
  π := { toFun := fun g => (c g : ℂ) • ρ.π g
         map_one' := by simp
         map_mul' := fun g h => by simp [smul_smul, mul_comm] }

def Fixes (ρ : Rp H) (J : Subgroup H) : Prop := ∃ y : ρ.Y, y ≠ 0 ∧ ∀ k ∈ J, ρ.π k y = y

end gen

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def IsLocalCentralCharacter (ρ : Rp (GLv ι v)) (ω : (Fv K v)ˣ →* ℂˣ) : Prop :=
  ∀ z, ρ.π (GeneralLinearGroup.scalar ι z) = (ω z : ℂ) • 1

def centralCharacterNegOne (ρ : Rp (GLv ι v)) : ℂ :=
  Classical.epsilon fun c : ℂ => ρ.π (GeneralLinearGroup.scalar ι (-1)) = c • 1

def SCusp [LinearOrder ι] (ρ : Rp (GLv ι v)) : Prop := ∀ c : ι, (∃ b, c < b) → ∀ y : ρ.Y,
  y ∈ Submodule.span ℂ {x | ∃ u ∈ SymplecticTransfer.unipotentRadicalGL (fun a => if a ≤ c then 1 else 0) (Fv K v), ∃ y',
    x = ρ.π u y' - y'}

def Iw (v : Pl K) (n : ℕ) : Subgroup (GLv (Fin n) v) := Subgroup.closure
  {g | g ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) ∧ ∀ a b, b < a → ‖g.val a b‖ < 1}

variable {n m : ℕ}

def Wh (ρ : Rp (GLv (Fin n) v)) (ψ : AddChar (Fv K v) Circle) : Set (GLv (Fin n) v → ℂ) :=
  {W | ∃ Λ : ρ.Y →ₗ[ℂ] ℂ, (∀ u, SymplecticTransfer.UniT u → ∀ y, Λ (ρ.π u y) = (ψ (SymplecticTransfer.supA u.val) : ℂ) * Λ y) ∧
    ∃ y, W = fun g => Λ (ρ.π g y)}

def Generic (ρ : Rp (GLv (Fin n) v)) (ψ : AddChar (Fv K v) Circle) : Prop := ∃ W ∈ Wh ρ ψ, W ≠ 0

def toGL {A : Type} [CommRing A] (M : Matrix (Fin n) (Fin n) A) : GL (Fin n) A :=
  Classical.epsilon fun g => g.val = M

def tilde (W : GLv (Fin n) v → ℂ) (g : GLv (Fin n) v) : ℂ := W (SymplecticTransfer.Jn n _ * toGL (g⁻¹).valᵀ)

def intN (f : GLv (Fin m) v → ℂ) : ℂ := ∑' μ : Fin m → ℤ, ((SymplecticTransfer.δnh v μ ^ 2)⁻¹ : ℝ) *
  ∫ k : SymplecticTransfer.IntegralGLSubgroup v (Fin m), f (SymplecticTransfer.tμ m v μ * k.1) ∂SymplecticTransfer.normalizedHaar (SymplecticTransfer.IntegralGLSubgroup v (Fin m)) Set.univ

def selfDualVolume₂ (ψ : AddChar (Fv K v) Circle) : ℝ :=
  (sSup {r : ℝ | ∃ x : Fv K v, ‖x‖ = r ∧ ∀ y, ‖y‖ ≤ r → ψ y = 1}) ^ (-1 / 2 : ℝ)

instance (priority := high) matrixMeasurableSpace {a b : ℕ} : MeasurableSpace (Fin a → Fin b → Fv K v) := borel _

def blk (n : ℕ) {j : ℕ} (h : GLv (Fin m) v) (x : Fin j → Fin m → Fv K v) : GLv (Fin n) v :=
  toGL (of fun a b => if hb : b.val < m then
      (if ha : a.val < m then h.val ⟨a, ha⟩ ⟨b, hb⟩ else
        if hj : a.val - m < j then x ⟨a - m, hj⟩ ⟨b, hb⟩ else 0)
    else if a = b then 1 else 0)

def partialLongWeylElement₂ (n m : ℕ) (v : Pl K) : GLv (Fin n) v := toGL (of fun a b =>
  if a.val < m then (if a = b then 1 else 0) else if a.val + b.val + 1 = n + m then 1 else 0)

def PsiJ (ψ : AddChar (Fv K v) Circle) (j : ℕ) (W : GLv (Fin n) v → ℂ) (W' : GLv (Fin m) v → ℂ)
    (s : ℂ) : ℂ := intN fun h => ((selfDualVolume₂ ψ ^ (j * m) : ℝ) *
      ∫ x : Fin j → Fin m → Fv K v, W (blk n h x) ∂SymplecticTransfer.normalizedAddHaar _ {x | ∀ a b, ‖x a b‖ ≤ 1}) * W' h *
    (‖h.val.det‖ : ℂ) ^ (s - ((n : ℂ) - m) / 2)

def PsiE (W W' : GLv (Fin n) v → ℂ) (Φ : (Fin n → Fv K v) → ℂ) (s : ℂ) : ℂ :=
  intN fun g => W g * W' g * Φ (SymplecticTransfer.eA n _ ᵥ* g.val) * (‖g.val.det‖ : ℂ) ^ s

def hat (ψ : AddChar (Fv K v) Circle) (Φ : (Fin n → Fv K v) → ℂ) (y : Fin n → Fv K v) : ℂ :=
  (selfDualVolume₂ ψ ^ n : ℝ) * ∫ x, Φ x * (ψ (x ⬝ᵥ y) : ℂ) ∂SymplecticTransfer.integralVectorHaar n v

def Quot (v : Pl K) (P : Polynomial ℂ) (Ψ e : ℂ → ℂ) : Prop := LocalFactorsTheory.IsLaurentPolynomialInPower (SymplecticTransfer.qv v) e ∧
  ∃ x₀ : ℝ, ∀ s : ℂ, x₀ < s.re → e s = Ψ s * P.eval ((SymplecticTransfer.qv v : ℂ) ^ (-s))

def GeneratesLFactorIdeal (v : Pl K) (𝓘 : Set (ℂ → ℂ)) (P : Polynomial ℂ) : Prop := P.eval 0 = 1 ∧
  (∀ Ψ ∈ 𝓘, ∃ e, Quot v P Ψ e) ∧ ∃ Ψ ∈ Submodule.span ℂ 𝓘, Quot v P Ψ 1

def LEpsilonFactorsOfLt (ρ : Rp (GLv (Fin n) v)) (ρ' : Rp (GLv (Fin m) v)) (ψ : AddChar (Fv K v) Circle)
    (P Pd : Polynomial ℂ) (ε : ℂ → ℂ) : Prop :=
  GeneratesLFactorIdeal v {Ψ | ∃ W ∈ Wh ρ ψ, ∃ W' ∈ Wh ρ' ψ⁻¹, Ψ = PsiJ ψ 0 W W'} P ∧
  GeneratesLFactorIdeal v {Ψ | ∃ W ∈ Wh ρ ψ, ∃ W' ∈ Wh ρ' ψ⁻¹, Ψ = PsiJ ψ 0 (tilde W) (tilde W')} Pd ∧
  ∀ W ∈ Wh ρ ψ, ∀ W' ∈ Wh ρ' ψ⁻¹, ∀ e e', Quot v P (PsiJ ψ 0 W W') e →
    Quot v Pd (PsiJ ψ (n - m - 1) (SymplecticTransfer.rt (partialLongWeylElement₂ n m v) (tilde W)) (tilde W')) e' →
    ∀ s, e' (1 - s) = centralCharacterNegOne ρ' ^ (n - 1) * ε s * e s

def LEpsilonFactorsOfEq (ρ ρ' : Rp (GLv (Fin n) v)) (ψ : AddChar (Fv K v) Circle)
    (P Pd : Polynomial ℂ) (ε : ℂ → ℂ) : Prop :=
  GeneratesLFactorIdeal v {Ψ | ∃ W ∈ Wh ρ ψ, ∃ W' ∈ Wh ρ' ψ⁻¹, ∃ Φ ∈ SymplecticTransfer.SchwartzBruhatSpace n v, Ψ = PsiE W W' Φ} P ∧
  GeneratesLFactorIdeal v {Ψ | ∃ W ∈ Wh ρ ψ, ∃ W' ∈ Wh ρ' ψ⁻¹, ∃ Φ ∈ SymplecticTransfer.SchwartzBruhatSpace n v, Ψ = PsiE (tilde W) (tilde W') Φ} Pd ∧
  ∀ W ∈ Wh ρ ψ, ∀ W' ∈ Wh ρ' ψ⁻¹, ∀ Φ ∈ SymplecticTransfer.SchwartzBruhatSpace n v, ∀ e e', Quot v P (PsiE W W' Φ) e →
    Quot v Pd (PsiE (tilde W) (tilde W') (hat ψ Φ)) e' →
    ∀ s, e' (1 - s) = centralCharacterNegOne ρ' ^ (n - 1) * ε s * e s

def HasPairLAndEpsilonFactors (ρ : Rp (GLv (Fin n) v)) (ρ' : Rp (GLv (Fin m) v)) (ψ : AddChar (Fv K v) Circle)
    (P Pd : Polynomial ℂ) (ε : ℂ → ℂ) : Prop :=
  (m < n ∧ LEpsilonFactorsOfLt ρ ρ' ψ P Pd ε) ∨ (n < m ∧ LEpsilonFactorsOfLt ρ' ρ ψ P Pd ε) ∨ ∃ h : m = n, LEpsilonFactorsOfEq ρ (h ▸ ρ') ψ P Pd ε

def triv (H : Type) [Group H] : Rp H := ⟨ℂ, 1⟩

def borel (n : ℕ) : SymplecticTransfer.Blocks n := ⟨n, id, monotone_id, Function.surjective_id⟩

end AutomorphicRepresentationsGL

end
end

section
new_file
set_option autoImplicit true
set_option maxSynthPendingDepth 1

open scoped NumberField Pointwise
open IsDedekindDomain

namespace CharactersWithLocalConditions

abbrev Qb : Type := AlgebraicClosure ℚ

abbrev G : Type := Qb ≃ₐ[ℚ] Qb

abbrev Zb : Type := 𝓞 Qb

abbrev Fld : Type := IntermediateField ℚ Qb

noncomputable def Gal (k : Fld) : Subgroup G := k.fixingSubgroup

noncomputable def Dec (P : Ideal Zb) : Subgroup G := MulAction.stabilizer G P

noncomputable def Ine (P : Ideal Zb) : Subgroup G := P.inertia G

def GalOver (k N : Fld) : Prop := k ≤ N ∧ ∀ g ∈ Gal k, ∀ h ∈ Gal N, g * h * g⁻¹ ∈ Gal N

def IsFrob (k : Fld) (P : Ideal Zb) (g : G) : Prop :=
  g ∈ Gal k ∧ ∀ x : Zb, g • x - x ^ Nat.card (𝓞 k ⧸ P.under (𝓞 k)) ∈ P

end CharactersWithLocalConditions

end

section
new_file
set_option autoImplicit true
set_option maxSynthPendingDepth 1

open scoped NumberField Pointwise Matrix
open IsDedekindDomain CharactersWithLocalConditions

namespace AutomorphyLiftingStatement

abbrev Ql (l : ℕ) [Fact l.Prime] : Type := PadicAlgCl l

noncomputable abbrev Ol (l : ℕ) [Fact l.Prime] : ValuationSubring (Ql l) :=
  (Valued.v : Valuation (Ql l) NNReal).valuationSubring

abbrev kl (l : ℕ) [Fact l.Prime] : Type := IsLocalRing.ResidueField (Ol l)

abbrev Rep (m : ℕ) (A : Type) [CommRing A] : Type := G → GL (Fin m) A

section

variable {m l : ℕ} [Fact l.Prime] {A : Type}

noncomputable def gen (ρ : Rep m (Ol l)) : Rep m (Ql l) :=
  fun g => Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) (ρ g)

def IsHom {M : Type} [Monoid M] (H : Subgroup G) (r : G → M) : Prop :=
  ∀ a ∈ H, ∀ b ∈ H, r (a * b) = r a * r b

def IsRep (H : Subgroup G) (ρ : Rep m (Ol l)) : Prop :=
  IsHom H ρ ∧ ContinuousOn (fun g => ((gen ρ g).val : Matrix (Fin m) (Fin m) (Ql l))) H

noncomputable def loc (k : Fld) (P : Ideal Zb) : Subgroup G := Dec P ⊓ Gal k

def Unram [CommRing A] (k : Fld) (P : Ideal Zb) (r : Rep m A) : Prop := ∀ g ∈ Ine P ⊓ Gal k, r g = 1

def Off (B : Finset ℕ) (P : Ideal Zb) : Prop := ∀ p ∈ B, p.Prime → (p : Zb) ∉ P

end

abbrev LocPred (m : ℕ) : Type := ∀ (l : ℕ) [Fact l.Prime], Fld → Ideal Zb → Rep m (Ol l) → Prop

end AutomorphyLiftingStatement

end

section
new_file
set_option autoImplicit true
set_option maxSynthPendingDepth 1

section

open scoped NumberField Pointwise
open IsDedekindDomain

namespace CharactersWithLocalConditions

lemma Gal_anti {k k' : Fld} (h : k ≤ k') : Gal k' ≤ Gal k := sorry

end CharactersWithLocalConditions

end

end

section
new_file
set_option autoImplicit true
set_option maxSynthPendingDepth 1

open scoped NumberField Pointwise Matrix TensorProduct
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement AlgebraicGeometry IsLocalRing

namespace GaloisComparison

variable {m : ℕ}

noncomputable def qq (k : Fld) (P : Ideal Zb) : ℕ := Nat.card (𝓞 k ⧸ P.under (𝓞 k))

end GaloisComparison

end

section
new_file
set_option autoImplicit true
set_option maxSynthPendingDepth 1

open scoped NumberField Pointwise Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section

namespace WeilDeligneTheory

def LocalInertiaGroup (k : Fld) (P : Ideal Zb) : Subgroup G := Ine P ⊓ Gal k

def IsDeg (k : Fld) (P : Ideal Zb) (g : G) (n : ℤ) : Prop :=
  g ∈ Gal k ∧ ∃ a b : ℕ, n = (a : ℤ) - b ∧
    ∀ x : Zb, (g • x) ^ GaloisComparison.qq k P ^ b - x ^ GaloisComparison.qq k P ^ a ∈ P

def WW (k : Fld) (P : Ideal Zb) : Subgroup G := Subgroup.closure {φ | IsFrob k P φ}

def deg (k : Fld) (P : Ideal Zb) (g : G) : ℤ := Classical.epsilon (IsDeg k P g)

def Phi (k : Fld) (P : Ideal Zb) : G := (Classical.epsilon (IsFrob k P))⁻¹

def nrm (k : Fld) (P : Ideal Zb) (s : ℂ) (g : G) : ℂ := (GaloisComparison.qq k P : ℂ) ^ ((deg k P g : ℂ) * s)

abbrev Mat (n : ℕ) (E : Type) : Type := Matrix (Fin n) (Fin n) E

section reps

variable {E : Type} [Field E] {n : ℕ}

def subgroupExtendByZero₃ {A : Type} [Zero A] {H : Subgroup G} (f : H → A) : G → A :=
  fun g => if h : g ∈ H then f ⟨g, h⟩ else 0

def ch {H : Subgroup G} (ρ : H →* Mat n E) : G → E := subgroupExtendByZero₃ fun g => (ρ g).trace

def Smooth {k : Fld} {P : Ideal Zb} (ρ : WW k P →* Mat n E) : Prop :=
  ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : WW k P, (g : G) ∈ LocalInertiaGroup k P → (g : G) ∈ Gal N → ρ g = 1

def Irred {H : Type} [Group H] (ρ : H →* Mat n E) : Prop := 0 < n ∧
  ∀ V : Submodule E (Fin n → E), (∀ g, ∀ v ∈ V, ρ g *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤

def Bdd {H : Type} [Group H] (ρ : H →* Mat n ℂ) : Prop := ∃ C : ℝ, ∀ g i j, ‖ρ g i j‖ ≤ C

def trOn (A : Mat n E) (U : Submodule E (Fin n → E)) : E :=
  if h : ∀ v ∈ U, A.mulVecLin v ∈ U then LinearMap.trace E U (A.mulVecLin.restrict h) else 0

def detOn (A : Mat n E) (U : Submodule E (Fin n → E)) : E :=
  if h : ∀ v ∈ U, A.mulVecLin v ∈ U then LinearMap.det (A.mulVecLin.restrict h) else 0

end reps

def IsCh (k : Fld) (P : Ideal Zb) (n : ℕ) (θ : G → ℂ) : Prop :=
  ∃ ρ : WW k P →* Mat n ℂ, Smooth ρ ∧ θ = ch ρ

def IsIrr (k : Fld) (P : Ideal Zb) (θ : G → ℂ) : Prop :=
  ∃ (n : ℕ) (ρ : WW k P →* Mat n ℂ), Smooth ρ ∧ Irred ρ ∧ Bdd ρ ∧ θ = ch ρ

def BoundedIrreducibleWeilCharacter (k : Fld) (P : Ideal Zb) : Type := {θ : G → ℂ // IsIrr k P θ}

def triv (H : Subgroup G) : G → ℂ := subgroupExtendByZero₃ fun _ : H => 1

theorem isIrr_triv (k : Fld) (P : Ideal Zb) : IsIrr k P (triv (WW k P)) := sorry

def trivialIrreducibleWeilCharacter (k : Fld) (P : Ideal Zb) : BoundedIrreducibleWeilCharacter k P := ⟨_, isIrr_triv k P⟩

def mk0 (k : Fld) (P : Ideal Zb) (θ : G → ℂ) : BoundedIrreducibleWeilCharacter k P := if h : IsIrr k P θ then ⟨θ, h⟩ else trivialIrreducibleWeilCharacter k P

def boundedConstituents (k : Fld) (P : Ideal Zb) (θ : G → ℂ) : Multiset (BoundedIrreducibleWeilCharacter k P) :=
  Classical.epsilon fun M => (M.map fun a => a.1).sum = θ

def dec (k : Fld) (P : Ideal Zb) (θ : G → ℂ) : Multiset (BoundedIrreducibleWeilCharacter k P × ℝ) :=
  Classical.epsilon fun M => (M.map fun a => a.1.1 * nrm k P a.2).sum = θ

def restrictConjCharacter (H : Subgroup G) (s : G) (θ : G → ℂ) : G → ℂ := subgroupExtendByZero₃ fun g : H => θ (s⁻¹ * g * s)

def induceCharacter (H H' : Subgroup G) (θ : G → ℂ) : G → ℂ :=
  subgroupExtendByZero₃ fun g : H => ∑ᶠ x : H ⧸ H'.subgroupOf H, θ ((x.out⁻¹ * g * x.out : H) : G)

def IsUnramifiedIrreducible {k : Fld} {P : Ideal Zb} (a : BoundedIrreducibleWeilCharacter k P) : Prop := ∀ g ∈ LocalInertiaGroup k P, a.1 g = 1

structure WeilDeligneRep₂ (k : Fld) (P : Ideal Zb) (E : Type) [Field E] (n : ℕ) where
  ρ : WW k P →* Mat n E
  N : Mat n E
  smooth : Smooth ρ
  nil : IsNilpotent N
  rel : ∀ w, ρ w * N = (GaloisComparison.qq k P : E) ^ deg k P w • (N * ρ w)

namespace WeilDeligneRep₂

variable {k : Fld} {P : Ideal Zb} {E : Type} [Field E] {n : ℕ}

instance instNonempty : Nonempty (WeilDeligneRep₂ k P E n) := sorry

def Iso (V V' : WeilDeligneRep₂ k P E n) : Prop :=
  ∃ X : GL (Fin n) E, X.val * V.N = V'.N * X.val ∧ ∀ w, X.val * V.ρ w = V'.ρ w * X.val

def IsFrobeniusSemisimple (V : WeilDeligneRep₂ k P E n) : Prop :=
  ∀ w : WW k P, (w : G) ∉ LocalInertiaGroup k P → Module.End.IsSemisimple (V.ρ w).mulVecLin

def IsFrobeniusSemisimplification (V V' : WeilDeligneRep₂ k P E n) : Prop := V'.N = V.N ∧ ∃ (F : WW k P) (u : GL (Fin n) E),
  IsFrob k P (F : G)⁻¹ ∧ IsNilpotent (u.val - 1) ∧ Commute u.val (V.ρ F) ∧
  Module.End.IsSemisimple (V'.ρ F).mulVecLin ∧ ∀ w, V'.ρ w = V.ρ w * (u ^ deg k P w).val

def map {E' : Type} [Field E'] (ι : E →+* E') (V : WeilDeligneRep₂ k P E n) : WeilDeligneRep₂ k P E' n where
  ρ := (RingHom.mapMatrix ι).toMonoidHom.comp V.ρ
  N := V.N.map ι
  smooth := V.smooth.imp fun _ h => ⟨h.1, fun g a b => by simp [h.2 g a b]⟩
  nil := V.nil.map (RingHom.mapMatrix ι)
  rel := fun w => by
    have := congrArg (RingHom.mapMatrix ι) (V.rel w)
    rw [map_mul] at this
    refine this.trans ?_
    ext i j; simp [Matrix.mul_apply]

def K (V : WeilDeligneRep₂ k P E n) (j : ℕ) : Submodule E (Fin n → E) :=
  LinearMap.ker V.N.mulVecLin ⊓ LinearMap.range (V.N ^ j).mulVecLin

def prim (V : WeilDeligneRep₂ k P E n) (j : ℕ) : G → E :=
  subgroupExtendByZero₃ fun w : WW k P => trOn (V.ρ w) (V.K j) - trOn (V.ρ w) (V.K (j + 1))

def par (V : WeilDeligneRep₂ k P ℂ n) : Multiset ((BoundedIrreducibleWeilCharacter k P × ℕ) × ℝ) :=
  ∑ j ∈ Finset.range n, (dec k P (V.prim j)).map fun c => ((c.1, j), c.2 - (j : ℝ) / 2)

def inv (V : WeilDeligneRep₂ k P E n) : Submodule E (Fin n → E) :=
  ⨅ σ : WW k P, ⨅ _ : (σ : G) ∈ LocalInertiaGroup k P, LinearMap.ker (V.ρ σ - 1).mulVecLin

def invN (V : WeilDeligneRep₂ k P E n) : Submodule E (Fin n → E) := V.inv ⊓ LinearMap.ker V.N.mulVecLin

def Fr (V : WeilDeligneRep₂ k P E n) : Mat n E := subgroupExtendByZero₃ (fun w => V.ρ w) (Phi k P)

def InverseLFactor₂ (V : WeilDeligneRep₂ k P ℂ n) (s : ℂ) : ℂ := detOn (1 - (GaloisComparison.qq k P : ℂ) ^ (-s) • V.Fr) V.invN

def IsSpecialUnramifiedTwist (V : WeilDeligneRep₂ k P E n) : Prop := ∃ (α : Eˣ) (X : GL (Fin n) E),
  X.val * V.N * X⁻¹.val = Matrix.of (fun i j : Fin n => if j.val = i.val + 1 then (1 : E) else 0) ∧
  ∀ w, X.val * V.ρ w * X⁻¹.val = Matrix.diagonal fun j : Fin n =>
    ((α ^ (-deg k P w) : Eˣ) : E) * (GaloisComparison.qq k P : E) ^ (-(deg k P w * j.val))

end WeilDeligneRep₂

section ladic

variable {l : ℕ} [Fact l.Prime] {n : ℕ}

def IsTameInertiaHom (k : Fld) (P : Ideal Zb) (t : G → Ql l) : Prop :=
  (∀ a ∈ LocalInertiaGroup k P, ∀ b ∈ LocalInertiaGroup k P, t (a * b) = t a + t b) ∧ ContinuousOn t (LocalInertiaGroup k P) ∧ ∃ a ∈ LocalInertiaGroup k P, t a ≠ 0

def IsAttachedWeilDeligne (k : Fld) (P : Ideal Zb) (r : G → Mat n (Ql l)) (V : WeilDeligneRep₂ k P (Ql l) n) : Prop :=
  ∃ (F : G) (t : G → Ql l), IsFrob k P F⁻¹ ∧ IsTameInertiaHom k P t ∧ ∀ (a : ℤ), ∀ σ ∈ LocalInertiaGroup k P, ∀ w : WW k P,
    (w : G) = F ^ a * σ → r w = V.ρ w * IsNilpotent.exp (t σ • V.N)

def wd (k : Fld) (P : Ideal Zb) (r : G → Mat n (Ql l)) : WeilDeligneRep₂ k P (Ql l) n :=
  Classical.epsilon (IsAttachedWeilDeligne k P r)

end ladic

end WeilDeligneTheory

end
end

section
new_file
set_option autoImplicit true
set_option maxSynthPendingDepth 1
attribute [-instance] SymplecticTransfer.fvMeas SymplecticTransfer.glMeas

open scoped NumberField Pointwise Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain MeasureTheory NumberField

noncomputable section

namespace WeilDeligneTheory

structure Pt where
  k : Fld
  fd : FiniteDimensional ℚ k
  v : HeightOneSpectrum (𝓞 k)
  P : Ideal Zb
  max : P.IsMaximal
  ov : P.under (𝓞 k) = v.asIdeal

namespace Pt

instance instNumberFieldSubtypeQbMemFldK (x : Pt) : NumberField x.k := sorry

abbrev K (x : Pt) : Type := x.v.adicCompletion x.k

abbrev D (x : Pt) : Subgroup G := AutomorphyLiftingStatement.loc x.k x.P

abbrev W (x : Pt) : Subgroup G := WW x.k x.P

abbrev q (x : Pt) : ℕ := GaloisComparison.qq x.k x.P

instance instMeasurableSpaceK (x : Pt) : MeasurableSpace x.K := borel _

def IsLocalExtension (x y : Pt) : Prop := x.k ≤ y.k ∧ x.P = y.P

def IsExt (x y : Pt) (f : x.K →+* y.K) : Prop := Continuous f ∧ ∀ (a : x.k) (b : y.k),
  (a : Qb) = b → f (algebraMap x.k x.K a) = algebraMap y.k y.K b

def nm (x y : Pt) (b : y.K) : x.K :=
  if h : ∃ f, IsExt x y f then (letI := h.choose.toAlgebra; Algebra.norm x.K b) else 0

def tr (x y : Pt) (b : y.K) : x.K :=
  if h : ∃ f, IsExt x y f then (letI := h.choose.toAlgebra; Algebra.trace x.K y.K b) else 0

def LocalNormGroup (x y : Pt) : Set x.Kˣ := {a | ∃ b : y.Kˣ, (a : x.K) = nm x y b}

def Ab (x y : Pt) : Prop := IsLocalExtension x y ∧ ∀ a ∈ x.D, ∀ b ∈ x.D, a * b * a⁻¹ * b⁻¹ ∈ y.D

def Unif (x : Pt) (π : x.K) : Prop := Valued.v π = WithZero.exp (-1 : ℤ)

end Pt

abbrev Ab (H : Subgroup G) : Type := TopologicalAbelianization H

def toAb {H : Subgroup G} (g : H) : Ab H := QuotientGroup.mk g

def IsPhiL (x : Pt) (φ : x.Kˣ →* Ab x.D) : Prop :=
  (∀ (π : x.Kˣ) (g : x.D), x.Unif π → φ π = toAb g → IsFrob x.k x.P g) ∧
  ∀ y : Pt, x.Ab y → (∀ (a : x.Kˣ) (g : x.D), φ a = toAb g → ((g : G) ∈ y.D ↔ a ∈ x.LocalNormGroup y)) ∧
    ∀ g : x.D, ∃ (a : x.Kˣ) (g' : x.D), φ a = toAb g' ∧ (g' : G)⁻¹ * g ∈ y.D

def localArtinMap₂ (x : Pt) : x.Kˣ →* Ab x.D := Classical.epsilon (IsPhiL x)

def weilReciprocityMap (x : Pt) : x.W →* x.Kˣ := Classical.epsilon fun r =>
  ∀ (w : x.W) (g : x.D), (g : G) = w → localArtinMap₂ x (r w) = (toAb g)⁻¹

def chQ (x : Pt) (χ : x.Kˣ →* ℂˣ) : G → ℂ := subgroupExtendByZero₃ fun w : x.W => (χ (weilReciprocityMap x w) : ℂ)

def nPsi (x : Pt) (ψ : AddChar x.K Circle) : ℤ :=
  sSup {n : ℤ | ∀ y : x.K, Valued.v y ≤ WithZero.exp n → ψ y = 1}

def cond (x : Pt) (χ : x.Kˣ →* ℂˣ) : ℕ := sInf {m : ℕ | ∀ u : x.Kˣ, Valued.v (u : x.K) = 1 →
  Valued.v ((u : x.K) - 1) ≤ WithZero.exp (-(m : ℤ)) → χ u = 1}

def Pt.O (x : Pt) : Set x.K := {y | Valued.v y ≤ 1}

def tate (x : Pt) (χ : x.Kˣ →* ℂˣ) (ψ : AddChar x.K Circle) (dx : Measure x.K) : ℂ :=
  if cond x χ = 0 then
    ((χ (Classical.epsilon fun π : x.Kˣ => x.Unif π) : ℂ) * x.q) ^ nPsi x ψ * (dx.real x.O : ℝ)
  else ∫ y in {y : x.K | Valued.v y = WithZero.exp ((cond x χ : ℤ) + nPsi x ψ)},
    (if h : y = 0 then 0 else ((χ (Units.mk0 y h))⁻¹ : ℂˣ) * (ψ y : ℂ)) ∂dx

def GoodPsi (x : Pt) (ψ : AddChar x.K Circle) : Prop := Continuous ψ ∧ ψ ≠ 1

abbrev EpsFun : Type := ∀ x : Pt, AddChar x.K Circle → Measure x.K → (G → ℂ) → ℂ

structure IsEps (e : EpsFun) : Prop where
  ne : ∀ x ψ dx n θ, GoodPsi x ψ → dx.IsAddHaarMeasure → IsCh x.k x.P n θ → e x ψ dx θ ≠ 0
  iso : ∀ (x : Pt) P' hP' ho' ψ dx n θ, ∀ s ∈ Gal x.k, P' = s • x.P → GoodPsi x ψ →
    dx.IsAddHaarMeasure → IsCh x.k x.P n θ →
    e ⟨x.k, x.fd, x.v, P', hP', ho'⟩ ψ dx (restrictConjCharacter (WW x.k P') s θ) = e x ψ dx θ
  add : ∀ x ψ dx n n' θ θ', GoodPsi x ψ → dx.IsAddHaarMeasure → IsCh x.k x.P n θ →
    IsCh x.k x.P n' θ' → e x ψ dx (θ + θ') = e x ψ dx θ * e x ψ dx θ'
  meas : ∀ x ψ dx n θ (a : NNReal), GoodPsi x ψ → dx.IsAddHaarMeasure → IsCh x.k x.P n θ → a ≠ 0 →
    e x ψ (a • dx) θ = (a : ℝ) ^ n * e x ψ dx θ
  ind : ∀ (x y : Pt) ψ ψ' dx dy n θ θ', x.IsLocalExtension y → GoodPsi x ψ → (∀ b, ψ' b = ψ (x.tr y b)) →
    dx.IsAddHaarMeasure → dy.IsAddHaarMeasure → IsCh y.k y.P n θ → IsCh y.k y.P n θ' →
    e x ψ dx (induceCharacter x.W y.W θ) * e y ψ' dy θ' = e x ψ dx (induceCharacter x.W y.W θ') * e y ψ' dy θ
  one : ∀ x ψ dx (χ : x.Kˣ →* ℂˣ), GoodPsi x ψ → dx.IsAddHaarMeasure → Continuous χ →
    e x ψ dx (chQ x χ) = tate x χ ψ dx

def deligneEpsilon : EpsFun := Classical.epsilon IsEps

def IsStd (x : Pt) (ψ : AddChar x.K Circle) : Prop := (∀ y ∈ x.O, ψ y = 1) ∧ ∀ a : x.k,
  (∀ w : HeightOneSpectrum (𝓞 x.k), w ≠ x.v → w.valuation x.k a ≤ 1) →
    ψ (algebraMap x.k x.K a) = Circle.exp (-(2 * Real.pi * (Algebra.trace ℚ x.k a : ℚ)))

def psi (x : Pt) : AddChar x.K Circle := Classical.epsilon (IsStd x)

def sd (x : Pt) (ψ : AddChar x.K Circle) : Measure x.K := Classical.epsilon fun dx =>
  dx.IsAddHaarMeasure ∧ dx.real x.O = (x.q : ℝ) ^ (-(nPsi x ψ : ℝ) / 2)

def standardEpsilon (x : Pt) (θ : G → ℂ) : ℂ := deligneEpsilon x (psi x) (sd x (psi x)) θ

def WeilDeligneRep₂.eps (x : Pt) {n : ℕ} (V : WeilDeligneRep₂ x.k x.P ℂ n) (ψ : AddChar x.K Circle) (s : ℂ) : ℂ :=
  deligneEpsilon x ψ (sd x ψ) (ch V.ρ * nrm x.k x.P s) *
    (detOn (-(x.q : ℂ) ^ (-s) • V.Fr) V.inv / detOn (-(x.q : ℂ) ^ (-s) • V.Fr) V.invN)

abbrev IdeleGroup₄ (k : Type) [Field k] [NumberField k] : Type :=
  (({w : InfinitePlace k // w.IsReal} → ℝˣ) × ({w : InfinitePlace k // w.IsComplex} → ℂˣ)) ×
    (FiniteAdeleRing (𝓞 k) k)ˣ

section

variable {k : Type} [Field k] [NumberField k]

def IsLocalIdeleAtFinitePlace (v : HeightOneSpectrum (𝓞 k)) (b : (v.adicCompletion k)ˣ) (a : IdeleGroup₄ k) : Prop :=
  a.1 = 1 ∧ a.2.val v = b ∧ ∀ w, w ≠ v → a.2.val w = 1

def principalIdele₄ (k : Type) [Field k] [NumberField k] : kˣ →* IdeleGroup₄ k :=
  ((MonoidHom.pi fun w : {w : InfinitePlace k // w.IsReal} =>
      Units.map (InfinitePlace.embedding_of_isReal w.2).toMonoidHom).prod
    (MonoidHom.pi fun w : {w : InfinitePlace k // w.IsComplex} =>
      Units.map w.1.embedding.toMonoidHom)).prod (FiniteAdeleRing.unitEmbedding (𝓞 k) k)

end

def IsConjAt (k : Fld) (v : InfinitePlace k) (c : G) : Prop := ∃ φ : Qb →+* ℂ,
  InfinitePlace.mk (φ.comp (algebraMap k Qb)) = v ∧ ∀ z, φ (c z) = (starRingEnd ℂ) (φ z)

def NmI (k L : Fld) [NumberField k] : Set (IdeleGroup₄ k) := {a |
  (∀ v P hP ho (y : Pt), Pt.IsLocalExtension ⟨k, inferInstance, v, P, hP, ho⟩ y → y.k = L →
    ∃ b : y.Kˣ, a.2.val v = Pt.nm ⟨k, inferInstance, v, P, hP, ho⟩ y b) ∧
  ∀ v c, IsConjAt k v.1 c → c ∉ Gal L → 0 < (a.1.1 v : ℝ)}

def AbG (k L : Fld) : Prop := k ≤ L ∧ FiniteDimensional ℚ L ∧
  ∀ a ∈ Gal k, ∀ b ∈ Gal k, a * b * a⁻¹ * b⁻¹ ∈ Gal L

def IsPhiG (k : Fld) [NumberField k] (φ : IdeleGroup₄ k →* Ab (Gal k)) : Prop := Continuous φ ∧
  (∀ v P hP ho (b : (v.adicCompletion k)ˣ) a (g : AutomorphyLiftingStatement.loc k P), IsLocalIdeleAtFinitePlace v b a →
    localArtinMap₂ ⟨k, inferInstance, v, P, hP, ho⟩ b = toAb g → φ a = toAb ⟨g, g.2.2⟩) ∧
  (∀ v (b : ℝˣ), (0 < (b : ℝ) → φ ((Pi.mulSingle v b, 1), 1) = 1) ∧ ((b : ℝ) < 0 →
    ∀ c : Gal k, IsConjAt k v.1 c → φ ((Pi.mulSingle v b, 1), 1) = toAb c)) ∧
  ∀ z, φ ((1, z), 1) = 1

def globalArtinMap₂ (k : Fld) [NumberField k] : IdeleGroup₄ k →* Ab (Gal k) := Classical.epsilon (IsPhiG k)

def hecke (k : Fld) [NumberField k] {A : Type} [CommGroup A] (χ : Gal k →* A) : IdeleGroup₄ k →* A :=
  Classical.epsilon fun μ => ∀ (a : IdeleGroup₄ k) (g : Gal k), globalArtinMap₂ k a = toAb g → μ a = (χ g)⁻¹

end WeilDeligneTheory

end
end

section
new_file
set_option autoImplicit true
set_option maxSynthPendingDepth 1

open scoped NumberField Pointwise Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField

noncomputable section

namespace WeilDeligneTheory

abbrev IrrF (x : Pt) : Type := BoundedIrreducibleWeilCharacter x.k x.P × ℕ

def seg (x : Pt) (j : ℕ) (s : ℂ) : G → ℂ := ∑ i ∈ Finset.range (j + 1), nrm x.k x.P (s + (j : ℂ) / 2 - i)

def indecomposableEpsilon (x : Pt) (ψ : AddChar x.K Circle) (a : IrrF x) (s : ℂ) : ℂ :=
  deligneEpsilon x ψ (sd x ψ) (a.1.1 * seg x a.2 s) * if IsUnramifiedIrreducible a.1 then
    ∏ i ∈ Finset.range a.2, -(a.1.1 (Phi x.k x.P) * (x.q : ℂ) ^ (-(s + (a.2 : ℂ) / 2 - (i + 1 : ℕ)))) else 1

def locOf (x : Pt) : SymmetricPowerDeduction.Loc where
  Irr := IrrF x
  dim a := ⌊(a.1.1 1).re⌋₊ * (a.2 + 1)
  one := (trivialIrreducibleWeilCharacter x.k x.P, 0)
  dual a := (mk0 x.k x.P fun g => a.1.1 g⁻¹, a.2)
  ten a b := (boundedConstituents x.k x.P (a.1.1 * b.1.1)).bind fun c =>
    (Multiset.range (min a.2 b.2 + 1)).map fun i => (c, a.2 + b.2 - 2 * i)
  cu a := (a.1, 0)
  len a := a.2 + 1
  unr a := a.2 = 0 ∧ IsUnramifiedIrreducible a.1
  ev a := a.1.1 (Phi x.k x.P)
  q := x.q
  Linv a s := if IsUnramifiedIrreducible a.1 then 1 - a.1.1 (Phi x.k x.P) * (x.q : ℂ) ^ (-(s + (a.2 : ℂ) / 2)) else 1
  eps := indecomposableEpsilon x (psi x)

abbrev Par (x : Pt) : Type := (locOf x).Par

def parameterOfCharacter (x : Pt) (θ : G → ℂ) : Par x := (dec x.k x.P θ).map fun c => ((c.1, 0), c.2)

def parameterOfQuasicharacter (x : Pt) (χ : x.Kˣ →* ℂˣ) : Par x := parameterOfCharacter x (chQ x χ)

def chP (x : Pt) (φ : Par x) : G → ℂ := (φ.map fun a => a.1.1.1 * seg x a.1.2 a.2).sum

def epsPsi (x : Pt) (ψ : AddChar x.K Circle) (φ : Par x) (s : ℂ) : ℂ :=
  (φ.map fun a => indecomposableEpsilon x ψ a.1 (s + a.2)).prod

def restrictIndecomposable (x y : Pt) (s : G) (a : IrrF x) : Multiset (IrrF y) :=
  (boundedConstituents y.k y.P (restrictConjCharacter y.W s a.1.1)).map fun c => (c, a.2)

def induceIndecomposable (x y : Pt) (s : G) (a : IrrF y) : Multiset (IrrF x) :=
  (boundedConstituents x.k x.P (restrictConjCharacter x.W s⁻¹ (induceCharacter (WW x.k y.P) y.W a.1.1))).map fun c => (c, a.2)

def mv (x y : Pt) : G := Classical.epsilon fun s => s ∈ Gal x.k ∧ y.P = s • x.P

def localLambdaFactor (x y : Pt) : ℂ :=
  standardEpsilon x (restrictConjCharacter x.W (mv x y)⁻¹ (induceCharacter (WW x.k y.P) y.W (triv y.W))) / standardEpsilon y (triv y.W)

def realEpsilon : SymmetricPowerDeduction.RI → ℂ → ℂ
  | .inl a, _ => Complex.I ^ a.1.toNat
  | .inr a, _ => Complex.I ^ ((a.1 : ℕ) + 1)

def locR : SymmetricPowerDeduction.Loc where
  Irr := SymmetricPowerDeduction.RI
  dim := SymmetricPowerDeduction.RI.dim
  one := .inl (false, 0)
  dual := SymmetricPowerDeduction.RI.dual
  ten := SymmetricPowerDeduction.RI.realWeilTensorDecomposition
  cu a := a
  len _ := 1
  unr _ := False
  ev _ := 0
  q := 0
  Linv := SymmetricPowerDeduction.RI.RealWeilLFactorInv
  eps := realEpsilon

theorem exists_over (k : Fld) [NumberField k] (v : HeightOneSpectrum (𝓞 k)) :
    ∃ P : Ideal Zb, P.IsMaximal ∧ P.under (𝓞 k) = v.asIdeal := sorry

def ptV (k : Fld) [NumberField k] (v : HeightOneSpectrum (𝓞 k)) : Pt :=
  ⟨k, inferInstance, v, (exists_over k v).choose, (exists_over k v).choose_spec.1,
    (exists_over k v).choose_spec.2⟩

def ptP (k : Fld) (fd : FiniteDimensional ℚ k) (P : Ideal Zb) (hP : P.IsMaximal) : Pt :=
  haveI : NumberField k := { to_finiteDimensional := fd }
  haveI : (P.under (𝓞 k)).IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal P
  ⟨k, fd, ⟨P.under (𝓞 k), inferInstance, Ring.ne_bot_of_isMaximal_of_not_isField inferInstance
    (RingOfIntegers.not_isField k)⟩, P, hP, rfl⟩

open SymmetricPowerDeduction

abbrev pt (K : TotallyRealSubfield) (v : TotallyRealFieldFinitePlace K) : Pt := ptV K.K v

end WeilDeligneTheory

end
end

section
new_file
set_option autoImplicit true
set_option maxSynthPendingDepth 1

open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open scoped Pointwise
set_option linter.unusedSectionVars false

noncomputable section

namespace AutomorphicRepresentationsGL

open AutomorphicComparison (Rp GLv)
open SymmetricPowerDeduction.Loc WeilDeligneTheory

def reidx {A : Type} [CommRing A] {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (e : ι' ≃ ι) (ρ : Rp (GL ι A)) : Rp (GL ι' A) :=
  ⟨ρ.Y, ρ.π.comp (Units.map (Matrix.reindexAlgEquiv A A e).toMulEquiv.toMonoidHom)⟩

abbrev RecFun (x : Pt) : Type 1 :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Rp (GLv ι x.v) → Par x

structure IsRec (x : Pt) (r : RecFun x) : Prop where
  iso : ∀ ι [Fintype ι] [DecidableEq ι] ι' [Fintype ι'] [DecidableEq ι'] (e : ι' ≃ ι) ρ ρ',
    Rp.Good ρ → IsIsomorphicRep (reidx e ρ) ρ' → r ι ρ = r ι' ρ'
  inj : ∀ ι [Fintype ι] [DecidableEq ι] ρ ρ', Rp.Good ρ → Rp.Good ρ' → r ι ρ = r ι ρ' → IsIsomorphicRep ρ ρ'
  dim : ∀ ι [Fintype ι] [DecidableEq ι] ρ, Rp.Good ρ → parameterDim (r ι ρ) = Fintype.card ι
  surj : ∀ ι [Fintype ι] [DecidableEq ι] (φ : Par x), parameterDim φ = Fintype.card ι →
    ∃ ρ, Rp.Good ρ ∧ r ι ρ = φ
  gl1 : ∀ χ : x.Kˣ →* ℂˣ, Continuous χ →
    r (Fin 1) (twC (triv _) (χ.comp GeneralLinearGroup.det)) = parameterOfQuasicharacter x χ
  pair : ∀ (n m : ℕ) (ρ : Rp (GLv (Fin n) x.v)) (ρ' : Rp (GLv (Fin m) x.v)) ψ P Pd ε, 0 < n → 0 < m →
    ρ.Good → ρ'.Good → GoodPsi x ψ → Generic ρ ψ → Generic ρ' ψ → HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε → ∀ s : ℂ,
      P.eval ((SymplecticTransfer.qv x.v : ℂ) ^ (-s)) = ParameterLFactorInv (tenP (r _ ρ) (r _ ρ')) s ∧
      Pd.eval ((SymplecticTransfer.qv x.v : ℂ) ^ (-s)) = ParameterLFactorInv (dualP (tenP (r _ ρ) (r _ ρ'))) s ∧
      ε s = epsPsi x ψ (tenP (r _ ρ) (r _ ρ')) s
  tw : ∀ ι [Fintype ι] [DecidableEq ι] ρ (χ : x.Kˣ →* ℂˣ), Rp.Good ρ → Continuous χ →
    r ι (twC ρ (χ.comp GeneralLinearGroup.det)) = tenP (r ι ρ) (parameterOfQuasicharacter x χ)
  cc : ∀ ι [Fintype ι] [DecidableEq ι] ρ ω (n : ℕ) (σ : x.W →* Mat n ℂ), Rp.Good ρ → IsLocalCentralCharacter ρ ω →
    Smooth σ → ch σ = chP x (r ι ρ) → ∀ w, (σ w).det = ω (weilReciprocityMap x w)
  dual : ∀ ι [Fintype ι] [DecidableEq ι] ρ ρ', Rp.Good ρ → Rp.Good ρ' → IsDual ρ ρ' →
    r ι ρ' = dualP (r ι ρ)
  sc : ∀ ι [Fintype ι] [DecidableEq ι] [LinearOrder ι] ρ, Nonempty ι → Rp.Good ρ →
    (SCusp ρ ↔ ∃ a t, r ι ρ = {((a, 0), t)})
  seg : ∀ (n : ℕ) (β : SymplecticTransfer.Blocks n) (π : ∀ i, Rp (GLv (β.B i) x.v)) a (t : ℝ) ρ, 0 < n →
    (∀ i, (π i).Good ∧ r _ (π i) = {((a, 0), t)}) → Rp.Good ρ →
    AutomorphicComparison.Quo (AutomorphicComparison.ParabolicInducedSpace β π fun i => -rhoB β.r i) ρ → r _ ρ = {((a, β.r - 1), t)}
  lang : ∀ (n : ℕ) (β : SymplecticTransfer.Blocks n) (π : ∀ i, Rp (GLv (β.B i) x.v)) (a : Fin β.r → IrrF x × ℝ) ρ,
    (∀ i, (π i).Good ∧ r _ (π i) = {a i}) → (∀ i j, i < j → ¬ ZelevinskySegmentPrecedes (l := locOf x) (a i) (a j)) →
    Rp.Good ρ → AutomorphicComparison.Quo (AutomorphicComparison.ParabolicInducedSpace β π 0) ρ → r _ ρ = ∑ i, {a i}

def resP (x y : Pt) (s : CharactersWithLocalConditions.G) (φ : Par x) : Par y :=
  φ.bind fun a => (restrictIndecomposable x y s a.1).map fun c => (c, a.2)

def IsRecs (r : ∀ x : Pt, RecFun x) : Prop := (∀ x, IsRec x (r x)) ∧
  ∀ (x y : Pt) (s : CharactersWithLocalConditions.G) (c : x.K ≃+* y.K), y.P = s • x.P → Continuous c →
    (∀ a : x.k, ∃ b : y.k, (b : CharactersWithLocalConditions.Qb) = s a ∧ c (algebraMap x.k x.K a) = algebraMap y.k y.K b) →
    (∀ b : y.k, ∃ a : x.k, (b : CharactersWithLocalConditions.Qb) = s a) →
    ∀ ι [Fintype ι] [DecidableEq ι] (ρ : Rp (GLv ι y.v)), ρ.Good →
      r y ι ρ = resP x y s (r x ι ⟨ρ.Y, ρ.π.comp (GeneralLinearGroup.map c.toRingHom)⟩)

def rec' : ∀ x : Pt, RecFun x := Classical.epsilon IsRecs

def JPSSRankinSelbergLocalFactors : Prop := ∀ (x : Pt) (n m : ℕ) (ρ : Rp (GLv (Fin n) x.v)) (ρ' : Rp (GLv (Fin m) x.v)) ψ,
  0 < n → 0 < m → ρ.Good → ρ'.Good → GoodPsi x ψ → Generic ρ ψ → Generic ρ' ψ →
  ∃ P Pd ε, HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε

def Cusp.par (x : Pt) {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] (π : Cusp x.k ι) : Par x :=
  rec' x ι (π.loc x.v)

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def FiniteAdelicGLAwayFrom (S : Finset (AdelicSymplecticBasics.Pl K)) (n : ℕ) : Subgroup (GL (Fin n) (FiniteAdeles₄ K)) :=
  ⨅ v ∈ S, (GeneralLinearGroup.map (ev v)).ker

end AutomorphicRepresentationsGL

end
end

section
new_file
set_option autoImplicit true
set_option maxSynthPendingDepth 1

open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false

noncomputable section

namespace AutomorphicRepresentationsGL

open SymmetricPowerDeduction

section gen

variable {K : Type} [Field K] [NumberField K]

def chV (χ : Hecke K) : Submodule ℂ (GA K (Fin 1) → ℂ) := Submodule.span ℂ {fun g => (χ.χ (adelicDet g) : ℂ)}

def CharCusp : Prop := ∀ (K : Type) [Field K] [NumberField K] (χ : Hecke K), IsCusp (chV χ)

def Hecke.one (K : Type) [Field K] [NumberField K] : Hecke K := ⟨1, continuous_const, fun _ => rfl⟩

def Hecke.loc (χ : Hecke K) (v : AdelicSymplecticBasics.Pl K) : (AdelicSymplecticBasics.Fv K v)ˣ →* ℂˣ :=
  Classical.epsilon fun c => ∀ x, c x = χ.χ (localIdeleEmbedding₂ v x)

def IsArt {k : CharactersWithLocalConditions.Fld} [NumberField k] (χ : CharactersWithLocalConditions.Gal k →* ℂˣ) (c : Hecke k) : Prop :=
  ∀ a, c.χ a = WeilDeligneTheory.hecke k χ a

variable (K) in
def UC : Type := {p : Σ n : ℕ, Cusp K (Fin n) // 0 < p.1 ∧ p.2.Unitary}

variable [h : Fact CharCusp]

def Hecke.cusp (χ : Hecke K) : Cusp K (Fin 1) := ⟨chV χ, h.out K χ⟩

end gen

end AutomorphicRepresentationsGL

end
end

section
new_file
set_option autoImplicit true
set_option maxSynthPendingDepth 1

open NumberField IsDedekindDomain MeasureTheory Filter
set_option linter.unusedSectionVars false

noncomputable section

namespace SymplecticTransfer

open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] (v : Pl F)
variable {v}

theorem mem_int_iff (x : Fv F v) : x ∈ v.adicCompletionIntegers F ↔ ‖x‖ ≤ 1 := sorry

end SymplecticTransfer

end
end

section
new_file
set_option autoImplicit true
set_option maxSynthPendingDepth 1

section

open NumberField IsDedekindDomain Matrix MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false

noncomputable section

namespace SymplecticTransfer

open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
omit [IsTotallyReal F]

instance infPl : Infinite (Pl F) := have := ‹NumberField F›; sorry

end SymplecticTransfer

end

end

end

section
new_file
set_option autoImplicit true
set_option maxSynthPendingDepth 1

section

open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open scoped Pointwise Classical

noncomputable section

namespace AutomorphicRepresentationsGL

open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc

section

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def Cusp.parameterAtEmbedding (π : Cusp K (Fin n)) (φ : K →+* ℂ) : Multiset (ℤ × ℂ) :=
  if h : (InfinitePlace.mk φ).IsReal then restrictRealParameterToComplex (π.parR ⟨_, h⟩) else
  if φ = (InfinitePlace.mk φ).embedding then π.parC ⟨_, InfinitePlace.not_isReal_iff_isComplex.1 h⟩
  else (π.parC ⟨_, InfinitePlace.not_isReal_iff_isComplex.1 h⟩).map fun a => (-a.1, a.2)

end

structure CycExt (k k' : Fld) [NumberField k] [NumberField k'] (d : ℕ) (s : G) (σ : k' ≃+* k')
    (η : Hecke k) : Prop where
  le : k ≤ k'
  mem : s ∈ Gal k
  res : ∀ a : k', (σ a : Qb) = s a
  hom : ∃ ξ : Gal k →* Multiplicative (ZMod d), (∀ g, ξ g = 1 ↔ (g : G) ∈ Gal k') ∧
    ξ ⟨s, mem⟩ = Multiplicative.ofAdd 1
  eta : ∃ χ : Gal k →* ℂˣ, (∀ g, χ g = 1 ↔ (g : G) ∈ Gal k') ∧ IsArt χ η

section

variable {k k' : Fld} [NumberField k] [NumberField k'] {n m : ℕ}

def incl (h : k ≤ k') : k →+* k' := (IntermediateField.inclusion h).toRingHom

end

end AutomorphicRepresentationsGL

end

end

end

section
new_file
set_option autoImplicit true
set_option maxSynthPendingDepth 1

open scoped TensorProduct NNReal
open Ideal

namespace PadicHodge

noncomputable section

section

variable {R S : Type} [CommRing R] [CommRing S] (I : Ideal R) (J : Ideal S) (f : R →+* S)
  (h : I ≤ J.comap f)

def compLev (n : ℕ) : AdicCompletion I R →+* S ⧸ J ^ n :=
  (Ideal.quotientMap (J ^ n) f ((Ideal.pow_right_mono h n).trans (Ideal.le_comap_pow f n))).comp
    (AdicCompletion.evalₐ I n).toRingHom

theorem factorPow_comp_completionLevel {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow J hle).comp (compLev I J f h n) = compLev I J f h m := sorry

def compMap : AdicCompletion I R →+* AdicCompletion J S :=
  AdicCompletion.liftRingHom J (compLev I J f h) (factorPow_comp_completionLevel I J f h)

theorem compMap_of (x : R) : compMap I J f h (algebraMap R _ x) = algebraMap S _ (f x) := sorry

end

abbrev PadicCompletionRing₂ (p : ℕ) (R : Type) [CommRing R] : Type := AdicCompletion (span {(p : R)}) R

def padicCompletionMap₂ (p : ℕ) {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : PadicCompletionRing₂ p R →+* PadicCompletionRing₂ p S :=
  compMap _ _ f (by simp [span_le])

variable (p : ℕ) [Fact p.Prime]

abbrev Qp : Type := PadicAlgCl p

abbrev Γ : Type := PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p

abbrev PadicComplexIntegers₃ : Type := 𝓞_ℂ_[p]

variable {p}

theorem isometry_gal (g : Γ p) : Isometry g := sorry

def σC (g : Γ p) : ℂ_[p] →+* ℂ_[p] :=
  UniformSpace.Completion.mapRingHom (g : Qp p →+* Qp p) (isometry_gal g).continuous

theorem σC_coe (g : Γ p) (x : Qp p) : σC g (x : ℂ_[p]) = (g x : Qp p) := sorry

theorem norm_σC (g : Γ p) (x : ℂ_[p]) : ‖σC g x‖ = ‖x‖ := sorry

theorem mem_padicComplexInt_iff_norm_le_one₃ (x : ℂ_[p]) : x ∈ 𝓞_ℂ_[p] ↔ ‖x‖ ≤ 1 := sorry

def σO (g : Γ p) : PadicComplexIntegers₃ p →+* PadicComplexIntegers₃ p :=
  (σC g).restrict _ _ fun x hx => by
    rw [mem_padicComplexInt_iff_norm_le_one₃] at hx ⊢
    rwa [norm_σC]

theorem p_ne_zero : (p : ℂ_[p]) ≠ 0 := sorry

instance instFactNotIsUnitPadicComplexIntegers₃Cast : Fact ¬ IsUnit (p : PadicComplexIntegers₃ p) := sorry

instance instIsAdicCompletePadicComplexIntegers₃SpanSingletonSetCast : IsAdicComplete (span {(p : PadicComplexIntegers₃ p)}) (PadicComplexIntegers₃ p) := sorry

variable (p)

abbrev Fl : Type := PreTilt (PadicComplexIntegers₃ p) p

abbrev Ainf : Type := WittVector p (Fl p)

abbrev θ : Ainf p →+* PadicComplexIntegers₃ p := WittVector.fontaineTheta (PadicComplexIntegers₃ p) p

def zpW (R : Type) [CommRing R] [CharP R p] : ℤ_[p] →+* WittVector p R :=
  (WittVector.map (ZMod.castHom (dvd_refl p) R)).comp (WittVector.fromPadicInt p)

instance instAlgebraPadicIntAinf : Algebra ℤ_[p] (Ainf p) := (zpW p (Fl p)).toAlgebra

variable {p}

theorem wittVector_map_padicInt {R S : Type} [CommRing R] [CharP R p] [CommRing S] [CharP S p] (f : R →+* S)
    (a : ℤ_[p]) : WittVector.map f (zpW p R a) = zpW p S a := sorry

def σP (g : Γ p) : ModP (PadicComplexIntegers₃ p) p →+* ModP (PadicComplexIntegers₃ p) p :=
  Ideal.quotientMap _ (σO g) (by simp [span_le])

def σF (g : Γ p) : Fl p →+* Fl p := Perfection.map p (σP g)

def σA (g : Γ p) : Ainf p →ₐ[ℤ_[p]] Ainf p := { toRingHom := WittVector.map (σF g), commutes' := wittVector_map_padicInt _ }

def φA : Ainf p →ₐ[ℤ_[p]] Ainf p := { toRingHom := WittVector.map (frobenius (Fl p) p), commutes' := wittVector_map_padicInt _ }

abbrev tm (x : Fl p) : Ainf p := WittVector.teichmuller p x

theorem θ_σA (g : Γ p) (x : Ainf p) : θ p (σA g x) = σO g (θ p x) := sorry

end

end PadicHodge

end

section
new_file
set_option autoImplicit true
set_option maxSynthPendingDepth 1

open scoped TensorProduct Nat
open Ideal

namespace PadicHodge

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def AinfP : Type := Localization.Away (p : Ainf p)

instance instCommRingAinfP : CommRing (AinfP p) := inferInstanceAs (CommRing (Localization.Away (p : Ainf p)))

instance instAlgebraAinfAinfP : Algebra (Ainf p) (AinfP p) := inferInstanceAs (Algebra _ (Localization.Away (p : Ainf p)))

instance instAlgebraPadicIntAinfP : Algebra ℤ_[p] (AinfP p) := inferInstanceAs (Algebra _ (Localization.Away (p : Ainf p)))

instance instAwayAinfCastAinfP : IsLocalization.Away (p : Ainf p) (AinfP p) := sorry

def kerP : Ideal (AinfP p) := RingHom.ker (fontaineThetaInvertP (PadicComplexIntegers₃ p) p)

def dividedPowerGenerators : Set (AinfP p) :=
  {y | ∃ x : Ainf p, θ p x = 0 ∧ ∃ n : ℕ, (n ! : AinfP p) * y = algebraMap _ _ x ^ n}

def Acris0 : Subalgebra (Ainf p) (AinfP p) := Algebra.adjoin _ (dividedPowerGenerators p)

def Acris : Type := PadicCompletionRing₂ p (Acris0 p)

instance instCommRingAcris : CommRing (Acris p) := inferInstanceAs (CommRing (PadicCompletionRing₂ p (Acris0 p)))

instance instAlgebraAinfAcris : Algebra (Ainf p) (Acris p) := inferInstanceAs (Algebra _ (PadicCompletionRing₂ p (Acris0 p)))

def muSet : Set (Ainf p) := {y | ∃ e : Fl p, e.untilt = 1 ∧ e ≠ 1 ∧ y = tm e - 1}

def muMon : Submonoid (Acris p) := (Submonoid.closure (muSet p)).map (algebraMap (Ainf p) (Acris p))

def Bcris : Type := Localization (muMon p)

instance instCommRingBcris : CommRing (Bcris p) := inferInstanceAs (CommRing (Localization (muMon p)))

instance instAlgebraAcrisBcris : Algebra (Acris p) (Bcris p) := inferInstanceAs (Algebra _ (Localization (muMon p)))

instance instIsLocalizationAcrisMuMonBcris : IsLocalization (muMon p) (Bcris p) := sorry

instance instAlgebraPadicIntBcris : Algebra ℤ_[p] (Bcris p) := ((algebraMap (Acris p) (Bcris p)).comp
  ((algebraMap (Ainf p) (Acris p)).comp (algebraMap ℤ_[p] (Ainf p)))).toAlgebra

abbrev Bst : Type := Polynomial (Bcris p)

abbrev BdRPlus : Type := BDeRhamPlus (PadicComplexIntegers₃ p) p

instance instAlgebraAinfPBdRp : Algebra (AinfP p) (BdRPlus p) :=
  inferInstanceAs (Algebra (AinfP p) (AdicCompletion (kerP p) (AinfP p)))

abbrev BdR : Type := BDeRham (PadicComplexIntegers₃ p) p

instance instCommRingBdR : CommRing (BdR p) := inferInstanceAs (CommRing (Localization _))

instance instAlgebraBdRpBdR : Algebra (BdRPlus p) (BdR p) := inferInstanceAs (Algebra (BdRPlus p) (Localization _))

instance instAlgebraPadicIntBdR : Algebra ℤ_[p] (BdR p) := ((algebraMap (BdRPlus p) (BdR p)).comp
  ((algebraMap (AinfP p) (BdRPlus p)).comp (algebraMap ℤ_[p] (AinfP p)))).toAlgebra

variable {p}

def extP (f : Ainf p →ₐ[ℤ_[p]] Ainf p) : AinfP p →+* AinfP p :=
  IsLocalization.map (M := Submonoid.powers (p : Ainf p)) (T := Submonoid.powers (p : Ainf p)) _
    (f : Ainf p →+* Ainf p) (by rintro _ ⟨n, rfl⟩; exact ⟨n, by simp⟩)

theorem ainfExtension_algebraMap (f : Ainf p →ₐ[ℤ_[p]] Ainf p) (x : Ainf p) :
    extP f (algebraMap _ _ x) = algebraMap _ _ (f x) := sorry

structure Good (f : Ainf p →ₐ[ℤ_[p]] Ainf p) : Prop where
  pd : ∀ y ∈ dividedPowerGenerators p, extP f y ∈ Acris0 p
  mu : ∀ y ∈ muSet p, f y ∈ muSet p

theorem Good.mem {f : Ainf p →ₐ[ℤ_[p]] Ainf p} (h : Good f) : ∀ y ∈ Acris0 p, extP f y ∈ Acris0 p := sorry

def extA {f : Ainf p →ₐ[ℤ_[p]] Ainf p} (h : Good f) : Acris p →+* Acris p :=
  padicCompletionMap₂ p ((extP f).restrict _ _ h.mem)

theorem ainfExtension_algebraMap_of_good {f : Ainf p →ₐ[ℤ_[p]] Ainf p} (h : Good f) (x : Ainf p) :
    extA h (algebraMap _ _ x) = algebraMap _ _ (f x) := sorry

def extB {f : Ainf p →ₐ[ℤ_[p]] Ainf p} (h : Good f) : Bcris p →ₐ[ℤ_[p]] Bcris p where
  toRingHom := IsLocalization.map (M := muMon p) (T := muMon p) _ (extA h) (by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨f x, ?_, (ainfExtension_algebraMap_of_good h x).symm⟩
      exact (Submonoid.closure_le (S := (Submonoid.closure (muSet p)).comap f)).2
        (fun y hy => Submonoid.subset_closure (h.mu y hy)) hx)
  commutes' a := by
    change IsLocalization.map _ _ _ (algebraMap (Acris p) _ (algebraMap (Ainf p) _
      (algebraMap _ _ a))) = algebraMap (Acris p) _ (algebraMap (Ainf p) _ (algebraMap _ _ a))
    refine (IsLocalization.map_eq _ _).trans (congrArg _ ?_)
    rw [ainfExtension_algebraMap_of_good, AlgHom.commutes]

theorem σF_injective (g : Γ p) : Function.Injective (σF g) := sorry

theorem good_σ (g : Γ p) : Good (σA g) := sorry

theorem φA_sub (x : Ainf p) : ∃ w, φA x = x ^ p + p * w := sorry

theorem good_φ : Good (φA (p := p)) := sorry

def σB (g : Γ p) : Bcris p →ₐ[ℤ_[p]] Bcris p := extB (good_σ g)

def φB : Bcris p →ₐ[ℤ_[p]] Bcris p := extB good_φ

def IsLog (e : Fl p) (y : Acris p) : Prop :=
  ∀ k : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ s : Acris0 p,
    (N ! : AinfP p) * s = algebraMap (Ainf p) _
      (∑ n ∈ Finset.range N, (-1) ^ n * ((N ! / (n + 1) : ℕ) : Ainf p) * (tm e - 1) ^ (n + 1)) ∧
    AdicCompletion.evalₐ (span {(p : Acris0 p)}) k y = Ideal.Quotient.mk _ s

def logT (e : Fl p) : Acris p := Classical.epsilon (IsLog e)

variable (p) in
def pb : Fl p := Classical.epsilon fun x => x.untilt = p

def kummerCocycle₃ (g : Γ p) : Fl p := Classical.epsilon fun e => σF g (pb p) = e * pb p

def σS (g : Γ p) : Bst p →ₐ[ℤ_[p]] Bst p :=
  Polynomial.eval₂AlgHom ((IsScalarTower.toAlgHom ℤ_[p] (Bcris p) (Bst p)).comp (σB g))
    (Polynomial.X + Polynomial.C (algebraMap (Acris p) _ (logT (kummerCocycle₃ g)))) fun _ => Commute.all _ _

def φS : Bst p →ₐ[ℤ_[p]] Bst p :=
  Polynomial.eval₂AlgHom ((IsScalarTower.toAlgHom ℤ_[p] (Bcris p) (Bst p)).comp φB)
    ((p : Bst p) * Polynomial.X) fun _ => Commute.all _ _

def BstMonodromy : Bst p →ₗ[ℤ_[p]] Bst p := - (Polynomial.derivative).restrictScalars ℤ_[p]

theorem ker_σ (g : Γ p) : kerP p ≤ (kerP p).comap (extP (σA g)) := sorry

def σDp (g : Γ p) : BdRPlus p →+* BdRPlus p := compMap _ _ (extP (σA g)) (ker_σ g)

theorem gen_σ (g : Γ p) (a : AinfP p) (h : kerP p = span {a}) :
    kerP p = span {extP (σA g) a} := sorry

variable (p) in
def deRhamSubmonoid : Submonoid (BdRPlus p) := Submonoid.closure (algebraMap (AinfP p) (BdRPlus p) ''
  {a | kerP p = span {a}})

instance instIsLocalizationBdRpDeRhamSubmonoidBdR : IsLocalization (deRhamSubmonoid p) (BdR p) := sorry

def σD (g : Γ p) : BdR p →ₐ[ℤ_[p]] BdR p where
  toRingHom := IsLocalization.map (M := deRhamSubmonoid p) (T := deRhamSubmonoid p) (BdR p) (σDp g) (by
    refine Submonoid.closure_le.2 ?_
    rintro _ ⟨a, ha, rfl⟩
    exact Submonoid.subset_closure ⟨_, gen_σ g a ha, (compMap_of _ _ _ (ker_σ g) a).symm⟩)
  commutes' a := by
    change IsLocalization.map _ _ _ (algebraMap (BdRPlus p) _ (algebraMap (AinfP p) _
      (algebraMap (Ainf p) _ (algebraMap _ _ a)))) = algebraMap (BdRPlus p) _ (algebraMap (AinfP p) _
      (algebraMap (Ainf p) _ (algebraMap _ _ a)))
    refine (IsLocalization.map_eq _ _).trans (congrArg _ ?_)
    refine (compMap_of _ _ _ (ker_σ g) _).trans ?_
    rw [ainfExtension_algebraMap, AlgHom.commutes]
    rfl

end

end PadicHodge

end

section
new_file
set_option autoImplicit true
set_option maxSynthPendingDepth 1

open scoped TensorProduct Matrix

namespace PadicHodge

noncomputable section

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

abbrev LRep (p : ℕ) [Fact p.Prime] (n : ℕ) : Type := Γ p → GL (Fin n) (Qp p)

def IsRepL (H : Subgroup (Γ p)) (ρ : LRep p n) : Prop :=
  IsOpen (H : Set (Γ p)) ∧ (∀ a ∈ H, ∀ b ∈ H, ρ (a * b) = ρ a * ρ b) ∧
    ContinuousOn (fun g => (ρ g).val) H

section

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R (Qp p)] [Algebra R B]

def algClosureTensorMap (f : B →ₐ[R] B) : Qp p ⊗[R] B →ₐ[Qp p] Qp p ⊗[R] B :=
  Algebra.TensorProduct.map (AlgHom.id _ _) f

def act (σ : Γ p → B →ₐ[R] B) (ρ : LRep p n) (g : Γ p)
    (W : Matrix (Fin n) (Fin n) (Qp p ⊗[R] B)) : Matrix (Fin n) (Fin n) (Qp p ⊗[R] B) :=
  (ρ g).val.map (algebraMap _ _) * W.map (algClosureTensorMap (σ g))

def Adm (σ : Γ p → B →ₐ[R] B) (H : Subgroup (Γ p)) (ρ : LRep p n) : Prop :=
  ∃ W : GL (Fin n) (Qp p ⊗[R] B), ∀ g ∈ H, act σ ρ g W.val = W.val

end

def Crys (H : Subgroup (Γ p)) (ρ : LRep p n) : Prop := IsRepL H ρ ∧ Adm σB H ρ

def SSt (H : Subgroup (Γ p)) (ρ : LRep p n) : Prop := IsRepL H ρ ∧ Adm σS H ρ

def DeR (H : Subgroup (Γ p)) (ρ : LRep p n) : Prop := IsRepL H ρ ∧ Adm σD H ρ

def epsL (g : Γ p) : (Qp p)ˣ :=
  Units.map (algebraMap ℤ_[p] (Qp p)).toMonoidHom (cyclotomicCharacter (Qp p) p g.toRingEquiv)

def σCa (g : Γ p) : ℂ_[p] →ₐ[ℚ_[p]] ℂ_[p] where
  toRingHom := σC g
  commutes' a := by
    change σC g (algebraMap _ _ a) = _
    rw [IsScalarTower.algebraMap_apply ℚ_[p] (Qp p) ℂ_[p], ← PadicComplex.coe_eq, σC_coe,
      AlgEquiv.commutes]

def HodgeTateSpace (H : Subgroup (Γ p)) (ρ : LRep p n) (γ : Γ p) (i : ℤ) :
    Submodule (Qp p) (Fin n → Qp p ⊗[ℚ_[p]] ℂ_[p]) where
  carrier := {x | (∀ g ∈ H, ((epsL g ^ i : (Qp p)ˣ) : Qp p) •
      ((ρ g).val.map (algebraMap _ _) *ᵥ fun l => algClosureTensorMap (σCa g) (x l)) = x) ∧
    ∀ a : Qp p, (∀ g ∈ H, g a = a) → ∀ l, γ a • x l = ((1 : Qp p) ⊗ₜ (a : ℂ_[p])) * x l}
  zero_mem' := ⟨fun g _ => by
    rw [show (fun l => algClosureTensorMap (σCa g) ((0 : Fin n → _) l)) = 0 from funext fun _ => map_zero _]
    simp, by simp⟩
  add_mem' := fun {x y} hx hy => ⟨fun g hg => by
    rw [show (fun l => algClosureTensorMap (σCa g) ((x + y) l)) =
      (fun l => algClosureTensorMap (σCa g) (x l)) + fun l => algClosureTensorMap (σCa g) (y l) from funext fun _ => map_add _ _ _,
      Matrix.mulVec_add, smul_add, hx.1 g hg, hy.1 g hg],
    fun a ha l => by rw [Pi.add_apply, smul_add, mul_add, hx.2 a ha, hy.2 a ha]⟩
  smul_mem' := fun c x hx => ⟨fun g hg => by
    rw [show (fun l => algClosureTensorMap (σCa g) ((c • x) l)) =
      c • (fun l => algClosureTensorMap (σCa g) (x l)) from funext fun l => map_smul _ c (x l),
      Matrix.mulVec_smul, smul_comm, hx.1 g hg],
    fun a ha l => by rw [Pi.smul_apply, smul_comm, hx.2 a ha, mul_smul_comm]⟩

def HasHT (H : Subgroup (Γ p)) (ρ : LRep p n) (γ : Γ p) (M : Multiset ℤ) : Prop :=
  ∀ i, M.count i = Module.finrank (Qp p) (HodgeTateSpace H ρ γ i)

def Deg (g : Γ p) (a b : ℕ) : Prop := ∀ x : Qp p, ‖x‖ ≤ 1 → ‖g x ^ p ^ b - x ^ p ^ a‖ < 1

def IsWeilDeligneRepOf (H : Subgroup (Γ p)) (ρ : LRep p n) (r : Γ p → Matrix (Fin n) (Fin n) (Qp p))
    (N : Matrix (Fin n) (Fin n) (Qp p)) : Prop :=
  IsRepL H ρ ∧ ∃ (H' : Subgroup (Γ p)) (W : GL (Fin n) (Qp p ⊗[ℤ_[p]] Bst p)),
    IsOpen (H' : Set (Γ p)) ∧ H' ≤ H ∧ (∀ g ∈ H', act σS ρ g W.val = W.val) ∧
    W.val.map (BstMonodromy.baseChange (Qp p)) = W.val * N.map (algebraMap _ _) ∧
    ∀ g ∈ H, ∀ a b, Deg g a b → (act σS ρ g W.val).map (algClosureTensorMap φS)^[b] =
      W.val.map (algClosureTensorMap φS)^[a] * (r g).map (algebraMap _ _)

end

end PadicHodge

end

section
new_file
set_option autoImplicit true
set_option maxSynthPendingDepth 1
attribute [-instance] SymplecticTransfer.fvMeas
attribute [-instance] AutomorphicRepresentationsGL.matrixMeasurableSpace

section

open scoped NumberField Pointwise Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField MeasureTheory

noncomputable section

namespace WeilDeligneTheory.T

structure Weil : Prop where
  mem : ∀ (x : Pt) g, g ∈ x.W ↔ ∃ n, IsDeg x.k x.P g n
  uniq : ∀ (x : Pt) g n, IsDeg x.k x.P g n → deg x.k x.P g = n
  le : ∀ x : Pt, LocalInertiaGroup x.k x.P ≤ x.W ∧ x.W ≤ x.D
  mul : ∀ x : Pt, ∀ a ∈ x.W, ∀ b ∈ x.W, deg x.k x.P (a * b) = deg x.k x.P a + deg x.k x.P b
  ker : ∀ x : Pt, ∀ a ∈ x.W, (deg x.k x.P a = 0 ↔ a ∈ LocalInertiaGroup x.k x.P) ∧ (deg x.k x.P a = 1 ↔ IsFrob x.k x.P a)
  phi : ∀ x : Pt, Phi x.k x.P ∈ x.W ∧ deg x.k x.P (Phi x.k x.P) = -1 ∧ 1 < x.q ∧ x.q = Ideal.absNorm x.v.asIdeal
  dense : ∀ (x : Pt) (N : Fld), FiniteDimensional ℚ N → ∀ d ∈ x.D, ∃ w ∈ x.W, w⁻¹ * d ∈ Gal N
  conj : ∀ (x : Pt) (s g : G), s ∈ Gal x.k → (g ∈ WW x.k (s • x.P) ↔ s⁻¹ * g * s ∈ x.W) ∧
    deg x.k (s • x.P) g = deg x.k x.P (s⁻¹ * g * s)
  sub : ∀ x y : Pt, x.IsLocalExtension y → y.W = x.W ⊓ Gal y.k ∧ ∃ f : ℕ, 0 < f ∧ y.q = x.q ^ f ∧
    (∀ g ∈ y.W, deg x.k x.P g = f * deg y.k y.P g) ∧ (y.W.subgroupOf x.W).FiniteIndex ∧
    y.W.relIndex x.W = (LocalInertiaGroup y.k y.P).relIndex (LocalInertiaGroup x.k x.P) * f
  idx : ∀ {F K : SymmetricPowerDeduction.TotallyRealSubfield} (h : F ≤ K) (w : SymmetricPowerDeduction.TotallyRealFieldFinitePlace K),
    (LocalInertiaGroup K.K (pt K w).P).relIndex (LocalInertiaGroup F.K (pt K w).P) = SymmetricPowerDeduction.placeRamificationIdx h w ∧
    (WW K.K (pt K w).P).relIndex (WW F.K (pt K w).P) = SymmetricPowerDeduction.deg h (.inl w)
  mv : ∀ x y : Pt, x.k ≤ y.k → y.P.under (𝓞 x.k) = x.v.asIdeal → mv x y ∈ Gal x.k ∧ y.P = mv x y • x.P

structure Dec : Prop where
  ex : ∀ (x : Pt) n θ, IsCh x.k x.P n θ → ((dec x.k x.P θ).map fun a => a.1.1 * nrm x.k x.P a.2).sum = θ
  inj : ∀ x : Pt, Function.Injective fun M : Multiset (BoundedIrreducibleWeilCharacter x.k x.P × ℝ) =>
    (M.map fun a => a.1.1 * nrm x.k x.P a.2).sum
  ex0 : ∀ (x : Pt) n (ρ : x.W →* Mat n ℂ), Smooth ρ → Bdd ρ →
    ((boundedConstituents x.k x.P (ch ρ)).map fun a => a.1).sum = ch ρ
  isCh : ∀ (x : Pt) (M : Multiset (BoundedIrreducibleWeilCharacter x.k x.P × ℝ)), ∃ n,
    IsCh x.k x.P n (M.map fun a => a.1.1 * nrm x.k x.P a.2).sum
  cls : ∀ (x : Pt) n θ, IsCh x.k x.P n θ → ∀ d ∈ x.D, ∀ g, θ (d * g * d⁻¹) = θ g
  art : ∀ (x : Pt) (a : BoundedIrreducibleWeilCharacter x.k x.P), ∃ (n : ℕ) (ρ : x.D →* Mat n ℂ) (N : Fld) (t : ℝ),
    FiniteDimensional ℚ N ∧ (∀ g : x.D, (g : G) ∈ Gal N → ρ g = 1) ∧
    a.1 = restrictConjCharacter x.W 1 (ch ρ) * nrm x.k x.P (t * Complex.I)

structure Rec : Prop where
  ext : ∀ x y : Pt, x.IsLocalExtension y → ∃! f, x.IsExt y f
  spec : ∀ (x : Pt) (w : x.W) (g : x.D), (g : G) = w → localArtinMap₂ x (weilReciprocityMap x w) = (toAb g)⁻¹
  surj : ∀ x : Pt, Function.Surjective (weilReciprocityMap x)
  val : ∀ (x : Pt) (w : x.W), Valued.v (weilReciprocityMap x w : x.K) = WithZero.exp (deg x.k x.P w)
  norm : ∀ x y : Pt, x.IsLocalExtension y → ∀ (w : x.W) (w' : y.W), (w : G) = w' →
    (weilReciprocityMap x w : x.K) = x.nm y (weilReciprocityMap y w')
  conj : ∀ (x : Pt) P' hP' ho' (w : x.W) (w' : WW x.k P'), ∀ s ∈ Gal x.k, P' = s • x.P →
    (w' : G) = s * w * s⁻¹ → weilReciprocityMap ⟨x.k, x.fd, x.v, P', hP', ho'⟩ w' = weilReciprocityMap x w
  ch1 : ∀ (x : Pt) θ, IsCh x.k x.P 1 θ ↔ ∃ χ : x.Kˣ →* ℂˣ, Continuous χ ∧ θ = chQ x χ

structure Psi : Prop where
  std : ∀ x : Pt, (∃! ψ, IsStd x ψ) ∧ GoodPsi x (psi x)
  tr : ∀ x y : Pt, x.IsLocalExtension y → ∀ b, psi y b = psi x (x.tr y b)
  sd : ∀ (x : Pt) ψ, GoodPsi x ψ → (sd x ψ).IsAddHaarMeasure ∧
    (sd x ψ).real x.O = (x.q : ℝ) ^ (-(nPsi x ψ : ℝ) / 2)
  additiveCharacterLevel : ∀ (x : Pt) ψ, GoodPsi x ψ → ∀ n : ℤ,
    (∀ y : x.K, Valued.v y ≤ WithZero.exp n → ψ y = 1) ↔ n ≤ nPsi x ψ
  ae : ∀ (k : Fld) [NumberField k], ∀ᶠ v in Filter.cofinite, nPsi (ptV k v) (psi (ptV k v)) = 0

structure Hecke : Prop where
  spec : ∀ (k : Fld) [NumberField k] (A : Type) [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [T2Space A] (χ : Gal k →* A), Continuous χ → Continuous (hecke k χ) ∧
    (∀ u, hecke k χ (principalIdele₄ k u) = 1) ∧ (∀ a g, globalArtinMap₂ k a = toAb g → hecke k χ a = (χ g)⁻¹) ∧
    (∀ v P hP ho (w : WW k P) (g : Gal k) a, (g : G) = w →
      IsLocalIdeleAtFinitePlace v (weilReciprocityMap ⟨k, inferInstance, v, P, hP, ho⟩ w) a → hecke k χ a = χ g)
  surj : ∀ (k : Fld) [NumberField k] (A : Type) [CommGroup A] (μ : IdeleGroup₄ k →* A),
    IsOpen (μ.ker : Set (IdeleGroup₄ k)) → μ.ker.FiniteIndex → (∀ u, μ (principalIdele₄ k u) = 1) →
    ∃ (χ : Gal k →* A) (N : Fld), FiniteDimensional ℚ N ∧ (∀ g : Gal k, (g : G) ∈ Gal N → χ g = 1) ∧
      hecke k χ = μ

structure Eps : Prop where
  shape : ∀ (x : Pt) ψ dx n θ, GoodPsi x ψ → dx.IsAddHaarMeasure → IsCh x.k x.P n θ →
    ∃ A : ℝ, 0 < A ∧ ∀ s : ℂ, deligneEpsilon x ψ dx (θ * nrm x.k x.P s) = deligneEpsilon x ψ dx θ * (A : ℂ) ^ s
  unr : ∀ (x : Pt) ψ (φ : Par x) s, GoodPsi x ψ → nPsi x ψ = 0 → SymmetricPowerDeduction.Loc.Unr φ → epsPsi x ψ φ s = 1
  uniq : ∀ e e', IsEps e → IsEps e' → ∀ x ψ dx n θ, GoodPsi x ψ → dx.IsAddHaarMeasure →
    IsCh x.k x.P n θ → e x ψ dx θ = e' x ψ dx θ

structure ParFacts : Prop where
  dim : ∀ (x : Pt) n (V : WeilDeligneRep₂ x.k x.P ℂ n), SymmetricPowerDeduction.Loc.parameterDim (l := locOf x) V.par = n
  chP : ∀ (x : Pt) n (V : WeilDeligneRep₂ x.k x.P ℂ n), chP x V.par = ch V.ρ
  fss : ∀ (x : Pt) n (V : WeilDeligneRep₂ x.k x.P ℂ n), (∃ V', V.IsFrobeniusSemisimplification V') ∧ ∀ V', V.IsFrobeniusSemisimplification V' → V'.IsFrobeniusSemisimple ∧ V'.par = V.par
  inj : ∀ (x : Pt) n (V V' : WeilDeligneRep₂ x.k x.P ℂ n), (V.Iso V' → V.par = V'.par) ∧
    (V.IsFrobeniusSemisimple → V'.IsFrobeniusSemisimple → V.par = V'.par → V.Iso V')
  surj : ∀ (x : Pt) (φ : Par x), ∃ V : WeilDeligneRep₂ x.k x.P ℂ (SymmetricPowerDeduction.Loc.parameterDim φ), V.IsFrobeniusSemisimple ∧ V.par = φ
  L : ∀ (x : Pt) n (V : WeilDeligneRep₂ x.k x.P ℂ n) s, SymmetricPowerDeduction.Loc.ParameterLFactorInv (l := locOf x) V.par s = V.InverseLFactor₂ s
  sp : ∀ (x : Pt) n (V : WeilDeligneRep₂ x.k x.P ℂ (n + 1)), (∃ V', V.IsFrobeniusSemisimplification V' ∧ V'.IsSpecialUnramifiedTwist) ↔
    ∃ a z, IsUnramifiedIrreducible a ∧ V.par = {((a, n), z)}

def ParEps : Prop := ∀ (x : Pt) n (V : WeilDeligneRep₂ x.k x.P ℂ n) ψ s, GoodPsi x ψ → epsPsi x ψ V.par s = V.eps x ψ s

def ClebschGordanParameter : Prop := ∀ (x : Pt) n n' (V : WeilDeligneRep₂ x.k x.P ℂ n) (V' : WeilDeligneRep₂ x.k x.P ℂ n') (U : WeilDeligneRep₂ x.k x.P ℂ (n * n')),
  (∀ w, U.ρ w = Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.kroneckerMap (· * ·) (V.ρ w) (V'.ρ w))) →
  U.N = Matrix.reindex finProdFinEquiv finProdFinEquiv
    (Matrix.kroneckerMap (· * ·) V.N 1 + Matrix.kroneckerMap (· * ·) 1 V'.N) →
  U.par = SymmetricPowerDeduction.Loc.tenP (l := locOf x) V.par V'.par

end WeilDeligneTheory.T

end

end

end

section
new_file
set_option autoImplicit true
set_option maxSynthPendingDepth 1

open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical

noncomputable section

namespace TotallyRealAndCMFunctoriality

open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc

structure Fam (k : Fld) [NumberField k] where
  fin : ∀ v : AdelicSymplecticBasics.Pl k, Par (ptV k v)
  re : RP k → Multiset (SymmetricPowerDeduction.RI × ℝ)
  co : CP k → Multiset (ℤ × ℂ)

section

variable {k k' : Fld} [NumberField k] [NumberField k']

def cuspidalLocalParameters (π : UC k) : Fam k := ⟨fun v => π.1.2.par (ptV k v), π.1.2.parR, π.1.2.parC⟩

def Tempered (π : UC k) : Prop := (∀ v, ∀ a ∈ (cuspidalLocalParameters π).fin v, a.2 = 0) ∧
  (∀ w, ∀ a ∈ (cuspidalLocalParameters π).re w, a.2 = 0) ∧ ∀ w, ∀ a ∈ (cuspidalLocalParameters π).co w, a.2.re = 0

end

def symPowerMatrix (k : ℕ) (g : Mat 2 ℂ) : Mat (k + 1) ℂ := Matrix.of fun i j =>
  ((C (g 0 0) + C (g 1 0) * X) ^ (k - j.val) * (C (g 0 1) + C (g 1 1) * X) ^ j.val).coeff i

def symPowerDerivation (k : ℕ) (N : Mat 2 ℂ) : Mat (k + 1) ℂ := Matrix.of fun i j =>
  (C ((k - j.val : ℕ) : ℂ) * (C (N 0 0) + C (N 1 0) * X) * X ^ j.val +
    C (j.val : ℂ) * (C (N 0 1) + C (N 1 1) * X) * X ^ (j.val - 1)).coeff i

end TotallyRealAndCMFunctoriality

end
end

section
new_file

section

open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open NumberField.InfinitePlace.Completion
open scoped ContDiff Classical

noncomputable section

namespace RamanujanSelberg

section matrices

variable {A B : Type} [CommRing A] [CommRing B] {n : ℕ}

def emb (ι : A →ₙ+* B) : GL (Fin n) A →* GL (Fin n) B := Units.map
  { toFun := fun g : Matrix (Fin n) (Fin n) A => (1 + (g - 1).map ι : Matrix (Fin n) (Fin n) B)
    map_one' := by simp
    map_mul' := fun g h => by
      have : g * h - 1 = (g - 1) + (h - 1) + (g - 1) * (h - 1) := by noncomm_ring
      rw [this, Matrix.map_add _ (map_add ι), Matrix.map_add _ (map_add ι), Matrix.map_mul]; noncomm_ring }

abbrev Blk (n i : ℕ) : Type := {p : Fin n × Fin n // p.1.val < i ∧ i ≤ p.2.val}

def blk {i : ℕ} (x : Blk n i → A) : Matrix (Fin n) (Fin n) A :=
  of fun a b => if h : a.val < i ∧ i ≤ b.val then x ⟨(a, b), h⟩ else 0

theorem blk_mul {i : ℕ} (x y : Blk n i → A) : blk x * blk y = 0 := sorry

def uni {i : ℕ} (x : Blk n i → A) : GL (Fin n) A :=
  ⟨1 + blk x, 1 - blk x, by simp [add_mul, mul_sub, blk_mul], by simp [mul_add, sub_mul, blk_mul]⟩

def blockScalarDiagonal (i : ℕ) (t : Aˣ) : GL (Fin n) A :=
  ⟨diagonal fun a => if a.val < i then t else 1, diagonal fun a => if a.val < i then ↑t⁻¹ else 1,
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr; ext a; split_ifs <;> simp,
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr; ext a; split_ifs <;> simp⟩

end matrices

variable (F : Type) [Field F] [NumberField F]

abbrev Ad := AdeleRing (𝓞 F) F

abbrev Pl := HeightOneSpectrum (𝓞 F)

abbrev G (n : ℕ) := GL (Fin n) (Ad F)

instance instMeasurableSpaceForallBlkAd (n i : ℕ) : MeasurableSpace (Blk n i → Ad F) := borel _

variable {F} {n : ℕ}

structure IsCuspForm (φ : G F n → ℂ) : Prop where
  cont : Continuous φ
  inv : ∀ (γ : GL (Fin n) F) g, φ (GeneralLinearGroup.map (algebraMap F (Ad F)) γ * g) = φ g
  cen : ∀ z : (Ad F)ˣ, ∃ c : ℂ, ∀ g, φ (blockScalarDiagonal n z * g) = c * φ g
  bdd : ∃ C, ∀ g, ‖φ g‖ ≤ C
  cusp : ∀ i, 0 < i → i < n → ∀ (μ : Measure (Blk n i → Ad F)) [μ.IsAddHaarMeasure] (D : Set (Blk n i → Ad F)),
    IsAddFundamentalDomain (AddSubgroup.pi Set.univ fun _ : Blk n i => AdeleRing.principalSubgroup (𝓞 F) F) D μ →
    ∀ g, ∫ x in D, φ (uni x * g) ∂μ = 0
  ne : φ ≠ 0

section finite

variable (v : Pl F)

def q : ℝ := Ideal.absNorm v.asIdeal

def Unif (ϖ : (v.adicCompletion F)ˣ) : Prop := Valued.v ϖ.val = WithZero.exp (-1 : ℤ)

def finitePlaceEmbedding : GL (Fin n) (v.adicCompletion F) →* G F n := emb
  { toFun := fun x => (0, RestrictedProduct.single (fun w : Pl F => w.adicCompletionIntegers F) v x)
    map_zero' := Prod.ext rfl (RestrictedProduct.single_zero ..)
    map_add' := fun x y => Prod.ext (add_zero _).symm (RestrictedProduct.single_add ..)
    map_mul' := fun x y => Prod.ext (mul_zero _).symm (by
      refine Eq.trans ?_ (RestrictedProduct.single_mul ..); rw [RestrictedProduct.single_eq_same]) }

def KO (n : ℕ) : Subgroup (GL (Fin n) (v.adicCompletion F)) :=
  (GeneralLinearGroup.map (v.adicCompletionIntegers F).subtype).range

def hecke (t : GL (Fin n) (v.adicCompletion F)) (φ : G F n → ℂ) (g : G F n) : ℂ :=
  ∑ᶠ h ∈ MulAction.orbit (KO v n) (t : _ ⧸ KO v n), φ (g * finitePlaceEmbedding v h.out)

def Sat (φ : G F n → ℂ) (a : Multiset ℂ) : Prop := a.card = n ∧ (∀ k ∈ KO v n, ∀ g, φ (g * finitePlaceEmbedding v k) = φ g) ∧
  ∀ ϖ, Unif v ϖ → ∀ i ≤ n, ∀ g, hecke v (blockScalarDiagonal i ϖ) φ g = √(q v) ^ (i * (n - i)) * a.esymm i * φ g

def IsUOperatorEigenfunction (i : ℕ) (φ : G F n → ℂ) (c : ℂ) : Prop := IsOpen {k | ∀ g, φ (g * finitePlaceEmbedding v k) = φ g} ∧
  (∀ (x : Blk n i → v.adicCompletionIntegers F) g, φ (g * finitePlaceEmbedding v (uni fun p => (x p).val)) = φ g) ∧
  ∃ ϖ, Unif v ϖ ∧ ∀ g, ∑ᶠ b : Blk n i → 𝓞 F ⧸ v.asIdeal,
    φ (g * finitePlaceEmbedding v (uni (fun p => algebraMap (𝓞 F) _ (b p).out) * blockScalarDiagonal i ϖ)) = c * φ g

end finite

section infinite

variable {𝕜 : Type} [RCLike 𝕜]

def infinitePlaceEmbedding (w : InfinitePlace F) (e : w.Completion ≃+* 𝕜) : GL (Fin n) 𝕜 →* G F n := emb
  { toFun := fun x => (Pi.single (M := fun w : InfinitePlace F => w.Completion) w (e.symm x), 0)
    map_zero' := Prod.ext (by simp) rfl
    map_add' := fun x y => Prod.ext (by rw [map_add]; exact Pi.single_add ..) (add_zero _).symm
    map_mul' := fun x y => Prod.ext (by rw [map_mul]; exact Pi.single_mul ..) (mul_zero _).symm }

variable {H : Type} [Group H] (j : GL (Fin n) 𝕜 →* H)

def SmoothAt (φ : H → ℂ) : Prop := ∀ g, ∃ Φ : (Fin n → Fin n → 𝕜) → ℂ,
  ContDiffOn ℝ ∞ Φ {x | (Matrix.of x).det ≠ 0} ∧ ∀ h, φ (g * j h) = Φ h.val

def lie (X : Matrix (Fin n) (Fin n) 𝕜) (φ : H → ℂ) (g : H) : ℂ :=
  deriv (fun t : ℝ => φ (g * j (Matrix.isUnit_exp ((t : 𝕜) • X)).unit)) 0

def elementaryLieDerivative (a b : Fin n) (φ : H → ℂ) (g : H) : ℂ :=
  (lie j (single a b 1) φ g - I * lie j (single a b RCLike.I) φ g) / Module.finrank ℝ 𝕜

def capelli (u : ℂ) (φ : H → ℂ) (g : H) : ℂ := ∑ σ : Equiv.Perm (Fin n), (σ.sign : ℤ) *
  (List.finRange n).foldr
    (fun b f x => elementaryLieDerivative j (σ b) b f x + if σ b = b then (u + ((n : ℂ) - 1) / 2 - b.val) * f x else 0) φ g

def InfAt (φ : H → ℂ) (l : Multiset ℂ) : Prop := l.card = n ∧ SmoothAt j φ ∧
  ∀ u g, capelli j u φ g = (l.map (u + ·)).prod * φ g

end infinite

def HasInfinitesimalCharacter (τ : F →+* ℂ) (φ : G F n → ℂ) (l : Multiset ℂ) : Prop :=
  (∀ e : (InfinitePlace.mk τ).Completion ≃+* ℝ, InfAt (infinitePlaceEmbedding _ e) φ l) ∧
  ∀ e : (InfinitePlace.mk τ).Completion ≃+* ℂ, Continuous e → (∀ x : F, e (algebraMap F _ x) = τ x) →
    InfAt (infinitePlaceEmbedding _ e) φ l

variable (F n) in
def RationalTimesCentre : Subgroup (G F n) :=
  (GeneralLinearGroup.map (algebraMap F (Ad F))).range ⊔ (GeneralLinearGroup.scalar (Fin n)).range

instance instMeasurableSpaceQuotientGSubgroupRationalTimesCentre : MeasurableSpace (G F n ⧸ RationalTimesCentre F n) := borel _

instance instMeasurableSpaceSubtypeGeneralLinearGroupFinMemSubgroupKerUnitsDetOfTopologicalSpace {k : Type} [Field k] [TopologicalSpace k] :
  MeasurableSpace (GeneralLinearGroup.det : GL (Fin n) k →* kˣ).ker := borel _

def HasAlmostSquareIntegrableCoefficient {k : Type} [Field k] [TopologicalSpace k] (j : GL (Fin n) k →* G F n) (φ : G F n → ℂ) : Prop :=
  ∃ μ : Measure (G F n ⧸ RationalTimesCentre F n), IsProbabilityMeasure μ ∧ SMulInvariantMeasure (G F n) _ μ ∧
    ∀ ν : Measure (GeneralLinearGroup.det : GL (Fin n) k →* kˣ).ker, ν.IsHaarMeasure → ∀ p : ℝ, 2 < p →
      MemLp (fun h => ∫ y, φ (y.out⁻¹ * j h.1) * star (φ y.out⁻¹) ∂μ) (ENNReal.ofReal p) ν

variable (F) in
structure Form where
  n : ℕ
  pos : 0 < n
  φ : G F n → ℂ
  cusp : IsCuspForm φ

variable (F) in
structure RealIsobaricSum where
  r : ℕ
  f : Fin r → Form F
  x : Fin r → ℝ

def RealIsobaricSum.rank (S : RealIsobaricSum F) : ℕ := ∑ i, (S.f i).n

def RealIsobaricSum.Unitary (S : RealIsobaricSum F) : Prop := ∀ i, S.x i = 0

def RealIsobaricSum.HasIsobaricSatakeParameters (S : RealIsobaricSum F) (v : Pl F) (a : Multiset ℂ) : Prop := ∃ b : Fin S.r → Multiset ℂ,
  (∀ i, RamanujanSelberg.Sat v (S.f i).φ (b i)) ∧ a = ∑ i, (b i).map fun z : ℂ => z * (q v ^ (-S.x i) : ℝ)

def RealIsobaricSum.HasIsobaricInfinitesimalCharacter (S : RealIsobaricSum F) (τ : F →+* ℂ) (l : Multiset ℂ) : Prop := ∃ b : Fin S.r → Multiset ℂ,
  (∀ i, RamanujanSelberg.HasInfinitesimalCharacter τ (S.f i).φ (b i)) ∧ l = ∑ i, (b i).map fun z : ℂ => z + S.x i

end RamanujanSelberg

end

end

section

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped ComplexConjugate

noncomputable section

namespace GeneralLinearForms.SatakeSystemBackground

section

variable {k : Type} [Field k] [NumberField k]

def Par (f : Form k) (S : Finset (Pl k)) (a : Pl k → Multiset ℂ) : Prop := ∀ v ∉ S, Sat v f.φ (a v)

def eulerFactorPolynomial (a : Multiset ℂ) (X : ℂ) : ℂ := (a.map fun z => 1 - z * X).prod

def ten (a b : Multiset ℂ) : Multiset ℂ := a.bind fun z => b.map (z * ·)

def qs (v : Pl k) (s : ℂ) : ℂ := (q v : ℂ) ^ (-s)

def EntireOrd (H : ℂ → ℂ) (ρ : ℝ) : Prop :=
  Differentiable ℂ H ∧ ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ s, ‖H s‖ ≤ C * Real.exp (‖s‖ ^ (ρ + η))

end

end GeneralLinearForms.SatakeSystemBackground

end

end

section

open NumberField IsDedekindDomain RamanujanSelberg Matrix
open scoped Classical

namespace GeneralLinearForms.SatakeSystemBackground

section

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

def IsSpecialOrthogonalInvariant {H : Type} [Group H] (j : GL (Fin n) ℝ →* H) (φ : H → ℂ) : Prop :=
  ∀ o : GL (Fin n) ℝ, o.val * o.valᵀ = 1 → o.val.det = 1 → ∀ g, φ (g * j o) = φ g

end

end GeneralLinearForms.SatakeSystemBackground

end

section

open NumberField IsDedekindDomain Complex RamanujanSelberg
open scoped ComplexConjugate Classical

noncomputable section

namespace GeneralLinearForms.SatakeSystemBackground

def FixedBySpecialOrthogonalAt {F : Type} [Field F] [NumberField F] (τ : F →+* ℂ) (f : Form F) : Prop := ∀ e : (InfinitePlace.mk τ).Completion ≃+* ℝ, IsSpecialOrthogonalInvariant (infinitePlaceEmbedding _ e) f.φ

end GeneralLinearForms.SatakeSystemBackground

end

end

section

open NumberField Complex RamanujanSelberg
open scoped ComplexConjugate

noncomputable section

namespace GeneralLinearForms.SatakeSystemBackground.UnitaryFixed

def IsUnitaryFixedAt {K : Type} [Field K] [NumberField K] (τ : K →+* ℂ) (f : Form K) : Prop := ∀ e : (InfinitePlace.mk τ).Completion ≃+* ℂ, Continuous e → (∀ x : K, e (algebraMap K _ x) = τ x) →
  ∀ o : GL (Fin f.n) ℂ, o.val * o.val.conjTranspose = 1 → ∀ g, f.φ (g * infinitePlaceEmbedding _ e o) = f.φ g

end GeneralLinearForms.SatakeSystemBackground.UnitaryFixed

end

end

section

open NumberField Complex RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate Classical MatrixGroups

noncomputable section

namespace GeneralLinearForms.ClassicalForms

open GeneralLinearForms.SatakeSystemBackground

abbrev integralToRealGL {n : ℕ} (γ : SpecialLinearGroup (Fin n) ℤ) : GL (Fin n) ℝ := SpecialLinearGroup.mapGL ℝ γ

structure CuspFn {n : ℕ} (N : ℕ) (φ : GL (Fin n) ℝ → ℂ) : Prop where
  hn : ∀ (g o : GL (Fin n) ℝ) (t : ℝ), o.val * o.valᵀ = t • 1 → φ (g * o) = φ g
  inv : ∀ γ : SpecialLinearGroup (Fin n) ℤ, (∀ a b, (N : ℤ) ∣ (γ.val - 1) a b) → ∀ g, φ (integralToRealGL γ * g) = φ g
  bdd : ∃ C, ∀ g, ‖φ g‖ ≤ C
  cusp : ∀ (σ : SpecialLinearGroup (Fin n) ℤ) i, 0 < i → i < n → ∀ g, ∫ x in Set.Icc (0 : Blk n i → ℝ) fun _ => N, φ (integralToRealGL σ * uni x * g) = 0
  ne : φ ≠ 0

def MaassFn {n : ℕ} (N : ℕ) (l : Multiset ℂ) (φ : GL (Fin n) ℝ → ℂ) : Prop := 0 < n ∧ N ≠ 0 ∧ CuspFn N φ ∧ InfAt (MonoidHom.id _) φ l

end GeneralLinearForms.ClassicalForms

end

end

section

open NumberField Complex RamanujanSelberg Matrix
open scoped ComplexConjugate Classical MatrixGroups

noncomputable section

namespace GeneralLinearForms.ClassicalForms

open GeneralLinearForms.SatakeSystemBackground

def HermiteNormalForms (n m : ℕ) : Finset (Fin n → Fin n → ℕ) := (Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.range (m + 1)).filter fun C =>
  ∏ a, C a a = m ∧ ∀ a b, (b < a → C a b = 0) ∧ (a < b → C a b < C b b)

def realGLOfMatrix {n : ℕ} (C : Fin n → Fin n → ℕ) : GL (Fin n) ℝ := if h : IsUnit (of fun a b => (C a b : ℝ)) then h.unit else 1

section

variable {n N : ℕ} (χ : DirichletCharacter ℂ N)

def Tm (m : ℕ) (φ : GL (Fin (n + 1)) ℝ → ℂ) (g : GL (Fin (n + 1)) ℝ) : ℂ := ((√m : ℝ) : ℂ)⁻¹ ^ n * ∑ C ∈ HermiteNormalForms (n + 1) m, χ (∏ a : Fin n, C a.castSucc a.castSucc : ℕ) * φ (realGLOfMatrix C * g)

def IsMaassCuspFormGammaZero (l : Multiset ℂ) (φ : GL (Fin (n + 1)) ℝ → ℂ) : Prop := 0 < n ∧ MaassFn N l φ ∧ ∀ γ : SpecialLinearGroup (Fin (n + 1)) ℤ,
  (∀ b : Fin n, (N : ℤ) ∣ γ.val (Fin.last n) b.castSucc) → ∀ g, φ (integralToRealGL γ * g) = χ (γ.val (Fin.last n) (Fin.last n) : ℤ) * φ g

def HeckeEigen (m : ℕ) (φ : GL (Fin (n + 1)) ℝ → ℂ) (c : ℂ) : Prop := m ≠ 0 ∧ m.Coprime N ∧ ∀ g, Tm χ m φ g = c * φ g

end

def IsInverseEulerSeries (c : ℕ → ℂ) (β : Multiset ℂ) : Prop := PowerSeries.mk c * (β.map fun z => 1 - PowerSeries.C z * PowerSeries.X).prod = 1

def dn (n m : ℕ) : ℕ := (ArithmeticFunction.zeta ^ n) m

end GeneralLinearForms.ClassicalForms

end

end

section

open NumberField Complex RamanujanSelberg Matrix
open scoped Classical

noncomputable section

namespace GeneralLinearForms.ClassicalForms

open GeneralLinearForms.SatakeSystemBackground

def glLaplacian {n : ℕ} {H : Type} [Group H] (j : GL (Fin n) ℝ →* H) (φ : H → ℂ) (g : H) : ℂ := -(1 / 2) * ∑ a, ∑ b, elementaryLieDerivative j a b (elementaryLieDerivative j b a φ) g

def LapAt {n : ℕ} {H : Type} [Group H] (j : GL (Fin n) ℝ →* H) (φ : H → ℂ) (c : ℂ) : Prop := SmoothAt j φ ∧ ∀ g, glLaplacian j φ g = c * φ g

def LapFn {n : ℕ} (N : ℕ) (c : ℂ) (φ : GL (Fin n) ℝ → ℂ) : Prop := 0 < n ∧ N ≠ 0 ∧ CuspFn N φ ∧ LapAt (MonoidHom.id _) φ c

end GeneralLinearForms.ClassicalForms

end

end

section

open NumberField RamanujanSelberg

namespace GeneralLinearForms.SatakeSystemBackground

def SphericalAt {k : Type} [Field k] [NumberField k] (τ : k →+* ℂ) (f : Form k) : Prop := ComplexEmbedding.IsReal τ ∧ FixedBySpecialOrthogonalAt τ f ∨ ¬ ComplexEmbedding.IsReal τ ∧ UnitaryFixed.IsUnitaryFixedAt τ f

end GeneralLinearForms.SatakeSystemBackground

end

section

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg
open scoped ComplexConjugate Classical

noncomputable section

namespace GeneralLinearForms.Main

open GeneralLinearForms.SatakeSystemBackground

section

variable (k : Type) [Field k] [NumberField k]

def SelbergConj : Prop := ∀ (τ : k →+* ℂ) (f : Form k) (l : Multiset ℂ), HasInfinitesimalCharacter τ f.φ l → SphericalAt τ f → ∀ z ∈ l, z.re = 0

end

def Laplace : Prop := ∀ (n N : ℕ) (φ : GL (Fin n) ℝ → ℂ), (∀ l, ClassicalForms.MaassFn N l φ → ∀ z ∈ l, z.re = 0) ∧
  ∀ c, ClassicalForms.LapFn N c φ → ∃ x : ℝ, c = x ∧ ((n : ℝ) ^ 3 - n) / 24 ≤ x

end GeneralLinearForms.Main

end

end

end

section
new_file
set_option autoImplicit true
set_option maxSynthPendingDepth 1

open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open scoped Pointwise Classical

noncomputable section

namespace AutomorphicRepresentationsGL

open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc

def HeckeM {K : Type} [Field K] [NumberField K] {v : AdelicSymplecticBasics.Pl K} {n : ℕ} (ρ : Rp (GLv (Fin n) v))
    (α : Fin n → ℂ) : Prop := ρ.Sph ∧ ∃ z : Fin n → ℂ,
  AutomorphicComparison.IsSubquotientRep (AutomorphicComparison.ParabolicInducedSpace (borel n) (fun _ => triv _) z) ρ ∧ ∀ a, α a = (SymplecticTransfer.qv v : ℂ) ^ (-z a)

abbrev ms {n : ℕ} (α : Fin n → ℂ) : Multiset ℂ := Finset.univ.val.map α

end AutomorphicRepresentationsGL

end
end

section
new_file
set_option autoImplicit true
set_option maxSynthPendingDepth 1

open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped RestrictedProduct
set_option linter.unusedSectionVars false

noncomputable section

namespace AutomorphicRepresentationsGL

open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer (mem_int_iff)
variable {K : Type} [Field K] [NumberField K]

theorem ev_int (x : FiniteAdeles₄ K) : ∀ᶠ v in cofinite, ‖ev v x‖ ≤ 1 := sorry

def AfT (T : Finset (Pl K)) : Set (FiniteAdeles₄ K) := {x | ∀ v ∉ T, ‖ev v x‖ ≤ 1}

def FiniteAdeles₄.mk' (x : (v : Pl K) → Fv K v) (h : ∀ᶠ v in cofinite, ‖x v‖ ≤ 1) : FiniteAdeles₄ K :=
  ⟨x, h.mono fun v hv => (mem_int_iff (x v)).2 hv⟩

end AutomorphicRepresentationsGL

end
end

section
new_file
set_option autoImplicit true
set_option maxSynthPendingDepth 1

section

open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal Pointwise
set_option linter.unusedSectionVars false

noncomputable section

namespace AutomorphicRepresentationsGL

open AdelicSymplecticBasics (Pl Fv)
variable {K : Type} [Field K] [NumberField K]

instance instFactCharCusp : Fact CharCusp := sorry

end AutomorphicRepresentationsGL

end

end

end

section
new_file
set_option autoImplicit true
set_option maxSynthPendingDepth 1

open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false

noncomputable section

namespace AutomorphicRepresentationsGL

open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open AdelicSymplecticBasics (Pl Fv)
open SymmetricPowerDeduction.Loc WeilDeligneTheory

section defs

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

def reindexToFin (ρ : Rp (GLv ι v)) : Rp (GLv (Fin (Fintype.card ι)) v) := reidx (Fintype.equivFin ι).symm ρ

def SC (σ : Rp (GLv (Fin n) v)) : Prop := 0 < n ∧ σ.Good ∧ SCusp σ

end defs

end AutomorphicRepresentationsGL

end
end

section
new_file
set_option autoImplicit true
set_option maxSynthPendingDepth 1

section

open scoped NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement GaloisComparison
set_option linter.unusedSectionVars false

namespace WeilDeligneTheory

variable {k k' : Fld} {P : Ideal Zb} {φ g : G} {n : ℤ}
variable [FiniteDimensional ℚ k] [FiniteDimensional ℚ k'] [hP : P.IsMaximal]
attribute [local instance] Ideal.Quotient.field

theorem weil : T.Weil := sorry

end WeilDeligneTheory

end

end

section
new_file
set_option autoImplicit true
set_option maxSynthPendingDepth 1

section

open scoped NumberField Pointwise Classical WithZeroTopology Topology Valued
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField WithZero Filter

noncomputable section

namespace WeilDeligneTheory.F

section abs

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

abbrev FinitePlaceCompletion (v : HeightOneSpectrum (𝓞 K)) : Type := v.adicCompletion K

def Ex (c : K →+* L) {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 L)} (f : FinitePlaceCompletion v →+* FinitePlaceCompletion w) :
    Prop := Continuous f ∧ ∀ a, f (algebraMap K _ a) = algebraMap L _ (c a)

end abs

end WeilDeligneTheory.F

end

end

end

section
new_file
set_option autoImplicit true
set_option maxSynthPendingDepth 1

open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct Pointwise NNReal
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace AutomorphicRepresentationsGL.ZelevinskyClassification

open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open SymplecticTransfer
open AdelicSymplecticBasics PiTensorProduct
open SymmetricPowerDeduction.Loc
open WeilDeligneTheory
variable {x : Pt} {n m : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

theorem tr {H : Type} [Group H] {a b c : Rp H} (h : IsIsomorphicRep a b) (h' : IsIsomorphicRep b c) : IsIsomorphicRep a c := sorry

theorem sy {H : Type} [Group H] {a b : Rp H} (h : IsIsomorphicRep a b) : IsIsomorphicRep b a := sorry

theorem iso_reidx_of_iso (e : ι' ≃ ι) {ρ ρ' : Rp (GLv ι x.v)} : IsIsomorphicRep ρ ρ' → IsIsomorphicRep (reidx e ρ) (reidx e ρ') := sorry

theorem reidx_perm_iso (s : ι ≃ ι) (ρ : Rp (GLv ι x.v)) : IsIsomorphicRep (reidx s ρ) ρ := sorry

theorem rx2 {ι'' : Type} [Fintype ι''] [DecidableEq ι''] (e : ι' ≃ ι) (f : ι'' ≃ ι') (f' : ι'' ≃ ι) (ρ : Rp (GLv ι x.v)) :
    IsIsomorphicRep (reidx f (reidx e ρ)) (reidx f' ρ) := sorry

theorem reidx_reidx_iso (e : ι' ≃ ι) (f : ι ≃ ι') (ρ : Rp (GLv ι x.v)) : IsIsomorphicRep (reidx f (reidx e ρ)) ρ := sorry

end AutomorphicRepresentationsGL.ZelevinskyClassification

end
end

section
new_file
set_option autoImplicit true
set_option maxSynthPendingDepth 1

section

open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical

noncomputable section

set_option linter.unusedSectionVars false

namespace AutomorphicRepresentationsGL

open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc
variable {m l : ℕ} [Fact l.Prime]

section

variable {F : Type} [Field F] [NumberField F]

def Hecke.pow (a : Hecke F) (n : ℤ) : Hecke F := ⟨a.χ ^ n, a.cont.zpow n, fun x => by simp [a.triv]⟩

end

end AutomorphicRepresentationsGL

end

end

end

section
new_file
set_option autoImplicit true
set_option maxSynthPendingDepth 1

open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct Pointwise NNReal
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace LocalHarmonicAnalysis.LinkedSegments

open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open SymplecticTransfer
open AdelicSymplecticBasics PiTensorProduct
open WeilDeligneTheory (Pt GoodPsi)
open AutomorphicRepresentationsGL (reidx SCusp IsDual rhoB reindexToFin SC)
open AutomorphicRepresentationsGL.ZelevinskyClassification (tr sy iso_reidx_of_iso reidx_perm_iso rx2 reidx_reidx_iso)
variable {x : Pt} {n : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

def st (x : Pt) : Setoid (Σ n, Rp (GLv (Fin n) x.v)) := ⟨fun a b => ∃ e : Fin b.1 ≃ Fin a.1, AutomorphicRepresentationsGL.IsIsomorphicRep (reidx e a.2) b.2,
  fun a => ⟨.refl _, reidx_perm_iso _ _⟩, fun ⟨e, h⟩ => ⟨e.symm, tr (iso_reidx_of_iso _ (sy h)) (reidx_reidx_iso _ _ _)⟩,
  fun ⟨e, h⟩ ⟨f, k⟩ => ⟨f.trans e, tr (sy (rx2 e f _ _)) (tr (iso_reidx_of_iso f h) k)⟩⟩

def Cl (x : Pt) : Type 1 := Quotient (st x)

def cl (ρ : Rp (GLv ι x.v)) : Cl x := Quotient.mk (st x) ⟨_, reindexToFin ρ⟩

def Dat (β : Blocks n) (π : ∀ i, Rp (GLv (β.B i) x.v)) (L : List (Cl x)) : Prop :=
  (∀ i, (π i).Good) ∧ List.ofFn (fun i => cl (π i)) = L

def ClassProductRelation (q : ∀ {n} (β : Blocks n), (∀ i, Rp (GLv (β.B i) x.v)) → Rp (GLv (Fin n) x.v) → Prop) (φ : Cl x) (L : List (Cl x)) : Prop :=
  ∃ (n : ℕ) (ρ : Rp (GLv (Fin n) x.v)) (β : Blocks n) (π : _), ρ.Good ∧ cl ρ = φ ∧ Dat β π L ∧ q β π ρ

abbrev ClassSubquotientOfProduct : Cl x → List (Cl x) → Prop := ClassProductRelation fun β π ρ => AutomorphicComparison.IsSubquotientRep (ParabolicInducedSpace β π 0) ρ

end LocalHarmonicAnalysis.LinkedSegments

end
end

section
new_file
set_option autoImplicit true
set_option maxSynthPendingDepth 1

open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct Pointwise NNReal
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace LocalHarmonicAnalysis.LinkedSegments

open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open SymplecticTransfer
open AdelicSymplecticBasics PiTensorProduct
open WeilDeligneTheory (Pt GoodPsi)
open AutomorphicRepresentationsGL (reidx SCusp IsDual rhoB reindexToFin SC)
open AutomorphicRepresentationsGL.ZelevinskyClassification (tr sy iso_reidx_of_iso reidx_perm_iso rx2 reidx_reidx_iso)
variable {x : Pt} {n : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
variable {β : Blocks n} {π : ∀ i, Rp (GLv (β.B i) x.v)} {L M : List (Cl x)} {φ φ' : Cl x}

def Cu (c : Cl x) : Prop := ∃ (n : ℕ) (σ : Rp (GLv (Fin n) x.v)), SC σ ∧ cl σ = c

open Classical in
def supp (φ : Cl x) : Multiset (Cl x) :=
  if h : ∃ M : List (Cl x), (∀ c ∈ M, Cu c) ∧ ClassSubquotientOfProduct φ M then (h.choose : Multiset (Cl x)) else 0

end LocalHarmonicAnalysis.LinkedSegments

end
end

section
new_file
set_option autoImplicit true
set_option maxSynthPendingDepth 1

section

open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false

noncomputable section

namespace AutomorphicRepresentationsGL

variable {K : Type} [Field K] [NumberField K]

def uR : ℝˣ →* ℂˣ := Units.map Complex.ofRealHom.toMonoidHom

def uC : ℂˣ →* ℂˣ := Units.map (starRingEnd ℂ).toMonoidHom

section cs

variable {α : Type} (a : RP K → α) (b c : CP K → α)

def embeddingCases (τ : K →+* ℂ) : α := if h : (InfinitePlace.mk τ).IsReal then a ⟨_, h⟩ else
  if τ = (InfinitePlace.mk τ).embedding then b ⟨_, InfinitePlace.not_isReal_iff_isComplex.1 h⟩
  else c ⟨_, InfinitePlace.not_isReal_iff_isComplex.1 h⟩

end cs

def embeddingComponent (x : IdeleGroup₃ K) : (K →+* ℂ) → ℂˣ := embeddingCases (fun w => uR (x.1.1 w)) x.1.2 fun w => uC (x.1.2 w)

theorem embeddingComponent_mul (x y : IdeleGroup₃ K) (τ) : embeddingComponent (x * y) τ = embeddingComponent x τ * embeddingComponent y τ := sorry

theorem idele_ext_embeddingComponent {x y : IdeleGroup₃ K} (h : ∀ τ, embeddingComponent x τ = embeddingComponent y τ) (h' : x.2 = y.2) : x = y := sorry

end AutomorphicRepresentationsGL

end

end

end

section
new_file
set_option autoImplicit true
set_option maxSynthPendingDepth 1

section

open scoped TensorProduct Matrix

namespace PadicHodge

noncomputable section

variable {p : ℕ} [Fact p.Prime]

abbrev PadicCoeffField (p : ℕ) [Fact p.Prime] : Type := IntermediateField ℚ_[p] (Qp p)

def OE (E : PadicCoeffField p) : Subalgebra ℤ_[p] (Qp p) where
  carrier := {x | x ∈ E ∧ ‖x‖ ≤ 1}
  mul_mem' := fun a b => ⟨mul_mem a.1 b.1, by rw [norm_mul]; exact mul_le_one₀ a.2 (norm_nonneg _) b.2⟩
  add_mem' := fun a b => ⟨add_mem a.1 b.1, (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a.2 b.2)⟩
  algebraMap_mem' := fun a => ⟨E.algebraMap_mem (a : ℚ_[p]), by
    rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p)]
    exact (PadicAlgCl.norm_extends p _).le.trans a.2⟩

def IsUnif (K : PadicCoeffField p) (π : Qp p) : Prop :=
  π ∈ K ∧ π ≠ 0 ∧ ‖π‖ < 1 ∧ ∀ a ∈ K, ‖a‖ < 1 → ‖a‖ ≤ ‖π‖

instance instIsDomainFl : IsDomain (Fl p) := sorry

variable (p) in
abbrev Cfl : Type := FractionRing (Fl p)

instance instCharPCfl : CharP (Cfl p) p := sorry

variable (p) in
abbrev WittVectorsOfTilt : Type := WittVector p (Cfl p)

instance instAlgebraPadicIntWittVectorsOfTilt : Algebra ℤ_[p] (WittVectorsOfTilt p) := (zpW p (Cfl p)).toAlgebra

def ainfToWittTilt : Ainf p →ₐ[ℤ_[p]] WittVectorsOfTilt p := { toRingHom := WittVector.map (algebraMap (Fl p) (Cfl p)), commutes' := wittVector_map_padicInt _ }

def σW (g : Γ p) : WittVectorsOfTilt p →ₐ[ℤ_[p]] WittVectorsOfTilt p :=
  { toRingHom := WittVector.map (IsFractionRing.map (σF_injective g)), commutes' := wittVector_map_padicInt _ }

def φW : WittVectorsOfTilt p →ₐ[ℤ_[p]] WittVectorsOfTilt p := { toRingHom := WittVector.map (frobenius (Cfl p) p), commutes' := wittVector_map_padicInt _ }

def coeffTensorMap (A : Type) [CommRing A] [Algebra ℤ_[p] A] {B B' : Type} [CommRing B] [Algebra ℤ_[p] B]
    [CommRing B'] [Algebra ℤ_[p] B'] (f : B →ₐ[ℤ_[p]] B') : A ⊗[ℤ_[p]] B →ₐ[A] A ⊗[ℤ_[p]] B' :=
  Algebra.TensorProduct.map (AlgHom.id _ _) f

def WittResidueFieldSet (K : PadicCoeffField p) : Set (Ainf p) := {a | ∀ i, (∃ f, 0 < f ∧ a.coeff i ^ p ^ f = a.coeff i) ∧
  ∀ g ∈ K.fixingSubgroup, σF g (a.coeff i) = a.coeff i}

def Sfr (K : PadicCoeffField p) (u : Fl p) : Set (Ainf p) :=
  {x | ∃ a : ℕ → Ainf p, (∀ i, a i ∈ WittResidueFieldSet K) ∧ ∀ N, tm u ^ N ∣ x - ∑ i ∈ Finset.range N, a i * tm u ^ i}

def BreuilKisinCoeffSubmodule (K E : PadicCoeffField p) (u : Fl p) : Submodule (OE E) (OE E ⊗[ℤ_[p]] Ainf p) :=
  Submodule.span _ ((fun x => (1 : OE E) ⊗ₜ x) '' Sfr K u)

variable (p) in
def xi : Ainf p := p - tm (pb p)

variable (p) in
def EmertonGeeBreuilKisinModules : Prop :=
  ∀ (n h : ℕ) (K E : PadicCoeffField p) (ρ : Γ p → GL (Fin n) (OE E)) (π : Qp p) (u e : Fl p),
    FiniteDimensional ℚ_[p] K → FiniteDimensional ℚ_[p] E → (∀ γ : Γ p, ∀ a ∈ K, γ a ∈ E) →
    Crys K.fixingSubgroup (fun g => Matrix.GeneralLinearGroup.map (OE E).val.toRingHom (ρ g)) →
    (∀ γ (i : ℤ), Module.finrank (Qp p) (HodgeTateSpace K.fixingSubgroup
      (fun g => Matrix.GeneralLinearGroup.map (OE E).val.toRingHom (ρ g)) γ i) ≠ 0 → 0 ≤ i ∧ i ≤ h) →
    IsUnif K π → (u.untilt : ℂ_[p]) = π → (e ^ p).untilt = 1 → e.untilt ≠ 1 →
    ∃ (Y : GL (Fin n) (OE E ⊗[ℤ_[p]] WittVectorsOfTilt p)) (𝒜 ℬ : Matrix (Fin n) (Fin n) (OE E ⊗[ℤ_[p]] Ainf p)),
      (∀ i j, 𝒜 i j ∈ BreuilKisinCoeffSubmodule K E u) ∧
      Y.val.map (coeffTensorMap _ φW) = Y.val * 𝒜.map (coeffTensorMap _ ainfToWittTilt) ∧
      𝒜 * ℬ = ((1 : OE E) ⊗ₜ[ℤ_[p]] (xi p ^ h)) • (1 : Matrix (Fin n) (Fin n) _) ∧
      ∀ g ∈ K.fixingSubgroup, ∃ U : Matrix (Fin n) (Fin n) (OE E ⊗[ℤ_[p]] Ainf p),
        (ρ g).val.map (algebraMap _ _) * Y.val.map (coeffTensorMap _ (σW g)) =
          Y.val * (1 + ((1 : OE E) ⊗ₜ[ℤ_[p]] ((tm e - 1) * tm u)) • U).map (coeffTensorMap _ ainfToWittTilt) ∧
        (σF g u = u → U = 0)

end

end PadicHodge

end

section

open scoped TensorProduct Matrix
open Ideal

namespace PadicHodge

noncomputable section

variable (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [Algebra ℤ_[p] A]

def Coef : Prop := (∀ a : A, (p : A) * a = 0 → a = 0) ∧ IsAdicComplete (span {(p : A)}) A

def J0 : Ideal (Ainf p) := span {(p : Ainf p)} ⊔ RingHom.ker (θ p)

def TensorAinfIdeal : Ideal (A ⊗[ℤ_[p]] Ainf p) :=
  (J0 p).map (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := A) (B := Ainf p)).toRingHom

def AinfWithCoefficients : Type := AdicCompletion (TensorAinfIdeal p A) (A ⊗[ℤ_[p]] Ainf p)

instance instCommRingAinfWithCoefficients : CommRing (AinfWithCoefficients p A) := inferInstanceAs (CommRing (AdicCompletion (TensorAinfIdeal p A) _))

instance instAlgebraTensorProductPadicIntAinfAinfWithCoefficients : Algebra (A ⊗[ℤ_[p]] Ainf p) (AinfWithCoefficients p A) :=
  inferInstanceAs (Algebra _ (AdicCompletion (TensorAinfIdeal p A) _))

def aR : A →+* AinfWithCoefficients p A := (algebraMap (A ⊗[ℤ_[p]] Ainf p) _).comp (algebraMap A _)

def iR : Ainf p →+* AinfWithCoefficients p A := (algebraMap (A ⊗[ℤ_[p]] Ainf p) _).comp
  (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := A)).toRingHom

def RP : Type := Localization.Away (p : AinfWithCoefficients p A)

instance instCommRingRP : CommRing (RP p A) := inferInstanceAs (CommRing (Localization.Away (p : AinfWithCoefficients p A)))

instance instAlgebraAinfWithCoefficientsRP : Algebra (AinfWithCoefficients p A) (RP p A) := inferInstanceAs (Algebra _ (Localization.Away (p : AinfWithCoefficients p A)))

instance instAwayAinfWithCoefficientsCastRP : IsLocalization.Away (p : AinfWithCoefficients p A) (RP p A) := sorry

def M0 : Subalgebra (AinfWithCoefficients p A) (RP p A) :=
  Algebra.adjoin _ {y | ∃ x ∈ J0 p, (p : RP p A) * y = algebraMap _ _ (iR p A x)}

def AmaxWithCoefficients : Type := PadicCompletionRing₂ p (M0 p A)

instance instCommRingAmaxWithCoefficients : CommRing (AmaxWithCoefficients p A) := inferInstanceAs (CommRing (PadicCompletionRing₂ p (M0 p A)))

instance instAlgebraSubtypeRPMemSubalgebraAinfWithCoefficientsM0AmaxWithCoefficients : Algebra (M0 p A) (AmaxWithCoefficients p A) := inferInstanceAs (Algebra _ (PadicCompletionRing₂ p (M0 p A)))

instance instAlgebraAinfWithCoefficientsAmaxWithCoefficients : Algebra (AinfWithCoefficients p A) (AmaxWithCoefficients p A) := inferInstanceAs (Algebra _ (PadicCompletionRing₂ p (M0 p A)))

def BmaxPlusWithCoefficients : Type := Localization.Away (p : AmaxWithCoefficients p A)

instance instCommRingBmaxPlusWithCoefficients : CommRing (BmaxPlusWithCoefficients p A) := inferInstanceAs (CommRing (Localization.Away (p : AmaxWithCoefficients p A)))

instance instAlgebraAmaxWithCoefficientsBmaxPlusWithCoefficients : Algebra (AmaxWithCoefficients p A) (BmaxPlusWithCoefficients p A) := inferInstanceAs (Algebra _ (Localization.Away (p : AmaxWithCoefficients p A)))

instance instAwayAmaxWithCoefficientsCastBmaxPlusWithCoefficients : IsLocalization.Away (p : AmaxWithCoefficients p A) (BmaxPlusWithCoefficients p A) := sorry

def rB : AinfWithCoefficients p A →+* BmaxPlusWithCoefficients p A := (algebraMap (AmaxWithCoefficients p A) _).comp (algebraMap (AinfWithCoefficients p A) _)

def ThetaKernelIdeal : Ideal (RP p A) := (RingHom.ker (θ p)).map ((algebraMap (AinfWithCoefficients p A) _).comp (iR p A))

def BdRPlusWithCoefficients : Type := AdicCompletion (ThetaKernelIdeal p A) (RP p A)

instance instCommRingBdRPlusWithCoefficients : CommRing (BdRPlusWithCoefficients p A) := inferInstanceAs (CommRing (AdicCompletion (ThetaKernelIdeal p A) _))

instance instAlgebraRPBdRPlusWithCoefficients : Algebra (RP p A) (BdRPlusWithCoefficients p A) := inferInstanceAs (Algebra _ (AdicCompletion (ThetaKernelIdeal p A) _))

def coeffAinfToBdRPlus : AinfWithCoefficients p A →+* BdRPlusWithCoefficients p A := (algebraMap (RP p A) _).comp (algebraMap (AinfWithCoefficients p A) _)

section maps

variable {p A} {A' : Type} [CommRing A'] [Algebra ℤ_[p] A']

structure Mor (p : ℕ) [Fact p.Prime] (A A' : Type) [CommRing A] [Algebra ℤ_[p] A] [CommRing A']
    [Algebra ℤ_[p] A'] where
  x : A →ₐ[ℤ_[p]] A'
  f : Ainf p →ₐ[ℤ_[p]] Ainf p
  hf : ∀ a ∈ J0 p, f a ∈ J0 p

namespace Mor

variable (m : Mor p A A')

def R : AinfWithCoefficients p A →+* AinfWithCoefficients p A' :=
  compMap _ _ (Algebra.TensorProduct.map m.x m.f).toRingHom (by
    rw [TensorAinfIdeal, map_le_iff_le_comap]
    intro a ha
    simpa [TensorAinfIdeal] using mem_map_of_mem (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := A') (B := Ainf p)).toRingHom
      (m.hf a ha))

theorem morphism_map_ainf (b : Ainf p) : m.R (iR p A b) = iR p A' (m.f b) := sorry

def P : RP p A →+* RP p A' :=
  IsLocalization.map (M := Submonoid.powers (p : AinfWithCoefficients p A)) (T := Submonoid.powers (p : AinfWithCoefficients p A')) _
    m.R (by rintro _ ⟨n, rfl⟩; exact ⟨n, by simp⟩)

theorem P_alg (r : AinfWithCoefficients p A) : m.P (algebraMap _ _ r) = algebraMap _ _ (m.R r) := sorry

theorem P_mem : ∀ y ∈ M0 p A, m.P y ∈ M0 p A' := sorry

def M : AmaxWithCoefficients p A →+* AmaxWithCoefficients p A' := padicCompletionMap₂ p (m.P.restrict _ _ m.P_mem)

def B : BmaxPlusWithCoefficients p A →+* BmaxPlusWithCoefficients p A' :=
  IsLocalization.map (M := Submonoid.powers (p : AmaxWithCoefficients p A)) (T := Submonoid.powers (p : AmaxWithCoefficients p A')) _
    m.M (by rintro _ ⟨n, rfl⟩; exact ⟨n, by simp⟩)

def D (h : ∀ a, θ p a = 0 → θ p (m.f a) = 0) : BdRPlusWithCoefficients p A →+* BdRPlusWithCoefficients p A' :=
  compMap _ _ m.P (by
    rw [ThetaKernelIdeal, map_le_iff_le_comap]
    intro a ha
    simpa [ThetaKernelIdeal, P_alg, morphism_map_ainf] using
      mem_map_of_mem ((algebraMap (AinfWithCoefficients p A') (RP p A')).comp (iR p A')) (h a ha))

end Mor

theorem J0_map (f : Ainf p →ₐ[ℤ_[p]] Ainf p) (h : ∀ a, θ p a = 0 → f a ∈ J0 p) :
    ∀ a ∈ J0 p, f a ∈ J0 p := sorry

variable (A) in
def mσ (g : Γ p) : Mor p A A := ⟨AlgHom.id _ _, σA g, J0_map _ fun a h =>
  Ideal.mem_sup_right (show θ p _ = 0 by rw [θ_σA, h, map_zero])⟩

variable (p A) in
def mφ : Mor p A A := ⟨AlgHom.id _ _, φA, J0_map _ fun a h => by
  obtain ⟨w, hw⟩ := φA_sub a
  rw [hw]
  exact add_mem (Ideal.mem_sup_right (pow_mem_of_mem _ h _ (Fact.out : p.Prime).pos))
    (Ideal.mem_sup_left (mem_span_singleton.2 (dvd_mul_right _ _)))⟩

variable (A) in
def gD (g : Γ p) : BdRPlusWithCoefficients p A →+* BdRPlusWithCoefficients p A := (mσ A g).D fun a h => by
  change θ p (σA g a) = 0
  rw [θ_σA, h, map_zero]

end maps

def xiD : BdRPlusWithCoefficients p A := coeffAinfToBdRPlus p A (iR p A (xi p))

def IsSmallInDeRham (κ m : ℕ) (y : BdRPlusWithCoefficients p A) : Prop := ∃ r d, y = (p : BdRPlusWithCoefficients p A) ^ m * coeffAinfToBdRPlus p A r + xiD p A ^ κ * d

def IsPowMultipleOfAmax (m : ℕ) (y : BmaxPlusWithCoefficients p A) : Prop := ∃ z : AmaxWithCoefficients p A, y = (p : BmaxPlusWithCoefficients p A) ^ m * algebraMap _ _ z

def IsIota (ι : BmaxPlusWithCoefficients p A →+* BdRPlusWithCoefficients p A) : Prop := (∀ r, ι (rB p A r) = coeffAinfToBdRPlus p A r) ∧
  ∀ κ y, IsPowMultipleOfAmax p A κ y → IsSmallInDeRham p A κ 0 (ι y)

open Classical in
def iota : BmaxPlusWithCoefficients p A → BdRPlusWithCoefficients p A := if h : ∃ ι, IsIota p A ι then h.choose else 0

end

end PadicHodge

end

section

open scoped TensorProduct Matrix Nat Classical
open Ideal

namespace PadicHodge

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def ep : Fl p := Classical.epsilon fun e => (e ^ p).untilt = 1 ∧ e.untilt ≠ 1

def mu1 : Ainf p := tm (ep p) - 1

def mu : Ainf p := tm (ep p ^ p) - 1

def tC : Acris p := logT (ep p ^ p)

variable {p}

def nF (x : Fl p) : ℝ := ‖(x.untilt : ℂ_[p])‖

variable (p)

def thP : AinfP p →+* ℂ_[p] :=
  (IsLocalization.Away.lift (S := Localization.Away (p : PadicComplexIntegers₃ p)) (p : PadicComplexIntegers₃ p) (g := (𝓞_ℂ_[p]).subtype)
    (by simpa using p_ne_zero)).comp (fontaineThetaInvertP (PadicComplexIntegers₃ p) p)

def thD : BdRPlus p →+* ℂ_[p] :=
  (Ideal.Quotient.lift (kerP p) (thP p) fun a ha => by
    have h : fontaineThetaInvertP (PadicComplexIntegers₃ p) p a = 0 := ha
    unfold thP
    exact (RingHom.comp_apply _ _ _).trans (by erw [h]; exact map_zero _)).comp
    (AdicCompletion.evalOneₐ (kerP p)).toRingHom

def aD : Ainf p →+* BdRPlus p := (algebraMap (AinfP p) _).comp (algebraMap (Ainf p) _)

variable {p} in
def IsAlg (f : Qp p →+* BdRPlus p) : Prop :=
  (∀ a, thD p (f a) = a) ∧ ∀ a : ℤ_[p], f (algebraMap _ _ a) = aD p (algebraMap _ _ a)

def algClosureToBdRPlus : Qp p → BdRPlus p := if h : ∃ f, IsAlg f then h.choose else 0

section

variable (A : Type) [CommRing A] [Algebra ℤ_[p] A]

def iP : AinfP p →+* RP p A :=
  IsLocalization.map (M := Submonoid.powers (p : Ainf p)) (T := Submonoid.powers (p : AinfWithCoefficients p A)) _
    (iR p A) (by rintro _ ⟨n, rfl⟩; exact ⟨n, by simp⟩)

theorem iP_mem_M0_of_mem_Acris0 : ∀ y ∈ Acris0 p, iP p A y ∈ M0 p A := sorry

def cM : Acris p →+* AmaxWithCoefficients p A := padicCompletionMap₂ p ((iP p A).restrict _ _ (iP_mem_M0_of_mem_Acris0 p A))

def tB : BmaxPlusWithCoefficients p A := algebraMap (AmaxWithCoefficients p A) _ (cM p A (tC p))

theorem kerP_le : kerP p ≤ (ThetaKernelIdeal p A).comap (iP p A) := sorry

def jD : BdRPlus p →+* BdRPlusWithCoefficients p A := compMap _ _ (iP p A) (kerP_le p A)

end

end

end PadicHodge

end

end

section
new_file
set_option autoImplicit true
set_option maxSynthPendingDepth 1

section

open scoped TensorProduct Matrix Classical
open Ideal

namespace PadicHodge.T

variable (p : ℕ) [Fact p.Prime]

section

variable (A : Type) [CommRing A] [Algebra ℤ_[p] A]

structure AmaxCoefficientProperties : Prop where
  tf : ∀ z : AmaxWithCoefficients p A, (p : AmaxWithCoefficients p A) * z = 0 → z = 0
  complete : IsAdicComplete (span {(p : AmaxWithCoefficients p A)}) (AmaxWithCoefficients p A)
  dense : ∀ (z : AmaxWithCoefficients p A) k, ∃ y : M0 p A, (p : AmaxWithCoefficients p A) ^ k ∣ z - algebraMap _ _ y
  inj : Function.Injective (rB p A)
  small : ∀ x, nF x < 1 → ∃ N, IsPowMultipleOfAmax p A 1 (rB p A (iR p A (tm x)) ^ N)
  frobenius_xi_eq_p_mul_unit : ∃ u : (AmaxWithCoefficients p A)ˣ, algebraMap (AinfWithCoefficients p A) (AmaxWithCoefficients p A) (iR p A (φA (xi p))) = p * u
  t_nzd : tB p A ∈ nonZeroDivisors (BmaxPlusWithCoefficients p A)
  t_phi : (mφ p A).B (tB p A) = p * tB p A
  t_σ : ∀ g, (mσ A g).B (tB p A) = rB p A (iR p A (algebraMap ℤ_[p] _
    (cyclotomicCharacter (Qp p) p g.toRingEquiv : ℤ_[p]ˣ))) * tB p A
  t_mu : Associated (tB p A) (rB p A (iR p A (mu p)))
  t_set : ∀ y ∈ muSet p, Associated (tB p A) (rB p A (iR p A y))
  cont : ∀ (z : AmaxWithCoefficients p A) k, ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧
    ∀ g ∈ U, (p : AmaxWithCoefficients p A) ^ k ∣ (mσ A g).M z - z
  fs3 : ∀ j, ∃ c, ∀ a m, IsPowMultipleOfAmax p A (m + c) (tB p A ^ j * rB p A (aR p A a)) → (p : A) ^ m ∣ a

structure DeRhamRingEmbedding : Prop where
  iota : ∃ ι : BmaxPlusWithCoefficients p A →+* BdRPlusWithCoefficients p A, IsIota p A ι ∧ ⇑ι = iota p A
  iota_inj : Function.Injective (PadicHodge.iota p A)
  iota_σ : ∀ g y, PadicHodge.iota p A ((mσ A g).B y) = gD A g (PadicHodge.iota p A y)
  iota_t : Associated (PadicHodge.iota p A (tB p A)) (xiD p A)
  p_unit : IsUnit (p : BdRPlusWithCoefficients p A)
  mu1 : IsUnit (coeffAinfToBdRPlus p A (iR p A (mu1 p)))
  nzd : xiD p A ∈ nonZeroDivisors (BdRPlusWithCoefficients p A)
  complete : IsAdicComplete (span {xiD p A}) (BdRPlusWithCoefficients p A)
  bdd : ∀ κ y, ∃ c, IsSmallInDeRham p A κ 0 ((p : BdRPlusWithCoefficients p A) ^ c * y)
  sep : ∀ κ y, (∀ m, IsSmallInDeRham p A κ m y) → xiD p A ^ κ ∣ y
  inv : ∀ κ y, 0 < κ → IsSmallInDeRham p A κ 1 y → ∃ y', IsSmallInDeRham p A κ 1 y' ∧ (1 + y) * (1 + y') = 1
  int : ∀ r, xiD p A ∣ coeffAinfToBdRPlus p A r → iR p A (xi p) ∣ r

end

def Max : Prop := ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A], Coef p A → AmaxCoefficientProperties p A

def DRs : Prop := ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A], Coef p A → DeRhamRingEmbedding p A

end PadicHodge.T

end

end

section
new_file
set_option autoImplicit true
set_option maxSynthPendingDepth 1

section

open Ideal

namespace PadicHodge.G

noncomputable section

variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem coef_padicInt₂ : Coef p ℤ_[p] := sorry

theorem jD_padicInt_bijective : Function.Bijective (jD p ℤ_[p]) := sorry

theorem ex_t (hM : T.Max p) (hD : T.DRs p) : ∃ t : BdRPlus p, Associated t (aD p (xi p)) ∧
    (∀ g, σDp g t = algClosureToBdRPlus p (epsL g) * t) ∧
    ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A], Coef p A → jD p A t = iota p A (tB p A) := sorry

end

end PadicHodge.G

end

end

section
new_file
set_option autoImplicit true
set_option maxSynthPendingDepth 1

section

open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Classical Pointwise
set_option linter.unusedSectionVars false

noncomputable section

namespace AutomorphicRepresentationsGL

open AdelicSymplecticBasics (Pl Fv)
open WeilDeligneTheory.F (Ex)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

variable (L) in
def placesOver₃ (v : Pl K) : Finset (Pl L) :=
  ((IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 L)).preimage (f := HeightOneSpectrum.asIdeal)
    fun _ _ _ _ e => HeightOneSpectrum.ext e).toFinset

theorem exists_completion_hom_of_mem_plOv {v : Pl K} {w : Pl L} (h : w ∈ placesOver₃ L v) :
    ∃ f : Fv K v →+* Fv L w, Ex (algebraMap K L) f := sorry

end AutomorphicRepresentationsGL

end

end

end

section
new_file
set_option autoImplicit true
set_option maxSynthPendingDepth 1

open NumberField IsDedekindDomain Filter Matrix
open scoped Classical

noncomputable section

namespace AutomorphicTensorProduct

open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu)

abbrev Pl (k : Type) [Field k] [NumberField k] := AdelicSymplecticBasics.Pl k

section places

variable {k k' : Fld} [NumberField k] [NumberField k']

def below (f : k →+* k') (w : Pl k') : Pl k := Classical.epsilon fun v =>
  ∀ x : 𝓞 k, x ∈ v.asIdeal ↔ RingOfIntegers.mapRingHom f x ∈ w.asIdeal

abbrev und (h : k ≤ k') (w : Pl k') : Pl k := below (incl h) w

def fd (h : k ≤ k') (w : Pl k') : ℕ := Nat.log (Ideal.absNorm (und h w).asIdeal) (Ideal.absNorm w.asIdeal)

abbrev ψv (v : Pl k) := psi (ptV k v)

end places

section forms

variable {k k' : Fld} [NumberField k] [NumberField k'] {n m : ℕ}

def CF (k : Fld) [NumberField k] : Type := {p : Σ n : ℕ, Cusp k (Fin n) // 0 < p.1}

abbrev CF.rk (π : CF k) : ℕ := π.1.1

abbrev CF.f (π : CF k) : Cusp k (Fin π.rk) := π.1.2

abbrev cf (π : Cusp k (Fin n)) (h : 0 < n) : CF k := ⟨⟨n, π⟩, h⟩

abbrev Isob (k : Fld) [NumberField k] : Type := Multiset (CF k)

def rank (A : Isob k) : ℕ := (A.map CF.rk).sum

def Unit (A : Isob k) : Prop := ∀ π ∈ A, π.f.Unitary

def twI (χ : Hecke k) (A : Isob k) : Isob k := A.map fun π => cf (π.f.tw χ) π.2

def dualI (A : Isob k) : Isob k := A.map fun π => cf π.f.dual π.2

def sat {v : Pl k} (ρ : Rp (GLv (Fin n) v)) : Multiset ℂ := Classical.epsilon fun t => ∃ α, HeckeM ρ α ∧ t = ms α

def SphI (A : Isob k) (v : Pl k) : Prop := ∀ π ∈ A, (π.f.loc v).Sph

def satI (A : Isob k) (v : Pl k) : Multiset ℂ := A.bind fun π => sat (π.f.loc v)

abbrev localComponentClass (π : Cusp k (Fin n)) (v : Pl k) : Cl (ptV k v) := cl (x := ptV k v) (π.loc v)

def tens (s t : Multiset ℂ) : Multiset ℂ := s.bind fun a => t.map (a * ·)

def IsWeakTensorProduct₂ (A B C : Isob k) : Prop := ∀ᶠ v in cofinite, satI C v = tens (satI A v) (satI B v)

def WBC (h : k ≤ k') (A : Isob k) (A' : Isob k') : Prop := ∀ᶠ w in cofinite, satI A' w = (satI A (und h w)).map (· ^ fd h w)

def eulerPolynomial₂ (s : Multiset ℂ) : Polynomial ℂ := (s.map fun a => 1 - Polynomial.C a * Polynomial.X).prod

def IsWeakAutomorphicInduction (h : k ≤ k') (A' : Isob k') (A : Isob k) : Prop := ∀ᶠ v in cofinite,
  eulerPolynomial₂ (satI A v) = ∏ᶠ w ∈ {w | und h w = v}, Polynomial.expand ℂ (fd h w) (eulerPolynomial₂ (satI A' w))

end forms

end AutomorphicTensorProduct

end
end

section
new_file
set_option autoImplicit true
set_option maxSynthPendingDepth 1

section

open NumberField Filter
open scoped Classical

noncomputable section

namespace BaseChangeAndInduction

open AutomorphicRepresentationsGL
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu)
variable {k k' : Fld} [NumberField k] [NumberField k']

def UH (χ : Hecke k) : Prop := ∀ a, ‖(χ.χ a : ℂ)‖ = 1

def cjI (σ : k ≃+* k) (A : Isob k) : Isob k := A.map fun π => cf (π.f.cj σ) π.2

def ipI (A B : Isob k) : ℕ := (A.map fun a => B.count a).sum

def pE (A : Isob k) (φ : k →+* ℂ) : Multiset (ℤ × ℂ) := A.bind fun π => π.f.parameterAtEmbedding φ

def ov (h : k ≤ k') (v : AutomorphicTensorProduct.Pl k) : Finset (AutomorphicTensorProduct.Pl k') := letI := (incl h).toAlgebra; placesOver₃ k' v

def twistOrbitSum (η : Hecke k) (d : ℕ) (A : Isob k) : Isob k := ∑ j ∈ Finset.range d, twI (η.pow j) A

end BaseChangeAndInduction

end

end

end

section
new_file
set_option autoImplicit true
set_option maxSynthPendingDepth 1

section

open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false

noncomputable section

namespace BaseChangeAndInduction.QuadraticCharacterInduction

open AutomorphicRepresentationsGL
open AdelicSymplecticBasics (Pl Fv)
open WeilDeligneTheory.F (Ex)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem mem_under (w : Pl L) : w ∈ placesOver₃ L (w.under (𝓞 K)) := sorry

def iL (w : Pl L) : Fv K (w.under (𝓞 K)) →+* Fv L w := (exists_completion_hom_of_mem_plOv (mem_under (K := K) w)).choose

theorem norm_iL_le_one (w : Pl L) {b : Fv K (w.under (𝓞 K))} (hb : ‖b‖ ≤ 1) : ‖iL w b‖ ≤ 1 := sorry

variable (K L) in
def finiteAdeleInclusion : FiniteAdeles₄ K →* FiniteAdeles₄ L where
  toFun x := FiniteAdeles₄.mk' (fun w => iL w (ev (w.under (𝓞 K)) x)) (by
    have hS := Filter.eventually_cofinite.1 (ev_int x)
    refine ((Set.Finite.biUnion hS fun v _ => (placesOver₃ L v).finite_toSet)).subset fun w hw => ?_
    refine Set.mem_biUnion (x := w.under (𝓞 K)) (fun h => hw (norm_iL_le_one w h)) (mem_under w))
  map_one' := ext_ev fun w => by show iL w (ev _ 1) = ev w 1; simp
  map_mul' x y := ext_ev fun w => by
    show iL w (ev _ (x * y)) = iL w (ev _ x) * iL w (ev _ y); rw [map_mul, map_mul]

variable (K) in
theorem exists_ideleInclusion (x : IdeleGroup₃ K) : ∃ y : IdeleGroup₃ L, (∀ σ : L →+* ℂ, embeddingComponent y σ = embeddingComponent x (σ.comp (algebraMap K L))) ∧
    y.2 = Units.map (finiteAdeleInclusion K L) x.2 := sorry

variable (K L) in
def iI : IdeleGroup₃ K →* IdeleGroup₃ L := MonoidHom.mk' (fun x => (exists_ideleInclusion K x).choose) fun x y => idele_ext_embeddingComponent (fun σ => by
  rw [embeddingComponent_mul, (exists_ideleInclusion K (x * y)).choose_spec.1, (exists_ideleInclusion K x).choose_spec.1,
    (exists_ideleInclusion K y).choose_spec.1, embeddingComponent_mul]) (by
  rw [(exists_ideleInclusion K (x * y)).choose_spec.2, Prod.snd_mul, Prod.snd_mul, (exists_ideleInclusion K x).choose_spec.2,
    (exists_ideleInclusion K y).choose_spec.2, map_mul])

theorem continuous_iI : Continuous (iI K L) := sorry

theorem iI_ratI_eq_ratI_map (a : Kˣ) : iI K L (principalIdele₂ K a) = principalIdele₂ L (Units.map (algebraMap K L).toMonoidHom a) := sorry

def res (χ : Hecke L) : Hecke K := ⟨χ.χ.comp (iI K L), χ.cont.comp continuous_iI, fun a => by
  rw [MonoidHom.comp_apply, iI_ratI_eq_ratI_map, χ.triv]⟩

end BaseChangeAndInduction.QuadraticCharacterInduction

end

end

end

section
new_file
set_option autoImplicit true
set_option maxSynthPendingDepth 1

section

open NumberField Filter Polynomial
open scoped Classical

noncomputable section

namespace BaseChangeAndInduction.LocalBaseChange₃

open AutomorphicRepresentationsGL
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu)

instance instCharCusp : Fact AutomorphicRepresentationsGL.CharCusp := sorry

end BaseChangeAndInduction.LocalBaseChange₃

end

end

end

section
new_file
set_option autoImplicit true
set_option maxSynthPendingDepth 1

open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace BaseChangeAndInduction.CharacterGammaInduction

open AutomorphicRepresentationsGL
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction.QuadraticCharacterInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu)
variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}

abbrev rs (h : k ≤ k') (χ : Hecke k') : Hecke k := letI := (incl h).toAlgebra; res χ

end BaseChangeAndInduction.CharacterGammaInduction

end
end

section
new_file AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.DedekindDomain.CompletionBaseChange
set_option maxSynthPendingDepth 1
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 3
set_option Elab.async false

section

variable {R S : Type*} [Ring R]

section

section

open scoped TensorProduct
variable {R S : Type*} [CommSemiring R] [CommSemiring S] {φ : R →+* S}
    {A B : Type*}
variable (F : Type*) [CommSemiring F] {A : Type*} [Ring A]
    [Algebra F A]

section

section

open scoped WithZero Valued TensorProduct
open Valuation.IsRankOneDiscrete WithZero
variable (A K L B : Type*) [CommRing A] [CommRing B] [Algebra A B] [Field K] [Field L]
    [Algebra A K] [IsFractionRing A K] [Algebra B L] [IsDedekindDomain A]
    [Algebra K L] [Algebra A L] [IsScalarTower A B L] [IsScalarTower A K L]
variable [Algebra.IsIntegral A B] [IsFractionRing B L] [IsDedekindDomain B]

namespace IsDedekindDomain.HeightOneSpectrum

variable (v : HeightOneSpectrum A) {A B}

section shortcut_instances

private noncomputable instance instValuedAdicCompletionWithZeroMultiplicativeInt : Valued (v.adicCompletion K) ℤᵐ⁰ := inferInstance

private noncomputable instance instFieldAdicCompletion : Field (v.adicCompletion K) := inferInstance

private noncomputable instance instCommRingAdicCompletion : CommRing (v.adicCompletion K) := inferInstance

private noncomputable instance instCommSemiringAdicCompletion : CommSemiring (v.adicCompletion K) := inferInstance

private noncomputable instance instSemiringAdicCompletion : Semiring (v.adicCompletion K) := inferInstance

end shortcut_instances

end IsDedekindDomain.HeightOneSpectrum

end
end
end
end
end
end


open IsDedekindDomain.HeightOneSpectrum (instCommRingAdicCompletion instSemiringAdicCompletion instFieldAdicCompletion instCommSemiringAdicCompletion instValuedAdicCompletionWithZeroMultiplicativeInt)

section
new_file

open Filter Topology

noncomputable section

namespace GeneralLinearForms.RamanujanBridge

class Ops (T : Type) extends Add T, Mul T, Neg T, Zero T, One T

end GeneralLinearForms.RamanujanBridge

end
end

section
new_file

open Matrix

noncomputable section

namespace GeneralLinearForms.RamanujanBridge

instance ofRing (R : Type) [CommRing R] : Ops R := {}

end GeneralLinearForms.RamanujanBridge

end
end

section
new_file
set_option autoImplicit true
set_option maxSynthPendingDepth 1

section

open PadicHodge IsLocalRing AutomorphyLiftingStatement Module

noncomputable section

namespace TotallyRealModularity.FontaineLaffaille.h

variable {p : ℕ} [hp : Fact p.Prime]

instance instNeZeroNat_functoriality : NeZero p := ⟨hp.out.ne_zero⟩

end TotallyRealModularity.FontaineLaffaille.h

end

end

end

section
new_file

open NumberField Filter Matrix Complex RamanujanSelberg
open scoped Classical ComplexConjugate Topology

noncomputable section

namespace LocalLanglandsTheory

abbrev Qb : Type := AlgebraicClosure ℚ

abbrev GQ : Type := Qb ≃ₐ[ℚ] Qb

abbrev SU2 : Type := Matrix.specialUnitaryGroup (Fin 2) ℂ

abbrev Mat (n : ℕ) : Type := Matrix (Fin n) (Fin n) ℂ

def Deg (P : Ideal (𝓞 Qb)) (q : ℕ) (σ : GQ) (n : ℤ) : Prop :=
  ∃ a b : ℕ, n = (a : ℤ) - b ∧ ∀ x : 𝓞 Qb, (σ • x) ^ q ^ b - x ^ q ^ a ∈ P

structure Datum : Type 1 where
  Z : Type
  [grp : Group Z]
  [top : TopologicalSpace Z]
  [tg : IsTopologicalGroup Z]
  gal : Z →* GQ
  onto : Function.Surjective gal
  isOpen : ∀ a, IsOpen {z | gal z a = a}
  P : Nat.Primes → Ideal (𝓞 Qb)
  max : ∀ p, (P p).IsMaximal ∧ ((p : ℕ) : 𝓞 Qb) ∈ P p
  w : Nat.Primes → GQ → Z
  w_mul : ∀ p σ τ m n, Deg (P p) p σ m → Deg (P p) p τ n → w p (σ * τ) = w p σ * w p τ
  w_gal : ∀ p σ n, Deg (P p) p σ n → gal (w p σ) = σ
  w_cont : ∀ p, ∀ U ∈ 𝓝 (1 : Z), ∃ A : Finset Qb, ∀ σ, Deg (P p) p σ 0 → (∀ a ∈ A, σ a = a) → w p σ ∈ U
  s : Nat.Primes → SU2 →* Z
  s_cont : ∀ p, Continuous (s p)
  s_gal : ∀ p c, gal (s p c) = 1
  comm : ∀ p σ n c, Deg (P p) p σ n → w p σ * s p c = s p c * w p σ
  e : Qb →+* ℂ
  ι : ℂˣ →* Z
  ι_cont : Continuous ι
  ι_gal : ∀ u, gal (ι u) = 1
  j : Z
  j_sq : j * j = ι (-1)
  j_conj : ∀ u u' : ℂˣ, (u' : ℂ) = conj (u : ℂ) → j * ι u = ι u' * j
  j_gal : ∀ a, e (gal j a) = conj (e a)

attribute [instance] Datum.grp Datum.top Datum.tg

def Completes {K : Type} [Field K] [NumberField K] (L : Pl K → ℂ → ℂ) (μ : Multiset ℂ) (T : Multiset ℝ) (C : ℝ) (η : ℂ) (Λ : ℂ → ℂ) : Prop :=
  (∀ x ∈ μ, 0 ≤ x.re) ∧ 0 < C ∧ ‖η‖ = 1 ∧ Differentiable ℂ Λ ∧ (∀ s, Λ s = η * conj (Λ (1 - conj s))) ∧ ∀ s : ℂ, 1 < s.re →
    HasProd (fun v => (L v s)⁻¹)
      (Λ s * (μ.map fun x => (Gammaℝ (s + x))⁻¹).prod / ((C : ℂ) ^ (s / 2) * (T.map fun τ : ℝ => (s - τ * I) * (s - 1 - τ * I)).prod))

def euler (q : ℝ) (b : Multiset (ℂ × ℕ)) (s : ℂ) : ℂ := (b.map fun y => 1 - y.1 * (q : ℂ) ^ (-(s + (y.2 : ℂ) / 2))).prod

namespace Datum

variable (D : Datum) {K : Type} [Field K] [NumberField K] (ε : K →+* Qb) {n : ℕ}

def H (z : D.Z) : Prop := ∀ a, D.gal z (ε a) = ε a

def prime (p : Nat.Primes) (x : D.Z) : Ideal (𝓞 Qb) := (D.P p).comap (MulSemiringAction.toRingHom GQ (𝓞 Qb) (D.gal x))

def loc (p : Nat.Primes) (x : D.Z) (σ : GQ) (c : SU2) : D.Z := x⁻¹ * (D.w p (D.gal x * σ * (D.gal x)⁻¹) * D.s p c) * x

def Weil (v : Pl K) (p : Nat.Primes) (x : D.Z) (σ : GQ) (m : ℤ) : Prop :=
  (∀ a : 𝓞 K, a ∈ v.asIdeal ↔ RingOfIntegers.mapRingHom ε a ∈ D.prime p x) ∧ (∀ a, σ (ε a) = ε a) ∧ Deg (D.prime p x) (Ideal.absNorm v.asIdeal) σ m

def emb (x : D.Z) : K →+* ℂ := (D.e.comp (D.gal x : Qb →+* Qb)).comp ε

variable (ρ : D.Z → Mat n)

structure IsRep : Prop where
  one : ρ 1 = 1
  mul : ∀ g h, D.H ε g → D.H ε h → ρ (g * h) = ρ g * ρ h
  unitary : ∀ g, D.H ε g → (ρ g)ᴴ * ρ g = 1
  cont : ContinuousOn ρ {g | D.H ε g}

def Unr (v : Pl K) (a : Multiset ℂ) : Prop := ∀ p x σ (m : ℕ) c, D.Weil ε v p x σ (-m) → (ρ (D.loc p x σ c)).trace = (a.map (· ^ m)).sum

def Attached (Y : RealIsobaricSum K) : Prop := Y.Unitary ∧ D.IsRep ε ρ ∧ ∀ᶠ v in cofinite, ∃ a, Y.HasIsobaricSatakeParameters v a ∧ D.Unr ε ρ v a

def Factor (v : Pl K) (b : Multiset (ℂ × ℕ)) : Prop := (∀ y ∈ b, ‖y.1‖ = 1) ∧ ∀ p x (E : Mat n), Eᴴ = E → E * E = E →
  (∀ X : Mat n, E * X = X ↔ ∀ τ, D.Weil ε v p x τ 0 → ρ (D.loc p x τ 1) * X = X) →
  ∀ σ (m : ℕ) (c : SU2) (t : ℂ), D.Weil ε v p x σ (-(m + 1 : ℕ)) → c.val = !![t, 0; 0, conj t] →
    (ρ (D.loc p x σ c) * E).trace = (b.map fun y => y.1 ^ (m + 1) * ∑ i ∈ Finset.range (y.2 + 1), t ^ i * conj t ^ (y.2 - i)).sum

def Signs (μ : Multiset ℂ) : Prop := ∀ (r : ℕ) (x : Fin r → D.Z), (∀ i, D.H ε ((x i)⁻¹ * D.j * x i)) →
  (∀ y, D.H ε (y⁻¹ * D.j * y) → ∃! i, D.H ε ((x i)⁻¹ * y)) → ∀ (u : ℂˣ) (t : ℝ), ‖(u : ℂ)‖ = Real.exp t →
    ∑ i, (ρ ((x i)⁻¹ * (D.j * D.ι u) * x i)).trace = (μ.map fun y => exp ((Real.pi * y.re + 2 * t * y.im : ℝ) * I)).sum

structure Laws : Prop where
  par : ∀ Y : RealIsobaricSum K, Y.Unitary → (∀ᶠ v in cofinite, ∃ a, Y.HasIsobaricSatakeParameters v a) → ∃ ρ : D.Z → Mat Y.rank, D.Attached ε ρ Y
  aut : ∀ n (ρ : D.Z → Mat n), D.IsRep ε ρ → ∃ Y, D.Attached ε ρ Y
  unique : ∀ n n' (ρ : D.Z → Mat n) (ρ' : D.Z → Mat n'), D.IsRep ε ρ → D.IsRep ε ρ' → (∀ᶠ v in cofinite, ∃ a, D.Unr ε ρ v a ∧ D.Unr ε ρ' v a) →
    ∀ g, D.H ε g → (ρ g).trace = (ρ' g).trace
  good : ∀ n (ρ : D.Z → Mat n) Y, D.Attached ε ρ Y → ∀ v a, Y.HasIsobaricSatakeParameters v a → D.Unr ε ρ v a
  inf : ∀ n (ρ : D.Z → Mat n) Y (l : (K →+* ℂ) → Multiset ℂ), D.Attached ε ρ Y → (∀ τ, Y.HasIsobaricInfinitesimalCharacter τ (l τ)) → ∀ x (u : ℂˣ) ζ, (u : ℂ) = exp ζ →
    (ρ (x⁻¹ * D.ι u * x)).trace = ((l (D.emb ε x)).map fun z => exp (z * ζ - conj z * conj ζ)).sum
  equation : ∀ n (ρ : D.Z → Mat n), D.IsRep ε ρ → ∃ (b : Pl K → Multiset (ℂ × ℕ)) (μ : Multiset ℂ) (T : Multiset ℝ) (C : ℝ) (η : ℂ) (Λ : ℂ → ℂ),
    (∀ v, D.Factor ε ρ v (b v)) ∧ D.Signs ε ρ μ ∧ Completes (fun v => euler (q v) (b v)) μ T C η Λ ∧ ∀ s, Λ s = 0 → s.re = 1 / 2
  artin : ∀ n (ρ : D.Z → Mat n) Y, D.Attached ε ρ Y → Y.r = 1 → (∀ τ, Y.HasIsobaricInfinitesimalCharacter τ (Multiset.replicate n 0)) →
    ∃ A : Finset Qb, ∀ g, D.H ε g → (∀ a ∈ A, D.gal g a = a) → ρ g = 1
  sep : ∃ (f : Form K) (z : (K →+* ℂ) → ℂ), f.n = 1 ∧ (∀ᶠ v in cofinite, ∃ a, Sat v f.φ a) ∧ Function.Injective z ∧ ∀ τ, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ {z τ}

def IsLanglands : Prop := ∀ (K : Type) [Field K] [NumberField K] (ε : K →+* Qb), D.Laws ε

end Datum

def LanglandsGroup : Prop := ∃ D : Datum, D.IsLanglands

end LocalLanglandsTheory

end
end

section
new_file

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate Pointwise

noncomputable section

namespace LocalLanglandsTheory

open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob satI)

def boundedParameterCharacter (x : Pt) (φ : Par x) (σ : GQ) (c : SU2) : ℂ := (φ.map fun a => a.1.1.1 σ * (TotallyRealAndCMFunctoriality.symPowerMatrix a.1.2 c.val).trace).sum

def finiteParameter (x : Pt) (A : Isob x.k) : Par x := A.bind fun π => π.f.par x

section

variable {k : Fld} [NumberField k] (A : Isob k) {n : ℕ}

def finiteParameterCharacter (P : Ideal (𝓞 Qb)) (σ : GQ) (c : SU2) : ℂ :=
  if hP : P.IsMaximal then boundedParameterCharacter (ptP k inferInstance P hP) (finiteParameter (ptP k inferInstance P hP) A) σ c else 0

def realParameter (w : RP k) : Multiset (SymmetricPowerDeduction.RI × ℝ) := A.bind fun π => π.f.parR w

def complexParameter (w : CP k) : Multiset (ℤ × ℂ) := A.bind fun π => π.f.parC w

def characterOnComplexUnits (τ : k →+* ℂ) (u : ℂˣ) : ℂ := ((BaseChangeAndInduction.pE A τ).map fun a => chC a.1 a.2 u).sum

def characterOnNontrivialCoset (τ : k →+* ℂ) (u : ℂˣ) : ℂ := if h : (InfinitePlace.mk τ).IsReal then
  ((realParameter A ⟨_, h⟩).map fun a => a.1.elim (fun c => (-1) ^ c.1.toNat * (‖(u : ℂ)‖ : ℂ) ^ (2 * (a.2 + c.2 * I))) fun _ => 0).sum else 0

def TemperedFin : Prop := ∀ P hP, ∀ a ∈ finiteParameter (ptP k inferInstance P hP) A, a.2 = 0

def TemperedInf : Prop := (∀ w, ∀ a ∈ realParameter A w, a.2 = 0) ∧ ∀ w, ∀ a ∈ complexParameter A w, a.2.re = 0

def shifts : Multiset ℂ :=
  ∑ w, ((realParameter A w).bind fun a => a.1.elim (fun c => {(c.1.toNat : ℂ) + (a.2 + c.2 * I)})
    fun c => {((c.1 : ℕ) : ℂ) / 2 + (a.2 + c.2 * I), ((c.1 : ℕ) : ℂ) / 2 + 1 + (a.2 + c.2 * I)}) +
  ∑ w, (complexParameter A w).bind fun a => {(a.1.natAbs : ℂ) / 2 + a.2, (a.1.natAbs : ℂ) / 2 + 1 + a.2}

def inverseArchimedeanLFactor (s : ℂ) : ℂ := (∏ w, ParameterLFactorInv (l := locR) (realParameter A w) s) * ∏ w, ((complexParameter A w).map fun a => (Gammaℂ (s + a.2 + (a.1.natAbs : ℂ) / 2))⁻¹).prod

def epsInf : ℂ := (∏ w, ((realParameter A w).map fun a => realEpsilon a.1 0).prod) * ∏ w, ((complexParameter A w).map fun a => I ^ a.1.natAbs).prod

def localLFactorInv (v : AutomorphicTensorProduct.Pl k) (s : ℂ) : ℂ := ParameterLFactorInv (finiteParameter (ptV k v) A) s

def localEpsilonFactor (v : AutomorphicTensorProduct.Pl k) (s : ℂ) : ℂ := epsPsi (ptV k v) (psi (ptV k v)) (finiteParameter (ptV k v) A) s

variable (D : Datum) (ρ : D.Z → Mat n)

abbrev inc (k : Fld) : k →+* Qb := algebraMap k Qb

def IsAttachedParameter : Prop := AutomorphicTensorProduct.Unit A ∧ D.IsRep (inc k) ρ ∧ ∀ᶠ v in cofinite, D.Unr (inc k) ρ v (satI A v)

structure Compatible : Prop where
  temperedFin : TemperedFin A
  temperedInf : TemperedInf A
  fin : ∀ p x c, ∀ σ ∈ WW k (D.prime p x), (ρ (D.loc p x σ c)).trace = finiteParameterCharacter A (D.prime p x) σ c
  complex : ∀ x u, (ρ (x⁻¹ * D.ι u * x)).trace = characterOnComplexUnits A (D.emb (inc k) x) u
  real : ∀ x u, D.H (inc k) (x⁻¹ * D.j * x) → (ρ (x⁻¹ * (D.j * D.ι u) * x)).trace = characterOnNontrivialCoset A (D.emb (inc k) x) u

variable (k) in
def Irreducible : Prop := 0 < n ∧ ∀ V : Submodule ℂ (Fin n → ℂ), (∀ g, D.H (inc k) g → ∀ y ∈ V, ρ g *ᵥ y ∈ V) → V = ⊥ ∨ V = ⊤

end

section

variable (k : Fld) {s : ℕ} (E : Fin s → Fld) (n : Fin s → ℕ)

abbrev Emb (k K : Fld) : Type := Gal k ⧸ (Gal K).subgroupOf (Gal k)

abbrev Dual : Type := ∀ i, Emb k (E i) → unitaryGroup (Fin (n i)) ℂ

def permute : Gal k →* MulAut (Dual k E n) where
  toFun σ := ⟨⟨fun U i x => U i (σ⁻¹ • x), fun U i x => U i (σ • x), fun U => by funext i x; simp, fun U => by funext i x; simp⟩, fun _ _ => rfl⟩
  map_one' := by ext U i x; simp
  map_mul' _ _ := by ext U i x; simp [mul_smul]

abbrev LGroup : Type := Dual k E n ⋊[permute k E n] Gal k

end

def along (e : Qb →+* ℂ) (t : GQ) (K : Fld) : K →+* ℂ := (e.comp (t : Qb →+* Qb)).comp (inc K)

def IsArtin {k : Fld} {n : ℕ} (r : Gal k →* Mat n) : Prop := (∀ g, (r g)ᴴ * r g = 1) ∧ ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : Gal k, (g : GQ) ∈ Gal N → r g = 1

end LocalLanglandsTheory

end
end

section
new_file
attribute [-instance] BaseChangeAndInduction.LocalBaseChange₃.instCharCusp
attribute [-instance] instCommRingAdicCompletion instSemiringAdicCompletion instFieldAdicCompletion instCommSemiringAdicCompletion instValuedAdicCompletionWithZeroMultiplicativeInt
attribute [-instance] GeneralLinearForms.RamanujanBridge.ofRing

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate Pointwise

noncomputable section

namespace LocalLanglandsTheory

open AutomorphicRepresentationsGL
open WeilDeligneTheory BaseChangeAndInduction SymmetricPowerDeduction.Loc
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob satI SphI twI dualI cf)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu)

section

variable {k : Fld} [NumberField k]

abbrev isobaricOfHecke (χ : Hecke k) : Isob k := {cf χ.cusp one_pos}

def isobaricInfinityType₂ (A : Isob k) (τ : k →+* ℂ) : Multiset ℂ := A.bind fun π => π.f.inf τ

end

def dualLFactorInv {k : Fld} [NumberField k] (A : Isob k) (v : AutomorphicTensorProduct.Pl k) (s : ℂ) : ℂ := ParameterLFactorInv (dualP (finiteParameter (ptV k v) A)) s

end LocalLanglandsTheory

end
end

section
new_file

open Filter Topology

noncomputable section

namespace GeneralLinearForms.CompletedLFunctionComparison

open GeneralLinearForms.RamanujanBridge

class Grp (Z : Type) extends Mul Z, One Z, Inv Z

end GeneralLinearForms.CompletedLFunctionComparison

end
end

section
new_file

open NumberField Filter Topology Matrix
open scoped Classical ComplexConjugate

noncomputable section

namespace GeneralLinearForms.CompletedLFunctionComparison

open GeneralLinearForms.RamanujanBridge
open LocalLanglandsTheory (Qb GQ)

instance ofGroup (Z : Type) [Group Z] : Grp Z := {}

end GeneralLinearForms.CompletedLFunctionComparison

end
end

section
new_file
set_option maxSynthPendingDepth 1
attribute [-instance] instCommRingAdicCompletion instSemiringAdicCompletion instFieldAdicCompletion instCommSemiringAdicCompletion instValuedAdicCompletionWithZeroMultiplicativeInt
attribute [-instance] GeneralLinearForms.RamanujanBridge.Ops.toZero
attribute [-instance] GeneralLinearForms.RamanujanBridge.ofRing
attribute [-instance] GeneralLinearForms.CompletedLFunctionComparison.ofGroup

noncomputable section

namespace GaussianFoundations

variable {ι κ μ α : Type} {M N : Type} [AddCommGroup M] [AddCommGroup N]

structure Mat (ι κ : Type) where
  row : κ → ι →₀ ℤ

namespace Mat

def app (f : Mat ι κ) : (ι → M) →+ (κ → M) where
  toFun x k := Finsupp.linearCombination ℤ x (f.row k)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [Finsupp.linearCombination_apply, Finsupp.sum_add]

theorem app_natural (f : Mat ι κ) (g : M →+ N) (x : ι → M) (k : κ) : f.app (fun i => g (x i)) k = g (f.app x k) := sorry

def of (F : ∀ {M : Type} [AddCommGroup M], (ι → M) → κ → M)
    (_ : ∀ {M N : Type} [AddCommGroup M] [AddCommGroup N] (g : M →+ N) (x : ι → M) (k : κ),
      F (fun i => g (x i)) k = g (F x k) := by intros; first | rfl | (simp [apply_ite]; done) | aesop) : Mat ι κ :=
  ⟨F fun i => Finsupp.single i 1⟩

def comp (g : Mat κ μ) (f : Mat ι κ) : Mat ι μ :=
  of (fun x => g.app (f.app x)) fun h x k => by simp only [← app_natural]

@[simp] theorem comp_app (g : Mat κ μ) (f : Mat ι κ) (x : ι → M) : (g.comp f).app x = g.app (f.app x) := sorry

def pull (e : κ → ι) : Mat ι κ := of fun x k => x (e k)

@[simp] theorem pull_app (e : κ → ι) (x : ι → M) : (pull e).app x = fun k => x (e k) := sorry

abbrev fst : Mat (ι ⊕ κ) ι := pull .inl

abbrev snd : Mat (ι ⊕ κ) κ := pull .inr

def pair (f : Mat ι κ) (g : Mat ι μ) : Mat ι (κ ⊕ μ) := ⟨Sum.elim f.row g.row⟩

@[simp] theorem pair_app (f : Mat ι κ) (g : Mat ι μ) (x : ι → M) : (pair f g).app x = Sum.elim (f.app x) (g.app x) := sorry

instance instOne : One (Mat ι ι) := ⟨pull id⟩

instance instZero : Zero (Mat ι κ) := ⟨of fun _ _ => 0⟩

instance instAdd : Add (Mat ι κ) := ⟨fun f g => ⟨f.row + g.row⟩⟩

instance instNeg : Neg (Mat ι κ) := ⟨fun f => ⟨-f.row⟩⟩

instance instSub : Sub (Mat ι κ) := ⟨fun f g => ⟨f.row - g.row⟩⟩

@[simp] theorem one_app (x : ι → M) : (1 : Mat ι ι).app x = x := sorry

@[simp] theorem zero_app (x : ι → M) : (0 : Mat ι κ).app x = 0 := sorry

@[simp] theorem add_app (f g : Mat ι κ) (x : ι → M) : (f + g).app x = f.app x + g.app x := sorry

@[simp] theorem neg_app (f : Mat ι κ) (x : ι → M) : (-f).app x = -f.app x := sorry

@[simp] theorem sub_app (f g : Mat ι κ) (x : ι → M) : (f - g).app x = f.app x - g.app x := sorry

def extend (e : ι → κ) : Mat ι κ :=
  of (fun x => Function.extend e x 0) fun g x k => by classical simp only [Function.extend_def]; split <;> simp

end Mat

structure Lin where
  M : Type
  [group : AddCommGroup M]
  IsSub : ∀ {ι : Type}, AddSubgroup (ι → M) → Prop
  top {ι : Type} [Finite ι] : IsSub (⊤ : AddSubgroup (ι → M))
  inf {ι : Type} [Finite ι] {X Y : AddSubgroup (ι → M)} : IsSub X → IsSub Y → IsSub (X ⊓ Y)
  map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : AddSubgroup (ι → M)} : IsSub X → IsSub (X.map f.app)
  comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : AddSubgroup (κ → M)} : IsSub X → IsSub (X.comap f.app)

attribute [instance] Lin.group

structure Lin.Sub (L : Lin) (ι : Type) where
  group : AddSubgroup (ι → L.M)
  isSub : L.IsSub group

namespace Lin.Sub

variable {L : Lin}

instance instSetLikeForallM : SetLike (L.Sub ι) (ι → L.M) where
  coe X := X.group
  coe_injective := by rintro ⟨X, _⟩ ⟨Y, _⟩ h; congr; exact SetLike.coe_injective h

instance instPartialOrder : PartialOrder (L.Sub ι) := .ofSetLike (L.Sub ι)

instance instAddSubgroupClassForallM : AddSubgroupClass (L.Sub ι) (ι → L.M) := sorry

@[ext] theorem ext {X Y : L.Sub ι} (h : ∀ x, x ∈ X ↔ x ∈ Y) : X = Y := sorry

variable [Finite ι] [Finite κ] [Finite μ] [Finite α]

def map (f : Mat ι κ) (X : L.Sub ι) : L.Sub κ := ⟨X.group.map f.app, L.map f X.isSub⟩

def comap (f : Mat ι κ) (X : L.Sub κ) : L.Sub ι := ⟨X.group.comap f.app, L.comap f X.isSub⟩

@[simp] theorem mem_map {f : Mat ι κ} {X : L.Sub ι} {y} : y ∈ X.map f ↔ ∃ x ∈ X, f.app x = y := .rfl

@[simp] theorem mem_comap {f : Mat ι κ} {X : L.Sub κ} {x} : x ∈ X.comap f ↔ f.app x ∈ X := .rfl

theorem _root_.GaussianFoundations.sup_eq_map (X Y : AddSubgroup (ι → M)) :
    X ⊔ Y = (X.comap Mat.fst.app ⊓ Y.comap Mat.snd.app).map (Mat.fst + Mat.snd).app := sorry

instance instLattice : Lattice (L.Sub ι) where
  inf X Y := ⟨X.group ⊓ Y.group, L.inf X.isSub Y.isSub⟩
  sup X Y := ⟨X.group ⊔ Y.group, by rw [GaussianFoundations.sup_eq_map]; exact L.map _ (L.inf (L.comap _ X.isSub) (L.comap _ Y.isSub))⟩
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h h' _ hx := ⟨h hx, h' hx⟩
  le_sup_left X Y := le_sup_left (a := X.group)
  le_sup_right X Y := le_sup_right (a := X.group)
  sup_le X Y Z := sup_le (a := X.group) (b := Y.group) (c := Z.group)

instance instBoundedOrder : BoundedOrder (L.Sub ι) where
  top := ⟨⊤, L.top⟩
  bot := ⟨⊥, by convert L.map (0 : Mat ι ι) L.top; ext; simp [eq_comm]⟩
  le_top _ _ _ := trivial
  bot_le X := bot_le (a := X.group)

variable {X Y : L.Sub ι} {x : ι → L.M}

@[simp] theorem mem_inf : x ∈ X ⊓ Y ↔ x ∈ X ∧ x ∈ Y := .rfl

@[simp] theorem mem_bot : x ∈ (⊥ : L.Sub ι) ↔ x = 0 := .rfl

def inter (X : α → L.Sub ι) : L.Sub ι := (@Finset.univ α (.ofFinite α)).inf X

abbrev ker (f : Mat ι κ) : L.Sub ι := comap f ⊥

def reindex (e : ι ≃ κ) (X : L.Sub ι) : L.Sub κ := X.comap (.pull e)

def prod (X : L.Sub ι) (Y : L.Sub κ) : L.Sub (ι ⊕ κ) := X.comap .fst ⊓ Y.comap .snd

def pi (X : α → L.Sub ι) : L.Sub (α × ι) := inter fun a => (X a).comap (.pull (a, ·))

def sigma {ι : α → Type} [∀ a, Finite (ι a)] (X : ∀ a, L.Sub (ι a)) : L.Sub (Σ a, ι a) :=
  inter fun a => (X a).comap (.pull (⟨a, ·⟩))

def left (κ : Type) [Finite κ] (X : L.Sub ι) : L.Sub (ι × κ) := inter fun k => X.comap (.pull (·, k))

def right (ι : Type) [Finite ι] (Y : L.Sub κ) : L.Sub (ι × κ) := pi fun _ => Y

def pow (ι : Type) [Finite ι] (Q : L.Sub Unit) : L.Sub ι := inter fun i => Q.comap (.pull fun _ => i)

def tens (X : L.Sub ι) (Y : L.Sub κ) : L.Sub (ι × κ) := X.left κ ⊓ Y.right ι

@[simp] theorem mem_prod {Y : L.Sub κ} {x} : x ∈ X.prod Y ↔ (fun i => x (.inl i)) ∈ X ∧ (fun k => x (.inr k)) ∈ Y := sorry

theorem map_le_iff {f : Mat ι κ} {Y : L.Sub κ} : X.map f ≤ Y ↔ X ≤ Y.comap f := sorry

@[simp] theorem map_bot (f : Mat ι κ) : (⊥ : L.Sub ι).map f = ⊥ := sorry

@[simp] theorem map_one (X : L.Sub ι) : X.map 1 = X := sorry

@[simp] theorem comap_one (X : L.Sub ι) : X.comap 1 = X := sorry

theorem map_map (f : Mat ι κ) (g : Mat κ μ) (X : L.Sub ι) : (X.map f).map g = X.map (g.comp f) := sorry

theorem sup_eq_map (X Y : L.Sub ι) : X ⊔ Y = (X.prod Y).map (.fst + .snd) := sorry

end Lin.Sub

end GaussianFoundations

end
end

section
new_file
set_option maxSynthPendingDepth 1

noncomputable section

namespace GaussianFoundations

class RankLattice (α : Type*) [Lattice α] [OrderBot α] where
  rk : α → ℝ
  rk_bot : rk ⊥ = 0
  rk_sup_add_inf (a b : α) : rk (a ⊔ b) + rk (a ⊓ b) = rk a + rk b
  rk_strictMono : StrictMono rk

export RankLattice (rk rk_bot rk_sup_add_inf rk_strictMono)

attribute [simp] rk_bot

variable {α : Type*} [Lattice α] [OrderBot α] [RankLattice α] {a b c d : α}

@[gcongr] theorem rk_mono (h : a ≤ b) : rk a ≤ rk b := sorry

@[simp] theorem rk_nonneg (a : α) : 0 ≤ rk a := sorry

@[simp] theorem rk_eq_zero : rk a = 0 ↔ a = ⊥ := sorry

def exc (a b : α) : ℝ := rk (a ⊔ b) - rk b

@[simp] theorem exc_nonneg (a b : α) : 0 ≤ exc a b := sorry

@[simp] theorem excess_self₃ (a : α) : exc a a = 0 := sorry

@[simp] theorem excess_eq_zero₂ : exc a b = 0 ↔ a ≤ b := sorry

theorem excess_triangle₄ (a b c : α) : exc a c ≤ exc a b + exc b c := sorry

instance (priority := 50) RankLattice.metric : MetricSpace α where
  dist a b := exc a b + exc b a
  dist_self := by simp
  dist_comm _ _ := add_comm ..
  dist_triangle a b c := by linarith [excess_triangle₄ a b c, excess_triangle₄ c b a]
  eq_of_dist_eq_zero {a b} h := by
    rw [add_eq_zero_iff_of_nonneg (by simp) (by simp), excess_eq_zero₂, excess_eq_zero₂] at h; exact h.1.antisymm h.2

instance (priority := 50) instTopologicalLattice_gaussianModel : TopologicalLattice α := sorry

@[fun_prop] theorem continuous_excess₃ {T : Type*} [TopologicalSpace T] {f g : T → α} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun t => exc (f t) (g t) := sorry

instance (priority := 50) instOrderClosedTopology_gaussianModel : OrderClosedTopology α := sorry

end GaussianFoundations

end
end

section
new_file
set_option maxSynthPendingDepth 1

noncomputable section

namespace GaussianFoundations

open Lin.Sub

class Ranked (L : Lin) where
  rank {ι : Type} : L.Sub ι → ℝ
  rank_top : rank (⊤ : L.Sub Unit) = 1
  rank_exact {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub ι) : rank (X ⊓ ker f) + rank (X.map f) = rank X
  rank_strictMono {ι : Type} [Finite ι] : StrictMono (rank (ι := ι))

variable {L : Lin} [Ranked L] {ι κ α : Type} [Finite ι] [Finite κ]

namespace Ranked

theorem rank_bot : rank (⊥ : L.Sub ι) = 0 := sorry

theorem rank_map {f : Mat ι κ} {X : L.Sub ι} {Y : L.Sub κ} (h : ∀ x ∈ X, f.app x = 0 → x = 0) (e : X.map f = Y) :
    rank Y = rank X := sorry

theorem rank_prod (X : L.Sub ι) (Y : L.Sub κ) : rank (X.prod Y) = rank X + rank Y := sorry

instance instRankLatticeSub : RankLattice (L.Sub ι) where
  rk := rank
  rk_bot := rank_bot
  rk_strictMono := rank_strictMono
  rk_sup_add_inf X Y := by
    rw [← rank_prod X Y, ← rank_exact (.fst + .snd) (X.prod Y), ← Lin.Sub.sup_eq_map, add_comm]; congr 1
    refine (rank_map (f := .pair 1 (-1)) (fun x _ h => by simpa [funext_iff] using h) (le_antisymm ?_ fun x h => ?_)).symm
    · rw [map_le_iff]; intro x h; simpa [funext_iff] using ⟨h.1, neg_mem (s := Y) h.2⟩
    · have e i : x (.inl i) = -x (.inr i) := by simp_all [funext_iff, eq_neg_iff_add_eq_zero]
      refine ⟨fun k => x (.inl k), ⟨(mem_prod.1 h.1).1, ?_⟩, by simp [funext_iff, e]⟩
      simp only [e]; exact neg_mem (s := Y) (mem_prod.1 h.1).2

end Ranked

@[fun_prop] theorem Lin.Sub.continuous_map (f : Mat ι κ) : Continuous (map (L := L) f) := sorry

@[fun_prop] theorem Lin.Sub.continuous_comap (f : Mat ι κ) : Continuous (comap (L := L) f) := sorry

class Complete (L : Lin) [Ranked L] : Prop where
  complete {ι : Type} [Finite ι] : CompleteSpace (L.Sub ι)

attribute [instance] Complete.complete

end GaussianFoundations

end
end

section
new_file
set_option maxSynthPendingDepth 1

noncomputable section

namespace GaussianFoundations

open Lin.Sub
variable {L L' L'' : Lin} {ι κ α : Type} [Finite ι] [Finite κ] [Finite α]

structure Class (L : Lin) where
  Mem : ∀ {ι : Type} [Finite ι], L.Sub ι → Prop
  top {ι : Type} [Finite ι] : Mem (⊤ : L.Sub ι)
  inf {ι : Type} [Finite ι] {X Y : L.Sub ι} : Mem X → Mem Y → Mem (X ⊓ Y)
  map {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {X : L.Sub ι} : Mem X → Mem (X.map f)
  comap {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {X : L.Sub κ} : Mem X → Mem (X.comap f)

instance instCoeFunClassForallForallFiniteForallSubProp : CoeFun (Class L) fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → Prop := ⟨@Class.Mem _⟩

namespace Class

variable (P : Class L) {X Y : L.Sub ι}

theorem bot : P (⊥ : L.Sub ι) := sorry

attribute [simp] top bot

theorem prod {Y : L.Sub κ} (h : P X) (h' : P Y) : P (X.prod Y) := sorry

theorem sup (h : P X) (h' : P Y) : P (X ⊔ Y) := sorry

instance instPreorder : Preorder (Class L) where
  le P Q := ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, P X → Q X
  le_refl _ _ _ _ h := h
  le_trans _ _ _ h h' _ _ _ x := h' (h x)

def Closed [Ranked L] : Prop := ∀ (ι : Type) [Finite ι], IsClosed {X : L.Sub ι | P X}

end Class

macro "in_class" : tactic => `(tactic| repeat' with_reducible first
  | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap
  | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens
  | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro)
  | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))

structure Lax (L L' : Lin) where
  toFun : ∀ {ι : Type} [Finite ι], L.Sub ι → L'.Sub ι
  map_top {ι : Type} [Finite ι] : toFun (⊤ : L.Sub ι) = ⊤
  map_bot {ι : Type} [Finite ι] : toFun (⊥ : L.Sub ι) = ⊥
  le_comap {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {X : L.Sub ι} {Y : L.Sub κ} : X ≤ Y.comap f → toFun X ≤ (toFun Y).comap f

instance instCoeFunLaxForallForallFiniteForallSub : CoeFun (Lax L L') fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → L'.Sub ι := ⟨@Lax.toFun _ _⟩

namespace Lax

variable (φ : Lax L L') (X Y : L.Sub ι)

attribute [simp] map_top map_bot

@[gcongr] theorem mono {X Y : L.Sub ι} (h : X ≤ Y) : φ X ≤ φ Y := sorry

@[simp] theorem map_right : φ (X.right κ) = (φ X).right κ := sorry

@[simp] theorem map_left : φ (X.left κ) = (φ X).left κ := sorry

end Lax

structure Hom (L L' : Lin) extends Lax L L' where
  map_map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub ι) : toFun (X.map f) = (toFun X).map f
  map_comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub κ) : toFun (X.comap f) = (toFun X).comap f

instance instCoeFunHomForallForallFiniteForallSub : CoeFun (Hom L L') fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → L'.Sub ι := ⟨fun φ => @Lax.toFun _ _ φ.toLax⟩

namespace Hom

variable (φ : Hom L L') (X Y : L.Sub ι)

attribute [simp] map_map map_comap

@[simp] theorem map_inf : φ (X ⊓ Y) = φ X ⊓ φ Y := sorry

def id (L : Lin) : Hom L L := ⟨⟨fun X => X, rfl, rfl, fun h => h⟩, fun _ _ => rfl, fun _ _ => rfl⟩

end Hom

variable [Ranked L] [Ranked L'] [Ranked L'']

structure Spec (L L' : Lin) [Ranked L] [Ranked L'] extends Lax L L' where
  rk_eq {ι : Type} [Finite ι] (X : L.Sub ι) : rk (toFun X) = rk X

instance instCoeFunSpecForallForallFiniteForallSub : CoeFun (Spec L L') fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → L'.Sub ι := ⟨fun φ => @Lax.toFun _ _ φ.toLax⟩

attribute [simp] Spec.rk_eq

structure Emb (L L' : Lin) [Ranked L] [Ranked L'] extends Hom L L' where
  rk_eq {ι : Type} [Finite ι] (X : L.Sub ι) : rk (toFun X) = rk X

instance instCoeFunEmbForallForallFiniteForallSub : CoeFun (Emb L L') fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → L'.Sub ι := ⟨fun φ => @Lax.toFun _ _ φ.toLax⟩

namespace Emb

variable (φ : Emb L L') (X Y : L.Sub ι)

attribute [simp] rk_eq

@[simp] theorem excess_hom_eq : exc (φ X) (φ Y) = exc X Y := sorry

theorem isometry : Isometry fun X : L.Sub ι => φ X := sorry

@[simp] theorem le_iff {X Y : L.Sub ι} : φ X ≤ φ Y ↔ X ≤ Y := sorry

@[simp] theorem eq_iff {X Y : L.Sub ι} : φ X = φ Y ↔ X = Y := sorry

end Emb

end GaussianFoundations

end
end

section
new_file
set_option maxSynthPendingDepth 1

noncomputable section

namespace GaussianFoundations

open Lin.Sub
variable {L : Lin} {ι κ : Type} [Finite ι] [Finite κ]

def Site : Type := ℝ

instance instDecidableEqSite : DecidableEq Site := Classical.decEq _

class Sited (L : Lin) extends Ranked L where
  perm : Equiv.Perm Site → Emb L L
  perm_one {ι : Type} [Finite ι] (X : L.Sub ι) : perm 1 X = X
  perm_mul {ι : Type} [Finite ι] (g h) (X : L.Sub ι) : perm (g * h) X = perm g (perm h X)
  exists_fixed {ι : Type} [Finite ι] (X : L.Sub ι) : ∃ S : Set Site, S.Countable ∧ ∀ g : Equiv.Perm Site, (∀ s ∈ S, g s = s) → perm g X = X

export Sited (perm perm_one perm_mul)

attribute [simp] perm_one

def On [Sited L] (S : Set Site) : Class L where
  Mem X := ∃ T ⊆ S, T.Countable ∧ ∀ g : Equiv.Perm Site, (∀ s ∈ T, g s = s) → perm g X = X
  top := ⟨∅, by simp⟩
  inf := fun ⟨T, h, c, e⟩ ⟨T', h', c', e'⟩ => ⟨T ∪ T', Set.union_subset h h', c.union c', fun g hg => by
    rw [Hom.map_inf, e g fun s h => hg s (.inl h), e' g fun s h => hg s (.inr h)]⟩
  map := fun ⟨T, h, c, e⟩ => ⟨T, h, c, fun g hg => by rw [Hom.map_map, e g hg]⟩
  comap := fun ⟨T, h, c, e⟩ => ⟨T, h, c, fun g hg => by rw [Hom.map_comap, e g hg]⟩

class Tensor (L : Lin) extends Sited L where
  rk_tens {ι κ : Type} [Finite ι] [Finite κ] {S : Set Site} {X : L.Sub ι} {Y : L.Sub κ} : On S X → On Sᶜ Y → rk (X.tens Y) = rk X * rk Y

structure Divisors where
  P : Type
  group : Submodule ℝ (P → ℝ)
  sup_mem {D E : P → ℝ} : D ∈ group → E ∈ group → D ⊔ E ∈ group
  degree : group →ₗ[ℝ] ℝ
  degree_nonneg (D : group) : 0 ≤ D → 0 ≤ degree D

instance instLatticeSubtypeForallPRealMemSubmoduleGroup (𝒟 : Divisors) : Lattice 𝒟.group :=
  Subtype.lattice (fun _ _ => 𝒟.sup_mem) fun D E h h' => by simpa [neg_sup] using neg_mem (𝒟.sup_mem (neg_mem h) (neg_mem h'))

def Mat.Integral {T : Type} [LE T] (f : Mat ι κ) (D : ι → T) (E : κ → T) : Prop :=
  ∀ k (x : ι → ℤ), (∀ i, D i ≤ E k → x i = 0) → f.app x k = 0

class Degrees (L : Lin) [Ranked L] where
  divisors : Divisors
  Bdl : Class L
  ht {ι : Type} [Finite ι] : L.Sub ι → ℝ
  vol {ι : Type} [Finite ι] (D : ι → divisors.group) (X : L.Sub ι) : ℝ
  dense {ι : Type} [Finite ι] : Dense {X : L.Sub ι | Bdl X}
  closed {ι : Type} [Finite ι] (c : ℝ) : IsClosed {X : L.Sub ι | Bdl X ∧ ht X ≤ c}
  ht_nonneg {ι : Type} [Finite ι] {X : L.Sub ι} : Bdl X → 0 ≤ ht X
  ht_top {ι : Type} [Finite ι] : ht (⊤ : L.Sub ι) = 0
  ht_prod {ι κ : Type} [Finite ι] [Finite κ] {X : L.Sub ι} {Y : L.Sub κ} : Bdl X → Bdl Y → ht (X.prod Y) = ht X + ht Y
  continuous_vol {ι : Type} [Finite ι] (D : ι → divisors.group) : Continuous (vol D)
  vol_zero {ι : Type} [Finite ι] (X : L.Sub ι) : vol (fun _ => 0) X = 0
  vol_bot {ι : Type} [Finite ι] (D : ι → divisors.group) : vol D (⊥ : L.Sub ι) = 0
  vol_add {ι : Type} [Finite ι] (D E) (X : L.Sub ι) : vol (fun i => D i + E) X = vol D X + rk X * divisors.degree E
  vol_prod {ι κ : Type} [Finite ι] [Finite κ] (D E) (X : L.Sub ι) (Y : L.Sub κ) : vol (Sum.elim D E) (X.prod Y) = vol D X + vol E Y
  vol_diagonal (D E : divisors.group) :
    vol (Sum.elim (fun _ => D) fun _ => E) (ker (.fst - .snd) : L.Sub (Unit ⊕ Unit)) = divisors.degree (D ⊓ E)
  exact {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {D E} {X : L.Sub ι} : f.Integral D E → Bdl X →
    vol D X - ht X ≤ (vol D (X ⊓ ker f) - ht (X ⊓ ker f)) + (vol E (X.map f) - ht (X.map f))

export Degrees (Bdl ht vol)

section

variable [Ranked L] [Degrees L]

abbrev Lin.Div (L : Lin) [Ranked L] [Degrees L] : Type := (Degrees.divisors L).group

def ddeg : L.Div →ₗ[ℝ] ℝ := (Degrees.divisors L).degree

def deg (D : ι → L.Div) (X : L.Sub ι) : ℝ := vol D X - ht X

def SlopesLe (D : ι → L.Div) (Y' Y : L.Sub ι) (a : ℝ) : Prop :=
  ∀ X, Bdl X → Y' ≤ X → X ≤ Y → deg D X - deg D Y' ≤ a * (rk X - rk Y')

def lenAt (V : L.Div) (f : Mat ι κ) (X : L.Sub ι) : ℝ := -vol (Sum.elim (fun _ => 0) fun _ => -V) (X.map (.pair (1 : Mat ι ι) f))

def distAt (V : L.Div) (X Y : L.Sub ι) : ℝ := 2 * lenAt V (.fst + .snd) (X.prod Y) / ddeg V - rk X - rk Y

end

structure IsPacking (Φ : L.Sub (ι ⊕ Unit)) : Prop where
  source : ∃ Q : L.Sub Unit, Φ.map .fst = Q.pow ι
  target : Φ.map .snd = ⊤
  functional : Φ ⊓ ker .fst = ⊥
  injective : Φ ⊓ ker .snd = ⊥

class Invariant (L : Lin) [Sited L] [Degrees L] : Prop where
  bdl_perm {ι : Type} [Finite ι] (g) {X : L.Sub ι} : Bdl X → Bdl (perm g X)
  ht_perm {ι : Type} [Finite ι] (g) {X : L.Sub ι} : Bdl X → ht (perm g X) = ht X
  vol_perm {ι : Type} [Finite ι] (g D) (X : L.Sub ι) : vol D (perm g X) = vol D X

class World (L : Lin) extends Tensor L, Complete L, Degrees L, Invariant L where
  exists_packing (ι : Type) [Finite ι] [Nonempty ι] : ∃ Φ : L.Sub (ι ⊕ Unit), IsPacking Φ ∧ Bdl Φ ∧ ht Φ = 0
  deg_tens {ι κ : Type} [Finite ι] [Finite κ] (D : ι → L.Div) (E : κ → L.Div) {S : Set Site} {X : L.Sub ι} {Y : L.Sub κ} :
    On S X → On Sᶜ Y → Bdl X → Bdl Y → deg (fun p => D p.1 + E p.2) (X.tens Y) = rk Y * deg D X + rk X * deg E Y
  slopes_tens {ι κ : Type} [Finite ι] [Finite κ] (D : ι → L.Div) (E : κ → L.Div) {S : Set Site} {X' X : L.Sub ι} {Y' Y : L.Sub κ} :
    On S X' → On S X → On Sᶜ Y' → On Sᶜ Y → Bdl X' → Bdl X → Bdl Y' → Bdl Y → X' ≤ X → Y' ≤ Y →
      let F (p : ι × κ) := D p.1 + E p.2
      deg F (X'.tens Y ⊔ X.tens Y') = deg F (X'.tens Y) + deg F (X.tens Y') - deg F (X'.tens Y') ∧
        ∀ a b, SlopesLe D X' X a → SlopesLe E Y' Y b → SlopesLe F (X'.tens Y ⊔ X.tens Y') (X.tens Y) (a + b)

end GaussianFoundations

end
end

section
new_file
set_option maxSynthPendingDepth 1
attribute [-instance] instCommRingAdicCompletion instSemiringAdicCompletion instFieldAdicCompletion instCommSemiringAdicCompletion instValuedAdicCompletionWithZeroMultiplicativeInt
attribute [-instance] GeneralLinearForms.RamanujanBridge.ofRing
attribute [-instance] GeneralLinearForms.CompletedLFunctionComparison.Grp.toInv GeneralLinearForms.CompletedLFunctionComparison.Grp.toMul GeneralLinearForms.CompletedLFunctionComparison.Grp.toOne
attribute [-instance] GeneralLinearForms.CompletedLFunctionComparison.ofGroup

noncomputable section

namespace GaussianFoundations

open Filter Topology

structure Flow : Type 1 where
  carrier : Type
  [group : Group carrier]
  [metric : MetricSpace carrier]
  [proper : ProperSpace carrier]
  [left : IsIsometricSMul carrier carrier]
  [right : IsIsometricSMul carrierᵐᵒᵖ carrier]
  pos : carrier → ℝ
  pos_mul : ∀ z z', pos (z * z') = pos z + pos z'
  abs_pos_sub_le : ∀ z z', |pos z - pos z'| ≤ dist z z'
  isCompact_ker : IsCompact {z | pos z = 0}
  real : ℝ → carrier
  real_add : ∀ s t, real (s + t) = real s * real t
  pos_real : ∀ t, pos (real t) = t
  real_comm : ∀ t z, real t * z = z * real t
  dist_real : ∀ s t, dist (real s) (real t) = |s - t|

namespace Flow

instance instCoeSortType : CoeSort Flow Type := ⟨carrier⟩

attribute [coe] carrier

attribute [instance] group metric proper left right

attribute [simp] pos_mul pos_real dist_real

variable (Z : Flow)

instance instIsTopologicalGroupCarrier : IsTopologicalGroup Z := sorry

def posHom : Z →* Multiplicative ℝ := .mk' (fun z => .ofAdd (Z.pos z)) Z.pos_mul

@[fun_prop] theorem continuous_pos : Continuous Z.pos := sorry

def exp (z : Z) : ℝ := Real.exp (Z.pos z)

@[simp] theorem exp_real (t : ℝ) : Z.exp (Z.real t) = Real.exp t := sorry

def ker : Subgroup Z := Z.posHom.ker

def phase : Z →* Z := .mk' (fun z => Z.real (-Z.pos z) * z) fun z z' => by
  rw [pos_mul, neg_add, real_add, mul_assoc, mul_assoc, ← mul_assoc z, ← Z.real_comm _ z, mul_assoc]

@[simp] theorem pos_phase (z : Z) : Z.pos (Z.phase z) = 0 := sorry

def Lie : Prop := ∃ V ∈ 𝓝 (1 : Z), ∀ S : Subgroup Z, (S : Set Z) ⊆ V → S = ⊥

end Flow

end GaussianFoundations

end
end

section
new_file
set_option maxSynthPendingDepth 1

noncomputable section

namespace GaussianFoundations.Flow

open Filter Topology MeasureTheory Measure Set
open scoped Pointwise
variable (Z : Flow)

theorem isCompact_setOf_pos_mem_Icc (a b : ℝ) : IsCompact {z | a ≤ Z.pos z ∧ Z.pos z ≤ b} := sorry

def unitSlab : TopologicalSpace.PositiveCompacts Z :=
  ⟨⟨Z.pos ⁻¹' Icc 0 1, Z.isCompact_setOf_pos_mem_Icc 0 1⟩, Z.real (1 / 2),
    interior_maximal (preimage_mono Ioo_subset_Icc_self) (isOpen_Ioo.preimage Z.continuous_pos) (by norm_num)⟩

instance instMeasurableSpaceCarrier : MeasurableSpace Z := borel Z

instance instBorelSpaceCarrier : BorelSpace Z := sorry

instance instMeasureSpaceCarrier : MeasureSpace Z := ⟨haarMeasure Z.unitSlab⟩

theorem measurePreserving_pos : MeasurePreserving Z.pos := sorry

end GaussianFoundations.Flow

end
end

section
new_file
set_option maxSynthPendingDepth 1
attribute [-instance] instCommRingAdicCompletion instSemiringAdicCompletion instFieldAdicCompletion instCommSemiringAdicCompletion instValuedAdicCompletionWithZeroMultiplicativeInt
attribute [-instance] GeneralLinearForms.RamanujanBridge.ofRing
attribute [-instance] GeneralLinearForms.CompletedLFunctionComparison.Grp.toInv GeneralLinearForms.CompletedLFunctionComparison.Grp.toMul GeneralLinearForms.CompletedLFunctionComparison.Grp.toOne
attribute [-instance] GeneralLinearForms.CompletedLFunctionComparison.ofGroup

noncomputable section

namespace GaussianFoundations

open Filter Topology
variable {Z : Flow}

structure Primes (Z : Flow) where
  P : Type
  cls : P → Z
  pos_pos (p) : 0 < Z.pos (cls p)
  tendsto_pos : Tendsto (fun p => Z.pos (cls p)) cofinite atTop
  equidistributed (f : Z → ℝ) : Continuous f → HasCompactSupport f →
    Tendsto (fun z => ∑' p, Z.pos (cls p) / Z.exp (cls p) * f (cls p * z⁻¹)) (comap Z.pos atTop) (𝓝 (∫ z, f z))

structure PrimeDivisors (L : Lin) [Ranked L] [Degrees L] (P : Type) where
  div : P → L.Div
  div_nonneg (p) : 0 ≤ div p
  divisorDegree_div (p) : ddeg (div p) = 1
  div_inf {p q} : p ≠ q → div p ⊓ div q = 0

structure Code (L : Lin) [World L] (π : Primes Z) extends PrimeDivisors L π.P where
  A : Z → L.Sub Unit
  bdl (z) : Bdl (A z)
  uniformContinuous : UniformContinuous A
  ht_le : ∃ C, ∀ z, ht (A z) ≤ C * Z.exp z
  congruent : ∀ ε > 0, ∃ h > 0, ∀ᶠ p in cofinite, ∀ z,
    distAt ((h * Z.exp z * Z.pos (π.cls p)) • div p) (A (z * π.cls p)) (A z) ≤ ε
  exists_ne : ∃ z z', A z ≠ A z'

end GaussianFoundations

end
end

section
new_file
set_option maxSynthPendingDepth 1
attribute [-instance] instCommRingAdicCompletion instSemiringAdicCompletion instFieldAdicCompletion instCommSemiringAdicCompletion instValuedAdicCompletionWithZeroMultiplicativeInt
attribute [-instance] GeneralLinearForms.RamanujanBridge.Ops.toZero
attribute [-instance] GeneralLinearForms.RamanujanBridge.ofRing
attribute [-instance] GeneralLinearForms.CompletedLFunctionComparison.ofGroup

noncomputable section

namespace GaussianFoundations.Mat

variable {ι ι' κ κ' μ α : Type} {M : Type} [AddCommGroup M]

instance instSMulNat : SMul ℕ (Mat ι κ) := ⟨fun n f => ⟨n • f.row⟩⟩

instance instSMulInt : SMul ℤ (Mat ι κ) := ⟨fun n f => ⟨n • f.row⟩⟩

@[simp] theorem nsmul_app (n : ℕ) (f : Mat ι κ) (x : ι → M) : (n • f).app x = n • f.app x := sorry

@[simp] theorem zsmul_app (n : ℤ) (f : Mat ι κ) (x : ι → M) : (n • f).app x = n • f.app x := sorry

def prod (f : Mat ι ι') (g : Mat κ κ') : Mat (ι ⊕ κ) (ι' ⊕ κ') := pair (f.comp fst) (g.comp snd)

def tuple (f : α → Mat ι κ) : Mat ι (α × κ) := ⟨fun p => (f p.1).row p.2⟩

def pi (f : α → Mat ι κ) : Mat (α × ι) (α × κ) := tuple fun a => (f a).comp (pull (a, ·))

def left (κ : Type) (f : Mat ι ι') : Mat (ι × κ) (ι' × κ) := ⟨fun p => (f.comp (pull (·, p.2))).row p.1⟩

def right (ι : Type) (g : Mat κ κ') : Mat (ι × κ) (ι × κ') := pi fun _ => g

end GaussianFoundations.Mat

end
end

section
new_file
set_option maxSynthPendingDepth 1

noncomputable section

namespace GaussianFoundations

open Lin.Sub
variable {L : Lin} {ι κ : Type} [Finite ι] [Finite κ]

namespace Sheaf

def box (Q : ι → L.Sub Unit) : L.Sub ι := inter fun i => (Q i).comap (.pull fun _ => i)

class Core (L : Lin) [World L] where
  lin : Lin
  sat : Hom lin L
  sheaf {ι : Type} [Finite ι] : L.Sub ι → lin.Sub ι
  height {ι : Type} [Finite ι] : lin.Sub ι → ℝ
  ideal : L.Div → lin.Sub Unit
  isBundle_sat {ι : Type} [Finite ι] (F : lin.Sub ι) : Bdl (sat F)
  sat_sheaf {ι : Type} [Finite ι] {X : L.Sub ι} : Bdl X → sat (sheaf X) = X
  le_sheaf {ι : Type} [Finite ι] {F : lin.Sub ι} {X : L.Sub ι} : Bdl X → sat F ≤ X → F ≤ sheaf X
  sheaf_of_not_isBundle {ι : Type} [Finite ι] {X : L.Sub ι} : ¬Bdl X → sheaf X = ⊥
  height_exact {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (F : lin.Sub ι) : height (F ⊓ ker f) + height (F.map f) = height F
  height_lt {ι : Type} [Finite ι] {F G : lin.Sub ι} : F < G → sat G ≤ sat F → height G < height F
  sat_ideal (V) : sat (ideal V) = ⊤
  ideal_zero : ideal 0 = ⊤
  ideal_sup (V V') : ideal (V ⊔ V') = ideal V ⊓ ideal V'
  height_sheaf_inf_box {ι : Type} [Finite ι] {V : ι → L.Div} {X : L.Sub ι} :
    (∀ i, 0 ≤ V i) → Bdl X → height (sheaf X ⊓ box fun i => ideal (V i)) = -deg (fun i => -V i) X
  exists_image {ι : Type} [Finite ι] (F : lin.Sub ι) : ∃ (κ : Type) (_ : Finite κ) (V : κ → L.Div) (X : L.Sub κ) (f : Mat κ ι),
    (∀ k, 0 ≤ V k) ∧ Bdl X ∧ (sheaf X ⊓ box fun k => ideal (V k)).map f = F

export Core (sat sheaf height ideal isBundle_sat sat_sheaf le_sheaf sheaf_of_not_isBundle height_exact height_lt sat_ideal ideal_zero ideal_sup)

attribute [simp] isBundle_sat sat_sheaf sat_ideal ideal_zero

variable [World L]

abbrev _root_.GaussianFoundations.Lin.Sheaf (L : Lin) [World L] [Core L] (ι : Type) := (Core.lin L).Sub ι

def len [Core L] (F G : L.Sheaf ι) : ℝ := height G - height (F ⊔ G)

class Moves (L : Lin) [World L] extends Core L where
  move : Equiv.Perm Site → Hom (Core.lin L) (Core.lin L)
  move_sheaf {ι : Type} [Finite ι] (g) (X : L.Sub ι) : move g (sheaf X) = sheaf (perm g X)
  move_ideal (g) (V : L.Div) : move g (ideal V) = ideal V

export Moves (move move_sheaf move_ideal)

attribute [simp] move_sheaf move_ideal

def Lies [Moves L] (S : Set Site) : Class (Core.lin L) where
  Mem F := ∃ T ⊆ S, T.Countable ∧ ∀ g : Equiv.Perm Site, (∀ s ∈ T, g s = s) → move g F = F
  top := ⟨∅, by simp⟩
  inf := fun ⟨T, h, c, e⟩ ⟨T', h', c', e'⟩ => ⟨T ∪ T', Set.union_subset h h', c.union c', fun g hg => by
    rw [Hom.map_inf, e g fun s h => hg s (.inl h), e' g fun s h => hg s (.inr h)]⟩
  map := fun ⟨T, h, c, e⟩ => ⟨T, h, c, fun g hg => by rw [Hom.map_map, e g hg]⟩
  comap := fun ⟨T, h, c, e⟩ => ⟨T, h, c, fun g hg => by rw [Hom.map_comap, e g hg]⟩

def Apart [Moves L] (F : L.Sheaf ι) (G : L.Sheaf κ) : Prop := ∃ S, Lies S F ∧ Lies Sᶜ G

end Sheaf

open Sheaf

class Sheaves (L : Lin) [World L] extends Moves L where
  product {ι κ : Type} [Finite ι] [Finite κ] : L.Sheaf ι → L.Sheaf κ → L.Sheaf (ι × κ)
  product_of_not_apart {ι κ : Type} [Finite ι] [Finite κ] {F : L.Sheaf ι} {G : L.Sheaf κ} : ¬Apart F G → product F G = ⊥
  product_comm {ι κ : Type} [Finite ι] [Finite κ] (F : L.Sheaf ι) (G : L.Sheaf κ) :
    product F G = (product G F).reindex (Equiv.prodComm κ ι)
  product_assoc {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] (F : L.Sheaf ι) (G : L.Sheaf κ) (H : L.Sheaf μ) :
    product F (product G H) = (product (product F G) H).reindex (Equiv.prodAssoc ι κ μ)
  move_product {ι κ : Type} [Finite ι] [Finite κ] (g) (F : L.Sheaf ι) (G : L.Sheaf κ) :
    move g (product F G) = product (move g F) (move g G)
  sat_product {ι κ : Type} [Finite ι] [Finite κ] {F : L.Sheaf ι} {G : L.Sheaf κ} : Apart F G → sat (product F G) = (sat F).tens (sat G)
  height_product {ι κ : Type} [Finite ι] [Finite κ] {F : L.Sheaf ι} {G : L.Sheaf κ} :
    Apart F G → height (product F G) = rk (sat G) * height F + rk (sat F) * height G
  product_mono_left {ι κ : Type} [Finite ι] [Finite κ] {F F' : L.Sheaf ι} {G : L.Sheaf κ} : Apart F' G → F ≤ F' → product F G ≤ product F' G
  map_product {ι ι' κ : Type} [Finite ι] [Finite ι'] [Finite κ] (f : Mat ι ι') {F : L.Sheaf ι} {G : L.Sheaf κ} :
    Apart F G → product (F.map f) G = (product F G).map (f.left κ)
  sheaf_product {ι κ : Type} [Finite ι] [Finite κ] {X : L.Sub ι} {G : L.Sheaf κ} : Apart (sheaf X) G → product (sheaf X) G = (sheaf X).tens G
  ideal_product {V V' : L.Div} : 0 ≤ V → 0 ≤ V' → product (ideal V) (ideal V') = (ideal (V + V')).pow (Unit × Unit)

namespace Sheaf

export Sheaves (product product_of_not_apart product_comm product_assoc move_product sat_product height_product product_mono_left
  map_product sheaf_product ideal_product)

attribute [simp] move_product

scoped infixl:70 " ⊠ " => Sheaves.product

variable [World L] [Sheaves L]

def times (I : L.Sheaf Unit) (F : L.Sheaf ι) : L.Sheaf ι := (I ⊠ F).reindex (Equiv.punitProd ι)

instance instSMulSheafUnit : SMul (L.Sheaf Unit) (L.Sheaf ι) := ⟨times⟩

instance instMulSheafUnit : Mul (L.Sheaf Unit) := ⟨times⟩

end Sheaf

end GaussianFoundations

end
end

section
new_file
set_option maxSynthPendingDepth 1

namespace GaussianFoundations

open Finset
variable {α β σ : Type*} [Lattice α] [BoundedOrder α] [Lattice β] [BoundedOrder β] {X Y : ℕ → α} {j r : ℕ} {a : α}

def sorted (X : ℕ → α) : ℕ → ℕ → α
  | _, 0 => ⊤
  | 0, _ + 1 => ⊥
  | j + 1, r + 1 => sorted X j (r + 1) ⊔ sorted X j r ⊓ X j

end GaussianFoundations

end

section
new_file
set_option maxSynthPendingDepth 1

noncomputable section

namespace GaussianFoundations

open Finset Filter Topology Real

def binTail (p : ℝ) : (m k : ℕ) → ℝ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, k + 1 => (1 - p) * binTail p m (k + 1) + p * binTail p m k

end GaussianFoundations

end
end

section
new_file
set_option maxSynthPendingDepth 1

noncomputable section

namespace GaussianFoundations

open Lin.Sub Sheaf MeasureTheory Set
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] {ι : Type} [Finite ι]

namespace Places

def sheafCorank (F : L.Sheaf ι) : ℝ := Nat.card ι - rk (sat F)

def words (I : ℕ → L.Sheaf Unit) : ℕ → ℕ → L.Sheaf Unit
  | _, 0 => ⊤
  | 0, _ + 1 => ⊥
  | m + 1, k + 1 => words I m (k + 1) ⊔ words I m k * I m

def wordOrder {m : ℕ} (k : ℕ) (e : Fin m → ℝ≥0∞) : ℝ≥0∞ := (Finset.univ.powersetCard k).inf fun t => ∑ i ∈ t, e i

def Separate (I : ℕ → L.Sheaf Unit) (m : ℕ) : Prop :=
  ∃ S : ℕ → Set Site, (∀ i < m, Lies (S i) (I i)) ∧ ∀ j < m, ∀ i < j, Disjoint (S i) (S j)

class Orders (L : Lin) [World L] [Sheaves L] where
  Place : Type
  [topology : TopologicalSpace Place]
  [measure : MeasureSpace Place]
  [opensMeasurable : OpensMeasurableSpace Place]
  [openPos : (volume : Measure Place).IsOpenPosMeasure]
  semifinite {s : Set Place} : MeasurableSet s → volume s ≠ 0 → ∃ t ⊆ s, MeasurableSet t ∧ volume t ≠ 0 ∧ volume t ≠ ∞
  exists_continuous {f : Place → ℝ≥0∞} : Measurable f → ∃ g, Continuous g ∧ ∀ᵐ v, f v = g v
  law {ι : Type} [Finite ι] (F : L.Sheaf ι) (v : Place) : Measure ℝ≥0∞
  law_univ {ι : Type} [Finite ι] (F : L.Sheaf ι) (v) : law F v univ = Nat.card ι

export Orders (law law_univ semifinite)

attribute [simp] law_univ

abbrev _root_.GaussianFoundations.Lin.Place (L : Lin) [World L] [Sheaves L] [Orders L] : Type := Orders.Place L

section

variable [Orders L]

instance instMeasureSpacePlace : MeasureSpace L.Place := Orders.measure

def tail (F : L.Sheaf ι) (v : L.Place) (a : ℝ) : ℝ := (law F v).real (Ioi (ENNReal.ofReal a))

def quantile (F : L.Sheaf ι) (t : ℝ) (v : L.Place) : ℝ := sInf {a | 0 ≤ a ∧ tail F v a ≤ t}

def lenTo (F : L.Sheaf ι) (v : L.Place) (a : ℝ) : ℝ := ∫ b in Ioc 0 a, (Nat.card ι - tail F v b)

def lenMod (J : L.Place → ℝ) (F : L.Sheaf ι) : ℝ := ∫ v, lenTo F v (J v)

def locLen (F : L.Sheaf ι) (v : L.Place) : ℝ := ∫ a in Ioi 0, (tail F v a - sheafCorank F)

def hid (F : L.Sheaf ι) : ℝ := height F - ∫ v, locLen F v

end

class Smith (L : Lin) [World L] [Sheaves L] extends Orders L where
  law_move {ι : Type} [Finite ι] (g) (F : L.Sheaf ι) (v : L.Place) : law (move g F) v = law F v
  continuous_law {ι : Type} [Finite ι] (F : L.Sheaf ι) {g : ℝ≥0∞ → ℝ} : Continuous g → Continuous fun v : L.Place => ∫ e, g e ∂law F v
  measurable_tail {ι : Type} [Finite ι] (F : L.Sheaf ι) : Measurable fun p : L.Place × ℝ => tail F p.1 p.2
  corank_le_tail {ι : Type} [Finite ι] (F : L.Sheaf ι) (v a) : sheafCorank F ≤ tail F v a
  tail_sheaf {ι : Type} [Finite ι] (X : L.Sub ι) (v a) : tail (sheaf X) v a = sheafCorank (sheaf X)
  tail_anti {ι : Type} [Finite ι] {F G : L.Sheaf ι} (h : F ≤ G) (v a) : tail G v a ≤ tail F v a
  tail_prod {ι κ : Type} [Finite ι] [Finite κ] (F : L.Sheaf ι) (G : L.Sheaf κ) (v a) : tail (F.prod G) v a = tail F v a + tail G v a
  tail_le_of_injective {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {F : L.Sheaf ι} {G : L.Sheaf κ}
    (h : sheaf (sat F) ⊓ G.comap f = F) (v a) : tail F v a - sheafCorank F ≤ tail G v a - sheafCorank G
  tail_le_of_surjective {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {F : L.Sheaf ι} {G : L.Sheaf κ} (h : F.map f ≤ G)
    (h' : sheaf (sat G) ≤ (sheaf (sat F)).map f ⊔ G) (v a) : tail G v a - sheafCorank G ≤ tail F v a - sheafCorank F
  tail_map_le {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X Y : L.Sub ι} (hX : Bdl X) (hY : Bdl Y) (v a) :
    tail ((sheaf X).map f) v a ≤ tail ((sheaf Y).map f) v a + exc Y X
  lenTo_map_le {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {F G : L.Sheaf ι} (h : F ≤ G) (v a) :
    lenTo (G.map f) v a - lenTo (F.map f) v a ≤ lenTo G v a - lenTo F v a
  ae_integrableOn_tail {ι : Type} [Finite ι] (F : L.Sheaf ι) : ∀ᵐ v : L.Place, IntegrableOn (fun a => tail F v a - sheafCorank F) (Ioi 0)
  integrable_locLen {ι : Type} [Finite ι] (F : L.Sheaf ι) : Integrable (locLen F)
  hiddenLength_anti {ι : Type} [Finite ι] {F G : L.Sheaf ι} : F ≤ G → sat G ≤ sat F → hid G ≤ hid F
  locLen_exact {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {F G : L.Sheaf ι} : F ≤ G → sat G ≤ sat F → ∀ᵐ v : L.Place,
    locLen F v - locLen G v = (locLen (F ⊓ ker f) v - locLen (G ⊓ ker f) v) + (locLen (F.map f) v - locLen (G.map f) v)

export Smith (law_move continuous_law measurable_tail corank_le_tail tail_sheaf tail_anti tail_prod tail_le_of_injective
  tail_le_of_surjective tail_map_le lenTo_map_le ae_integrableOn_tail integrable_locLen hiddenLength_anti locLen_exact)

attribute [simp] law_move

structure Fibre (L : Lin) [World L] [Sheaves L] where
  lin : Lin
  [tensor : Tensor lin]
  val : Spec L lin
  image : Lax (Core.lin L) lin
  val_perm {ι : Type} [Finite ι] (g) (X : L.Sub ι) : val (perm g X) = perm g (val X)
  image_move {ι : Type} [Finite ι] (g) (F : L.Sheaf ι) : image (move g F) = perm g (image F)
  image_sheaf {ι : Type} [Finite ι] {X : L.Sub ι} : Bdl X → image (sheaf X) = val X
  image_map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (F : L.Sheaf ι) : image (F.map f) = (image F).map f
  image_product {ι κ : Type} [Finite ι] [Finite κ] {F : L.Sheaf ι} {G : L.Sheaf κ} : Sheaf.Apart F G → image (F ⊠ G) = (image F).tens (image G)

end Places

open Places

class Places (L : Lin) [World L] [Sheaves L] extends Smith L where
  law_product {ι κ : Type} [Finite ι] [Finite κ] {F : L.Sheaf ι} {G : L.Sheaf κ} (h : Sheaf.Apart F G) (v : L.Place) :
    law (F ⊠ G) v = law F v ∗ law G v
  tail_left_sup_right {ι κ : Type} [Finite ι] [Finite κ] {F : L.Sheaf ι} {G : L.Sheaf κ} (h : Sheaf.Apart F G) (v a) :
    tail (F.left κ ⊔ G.right ι) v a = tail F v a * tail G v a
  tail_sup_inf {ι : Type} [Finite ι] {S} {I : L.Sheaf Unit} {F G : L.Sheaf ι} (hI : Lies S I) (hF : Lies Sᶜ F) (hG : Lies Sᶜ G)
    (h : F ≤ G) (v a) : tail (F ⊔ G ⊓ I.pow ι) v a = tail G v a + (tail F v a - tail G v a) * tail I v a
  tail_sorted {I : ℕ → L.Sheaf Unit} {m : ℕ} (h : Separate I m) {v a s} (hs : ∀ i < m, tail (I i) v a = s) (k) :
    tail (sorted I m k) v a = 1 - binTail (1 - s) m k
  law_words {I : ℕ → L.Sheaf Unit} {m : ℕ} (h : Separate I m) (k) (v : L.Place) :
    law (words I m k) v = (Measure.pi fun i : Fin m => law (I i) v).map (wordOrder k)
  hiddenLength_sup_pow {ι : Type} [Finite ι] {I : L.Sheaf Unit} {F : L.Sheaf ι} : Sheaf.Apart I F → hid (F ⊔ I.pow ι) = sheafCorank I * hid F + sheafCorank F * hid I
  hiddenLength_sorted_le {I : ℕ → L.Sheaf Unit} {m : ℕ} (h : Separate I m) {r d} (hr : ∀ i < m, rk (sat (I i)) = r) (hd : ∀ i < m, hid (I i) = d) (k) :
    hid (sorted I m k) ≤ m * (1 - binTail r (m - 1) k) * d
  hiddenLength_words {I : ℕ → L.Sheaf Unit} {m : ℕ} (h : Separate I m) (k) : hid (words I m k) = hid (sorted I m k)
  order : L.Div → L.Place → ℝ
  order_nonneg (V v) : 0 ≤ order V v
  measurable_order (V) : Measurable (order V)
  integrable_order (V) : Integrable (order V)
  integral_order {V : L.Div} : 0 ≤ V → ∫ v, order V v = ddeg V
  order_add {V V' : L.Div} : 0 ≤ V → 0 ≤ V' → ∀ᵐ v : L.Place, order (V + V') v = order V v + order V' v
  order_inf {V V' : L.Div} : 0 ≤ V → 0 ≤ V' → ∀ᵐ v : L.Place, order (V ⊓ V') v = min (order V v) (order V' v)
  order_smul {V : L.Div} {c : ℝ} : 0 ≤ V → 0 ≤ c → ∀ᵐ v : L.Place, order (c • V) v = c * order V v
  law_ideal {V : L.Div} : 0 ≤ V → ∀ᵐ v : L.Place, law (ideal V) v = .dirac (ENNReal.ofReal (order V v))
  lenMod_order {ι : Type} [Finite ι] {V : L.Div} (h : 0 ≤ V) (F : L.Sheaf ι) : lenMod (order V) F = len F ((ideal V).pow ι)
  fibre : L.Place → Fibre L
  continuous_rk_image {ι : Type} [Finite ι] (F : L.Sheaf ι) : Continuous fun v : L.Place => letI := (fibre v).tensor; rk ((fibre v).image F)
  ae_rk_image {ι : Type} [Finite ι] (F : L.Sheaf ι) : ∀ᵐ v : L.Place, letI := (fibre v).tensor; rk ((fibre v).image F) = Nat.card ι - tail F v 0
  tail_inf_comap {ι : Type} [Finite ι] (f : Mat ι Unit) {Y : L.Sub ι} {I : L.Sheaf Unit} : Bdl Y → Sheaf.Apart I (sheaf Y) → ∀ᵐ v : L.Place,
    tail (sheaf Y ⊓ I.comap f) v 0 = Nat.card ι - rk Y + ((law ((sheaf Y).map f) v).prod (law I v)).real {e | e.1 < e.2}

namespace Places

variable [Places L] {κ : Type} [Finite κ] (v : L.Place)

def Fib : Lin := (fibre v).lin

instance instTensorFib : Tensor (Fib v) := (fibre v).tensor

def val : Spec L (Fib v) := (fibre v).val

def image : Lax (Core.lin L) (Fib v) := (fibre v).image

def share (F : L.Sheaf ι) (v : L.Place) : ℝ := Nat.card ι - rk (image v F)

theorem val_perm (g) (X : L.Sub ι) : val v (perm g X) = perm g (val v X) := sorry

end Places

end GaussianFoundations

end
end

section
new_file
set_option maxSynthPendingDepth 1

noncomputable section

namespace GaussianFoundations

open Lin.Sub Filter Topology
variable {L : Lin} {ι κ μ α : Type}
variable [Finite ι] [Finite κ]
variable [Ranked L] [Degrees L] {X Y : L.Sub ι}

export Degrees (ht_nonneg ht_top ht_prod continuous_vol vol_zero vol_prod)

attribute [simp] ht_top vol_zero

attribute [fun_prop] continuous_vol

theorem ht_map_le (f : Mat ι κ) (h : Bdl X) : ht (X.map f) ≤ ht X := sorry

theorem ht_sup_add_inf (h : Bdl X) (h' : Bdl Y) : ht (X ⊔ Y) + ht (X ⊓ Y) ≤ ht X + ht Y := sorry

theorem ht_inf_le (h : Bdl X) (h' : Bdl Y) : ht (X ⊓ Y) ≤ ht X + ht Y := sorry

theorem ht_comap_le (f : Mat κ ι) (h : Bdl X) : ht (X.comap f) ≤ ht X := sorry

def Neutral : Class L where
  Mem X := Bdl X ∧ ht X = 0
  top := by simp
  inf h h' := ⟨Bdl.inf h.1 h'.1, by linarith [ht_inf_le h.1 h'.1, ht_nonneg (Bdl.inf h.1 h'.1), h.2, h'.2]⟩
  map h := ⟨Bdl.map h.1, ((ht_map_le _ h.1).trans h.2.le).antisymm (ht_nonneg (Bdl.map h.1))⟩
  comap h := ⟨Bdl.comap h.1, ((ht_comap_le _ h.1).trans h.2.le).antisymm (ht_nonneg (Bdl.comap h.1))⟩

theorem closed_neutral : (Neutral : Class L).Closed := sorry

section

variable {L : Lin} [Sited L] [Degrees L] [Invariant L] {X : L.Sub ι} (g : Equiv.Perm Site)

export Invariant (ht_perm vol_perm)

attribute [simp] vol_perm

@[simp] theorem neutral_perm : Neutral (perm g X) ↔ Neutral X := sorry

end

end GaussianFoundations

end
end

section
new_file
set_option maxSynthPendingDepth 1

noncomputable section

namespace GaussianFoundations.Sheaf

open Lin.Sub
variable {L L' : Lin} {ι κ α : Type} {β : Type*} [Finite ι] [Finite κ]
variable [World L] [Core L] {F F' G G' H : L.Sheaf ι} {X Y : L.Sub ι} {V V' : L.Div}

@[simp] theorem sheaf_top : sheaf (⊤ : L.Sub ι) = ⊤ := sorry

theorem sheaf_inf (h : Bdl X) (h' : Bdl Y) : sheaf (X ⊓ Y) = sheaf X ⊓ sheaf Y := sorry

theorem sheaf_prod {Y : L.Sub κ} (h : Bdl X) (h' : Bdl Y) : sheaf (X.prod Y) = (sheaf X).prod (sheaf Y) := sorry

@[simp] theorem height_bot : height (⊥ : L.Sheaf ι) = 0 := sorry

@[simp] theorem sheaf_ker (f : Mat ι κ) : sheaf (ker f : L.Sub ι) = ker f := sorry

end GaussianFoundations.Sheaf

end
end

section
new_file
set_option maxSynthPendingDepth 1

noncomputable section

namespace GaussianFoundations.Sheaf

open Lin.Sub
variable {L L' : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ]
variable [Core L] {F : L.Sheaf ι} {X : L.Sub ι}

def images (P : Class L) : Class (Core.lin L) :=
  let Mem {ι : Type} [Finite ι] (F : L.Sheaf ι) := ∃ (κ : Type) (_ : Finite κ) (X : L.Sub κ) (f : Mat κ ι), P X ∧ Bdl X ∧ (sheaf X).map f = F
  have top {ι : Type} [Finite ι] : Mem (⊤ : L.Sheaf ι) := ⟨ι, ‹_›, ⊤, 1, by simp⟩
  have fibre {ι κ : Type} [Finite ι] [Finite κ] (g : Mat ι κ) {F G} : Mem F → Mem G → Mem (F ⊓ comap g G) := by
    rintro ⟨_, _, X, f, h, b, rfl⟩ ⟨_, _, Y, f', h', b', rfl⟩
    refine ⟨_, inferInstance, X.prod Y ⊓ ker (f'.comp .snd - (g.comp f).comp .fst), f.comp .fst, by in_class, by in_class, ?_⟩
    rw [sheaf_inf (by in_class) (by in_class), sheaf_prod b b', sheaf_ker]
    ext x; simp only [mem_map, mem_inf, mem_prod, mem_comap, mem_bot, Mat.sub_app, Mat.comp_app, Mat.pull_app, sub_eq_zero]
    exact ⟨fun ⟨z, h, e⟩ => ⟨⟨_, h.1.1, e⟩, _, h.1.2, e ▸ h.2⟩, fun ⟨⟨y, h, e⟩, z, h', e'⟩ => ⟨Sum.elim y z, by simp [*]⟩⟩
  { Mem, top
    inf := fun h h' => by simpa using fibre 1 h h'
    comap := fun {_ _ _ _ f _} h => by simpa using fibre f top h
    map := fun {_ _ _ _ g _} ⟨_, _, X, f, h, b, e⟩ => ⟨_, _, X, g.comp f, h, b, by rw [← e, Lin.Sub.map_map]⟩ }

end GaussianFoundations.Sheaf

end
end

section
new_file
set_option maxSynthPendingDepth 1

noncomputable section

namespace GaussianFoundations

open Lin.Sub Equiv
variable {L : Lin} {ι κ μ : Type} {α β : Type*} [Finite ι] [Finite κ] [Finite μ] {S T : Set Site}
  {X X' : L.Sub ι} {Y Y' : L.Sub κ} {Q Q' R R' : L.Sub Unit}

section

variable [Sited L]

def Indep (X : L.Sub ι) (Y : L.Sub κ) : Prop := ∃ S, On S X ∧ On Sᶜ Y

end

variable [Tensor L]

theorem rk_tens (h : Indep X Y) : rk (X.tens Y) = rk X * rk Y := sorry

end GaussianFoundations

end
end

section
new_file
set_option maxSynthPendingDepth 1

noncomputable section

namespace GaussianFoundations

open Lin.Sub
variable {L : Lin} [Ranked L] [Degrees L] {ι κ α : Type} [Finite ι] [Finite κ] {X Y : L.Sub ι} {Z : L.Sub κ}
  {D D' : ι → L.Div} {E : κ → L.Div} {U V : L.Div} {f : Mat ι κ}

export Degrees (vol_bot vol_add)

attribute [simp] vol_bot

@[simp] theorem vol_zero' (X : L.Sub ι) : vol (0 : ι → L.Div) X = 0 := sorry

theorem deg_le_vol (D : ι → L.Div) (h : Bdl X) : deg D X ≤ vol D X := sorry

theorem deg_sup_add_inf (D : ι → L.Div) (h : Bdl X) (h' : Bdl Y) : deg D X + deg D Y ≤ deg D (X ⊔ Y) + deg D (X ⊓ Y) := sorry

theorem abs_vol_sub_vol_le_sum [Fintype α] (D D' : α → L.Div) (X : L.Sub α) : |vol D' X - vol D X| ≤ ∑ a, ddeg |D' a - D a| := sorry

end GaussianFoundations

end
end

section
new_file
set_option maxSynthPendingDepth 1

noncomputable section

namespace GaussianFoundations.Places

open Lin.Sub Sheaf MeasureTheory Set Filter Topology
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ : Type} [Finite ι] [Finite κ] {F G : L.Sheaf ι} {X X' : L.Sub ι} {Y : L.Sub κ}
  {Q : L.Sub Unit} {S : Set Site} (v : L.Place) (f : Mat ι κ) {V : L.Div}

theorem on_val (h : On S X) : On S (val v X) := sorry

theorem val_map (h : Neutral X) : val v (X.map f) = (val v X).map f := sorry

def tailOf (X : L.Sub ι) (v : L.Place) (a : ℝ) : ℝ := ⨅ B : {B : L.Sub ι // Bdl B}, tail ((sheaf B.1).map f) v a + exc B.1 X

end GaussianFoundations.Places

end
end

section
new_file
set_option maxSynthPendingDepth 1

noncomputable section

namespace GaussianFoundations.Class

open Lin.Sub Filter Topology
variable {L L' : Lin} {ι κ : Type} [Finite ι] [Finite κ] {P Q C : Class L} {X : L.Sub ι} {I : Sort*}

@[ext] theorem ext (h : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), P X ↔ Q X) : P = Q := sorry

instance instPartialOrder : PartialOrder (Class L) where
  le_antisymm _ _ h h' := ext fun _ _ _ => ⟨fun x => h x, fun x => h' x⟩

instance instInfSet : InfSet (Class L) where
  sInf S := ⟨fun X => ∀ P ∈ S, P X, fun P _ => P.top, fun h h' P m => P.inf (h P m) (h' P m), fun h P m => P.map (h P m),
    fun h P m => P.comap (h P m)⟩

instance instCompleteLattice : CompleteLattice (Class L) where
  __ := completeLatticeOfInf (Class L) fun _ => ⟨fun P m _ _ _ h => h P m, fun _ h _ _ _ x _ m => h m x⟩
  inf P Q := ⟨fun X => P X ∧ Q X, ⟨P.top, Q.top⟩, fun h h' => ⟨P.inf h.1 h'.1, Q.inf h.2 h'.2⟩, fun h => ⟨P.map h.1, Q.map h.2⟩,
    fun h => ⟨P.comap h.1, Q.comap h.2⟩⟩
  inf_le_left _ _ _ _ _ h := h.1
  inf_le_right _ _ _ _ _ h := h.2
  le_inf _ _ _ h h' _ _ _ x := ⟨h x, h' x⟩
  top := ⟨fun _ => True, trivial, fun _ => id, id, id⟩
  le_top _ _ _ _ _ := trivial

@[simp] theorem iInf_apply {P : I → Class L} : (⨅ i, P i) X ↔ ∀ i, P i X := sorry

def image (φ : Hom L L') (P : Class L) : Class L' where
  Mem Y := ∃ X, P X ∧ φ X = Y
  top := ⟨⊤, by simp⟩
  inf := fun ⟨_, h, e⟩ ⟨_, h', e'⟩ => ⟨_, P.inf h h', by simp [e, e']⟩
  map {_ _ _ _ f _} := fun ⟨_, h, e⟩ => ⟨_, P.map (f := f) h, by simp [e]⟩
  comap {_ _ _ _ f _} := fun ⟨_, h, e⟩ => ⟨_, P.comap (f := f) h, by simp [e]⟩

variable {G : Type*} {σ : G → Type} [∀ g, Finite (σ g)] {A : ∀ g, L.Sub (σ g)}

def gen (A : ∀ g, L.Sub (σ g)) : Class L := sInf {P | ∀ g, P (A g)}

def adjoin (C : Class L) (A : ∀ g, L.Sub (σ g)) : Class L := C ⊔ gen A

variable [Ranked L]

def closure (P : Class L) : Class L where
  Mem X := X ∈ _root_.closure {Y | P Y}
  top := subset_closure P.top
  inf h h' := map_mem_closure₂ continuous_inf h h' fun _ h _ h' => P.inf h h'
  map h := map_mem_closure (continuous_map _) h fun _ => P.map
  comap h := map_mem_closure (continuous_comap _) h fun _ => P.comap

theorem closed_top : (⊤ : Class L).Closed := sorry

theorem Closed.inf (c : P.Closed) (c' : Q.Closed) : (P ⊓ Q).Closed := sorry

theorem closed_iInf {P : I → Class L} (c : ∀ i, (P i).Closed) : (⨅ i, P i).Closed := sorry

theorem Closed.image [Ranked L'] [Complete L] (c : P.Closed) (φ : Emb L L') : (P.image φ.toHom).Closed := sorry

def span (C : Class L) (A : ∀ g, L.Sub (σ g)) : Class L := (C.adjoin A).closure

end GaussianFoundations.Class

end
end

section
new_file
set_option maxSynthPendingDepth 1

noncomputable section

namespace GaussianFoundations

open Lin.Sub Filter Topology
variable {L L' L'' : Lin} {ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {P Q : Class L} {P' : Class L'} {X Y : L.Sub ι}

structure PHom (P : Class L) (L' : Lin) where
  toFun : ∀ {ι : Type} [Finite ι], L.Sub ι → L'.Sub ι
  map_inf {ι : Type} [Finite ι] {X Y : L.Sub ι} : P X → P Y → toFun (X ⊓ Y) = toFun X ⊓ toFun Y
  map_map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : L.Sub ι} : P X → toFun (X.map f) = (toFun X).map f
  map_comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : L.Sub κ} : P X → toFun (X.comap f) = (toFun X).comap f

instance instCoeFunPHomForallForallFiniteForallSub : CoeFun (PHom P L') fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → L'.Sub ι := ⟨@PHom.toFun _ _ _⟩

def Hom.toPHom (φ : Hom L L') (P : Class L) : PHom P L' := ⟨fun X => φ X, by simp, by simp, by simp⟩

namespace PHom

variable (φ : PHom P L')

attribute [simp] map_inf map_map map_comap

def id (P : Class L) : PHom P L := (Hom.id L).toPHom P

def restrict (l : Q ≤ P) : PHom Q L' :=
  ⟨fun X => φ X, fun h h' => φ.map_inf (l h) (l h'), fun f _ h => φ.map_map f (l h), fun f _ h => φ.map_comap f (l h)⟩

def comp (ψ : PHom P' L'') (φ : PHom P L') (m : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, P X → P' (φ X)) : PHom P L'' :=
  ⟨fun X => ψ (φ X), fun h h' => by rw [φ.map_inf h h', ψ.map_inf (m h) (m h')], fun f _ h => by rw [φ.map_map f h, ψ.map_map f (m h)],
    fun f _ h => by rw [φ.map_comap f h, ψ.map_comap f (m h)]⟩

end PHom

variable [Ranked L] [Ranked L'] [Ranked L'']

structure PartialRankEmbedding (P : Class L) (L' : Lin) [Ranked L'] extends PHom P L' where
  rk_eq {ι : Type} [Finite ι] {X : L.Sub ι} : P X → rk (toFun X) = rk X

instance instCoeFunPartialRankEmbeddingForallForallFiniteForallSub : CoeFun (PartialRankEmbedding P L') fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → L'.Sub ι := ⟨fun φ => @PHom.toFun _ _ _ φ.toPHom⟩

namespace PartialRankEmbedding

variable (φ : PartialRankEmbedding P L')

attribute [simp] rk_eq

def id (P : Class L) : PartialRankEmbedding P L := ⟨.id P, fun _ => rfl⟩

def restrict (l : Q ≤ P) : PartialRankEmbedding Q L' := ⟨φ.toPHom.restrict l, fun h => φ.rk_eq (l h)⟩

def comp (ψ : PartialRankEmbedding P' L'') (φ : PartialRankEmbedding P L') (m : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, P X → P' (φ X)) : PartialRankEmbedding P L'' :=
  ⟨ψ.toPHom.comp φ.toPHom m, fun h => (ψ.rk_eq (m h)).trans (φ.rk_eq h)⟩

end PartialRankEmbedding

end GaussianFoundations

end
end

section
new_file
set_option maxSynthPendingDepth 1

noncomputable section

namespace GaussianFoundations.Galois

open Lin.Sub Filter Topology
variable {K L Ω N : Lin} {ι κ : Type} [Finite ι] [Finite κ] {S : Set Site}

section

variable [Sited K] [Sited L] [Sited Ω] [Sited N]

structure SitedFieldEmbedding (L Ω : Lin) [Sited L] [Sited Ω] extends Emb L Ω where
  map_perm {ι : Type} [Finite ι] (g) (X : L.Sub ι) : toFun (perm g X) = perm g (toFun X)

instance instCoeFunSitedFieldEmbeddingForallForallFiniteForallSub : CoeFun (SitedFieldEmbedding L Ω) fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → Ω.Sub ι := ⟨fun φ => @Lax.toFun _ _ φ.toLax⟩

attribute [simp] SitedFieldEmbedding.map_perm

structure SubField (L : Lin) [Sited L] extends Class L where
  closed : toClass.Closed
  perm_mem {ι : Type} [Finite ι] (g) {X : L.Sub ι} : Mem X → Mem (perm g X)

instance instCoeFunSubFieldForallForallFiniteForallSubProp : CoeFun (SubField L) fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → Prop := ⟨fun F => @Class.Mem _ F.toClass⟩

namespace SubField

variable {F F' : SubField L} {X : L.Sub ι}

@[ext] theorem ext (h : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), F X ↔ F' X) : F = F' := sorry

instance instPartialOrder : PartialOrder (SubField L) where
  le F F' := ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, F X → F' X
  le_refl _ _ _ _ h := h
  le_trans _ _ _ h h' _ _ _ x := h' (h x)
  le_antisymm _ _ h h' := ext fun _ _ _ => ⟨fun x => h x, fun x => h' x⟩

instance instInfSet : InfSet (SubField L) where
  sInf s := ⟨⨅ F : s, F.1.toClass, Class.closed_iInf fun F => F.1.closed, fun g _ h =>
    Class.iInf_apply.2 fun F => F.1.perm_mem g (Class.iInf_apply.1 h F)⟩

@[simp] theorem sInf_apply {s : Set (SubField L)} : (sInf s) X ↔ ∀ F ∈ s, F X := sorry

instance instCompleteLattice : CompleteLattice (SubField L) where
  __ := completeLatticeOfInf (SubField L) fun _ =>
    ⟨fun F m => by intro ι _ X h; exact sInf_apply.1 h F m, fun _ h => by intro ι _ X x; exact sInf_apply.2 fun _ m => h m x⟩
  inf F F' := ⟨F.toClass ⊓ F'.toClass, F.closed.inf F'.closed, fun g _ h => ⟨F.perm_mem g h.1, F'.perm_mem g h.2⟩⟩
  inf_le_left _ _ _ _ _ h := h.1
  inf_le_right _ _ _ _ _ h := h.2
  le_inf _ _ _ h h' _ _ _ x := ⟨h x, h' x⟩
  top := ⟨⊤, Class.closed_top, fun _ _ h => h⟩
  le_top _ _ _ _ _ := trivial

@[simp] theorem perm_iff (g) : F (perm g X) ↔ F X := sorry

def single (X : L.Sub ι) : SubField L := sInf {F | F X}

def image [Complete L] (σ : SitedFieldEmbedding L Ω) (F : SubField L) : SubField Ω :=
  ⟨F.toClass.image σ.toHom, F.closed.image σ.toEmb, fun g _ ⟨X, h, e⟩ => ⟨perm g X, by simp [h, e]⟩⟩

end SubField

end

end GaussianFoundations.Galois

end
end

section
new_file
set_option maxSynthPendingDepth 1

namespace GaussianFoundations

open Lin.Sub

def Class.HasSwaps {L : Lin} [Sited L] (P : Class L) : Prop :=
  ∀ (g : Equiv.Perm Site) (R : Set Site), R.Countable → (∀ s ∈ R, g s = s) → ∀ {ι : Type} [Finite ι] (X : L.Sub ι), ∀ ε > 0,
    ∃ (θ : L.M ≃+ L.M) (G : L.Sub (Unit ⊕ Unit)) (Y : L.Sub ι), P G ∧ On Rᶜ G ∧ (∀ x, x ∈ G ↔ x (.inr ()) = θ (x (.inl ()))) ∧
      (∀ x, x ∈ X ↔ (fun i => θ (x i)) ∈ Y) ∧ dist Y (perm g X) < ε

end GaussianFoundations

end

section
new_file
set_option maxSynthPendingDepth 1

noncomputable section

namespace GaussianFoundations.Galois

open Lin.Sub Filter Topology Equiv
variable {Ω Ω' Ω'' : Lin} {ι : Type} [Finite ι] {G : Type*} [Group G] [TopologicalSpace G]

section

variable [Sited Ω] [Sited Ω'] [Sited Ω''] {F N : SubField Ω} {X : Ω.Sub ι}

structure PartialFieldEmb (F : SubField Ω) (Ω' : Lin) [Sited Ω'] extends PartialRankEmbedding F.toClass Ω' where
  map_perm {ι : Type} [Finite ι] (g) {X : Ω.Sub ι} : F X → toFun (perm g X) = perm g (toFun X)

instance instCoeFunPartialFieldEmbForallForallFiniteForallSub : CoeFun (PartialFieldEmb F Ω') fun _ => ∀ {ι : Type} [Finite ι], Ω.Sub ι → Ω'.Sub ι := ⟨fun φ => @PHom.toFun _ _ _ φ.toPHom⟩

structure GalExt (K N : SubField Ω) (G : Type*) [Group G] [TopologicalSpace G] where
  toFun : G → PartialFieldEmb N Ω
  mem {ι : Type} [Finite ι] (g) {X : Ω.Sub ι} : N X → N (toFun g X)
  one_apply {ι : Type} [Finite ι] {X : Ω.Sub ι} : N X → toFun 1 X = X
  mul_apply {ι : Type} [Finite ι] (g h) {X : Ω.Sub ι} : N X → toFun (g * h) X = toFun h (toFun g X)
  continuous {ι : Type} [Finite ι] {X : Ω.Sub ι} : N X → Continuous fun g => toFun g X
  faithful (g) : (∀ (ι : Type) [Finite ι] (X : Ω.Sub ι), N X → toFun g X = X) → g = 1
  fixed_iff {ι : Type} [Finite ι] {X : Ω.Sub ι} : K X ↔ N X ∧ ∀ g, toFun g X = X

instance instCoeFunGalExtForallPartialFieldEmb : CoeFun (GalExt F N G) fun _ => G → PartialFieldEmb N Ω := ⟨GalExt.toFun⟩

end

variable [Tensor Ω] [Sited Ω'] {K N : SubField Ω}

def IsGaloisExt (K N : SubField Ω) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ : CompactSpace G) (_ : T2Space G), Nonempty (GalExt K N G)

variable [Complete Ω]

def IsClosure (K N : SubField Ω) : Prop :=
  IsGaloisExt K N ∧ ∀ (Ω' : Lin) [Tensor Ω'] [Complete Ω'] (j : SitedFieldEmbedding Ω Ω') (N' : SubField Ω'), IsGaloisExt (K.image j) N' → N' ≤ N.image j

end GaussianFoundations.Galois

end
end

section
new_file
set_option maxSynthPendingDepth 1
attribute [-instance] instCommRingAdicCompletion instSemiringAdicCompletion instFieldAdicCompletion instCommSemiringAdicCompletion instValuedAdicCompletionWithZeroMultiplicativeInt
attribute [-instance] GeneralLinearForms.RamanujanBridge.ofRing
attribute [-instance] GeneralLinearForms.CompletedLFunctionComparison.Grp.toMul GeneralLinearForms.CompletedLFunctionComparison.Grp.toOne
attribute [-instance] GeneralLinearForms.CompletedLFunctionComparison.ofGroup

noncomputable section

namespace GaussianFoundations.Integers

open Lin.Sub Filter Topology MeasureTheory Galois Places
variable {L : Lin} [World L] {ι : Type} [Finite ι] {Z : Flow}

def constants (L : Lin) [World L] : SubField L := ⟨Neutral, closed_neutral, fun g _ => (neutral_perm g).2⟩

def fieldOf {I : Type} (A : I → L.Sub ι) : SubField L := constants L ⊔ ⨆ z, .single (A z)

structure Acts (Z : Flow) (F : SubField L) where
  toFun : Z → PartialFieldEmb F L
  constants_le : constants L ≤ F
  mem {ι : Type} [Finite ι] (u) {X : L.Sub ι} : F X → F (toFun u X)
  one_apply {ι : Type} [Finite ι] {X : L.Sub ι} : F X → toFun 1 X = X
  mul_apply {ι : Type} [Finite ι] (u u') {X : L.Sub ι} : F X → toFun (u * u') X = toFun u' (toFun u X)
  continuous {ι : Type} [Finite ι] {X : L.Sub ι} : F X → Continuous fun u => toFun u X
  const {ι : Type} [Finite ι] (u) {X : L.Sub ι} : Neutral X → toFun u X = X

instance instCoeFunActsForallCarrierPartialFieldEmb {F : SubField L} : CoeFun (Acts Z F) fun _ => Z → PartialFieldEmb F L := ⟨Acts.toFun⟩

def symmetries (A : Z → L.Sub ι) : Set Z :=
  {u | ∃ τ : PartialFieldEmb (fieldOf A) L, (∀ (κ : Type) [Finite κ] (X : L.Sub κ), Neutral X → τ X = X) ∧ ∀ z, τ (A z) = A (z * u)}

def SubspaceFamilyCondition (A : Z → L.Sub ι) : Prop := ∀ ε > 0, ∃ C, ∀ z, ∃ X, Bdl X ∧ dist X (A z) ≤ ε ∧ ht X ≤ C * Z.exp z

structure Theta (L : Lin) [World L] where
  primes : PrimeDivisors L Nat.Primes
  A : ℝ → L.Sub Unit
  uniformContinuous : UniformContinuous A
  ht_le : ∃ C, ∀ t, Bdl (A t) ∧ ht (A t) ≤ C * Real.exp t
  congruent : ∃ C, ∀ h > 0, ∀ᶠ p : Nat.Primes in cofinite, ∀ t, ∀ j ≥ (1 : ℕ),
    distAt ((h * Real.exp t * Real.log p) • primes.div p) (A (t + j * Real.log p)) (A t) ≤ C * h
  exists_ne : ∃ s t, A s ≠ A t

def Theta.field (Θ : Theta L) : SubField L := fieldOf Θ.A

structure Above (Θ : Theta L) (Z : Flow) where
  field : SubField L
  act : Acts Z field
  le : Θ.field ≤ field
  act_theta (u t) : act u (Θ.A t) = Θ.A (t + Z.pos u)

structure Cover (Θ : Theta L) (Z : Flow) extends Above Θ Z where
  faithful (g) : Z.pos g = 0 → (∀ (ι : Type) [Finite ι] (X : L.Sub ι), field X → act g X = X) → g = 1
  fixed {ι : Type} [Finite ι] {X : L.Sub ι} : field X → (∀ g, Z.pos g = 0 → act g X = X) → Θ.field X

variable [Sheaves L] [Places L]

instance instMeasurableSpacePrimes : MeasurableSpace Nat.Primes := ⊤

abbrev PrimePlace (L : Lin) [World L] [Sheaves L] [Places L] := Nat.Primes × L.Place

def placesOver (D : PrimeDivisors L Nat.Primes) (p : Nat.Primes) : Measure L.Place :=
  volume.withDensity fun v => .ofReal (order (D.div p) v)

def window (D : PrimeDivisors L Nat.Primes) (ℓ P : ℝ) : Measure (PrimePlace L) :=
  .sum fun p : {p : Nat.Primes // Real.log p ∈ Set.Ico P (P + ℓ)} => ENNReal.ofReal (Real.log p.1 / p.1) • (placesOver D p).map (Prod.mk p.1)

def locDist (v : L.Place) (a : ℝ) (X Y : L.Sub ι) : ℝ :=
  ∫ t in (0 : ℝ)..1, (2 * (Nat.card ι - tailOf (.fst + .snd) (X.prod Y) v (t * a)) - rk X - rk Y)

def thickDist (D : PrimeDivisors L Nat.Primes) (x : PrimePlace L) (h : ℝ) (X Y : L.Sub ι) : ℝ :=
  locDist x.2 (h * (Real.log x.1 / x.1 * order (D.div x.1) x.2)) X Y

def HoldsForMostPlaces (D : PrimeDivisors L Nat.Primes) (Q : PrimePlace L → Prop) : Prop := ∀ ℓ, Tendsto (fun P => window D ℓ P {x | ¬Q x}) atTop (𝓝 0)

def Acts.periods {F : SubField L} (ρ : Acts Z F) (v : L.Place) : Set Z :=
  {u | ∀ (ι : Type) [Finite ι] (B : L.Sub ι), F B → val v (ρ u B) = val v B}

end GaussianFoundations.Integers

end
end

section
new_file
set_option maxSynthPendingDepth 1

noncomputable section

namespace GaussianFoundations

open Filter Topology Lin.Sub
variable {I ι : Type} [Finite ι]

structure Ext (L L' : Lin) [Sited L] [Degrees L] [Sited L'] [Degrees L'] extends Emb L L' where
  bdl_iff {ι : Type} [Finite ι] {X : L.Sub ι} : Bdl (toFun X) ↔ Bdl X
  ht_eq {ι : Type} [Finite ι] {X : L.Sub ι} : Bdl X → ht (toFun X) = ht X
  div : L.Div →ₗ[ℝ] L'.Div
  div_sup (D E) : div (D ⊔ E) = div D ⊔ div E
  divisorDegree_div (D) : ddeg (div D) = ddeg D
  vol_eq {ι : Type} [Finite ι] (D : ι → L.Div) (X : L.Sub ι) : vol (fun i => div (D i)) (toFun X) = vol D X
  map_perm {ι : Type} [Finite ι] (g) (X : L.Sub ι) : toFun (perm g X) = perm g (toFun X)

instance instCoeFunExtForallForallFiniteForallSub {L L' : Lin} [Sited L] [Degrees L] [Sited L'] [Degrees L'] :
    CoeFun (Ext L L') fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → L'.Sub ι := ⟨fun φ => @Lax.toFun _ _ φ.toLax⟩

def Limit.Bound {L : Lin} [Ranked L] [Degrees L] (D : ι → L.Div) (w a : ℝ) (R' R : L.Sub ι) (m : ℝ) : Prop :=
  ∀ X, Bdl X → deg D X + w * rk X ≤ m + a * (exc X R + exc R' X)

section

variable {L L' : Lin} [Sited L] [Degrees L] [Sited L'] [Degrees L']

def Ext.Keeps (φ : Ext L L') : Prop := ∀ ⦃ι : Type⦄ [Finite ι] ⦃D w a m⦄ ⦃R' R : L.Sub ι⦄, 0 ≤ a →
  Limit.Bound D w a R' R m → Limit.Bound (fun i => φ.div (D i)) w a (φ R') (φ R) m

end

end GaussianFoundations

end
end

section
new_file
set_option maxSynthPendingDepth 1

noncomputable section

namespace GaussianFoundations

variable {L L' : Lin}

def Ext.KeepsSlopes [Sited L] [Degrees L] [Sited L'] [Degrees L'] (φ : Ext L L') : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] ⦃D w m⦄ ⦃Y' Y : L.Sub ι⦄, Bdl Y' → Bdl Y → Y' ≤ Y → (∀ X, Bdl X → Y' ≤ X → X ≤ Y → deg D X + w * rk X ≤ m) →
    ∀ X, Bdl X → φ Y' ≤ X → X ≤ φ Y → deg (fun i => φ.div (D i)) X + w * rk X ≤ m

variable [World L] [World L']

class Integers.Large (L : Lin) [World L] : Prop where
  swaps : (Neutral : Class L).HasSwaps
  copy {L' : Lin} [World L'] (φ : Ext L L') : φ.KeepsSlopes → (Neutral : Class L').HasSwaps →
    ∀ {σ : ℕ → Type} [∀ n, Finite (σ n)] (X : ∀ n, L.Sub (σ n)) (V : ℕ → L.Div) (Y : ∀ n, L'.Sub (σ n)),
      ∃ (P : Lin) (_ : World P) (i : Ext P L') (j : Ext P L), (Neutral : Class P).HasSwaps ∧ i.KeepsSlopes ∧ j.KeepsSlopes ∧
        ∀ n, (∃ Z, i Z = Y n) ∧ (∃ Z, i Z = φ (X n) ∧ j Z = X n) ∧ ∃ U, i.div U = φ.div (V n) ∧ j.div U = V n

structure WeakExt (L L' : Lin) [World L] [World L'] extends Emb L L' where
  ht_le {ι : Type} [Finite ι] {X : L.Sub ι} : Bdl X → Bdl (toFun X) ∧ ht (toFun X) ≤ ht X
  div : L.Div →ₗ[ℝ] L'.Div
  div_sup (D E) : div (D ⊔ E) = div D ⊔ div E
  divisorDegree_div (D) : ddeg (div D) = ddeg D
  vol_eq {ι : Type} [Finite ι] (D : ι → L.Div) (X : L.Sub ι) : vol (fun i => div (D i)) (toFun X) = vol D X
  map_perm {ι : Type} [Finite ι] (g) (X : L.Sub ι) : toFun (perm g X) = perm g (toFun X)

instance instCoeFunWeakExtForallForallFiniteForallSub : CoeFun (WeakExt L L') fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → L'.Sub ι := ⟨fun φ => @Lax.toFun _ _ φ.toLax⟩

end GaussianFoundations

end
end

section
new_file
set_option maxSynthPendingDepth 1

noncomputable section

namespace GaussianFoundations

open MeasureTheory Set Filter Topology
variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]

structure Flag.IsLaw (Y : ℝ → α) (μ : Measure ℝ) : Prop where
  finite : IsFiniteMeasure μ
  univ : μ.real univ = rk (⊤ : α)
  tail (t : ℝ) : μ.real (Ici t) = rk (Y t)
  memLp : MemLp (fun x => x) 2 μ

variable (α) in
structure Flag where
  step : ℝ → α
  antitone' : Antitone step
  exists_law : ∃ μ, Flag.IsLaw step μ

namespace Flag

instance instFunLikeReal : FunLike (Flag α) ℝ α where
  coe := step
  coe_injective := by rintro ⟨⟩ ⟨⟩ h; congr

@[ext] theorem ext {y z : Flag α} (h : ∀ t, y t = z t) : y = z := sorry

theorem antitone (y : Flag α) : Antitone y := sorry

@[gcongr] theorem step_le (y : Flag α) {s t : ℝ} (h : s ≤ t) : y t ≤ y s := sorry

instance instPartialOrder : PartialOrder (Flag α) := .lift (fun y => (y : ℝ → α)) DFunLike.coe_injective

variable (y z : Flag α)

def law : Measure ℝ := y.exists_law.choose

instance instIsFiniteMeasureRealLaw : IsFiniteMeasure y.law := sorry

@[simp] theorem law_univ : y.law.real univ = rk (⊤ : α) := sorry

@[simp] theorem law_Ici (t : ℝ) : y.law.real (Ici t) = rk (y t) := sorry

def mean : ℝ := ∫ x, x ∂y.law

structure IsJoint (μ : Measure (ℝ × ℝ)) : Prop where
  fst : μ.map Prod.fst = y.law
  quadrant (s t : ℝ) : μ.real (Ici s ×ˢ Ici t) = rk (y s ⊓ z t)

def joint : Measure (ℝ × ℝ) := Classical.epsilon (IsJoint y z)

def pair : ℝ := ∫ p, p.1 * p.2 ∂joint y z

instance instNorm : Norm (Flag α) := ⟨fun y => √(∫ x, x ^ 2 ∂y.law)⟩

def d2 : ℝ := √(∫ p, (p.1 - p.2) ^ 2 ∂joint y z)

def LawSupportedIn (S : Set ℝ) : Prop := ∀ᵐ x ∂y.law, x ∈ S

def In (P : α → Prop) : Prop := ∀ t, P (y t)

variable (α β) in
structure Map where
  toFun : α → β
  mono' : Monotone toFun
  bot' : toFun ⊥ = ⊥
  top' : toFun ⊤ = ⊤
  bound' : ∃ C : ℝ, ∀ a b, a ≤ b → rk (toFun b) - rk (toFun a) ≤ C * (rk b - rk a)

instance instFunLikeMap : FunLike (Map α β) α β where
  coe := Map.toFun
  coe_injective := by rintro ⟨⟩ ⟨⟩ h; congr

end Flag

end GaussianFoundations

end
end

section
new_file
set_option maxSynthPendingDepth 1

noncomputable section

namespace GaussianFoundations.Flag

open MeasureTheory Set Filter Topology
variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
variable [CompleteSpace α] {ι : Type*} {P : α → Prop}

open Classical in
theorem exists_tendsto_finset_inf (Y : ι → α) : ∃ a, Tendsto (fun s : Finset ι => s.inf Y) atTop (𝓝 a) := sorry

open Classical in
theorem exists_lub (Y : ι → α) : ∃ a, Tendsto (fun s : Finset ι => s.sup Y) atTop (𝓝 a) := sorry

def glb (Y : ι → α) : α := (exists_tendsto_finset_inf Y).choose

def lub (Y : ι → α) : α := (exists_lub Y).choose

theorem glb_le (Y : ι → α) (i : ι) : glb Y ≤ Y i := sorry

theorem le_lub (Y : ι → α) (i : ι) : Y i ≤ lub Y := sorry

variable {Y : ι → α} {a : α}

theorem le_glb (h : ∀ i, a ≤ Y i) : a ≤ glb Y := sorry

theorem lub_le (h : ∀ i, Y i ≤ a) : lub Y ≤ a := sorry

end GaussianFoundations.Flag

end
end

section
new_file
set_option maxSynthPendingDepth 1

noncomputable section

namespace GaussianFoundations

open Lin.Sub Filter Topology Set
variable {L : Lin} {ι κ : Type} [Finite ι] [Finite κ] {X X' : L.Sub ι} {Y : L.Sub κ} {Q Q' : L.Sub Unit} {A : Set Site} {t : ℝ}
variable [Tensor L]

structure Class.IsCopyClosedClass (P : Class L) : Prop where
  closed : P.Closed
  perm {ι : Type} [Finite ι] (g) {X : L.Sub ι} : P X → P (perm g X)

structure Class.Ample (P : Class L) : Prop extends P.IsCopyClosedClass where
  packing (ι : Type) [Finite ι] [Nonempty ι] : ∃ Φ : L.Sub (ι ⊕ Unit), IsPacking Φ ∧ P Φ

end GaussianFoundations

end
end

section
new_file
set_option maxSynthPendingDepth 1

noncomputable section

namespace GaussianFoundations

open Filter Topology

structure HarderNarasimhanLattice {α : Type*} [Lattice α] (P : α → Prop) (r d : α → ℝ) : Type where
  sup {x y} : P x → P y → P (x ⊔ y)
  inf {x y} : P x → P y → P (x ⊓ y)
  mono {x y} : P x → P y → x ≤ y → r x ≤ r y
  modular {x y} : P x → P y → r (x ⊔ y) + r (x ⊓ y) = r x + r y
  supermodular {x y} : P x → P y → d x + d y ≤ d (x ⊔ y) + d (x ⊓ y)
  torsion {x y} : P x → P y → x < y → r x = r y → d x < d y
  bounded {b} : P b → ∃ C, ∀ x, P x → x ≤ b → d x ≤ C

namespace HarderNarasimhanLattice

variable {α β γ : Type*} [Lattice α] [Lattice β] [Lattice γ] {P : α → Prop} {r d : α → ℝ} {a b c e x : α} {s t v w C : ℝ}

structure Pair (P : α → Prop) (a b : α) : Prop where
  left : P a
  right : P b
  le : a ≤ b

def h0 (_ : HarderNarasimhanLattice P r d) (a b : α) (w : ℝ) : ℝ := sSup ((fun x => d x - d a + w * (r x - r a)) '' {x | P x ∧ a ≤ x ∧ x ≤ b})

def h1 (S : HarderNarasimhanLattice P r d) (a b : α) (w : ℝ) : ℝ := S.h0 a b w - (d b - d a + w * (r b - r a))

end HarderNarasimhanLattice

end GaussianFoundations

end
end

section
new_file
set_option maxSynthPendingDepth 1

noncomputable section

namespace GaussianFoundations.HarderNarasimhanLattice

open Filter Topology MeasureTheory Set
variable {α β : Type*} [Lattice α] [Lattice β] {P : α → Prop} {r d : α → ℝ} {a b c x : α} {s t w : ℝ}

def ofRank [OrderBot α] [RankLattice α] (h : ∀ {x y}, P x → P y → P (x ⊔ y) ∧ P (x ⊓ y) ∧ d x + d y ≤ d (x ⊔ y) + d (x ⊓ y))
    (bdd : ∃ C, ∀ x, P x → d x ≤ C) : HarderNarasimhanLattice P rk d :=
  ⟨fun a b => (h a b).1, fun a b => (h a b).2.1, fun _ _ => rk_mono, fun _ _ => rk_sup_add_inf .., fun a b => (h a b).2.2,
    fun _ _ l e => ((rk_strictMono l).ne e).elim, fun _ => bdd.imp fun _ h x p _ => h x p⟩

variable (S : HarderNarasimhanLattice P r d)

def Best (a b : α) (t : ℝ) : Set α := {x | P x ∧ a ≤ x ∧ x ≤ b ∧ S.h0 a b (-t) ≤ d x - d a - t * (r x - r a)}

open Classical in
def step (a b : α) (t : ℝ) : α := if h : ∃ x, IsGreatest (S.Best a b t) x then h.choose else a

end GaussianFoundations.HarderNarasimhanLattice

end
end

section
new_file
set_option maxSynthPendingDepth 1

noncomputable section

namespace GaussianFoundations

open Lin.Sub Topology
variable {L : Lin} [Ranked L] [Degrees L] {ι κ α : Type} {β : Type*} [Finite ι] [Finite κ] {X X' Y Y' Y'' : L.Sub ι} {Z Z' : L.Sub κ}
  {D D' : ι → L.Div} {E : κ → L.Div} {V : L.Div} {f : Mat ι κ} {a b w : ℝ}

def hn (D : ι → L.Div) : HarderNarasimhanLattice (Bdl (L := L)).Mem rk (deg D) :=
  .ofRank (fun h h' => ⟨Bdl.sup h h', Bdl.inf h h', deg_sup_add_inf D h h'⟩) <| by
    have := Fintype.ofFinite ι
    exact ⟨_, fun X h => (deg_le_vol D h).trans (by simpa using le_of_abs_le (abs_vol_sub_vol_le_sum 0 D X) : _ ≤ ∑ a, ddeg |D a|)⟩

abbrev IsSubbundlePair (Y' Y : L.Sub ι) : Prop := HarderNarasimhanLattice.Pair (Bdl (L := L)).Mem Y' Y

end GaussianFoundations

end
end

section
new_file
set_option maxSynthPendingDepth 1

noncomputable section

namespace GaussianFoundations

open Lin.Sub Topology MeasureTheory
open Filter (Tendsto atTop atBot)
variable {L : Lin} [Ranked L] [Degrees L] {ι κ μ α : Type} {β : Type*} [Finite ι] [Finite κ] [Finite μ] {X X' Y Y' Y'' : L.Sub ι}
  {Z Z' : L.Sub κ} {f : Mat ι κ} {a b v w C : ℝ}

def h0 (Y' Y : L.Sub ι) : ℝ → ℝ := (hn 0).h0 Y' Y

def h1 (Y' Y : L.Sub ι) : ℝ → ℝ := (hn 0).h1 Y' Y

def step (Y' Y : L.Sub ι) (a : ℝ) : L.Sub ι := (hn 0).step Y' Y a

end GaussianFoundations

end
end

section
new_file
set_option maxSynthPendingDepth 1

noncomputable section

namespace GaussianFoundations.Sheaf

open Lin.Sub
variable {L : Lin} [World L] [Core L] {ι κ : Type} {β : Type*} [Finite ι] [Finite κ]

def H0 (F' F : L.Sheaf ι) (w : ℝ) : ℝ := sSup ((fun G => height F' - height G + w * (rk (sat G) - rk (sat F'))) '' Set.Icc F' F)

def H1 (F' F : L.Sheaf ι) (w : ℝ) : ℝ := H0 F' F w - (height F' - height F + w * (rk (sat F) - rk (sat F')))

end GaussianFoundations.Sheaf

end
end

section
new_file
set_option maxSynthPendingDepth 1

noncomputable section

namespace GaussianFoundations

open Lin.Sub Sheaf
variable {L : Lin} [World L] {I : Type*}

structure Constants (L : Lin) [World L] extends Class L where
  ample : toClass.Ample
  neutral {ι : Type} [Finite ι] {X : L.Sub ι} : toClass X → Neutral X

instance instCoeFunConstantsForallForallFiniteForallSubProp : CoeFun (Constants L) fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → Prop := ⟨fun C => @Class.Mem _ C.toClass⟩

def Class.HasSteps (P : Class L) : Prop := ∀ ⦃ι : Type⦄ [Finite ι] ⦃Y' Y : L.Sub ι⦄, IsSubbundlePair Y' Y → P Y' → P Y → ∀ a, P (step Y' Y a)

def Class.stepClosure (P : Class L) : Class L := sInf {Q | P ≤ Q ∧ Q.Closed ∧ Q.HasSteps}

namespace Constants

variable (C : Constants L) (A : I → L.Sub Unit)

def expr : Class L := C.adjoin fun p : Equiv.Perm Site × I => perm p.1 (A p.2)

def algebraic : Class L := (C.expr A).closure

def regular : Class L := (C.algebraic A).stepClosure

def sheaves [Core L] : Class (Core.lin L) := images (C.regular A)

def sheavesOff [Moves L] (S : Set Site) : Class (Core.lin L) := C.sheaves A ⊓ Lies Sᶜ

end Constants

def Mat.widen {j k : ℕ} (h : j ≤ k) : Mat (Fin j) (Fin k) := .extend (Fin.castLE h)

structure Sections [Sheaves L] (C : Constants L) (A : I → L.Sub Unit) where
  sites : Set Site
  countable : sites.Countable
  T (k : ℕ) (w : ℝ) : L.Sub (Fin k)
  Γ {ι : Type} [Finite ι] (k : ℕ) (F : L.Sheaf ι) : L.Sub (Fin k × ι)
  const_T (k w) : C (T k w)
  on_T (k w) : On sites (T k w)
  T_mono (k) : Monotone (T k)
  rk_T {k : ℕ} {w : ℝ} : 0 ≤ w → w ≤ k → rk (T k w) = w
  map_T {j k : ℕ} (h : j ≤ k) {w : ℝ} : w ≤ j → (T j w).map (.widen h) = T k w
  const_Γ {ι : Type} [Finite ι] (k) (F : L.Sheaf ι) : C (Γ k F)
  Γ_move {ι : Type} [Finite ι] (k) {g : Equiv.Perm Site} (F : L.Sheaf ι) : (∀ s ∈ sites, g s = s) → Γ k (move g F) = perm g (Γ k F)
  Γ_inf {ι : Type} [Finite ι] (k) {F G : L.Sheaf ι} : C.sheavesOff A sites F → C.sheavesOff A sites G → Γ k (F ⊓ G) = Γ k F ⊓ Γ k G
  Γ_comap {ι κ : Type} [Finite ι] [Finite κ] (k) (f : Mat κ ι) {F : L.Sheaf ι} :
    C.sheavesOff A sites F → Γ k (F.comap f) = (Γ k F).comap (f.right (Fin k))
  Γ_const {ι : Type} [Finite ι] (k) {X : L.Sub ι} : C X → On sitesᶜ X → Γ k (sheaf X) = X.right (Fin k)
  comap_widen {ι : Type} [Finite ι] {j k : ℕ} (h : j ≤ k) (F : L.Sheaf ι) : (Γ k F).comap ((Mat.widen h).left ι) = Γ j F
  rk_inf_T {ι : Type} [Finite ι] {k : ℕ} {w : ℝ} {F : L.Sheaf ι} :
    C.sheavesOff A sites F → 0 ≤ w → w ≤ k → rk (Γ k F ⊓ (T k w).left ι) = H0 ⊥ F w
  generation {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {k : ℕ} {w w' : ℝ} {F : L.Sheaf ι} :
    C.sheavesOff A sites F → 0 ≤ w → w ≤ w' → w' ≤ k →
    (w' - w) * rk ((sat F).map f) - H1 ⊥ F w ≤ exc ((Γ k F ⊓ (T k w').left ι).map (f.right (Fin k))) ((T k w).left κ)

abbrev Sections.Dom [Sheaves L] {C : Constants L} {A : I → L.Sub Unit} (σ : Sections C A) : Class (Core.lin L) := C.sheavesOff A σ.sites

end GaussianFoundations

end
end

section
new_file
set_option maxSynthPendingDepth 1

noncomputable section

namespace GaussianFoundations.Class

open Lin.Sub
variable {L : Lin} {ι : Type} [Finite ι] {P Q C : Class L} {X : L.Sub ι} {G : Type*} {σ : G → Type} [∀ g, Finite (σ g)] {A : ∀ g, L.Sub (σ g)}

def IsCountable (P : Class L) : Prop := ∀ (ι : Type) [Finite ι], {X : L.Sub ι | P X}.Countable

theorem isCountable_iSup [Countable G] {P : G → Class L} (c : ∀ g, (P g).IsCountable) : (⨆ g, P g).IsCountable := sorry

end GaussianFoundations.Class

end
end

section
new_file
set_option maxSynthPendingDepth 1
attribute [-instance] instCommRingAdicCompletion instSemiringAdicCompletion instFieldAdicCompletion instCommSemiringAdicCompletion instValuedAdicCompletionWithZeroMultiplicativeInt
attribute [-instance] GeneralLinearForms.RamanujanBridge.ofRing
attribute [-instance] GeneralLinearForms.CompletedLFunctionComparison.Grp.toMul
attribute [-instance] GeneralLinearForms.CompletedLFunctionComparison.ofGroup

noncomputable section

namespace GaussianFoundations

open Lin.Sub Sheaf Places MeasureTheory Equiv
variable {L : Lin} [World L] {Z : Flow}

structure IsGeneric (C : Constants L) (A : Z → L.Sub Unit) (D : Class L) (G : Set (Perm Site)) (Y : Z → L.Sub Unit) : Prop where
  const (z) : C (Y z)
  rk_eq (n : ℕ) (g : Fin n → Perm Site) (z : Fin n → Z) (K : L.Sub (Fin n × Unit)) : (∀ k, g k ∈ G) → D K →
    rk ((pi fun k => perm (g k) (Y (z k))) ⊓ K) = rk ((pi fun k => perm (g k) (A (z k))) ⊓ K)

structure Curve (L : Lin) [World L] [Sheaves L] [Places L] (Z : Flow) where
  C : Constants L
  A : Z → L.Sub Unit
  bdl (z) : Bdl (A z)
  continuous : Continuous A
  ht_le : ∃ C, ∀ z, ht (A z) ≤ C * Z.exp z
  injective : Function.Injective A
  rk_translate (u : Z) (n : ℕ) (g : Fin n → Perm Site) (z : Fin n → Z) (K : L.Sub (Fin n × Unit)) : C K →
    rk ((pi fun k => perm (g k) (A (z k * u))) ⊓ K) = rk ((pi fun k => perm (g k) (A (z k))) ⊓ K)
  σ : Sections C A
  off (z) : On σ.sitesᶜ (A z)
  exists_generic (D : Class L) (G : Set (Perm Site)) : D ≤ C.toClass → D.IsCountable → G.Countable →
    ∃ Y, IsGeneric C A D G Y ∧ volume {v : L.Place | ∃ s, ∀ z, val v (A z) = val v (Y (z * s))} ≠ 0

namespace Curve

variable [Sheaves L] [Places L] (c : Curve L Z) {ι : Type} [Finite ι] {X : L.Sub ι}

attribute [simp] bdl

attribute [fun_prop] continuous

abbrev Expr : Class L := c.C.expr c.A

abbrev Alg : Class L := c.C.algebraic c.A

abbrev Reg : Class L := c.C.regular c.A

abbrev CurveSheaves : Class (Core.lin L) := c.C.sheaves c.A

theorem closed_alg : c.Alg.Closed := sorry

theorem alg_of_const (h : c.C X) : c.Alg X := sorry

theorem reg_of_alg (h : c.Alg X) : c.Reg X := sorry

end Curve

end GaussianFoundations

end
end

section
new_file
set_option maxSynthPendingDepth 1

noncomputable section

namespace GaussianFoundations.Statement

open Complex ComplexConjugate

def factorAtInfinity (a : ℝ → ℂ) (s : ℂ) : ℂ :=
  exp (∫ ξ in Set.Ioi (0 : ℝ), a ξ * ((s - 1) * exp (-ξ) + (exp (-s * ξ) - exp (-ξ)) / ξ) / (1 - exp (-2 * ξ)))

def factorAt (a : ℝ → ℂ) (p : ℕ) (s : ℂ) : ℂ :=
  exp (∑' j : ℕ+, a ((j : ℕ) * Real.log p) / (j : ℕ) * (p : ℂ) ^ (-((j : ℕ) : ℂ) * s))

structure IsLFunction {n : ℕ} (U : ℕ → Matrix (Fin n) (Fin n) ℂ) (N r : ℕ) (F : ℂ → ℂ) : Prop where
  hasProd (s : ℂ) : 1 < s.re →
    HasProd (fun p : {p : ℕ // p.Prime ∧ N ≤ p} => (1 - (p.1 : ℂ) ^ (-s) • U p.1).det⁻¹) (F s / (s - 1) ^ r)
  holomorphic : DifferentiableOn ℂ F {s | 0 < s.re}
  riemann (s : ℂ) : 0 < s.re → F s = 0 → s.re = 1 / 2
  completed : ∃ (a : ℝ → ℂ) (Q : ℝ) (ε : ℂ) (Λ : ℂ → ℂ), Measurable a ∧ (∀ ξ, ‖a ξ‖ ≤ n) ∧ 0 < Q ∧ ‖ε‖ = 1 ∧
    (∀ s : ℂ, 0 < s.re → Λ s = s ^ r * Q ^ s * factorAtInfinity a s * (∏ p ∈ N.primesBelow, factorAt a p s) * F s) ∧
    Differentiable ℂ Λ ∧ (∀ δ > (0 : ℝ), ∃ C : ℝ, ∀ s, ‖Λ s‖ ≤ C * Real.exp (‖s‖ ^ (1 + δ))) ∧
    ∀ s, Λ s = ε * conj (Λ (1 - conj s))

def HasLFunctions {G : Type*} [Group G] [TopologicalSpace G] (N : ℕ) (g : ℕ → G) : Prop :=
  ∀ (n : ℕ) (π : G →ₜ* Matrix (Fin n) (Fin n) ℂ),
    ∃ F, IsLFunction (fun p => π (g p)) N (Module.finrank ℂ ↥(⨅ x, LinearMap.ker (π x - 1).toLin')) F

end GaussianFoundations.Statement

end
end

section
new_file
set_option maxSynthPendingDepth 1

noncomputable section

namespace GaussianFoundations.Flag

open MeasureTheory Set Filter Topology
variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
variable {y z : Flag α} {S T : Set ℝ} {φ : ℝ → ℝ} {a b s t : ℝ} {P : α → Prop}

def IsFinite (y : Flag α) : Prop := (range y).Finite

end GaussianFoundations.Flag

end
end

section
new_file
set_option maxSynthPendingDepth 1

noncomputable section

namespace Maass

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology
variable {L L' : Lin} {ι κ : Type} [Finite ι] [Finite κ] {I : Sort*} {J T : Type*}

section Ranked

variable [Ranked L] [Complete L] [Ranked L'] [Complete L']

instance completeLatticeSub : CompleteLattice (L.Sub ι) where
  __ := (inferInstance : Lattice (L.Sub ι))
  __ := (inferInstance : BoundedOrder (L.Sub ι))
  sSup s := GaussianFoundations.Flag.lub fun X : s => X.1
  sInf s := GaussianFoundations.Flag.glb fun X : s => X.1
  isLUB_sSup s := ⟨fun X m => GaussianFoundations.Flag.le_lub (fun X : s => X.1) ⟨X, m⟩, fun _ h => GaussianFoundations.Flag.lub_le fun X => h X.2⟩
  isGLB_sInf s := ⟨fun X m => GaussianFoundations.Flag.glb_le (fun X : s => X.1) ⟨X, m⟩, fun _ h => GaussianFoundations.Flag.le_glb fun X => h X.2⟩

end Ranked

end Maass

end
end

section
new_file
set_option maxSynthPendingDepth 1
attribute [-instance] instCommRingAdicCompletion instSemiringAdicCompletion instFieldAdicCompletion instCommSemiringAdicCompletion instValuedAdicCompletionWithZeroMultiplicativeInt
attribute [-instance] GeneralLinearForms.RamanujanBridge.Ops.toNeg GeneralLinearForms.RamanujanBridge.Ops.toOne GeneralLinearForms.RamanujanBridge.Ops.toZero
attribute [-instance] GeneralLinearForms.RamanujanBridge.ofRing
attribute [-instance] TotallyRealModularity.FontaineLaffaille.h.instNeZeroNat_functoriality
attribute [-instance] GeneralLinearForms.CompletedLFunctionComparison.ofGroup

noncomputable section

namespace GaussianFoundations.Points

open Filter Topology
open scoped Pointwise
variable (k : Type) [Field k] {ι κ μ : Type} {V : Type} [AddCommGroup V] {L : Lin}

class Ground extends IsAlgClosed k where
  i : k
  i_sq : i ^ 2 = -1
  two_ne : (2 : k) ≠ 0

def IsGraph (G : L.Sub (Unit ⊕ Unit)) (f : L.M → L.M) : Prop := ∀ x, x ∈ G ↔ x (.inr ()) = f (x (.inl ()))

class Scalars (L : Lin) [World L] [Module k L.M] : Prop where
  graph (a : k) : ∃ G : L.Sub (Unit ⊕ Unit), IsGraph G (a • ·) ∧ Neutral G ∧ On ∅ G

def curve : WeierstrassCurve.Affine k := ⟨0, 0, 0, -1, 0⟩

def M : Type := (curve k).Point

open Classical in
instance instAddCommGroupM : AddCommGroup (M k) := inferInstanceAs (AddCommGroup (curve k).Point)

variable {k}

def coord : M k → Fin 4 → k
  | .zero => ![0, 0, 1, 0]
  | .some x y _ => ![1, x, x ^ 2, y]

def line (p : M k) : Submodule k (Fin 4 → k) := k ∙ coord p

def act [Module k V] (f : Matrix κ ι k) (x : ι → V) (a : κ) : V := ∑ᶠ i, f a i • x i

structure IsBundle (E : M k → Submodule k (ι → k)) : Prop where
  rank_eq (p q) : Module.finrank k (E p) = Module.finrank k (E q)
  algebraic : ∃ (d n : ℕ) (A : Matrix (Fin n) ι (MvPolynomial (Fin 4) k)), (∀ a i, (A a i).IsHomogeneous d) ∧
    ∀ p v, v ∈ E p ↔ act (A.map (MvPolynomial.eval (coord p))) v = 0

variable (k) in
structure Point (L : Lin) [Module k L.M] where
  pull {ι : Type} [Finite ι] (E : M k → Submodule k (ι → k)) : L.Sub ι
  junk {ι : Type} [Finite ι] {E : M k → Submodule k (ι → k)} : ¬IsBundle E → pull E = ⊥
  top : pull (ι := Unit) (fun _ => ⊤) = ⊤
  prod {ι κ : Type} [Finite ι] [Finite κ] {E F} {G : M k → Submodule k (ι ⊕ κ → k)} : IsBundle E → IsBundle F →
    (∀ p v, v ∈ G p ↔ v ∘ .inl ∈ E p ∧ v ∘ .inr ∈ F p) → pull G = (pull E).prod (pull F)
  image {ι κ : Type} [Finite ι] [Finite κ] (f : Matrix κ ι k) {E : M k → Submodule k (ι → k)} {F : M k → Submodule k (κ → k)} :
    IsBundle E → IsBundle F → (∀ p, act f '' (E p : Set (ι → k)) = F p) → act f '' (pull E : Set (ι → L.M)) = pull F
  kernel {ι κ : Type} [Finite ι] [Finite κ] (f : Matrix κ ι k) {E F} : IsBundle E → IsBundle F →
    (∀ p (v : ι → k), v ∈ F p ↔ v ∈ E p ∧ act f v = 0) → ∀ x : ι → L.M, x ∈ pull F ↔ x ∈ pull E ∧ act f x = 0

def mixed (X : Set (ι → V)) (Y : Set (κ → V)) : Set (ι × κ → V) :=
  {x : ι × κ → V | ∀ b, (fun a => x (a, b)) ∈ X} + {y : ι × κ → V | ∀ a, (fun b => y (a, b)) ∈ Y}

structure Presentation (E : M k → Submodule k (μ → k)) where
  (ι κ : Type)
  [finite₁ : Finite ι]
  [finite₂ : Finite κ]
  E₁ : M k → Submodule k (ι → k)
  E₂ : M k → Submodule k (κ → k)
  f : Matrix (ι × κ) μ k
  bundle : IsBundle E
  bundle₁ : IsBundle E₁
  bundle₂ : IsBundle E₂
  mem (p q v) : v ∈ E (p + q) ↔ act f v ∈ mixed (E₁ p) (E₂ q)

attribute [instance] Presentation.finite₁ Presentation.finite₂

namespace Point

variable [Module k L.M]

instance instCoeFunForallForallFiniteForallForallMSubmoduleForallSub : CoeFun (Point k L) fun _ => ∀ {ι : Type} [Finite ι], (M k → Submodule k (ι → k)) → L.Sub ι := ⟨fun P => @pull _ _ _ _ P⟩

def HasCoords (P : Point k L) (x y : AddMonoid.End L.M) : Prop := ∀ v, v ∈ P line ↔ ∃ w, v = ![w, x w, x (x w), y w]

def IsTurn [Ground k] (P Q : Point k L) : Prop := ∀ v, v ∈ P line ↔ ![v 0, -v 1, v 2, (Ground.i : k) • v 3] ∈ Q line

structure IsSum [Sited L] (P Q R : Point k L) : Prop where
  indep : Indep (P line) (Q line)
  mem {μ : Type} [Finite μ] {E : M k → Submodule k (μ → k)} (e : Presentation E) (x) :
    x ∈ R E ↔ act e.f x ∈ mixed (P e.E₁) (Q e.E₂)

variable [Ranked L] [Degrees L] (P : Point k L)

structure Over (K : Class L) : Prop where
  mem {ι : Type} [Finite ι] (E : M k → Submodule k (ι → k)) : K (P E)
  bdl : Bdl (P line)

def naive : ℝ := ht (P line) / 2

def tateHeightQuotient (r : ℕ) : ℝ := ht (P fun p => line (2 ^ r • p)) / 2 / 4 ^ r

def canonical : ℝ := limUnder atTop P.tateHeightQuotient

end Point

end GaussianFoundations.Points

end
end

section
new_file
set_option maxSynthPendingDepth 1
attribute [-instance] instCommRingAdicCompletion instSemiringAdicCompletion instFieldAdicCompletion instCommSemiringAdicCompletion instValuedAdicCompletionWithZeroMultiplicativeInt
attribute [-instance] GeneralLinearForms.RamanujanBridge.ofRing
attribute [-instance] GeneralLinearForms.CompletedLFunctionComparison.ofGroup
attribute [-instance] GaussianFoundations.World.toComplete
attribute [-instance] GaussianFoundations.Class.instCompleteLattice
attribute [-instance] Maass.completeLatticeSub

noncomputable section

namespace GaussianFoundations.Points

open Equiv Filter MeasureTheory ProbabilityTheory
variable (L : Lin) [World L]

structure HardFlag (C : ℝ) (n : ℕ) where
  R : ℕ
  le : n ≤ R
  H : Perm (Fin R) → L.Sub Unit
  const (π) : Neutral (H π)
  direct : ∑ π, rk (H π) = 1
  proj : Perm (Fin R) → L.M →+ L.M
  proj_mem (π x) : (fun _ => proj π x) ∈ H π
  sum_proj (x) : ∑ π, proj π x = x
  F : Flag (L.Sub Unit)
  const_F (u) : Neutral (F u)
  finite : F.IsFinite
  levels : F.LawSupportedIn (.Icc 0 1)
  bits (A B : Flag (L.Sub (Fin R → Bool))) : (∀ u, A u = (F u).pow _) →
    (∀ u x, x ∈ A u ↔ (fun b => ∑ π, proj π (x (b ∘ π))) ∈ B u) → Flag.d2 A B / √(2 ^ R) ≤ C / √n
  lowers (i j u) : ∀ x ∈ F u, (fun _ => ∑ π with π i = j, proj π (x ())) ∈ F (u - C / √R)
  gap (Φ : (Perm (Fin R) → ℝ) → Flag (L.Sub Unit)) : (∀ f u, Φ f u = Finset.sup {π | u ≤ f π} H) →
    let f (ξ : Bool × Fin R × Fin n → ℝ) (π : Perm (Fin R)) := (∑ i, ∑ a, ξ (false, i, a) * ξ (true, π i, a)) / √R
    √n / C ≤ ∫ ξ, (-Flag.pair F (Φ (f ξ)) - Flag.pair F (Φ (-f ξ))) ∂.pi fun _ => gaussianReal 0 1

def Hard : Prop := ∃ C > 0, ∀ᶠ n in atTop, Nonempty (HardFlag L C n)

end GaussianFoundations.Points

end
end

section
new_file
set_option maxSynthPendingDepth 1
attribute [-instance] instCommRingAdicCompletion instSemiringAdicCompletion instFieldAdicCompletion instCommSemiringAdicCompletion instValuedAdicCompletionWithZeroMultiplicativeInt
attribute [-instance] GeneralLinearForms.RamanujanBridge.ofRing
attribute [-instance] TotallyRealModularity.FontaineLaffaille.h.instNeZeroNat_functoriality
attribute [-instance] GeneralLinearForms.CompletedLFunctionComparison.Grp.toMul
attribute [-instance] GeneralLinearForms.CompletedLFunctionComparison.ofGroup

noncomputable section

namespace GaussianFoundations.Points

open Filter Topology Integers Sheaf ComplexConjugate
open Complex (I)
open scoped InnerProductSpace
variable (k : Type) [Field k] [Ground k] {L : Lin} [World L] [Module k L.M] {Θ : Integers.Theta L} {Z : Flow} (N : Cover Θ Z)
  (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}

def rational : Set (Point k L) := {P | P.Over N.field.toClass}

structure H1 where
  complete : CompleteSpace H
  cls : Point k L → H
  dense : Dense (Submodule.span ℂ (cls '' rational k N) : Set H)
  height {P Q R} : P ∈ rational k N → Q ∈ rational k N → P.IsSum Q R → R.canonical = P.canonical + Q.canonical + 2 * (⟪cls P, cls Q⟫_ℂ).re
  sum {P Q R} : P ∈ rational k N → Q ∈ rational k N → P.IsSum Q R → cls R = cls P + cls Q
  turn {P Q} : P ∈ rational k N → P.IsTurn Q → cls Q = I • cls P
  copy {P} {Q : Point k L} (g) : P ∈ rational k N → Q line = perm g (P line) → cls Q = cls P
  U : Z → H ≃ₗᵢ[ℂ] H
  U_mul (z z' v) : U (z * z') v = U z' (U z v)
  continuous (v) : Continuous fun z => U z v
  translate {P} {Q : Point k L} (z) : P ∈ rational k N → Q line = N.act z (P line) → cls Q = √(Z.exp z) • U z (cls P)

structure RationalPointsTheorem : Prop where
  ext {P Q : Point k L} : P line = Q line → P = Q
  pair {x y : AddMonoid.End L.M} {X Y} : Commute x y → y ^ 2 = x ^ 3 - x → IsGraph X x → IsGraph Y y →
    N.field X → N.field Y → Bdl X → Bdl Y → ∃ P ∈ rational k N, P.HasCoords x y
  sum {P Q} : P ∈ rational k N → Q ∈ rational k N → Indep (P line) (Q line) → ∃! R, R ∈ rational k N ∧ P.IsSum Q R
  turn {P} : P ∈ rational k N → ∃ Q ∈ rational k N, P.IsTurn Q
  copy {P} (g) : P ∈ rational k N → ∃ Q ∈ rational k N, Q line = perm g (P line)
  translate {P} (z) : P ∈ rational k N → ∃ Q ∈ rational k N, Q line = N.act z (P line)
  tate {P} : P ∈ rational k N → Tendsto P.tateHeightQuotient atTop (𝓝 P.canonical)
  exists_H1 : ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H), Nonempty (H1 k N H)

variable (Z) in
structure Irrep where
  n : ℕ
  t : ℝ
  ρ : Z.ker →ₜ* Matrix (Fin n) (Fin n) ℂ
  pos : 0 < n
  unitary (g) : star (ρ g) * ρ g = 1
  irreducible (A) : (∀ g, Commute A (ρ g)) → ∃ c : ℂ, A = c • 1

def Irrep.phase (π : Irrep Z) (z : Z) : Matrix (Fin π.n) (Fin π.n) ℂ := π.ρ ⟨Z.phase z, Z.pos_phase z⟩

def Irrep.matrix (π : Irrep Z) (z : Z) : Matrix (Fin π.n) (Fin π.n) ℂ := Complex.exp (π.t * Z.pos z * I) • π.phase z

def Irrep.IsConjugate (π π' : Irrep Z) : Prop := ∀ z, (π'.matrix z).trace = conj (π.matrix z).trace

section

variable [Sheaves L] [Places L]

structure IsFrobenius (Fr : ℕ → Z) : Prop where
  pos (p) : Z.pos (Fr p) = Real.log p
  likely : Tendsto (fun p => placesOver Θ.primes p {v | ¬∃ u ∈ N.act.periods v, IsConj (Fr p) u}) cofinite (𝓝 0)

def HasOrder (π : Irrep Z) (m : ℕ) : Prop := ∃ Fr p₀ r F, IsFrobenius N Fr ∧ Statement.IsLFunction (fun p => π.phase (Fr p)) p₀ r F ∧
  analyticOrderAt F (1 / 2 - π.t * I) = m

end

structure CurveOf where
  L' : Lin
  [world : World L']
  [sheaves : Sheaves L']
  [places : Places L']
  [module : Module k L'.M]
  φ : Ext L L'
  keeps : φ.KeepsSlopes
  scalars (a : k) {G} : IsGraph G (a • ·) → IsGraph (φ G) (a • ·)
  c : Curve L' Z
  swaps : c.C.HasSwaps
  const {ι : Type} [Finite ι] {X : L.Sub ι} : Neutral X → c.C (φ X)
  A : Z → L.Sub Unit
  field : fieldOf A = N.field
  act_A (u z) : N.act u (A z) = A (z * u)
  code (z) : c.A z = φ (A z)

attribute [instance] CurveOf.world CurveOf.sheaves CurveOf.places CurveOf.module

variable {k N H}

def CurveOf.sections (C : CurveOf k N) (e : Presentation (line (k := k))) (g : Equiv.Perm Site) (P Q : Fin n → Point k L) (w w' : ℕ) :
    Set (Fin w × Fin w' × (Fin n → Fin 4) → C.L'.M) :=
  {x | ∀ j s, (fun p : (Fin w × e.ι) × Fin w' × e.κ => act e.f (fun a => x (p.1.1, p.2.1, Function.update s j a)) (p.1.2, p.2.2)) ∈
    mixed (C.c.σ.Γ w (sheaf (C.φ (P j e.E₁)))) (perm g (C.c.σ.Γ w' (sheaf (C.φ (Q j e.E₂)))))}

namespace H1

variable (h : H1 k N H)

def copies (π : Irrep Z) : Set (Fin π.n → H) := {v | ∀ z a, h.U z (v a) = ∑ b, π.matrix z a b • v b}

def mult (π : Irrep Z) : Cardinal := Module.rank ℂ (Submodule.span ℂ (h.copies π))

def part (π : Irrep Z) : Submodule ℂ H := .span ℂ (⋃ v ∈ h.copies π, Set.range v)

def eigen (s : ℂ) : Cardinal := Module.rank ℂ (Submodule.span ℂ {v : H | ∀ z, √(Z.exp z) • h.U z v = Complex.exp (s * Z.pos z) • v})

structure Sharp (P : ℕ → Point k L) (u : H) : Prop where
  mem (r) : P r ∈ rational k N
  cls : Tendsto (fun r => h.cls (P r)) (hyperfilter ℕ) (𝓝 u)
  naive : Tendsto (fun r => (P r).naive) (hyperfilter ℕ) (𝓝 (‖u‖ ^ 2))

structure SharpOn (S : Set Site) (P : ℕ → Fin n → Point k L) (u : Fin n → H) : Prop where
  sharp (j) : h.Sharp (P · j) (u j)
  on (r j) : On S (P r j line)
  indep (r) : Pairwise fun j l => Indep (P r j line) (P r l line)

structure IsCup (ω : H →ₗ[ℂ] H →ₗ[ℂ] ℂ) (ε : ℝ) : Prop where
  sign : ε = 1 ∨ ε = -1
  alternating (v) : ω v v = 0
  volume (C : CurveOf k N) (e) {S : Set Site} {g : Equiv.Perm Site} {n} {P Q} {u v : Fin n → H} :
    S.Countable → C.c.σ.sites ⊆ S → Disjoint S (g '' S) → h.SharpOn (S \ C.c.σ.sites) P u → h.SharpOn (S \ C.c.σ.sites) Q v →
    ∃ w₀ : ℕ, ∀ w ≥ w₀, ∀ w' ≥ w₀, ∃ X : ℕ → C.L'.Sub (Fin w × Fin w' × (Fin n → Fin 4)), (∀ r, X r = C.sections e g (P r) (Q r) w w') ∧
      Tendsto (fun r => rk (X r)) (hyperfilter ℕ) (𝓝 ((w - 2 * ∑ j, ‖u j‖ ^ 2) * (w' - 2 * ∑ j, ‖v j‖ ^ 2) -
        4 * ∑ j, ∑ l, (⟪u j, u l⟫_ℂ * ⟪v l, v j⟫_ℂ + ε * conj (ω (u j) (u l)) * ω (v j) (v l)).re))

def PairsSpan : Prop := Dense (Submodule.span ℂ (h.cls '' {P ∈ rational k N | ∃ x y, Commute x y ∧ y ^ 2 = x ^ 3 - x ∧ P.HasCoords x y}) : Set H)

variable [Sheaves L] [Places L]

structure TheoremB : Prop where
  discrete : Dense ((⨆ π, h.part π : Submodule ℂ H) : Set H)
  order (π) : ∃! m, HasOrder N π m
  le {π m} : HasOrder N π m → h.mult π ≤ m
  zeta (s) : h.eigen s ≤ analyticOrderNatAt completedRiemannZeta s

structure RationalPointsDuality : Prop where
  curve : Nonempty (CurveOf k N)
  sharp (u) : ∃ P, h.Sharp P u
  exists_cup : ∃ ω ε, h.IsCup ω ε
  unique {ω ε ω' ε'} : h.IsCup ω ε → h.IsCup ω' ε' → ∃ a : ℂ, ‖a‖ = 1 ∧ ω' = a • ω
  translate {ω ε} : h.IsCup ω ε → ∀ z u v, ω (√(Z.exp z) • h.U z u) (√(Z.exp z) • h.U z v) = Z.exp z * ω u v
  star {ω ε} : h.IsCup ω ε → ∃ J : H →ₗ⋆[ℂ] H, (∀ u v, ω u v = ⟪J u, v⟫_ℂ) ∧ (∀ u, ‖J u‖ ≤ ‖u‖) ∧ (∀ z u, J (h.U z u) = h.U z (J u)) ∧
    ∀ (π π' : Irrep Z) m, π.IsConjugate π' → HasOrder N π m → h.mult π = m → h.mult π' = m →
      (0 < m → ε = 1) ∧ ∀ u ∈ h.part π ⊔ h.part π', ‖J u‖ = ‖u‖ ∧ J (J u) = -u

structure ZerosArePoints₂ : Prop where
  eq {π m} : HasOrder N π m → h.mult π = m
  zeta (s) : h.eigen s = analyticOrderNatAt completedRiemannZeta s
  quaternions {ω ε} : h.IsCup ω ε → ∃ J : H ≃ₗᵢ⋆[ℂ] H, (∀ u v, ω u v = ⟪J u, v⟫_ℂ) ∧ ∀ u, J (J u) = -u

end H1

def ScalarsExist : Prop := ∀ (L : Lin) [World L] [Integers.Large L], Nonempty (Integers.Theta L) → (∃ x : L.M, 2 • x ≠ 0) →
  ∃ (k : Type) (_ : Field k) (_ : Ground k) (_ : Module k L.M), Scalars k L

def PointsAreZeros : Prop := ScalarsExist ∧
  ∀ (k : Type) [Field k] [Ground k] (L : Lin) [World L] [Sheaves L] [Places L] [Integers.Large L] [Module k L.M] [Scalars k L]
    (Θ : Integers.Theta L) (Z : Flow) (N : Cover Θ Z), Z.Lie → RationalPointsTheorem k N ∧
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (h : H1 k N H), h.PairsSpan ∧ h.TheoremB ∧ h.RationalPointsDuality

def ZerosArePoints : Prop :=
  ∀ (k : Type) [Field k] [Ground k] [CharZero k] (L : Lin) [World L] [Sheaves L] [Places L] [Integers.Large L] [Module k L.M] [Scalars k L]
    (Θ : Integers.Theta L) (Z : Flow) (N : Cover Θ Z), Z.Lie → Hard L →
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (h : H1 k N H), h.ZerosArePoints₂

end GaussianFoundations.Points

end
end

section
new_file
set_option maxSynthPendingDepth 1

namespace GaussianFoundations.Points

def IsExample (L : Lin) [World L] : Prop := ∃ (_ : Sheaves L) (_ : Places L) (_ : Integers.Large L) (k : Type) (_ : Field k) (_ : Ground k)
  (_ : CharZero k) (_ : Module k L.M) (_ : Scalars k L) (Θ : Integers.Theta L) (Z : Flow) (N : Integers.Cover Θ Z), Z.Lie ∧ N.field = Θ.field

def HardExampleExists : Prop := ∃ (L : Lin) (_ : World L), IsExample L ∧ Hard L

end GaussianFoundations.Points

end

section
new_file

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.Zeros

open GaussianFoundations GaussianFoundations.Points GaussianFoundations.Integers

def PresentationsExist : Prop := ∀ (k : Type) [Field k] [Ground k],
  ((∀ (μ : Type) [Finite μ] (E : M k → Submodule k (μ → k)), IsBundle E → Nonempty (Presentation E)) ∧ Nonempty (Presentation (line (k := k)))) ∧
  ∀ (L : Lin) [World L] [Sheaves L] [Places L] [Large L] [Module k L.M] [Scalars k L] (Θ : Integers.Theta L) (Z : Flow) (N : Cover Θ Z), Z.Lie →
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (h : H1 k N H) (C : CurveOf k N), ∃ (S : Set Site) (g : Equiv.Perm Site),
      S.Countable ∧ C.c.σ.sites ⊆ S ∧ Disjoint S (g '' S) ∧ ∀ (n : ℕ) (u : Fin n → H), ∃ P, h.SharpOn (S \ C.c.σ.sites) P u

end MainClauses.ArithmeticGeometry.Zeros

end

section
attribute [-instance] instCommRingAdicCompletion instSemiringAdicCompletion instFieldAdicCompletion instCommSemiringAdicCompletion instValuedAdicCompletionWithZeroMultiplicativeInt
attribute [-instance] GeneralLinearForms.RamanujanBridge.ofRing
attribute [-instance] GeneralLinearForms.CompletedLFunctionComparison.Grp.toInv GeneralLinearForms.CompletedLFunctionComparison.Grp.toMul GeneralLinearForms.CompletedLFunctionComparison.Grp.toOne
attribute [-instance] GeneralLinearForms.CompletedLFunctionComparison.ofGroup
set_option autoImplicit false
noncomputable section
namespace GaussianFoundations.Statement
open CategoryTheory Limits MonoidalCategory MeasureTheory

class Numbers (C : Type) where
  rank : C → ℝ
  degree : C → ℝ
  slopes : C → Measure ℝ

export Numbers (rank degree slopes)

variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [Numbers C] {W : C}

def IsBundle (E : C) : Prop := ∀ T : Subobject E, rank (T : C) = 0 → T = ⊥

def IsSubbundle (Y : Subobject W) : Prop := IsBundle (cokernel Y.arrow)

def IsConstant (E : C) : Prop := IsBundle E ∧ ∀ᵐ s ∂slopes E, s = 0

variable (C) in
class Rules [SymmetricCategory C] : Prop where
  rank_nonneg (E : C) : 0 ≤ rank E
  rank_add {S : ShortComplex C} : S.ShortExact → rank S.X₂ = rank S.X₁ + rank S.X₃
  degree_add {S : ShortComplex C} : S.ShortExact → degree S.X₂ = degree S.X₁ + degree S.X₃
  length_pos {E : C} : rank E = 0 → ¬IsZero E → 0 < degree E
  exists_torsion (E : C) : ∃ T, IsGreatest {T : Subobject E | rank (T : C) = 0} T
  right_exact (E : C) : PreservesFiniteColimits (tensorLeft E)
  left_exact {E : C} : IsBundle E → PreservesFiniteLimits (tensorLeft E)
  bundle_unit : IsBundle (𝟙_ C)
  bundle_tensor {E F : C} : IsBundle E → IsBundle F → IsBundle (E ⊗ F)
  rank_tensor {E : C} (F : C) : IsBundle E → rank (E ⊗ F) = rank E * rank F
  degree_tensor {E : C} (F : C) : IsBundle E → degree (E ⊗ F) = rank E * degree F + rank F * degree E
  slopes_mass {E : C} : IsBundle E → slopes E .univ = .ofReal (rank E)
  slopes_moment {E : C} : IsBundle E → Integrable id (slopes E) ∧ ∫ s, s ∂slopes E = degree E
  slopes_max {E : C} (w : ℝ) : IsBundle E →
    IsGreatest (.range fun Y : Subobject E => degree (Y : C) + w * rank (Y : C)) (∫ s, max (s + w) 0 ∂slopes E)
  slopes_tensor {E F : C} : IsBundle E → IsBundle F → slopes (E ⊗ F) = slopes E ∗ slopes F
  exists_constant {r : ℝ} : 0 ≤ r → ∃ E : C, IsConstant E ∧ rank E = r

def twist (I : Subobject (𝟙_ C)) (Y : Subobject W) : Subobject W := imageSubobject ((I.arrow ⊗ₘ Y.arrow) ≫ (λ_ W).hom)

variable (C) in
structure Twists (P : Type) where
  O : P → ℝ → Subobject (𝟙_ C)
  length (p) {Δ} : 0 < Δ → rank (cokernel (O p Δ).arrow) = 0 ∧ degree (cokernel (O p Δ).arrow) = Δ
  add (p) {Δ Δ'} : 0 < Δ → 0 < Δ' → twist (O p Δ) (O p Δ') = O p (Δ + Δ')
  sup {p q Δ Δ'} : p ≠ q → 0 < Δ → 0 < Δ' → O p Δ ⊔ O q Δ' = ⊤

def height (Y : Subobject W) : ℝ := -degree (Y : C)

def distance (Y Y' : Subobject W) : ℝ := rank ((Y ⊔ Y' : Subobject W) : C) - rank ((Y ⊓ Y' : Subobject W) : C)

def Twists.distance {P : Type} (τ : Twists C P) (p : P) (Δ : ℝ) (Y Y' : Subobject W) : ℝ :=
  let X := Y ⊔ twist (τ.O p Δ) ⊤
  let X' := Y' ⊔ twist (τ.O p Δ) ⊤
  (degree ((X ⊔ X' : Subobject W) : C) - degree ((X ⊓ X' : Subobject W) : C)) / Δ

end GaussianFoundations.Statement

end
end

section
attribute [-instance] instCommRingAdicCompletion instSemiringAdicCompletion instFieldAdicCompletion instCommSemiringAdicCompletion instValuedAdicCompletionWithZeroMultiplicativeInt
attribute [-instance] GeneralLinearForms.RamanujanBridge.ofRing
attribute [-instance] GeneralLinearForms.CompletedLFunctionComparison.Grp.toInv GeneralLinearForms.CompletedLFunctionComparison.Grp.toMul GeneralLinearForms.CompletedLFunctionComparison.Grp.toOne
attribute [-instance] GeneralLinearForms.CompletedLFunctionComparison.ofGroup
set_option autoImplicit false
noncomputable section
namespace GaussianFoundations
open Filter Topology
variable {Z : Flow}


def Primes.Independent (π : Primes Z) : Prop := ∀ p q (m n : ℕ), 0 < m → π.cls p ^ m = π.cls q ^ n → p = q

def Primes.Weil (π : Primes Z) (ψ : Z → ℝ) : Prop := ∃ C, ∀ᶠ z in comap Z.pos atTop,
  ∑' p, Z.pos (π.cls p) * ∫ σ, Z.exp σ * ψ σ * ψ (σ * (π.cls p * z⁻¹)) ≤ (∫ σ, ψ σ) ^ 2 * Z.exp z + C * √(Z.exp z)


def Primes.WeilInequality (π : Primes Z) : Prop := ∀ V ∈ 𝓝 (1 : Z), ∃ ψ : Z → ℝ, Continuous ψ ∧ HasCompactSupport ψ ∧ 0 ≤ ψ ∧
  tsupport ψ ⊆ V ∧ 0 < ∫ σ, ψ σ ∧ ∫ σ, Z.exp σ * ψ σ = ∫ σ, ψ σ ∧ π.Weil ψ


end GaussianFoundations
end
end

section
attribute [-instance] instCommRingAdicCompletion instSemiringAdicCompletion instFieldAdicCompletion instCommSemiringAdicCompletion instValuedAdicCompletionWithZeroMultiplicativeInt
attribute [-instance] GeneralLinearForms.RamanujanBridge.ofRing
attribute [-instance] GeneralLinearForms.CompletedLFunctionComparison.Grp.toInv GeneralLinearForms.CompletedLFunctionComparison.Grp.toMul GeneralLinearForms.CompletedLFunctionComparison.Grp.toOne
attribute [-instance] GeneralLinearForms.CompletedLFunctionComparison.ofGroup
set_option autoImplicit false
/- PHASE 6 CORE-ONLY SUPPLEMENT - NOT PART OF THE PINNED ORIGINAL CHALLENGE.
Source repository: ghgit/gln-gaussian-core
Base commit: 72f39a6adb58827fabdda2243c1a9d2ece2d7a04b9fbef7eb70427f0d835bd1e
Source file: GaussianModel/Foundations/CategoriesAndStructures/Defs.lean
Source SHA256: 7e70bd3e121483463f7931dfe7d327cdb270e5468d5efc1c6f8c4d7b4f2f7340
Exact context: lines 4-7 and namespace end line 33.
Included declaration slices: GaussianFoundations.Statement.IsCode:9-18, GaussianFoundations.Statement.IsLipschitz:19-21, GaussianFoundations.Statement.IsFaithful:22-23, GaussianFoundations.Statement.HasCode:24-27, GaussianFoundations.Statement.CategoriesGiveWeil:28-32.
Original Challenge lacks CategoriesGiveWeil; no statement is hand-restated.
-/

namespace GaussianFoundations.Statement
open CategoryTheory Filter
variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [Numbers C] {Z : Flow} (π : Primes Z) (τ : Twists C π.P)
  {W : C} (A : Z → Subobject W)

structure IsCode : Prop where
  constant : IsConstant W
  rank_one : rank W = 1
  subbundle (z) : IsSubbundle (A z)
  continuous : ∀ ε > 0, ∃ δ > 0, ∀ z z', dist z z' < δ → distance (A z) (A z') < ε
  height_le : ∃ c, ∀ z, height (A z) ≤ c * Z.exp z
  congruent : ∀ ε > 0, ∃ h > 0, ∀ᶠ p in cofinite, ∀ z,
    τ.distance p (h * Z.exp z * Z.pos (π.cls p)) (A (z * π.cls p)) (A z) ≤ ε
  exists_ne : ∃ z z', A z ≠ A z'

def IsLipschitz : Prop := ∃ c, ∀ h > 0, ∀ᶠ p in cofinite, ∀ z, ∀ j ≥ (1 : ℕ),
  τ.distance p (h * Z.exp z * Z.pos (π.cls p)) (A (z * π.cls p ^ j)) (A z) ≤ c * h

def IsFaithful : Prop := ∀ u, Z.pos u = 0 → (∀ z, A (z * u) = A z) → u = 1

def HasCode : Prop :=
  ∃ (C : Type) (_ : SmallCategory C) (_ : Abelian C) (_ : MonoidalCategory C) (_ : SymmetricCategory C) (_ : Numbers C) (_ : Rules C)
    (τ : Twists C π.P) (W : C) (A : Z → Subobject W), IsCode π τ A ∧ IsLipschitz π τ A ∧ IsFaithful A

def CategoriesGiveWeil : Prop :=
  ∀ (C : Type) [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Rules C]
    (Z : Flow) [IsMulCommutative Z] (π : Primes Z) (τ : Twists C π.P) (W : C) (A : Z → Subobject W),
    Z.Lie → π.Independent → IsCode π τ A → IsLipschitz π τ A → IsFaithful A → π.WeilInequality

end GaussianFoundations.Statement

/- END PHASE 6 CORE-ONLY SUPPLEMENT. -/

end

namespace Core
theorem riemann : _root_.RiemannHypothesis := sorry
theorem points : GaussianFoundations.Points.PointsAreZeros ∧ GaussianFoundations.Points.ZerosArePoints ∧ GaussianFoundations.Points.HardExampleExists := sorry
theorem scalars : GaussianFoundations.Points.ScalarsExist := sorry
theorem presentations : MainClauses.ArithmeticGeometry.Zeros.PresentationsExist := sorry
theorem categories : GaussianFoundations.Statement.CategoriesGiveWeil := sorry
end Core
