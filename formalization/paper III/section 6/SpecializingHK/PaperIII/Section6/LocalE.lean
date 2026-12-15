import SpecializingHK.PaperIII.Section3.Local
import SpecializingHK.PaperIII.Section3.KCC
import SpecializingHK.PaperIII.Section3.FamilyKRC
import SpecializingHK.PaperIII.Section3.Uniform
import SpecializingHK.PaperIII.Section3.SchwartzAuxRep
import SpecializingHK.PaperIII.Section4.Transports
import SpecializingHK.PaperI.Section6.RootedFilter
import SpecializingHK.PaperI.Section6.Elements
import SpecializingHK.PaperI.Section6.Germs
import SpecializingHK.PaperI.Section6.FixedRootAmbient
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Paper III, Remark 6.1 (1): local setup, element specialization, and root-conjugation transport

Foundation for Remark 6.1 (1) of paper III, which extends the results of Section 3 to the
number-field base `𝕊_{E,ϖ} = dcl(ϑ, ϖ)` and the class `𝔏_E` (`RootedLocalField P`) with the filter
`𝔉_E` (`largePE P`) of paper I, Section 6.

* **Local indices and filters.** `CharPairE P` is the type of pairs `(T, ψ)` with `T ∈ 𝔏_E` and
  `ψ ∈ Ψ_T`, with cutoff filter `largePPE P` pulled back from `largePE P`. For a formula `α` with the
  root as its first `VF` parameter (`LRVpt.Formula (Fin (1 + n) ⊕ Fin 0)`), `PtsAE P α` and
  `TriplesAE P α` are the pairs `(T, a)` and triples `(T, ψ, a)` with `a ∈ A(T)`, with cutoff filters
  `largePAE P α` and `largeTAE P α`. Every nonarchimedean local field carries an additive character in
  `Ψ_L` (`psi_nonempty`), so both `largePE D.P` and `largePPE D.P` are proper (`largePPE_neBot`).
  Cutoffs along these filters do not depend on the choice of the root `ϑ_T` or of `ψ ∈ Ψ_T`
  (`eventually_largePE_uniform_iff`, `eventually_largePPE_uniform_iff`).
* **Specialization of elements of `VF(𝕊_{E,ϖ})`** (`IsSpecOfE`): the analogue of Section 3's `IsSpecOf`,
  using two-variable quantifier-free formulas `φ(ϑ, y)` supplied by paper I's Lemma 6.2
  (`root_base_spec_1`, `root_base_spec_1_local`, `root_base_spec_2`).
* **Unconditional base `𝕊_ϖ ⊆ 𝕊_{E,ϖ}`** (`pointedBaseOf`): constructs `𝕊_ϖ = dcl(ϖ)` as a
  `PaperBase M` from any `PaperBase M` in a model of `ACVF ∪ {ϖ ∈ 𝔪 \ 0}` without any henselization
  hypothesis, and identifies `settingAt hc S₀ ![y]` with `rootBase hc ϖ y.val`.
* **Root conjugation and transport**: wraps paper I's Lemma 6.1 (2) (`root_conjugate`) and proves
  transport of quantifier-free codes (`VFCode.RealizesIn.transport`), dummy-parameter lifting
  (`VFCode.addDummyParam`), and transport of `Setting.Fun`, `IRep`, `IFn`, `KRCFamily.RepresentsAt`,
  and `KCCFamily.RepresentsAt` along automorphisms of `𝕌` fixing `ϖ`. This allows objects and
  functions over `𝕊_{E,ϖ}` to be viewed as definable families over all roots of `P` over `𝕊_ϖ`,
  represented at every root by the same one-parameter quantifier-free codes.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open DiamondIntegral.Section2 (VF RVInfinity RV)
open DiamondIntegral.Section3 (GammaGroundContext GammaGroundMeasuredVFData)
open DiamondIntegral.Section6 DiamondIntegral.Section7
open FourierSection2 FourierSection3.Bdd

namespace SpecializingHK.PaperIII.Section6

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4
open SpecializingHK.PaperI.Section6
open SpecializingHK.PaperII.Section5 (Psi)
open SpecializingHK.PaperIII.Section3
open SpecializingHK.PaperIII.Section4 (autVF autRV autGamma autMixed IsTransport transportKRC
  transportFn transportKCC)
open SpecializingHK.PaperIII.Section4.TransportsAux

/-! ### Local indices and filters over `𝔏_E` -/

section LocalFilters

/-- **Remark 6.1 (1), complex index `𝔓_E`**: the pairs `(T, ψ)` with `T ∈ 𝔏_E`
(`RootedLocalField P`) and `ψ ∈ Ψ_T`. -/
def CharPairE (P : Polynomial ℤ) : Type 1 :=
  Σ T : RootedLocalField P, ↥(Psi T.toPointedLocalField.carrier)

/-- **Remark 6.1 (1), filter on `𝔓_E`**: pulled back from `𝔉_E = largePE P` along `(T, ψ) ↦ T`. -/
def largePPE (P : Polynomial ℤ) : Filter (CharPairE P) :=
  Filter.comap Sigma.fst (largePE P)

/-- Eventual truth on `CharPairE P` means truth above a single residue-characteristic bound `N`
(independent of the root `T.theta`, the point `T.point`, and the character `ψ`). -/
theorem eventually_largePPE_iff {P : Polynomial ℤ} (Q : CharPairE P → Prop) :
    (∀ᶠ x in largePPE P, Q x) ↔
      ∃ N : ℕ, ∀ x : CharPairE P, N < x.1.toPointedLocalField.p → Q x := by
  refine Iff.trans Filter.eventually_comap ?_
  rw [eventually_largePE_iff]
  constructor
  · rintro ⟨N, hN⟩
    exact ⟨N, fun x hx => hN x.1 hx x rfl⟩
  · rintro ⟨N, hN⟩
    exact ⟨N, fun T hT x hx => hN x (hx ▸ hT)⟩

/-- **Remark 6.1 (1), uniformity in the choice of root**: eventual truth along `largePE P` means
one residue-characteristic bound `N` serves every pointed local field `L` with `p_L > N` and every
root `y ∈ L` of `P`. -/
theorem eventually_largePE_uniform_iff {P : Polynomial ℤ} (Q : RootedLocalField P → Prop) :
    (∀ᶠ T in largePE P, Q T) ↔
      ∃ N : ℕ, ∀ (L : PointedLocalField), N < L.p →
        ∀ (y : L.carrier) (hy : P.eval₂ (Int.castRingHom L.carrier) y = 0),
          Q ⟨L, y, hy⟩ := by
  rw [eventually_largePE_iff]
  constructor
  · rintro ⟨N, hN⟩
    exact ⟨N, fun L hL y hy => hN ⟨L, y, hy⟩ hL⟩
  · rintro ⟨N, hN⟩
    exact ⟨N, fun T hT => hN T.toPointedLocalField hT T.theta T.root_eq⟩

/-- **Remark 6.1 (1), uniformity in the choice of root and character**: eventual truth along
`largePPE P` means one residue-characteristic bound `N` serves every `L` with `p_L > N`, every
root `y ∈ L` of `P`, and every `ψ ∈ Ψ_L`. -/
theorem eventually_largePPE_uniform_iff {P : Polynomial ℤ} (Q : CharPairE P → Prop) :
    (∀ᶠ x in largePPE P, Q x) ↔
      ∃ N : ℕ, ∀ (L : PointedLocalField), N < L.p →
        ∀ (y : L.carrier) (hy : P.eval₂ (Int.castRingHom L.carrier) y = 0)
          (ψ : AddChar L.carrier ℂ) (hψ : ψ ∈ Psi L.carrier),
          Q ⟨⟨L, y, hy⟩, ⟨ψ, hψ⟩⟩ := by
  rw [eventually_largePPE_iff]
  constructor
  · rintro ⟨N, hN⟩
    exact ⟨N, fun L hL y hy ψ hψ => hN ⟨⟨L, y, hy⟩, ⟨ψ, hψ⟩⟩ hL⟩
  · rintro ⟨N, hN⟩
    exact ⟨N, fun x hx => hN x.1.toPointedLocalField hx x.1.theta x.1.root_eq x.2.1 x.2.2⟩

/-- Pulling back a real germ on `𝔏_E` to a complex germ on `𝔓_E`. -/
def toPPE {P : Polynomial ℤ} (g : Filter.Germ (largePE P) ℝ) : Filter.Germ (largePPE P) ℂ :=
  (g.compTendsto Sigma.fst Filter.tendsto_comap).map (fun r : ℝ => (r : ℂ))

theorem toPPE_coe {P : Polynomial ℤ} (f : RootedLocalField P → ℝ) :
    toPPE (f : Filter.Germ (largePE P) ℝ) =
      ((fun x : CharPairE P => (f x.1 : ℂ) : CharPairE P → ℂ) : Filter.Germ (largePPE P) ℂ) := rfl

private def ratExpChar : AddChar ℚ ℂ where
  toFun q := Complex.exp (2 * Real.pi * Complex.I * (q : ℂ))
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by
    simp only [Rat.cast_add, mul_add, Complex.exp_add]

private theorem ratExpChar_eq_one_iff (q : ℚ) :
    ratExpChar q = 1 ↔ q ∈ AddSubgroup.zmultiples (1 : ℚ) := by
  change Complex.exp (2 * Real.pi * Complex.I * (q : ℂ)) = 1 ↔ _
  rw [Complex.exp_eq_one_iff, AddSubgroup.mem_zmultiples_iff]
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hmul : (q : ℂ) * (2 * Real.pi * Complex.I) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
      simpa [mul_comm] using hn
    have hq : (q : ℂ) = (n : ℂ) := mul_right_cancel₀ hpi hmul
    have hq' : q = (n : ℚ) := by exact_mod_cast hq
    simpa [zsmul_eq_mul] using hq'.symm
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hq : q = (n : ℚ) := by simpa [zsmul_eq_mul] using hn.symm
    rw [hq]
    push_cast
    ring

private def circleExpHom : Multiplicative (AddCircle (1 : ℚ)) →* ℂ :=
  (QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℚ))
    (MonoidHom.toAdditive (AddChar.toMonoidHomEquiv ratExpChar))
    (fun q hq => (ratExpChar_eq_one_iff q).mpr hq)).toMultiplicative

private theorem circleExpHom_eq_one_iff (x : AddCircle (1 : ℚ)) :
    circleExpHom (Multiplicative.ofAdd x) = 1 ↔ x = 0 := by
  refine QuotientAddGroup.induction_on x fun q => ?_
  change ratExpChar q = 1 ↔ QuotientAddGroup.mk q = (0 : AddCircle (1 : ℚ))
  rw [ratExpChar_eq_one_iff, QuotientAddGroup.eq_zero_iff]

/-- Every nonarchimedean local field `K` admits an additive character `ψ ∈ Ψ_K` (trivial on `𝔪_K`
and nontrivial on `𝒪_K`). -/
theorem psi_nonempty (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : (Psi K).Nonempty := by
  let Q := K ⧸ mmSub K
  let u : Q := QuotientAddGroup.mk (1 : K)
  have hu : u ≠ 0 := by
    intro h
    have hmem : (1 : K) ∈ maxIdeal K := (QuotientAddGroup.eq_zero_iff (1 : K)).mp h
    have hlt : vL K (1 : K) < 1 := hmem
    rw [map_one] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hu
  let f : K →+ AddCircle (1 : ℚ) := c.comp (QuotientAddGroup.mk' (mmSub K))
  let ψ : AddChar K ℂ := AddChar.toMonoidHomEquiv.symm (circleExpHom.comp f.toMultiplicative)
  refine ⟨ψ, ?_, 1, ?_, ?_⟩
  · intro x hx
    change circleExpHom (Multiplicative.ofAdd (c (QuotientAddGroup.mk x))) = 1
    rw [circleExpHom_eq_one_iff]
    have h0 : (QuotientAddGroup.mk x : Q) = 0 := (QuotientAddGroup.eq_zero_iff x).mpr hx
    rw [h0, map_zero]
  · change vL K (1 : K) ≤ 1
    rw [map_one]
  · intro h1
    change circleExpHom (Multiplicative.ofAdd (c u)) = 1 at h1
    exact hc ((circleExpHom_eq_one_iff (c u)).mp h1)

/-- **Remark 6.1 (1)**: the complex cutoff filter `largePPE D.P` on `𝔓_E` is proper. -/
theorem largePPE_neBot (D : PrimitivePolynomial) : (largePPE D.P).NeBot := by
  refine ⟨fun h => ?_⟩
  have hF : ∀ᶠ _ in largePPE D.P, False := by
    rw [h]
    exact Filter.eventually_bot
  obtain ⟨N, hN⟩ := (eventually_largePPE_iff _).mp hF
  obtain ⟨T, hT⟩ := exists_rootedLocalField_gt D N
  obtain ⟨ψ, hψ⟩ := psi_nonempty T.toPointedLocalField.carrier
  exact hN ⟨T, ⟨ψ, hψ⟩⟩ hT

instance (D : PrimitivePolynomial) : (largePPE D.P).NeBot := largePPE_neBot D

/-- **Remark 6.1 (1), `𝔓_{A,E}`**: the pairs `(T, a)` with `T ∈ 𝔏_E` and `a ∈ A(T)`, for `A ⊆ VFⁿ`
given by a formula `α` whose first `VF` variable is the root `ϑ`. -/
def PtsAE (P : Polynomial ℤ) {n : ℕ} (α : LRVpt.Formula (Fin (1 + n) ⊕ Fin 0)) : Type 1 :=
  {x : Σ T : RootedLocalField P, Fin n → T.toPointedLocalField.carrier //
    x.1.toPointedLocalField.HoldsAt α (Fin.append ![x.1.theta] x.2) Fin.elim0}

/-- The cutoff filter on `PtsAE P α` pulled back from `largePE P`. -/
def largePAE (P : Polynomial ℤ) {n : ℕ} (α : LRVpt.Formula (Fin (1 + n) ⊕ Fin 0)) :
    Filter (PtsAE P α) :=
  Filter.comap (fun x : PtsAE P α => x.1.1) (largePE P)

/-- Eventual truth on `PtsAE P α` means truth above a single residue-characteristic bound `N`
(independent of the root `T.theta` and of `a ∈ A(T)`). -/
theorem eventually_largePAE_iff {P : Polynomial ℤ} {n : ℕ}
    {α : LRVpt.Formula (Fin (1 + n) ⊕ Fin 0)} (Q : PtsAE P α → Prop) :
    (∀ᶠ x in largePAE P α, Q x) ↔
      ∃ N : ℕ, ∀ x : PtsAE P α, N < x.1.1.toPointedLocalField.p → Q x := by
  refine Iff.trans Filter.eventually_comap ?_
  rw [eventually_largePE_iff]
  constructor
  · rintro ⟨N, hN⟩
    exact ⟨N, fun x hx => hN x.1.1 hx x rfl⟩
  · rintro ⟨N, hN⟩
    exact ⟨N, fun T hT x hx => hN x (hx ▸ hT)⟩

/-- `largePAE D.P α` is proper whenever `A(T)` is nonempty for rooted local fields of arbitrarily
large residue characteristic. -/
theorem largePAE_neBot_of_eventually_nonempty (D : PrimitivePolynomial) {n : ℕ}
    {α : LRVpt.Formula (Fin (1 + n) ⊕ Fin 0)}
    (hne : ∀ᶠ T in largePE D.P, ∃ a : Fin n → T.toPointedLocalField.carrier,
      T.toPointedLocalField.HoldsAt α (Fin.append ![T.theta] a) Fin.elim0) :
    (largePAE D.P α).NeBot := by
  refine ⟨fun h => ?_⟩
  have hF : ∀ᶠ _ in largePAE D.P α, False := by
    rw [h]
    exact Filter.eventually_bot
  obtain ⟨N₁, hN₁⟩ := (eventually_largePAE_iff _).mp hF
  obtain ⟨N₂, hN₂⟩ := (eventually_largePE_iff _).mp hne
  obtain ⟨T, hT⟩ := exists_rootedLocalField_gt D (max N₁ N₂)
  obtain ⟨a, ha⟩ := hN₂ T (lt_of_le_of_lt (le_max_right _ _) hT)
  exact hN₁ ⟨⟨T, a⟩, ha⟩ (lt_of_le_of_lt (le_max_left _ _) hT)

/-- **Remark 6.1 (1), triples `(T, ψ, a)`**: `T ∈ 𝔏_E`, `ψ ∈ Ψ_T`, and `a ∈ A(T)`, for `A ⊆ VFⁿ`
given by a formula `α` whose first `VF` variable is the root `ϑ`. -/
def TriplesAE (P : Polynomial ℤ) {n : ℕ} (α : LRVpt.Formula (Fin (1 + n) ⊕ Fin 0)) : Type 1 :=
  {x : Σ y : CharPairE P, Fin n → y.1.toPointedLocalField.carrier //
    x.1.1.toPointedLocalField.HoldsAt α (Fin.append ![x.1.1.theta] x.2) Fin.elim0}

/-- The cutoff filter on `TriplesAE P α` pulled back from `largePE P`. -/
def largeTAE (P : Polynomial ℤ) {n : ℕ} (α : LRVpt.Formula (Fin (1 + n) ⊕ Fin 0)) :
    Filter (TriplesAE P α) :=
  Filter.comap (fun x : TriplesAE P α => x.1.1.1) (largePE P)

/-- Eventual truth on `TriplesAE P α` means truth above a single residue-characteristic bound `N`
(independent of the root `T.theta`, `ψ ∈ Ψ_T`, and `a ∈ A(T)`). -/
theorem eventually_largeTAE_iff {P : Polynomial ℤ} {n : ℕ}
    {α : LRVpt.Formula (Fin (1 + n) ⊕ Fin 0)} (Q : TriplesAE P α → Prop) :
    (∀ᶠ x in largeTAE P α, Q x) ↔
      ∃ N : ℕ, ∀ x : TriplesAE P α, N < x.1.1.1.toPointedLocalField.p → Q x := by
  refine Iff.trans Filter.eventually_comap ?_
  rw [eventually_largePE_iff]
  constructor
  · rintro ⟨N, hN⟩
    exact ⟨N, fun x hx => hN x.1.1.1 hx x rfl⟩
  · rintro ⟨N, hN⟩
    exact ⟨N, fun T hT x hx => hN x (hx ▸ hT)⟩

/-- `largeTAE D.P α` is proper whenever `A(T)` is nonempty for rooted local fields of arbitrarily
large residue characteristic. -/
theorem largeTAE_neBot_of_eventually_nonempty (D : PrimitivePolynomial) {n : ℕ}
    {α : LRVpt.Formula (Fin (1 + n) ⊕ Fin 0)}
    (hne : ∀ᶠ T in largePE D.P, ∃ a : Fin n → T.toPointedLocalField.carrier,
      T.toPointedLocalField.HoldsAt α (Fin.append ![T.theta] a) Fin.elim0) :
    (largeTAE D.P α).NeBot := by
  refine ⟨fun h => ?_⟩
  have hF : ∀ᶠ _ in largeTAE D.P α, False := by
    rw [h]
    exact Filter.eventually_bot
  obtain ⟨N₁, hN₁⟩ := (eventually_largeTAE_iff _).mp hF
  obtain ⟨N₂, hN₂⟩ := (eventually_largePE_iff _).mp hne
  obtain ⟨T, hT⟩ := exists_rootedLocalField_gt D (max N₁ N₂)
  obtain ⟨a, ha⟩ := hN₂ T (lt_of_le_of_lt (le_max_right _ _) hT)
  obtain ⟨ψ, hψ⟩ := psi_nonempty T.toPointedLocalField.carrier
  exact hN₁ ⟨⟨⟨T, ⟨ψ, hψ⟩⟩, a⟩, ha⟩ (lt_of_le_of_lt (le_max_left _ _) hT)

end LocalFilters

/-! ### Specialization of elements of `VF(𝕊_{E,ϖ})` (`IsSpecOfE`) -/

section ElementSpec

variable {M : Type} [LRV.Structure M]

/-- **Remark 6.1 (1), specialization of an element of `VF(𝕊_{E,ϖ})`** (paper I, Lemma 6.2 (1)):
`aT` is the specialization of `a ∈ VF(𝕊_{E,ϖ})` along `𝔏_E` if a quantifier-free `L_RV(ϖ)`-formula
`φ(ϑ, y)` defines `a` at `θ` in `M` and defines `aT T` at `T.theta` in `T` for `p_T` large
(uniformly in the choice of root `T.theta`). -/
def IsSpecOfE (P : Polynomial ℤ) (ϖ θ : M) (a : VF M)
    (aT : ∀ T : RootedLocalField P, T.toPointedLocalField.carrier) : Prop :=
  ∃ φ : LRVpt.Formula (Fin 2 ⊕ Fin 0), φ.IsQF ∧
    (∀ y : VF M, Holds ϖ φ (Sum.elim ![θ, y.val] Fin.elim0) ↔ y = a) ∧
    ∀ᶠ T in largePE P, ∀ y : T.toPointedLocalField.carrier,
      T.toPointedLocalField.HoldsAt φ ![T.theta, y] Fin.elim0 ↔ y = aT T

theorem vfAssign_one (x : VF M) : vfAssign ![x] = Sum.elim ![x.val] Fin.elim0 := by
  funext i
  rcases i with i | i
  · rw [Fin.eq_zero i]; rfl
  · exact i.elim0

theorem vfAssign_two (x y : VF M) : vfAssign ![x, y] = Sum.elim ![x.val, y.val] Fin.elim0 := by
  funext i
  rcases i with i | i
  · fin_cases i <;> rfl
  · exact i.elim0

/-- `IsSpecOfE` depends only on the germ of `aT` along `largePE P`. -/
theorem IsSpecOfE.congr_eventually {P : Polynomial ℤ} {ϖ θ : M} {a : VF M}
    {aT bT : ∀ T : RootedLocalField P, T.toPointedLocalField.carrier}
    (ha : IsSpecOfE P ϖ θ a aT) (heq : ∀ᶠ T in largePE P, aT T = bT T) :
    IsSpecOfE P ϖ θ a bT := by
  obtain ⟨φ, hφ, hM, hL⟩ := ha
  refine ⟨φ, hφ, hM, ?_⟩
  filter_upwards [hL, heq] with T hT he y
  rw [← he]
  exact hT y

/-- Every element `a ∈ VF(𝕊_{E,ϖ})` admits a specialization along `𝔏_E` (paper I, Lemma 6.2 (1),
`root_base_spec_1` and `root_base_spec_1_local`), with cutoff independent of the roots `ϑ_T`. -/
theorem exists_isSpecOfE [M ⊨ Axioms.ACVF] (D : PrimitivePolynomial)
    (hc : CanonicalStructure.IsCanonical (M := M)) {ϖ θ : M}
    (hU : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ D.P θ)
    (a : VF M) (ha : a.val ∈ rootBase hc ϖ θ) :
    ∃ aT : ∀ T : RootedLocalField D.P, T.toPointedLocalField.carrier,
      IsSpecOfE D.P ϖ θ a aT := by
  obtain ⟨φ, hφ, hM, hHEN⟩ := root_base_spec_1 D hc hU hθ a.val ha a.property
  obtain ⟨N, hN⟩ := root_base_spec_1_local D.P φ hHEN
  refine ⟨localValueE (P := D.P) φ, φ, hφ, fun y => (hM y.val y.property).trans Subtype.val_inj, ?_⟩
  rw [eventually_largePE_iff]
  refine ⟨N, fun T hT y => ?_⟩
  have hu := hN T hT
  exact ⟨fun hy => (localValueE_eq hu hy).symm, fun hy => hy ▸ localValueE_holds hu⟩

private def splitTwoVF' : Fin 2 ⊕ Fin 0 → (Fin 1 ⊕ Fin 0) ⊕ (Fin 1 ⊕ Fin 0)
  | Sum.inl 0 => Sum.inl (Sum.inl 0)
  | Sum.inl 1 => Sum.inr (Sum.inl 0)
  | Sum.inr j => j.elim0

private theorem elim_splitTwoVF' {K : Type} (r y : K) :
    Sum.elim (Sum.elim ![r] Fin.elim0) (Sum.elim ![y] Fin.elim0) ∘ splitTwoVF' =
      Sum.elim ![r, y] Fin.elim0 := by
  funext u
  rcases u with i | j
  · fin_cases i <;> rfl
  · exact j.elim0

/-- Two specializations of the same element `a ∈ VF(𝕊_{E,ϖ})` agree above a single
residue-characteristic bound (independent of the roots `ϑ_T`). -/
theorem IsSpecOfE.eventually_eq [M ⊨ Axioms.ACVF] {D : PrimitivePolynomial}
    {ϖ θ : M} (hU : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ D.P θ) {a : VF M}
    {aT bT : ∀ T : RootedLocalField D.P, T.toPointedLocalField.carrier}
    (ha : IsSpecOfE D.P ϖ θ a aT) (hb : IsSpecOfE D.P ϖ θ a bT) :
    ∀ᶠ T in largePE D.P, aT T = bT T := by
  obtain ⟨φ, hφ, hφM, hφL⟩ := ha
  obtain ⟨ψ, hψ, hψM, hψL⟩ := hb
  have : M ⊨ SpecialTransformations.Section6.HenselianTheory.valuedField :=
    valuedField_of_acvf (M := M)
  have hθvf : IsVFRoot D.P θ := (isRootAt_iff_isVFRoot ϖ D.P θ).mp hθ
  let body : LRVpt.Formula ((Fin 1 ⊕ Fin 0) ⊕ (Fin 1 ⊕ Fin 0)) :=
    ((φ.imp ψ) ⊓ (ψ.imp φ)).relabel splitTwoVF'
  have hbody : body.IsQF := ((hφ.imp hψ).inf (hψ.imp hφ)).relabel (Sum.inl ∘ splitTwoVF')
  let allEq : LRVpt.Formula (Fin 1 ⊕ Fin 0) := allT body
  have hM : Holds ϖ allEq (Sum.elim ![θ] Fin.elim0) := by
    apply (holds_allT ϖ body (Sum.elim ![θ] Fin.elim0)).mpr
    intro s hs
    have hsEq : s = Sum.elim ![s (Sum.inl 0)] Fin.elim0 := by
      funext u
      rcases u with i | j
      · rw [Fin.eq_zero i]; rfl
      · exact j.elim0
    change body.Realize (M := Pointed M ϖ) (Sum.elim (Sum.elim ![θ] Fin.elim0) s)
    rw [hsEq, Formula.realize_relabel, elim_splitTwoVF', Formula.realize_inf,
      Formula.realize_imp, Formula.realize_imp]
    let y : VF M := ⟨s (Sum.inl 0), hs.1 0⟩
    have hiff : Holds ϖ φ (Sum.elim ![θ, y.val] Fin.elim0) ↔
        Holds ϖ ψ (Sum.elim ![θ, y.val] Fin.elim0) := (hφM y).trans (hψM y).symm
    exact ⟨hiff.mp, hiff.mpr⟩
  have hMatch := tupleMatching_root D hU hθvf allEq (downward_of_isQF hbody).allT hM
  filter_upwards [hφL, hψL, hMatch] with T hφT hψT hT
  have hall := (PointedLocalField.holds_allT T.toPointedLocalField body
    (T.toPointedLocalField.assign ![T.theta] Fin.elim0)).mp hT ![aT T] Fin.elim0
  change body.Realize (M := Pointed T.toPointedLocalField.K T.toPointedLocalField.pt)
    (Sum.elim (T.toPointedLocalField.assign ![T.theta] Fin.elim0)
      (T.toPointedLocalField.assign ![aT T] Fin.elim0)) at hall
  have hassign1 : T.toPointedLocalField.assign ![T.theta] Fin.elim0 =
      Sum.elim ![Sum.inl T.theta] Fin.elim0 := by
    funext u
    rcases u with i | j
    · rw [Fin.eq_zero i]; rfl
    · exact j.elim0
  have hassign2 : T.toPointedLocalField.assign ![aT T] Fin.elim0 =
      Sum.elim ![Sum.inl (aT T)] Fin.elim0 := by
    funext u
    rcases u with i | j
    · rw [Fin.eq_zero i]; rfl
    · exact j.elim0
  have hassign12 : Sum.elim ![(Sum.inl T.theta : T.toPointedLocalField.K), Sum.inl (aT T)] Fin.elim0 =
      T.toPointedLocalField.assign ![T.theta, aT T] Fin.elim0 := by
    funext u
    rcases u with i | j
    · fin_cases i <;> rfl
    · exact j.elim0
  rw [hassign1, hassign2, Formula.realize_relabel, elim_splitTwoVF', hassign12,
    Formula.realize_inf, Formula.realize_imp, Formula.realize_imp] at hall
  have hholdsψ : T.toPointedLocalField.HoldsAt ψ ![T.theta, aT T] Fin.elim0 :=
    hall.1 ((hφT (aT T)).mpr rfl)
  exact (hψT (aT T)).mp hholdsψ

/-- Transporting the defining formula of `IsSpecOfE` along an automorphism `τ` of `M` fixing `ϖ`:
if `φ(θ, y)` defines `a`, then `φ(τ θ, y)` defines `autVF τ a`. -/
theorem IsSpecOfE.holds_of_aut [M ⊨ Axioms.ACVF] {ϖ θ : M} {a : VF M}
    {φ : LRVpt.Formula (Fin 2 ⊕ Fin 0)}
    (hφM : ∀ y : VF M, Holds ϖ φ (Sum.elim ![θ, y.val] Fin.elim0) ↔ y = a)
    (τ : M ≃[LRV] M) (hϖ : τ ϖ = ϖ) (y : VF M) :
    Holds ϖ φ (Sum.elim ![τ θ, y.val] Fin.elim0) ↔ y = autVF τ a := by
  let x : VF M := autVF τ.symm y
  have hcomp : τ ∘ Sum.elim ![θ, x.val] Fin.elim0 = Sum.elim ![τ θ, y.val] Fin.elim0 := by
    funext u
    rcases u with i | j
    · fin_cases i
      · rfl
      · exact τ.apply_symm_apply y.val
    · exact j.elim0
  rw [← hcomp, ← hϖ, holds_equiv τ φ, hφM x]
  constructor
  · intro h
    have := congrArg (autVF' τ) h
    exact (autVF'_symm_apply τ y).symm.trans this
  · intro h
    change autVF' τ.symm y = a
    rw [h]
    exact autVF'_apply_symm τ a

/-- Lifting a parameter-free specialization `IsSpecOf` over `𝕊_ϖ` to `IsSpecOfE` over `𝕊_{E,ϖ}`. -/
theorem IsSpecOfE.of_isSpecOf {P : Polynomial ℤ} {ϖ θ : M} {a : VF M}
    {aL : ∀ L : PointedLocalField, L.carrier} (ha : IsSpecOf ϖ a aL) :
    IsSpecOfE P ϖ θ a (fun T => aL T.toPointedLocalField) := by
  obtain ⟨φ, hφ, hM, hL⟩ := ha
  let g : Fin 1 ⊕ Fin 0 → Fin 2 ⊕ Fin 0 := Sum.map (fun _ => (1 : Fin 2)) id
  refine ⟨φ.relabel g, hφ.relabel (Sum.inl ∘ g), fun y => ?_, ?_⟩
  · have hcomp : Sum.elim ![θ, y.val] Fin.elim0 ∘ g = vfAssign ![y] := by
      funext u
      rcases u with i | j
      · rw [Fin.eq_zero i]; rfl
      · exact j.elim0
    change (φ.relabel g).Realize (M := Pointed M ϖ) (Sum.elim ![θ, y.val] Fin.elim0) ↔ y = a
    rw [Formula.realize_relabel, hcomp]
    exact hM y
  · rw [eventually_largePE_iff]
    obtain ⟨N, hN⟩ := (eventually_largeP_iff _).mp hL
    refine ⟨N, fun T hT y => ?_⟩
    have hcomp : T.toPointedLocalField.assign ![T.theta, y] Fin.elim0 ∘ g =
        T.toPointedLocalField.assign ![y] Fin.elim0 := by
      funext u
      rcases u with i | j
      · rw [Fin.eq_zero i]; rfl
      · exact j.elim0
    change (φ.relabel g).Realize (M := Pointed T.toPointedLocalField.K T.toPointedLocalField.pt)
      (T.toPointedLocalField.assign ![T.theta, y] Fin.elim0) ↔ y = aL T.toPointedLocalField
    rw [Formula.realize_relabel, hcomp]
    exact hN T.toPointedLocalField hT y

theorem isSpecOfE_zero [M ⊨ Axioms.ACVF] (P : Polynomial ℤ) (ϖ θ : M) :
    IsSpecOfE P ϖ θ (0 : VF M) (fun _ => 0) :=
  IsSpecOfE.of_isSpecOf (SchwartzAux.isSpecOf_zero ϖ)

theorem isSpecOfE_one [M ⊨ Axioms.ACVF] (P : Polynomial ℤ) (ϖ θ : M) :
    IsSpecOfE P ϖ θ (1 : VF M) (fun _ => 1) :=
  IsSpecOfE.of_isSpecOf (SchwartzAux.isSpecOf_one ϖ)

theorem isSpecOfE_neg_one [M ⊨ Axioms.ACVF] (P : Polynomial ℤ) (ϖ θ : M) :
    IsSpecOfE P ϖ θ (-1 : VF M) (fun _ => -1) :=
  IsSpecOfE.of_isSpecOf (SchwartzAux.isSpecOf_neg_one ϖ)

/-- The root `θ ∈ VF(𝕊_{E,ϖ})` specializes to `T.theta` on `RootedLocalField P`. -/
theorem isSpecOfE_theta (P : Polynomial ℤ) (ϖ : M) (θ : VF M) :
    IsSpecOfE P ϖ θ.val θ (fun T => T.theta) := by
  let φ : LRVpt.Formula (Fin 2 ⊕ Fin 0) :=
    (Term.var (Sum.inl (1 : Fin 2))).equal (Term.var (Sum.inl (0 : Fin 2)))
  refine ⟨φ, (BoundedFormula.IsAtomic.equal _ _).isQF, fun y => ?_,
    Filter.Eventually.of_forall fun T y => ?_⟩
  · change y.val = θ.val ↔ y = θ
    exact Subtype.val_inj
  · change (Sum.inl y : T.toPointedLocalField.K) = Sum.inl T.theta ↔ y = T.theta
    exact Sum.inl.inj_iff

private def localValueHomE (P : Polynomial ℤ) :
    (∀ T : RootedLocalField P, T.toPointedLocalField.carrier) →+* LocalGermE P where
  toFun := LocalGermE.mk
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Specialization of the determinant of a matrix in `GL_n(VF(𝕊_{E,ϖ}))` along `𝔏_E`
(paper I, Lemma 6.2 (2)), with cutoff independent of the roots `ϑ_T`. -/
theorem isSpecOfE_det [M ⊨ Axioms.ACVF] (D : PrimitivePolynomial)
    (hc : CanonicalStructure.IsCanonical (M := M)) {ϖ θ : M}
    (hU : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ D.P θ)
    {n : ℕ} (Mat : Matrix (Fin n) (Fin n) (VF M))
    (hMat : ∀ i j, (Mat i j).val ∈ (rootBase hc ϖ θ : Set M)) (hdet : Mat.det ≠ 0)
    (MT : ∀ T : RootedLocalField D.P, Matrix (Fin n) (Fin n) T.toPointedLocalField.carrier)
    (hMT : ∀ i j, IsSpecOfE D.P ϖ θ (Mat i j) (fun T => MT T i j)) :
    IsSpecOfE D.P ϖ θ Mat.det (fun T => (MT T).det) ∧
      ∀ᶠ T in largePE D.P, (MT T).det ≠ 0 := by
  let B := rootBaseVF hc ϖ θ
  let N : Matrix (Fin n) (Fin n) B := fun i j => ⟨Mat i j, hMat i j⟩
  have hN : N.map B.subtype = Mat := rfl
  have hd : N.det.val = Mat.det := by
    change B.subtype N.det = _
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hN]
  obtain ⟨ι, _, hι, _⟩ := root_base_spec_2 D hc hU hθ
  have hs (a : B) :
      ∃ φ : LRVpt.Formula (Fin 2 ⊕ Fin 0), φ.IsQF ∧
        (∀ y : VF M, Holds ϖ φ (Sum.elim ![θ, y.val] Fin.elim0) ↔ y = a.val) ∧
        (∀ᶠ T in largePE D.P, ∀ y : T.toPointedLocalField.carrier,
          T.toPointedLocalField.HoldsAt φ ![T.theta, y] Fin.elim0 ↔ y = localValueE (P := D.P) φ T) ∧
        ι a = LocalGermE.mk (localValueE (P := D.P) φ) := by
    obtain ⟨φ, hφ, ha, hu⟩ := root_base_spec_1 D hc hU hθ a.val.val a.property a.val.property
    refine ⟨φ, hφ, fun y => (ha y.val y.property).trans Subtype.val_inj, ?_, hι a φ hφ ha hu⟩
    rw [eventually_largePE_iff]
    obtain ⟨b, hb⟩ := root_base_spec_1_local D.P φ hu
    refine ⟨b, fun T hT y => ?_⟩
    have he := hb T hT
    exact ⟨fun hy => (localValueE_eq he hy).symm, fun hy => hy ▸ localValueE_holds he⟩
  have he (i j : Fin n) : ι (N i j) = LocalGermE.mk (fun T => MT T i j) := by
    obtain ⟨φ, hφ, ha, hφT, heq⟩ := hs (N i j)
    rw [heq, LocalGermE.mk_eq_mk_iff]
    have hspec : IsSpecOfE D.P ϖ θ (Mat i j) (localValueE (P := D.P) φ) :=
      ⟨φ, hφ, ha, hφT⟩
    exact (eventually_largePE_iff _).mp (hspec.eventually_eq hU hθ (hMT i j))
  let G : Matrix (Fin n) (Fin n) (∀ T : RootedLocalField D.P, T.toPointedLocalField.carrier) :=
    fun i j T => MT T i j
  have hG : N.map ι = G.map (localValueHomE D.P) := Matrix.ext he
  have hGT (T : RootedLocalField D.P) : G.det T = (MT T).det := by
    let ev : (∀ T : RootedLocalField D.P, T.toPointedLocalField.carrier) →+*
        T.toPointedLocalField.carrier := Pi.evalRingHom _ T
    exact ev.map_det G
  obtain ⟨φ, hφ, ha, hφT, hιdet⟩ := hs N.det
  have heq : LocalGermE.mk (localValueE (P := D.P) φ) = LocalGermE.mk (fun T => (MT T).det) := by
    rw [← hιdet, RingHom.map_det, RingHom.mapMatrix_apply, hG, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det]
    exact congrArg LocalGermE.mk (funext hGT)
  refine ⟨⟨φ, hφ, fun y => by rw [← hd]; exact ha y, ?_⟩, ?_⟩
  · have heq' := (eventually_largePE_iff _).mpr ((LocalGermE.mk_eq_mk_iff _ _).mp heq)
    filter_upwards [hφT, heq'] with T hφt e y
    exact (hφt y).trans (by rw [e])
  · have hunit : IsUnit (LocalGermE.mk (fun T => (MT T).det)) := by
      rw [← heq, ← hιdet]
      exact (isUnit_iff_ne_zero.mpr (fun h0 => hdet (hd.symm.trans
        (congrArg Subtype.val h0)))).map ι
    obtain ⟨u, hu⟩ := hunit
    obtain ⟨inv, hi⟩ := Quotient.exists_rep (↑u⁻¹ : LocalGermE D.P)
    have hh : LocalGermE.mk (fun T => (MT T).det * inv T) = LocalGermE.mk (fun _ => 1) := by
      change LocalGermE.mk (fun T => (MT T).det) * LocalGermE.mk inv = 1
      change LocalGermE.mk inv = _ at hi
      rw [← hu, hi]
      exact u.val_inv
    have hh' := (eventually_largePE_iff _).mpr ((LocalGermE.mk_eq_mk_iff _ _).mp hh)
    filter_upwards [hh'] with T hT hzero
    rw [hzero, zero_mul] at hT
    exact zero_ne_one hT

end ElementSpec

/-! ### Unconditional construction of `𝕊_ϖ ⊆ 𝕊_{E,ϖ}` and base identifications -/

section PointedSubbase

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M))

/-- Unconditional construction of the pointed base `𝕊_ϖ = dcl(ϖ)` as a `PaperBase M` from any
`PaperBase M` in a model `(M, ϖ)` of `ACVF ∪ {ϖ ∈ 𝔪 \ 0}`, via paper I's `ambientGeneratedPaperBase`
(no henselization hypothesis is needed). -/
def pointedBaseOf (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) : PaperBase M :=
  let U := PointedAmbient.ofModel00 hc S.model00 S.uncountable S.saturated S.homogeneous ϖ
    ((modelsTheory_ACVFpt_iff ϖ).mp hU).2.2
  ambientGeneratedPaperBase U ϖ (Sum.elim Fin.elim0 Fin.elim0 : Params 0 0 → M)
    U.point_isVF ⟨fun i => i.elim0, fun j => j.elim0⟩

/-- The underlying substructure of `pointedBaseOf hc ϖ hU S` is `𝕊_ϖ = pointedBase hc ϖ`. -/
@[simp] theorem pointedBaseOf_base (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) :
    (pointedBaseOf hc ϖ hU S).base = pointedBase hc ϖ := by
  apply SetLike.ext
  intro x
  change x ∈ definableClosure (({ϖ, ϖ} : Set M) ∪ Set.range (Sum.elim Fin.elim0 Fin.elim0 : Params 0 0 → M)) ↔
    x ∈ definableClosure ({ϖ} : Set M)
  have hset : ({ϖ, ϖ} : Set M) ∪ Set.range (Sum.elim Fin.elim0 Fin.elim0 : Params 0 0 → M) = {ϖ} := by
    ext z
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range,
      or_self, or_iff_left_iff_imp]
    rintro ⟨i | j, _⟩
    · exact i.elim0
    · exact j.elim0
  rw [hset]

/-- `𝕊_ϖ ≤ 𝕊_{E,ϖ}` as substructures of `M`. -/
theorem pointedBaseOf_le_rootBase (ϖ θ : M) (hU : ModelsTheory ϖ ACVFpt)
    (S : PaperBase M) (hS : S.base = rootBase hc ϖ θ) :
    (pointedBaseOf hc ϖ hU S).base ≤ S.base := by
  rw [pointedBaseOf_base, hS]
  exact pointedBase_le_rootBase hc ϖ θ

private theorem closureBase_empty_real (A : Set M) :
    (closureBase (⟨A, ∅⟩ : Base (M := M))).real = definableClosure A := by
  ext x
  constructor
  · rintro ⟨σ, hx⟩
    exact ⟨σ, (dcl_base_empty_iff A σ x).mp hx⟩
  · rintro ⟨σ, hx⟩
    exact ⟨σ, (dcl_base_empty_iff A σ x).mpr hx⟩

/-- For any `PaperBase M` whose carrier is `definableClosure A` with `A ⊆ vfPointsOf S`, the real
base of `(fourierSetting hc S).extendVF b` is `definableClosure (A ∪ {b_0, …, b_{p-1}})`. -/
theorem extendVF_base_eq_dcl (S : PaperBase M) (A : Set M)
    (hA_sub : A ⊆ vfPointsOf S) (hA_dcl : (S.base : Set M) = definableClosure A)
    {p : ℕ} (b : Fin p → VF M) :
    (((fourierSetting hc S).extendVF b).C.base : Set M) =
      definableClosure (A ∪ Set.range (fun i => (b i).val)) := by
  let X : Set M := Set.range (fun i => (b i).val)
  let Sf := fourierSetting hc S
  have hSf_base : Sf.base = closureBase (⟨vfPointsOf S, ∅⟩ : Base (M := M)) :=
    IntegrationInACVF.Section6.gammaBase_eq_of_components (closure_vfPointsOf_real hc S).symm rfl
  let E : Base (M := M) := ⟨vfPointsOf S ∪ X, ∅⟩
  let F : Base (M := M) := ⟨Sf.base.real ∪ X, Sf.base.gamma ∪ ∅⟩
  have hEF : closureBase E = closureBase F := by
    have hE_le : E.real ⊆ (closureBase F).real ∧ E.gamma ⊆ (closureBase F).gamma := by
      refine ⟨Set.union_subset ?_ ?_, Set.empty_subset _⟩
      · exact (fun x hx => (subset_closureBase F).1 (Or.inl hx.1))
      · exact Set.subset_union_right.trans (subset_closureBase F).1
    have hF_le : F.real ⊆ (closureBase E).real ∧ F.gamma ⊆ (closureBase E).gamma := by
      have h1 := closureBase_mono (B := ⟨vfPointsOf S, ∅⟩) (C := E) Set.subset_union_left (Set.empty_subset _)
      rw [← hSf_base] at h1
      exact ⟨Set.union_subset h1.1 (Set.subset_union_right.trans (subset_closureBase E).1),
        by simpa only [F, Set.union_empty] using h1.2⟩
    have h1 := closureBase_mono hE_le.1 hE_le.2
    have h2 := closureBase_mono hF_le.1 hF_le.2
    rw [closureBase_idempotent] at h1 h2
    exact IntegrationInACVF.Section6.gammaBase_eq_of_components
      (Set.Subset.antisymm h1.1 h2.1) (Set.Subset.antisymm h1.2 h2.2)
  have hreal : (((fourierSetting hc S).extendVF b).C.base : Set M) =
      definableClosure (vfPointsOf S ∪ X) := by
    change (closureBase F).real = _
    rw [← hEF]
    exact closureBase_empty_real (vfPointsOf S ∪ X)
  rw [hreal]
  apply Set.Subset.antisymm
  · have hsub : vfPointsOf S ∪ X ⊆ definableClosure (A ∪ X) := by
      refine Set.union_subset ?_ (Set.subset_union_right.trans (subset_definableClosure _))
      intro x hx
      have hxA : x ∈ definableClosure A := hA_dcl ▸ hx.1
      exact definableClosure_mono Set.subset_union_left hxA
    exact (definableClosure_mono hsub).trans (definableClosure_idempotent _).le
  · exact definableClosure_mono (Set.union_subset_union_left X hA_sub)

/-- Over `S₀` with `S₀.base = pointedBase hc ϖ`, the base of `settingAt hc S₀ c` is
`dcl(ϖ, c_0, …, c_{p-1})`. -/
theorem settingAt_base_eq (ϖ : M) (hU : ModelsTheory ϖ ACVFpt)
    (S₀ : PaperBase M) (hS₀ : S₀.base = pointedBase hc ϖ) {p : ℕ} (c : Fin p → VF M) :
    ((settingAt hc S₀ c).C.base : Set M) =
      definableClosure (insert ϖ (Set.range (fun i => (c i).val))) := by
  have hϖ_mem : ϖ ∈ vfPointsOf S₀ :=
    ⟨hS₀ ▸ subset_definableClosure ({ϖ} : Set M) (Set.mem_singleton ϖ),
      iVF_of_modelsTheory_ACVFpt hU⟩
  have h := extendVF_base_eq_dcl hc S₀ {ϖ} (Set.singleton_subset_iff.mpr hϖ_mem)
    (by rw [hS₀]; rfl) c
  simpa only [Set.singleton_union] using h

/-- Over `S₀` with `S₀.base = pointedBase hc ϖ`, `settingAt hc S₀ ![y]` has base
`rootBase hc ϖ y.val = dcl(ϖ, y)`. -/
theorem settingAt_one_base_eq (ϖ : M) (hU : ModelsTheory ϖ ACVFpt)
    (S₀ : PaperBase M) (hS₀ : S₀.base = pointedBase hc ϖ) (y : VF M) :
    ((settingAt hc S₀ ![y]).C.base : Set M) = (rootBase hc ϖ y.val : Set M) := by
  rw [settingAt_base_eq hc ϖ hU S₀ hS₀ (![y])]
  have hrange : Set.range (fun i : Fin 1 => ((![y] : Fin 1 → VF M) i).val) = {y.val} := by
    ext z
    simp
  rw [hrange]
  rfl

/-- Over `S` with `S.base = rootBase hc ϖ θ`, `(fourierSetting hc S).extendVF b` has base
`dcl(ϖ, θ, b_0, …, b_{m-1})`. -/
theorem extendVF_rootBase_eq (ϖ θ : M) (hU : ModelsTheory ϖ ACVFpt) (hθ : iVF θ)
    (S : PaperBase M) (hS : S.base = rootBase hc ϖ θ) {m : ℕ} (b : Fin m → VF M) :
    (((fourierSetting hc S).extendVF b).C.base : Set M) =
      definableClosure ({ϖ, θ} ∪ Set.range (fun i => (b i).val)) := by
  have hsub : ({ϖ, θ} : Set M) ⊆ vfPointsOf S := by
    rintro z (rfl | rfl)
    · exact ⟨hS ▸ subset_definableClosure _ (Set.mem_insert _ _), iVF_of_modelsTheory_ACVFpt hU⟩
    · exact ⟨hS ▸ subset_definableClosure _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)), hθ⟩
  exact extendVF_base_eq_dcl hc S {ϖ, θ} hsub (by rw [hS]; rfl) b

/-- Over `S₀` with `S₀.base = pointedBase hc ϖ`, `settingAt hc S₀ (Fin.append ![y] b)` has base
`dcl(ϖ, y, b_0, …, b_{m-1})`. -/
theorem settingAt_append_root_base_eq (ϖ : M) (hU : ModelsTheory ϖ ACVFpt)
    (S₀ : PaperBase M) (hS₀ : S₀.base = pointedBase hc ϖ) (y : VF M) {m : ℕ} (b : Fin m → VF M) :
    ((settingAt hc S₀ (Fin.append ![y] b)).C.base : Set M) =
      definableClosure ({ϖ, y.val} ∪ Set.range (fun i => (b i).val)) := by
  rw [settingAt_base_eq hc ϖ hU S₀ hS₀ (Fin.append ![y] b)]
  congr 1
  ext z
  simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_range]
  constructor
  · rintro (rfl | ⟨i, rfl⟩)
    · exact Or.inl (Or.inl rfl)
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left, Fin.eq_zero j]
        exact Or.inl (Or.inr rfl)
      · rw [Fin.append_right]
        exact Or.inr ⟨j, rfl⟩
  · rintro ((rfl | rfl) | ⟨j, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨Fin.castAdd m 0, by simp [Fin.append_left]⟩
    · exact Or.inr ⟨Fin.natAdd 1 j, by simp [Fin.append_right]⟩

/-- The real base of `ext0 S a` is `definableClosure (Bounded.adjoinPt (S.C.base : Set M) a)`. -/
theorem ext0_base_eq_dcl (S : Setting M) {n : ℕ} (a : Fin n → VF M) :
    ((ext0 S a).C.base : Set M) = definableClosure (Bounded.adjoinPt (S.C.base : Set M) a) := by
  apply Set.Subset.antisymm
  · intro x hx
    exact (mem_definableClosure_iff_raw S.hc _ x).mpr (ext0_definable S a x hx)
  · have hclosed : definableClosure ((ext0 S a).C.base : Set M) ⊆ ((ext0 S a).C.base : Set M) := by
      intro x hx
      have hraw := (mem_definableClosure_iff_raw S.hc _ x).mp hx
      have hmem : x ∈ (closureBase (ext0 S a).base).real := by
        obtain ⟨σ, hσ⟩ := hx
        exact ⟨σ, ((dcl_base_empty_iff _ σ x).mpr hσ).mono (fun _ h => h) (Set.empty_subset _)⟩
      have hidem : closureBase (ext0 S a).base = (ext0 S a).base := closureBase_idempotent _
      rw [hidem] at hmem
      exact hmem
    exact (definableClosure_mono (adjoinPt_subset_ext0 S a)).trans hclosed

end PointedSubbase

/-! ### Lifting parameter-free codes to one-parameter codes -/

section DummyParam

/-- Variable map embedding a parameter-free code `(Fin 0 ⊕ Fin 0) ⊕ (Fin k ⊕ Fin m)` into a
one-parameter code `(Fin 1 ⊕ Fin 0) ⊕ (Fin k ⊕ Fin m)` that ignores parameter `0`. -/
def liftParam0Vars (k m : ℕ) :
    (Fin 0 ⊕ Fin 0) ⊕ (Fin k ⊕ Fin m) → (Fin 1 ⊕ Fin 0) ⊕ (Fin k ⊕ Fin m) :=
  Sum.map (Sum.map Fin.elim0 id) id

/-- Lift a parameter-free code `VFCode 0 0 k` to a one-parameter code `VFCode 1 0 k` ignoring the
extra parameter. -/
def _root_.SpecializingHK.PaperI.Section4.VFCode.addDummyParam {k : ℕ} (c : VFCode 0 0 k) :
    VFCode 1 0 k where
  m := c.m
  dom := c.dom.relabel (liftParam0Vars k c.m)
  form := c.form.relabel (liftParam0Vars k c.m)

theorem _root_.SpecializingHK.PaperI.Section4.VFCode.addDummyParam_isQF {k : ℕ}
    {c : VFCode 0 0 k} (hcq : c.IsQF) : c.addDummyParam.IsQF :=
  ⟨hcq.1.relabel (Sum.inl ∘ liftParam0Vars k c.m),
    fun j => (hcq.2 j).relabel (Sum.inl ∘ Sum.map (liftParam0Vars k c.m) id)⟩

private theorem elim_liftParam0Vars {K : Type} {k m : ℕ} (θ : K) (x : Fin k ⊕ Fin m → K) :
    Sum.elim (Sum.elim ![θ] Fin.elim0) x ∘ liftParam0Vars k m = Sum.elim noParams x := by
  funext u
  rcases u with (i | j) | v
  · exact i.elim0
  · exact j.elim0
  · rfl

theorem _root_.SpecializingHK.PaperI.Section4.VFCode.addDummyParam_realizesIn
    {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (ground : Base (M := M))
    (ϖ θ : M) {k : ℕ} {c : VFCode 0 0 k}
    {W : GammaGroundMeasuredVFData hc ground k}
    (hcW : c.RealizesIn hc ground ϖ noParams W) :
    c.addDummyParam.RealizesIn hc ground ϖ (Sum.elim ![θ] Fin.elim0) W := by
  refine ⟨hcW.arity, fun x t => ?_, fun w => ?_⟩
  · refine (hcW.dom x t).trans ?_
    have hcomp := elim_liftParam0Vars (k := k) (m := c.m) θ
      (Sum.elim (fun i => (x i).val) (fun j => (t j).val))
    exact (Iff.of_eq (congrArg (Holds ϖ c.dom) hcomp.symm)).trans
      (Formula.realize_relabel (M := Pointed M ϖ) (g := liftParam0Vars k c.m) (φ := c.dom)).symm
  · obtain ⟨γ, hγ, hprod⟩ := hcW.form w
    refine ⟨γ, fun j => ?_, hprod⟩
    obtain ⟨t, ht, hpow⟩ := hγ j
    refine ⟨t, fun t' ht' => ?_, hpow⟩
    refine Iff.trans ?_ (ht t' ht')
    have hcomp :
        Sum.elim (Sum.elim (Sum.elim ![θ] Fin.elim0)
            (Sum.elim (fun i => (w.val.1 i).val) (fun j => (w.val.2 (Fin.cast hcW.arity.symm j)).val)))
            (fun _ : Fin 1 => t') ∘ Sum.map (liftParam0Vars k c.m) id =
        Sum.elim (Sum.elim noParams
            (Sum.elim (fun i => (w.val.1 i).val) (fun j => (w.val.2 (Fin.cast hcW.arity.symm j)).val)))
            (fun _ : Fin 1 => t') := by
      rw [Sum.elim_comp_map, Function.comp_id, elim_liftParam0Vars]
    exact (Formula.realize_relabel (M := Pointed M ϖ)
      (g := Sum.map (liftParam0Vars k c.m) id) (φ := (c.form.pres j).graph)).trans
      (Iff.of_eq (congrArg (Holds ϖ (c.form.pres j).graph) hcomp))

theorem _root_.SpecializingHK.PaperI.Section4.VFCode.addDummyParam_volL
    {k : ℕ} (c : VFCode 0 0 k) (L : PointedLocalField) (y : L.carrier) :
    c.addDummyParam.volL L ![y] Fin.elim0 = c.volL L Fin.elim0 Fin.elim0 := by
  have hassign (x : Fin k → L.carrier) (t : Fin c.m → L.RV) :
      c.addDummyParam.assignL L ![y] Fin.elim0 x t ∘ liftParam0Vars k c.m =
        c.assignL L Fin.elim0 Fin.elim0 x t := by
    funext u
    rcases u with (i | j) | v
    · exact i.elim0
    · exact j.elim0
    · rfl
  have hfibre (t : Fin c.m → L.RV) :
      c.addDummyParam.fibreL L ![y] Fin.elim0 t = c.fibreL L Fin.elim0 Fin.elim0 t := by
    ext x
    change (c.dom.relabel (liftParam0Vars k c.m)).Realize (M := Pointed L.K L.pt) _ ↔ _
    rw [Formula.realize_relabel, hassign]
    rfl
  have hform (x : Fin k → L.carrier) (t : Fin c.m → L.RV) :
      c.addDummyParam.formL L ![y] Fin.elim0 x t = c.formL L Fin.elim0 Fin.elim0 x t := by
    change ∑ j : Fin c.form.r,
        ((c.form.pres j).relabel (liftParam0Vars k c.m)).valueL L
          (c.addDummyParam.assignL L ![y] Fin.elim0 x t) =
      ∑ j : Fin c.form.r,
        (c.form.pres j).valueL L (c.assignL L Fin.elim0 Fin.elim0 x t)
    refine Finset.sum_congr rfl fun j _ => ?_
    have hHolds (u : RVLUnit L.carrier) :
        ((c.form.pres j).relabel (liftParam0Vars k c.m)).HoldsL L
          (c.addDummyParam.assignL L ![y] Fin.elim0 x t) u ↔
        (c.form.pres j).HoldsL L (c.assignL L Fin.elim0 Fin.elim0 x t) u := by
      change ((c.form.pres j).graph.relabel (Sum.map (liftParam0Vars k c.m) id)).Realize
        (M := Pointed L.K L.pt) _ ↔ _
      rw [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id, hassign]
      rfl
    have hex : (∃! u : RVLUnit L.carrier,
        ((c.form.pres j).relabel (liftParam0Vars k c.m)).HoldsL L
          (c.addDummyParam.assignL L ![y] Fin.elim0 x t) u) ↔
        (∃! u : RVLUnit L.carrier,
          (c.form.pres j).HoldsL L (c.assignL L Fin.elim0 Fin.elim0 x t) u) :=
      existsUnique_congr hHolds
    unfold PresCode.valueL
    by_cases h1 : ∃! u : RVLUnit L.carrier,
        ((c.form.pres j).relabel (liftParam0Vars k c.m)).HoldsL L
          (c.addDummyParam.assignL L ![y] Fin.elim0 x t) u
    · have h2 := hex.mp h1
      simp only [h1, h2, ↓reduceDIte]
      have heq : h1.choose = h2.choose :=
        h2.choose_spec.2 h1.choose ((hHolds _).mp h1.choose_spec.1)
      rw [heq]
      rfl
    · have h2 : ¬ ∃! u : RVLUnit L.carrier,
          (c.form.pres j).HoldsL L (c.assignL L Fin.elim0 Fin.elim0 x t) u :=
        fun h => h1 (hex.mpr h)
      simp only [h1, h2, ↓reduceDIte]
  unfold VFCode.volL
  refine tsum_congr fun t => ?_
  rw [hfibre t]
  exact MeasureTheory.lintegral_congr fun x => by rw [hform x t]

end DummyParam

/-! ### Root conjugation and transport of objects, codes, functions, and families -/

section RootConjugation

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- **Paper I, Lemma 6.1 (2)** (wrapper taking `IsRootAt`): in a strongly `κ`-homogeneous model
`(M, ϖ)` of `ACVF ∪ {ϖ ∈ 𝔪 \ 0}`, every root `y` of `D.P` is conjugate to `θ` by an
`L_RV`-automorphism of `M` fixing `ϖ`. -/
theorem exists_root_conjugate (D : PrimitivePolynomial)
    {ϖ θ y : M} (hU : ModelsTheory ϖ ACVFpt)
    {κ : Cardinal} (hκ : Cardinal.aleph0 < κ) (hhom : StronglyHomogeneous M κ)
    (hθ : IsRootAt ϖ D.P θ) (hy : IsRootAt ϖ D.P y) :
    ∃ τ : M ≃[LRV] M, τ ϖ = ϖ ∧ τ θ = y := by
  have : M ⊨ SpecialTransformations.Section6.HenselianTheory.valuedField :=
    valuedField_of_acvf (M := M)
  exact root_conjugate D.P D.irrQ hU hκ hhom
    ((isRootAt_iff_isVFRoot ϖ D.P θ).mp hθ) ((isRootAt_iff_isVFRoot ϖ D.P y).mp hy)

/-- Transporting `rootBase hc ϖ θ` along an automorphism fixing `ϖ` and sending `θ ↦ y`. -/
theorem image_rootBase (hc : CanonicalStructure.IsCanonical (M := M))
    (τ : M ≃[LRV] M) {ϖ θ y : M} (hϖ : τ ϖ = ϖ) (hθ : τ θ = y) :
    τ '' (rootBase hc ϖ θ : Set M) = (rootBase hc ϖ y : Set M) := by
  have hpair : τ '' ({ϖ, θ} : Set M) = {ϖ, y} := by
    rw [Set.image_pair, hϖ, hθ]
  exact image_definableClosure hc τ hpair

/-- Transporting `dcl(ϖ, θ, b_0, …, b_{m-1})` along an automorphism fixing `ϖ` and sending
`θ ↦ y`. -/
theorem image_rootBase_extend (hc : CanonicalStructure.IsCanonical (M := M))
    (τ : M ≃[LRV] M) {ϖ θ y : M} (hϖ : τ ϖ = ϖ) (hθ : τ θ = y)
    {m : ℕ} (b : Fin m → VF M) :
    τ '' definableClosure ({ϖ, θ} ∪ Set.range (fun i => (b i).val)) =
      definableClosure ({ϖ, y} ∪ Set.range (fun i => (autVF τ (b i)).val)) := by
  refine image_definableClosure hc τ ?_
  rw [Set.image_union, Set.image_pair, hϖ, hθ]
  congr 1
  ext z
  simp only [Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨(b i).val, ⟨i, rfl⟩, rfl⟩

/-- Transporting the real base of `ext0 S a` along an automorphism `τ`. -/
theorem image_ext0_base (τ : M ≃[LRV] M) {S₁ S₂ : Setting M}
    (hS : τ '' (S₁.C.base : Set M) = (S₂.C.base : Set M)) {n : ℕ} (a : Fin n → VF M) :
    τ '' ((ext0 S₁ a).C.base : Set M) = ((ext0 S₂ (fun i => autVF τ (a i))).C.base : Set M) := by
  rw [ext0_base_eq_dcl, ext0_base_eq_dcl]
  exact image_definableClosure S₁.hc τ (image_adjoinPt' τ hS a)

/-! #### Transport of `GammaGroundContext` and `VFCode.RealizesIn` -/

/-- Ground independence for `VFCode.RealizesIn` on `DiamondCategory.VFObject`: if a code realizes
`X` over one `GammaGroundContext` containing `T`, it realizes `X` over every `GammaGroundContext`
containing `T`. -/
theorem _root_.SpecializingHK.PaperI.Section4.VFCode.RealizesIn.extObj
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M)
    {p q k : ℕ} {c : VFCode p q k} {s : Fin p ⊕ Fin q → M}
    {T : Set M} {X : DiamondCategory.VFObject (M := M) T k}
    {C₁ C₂ : GammaGroundContext M}
    (hC₁ : T ⊆ (C₁.real : Set M)) (hC₂ : T ⊆ (C₂.real : Set M))
    (h : c.RealizesIn hc C₁.base ϖ s (Corollary727.forgetMVF C₁ hc (Bounded.extObj hC₁ X))) :
    c.RealizesIn hc C₂.base ϖ s (Corollary727.forgetMVF C₂ hc (Bounded.extObj hC₂ X)) :=
  ⟨h.arity, h.dom, h.form⟩

/-- Transport a `GammaGroundContext M` along an automorphism `τ : M ≃[LRV] M`. -/
def transportGammaGroundContext (τ : M ≃[LRV] M) (C : GammaGroundContext M) :
    GammaGroundContext M where
  model00 := C.model00
  κ := C.κ
  uncountable := C.uncountable
  saturated := C.saturated
  homogeneous := C.homogeneous
  real := C.real.comap τ.symm.toHom
  fieldBase :=
    { toVFFieldBase := SpecialTransformations.Section3.VFFieldBase.ofSubstructure
        (C.real.comap τ.symm.toHom) (fun x hx => by
          have hx' : autVF' τ.symm x ∈ C.fieldBase.field :=
            (C.fieldBase.mem_iff (autVF' τ.symm x)).mpr hx
          have hinv : ((autVF' τ.symm x)⁻¹).val ∈ C.real :=
            (C.fieldBase.mem_iff _).mp (C.fieldBase.field.inv_mem hx')
          change τ.symm (x⁻¹).val ∈ C.real
          rwa [show τ.symm (x⁻¹).val = ((autVF' τ.symm x)⁻¹).val from
            congrArg Subtype.val (autVF'_inv τ.symm x)])
      rv_lift := fun t ht htRV => by
        have ht' : τ.symm t ∈ (C.real : Set M) := ht
        have htRV' : iRV (τ.symm t) := (map_iRV τ.symm t).mpr htRV
        obtain ⟨⟨x, hx⟩, hrv⟩ := C.fieldBase.rv_lift (τ.symm t) ht' htRV'
        refine ⟨⟨autVF' τ x, ?_⟩, ?_⟩
        · change τ.symm (τ x.val) ∈ (C.real : Set M)
          rw [τ.symm_apply_apply]
          exact (C.fieldBase.mem_iff x).mp hx
        · change iRv (τ x.val) = t
          rw [← map_iRv τ x.val, hrv, τ.apply_symm_apply] }
  gamma := C.gamma.map (autGammaMulEquiv τ).toMonoidHom
  values_mem := fun t ht => by
    have ht' : (autRV' τ.symm t.val).val ∈ C.real := ht
    let t' : RV M := ⟨autRV' τ.symm t.val, fun h => t.property (Subtype.ext (by
      have hval : τ.symm t.val.val = iRVZero (M := M) := congrArg Subtype.val h
      have h0 : τ (τ.symm t.val.val) = τ (iRVZero (M := M)) := congrArg τ hval
      rw [τ.apply_symm_apply, map_iRVZero τ] at h0
      exact h0))⟩
    refine ⟨DiamondIntegral.Section2.rvFiniteValue t', C.values_mem t' ht', ?_⟩
    show autGamma' τ (DiamondIntegral.Section2.rvFiniteValue t') =
      DiamondIntegral.Section2.rvFiniteValue t
    apply Subtype.ext
    change autGammaTop' τ (Values.vrv (autRV' τ.symm t.val)) = Values.vrv t.val
    rw [autGammaTop'_vrv, autRV'_symm_apply]
  small_real := by
    let e : ↥(C.real.comap τ.symm.toHom) ≃ ↥C.real :=
      { toFun := fun x => ⟨τ.symm x.val, x.property⟩
        invFun := fun y => ⟨τ y.val, by change τ.symm (τ y.val) ∈ C.real; rw [τ.symm_apply_apply]; exact y.property⟩
        left_inv := fun x => Subtype.ext (τ.apply_symm_apply x.val)
        right_inv := fun y => Subtype.ext (τ.symm_apply_apply y.val) }
    rw [Cardinal.mk_congr e]
    exact C.small_real
  small_gamma := by
    let e : C.gamma ≃ C.gamma.map (autGammaMulEquiv τ).toMonoidHom :=
      { toFun := fun γ => ⟨autGamma' τ γ.val, ⟨γ.val, γ.property, rfl⟩⟩
        invFun := fun δ => ⟨autGamma' τ.symm δ.val, by
          obtain ⟨γ, hγ, hγδ⟩ := δ.property
          have : autGamma' τ.symm δ.val = γ := by rw [← hγδ]; exact autGamma'_apply_symm τ γ
          rwa [this]⟩
        left_inv := fun γ => Subtype.ext (autGamma'_apply_symm τ γ.val)
        right_inv := fun δ => Subtype.ext (autGamma'_symm_apply τ δ.val) }
    rw [← Cardinal.mk_congr e]
    exact C.small_gamma
  nontrivial_gamma := by
    obtain ⟨⟨γ, hγ⟩, hne⟩ := C.nontrivial_gamma
    refine ⟨⟨autGamma' τ γ, ⟨γ, hγ, rfl⟩⟩, fun h => hne ?_⟩
    exact (autGammaMulEquiv τ).injective (h.trans (autGamma'_one τ).symm)

theorem transportGammaGroundContext_real (τ : M ≃[LRV] M) (C : GammaGroundContext M) :
    ((transportGammaGroundContext τ C).real : Set M) = τ '' (C.real : Set M) := by
  ext x
  change τ.symm x ∈ C.real ↔ x ∈ τ '' (C.real : Set M)
  constructor
  · intro hx
    exact ⟨τ.symm x, hx, τ.apply_symm_apply x⟩
  · rintro ⟨y, hy, rfl⟩
    rwa [τ.symm_apply_apply]

/-- **Transport of `VFCode.RealizesIn` along an automorphism fixing `ϖ`**: if a code `c` realizes
`A` at parameters `s`, then the exact same code `c` realizes `transportObj τ hT A` at `τ ∘ s`. -/
theorem _root_.SpecializingHK.PaperI.Section4.VFCode.RealizesIn.transport
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M)
    (τ : M ≃[LRV] M) (hϖ : τ ϖ = ϖ)
    {p q k : ℕ} {c : VFCode p q k} {s : Fin p ⊕ Fin q → M}
    {T₁ T₂ : Set M} (hT : τ '' T₁ = T₂)
    {A : DiamondCategory.VFObject (M := M) T₁ k}
    {C₁ C₂ : GammaGroundContext M}
    (hC₁ : T₁ ⊆ (C₁.real : Set M)) (hC₂ : T₂ ⊆ (C₂.real : Set M))
    (h : c.RealizesIn hc C₁.base ϖ s (Corollary727.forgetMVF C₁ hc (Bounded.extObj hC₁ A))) :
    c.RealizesIn hc C₂.base ϖ (τ ∘ s)
      (Corollary727.forgetMVF C₂ hc (Bounded.extObj hC₂ (transportObj τ hT A))) := by
  have harity : A.labels = c.m := h.arity
  refine ⟨harity, ?_, ?_⟩
  · intro x' t'
    let x : Fin k → VF M := fun i => autVF' τ.symm (x' i)
    let t : Fin c.m → CanonicalRV.RVSort M := fun j => autRV' τ.symm (t' j)
    have hpair : (x', fun j => t' (Fin.cast harity j)) =
        autMixed' τ rfl (x, fun j => t (Fin.cast harity j)) := by
      refine Prod.ext (funext fun i => (autVF'_symm_apply τ (x' i)).symm)
        (funext fun j => (autRV'_symm_apply τ (t' (Fin.cast harity j))).symm)
    change (x', fun j => t' (Fin.cast harity j)) ∈ (transportObj τ hT A).carrier.carrier ↔ _
    rw [transportObj_carrier, hpair, (autMixed'_bijective τ rfl).1.mem_set_image]
    refine (h.dom x t).trans ?_
    have hcomp : τ ∘ Sum.elim s (Sum.elim (fun i => (x i).val) (fun j => (t j).val)) =
        Sum.elim (τ ∘ s) (Sum.elim (fun i => (x' i).val) (fun j => (t' j).val)) := by
      funext u
      rcases u with u | (i | j)
      · rfl
      · exact τ.apply_symm_apply (x' i).val
      · exact τ.apply_symm_apply (t' j).val
    conv_rhs => rw [← hcomp, ← hϖ]
    exact (holds_equiv τ c.dom _).symm
  · intro w'
    have hw'mem : w'.val ∈ (transportObj τ hT A).carrier.carrier := w'.property
    let w : DiamondIntegral.Section2.Mixed M k A.labels := autMixed' τ.symm rfl w'.val
    have hww' : autMixed' τ rfl w = w'.val := autMixed'_symm_apply τ rfl w'.val
    have hwmem : w ∈ A.carrier.carrier := by
      rw [transportObj_carrier, ← hww', (autMixed'_bijective τ rfl).1.mem_set_image] at hw'mem
      exact hw'mem
    obtain ⟨γ, hγ, hprod⟩ := h.form ⟨w, hwmem⟩
    refine ⟨fun j => autGamma' τ (γ j), fun j => ?_, ?_⟩
    · obtain ⟨t, ht, hpow⟩ := hγ j
      let t' : RV M := ⟨autRV' τ t.val, fun h0 => t.property (Subtype.ext (by
        have hval : τ t.val.val = iRVZero (M := M) := congrArg Subtype.val h0
        exact τ.injective (hval.trans (map_iRVZero τ).symm)))⟩
      refine ⟨t', fun u hu => ?_, ?_⟩
      · have hcomp : τ ∘ Sum.elim (Sum.elim s (Sum.elim (fun i => (w.1 i).val)
            (fun j => (w.2 (Fin.cast harity.symm j)).val))) (fun _ : Fin 1 => τ.symm u) =
            Sum.elim (Sum.elim (τ ∘ s) (Sum.elim (fun i => (w'.val.1 i).val)
              (fun j => (w'.val.2 (Fin.cast harity.symm j)).val))) (fun _ : Fin 1 => u) := by
          funext z
          rcases z with (a | (i | r)) | _
          · rfl
          · exact τ.apply_symm_apply (w'.val.1 i).val
          · exact τ.apply_symm_apply (w'.val.2 (Fin.cast harity.symm r)).val
          · exact τ.apply_symm_apply u
        have hholds : Holds ϖ (c.form.pres j).graph
            (Sum.elim (Sum.elim (τ ∘ s) (Sum.elim (fun i => (w'.val.1 i).val)
              (fun j => (w'.val.2 (Fin.cast harity.symm j)).val))) (fun _ : Fin 1 => u)) ↔
            Holds ϖ (c.form.pres j).graph
              (Sum.elim (Sum.elim s (Sum.elim (fun i => (w.1 i).val)
                (fun j => (w.2 (Fin.cast harity.symm j)).val))) (fun _ : Fin 1 => τ.symm u)) := by
          rw [← hcomp]
          have heq := holds_equiv τ (c.form.pres j).graph
            (Sum.elim (Sum.elim s (Sum.elim (fun i => (w.1 i).val)
              (fun j => (w.2 (Fin.cast harity.symm j)).val))) (fun _ : Fin 1 => τ.symm u)) (ϖ := ϖ)
          rwa [hϖ] at heq
        exact hholds.trans ((ht (τ.symm u) ((map_iRV τ.symm u).mpr hu)).trans τ.toEquiv.symm_apply_eq)
      · change (autGammaMulEquiv τ (γ j)) ^ (c.form.pres j).n =
          DiamondIntegral.Section2.rvFiniteValue t'
        rw [← map_pow, hpow]
        rfl
    · change DiamondIntegral.Section6.gammaMapValue (transportObj τ hT A).form w' = _
      have hsub : w' = ⟨autMixed' τ rfl w, hww'.symm ▸ w'.property⟩ := Subtype.ext hww'.symm
      rw [hsub, transportObj_form_value τ hT A w hwmem]
      change DiamondIntegral.Section6.gammaMapValue A.form ⟨w, hwmem⟩ = _ at hprod
      change autGammaMulEquiv τ (DiamondIntegral.Section6.gammaMapValue A.form ⟨w, hwmem⟩) = _
      rw [hprod, map_prod]
      rfl

/-! #### Further compatibility lemmas for `transportSettingFun`, `IRep`, `IFn`, and families -/

section FunAndIFnTransport

variable {S₁ S₂ : Setting M}

/-- `transportSettingFun` preserves pointwise products of functions. -/
theorem transportSettingFun_mul (τ : M ≃[LRV] M)
    (hS : τ '' (S₁.C.base : Set M) = (S₂.C.base : Set M)) {n : ℕ} (f g : S₁.Fun n) :
    transportSettingFun τ hS (f * g) =
      transportSettingFun τ hS f * transportSettingFun τ hS g := by
  refine Setting.Fun.ext fun b => ?_
  let a : Fin n → VF M := fun i => autVF' τ.symm (b i)
  have hb : (fun i => autVF' τ (a i)) = b := funext fun i => autVF'_symm_apply τ (b i)
  rw [← hb, transportSettingFun_value, Setting.Fun.value_mul, Setting.Fun.value_mul,
    transportSettingFun_value, transportSettingFun_value, map_mul]

/-- `transportSettingFun` commutes with integration `Setting.Fun.integral`. -/
theorem transportSettingFun_integral (τ : M ≃[LRV] M)
    (hS : τ '' (S₁.C.base : Set M) = (S₂.C.base : Set M)) {n : ℕ} (f : S₁.Fun n) :
    Setting.Fun.integral S₂ (transportSettingFun τ hS f) =
      transportKRC S₁.hc τ hS (Setting.Fun.integral S₁ f) := by
  induction f using Quotient.inductionOn with | _ R =>
    have hlist (L : List (Bounded.HomRep (M := M) (S₁.C.base : Set M) n)) :
        ((L.map (transportHomRep τ hS)).map fun X =>
          Bounded.toKRC S₂.hc (ModelValueGroup M) (S₂.C.base : Set M) (Bounded.cls S₂.hc X.2)).sum =
        transportKRCEquiv S₁.hc τ hS
          (L.map fun X =>
            Bounded.toKRC S₁.hc (ModelValueGroup M) (S₁.C.base : Set M) (Bounded.cls S₁.hc X.2)).sum := by
      rw [map_list_sum, List.map_map, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun X _ => ?_)
      exact (transportKRCEquiv_cls_obj S₁.hc τ hS X.2).symm
    change ((R.pos.map (transportHomRep τ hS)).map fun X =>
          Bounded.toKRC S₂.hc (ModelValueGroup M) (S₂.C.base : Set M) (Bounded.cls S₂.hc X.2)).sum -
        ((R.neg.map (transportHomRep τ hS)).map fun X =>
          Bounded.toKRC S₂.hc (ModelValueGroup M) (S₂.C.base : Set M) (Bounded.cls S₂.hc X.2)).sum =
      transportKRCEquiv S₁.hc τ hS
        ((R.pos.map fun X =>
            Bounded.toKRC S₁.hc (ModelValueGroup M) (S₁.C.base : Set M) (Bounded.cls S₁.hc X.2)).sum -
          (R.neg.map fun X =>
            Bounded.toKRC S₁.hc (ModelValueGroup M) (S₁.C.base : Set M) (Bounded.cls S₁.hc X.2)).sum)
    rw [hlist, hlist, ← map_sub]

/-- `transportSettingFun` commutes with coordinate permutations `Setting.Fun.permute`. -/
theorem transportSettingFun_permute (τ : M ≃[LRV] M)
    (hS : τ '' (S₁.C.base : Set M) = (S₂.C.base : Set M)) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (f : S₁.Fun n) :
    transportSettingFun τ hS (Setting.Fun.permute S₁ σ f) =
      Setting.Fun.permute S₂ σ (transportSettingFun τ hS f) := by
  refine Setting.Fun.ext fun b => ?_
  let a : Fin n → VF M := fun i => autVF' τ.symm (b i)
  have hb : (fun i => autVF' τ (a i)) = b := funext fun i => autVF'_symm_apply τ (b i)
  have hcomp : (fun i => autVF' τ ((a ∘ σ.symm) i)) = b ∘ σ.symm :=
    funext fun i => autVF'_symm_apply τ (b (σ.symm i))
  have hImg : τ '' Bounded.adjoinPt (S₁.C.base : Set M) (a ∘ σ.symm) =
      Bounded.adjoinPt (S₂.C.base : Set M) (b ∘ σ.symm) := by
    rw [← hcomp]; exact image_adjoinPt' τ hS (a ∘ σ.symm)
  have h1 : Agr S₁.hc (Setting.Fun.value S₁ (Setting.Fun.permute S₁ σ f) a)
      (Setting.Fun.value S₁ f (a ∘ σ.symm)) :=
    Setting.Fun.permute_value σ f (a ∘ σ.symm) a (by funext i; simp)
  have h2 : Agr S₂.hc (Setting.Fun.value S₂ (Setting.Fun.permute S₂ σ (transportSettingFun τ hS f)) b)
      (Setting.Fun.value S₂ (transportSettingFun τ hS f) (b ∘ σ.symm)) :=
    Setting.Fun.permute_value σ (transportSettingFun τ hS f) (b ∘ σ.symm) b (by funext i; simp)
  rw [← hb]
  have h1' := (transportKRCEquiv_agr_iff S₁.hc τ (image_adjoinPt' τ hS a) hImg _ _).mpr h1
  rw [← transportSettingFun_value τ hS (Setting.Fun.permute S₁ σ f) a,
    ← transportSettingFun_value_eq τ hS f (a ∘ σ.symm) (b ∘ σ.symm) hcomp hImg] at h1'
  rw [hb] at h1' ⊢
  exact Agr.eq (h1'.trans h2.symm (fun c hc => Bounded.definable₁_of_mem (Or.inl (by
    rcases hc with hc | ⟨i, rfl⟩
    · exact Or.inl hc
    · exact Or.inr ⟨σ.symm i, rfl⟩))))

/-- `transportSettingFun` commutes with partial integration `Setting.Fun.prPerm`. -/
theorem transportSettingFun_prPerm (τ : M ≃[LRV] M)
    (hS : τ '' (S₁.C.base : Set M) = (S₂.C.base : Set M)) {n m : ℕ}
    (σ : Equiv.Perm (Fin (n + m))) (f : S₁.Fun (n + m)) :
    transportSettingFun τ hS (Setting.Fun.prPerm S₁ σ f) =
      Setting.Fun.prPerm S₂ σ (transportSettingFun τ hS f) := by
  unfold Setting.Fun.prPerm
  rw [transportSettingFun_pint, transportSettingFun_permute]

/-- `transportSettingFun` carries functions supported on `A` (`InsideOn S₁ A`) to functions
supported on the transported set `(fun x i => autVF τ (x i)) '' A`. -/
theorem transportSettingFun_insideOn (τ : M ≃[LRV] M)
    (hS : τ '' (S₁.C.base : Set M) = (S₂.C.base : Set M)) {n : ℕ}
    {A : Set (Fin n → VF M)} {f : S₁.Fun n} (hf : Setting.Fun.InsideOn S₁ A f) :
    Setting.Fun.InsideOn S₂ ((fun x : Fin n → VF M => fun i => autVF τ (x i)) '' A)
      (transportSettingFun τ hS f) := by
  obtain ⟨R, hR, rfl⟩ := hf
  refine ⟨transportRep τ hS R, ⟨?_, ?_⟩, rfl⟩
  · intro Y hY a' ha'
    obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hY
    cases X with | mk k B =>
      let a : Fin n → VF M := fun i => autVF' τ.symm (a' i)
      have ha'eq : (fun i => autVF' τ (a i)) = a' := funext fun i => autVF'_symm_apply τ (a' i)
      have ha : a ∉ A := fun hmem => ha' ⟨a, hmem, ha'eq⟩
      change (Bounded.fibreObject (transportObj τ hS B) a').carrier.carrier = ∅
      rw [← ha'eq, ← transportObj_fibreObject τ hS B a, transportObj_carrier, hR.1 ⟨k, B⟩ hX a ha,
        Set.image_empty]
  · intro Y hY a' ha'
    obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hY
    cases X with | mk k B =>
      let a : Fin n → VF M := fun i => autVF' τ.symm (a' i)
      have ha'eq : (fun i => autVF' τ (a i)) = a' := funext fun i => autVF'_symm_apply τ (a' i)
      have ha : a ∉ A := fun hmem => ha' ⟨a, hmem, ha'eq⟩
      change (Bounded.fibreObject (transportObj τ hS B) a').carrier.carrier = ∅
      rw [← ha'eq, ← transportObj_fibreObject τ hS B a, transportObj_carrier, hR.2 ⟨k, B⟩ hX a ha,
        Set.image_empty]

/-- If `W` is invariant under `autVF τ`, `transportSettingFun` preserves and reflects `FirstInv`. -/
theorem transportSettingFun_firstInv_iff (τ : M ≃[LRV] M)
    (hS : τ '' (S₁.C.base : Set M) = (S₂.C.base : Set M)) {n : ℕ}
    (W : Set (VF M)) (hW : ∀ x : VF M, autVF τ x ∈ W ↔ x ∈ W) (F : S₁.Fun (1 + n)) :
    FirstInv S₂ W (transportSettingFun τ hS F) ↔ FirstInv S₁ W F := by
  have happ (d : Fin 1 → VF M) (x : Fin n → VF M) :
      (fun i => autVF' τ (Fin.append d x i)) =
        Fin.append (fun i => autVF' τ (d i)) (fun i => autVF' τ (x i)) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left, Fin.append_left]
    · rw [Fin.append_right, Fin.append_right]
  constructor
  · intro h d d' x hdd'
    have hdd'' : autVF' τ (d 0) - autVF' τ (d' 0) ∈ W := by
      rw [← autVF'_sub]; exact (hW _).mpr hdd'
    have h' := h (fun i => autVF' τ (d i)) (fun i => autVF' τ (d' i)) (fun i => autVF' τ (x i)) hdd''
    rw [← happ d x, ← happ d' x, transportSettingFun_value, transportSettingFun_value] at h'
    exact (transportKRCEquiv_agr_iff S₁.hc τ (image_adjoinPt' τ hS (Fin.append d x))
      (image_adjoinPt' τ hS (Fin.append d' x)) _ _).mp h'
  · intro h d₁ d₂ x' hd₁₂
    let d : Fin 1 → VF M := fun i => autVF' τ.symm (d₁ i)
    let d' : Fin 1 → VF M := fun i => autVF' τ.symm (d₂ i)
    let x : Fin n → VF M := fun i => autVF' τ.symm (x' i)
    have hd₁ : (fun i => autVF' τ (d i)) = d₁ := funext fun i => autVF'_symm_apply τ (d₁ i)
    have hd₂ : (fun i => autVF' τ (d' i)) = d₂ := funext fun i => autVF'_symm_apply τ (d₂ i)
    have hx' : (fun i => autVF' τ (x i)) = x' := funext fun i => autVF'_symm_apply τ (x' i)
    have hdd' : d 0 - d' 0 ∈ W := by
      apply (hW (d 0 - d' 0)).mp
      change autVF' τ (d 0 - d' 0) ∈ W
      rw [autVF'_sub]
      simpa only [d, d', autVF'_symm_apply] using hd₁₂
    rw [← hd₁, ← hd₂, ← hx', ← happ d x, ← happ d' x, transportSettingFun_value,
      transportSettingFun_value]
    exact (transportKRCEquiv_agr_iff S₁.hc τ (image_adjoinPt' τ hS (Fin.append d x))
      (image_adjoinPt' τ hS (Fin.append d' x)) _ _).mpr (h d d' x hdd')

/-- Transport of an `IRep S₁ n` along `τ : M ≃[LRV] M`. -/
def transportIRep (τ : M ≃[LRV] M)
    (hS : τ '' (S₁.C.base : Set M) = (S₂.C.base : Set M)) {n : ℕ} :
    IRep S₁ n →+ IRep S₂ n where
  toFun F := ⟨transportSettingFun τ hS F.1,
    (transportSettingFun_firstInv_iff τ hS mmSet (autVF'_mem_mmSet_iff τ) F.1).mpr F.2⟩
  map_zero' := Subtype.ext (transportFnRaw_zero S₁.hc τ hS)
  map_add' F G := Subtype.ext (transportFnRaw_add S₁.hc τ hS F.1 G.1)

theorem transportIRep_mem_irepO (τ : M ≃[LRV] M)
    (hS : τ '' (S₁.C.base : Set M) = (S₂.C.base : Set M)) {n : ℕ} (F : IRep S₁ n) :
    transportIRep τ hS F ∈ irepO S₂ n ↔ F ∈ irepO S₁ n :=
  transportSettingFun_firstInv_iff τ hS ooSet (autVF'_mem_ooSet_iff τ) F.1

/-- Transport of `IFn S₁ n` along `τ : M ≃[LRV] M`. -/
def transportIFn (τ : M ≃[LRV] M)
    (hS : τ '' (S₁.C.base : Set M) = (S₂.C.base : Set M)) {n : ℕ} :
    IFn S₁ n →+ IFn S₂ n :=
  QuotientAddGroup.lift (irepO S₁ n).toAddSubgroup
    ((QuotientAddGroup.mk' (irepO S₂ n).toAddSubgroup).comp (transportIRep τ hS))
    (fun F hF => (QuotientAddGroup.eq_zero_iff _).mpr ((transportIRep_mem_irepO τ hS F).mpr hF))

theorem transportIFn_mk (τ : M ≃[LRV] M)
    (hS : τ '' (S₁.C.base : Set M) = (S₂.C.base : Set M)) {n : ℕ} (F : IRep S₁ n) :
    transportIFn τ hS (Submodule.Quotient.mk F) = Submodule.Quotient.mk (transportIRep τ hS F) :=
  rfl

/-- `transportIFn` commutes with `integralIFn` and `transportKCC`. -/
theorem transportIFn_integralIFn (τ : M ≃[LRV] M)
    (hS : τ '' (S₁.C.base : Set M) = (S₂.C.base : Set M)) {n : ℕ} (f : IFn S₁ n) :
    integralIFn S₂ n (transportIFn τ hS f) = transportKCC τ hS (integralIFn S₁ n f) := by
  induction f using Submodule.Quotient.induction_on with | _ F =>
    rw [transportIFn_mk, integralIFn_mk, integralIFn_mk, Section4.transportKCC_mk]
    apply congrArg (Ideal.Quotient.mk (fnVOIdeal S₂))
    apply Subtype.ext
    show leb (transportSettingFun τ hS F.1) = transportSettingFun τ hS (leb F.1)
    exact (transportSettingFun_pint τ hS F.1).symm

/-- `transportSettingFun` commutes with `lastSlice`. -/
theorem transportSettingFun_lastSlice (τ : M ≃[LRV] M)
    (hS : τ '' (S₁.C.base : Set M) = (S₂.C.base : Set M)) {n : ℕ}
    (F : S₁.Fun (1 + n)) (x : Fin n → VF M) :
    transportSettingFun τ (image_ext0_base τ hS x) (lastSlice S₁ F x) =
      lastSlice S₂ (transportSettingFun τ hS F) (fun i => autVF τ (x i)) := by
  refine Setting.Fun.ext fun d' => ?_
  let d : Fin 1 → VF M := fun i => autVF' τ.symm (d' i)
  have hd' : (fun i => autVF' τ (d i)) = d' := funext fun i => autVF'_symm_apply τ (d' i)
  have happ : (fun i => autVF' τ (Fin.append d x i)) = Fin.append d' (fun i => autVF' τ (x i)) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left, Fin.append_left]; exact autVF'_symm_apply τ (d' j)
    · rw [Fin.append_right, Fin.append_right]
  have hImg : τ '' Bounded.adjoinPt (S₁.C.base : Set M) (Fin.append d x) =
      Bounded.adjoinPt (S₂.C.base : Set M) (Fin.append d' (fun i => autVF' τ (x i))) := by
    rw [← happ]; exact image_adjoinPt' τ hS (Fin.append d x)
  have h1 := lastSlice_value F x d
  have h2 := lastSlice_value (transportSettingFun τ hS F) (fun i => autVF' τ (x i)) d'
  have h1' := (transportKRCEquiv_agr_iff S₁.hc τ
    (image_adjoinPt' τ (image_ext0_base τ hS x) d) hImg _ _).mpr h1
  rw [← transportSettingFun_value τ (image_ext0_base τ hS x) (lastSlice S₁ F x) d, hd',
    ← transportSettingFun_value_eq τ hS F (Fin.append d x)
      (Fin.append d' (fun i => autVF' τ (x i))) happ hImg] at h1'
  exact Agr.eq (h1'.trans h2.symm (fun c hc =>
    Bounded.definable₁_of_mem (Or.inl (adjoinPt_append_dx (fun i => autVF' τ (x i)) d' hc))))

/-- `transportIFn` commutes with `valueKCC` and `transportKCC`. -/
theorem transportIFn_valueKCC (τ : M ≃[LRV] M)
    (hS : τ '' (S₁.C.base : Set M) = (S₂.C.base : Set M)) {n : ℕ}
    (f : IFn S₁ n) (x : Fin n → VF M) :
    FourierSection4.Bdd.valueKCC (transportIFn τ hS f) (fun i => autVF τ (x i)) =
      transportKCC τ (image_ext0_base τ hS x) (FourierSection4.Bdd.valueKCC f x) := by
  induction f using Submodule.Quotient.induction_on with | _ F =>
    rw [transportIFn_mk, FourierSection4.Bdd.valueKCC_mk, FourierSection4.Bdd.valueKCC_mk]
    unfold FourierSection4.Bdd.kccAt
    rw [Section4.transportKCC_mk]
    apply congrArg (Ideal.Quotient.mk (fnVOIdeal (ext0 S₂ (fun i => autVF τ (x i)))))
    apply Subtype.ext
    exact (transportSettingFun_lastSlice τ hS F.1 x).symm

/-- `transportIFn` commutes with pointwise multiplication `mulIFn`. -/
theorem transportIFn_mulIFn (τ : M ≃[LRV] M)
    (hS : τ '' (S₁.C.base : Set M) = (S₂.C.base : Set M)) {n : ℕ} (f g : IFn S₁ n) :
    transportIFn τ hS (FourierSection4.Bdd.mulIFn S₁ n f g) =
      FourierSection4.Bdd.mulIFn S₂ n (transportIFn τ hS f) (transportIFn τ hS g) := by
  refine FourierSection4.Bdd.ifn_ext fun x' => ?_
  let x : Fin n → VF M := fun i => autVF τ.symm (x' i)
  have hx' : (fun i => autVF τ (x i)) = x' := funext fun i => autVF'_symm_apply τ (x' i)
  rw [← hx', transportIFn_valueKCC, FourierSection4.Bdd.valueKCC_mulIFn,
    FourierSection4.Bdd.valueKCC_mulIFn, map_mul, transportIFn_valueKCC, transportIFn_valueKCC]

/-- `transportIFn` maps `ifnAKCC S₁ n A` into `ifnAKCC S₂ n ((fun x i => autVF τ (x i)) '' A)`. -/
theorem transportIFn_ifnAKCC (τ : M ≃[LRV] M)
    (hS : τ '' (S₁.C.base : Set M) = (S₂.C.base : Set M)) {n : ℕ}
    {A : Set (Fin n → VF M)} {f : IFn S₁ n} (hf : f ∈ ifnAKCC S₁ n A) :
    transportIFn τ hS f ∈
      ifnAKCC S₂ n ((fun x : Fin n → VF M => fun i => autVF τ (x i)) '' A) := by
  obtain ⟨F, hF, rfl⟩ := mem_ifnA.mp hf
  refine mem_ifnA.mpr ⟨transportIRep τ hS F, fun d' x' hx' => ?_, rfl⟩
  let d : Fin 1 → VF M := fun i => autVF' τ.symm (d' i)
  let x : Fin n → VF M := fun i => autVF' τ.symm (x' i)
  have hx'eq : (fun i => autVF' τ (x i)) = x' := funext fun i => autVF'_symm_apply τ (x' i)
  have hxA : x ∉ A := fun hmem => hx' ⟨x, hmem, hx'eq⟩
  have happ : (fun i => autVF' τ (Fin.append d x i)) = Fin.append d' x' := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left, Fin.append_left]; exact autVF'_symm_apply τ (d' j)
    · rw [Fin.append_right, Fin.append_right]; exact autVF'_symm_apply τ (x' j)
  have hImg : τ '' Bounded.adjoinPt (S₁.C.base : Set M) (Fin.append d x) =
      Bounded.adjoinPt (S₂.C.base : Set M) (Fin.append d' x') := by
    rw [← happ]; exact image_adjoinPt' τ hS (Fin.append d x)
  change Setting.Fun.value S₂ (transportSettingFun τ hS F.1) (Fin.append d' x') = 0
  rw [transportSettingFun_value_eq τ hS F.1 (Fin.append d x) (Fin.append d' x') happ hImg,
    hF d x hxA, map_zero]

/-- `transportRep` commutes with `signedRep`. -/
theorem transportRep_signedRep (τ : M ≃[LRV] M) {T₁ T₂ : Set M} (hT : τ '' T₁ = T₂)
    {n r : ℕ} (k : Fin r → ℕ) (ε : Fin r → ℤ)
    (X : (i : Fin r) → DiamondCategory.VFObject (M := M) T₁ (n + k i)) :
    transportRep τ hT (signedRep k ε X) = signedRep k ε (fun i => transportObj τ hT (X i)) := by
  unfold transportRep signedRep
  congr 1 <;>
  · rw [List.map_filterMap]
    refine List.filterMap_congr fun i _ => ?_
    split_ifs <;> rfl

/-- **Transport of `KRCFamily.RepresentsAt` along an automorphism fixing `ϖ`**: the same family
of quantifier-free codes `H` represents the transported function at the transported parameters. -/
theorem _root_.SpecializingHK.PaperIII.Section3.KRCFamily.RepresentsAt.transport
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M)
    (τ : M ≃[LRV] M) (hϖ : τ ϖ = ϖ)
    {p n : ℕ} {H : KRCFamily p n} {c : Fin p → VF M}
    (hS : τ '' (S₁.C.base : Set M) = (S₂.C.base : Set M))
    {f : S₁.Fun n} (hH : H.RepresentsAt hc ϖ c S₁ f) :
    H.RepresentsAt hc ϖ (fun i => autVF τ (c i)) S₂ (transportSettingFun τ hS f) := by
  obtain ⟨X, hXrep, hXreal⟩ := hH
  refine ⟨fun i => transportObj τ hS (X i), ?_, ?_⟩
  · rw [← hXrep]
    exact congrArg (Quotient.mk _) (transportRep_signedRep τ hS H.k H.ε X).symm
  · intro i C₂ hC₂
    let C₁ := transportGammaGroundContext τ.symm C₂
    have hC₁ : (S₁.C.base : Set M) ⊆ (C₁.real : Set M) := by
      rw [transportGammaGroundContext_real, ← image_symm_eq τ hS]
      exact Set.image_mono hC₂
    have hcomp : τ ∘ vfAssign c = vfAssign (fun j => autVF τ (c j)) := by
      funext u
      rcases u with j | j
      · rfl
      · exact j.elim0
    rw [← hcomp]
    exact (hXreal i C₁ hC₁).transport hc ϖ τ hϖ hS hC₁ hC₂

/-- **Transport of `KCCFamily.RepresentsAt` along an automorphism fixing `ϖ`**: the same family
of quantifier-free codes `H` represents the transported `IFn` function at the transported
parameters. -/
theorem _root_.SpecializingHK.PaperIII.Section3.KCCFamily.RepresentsAt.transport
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M)
    (τ : M ≃[LRV] M) (hϖ : τ ϖ = ϖ)
    {p n : ℕ} {H : KCCFamily p n} {c : Fin p → VF M}
    (hS : τ '' (S₁.C.base : Set M) = (S₂.C.base : Set M))
    {f : IFn S₁ n} (hH : H.RepresentsAt hc ϖ c S₁ f) :
    H.RepresentsAt hc ϖ (fun i => autVF τ (c i)) S₂ (transportIFn τ hS f) := by
  obtain ⟨X, F, hFmk, hFrep, hXreal⟩ := hH
  refine ⟨fun i => transportObj τ hS (X i), transportIRep τ hS F, ?_, ?_, ?_⟩
  · rw [← hFmk, transportIFn_mk]
  · change transportSettingFun τ hS F.1 = Quotient.mk _ (signedRep H.k H.ε (fun i => transportObj τ hS (X i)))
    rw [hFrep]
    exact congrArg (Quotient.mk _) (transportRep_signedRep τ hS H.k H.ε X)
  · intro i C₂ hC₂
    let C₁ := transportGammaGroundContext τ.symm C₂
    have hC₁ : (S₁.C.base : Set M) ⊆ (C₁.real : Set M) := by
      rw [transportGammaGroundContext_real, ← image_symm_eq τ hS]
      exact Set.image_mono hC₂
    have hcomp : τ ∘ vfAssign c = vfAssign (fun j => autVF τ (c j)) := by
      funext u
      rcases u with j | j
      · rfl
      · exact j.elim0
    rw [← hcomp]
    exact (hXreal i C₁ hC₁).transport hc ϖ τ hϖ hS hC₁ hC₂

end FunAndIFnTransport

/-! #### Root-conjugate families over `𝕊_ϖ` -/

section RootFamilies

variable (hc : CanonicalStructure.IsCanonical (M := M))
  (D : PrimitivePolynomial) (ϖ θ : M)
  (hU : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ D.P θ)
  (S : PaperBase M) (hS : S.base = rootBase hc ϖ θ)

include hS in
/-- Given a `KRCFamily (1 + m) n` representing a family `f b` at the fixed root `θ` over
`(fourierSetting hc S).extendVF b` for all `b` satisfying `C(θ, b)`, transporting along root
conjugation makes the exact same `KRCFamily (1 + m) n` represent the transported function at every
`(y, b)` satisfying `familyBaseE D.P C` over `settingAt hc (pointedBaseOf hc ϖ hU S) (Fin.append ![y] b)`. -/
theorem krcFamily_representsAt_rootConjugate {m n : ℕ}
    (C : LRVpt.Formula (Fin (1 + m) ⊕ Fin 0))
    (f : (b : Fin m → VF M) → ((fourierSetting hc S).extendVF b).Fun n)
    (H : KRCFamily (1 + m) n)
    (hH : ∀ b : Fin m → VF M,
      Holds ϖ C (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      H.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) ((fourierSetting hc S).extendVF b) (f b))
    (c : Fin (1 + m) → VF M)
    (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl 0)) (vfAssign c))
    (hcC : Holds ϖ C (vfAssign c)) :
    let S₀ := pointedBaseOf hc ϖ hU S
    ∃ τ : M ≃[LRV] M, τ ϖ = ϖ ∧ τ θ = (c 0).val ∧
      let b' : Fin m → VF M := fun j => autVF τ.symm (c (Fin.natAdd 1 j))
      ∃ hBase : τ '' (((fourierSetting hc S).extendVF b').C.base : Set M) =
          ((settingAt hc S₀ c).C.base : Set M),
        Holds ϖ C (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b')) ∧
        H.RepresentsAt hc ϖ c (settingAt hc S₀ c) (transportSettingFun τ hBase (f b')) := by
  have hyRoot : IsRootAt ϖ D.P (c 0).val := by
    change (rootFormula D.P (0 : Fin 1)).Realize (M := Pointed M ϖ) ![(c 0).val]
    have h1 : (rootFormula D.P (Sum.inl (0 : Fin (1 + m)))).Realize (M := Pointed M ϖ)
        (vfAssign c) := hcRoot
    rw [rootFormula, Formula.realize_relabel] at h1 ⊢
    exact h1
  obtain ⟨τ, hϖ, hθy⟩ := exists_root_conjugate D hU S.uncountable S.homogeneous hθ hyRoot
  let b' : Fin m → VF M := fun j => autVF τ.symm (c (Fin.natAdd 1 j))
  let θv : VF M := ⟨θ, hθ.iVF⟩
  have hτc : (fun i => autVF τ (Fin.append ![θv] b' i)) = c := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left, Fin.eq_zero j]
      exact Subtype.ext hθy
    · rw [Fin.append_right]
      exact autVF'_symm_apply τ (c (Fin.natAdd 1 j))
  have hcEq : Fin.append ![c 0] (fun j => c (Fin.natAdd 1 j)) = c := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left, Fin.eq_zero j]; rfl
    · rw [Fin.append_right]
  have hBase : τ '' (((fourierSetting hc S).extendVF b').C.base : Set M) =
      ((settingAt hc (pointedBaseOf hc ϖ hU S) c).C.base : Set M) := by
    rw [extendVF_rootBase_eq hc ϖ θ hU hθ.iVF S hS b',
      image_rootBase_extend hc τ hϖ hθy b',
      ← hcEq, settingAt_append_root_base_eq hc ϖ hU (pointedBaseOf hc ϖ hU S)
        (pointedBaseOf_base hc ϖ hU S) (c 0) (fun j => c (Fin.natAdd 1 j))]
    congr 2
    ext z
    simp only [Set.mem_range, b']
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨j, congrArg Subtype.val (autVF'_symm_apply τ (c (Fin.natAdd 1 j))).symm⟩
    · rintro ⟨j, rfl⟩; exact ⟨j, congrArg Subtype.val (autVF'_symm_apply τ (c (Fin.natAdd 1 j)))⟩
  have hC' : Holds ϖ C (vfAssign (Fin.append ![θv] b')) := by
    have hcomp : τ ∘ vfAssign (Fin.append ![θv] b') = vfAssign c := by
      funext u
      rcases u with i | j
      · exact congrArg Subtype.val (congrFun hτc i)
      · exact j.elim0
    rw [← hcomp, ← hϖ] at hcC
    exact (holds_equiv τ C _).mp hcC
  refine ⟨τ, hϖ, hθy, hBase, hC', ?_⟩
  have hrep := (hH b' hC').transport hc ϖ τ hϖ hBase
  rwa [hτc] at hrep

include hS in
/-- Analogue of `krcFamily_representsAt_rootConjugate` for `KCCFamily (1 + m) n` and `IFn`. -/
theorem kccFamily_representsAt_rootConjugate {m n : ℕ}
    (C : LRVpt.Formula (Fin (1 + m) ⊕ Fin 0))
    (f : (b : Fin m → VF M) → IFn ((fourierSetting hc S).extendVF b) n)
    (H : KCCFamily (1 + m) n)
    (hH : ∀ b : Fin m → VF M,
      Holds ϖ C (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      H.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) ((fourierSetting hc S).extendVF b) (f b))
    (c : Fin (1 + m) → VF M)
    (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl 0)) (vfAssign c))
    (hcC : Holds ϖ C (vfAssign c)) :
    let S₀ := pointedBaseOf hc ϖ hU S
    ∃ τ : M ≃[LRV] M, τ ϖ = ϖ ∧ τ θ = (c 0).val ∧
      let b' : Fin m → VF M := fun j => autVF τ.symm (c (Fin.natAdd 1 j))
      ∃ hBase : τ '' (((fourierSetting hc S).extendVF b').C.base : Set M) =
          ((settingAt hc S₀ c).C.base : Set M),
        Holds ϖ C (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b')) ∧
        H.RepresentsAt hc ϖ c (settingAt hc S₀ c) (transportIFn τ hBase (f b')) := by
  have hyRoot : IsRootAt ϖ D.P (c 0).val := by
    change (rootFormula D.P (0 : Fin 1)).Realize (M := Pointed M ϖ) ![(c 0).val]
    have h1 : (rootFormula D.P (Sum.inl (0 : Fin (1 + m)))).Realize (M := Pointed M ϖ)
        (vfAssign c) := hcRoot
    rw [rootFormula, Formula.realize_relabel] at h1 ⊢
    exact h1
  obtain ⟨τ, hϖ, hθy⟩ := exists_root_conjugate D hU S.uncountable S.homogeneous hθ hyRoot
  let b' : Fin m → VF M := fun j => autVF τ.symm (c (Fin.natAdd 1 j))
  let θv : VF M := ⟨θ, hθ.iVF⟩
  have hτc : (fun i => autVF τ (Fin.append ![θv] b' i)) = c := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left, Fin.eq_zero j]
      exact Subtype.ext hθy
    · rw [Fin.append_right]
      exact autVF'_symm_apply τ (c (Fin.natAdd 1 j))
  have hcEq : Fin.append ![c 0] (fun j => c (Fin.natAdd 1 j)) = c := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left, Fin.eq_zero j]; rfl
    · rw [Fin.append_right]
  have hBase : τ '' (((fourierSetting hc S).extendVF b').C.base : Set M) =
      ((settingAt hc (pointedBaseOf hc ϖ hU S) c).C.base : Set M) := by
    rw [extendVF_rootBase_eq hc ϖ θ hU hθ.iVF S hS b',
      image_rootBase_extend hc τ hϖ hθy b',
      ← hcEq, settingAt_append_root_base_eq hc ϖ hU (pointedBaseOf hc ϖ hU S)
        (pointedBaseOf_base hc ϖ hU S) (c 0) (fun j => c (Fin.natAdd 1 j))]
    congr 2
    ext z
    simp only [Set.mem_range, b']
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨j, congrArg Subtype.val (autVF'_symm_apply τ (c (Fin.natAdd 1 j))).symm⟩
    · rintro ⟨j, rfl⟩; exact ⟨j, congrArg Subtype.val (autVF'_symm_apply τ (c (Fin.natAdd 1 j)))⟩
  have hC' : Holds ϖ C (vfAssign (Fin.append ![θv] b')) := by
    have hcomp : τ ∘ vfAssign (Fin.append ![θv] b') = vfAssign c := by
      funext u
      rcases u with i | j
      · exact congrArg Subtype.val (congrFun hτc i)
      · exact j.elim0
    rw [← hcomp, ← hϖ] at hcC
    exact (holds_equiv τ C _).mp hcC
  refine ⟨τ, hϖ, hθy, hBase, hC', ?_⟩
  have hrep := (hH b' hC').transport hc ϖ τ hϖ hBase
  rwa [hτc] at hrep

include hS in
/-- Single-function (`m = 0`) version of `krcFamily_representsAt_rootConjugate`: a `KRCFamily 1 n`
representing `f : (fourierSetting hc S).Fun n` at `![⟨θ, hθ.iVF⟩]` represents the root-conjugate
transport of `f` over `settingAt hc (pointedBaseOf hc ϖ hU S) c` for every root `c 0` of `D.P`. -/
theorem krcFamily_representsAt_rootConjugate_one {n : ℕ}
    (f : (fourierSetting hc S).Fun n) (H : KRCFamily 1 n)
    (hH : H.RepresentsAt hc ϖ ![⟨θ, hθ.iVF⟩] (fourierSetting hc S) f)
    (c : Fin 1 → VF M) (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl 0)) (vfAssign c)) :
    let S₀ := pointedBaseOf hc ϖ hU S
    ∃ τ : M ≃[LRV] M, τ ϖ = ϖ ∧ τ θ = (c 0).val ∧
      ∃ hBase : τ '' ((fourierSetting hc S).C.base : Set M) = ((settingAt hc S₀ c).C.base : Set M),
        H.RepresentsAt hc ϖ c (settingAt hc S₀ c) (transportSettingFun τ hBase f) := by
  have hyRoot : IsRootAt ϖ D.P (c 0).val := by
    change (rootFormula D.P (0 : Fin 1)).Realize (M := Pointed M ϖ) ![(c 0).val]
    have h1 : (rootFormula D.P (Sum.inl (0 : Fin 1))).Realize (M := Pointed M ϖ) (vfAssign c) := hcRoot
    rw [rootFormula, Formula.realize_relabel] at h1 ⊢
    exact h1
  obtain ⟨τ, hϖ, hθy⟩ := exists_root_conjugate D hU S.uncountable S.homogeneous hθ hyRoot
  have hcEq : ![c 0] = c := by funext i; rw [Fin.eq_zero i]; rfl
  have hτc : (fun i : Fin 1 => autVF τ ((![⟨θ, hθ.iVF⟩] : Fin 1 → VF M) i)) = c := by
    funext i; rw [Fin.eq_zero i]; exact Subtype.ext hθy
  have hBase : τ '' ((fourierSetting hc S).C.base : Set M) =
      ((settingAt hc (pointedBaseOf hc ϖ hU S) c).C.base : Set M) := by
    rw [fourierSetting_base hc S, hS, image_rootBase hc τ hϖ hθy, ← hcEq,
      settingAt_one_base_eq hc ϖ hU (pointedBaseOf hc ϖ hU S) (pointedBaseOf_base hc ϖ hU S) (c 0)]
    rfl
  refine ⟨τ, hϖ, hθy, hBase, ?_⟩
  have hrep := hH.transport hc ϖ τ hϖ hBase
  rwa [hτc] at hrep

include hS in
/-- Single-function (`m = 0`) version of `kccFamily_representsAt_rootConjugate`: a `KCCFamily 1 n`
representing `f : IFn (fourierSetting hc S) n` at `![⟨θ, hθ.iVF⟩]` represents the root-conjugate
transport of `f` over `settingAt hc (pointedBaseOf hc ϖ hU S) c` for every root `c 0` of `D.P`. -/
theorem kccFamily_representsAt_rootConjugate_one {n : ℕ}
    (f : IFn (fourierSetting hc S) n) (H : KCCFamily 1 n)
    (hH : H.RepresentsAt hc ϖ ![⟨θ, hθ.iVF⟩] (fourierSetting hc S) f)
    (c : Fin 1 → VF M) (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl 0)) (vfAssign c)) :
    let S₀ := pointedBaseOf hc ϖ hU S
    ∃ τ : M ≃[LRV] M, τ ϖ = ϖ ∧ τ θ = (c 0).val ∧
      ∃ hBase : τ '' ((fourierSetting hc S).C.base : Set M) = ((settingAt hc S₀ c).C.base : Set M),
        H.RepresentsAt hc ϖ c (settingAt hc S₀ c) (transportIFn τ hBase f) := by
  have hyRoot : IsRootAt ϖ D.P (c 0).val := by
    change (rootFormula D.P (0 : Fin 1)).Realize (M := Pointed M ϖ) ![(c 0).val]
    have h1 : (rootFormula D.P (Sum.inl (0 : Fin 1))).Realize (M := Pointed M ϖ) (vfAssign c) := hcRoot
    rw [rootFormula, Formula.realize_relabel] at h1 ⊢
    exact h1
  obtain ⟨τ, hϖ, hθy⟩ := exists_root_conjugate D hU S.uncountable S.homogeneous hθ hyRoot
  have hcEq : ![c 0] = c := by funext i; rw [Fin.eq_zero i]; rfl
  have hτc : (fun i : Fin 1 => autVF τ ((![⟨θ, hθ.iVF⟩] : Fin 1 → VF M) i)) = c := by
    funext i; rw [Fin.eq_zero i]; exact Subtype.ext hθy
  have hBase : τ '' ((fourierSetting hc S).C.base : Set M) =
      ((settingAt hc (pointedBaseOf hc ϖ hU S) c).C.base : Set M) := by
    rw [fourierSetting_base hc S, hS, image_rootBase hc τ hϖ hθy, ← hcEq,
      settingAt_one_base_eq hc ϖ hU (pointedBaseOf hc ϖ hU S) (pointedBaseOf_base hc ϖ hU S) (c 0)]
    rfl
  refine ⟨τ, hϖ, hθy, hBase, ?_⟩
  have hrep := hH.transport hc ϖ τ hϖ hBase
  rwa [hτc] at hrep

end RootFamilies

end RootConjugation

end SpecializingHK.PaperIII.Section6
