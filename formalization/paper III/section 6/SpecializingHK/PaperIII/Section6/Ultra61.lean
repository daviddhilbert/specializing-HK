import SpecializingHK.PaperIII.Section6.Spec61
import SpecializingHK.PaperIII.Section6.KCC61
import SpecializingHK.PaperIII.Section3.Ultra
import SpecializingHK.PaperI.Section6.RootBridge
import «section 2».Henselianity

/-!
# Paper III, Remark 6.1 (1): Proposition 3.8 (ultraproducts over `𝔏_E`)

Extension of Proposition 3.8 (`\label{sp:ultra}`) to the number-field base `𝕊_{E,ϖ} = dcl(ϑ, ϖ)` and
the class `𝔏_E` (`RootedLocalField D.P`) of paper I, Section 6:

> "In Proposition 3.8 the ultraproduct of the roots `ϑ_L` is named together with `ϖ*`, and
> `L* ⊨ HEN_{0,E}`."

## Contents and encodings

* **Ultraproduct with `ϖ*` and `ϑ*` named (`UltraPresentationE`)**: extends Section 3's
  `UltraPresentation` on the underlying pointed local fields `Lf i := (Tf i).toPointedLocalField`
  with a distinguished element `θK` satisfying `∀ᶠ i in 𝒰, rep θK i = Sum.inl (Tf i).theta`.
  Every `UltraPresentation` uniquely determines such `θK` (`exists_theta_ultraPresentation`,
  `theta_unique_ultraPresentation`), and Mathlib's ultraproduct gives one
  (`exists_ultraPresentationE`). Łoś's theorem holds in the expanded language
  `LRVptRoot = L_RV(ϖ, ϑ)` (`UltraPresentationE.los_rooted`).
* **Model of `HEN_{0,E}` and `ℵ₁`-saturation**: when `𝒰` contains the cutoff sets
  `{i | N < (Tf i).toPointedLocalField.p}` (`𝔉_E`), `Rooted K ϖK θK ⊨ HEN0E P`
  (`UltraPresentationE.models_HEN0E`, via paper I's `models_HEN0E_rooted_iff_isRootAt` and
  `models_HEN0E_rooted_iff`), and `L*` is `ℵ₁`-saturated both in `L_RV(ϖ)`
  (`UltraPresentationE.aleph1Saturated`) and in `L_RV(ϖ, ϑ)`
  (`UltraPresentationE.aleph1Saturated_rooted`).
* **Maps to the ultraproduct germs**: `toUltraE : Filter.Germ (largePE P) ℝ → Filter.Germ 𝒰 ℝ` and
  `toUltraCCE : Filter.Germ (largePPE P) ℂ → Filter.Germ 𝒰 ℂ` (at a chosen family of characters
  `ψf : ∀ i, ↥(Psi (Tf i).toPointedLocalField.carrier)`).
* **Placement and specialization homomorphisms (`proposition_3_8_E_spec`, `proposition_3_8_E`)**:
  given a placement of `L*` as a henselian base `S'.base` of a saturated model `(M', ϖ')` sending
  `ϖ* ↦ ϖ'` and `ϑ* ↦ θ'` (which always exists by paper I's Lemma 6.1 (1), `exists_ultraPlacement_E`),
  `θ'` is a root of `D.P` (`isRootAt_of_placement`), `𝕊'_{E,ϖ} = rootBase hc' ϖ' θ' ≤ S'.base`
  (`rootBase_le_ultraBase`), and Section 3's `proposition_3_8` (applied to
  `Lf i := (Tf i).toPointedLocalField` and the unconditional pointed subbase `pointedBaseOf`)
  produces ring homomorphisms `spR : KRC_{L*} →+* ∏_𝒰 ℝ` and `spC : KCC_{L*} →+* ∏_𝒰 ℂ` satisfying:
  - the quantifier-free code value laws on `KRC_{L*}` and `KCC_{L*}`;
  - `spC` extends `spR` and sends `exp(a)` to `(ψ_i(a_i))_𝒰`;
  - after base change from `𝕊'_{E,ϖ}`, `spR` agrees with `toUltraE ∘ spE` and `spC` agrees with
    `toUltraCCE ∘ spCE` (and with `spPsi (loc1E ...)` on `FnOmega`).

No literature hypothesis is required: `IsHenselian` for `pointedBaseOf` and for any `PaperBase` with
carrier `rootBase hc' ϖ' θ'` follows unconditionally from `DiamondIntegral.Section2.henselian_of_definableClosure_eq`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3
open DiamondIntegral.Section2 (VF)
open DiamondIntegral.Section6 DiamondIntegral.Section7
open FourierSection2 FourierSection3.Bdd

namespace SpecializingHK.PaperIII.Section6

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5
open SpecializingHK.PaperI.Section6
open SpecializingHK.PaperII.Section5 (Psi)
open SpecializingHK.PaperIII.Section3

/-! ### Ultraproduct presentations with `ϖ*` and `ϑ*` named -/

section Presentation

/-- **Remark 6.1 (1), ultraproduct of rooted local fields**: an `UltraPresentation` of the
underlying pointed local fields `(Tf i).toPointedLocalField` together with a named element `θK`
representing the ultraproduct of the roots `(Tf i).theta`. -/
structure UltraPresentationE {I : Type} {P : Polynomial ℤ} (Tf : I → RootedLocalField P)
    (𝒰 : Ultrafilter I) (K : Type) [LRV.Structure K] (ϖK θK : K)
    extends UltraPresentation (fun i => (Tf i).toPointedLocalField) 𝒰 K ϖK where
  /-- `θK` represents the sequence of roots `i ↦ (Tf i).theta` modulo `𝒰`. -/
  rep_theta : ∀ᶠ i in (𝒰 : Filter I), rep θK i = Sum.inl (Tf i).theta

variable {I : Type} {P : Polynomial ℤ} (Tf : I → RootedLocalField P) (𝒰 : Ultrafilter I)

/-- In any ultraproduct presentation of `(Tf i).toPointedLocalField`, the sequence of roots
`(Tf i).theta` lifts to a `VF` element `θK` of `L*` (via `UltraPresentation.lift_vfTuple`). -/
theorem exists_theta_ultraPresentation {K : Type} [LRV.Structure K] {ϖK : K}
    (UP : UltraPresentation (fun i => (Tf i).toPointedLocalField) 𝒰 K ϖK) :
    ∃ θK : K, iVF θK ∧ ∀ᶠ i in (𝒰 : Filter I), UP.rep θK i = Sum.inl (Tf i).theta := by
  obtain ⟨a, haVF, ha⟩ := UP.lift_vfTuple (fun i => (Tf i).toPointedLocalField) 𝒰
    (fun i => ![(Tf i).theta])
  exact ⟨a 0, haVF 0, ha 0⟩

/-- The element `θK` representing the ultraproduct of the roots `(Tf i).theta` is unique in `K`. -/
theorem theta_unique_ultraPresentation {K : Type} [LRV.Structure K] {ϖK : K}
    (UP : UltraPresentation (fun i => (Tf i).toPointedLocalField) 𝒰 K ϖK)
    {θ₁ θ₂ : K}
    (h₁ : ∀ᶠ i in (𝒰 : Filter I), UP.rep θ₁ i = Sum.inl (Tf i).theta)
    (h₂ : ∀ᶠ i in (𝒰 : Filter I), UP.rep θ₂ i = Sum.inl (Tf i).theta) :
    θ₁ = θ₂ := by
  let φ : LRVpt.Formula (Fin 2) := (Term.var (0 : Fin 2)).equal (Term.var (1 : Fin 2))
  have hreal (T : Type) [LRV.Structure T] (pt : T) (x y : T) :
      Holds pt φ ![x, y] ↔ x = y := by
    change Formula.Realize (M := Pointed T pt) φ ![x, y] ↔ x = y
    simp only [φ, Formula.realize_equal, Term.realize_var]
    rfl
  apply (hreal K ϖK θ₁ θ₂).mp
  apply (UP.los φ ![θ₁, θ₂]).mpr
  filter_upwards [h₁, h₂] with i hi₁ hi₂
  have hv : (fun a : Fin 2 => UP.rep (![θ₁, θ₂] a) i) = ![UP.rep θ₁ i, UP.rep θ₂ i] := by
    funext a
    fin_cases a <;> rfl
  rw [hv, hreal]
  exact hi₁.trans hi₂.symm

/-- Existence of an ultraproduct `L* = ∏_𝒰 L_i` with both `ϖ*` and the ultraproduct `ϑ*` of the
roots named. -/
theorem exists_ultraPresentationE :
    ∃ (K : Type) (_ : LRV.Structure K) (ϖK θK : K),
      Nonempty (UltraPresentationE Tf 𝒰 K ϖK θK) := by
  obtain ⟨K, sK, ϖK, ⟨UP⟩⟩ := exists_ultraPresentation (fun i => (Tf i).toPointedLocalField) 𝒰
  let : LRV.Structure K := sK
  obtain ⟨θK, _, hθK⟩ := exists_theta_ultraPresentation Tf 𝒰 UP
  exact ⟨K, sK, ϖK, θK, ⟨⟨UP, hθK⟩⟩⟩

variable {Tf 𝒰}

/-- The named ultraproduct root `θK` satisfies the root formula `P(θK) = 0` in `(K, ϖK)`. -/
theorem UltraPresentationE.isRootAt {K : Type} [LRV.Structure K] {ϖK θK : K}
    (UP : UltraPresentationE Tf 𝒰 K ϖK θK) : IsRootAt ϖK P θK := by
  rw [isRootAt_iff]
  apply (UP.toUltraPresentation.los (rootFormula P (0 : Fin 1)) ![θK]).mpr
  filter_upwards [UP.rep_theta] with i hi
  have hv : (fun a : Fin 1 => UP.rep (![θK] a) i) = ![Sum.inl (Tf i).theta] := by
    funext a
    fin_cases a
    exact hi
  rw [hv]
  exact (holds_rootFormula_iff_of_fieldInterpretation
    (ACVFQE.Models.ConcreteValued.fieldInterpretation (vL (Tf i).toPointedLocalField.carrier))
    (Tf i).toPointedLocalField.pt ![Sum.inl (Tf i).theta] P 0).mpr
    ⟨(Tf i).theta, rfl, (Tf i).root_eq⟩

/-- The named ultraproduct root `θK` lies in the valued-field sort of `K`. -/
theorem UltraPresentationE.theta_iVF {K : Type} [LRV.Structure K] {ϖK θK : K}
    (UP : UltraPresentationE Tf 𝒰 K ϖK θK) : iVF θK := by
  let φ : LRVpt.Formula Unit := PtTerm.isVF (Term.var ())
  have h (T : Type) [LRV.Structure T] (w x : T) :
      Holds w φ (fun _ : Unit => x) ↔ iVF x :=
    Formula.realize_rel₁ (L := LRVpt) (M := Pointed T w)
      (R := Sum.inl Rel.memVF) (t := Term.var ())
  apply (h K ϖK θK).mp
  apply (UP.toUltraPresentation.los φ (fun _ => θK)).mpr
  filter_upwards [UP.rep_theta] with i hi
  exact (h _ _ _).mpr
    (hi ▸ ACVFQE.Models.ConcreteValued.vf_inl (vL (Tf i).toPointedLocalField.carrier) (Tf i).theta)

/-- Łoś's theorem in the expanded language `LRVptRoot = L_RV(ϖ, ϑ)` for `Rooted K ϖK θK`. -/
theorem UltraPresentationE.los_rooted {K : Type} [LRV.Structure K] {ϖK θK : K}
    (UP : UltraPresentationE Tf 𝒰 K ϖK θK) {α : Type} (φ : LRVptRoot.Formula α) (v : α → K) :
    Formula.Realize (L := LRVptRoot) (M := Rooted K ϖK θK) φ v ↔
      ∀ᶠ i in (𝒰 : Filter I),
        Formula.Realize (L := LRVptRoot)
          (M := Rooted (Tf i).toPointedLocalField.K (Tf i).toPointedLocalField.pt
            (Sum.inl (Tf i).theta))
          φ (fun a => UP.rep (v a) i) := by
  let ψ : LRVpt.Formula (Unit ⊕ α) := BoundedFormula.constantsVarsEquiv φ
  have hK : Formula.Realize (L := LRVptRoot) (M := Rooted K ϖK θK) φ v ↔
      Holds ϖK ψ (Sum.elim (fun _ : Unit => θK) v) := by
    have h := BoundedFormula.realize_constantsVarsEquiv (M := Rooted K ϖK θK)
      (φ := φ) (v := v) (xs := default)
    exact h.symm
  have hi (i : I) :
      Formula.Realize (L := LRVptRoot)
        (M := Rooted (Tf i).toPointedLocalField.K (Tf i).toPointedLocalField.pt
          (Sum.inl (Tf i).theta))
        φ (fun a => UP.rep (v a) i) ↔
      Holds (Tf i).toPointedLocalField.pt ψ
        (Sum.elim (fun _ : Unit => (Sum.inl (Tf i).theta : (Tf i).toPointedLocalField.K))
          (fun a => UP.rep (v a) i)) := by
    have h := BoundedFormula.realize_constantsVarsEquiv
      (M := Rooted (Tf i).toPointedLocalField.K (Tf i).toPointedLocalField.pt
        (Sum.inl (Tf i).theta))
      (φ := φ) (v := fun a => UP.rep (v a) i) (xs := default)
    exact h.symm
  rw [hK, UP.toUltraPresentation.los ψ (Sum.elim (fun _ => θK) v)]
  refine Filter.eventually_congr ?_
  filter_upwards [UP.rep_theta] with i hθi
  rw [hi i]
  have hfun : (fun a : Unit ⊕ α => UP.rep (Sum.elim (fun _ => θK) v a) i) =
      Sum.elim (fun _ : Unit => (Sum.inl (Tf i).theta : (Tf i).toPointedLocalField.K))
        (fun a => UP.rep (v a) i) := by
    funext a
    rcases a with u | a
    · exact hθi
    · rfl
  rw [hfun]

/-- **Remark 6.1 (1), Proposition 3.8**: `L* ⊨ HEN_{0,E}` when `𝒰` contains `𝔉_E`
(`∀ N, {i | N < p_i} ∈ 𝒰`). -/
theorem UltraPresentationE.models_HEN0E
    (h𝒰 : ∀ N : ℕ, {i | N < (Tf i).toPointedLocalField.p} ∈ 𝒰)
    {K : Type} [LRV.Structure K] {ϖK θK : K} (UP : UltraPresentationE Tf 𝒰 K ϖK θK) :
    Rooted K ϖK θK ⊨ HEN0E P :=
  (models_HEN0E_rooted_iff_isRootAt ϖK θK P).mpr
    ⟨UP.toUltraPresentation.models_HEN0 (fun i => (Tf i).toPointedLocalField) 𝒰 h𝒰,
     UP.isRootAt⟩

/-- The named ultraproduct root `θK` is a semantic `VF` root of `P` in `L*` when `𝒰` contains
`𝔉_E`. -/
theorem UltraPresentationE.isVFRoot
    (h𝒰 : ∀ N : ℕ, {i | N < (Tf i).toPointedLocalField.p} ∈ 𝒰)
    {K : Type} [LRV.Structure K] {ϖK θK : K} (UP : UltraPresentationE Tf 𝒰 K ϖK θK) :
    IsVFRoot P θK :=
  ((models_HEN0E_rooted_iff ϖK θK P).mp (UP.models_HEN0E h𝒰)).2

/-- **Remark 6.1 (1), Proposition 3.8 (`ℵ₁`-saturation in `L_RV(ϖ)`)**: the ultraproduct `L*`
over an ultrafilter containing `𝔉_E` is `ℵ₁`-saturated as an `L_RV(ϖ)`-structure. -/
theorem UltraPresentationE.aleph1Saturated
    (h𝒰 : ∀ N : ℕ, {i | N < (Tf i).toPointedLocalField.p} ∈ 𝒰)
    {K : Type} [LRV.Structure K] {ϖK θK : K} (UP : UltraPresentationE Tf 𝒰 K ϖK θK) :
    Aleph1Saturated ϖK :=
  UP.toUltraPresentation.aleph1Saturated (fun i => (Tf i).toPointedLocalField) 𝒰 h𝒰

/-- **Remark 6.1 (1), Proposition 3.8 (`ℵ₁`-saturation in `L_RV(ϖ, ϑ)`)**: naming the single
constant `ϑ*` preserves `ℵ₁`-saturation, so `Rooted K ϖK θK` is `ℵ₁`-saturated in `L_RV(ϖ, ϑ)`. -/
theorem UltraPresentationE.aleph1Saturated_rooted
    (h𝒰 : ∀ N : ℕ, {i | N < (Tf i).toPointedLocalField.p} ∈ 𝒰)
    {K : Type} [LRV.Structure K] {ϖK θK : K} (UP : UltraPresentationE Tf 𝒰 K ϖK θK) :
    MarkerBridge.SatAt LRVptRoot (Rooted K ϖK θK) (Order.succ Cardinal.aleph0) := by
  intro A g hA p hp
  let g' : Unit ⊕ A → Pointed K ϖK := Sum.elim (fun _ => θK) g
  have hA' : Cardinal.mk (Unit ⊕ A) < Order.succ Cardinal.aleph0 := by
    rw [Order.lt_succ_iff, Cardinal.mk_sum, Cardinal.mk_punit, Cardinal.lift_one, Cardinal.lift_id]
    have hAle : Cardinal.mk A ≤ Cardinal.aleph0 := Order.lt_succ_iff.mp hA
    calc (1 : Cardinal) + Cardinal.mk A
        ≤ Cardinal.aleph0 + Cardinal.aleph0 :=
          add_le_add (le_of_lt Cardinal.one_lt_aleph0) hAle
      _ = Cardinal.aleph0 := Cardinal.add_eq_left le_rfl (le_refl _)
  let tr : LRVptRoot.Formula (A ⊕ Unit) → LRVpt.Formula ((Unit ⊕ A) ⊕ Unit) := fun φ =>
    Formula.relabel (Equiv.sumAssoc Unit A Unit).symm (BoundedFormula.constantsVarsEquiv φ)
  have htr (φ : LRVptRoot.Formula (A ⊕ Unit)) (b : K) :
      (tr φ).Realize (M := Pointed K ϖK) (Sum.elim g' (fun _ => b)) ↔
        φ.Realize (M := Rooted K ϖK θK) (Sum.elim g (fun _ => b)) := by
    dsimp only [tr]
    rw [Formula.realize_relabel]
    have hfun : Sum.elim g' (fun _ : Unit => b) ∘ (Equiv.sumAssoc Unit A Unit).symm =
        Sum.elim (fun _ : Unit => θK) (Sum.elim g (fun _ => b)) := by
      funext x
      rcases x with u | (a | u) <;> rfl
    rw [hfun]
    exact BoundedFormula.realize_constantsVarsEquiv (M := Rooted K ϖK θK)
      (φ := φ) (v := Sum.elim g (fun _ => b)) (xs := default)
  have hp' : MarkerBridge.FinSat (L := LRVpt) (N := Pointed K ϖK) g' (tr '' p) := by
    intro p₀ hp₀fin hp₀sub
    have hmem : ∀ ψ ∈ p₀, ∃ φ ∈ p, tr φ = ψ := fun ψ hψ => hp₀sub hψ
    choose f hf using hmem
    let q₀ : Set (LRVptRoot.Formula (A ⊕ Unit)) := Set.range (fun x : p₀ => f x.1 x.2)
    have hq₀fin : q₀.Finite := by
      have : Finite p₀ := hp₀fin.to_subtype
      exact Set.finite_range _
    have hq₀sub : q₀ ⊆ p := by
      rintro _ ⟨x, rfl⟩
      exact (hf x.1 x.2).1
    obtain ⟨b, hb⟩ := hp q₀ hq₀fin hq₀sub
    refine ⟨b, fun ψ hψ => ?_⟩
    rw [← (hf ψ hψ).2]
    exact (htr (f ψ hψ) b).mpr (hb (f ψ hψ) ⟨⟨ψ, hψ⟩, rfl⟩)
  obtain ⟨b, hb⟩ := UP.aleph1Saturated h𝒰 (Unit ⊕ A) g' hA' (tr '' p) hp'
  exact ⟨b, fun φ hφ => (htr φ b).mp (hb (tr φ) ⟨φ, hφ, rfl⟩)⟩

end Presentation

/-! ### Maps from germs over `𝔏_E` and `𝔓_E` to the ultraproduct germs -/

section UltraMaps

variable {I : Type} {P : Polynomial ℤ} (Tf : I → RootedLocalField P) (𝒰 : Ultrafilter I)

/-- When `𝒰` contains `{i | N < p_i}` for every `N`, `Tf` tends to `largePE P` along `𝒰`. -/
theorem tendsto_ultraE (h𝒰 : ∀ N : ℕ, {i | N < (Tf i).toPointedLocalField.p} ∈ 𝒰) :
    Filter.Tendsto Tf (𝒰 : Filter I) (largePE P) := by
  rw [largePE, Filter.tendsto_comap_iff]
  exact tendsto_ultra (fun i => (Tf i).toPointedLocalField) 𝒰 h𝒰

/-- **The map `ℝ^{𝔏_E}/𝔉_E → ∏_𝒰 ℝ`**: the image in the ultraproduct of a real germ along `𝔉_E`. -/
def toUltraE (h𝒰 : ∀ N : ℕ, {i | N < (Tf i).toPointedLocalField.p} ∈ 𝒰)
    (g : Filter.Germ (largePE P) ℝ) : Filter.Germ (𝒰 : Filter I) ℝ :=
  g.compTendsto Tf (tendsto_ultraE Tf 𝒰 h𝒰)

theorem toUltraE_coe (h𝒰 : ∀ N : ℕ, {i | N < (Tf i).toPointedLocalField.p} ∈ 𝒰)
    (f : RootedLocalField P → ℝ) :
    toUltraE Tf 𝒰 h𝒰 (f : Filter.Germ (largePE P) ℝ) =
      ((fun i => f (Tf i) : I → ℝ) : Filter.Germ (𝒰 : Filter I) ℝ) :=
  rfl

/-- `toUltraE` as a ring homomorphism. -/
def toUltraEHom (h𝒰 : ∀ N : ℕ, {i | N < (Tf i).toPointedLocalField.p} ∈ 𝒰) :
    Filter.Germ (largePE P) ℝ →+* Filter.Germ (𝒰 : Filter I) ℝ where
  toFun := toUltraE Tf 𝒰 h𝒰
  map_one' := rfl
  map_mul' x y := Filter.Germ.inductionOn₂ x y fun _ _ => rfl
  map_zero' := rfl
  map_add' x y := Filter.Germ.inductionOn₂ x y fun _ _ => rfl

/-- When `𝒰` contains `{i | N < p_i}` for every `N` and `ψf` chooses characters `ψ_i ∈ Ψ_{L_i}`,
`i ↦ (Tf i, ψf i)` tends to `largePPE P` along `𝒰`. -/
theorem tendsto_ultraCCE (h𝒰 : ∀ N : ℕ, {i | N < (Tf i).toPointedLocalField.p} ∈ 𝒰)
    (ψf : ∀ i, ↥(Psi (Tf i).toPointedLocalField.carrier)) :
    Filter.Tendsto (fun i => (⟨Tf i, ψf i⟩ : CharPairE P)) (𝒰 : Filter I) (largePPE P) := by
  rw [largePPE, Filter.tendsto_comap_iff]
  exact tendsto_ultraE Tf 𝒰 h𝒰

/-- **The map `ℂ^{𝔓_E}/𝔉_E → ∏_𝒰 ℂ`**: the image in the ultraproduct of a complex germ along
`𝔓_E` evaluated at the chosen characters `ψf`. -/
def toUltraCCE (h𝒰 : ∀ N : ℕ, {i | N < (Tf i).toPointedLocalField.p} ∈ 𝒰)
    (ψf : ∀ i, ↥(Psi (Tf i).toPointedLocalField.carrier))
    (g : Filter.Germ (largePPE P) ℂ) : Filter.Germ (𝒰 : Filter I) ℂ :=
  g.compTendsto (fun i => (⟨Tf i, ψf i⟩ : CharPairE P)) (tendsto_ultraCCE Tf 𝒰 h𝒰 ψf)

theorem toUltraCCE_coe (h𝒰 : ∀ N : ℕ, {i | N < (Tf i).toPointedLocalField.p} ∈ 𝒰)
    (ψf : ∀ i, ↥(Psi (Tf i).toPointedLocalField.carrier))
    (f : CharPairE P → ℂ) :
    toUltraCCE Tf 𝒰 h𝒰 ψf (f : Filter.Germ (largePPE P) ℂ) =
      ((fun i => f ⟨Tf i, ψf i⟩ : I → ℂ) : Filter.Germ (𝒰 : Filter I) ℂ) :=
  rfl

/-- `toUltraCCE` as a ring homomorphism. -/
def toUltraCCEHom (h𝒰 : ∀ N : ℕ, {i | N < (Tf i).toPointedLocalField.p} ∈ 𝒰)
    (ψf : ∀ i, ↥(Psi (Tf i).toPointedLocalField.carrier)) :
    Filter.Germ (largePPE P) ℂ →+* Filter.Germ (𝒰 : Filter I) ℂ where
  toFun := toUltraCCE Tf 𝒰 h𝒰 ψf
  map_one' := rfl
  map_mul' x y := Filter.Germ.inductionOn₂ x y fun _ _ => rfl
  map_zero' := rfl
  map_add' x y := Filter.Germ.inductionOn₂ x y fun _ _ => rfl

end UltraMaps

/-! ### Placement of `L*`, unconditional henselianity of `𝕊_ϖ` and `𝕊_{E,ϖ}`, and `𝕊'_{E,ϖ} ⊆ L*` -/

section Placement

private theorem holds_qf_embedding {K U : Type} [LRV.Structure K] [LRV.Structure U]
    (f : K ↪[LRV] U) (ϖ : K) {α : Type} (φ : LRVpt.Formula α) (hφ : φ.IsQF) (v : α → K) :
    Holds (f ϖ) φ (f ∘ v) ↔ Holds ϖ φ v := by
  let fp : Pointed K ϖ ↪[LRVpt] Pointed U (f ϖ) :=
    { toFun := f
      inj' := f.injective
      map_fun' := fun {n} fn x => by
        cases fn with
        | inl fn => exact f.map_fun fn x
        | inr fn =>
          cases n with
          | zero => cases fn; rfl
          | succ n => exact isEmptyElim fn
      map_rel' := fun {n} rel x => by
        cases rel with
        | inl rel => exact f.map_rel rel x
        | inr rel => exact isEmptyElim rel }
  let v' : α → Pointed K ϖ := v
  change BoundedFormula.Realize φ (fp ∘ v') default ↔ BoundedFormula.Realize φ v' default
  simpa only [Unique.eq_default (fp ∘ (default : Fin 0 → Pointed K ϖ))] using
    hφ.realize_embedding fp (v := v') (xs := default)

private theorem exists_vf_nontrivial_of_ACVFpt {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) :
    ∃ a : VFType (M := M), a.val = ϖ ∧ a ≠ 0 ∧
      SpecializingHK.PaperI.Section3.ambientValuation a < 1 := by
  have := valuedField_of_acvf (M := M)
  have hpt : Models ϖ pointAxiom := ((modelsTheory_ACVFpt_iff ϖ).mp hU).2.2
  have h := (models_point_iff_native
    (v := SpecializingHK.PaperI.Section3.ambientValuation (M := M))
    (hv := SpecialTransformations.Section3.Values.presentation_compatible) ϖ).mp hpt
  exact h

/-- Any `PaperBase M` whose underlying substructure is `definableClosureSubstructure hc A`
containing `ϖ` (with `M ⊨ ACVF ∪ {ϖ ∈ 𝔪 \ 0}`) is unconditionally henselian, via
`DiamondIntegral.Section2.henselian_of_definableClosure_eq`. -/
private theorem isHenselian_of_dcl_paperBase {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M))
    (ϖ : M) (hU : ModelsTheory ϖ ACVFpt)
    (A : Set M) (hϖA : ϖ ∈ A)
    (S : PaperBase M) (hS : S.base = definableClosureSubstructure hc A) :
    SpecializingHK.PaperI.Section3.IsHenselian S.base := by
  have hfield : SpecializingHK.PaperI.Section3.IsVFField S.base := by
    rw [hS]
    exact definableClosureSubstructure_isVFField hc A
  have hclosed : definableClosure (S.base : Set M) = (S.base : Set M) :=
    Set.Subset.antisymm S.isBase.dclClosed (subset_definableClosure _)
  have hhens : HenselianLocalRing (SpecializingHK.PaperI.Section3.valuationRing S.base hfield) :=
    DiamondIntegral.Section2.henselian_of_definableClosure_eq
      SpecializingHK.PaperI.Section3.ambientValuation
      SpecialTransformations.Section3.Values.presentation_compatible
      (S.base : Set M)
      ⟨SpecializingHK.PaperI.Section3.vfSubfield S.base hfield, fun _ => Iff.rfl⟩
      hclosed
  obtain ⟨ϖv, hϖv, hϖ0, hϖlt⟩ := exists_vf_nontrivial_of_ACVFpt ϖ hU
  have hϖmem : ϖv.val ∈ S.base := by
    rw [hS, hϖv]
    exact subset_definableClosure A hϖA
  exact ⟨S.isBase.vfGenerated, hfield, hhens, ⟨ϖv, hϖmem, hϖ0, ne_of_lt hϖlt⟩⟩

/-- The unconditional pointed subbase `pointedBaseOf hc ϖ hU S` (`𝕊_ϖ = dcl(ϖ)`) is henselian. -/
theorem pointedBaseOf_isHenselian {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M))
    (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) :
    SpecializingHK.PaperI.Section3.IsHenselian (pointedBaseOf hc ϖ hU S).base :=
  isHenselian_of_dcl_paperBase hc ϖ hU {ϖ} (Set.mem_singleton ϖ)
    (pointedBaseOf hc ϖ hU S) (pointedBaseOf_base hc ϖ hU S)

/-- Any `PaperBase M` with underlying substructure `rootBase hc ϖ θ` (`𝕊_{E,ϖ} = dcl(ϖ, ϑ)`) is
unconditionally henselian. -/
theorem rootBase_paperBase_isHenselian {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M))
    (ϖ θ : M) (hU : ModelsTheory ϖ ACVFpt)
    (SE : PaperBase M) (hSE : SE.base = rootBase hc ϖ θ) :
    SpecializingHK.PaperI.Section3.IsHenselian SE.base :=
  isHenselian_of_dcl_paperBase hc ϖ hU {ϖ, θ} (Set.mem_insert ϖ {θ}) SE hSE

/-- Under a placement `e : K ≃[LRV] S'.base` sending `ϖK ↦ ϖ'` and `θK ↦ θ'`, the image `θ'`
satisfies the root formula `P(θ') = 0` in `(M', ϖ')`. -/
theorem isRootAt_of_placement {I : Type} {P : Polynomial ℤ}
    {Tf : I → RootedLocalField P} {𝒰 : Ultrafilter I}
    {K : Type} [LRV.Structure K] {ϖK θK : K} (UP : UltraPresentationE Tf 𝒰 K ϖK θK)
    {M' : Type} [LRV.Structure M'] [M' ⊨ Axioms.ACVF]
    {ϖ' θ' : M'} {S' : PaperBase M'}
    {hϖ' : ϖ' ∈ S'.base} {hθ' : θ' ∈ S'.base}
    (e : K ≃[LRV] S'.base) (heϖ : e ϖK = ⟨ϖ', hϖ'⟩) (heθ : e θK = ⟨θ', hθ'⟩) :
    IsRootAt ϖ' P θ' := by
  have hK : Holds ϖK (rootFormula P (0 : Fin 1)) ![θK] := UP.isRootAt
  have hBase : Holds (⟨ϖ', hϖ'⟩ : S'.base) (rootFormula P (0 : Fin 1)) ![⟨θ', hθ'⟩] := by
    have h := (holds_equiv e (rootFormula P (0 : Fin 1)) ![θK]).mpr hK
    have hv : e ∘ ![θK] = ![⟨θ', hθ'⟩] := by
      funext j
      fin_cases j
      exact heθ
    rwa [heϖ, hv] at h
  have hM := (holds_qf_embedding S'.base.subtype (⟨ϖ', hϖ'⟩ : S'.base) (rootFormula P (0 : Fin 1))
    (rootFormula_isQF P 0) ![⟨θ', hθ'⟩]).mpr hBase
  have hv' : S'.base.subtype ∘ ![⟨θ', hθ'⟩] = ![θ'] := by
    funext j
    fin_cases j
    rfl
  rwa [hv'] at hM

/-- **Remark 6.1 (1), Proposition 3.8 (`𝕊'_{E,ϖ} ⊆ L*`)**: when `L*` is placed as a henselian
substructure `S'.base` containing `ϖ'` and `θ'`, `rootBase hc' ϖ' θ' ≤ S'.base`. -/
theorem rootBase_le_ultraBase {M' : Type} [LRV.Structure M'] [M' ⊨ Axioms.ACVF]
    (hc' : CanonicalStructure.IsCanonical (M := M'))
    (ϖ' θ' : M') (S' : PaperBase M')
    (hens' : SpecializingHK.PaperI.Section3.IsHenselian S'.base)
    (hϖ' : ϖ' ∈ S'.base) (hθ' : θ' ∈ S'.base)
    (SE : PaperBase M') (hSE : SE.base = rootBase hc' ϖ' θ') :
    SE.base ≤ S'.base := by
  rw [hSE]
  exact rootBase_le_of_isHenselian hc' S'.model00 hens' hϖ' hθ'

/-- **Existence of an ambient placement** (via paper I's Lemma 6.1 (1),
`exists_henRealization_root_with_dcl`, and `ambientGeneratedPaperBase`): every ultraproduct
presentation `UP` over an ultrafilter containing `𝔉_E` admits a placement into a henselian
realization `R` with an unconditional `PaperBase R.M` `SE` having `SE.base = rootBase R.hc R.ϖ θ'`
and `SE.base ≤ R.S.base`. -/
theorem exists_ultraPlacement_E {I : Type} {P : Polynomial ℤ}
    {Tf : I → RootedLocalField P} {𝒰 : Ultrafilter I}
    (h𝒰 : ∀ N : ℕ, {i | N < (Tf i).toPointedLocalField.p} ∈ 𝒰)
    {K : Type} [LRV.Structure K] {ϖK θK : K} (UP : UltraPresentationE Tf 𝒰 K ϖK θK) :
    ∃ (R : HenRealization) (e : K ≃[LRV] R.base) (θ' : R.M) (hθ' : θ' ∈ R.S.base)
      (SE : PaperBase R.M),
      e ϖK = R.basePt ∧ e θK = ⟨θ', hθ'⟩ ∧
      IsRootAt R.ϖ P θ' ∧
      SE.base = rootBase R.hc R.ϖ θ' ∧
      SpecializingHK.PaperI.Section3.IsHenselian SE.base ∧
      SE.base ≤ R.S.base := by
  have hHEN : ModelsTheory ϖK HEN0 :=
    UP.toUltraPresentation.models_HEN0 (fun i => (Tf i).toPointedLocalField) 𝒰 h𝒰
  have hroot : IsVFRoot P θK := UP.isVFRoot h𝒰
  obtain ⟨R, e, heϖ, _, hyAmb, hdcl⟩ := exists_henRealization_root_with_dcl ϖK θK P hHEN hroot
  let θ' : R.M := (e θK).val
  have hθ' : θ' ∈ R.S.base := (e θK).property
  have heθ : e θK = ⟨θ', hθ'⟩ := Subtype.ext rfl
  let U : PointedAmbient := PointedAmbient.ofModel00 R.hc R.S.model00 R.S.uncountable
    R.S.saturated R.S.homogeneous R.ϖ R.point
  let SE : PaperBase R.M := ambientGeneratedPaperBase U θ'
    (Sum.elim Fin.elim0 Fin.elim0 : Params 0 0 → R.M)
    hyAmb.2.1 ⟨fun i => i.elim0, fun j => j.elim0⟩
  have hSE : SE.base = rootBase R.hc R.ϖ θ' := by
    apply SetLike.ext
    intro x
    change x ∈ definableClosure (({R.ϖ, θ'} : Set R.M) ∪
      Set.range (Sum.elim Fin.elim0 Fin.elim0 : Params 0 0 → R.M)) ↔
      x ∈ definableClosure ({R.ϖ, θ'} : Set R.M)
    have hset : ({R.ϖ, θ'} : Set R.M) ∪
        Set.range (Sum.elim Fin.elim0 Fin.elim0 : Params 0 0 → R.M) = {R.ϖ, θ'} := by
      ext z
      simp only [Set.mem_union, Set.mem_range, or_iff_left_iff_imp]
      rintro ⟨i | j, _⟩
      · exact i.elim0
      · exact j.elim0
    rw [hset]
  have hU' : ModelsTheory R.ϖ ACVFpt :=
    (modelsTheory_ACVFpt_iff R.ϖ).mpr ⟨R.S.model00, native_of_canonical R.hc, R.point⟩
  have hhensE : SpecializingHK.PaperI.Section3.IsHenselian SE.base :=
    rootBase_paperBase_isHenselian R.hc R.ϖ θ' hU' SE hSE
  have hRootAt : IsRootAt R.ϖ P θ' :=
    isRootAt_of_placement UP (hϖ' := R.mem) (hθ' := hθ') e heϖ heθ
  exact ⟨R, e, θ', hθ', SE, heϖ, heθ, hRootAt, hSE, hhensE, hSE.symm ▸ hdcl⟩

end Placement

/-! ### Compatibility of `spR` and `spC` with `toKCC`, `exp`, `spE`, and `spCE` -/

section Compatibility

private theorem bcRep_signedRep_E {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {S T : PaperBase M} (hST : (S.base : Set M) ⊆ T.base)
    {n r : ℕ} (k : Fin r → ℕ) (ε : Fin r → ℤ)
    (X : (j : Fin r) → DiamondCategory.VFObject (S.base : Set M) (n + k j)) :
    bcRep hST (signedRep k ε X) =
      signedRep k ε (fun j => Bounded.extObj hST (X j)) := by
  unfold bcRep signedRep
  simp only [List.map_filterMap]
  congr 1
  · apply congrArg (fun f => (List.finRange r).filterMap f)
    funext j
    split <;> rfl
  · apply congrArg (fun f => (List.finRange r).filterMap f)
    funext j
    split <;> rfl

/-- **Real base-change compatibility over `𝕊'_{E,ϖ}`**: any ring homomorphism
`spR : KRC_{L*} →+* ∏_𝒰 ℝ` satisfying the quantifier-free code value law at `θ'` agrees after base
change from `𝕊'_{E,ϖ}` with `toUltraE ∘ spE`. -/
theorem ultra_sp_baseChange_real_E {I : Type} (D : PrimitivePolynomial)
    (Tf : I → RootedLocalField D.P) (𝒰 : Ultrafilter I)
    (h𝒰 : ∀ N : ℕ, {i | N < (Tf i).toPointedLocalField.p} ∈ 𝒰)
    {M' : Type} [LRV.Structure M'] [M' ⊨ Axioms.ACVF]
    (hc' : CanonicalStructure.IsCanonical (M := M')) [CharZero (VF M')]
    (ϖ' θ' : M') (hU' : ModelsTheory ϖ' ACVFpt) (hθ' : IsRootAt ϖ' D.P θ')
    (S' SE : PaperBase M') (hSE : SE.base = rootBase hc' ϖ' θ')
    (hhensE : SpecializingHK.PaperI.Section3.IsHenselian SE.base)
    (hSEle : (SE.base : Set M') ⊆ S'.base)
    (spR : KRC hc' (S'.base : Set M') →+* Filter.Germ (𝒰 : Filter I) ℝ)
    (hval : ∀ {k : ℕ} (X : DiamondCategory.VFObject (S'.base : Set M') k) (c : VFCode 1 0 k),
      c.IsQF →
      c.RealizesIn hc' S'.toGammaGroundContext.base ϖ' (vfAssign (![⟨θ', hθ'.iVF⟩] : Fin 1 → VF M'))
        (Corollary727.forgetMVF S'.toGammaGroundContext hc' X) →
      spR (Bounded.toKRC hc' (ModelValueGroup M') _ (Bounded.cls hc' X)) =
        ↑(fun i => qInvSqrt (Tf i).toPointedLocalField.carrier ^ k *
          (c.volL (Tf i).toPointedLocalField ![(Tf i).theta] Fin.elim0).toReal))
    (x : KRC hc' (SE.base : Set M')) :
    spR (Bounded.baseChangeKRC hc' (ModelValueGroup M') hSEle x) =
      toUltraE Tf 𝒰 h𝒰 (spE hc' D ϖ' θ' hU' hθ' SE hSE hhensE x) := by
  have heq : spR.comp (Bounded.baseChangeKRC hc' (ModelValueGroup M') hSEle) =
      (toUltraEHom Tf 𝒰 h𝒰).comp (spE hc' D ϖ' θ' hU' hθ' SE hSE hhensE) := by
    apply Ideal.Quotient.ringHom_ext
    apply DiamondRing.hom_ext
    intro k X
    obtain ⟨c, hcq, hcX⟩ := exists_vfCode_root hc' ϖ' ⟨θ', hθ'.iVF⟩ SE hSE
      (Corollary727.forgetMVF SE.toGammaGroundContext hc' X)
    change spR (Bounded.baseChangeKRC hc' (ModelValueGroup M') hSEle
      (Bounded.toKRC hc' (ModelValueGroup M') _ (Bounded.cls hc' X))) =
      toUltraE Tf 𝒰 h𝒰 (spE hc' D ϖ' θ' hU' hθ' SE hSE hhensE
        (Bounded.toKRC hc' (ModelValueGroup M') _ (Bounded.cls hc' X)))
    have hcX' : c.RealizesIn hc' S'.toGammaGroundContext.base ϖ'
        (vfAssign (![⟨θ', hθ'.iVF⟩] : Fin 1 → VF M'))
        (Corollary727.forgetMVF S'.toGammaGroundContext hc' (Bounded.extObj hSEle X)) := by
      rw [vfAssign_one]
      exact realizesIn_extObj hSEle hcX
    rw [Bounded.baseChangeKRC_toKRC, Bounded.baseChange_cls,
      hval _ c hcq hcX', (spE_cls hc' D ϖ' θ' hU' hθ' SE hSE hhensE X c hcq hcX).2]
    rfl
  exact DFunLike.congr_fun heq x

/-- **Complex base-change compatibility on `FnOmega` over `𝕊'_{E,ϖ}`**: any ring homomorphism
`spC : KCC_{L*} →+* ∏_𝒰 ℂ` satisfying the quantifier-free code law at `θ'` evaluates `[Φ]`
(for `Φ ∈ fn^b(Ω)` over `𝕊'_{E,ϖ}` with representative `R0`) to `(sp_{ψ_i}(loc1E R0 (Tf i)))_𝒰`. -/
theorem ultra_sp_baseChange_loc1_E {I : Type} {P : Polynomial ℤ}
    (Tf : I → RootedLocalField P) {l : Filter I}
    (ψf : ∀ i, ↥(Psi (Tf i).toPointedLocalField.carrier))
    {M' : Type} [LRV.Structure M'] [M' ⊨ Axioms.ACVF]
    (hc' : CanonicalStructure.IsCanonical (M := M')) [CharZero (VF M')]
    (ϖ' θ' : M') (hθ' : iVF θ')
    (S' SE : PaperBase M') (hSE : SE.base = rootBase hc' ϖ' θ')
    (hSEle : (SE.base : Set M') ⊆ S'.base)
    (spC : KCC (fourierSetting hc' S') →+* Filter.Germ l ℂ)
    (hval : ∀ {r : ℕ} (Φ : FnOmega (fourierSetting hc' S')) (k : Fin r → ℕ) (ε : Fin r → ℤ)
      (X : (j : Fin r) → DiamondCategory.VFObject (S'.base : Set M') (1 + k j))
      (c : (j : Fin r) → VFCode 1 0 (1 + k j)), (∀ j, ε j = 1 ∨ ε j = -1) →
      (∀ j, (c j).IsQF) → Quotient.mk _ (signedRep k ε X) = Φ.1 →
      (∀ j, (c j).RealizesIn hc' S'.toGammaGroundContext.base ϖ'
        (vfAssign (![⟨θ', hθ'⟩] : Fin 1 → VF M'))
        (Corollary727.forgetMVF S'.toGammaGroundContext hc' (X j))) →
      spC (Ideal.Quotient.mk _ Φ) =
        ↑(fun i => spPsi (fun d : (Tf i).toPointedLocalField.carrier =>
          ∑ j, (ε j : ℝ) * qInvSqrt (Tf i).toPointedLocalField.carrier ^ (k j) *
            ((paramFibreCode (c j)).volL (Tf i).toPointedLocalField
              (Fin.append ![(Tf i).theta] ![d]) Fin.elim0).toReal)
          (ψf i : AddChar (Tf i).toPointedLocalField.carrier ℂ)))
    (Φ : FnOmega (fourierSetting hc' SE)) (R0 : Bounded.Rep (M := M') (SE.base : Set M') 1)
    (hR0 : Quotient.mk _ R0 = Φ.1) :
    spC (FourierSection4.Bdd.kccBc hSEle (Ideal.Quotient.mk _ Φ)) =
      ↑(fun i => spPsi (loc1E hc' ϖ' θ' hθ' SE hSE R0 (Tf i))
        (ψf i : AddChar (Tf i).toPointedLocalField.carrier ℂ)) := by
  let Ψ := FourierSection4.Bdd.fnOmegaBc
    (S := fourierSetting hc' SE) (T := fourierSetting hc' S') hSEle Φ
  change spC (Ideal.Quotient.mk _ Ψ) = _
  obtain ⟨r, k, ε, X, hε, hXR⟩ := exists_signedRep R0
  have hrep : Quotient.mk _ (bcRep hSEle R0) = Ψ.1 := by
    change bcFn _ _ hSEle (Quotient.mk _ R0) = bcFn _ _ hSEle Φ.1
    exact congrArg (bcFn (fourierSetting hc' SE).hc (ModelValueGroup M') hSEle) hR0
  have hsigned : Quotient.mk _ (signedRep k ε (fun j => Bounded.extObj hSEle (X j))) = Ψ.1 :=
    (congrArg (Quotient.mk _) ((bcRep_signedRep_E hSEle k ε X).symm.trans
      (congrArg (bcRep hSEle) hXR))).trans hrep
  have hreal (j : Fin r) :
      (codeOfE hc' ϖ' θ' hθ' SE hSE (X j)).RealizesIn hc' S'.toGammaGroundContext.base ϖ'
        (vfAssign (![⟨θ', hθ'⟩] : Fin 1 → VF M'))
        (Corollary727.forgetMVF S'.toGammaGroundContext hc' (Bounded.extObj hSEle (X j))) := by
    rw [vfAssign_one]
    exact realizesIn_extObj hSEle (codeOfE_spec hc' ϖ' θ' hθ' SE hSE (X j)).2
  rw [hval Ψ k ε (fun j => Bounded.extObj hSEle (X j))
    (fun j => codeOfE hc' ϖ' θ' hθ' SE hSE (X j)) hε
    (fun j => (codeOfE_spec hc' ϖ' θ' hθ' SE hSE (X j)).1) hsigned hreal]
  apply congrArg (fun f : I → ℂ => (f : Filter.Germ l ℂ))
  funext i
  congr 1
  funext d
  simp only [mul_assoc]
  change (∑ j, (ε j : ℝ) * homLocalE hc' ϖ' θ' hθ' SE hSE ⟨k j, X j⟩ (Tf i) ![d]) =
    repLocalE hc' ϖ' θ' hθ' SE hSE R0 (Tf i) ![d]
  rw [← hXR]
  exact (signedRep_sum k ε X hε
    (fun Y => homLocalE hc' ϖ' θ' hθ' SE hSE Y (Tf i) ![d])).symm

/-- **Complex base-change compatibility on `KCC` over `𝕊'_{E,ϖ}`**:
`spC (kccBc hSEle z) = toUltraCCE Tf 𝒰 h𝒰 ψf (spCE ... z)` for every `z ∈ KCC_{𝕊'_{E,ϖ}}`. -/
theorem ultra_sp_baseChange_complex_E {I : Type} (D : PrimitivePolynomial)
    (Tf : I → RootedLocalField D.P) (𝒰 : Ultrafilter I)
    (h𝒰 : ∀ N : ℕ, {i | N < (Tf i).toPointedLocalField.p} ∈ 𝒰)
    (ψf : ∀ i, ↥(Psi (Tf i).toPointedLocalField.carrier))
    {M' : Type} [LRV.Structure M'] [M' ⊨ Axioms.ACVF]
    (hc' : CanonicalStructure.IsCanonical (M := M')) [CharZero (VF M')]
    (ϖ' θ' : M') (hU' : ModelsTheory ϖ' ACVFpt) (hθ' : IsRootAt ϖ' D.P θ')
    (S' SE : PaperBase M') (hSE : SE.base = rootBase hc' ϖ' θ')
    (hSEle : (SE.base : Set M') ⊆ S'.base)
    (spC : KCC (fourierSetting hc' S') →+* Filter.Germ (𝒰 : Filter I) ℂ)
    (hloc : ∀ (Φ : FnOmega (fourierSetting hc' SE))
      (R0 : Bounded.Rep (M := M') (SE.base : Set M') 1),
      Quotient.mk _ R0 = Φ.1 →
      spC (FourierSection4.Bdd.kccBc hSEle (Ideal.Quotient.mk _ Φ)) =
        ↑(fun i => spPsi (loc1E hc' ϖ' θ' hθ'.iVF SE hSE R0 (Tf i))
          (ψf i : AddChar (Tf i).toPointedLocalField.carrier ℂ)))
    (z : KCC (fourierSetting hc' SE)) :
    spC (FourierSection4.Bdd.kccBc hSEle z) =
      toUltraCCE Tf 𝒰 h𝒰 ψf (spCE hc' D ϖ' θ' hU' hθ' SE hSE z) := by
  obtain ⟨Φ, rfl⟩ := Ideal.Quotient.mk_surjective z
  let R0 := Quotient.out Φ.1
  rw [hloc Φ R0 (Quotient.out_eq Φ.1),
    spCE_mk hc' D ϖ' θ' hU' hθ' SE hSE Φ R0 (Quotient.out_eq Φ.1),
    toUltraCCE_coe]

/-- On `KRC_{L*} ⊆ KCC_{L*}`, `spC` extends `spR` (via `Complex.ofReal`). -/
theorem ultra_spC_toKCC {I : Type} (Lf : I → PointedLocalField) (𝒰 : Ultrafilter I)
    (ψf : ∀ i, ↥(Psi (Lf i).carrier))
    {K : Type} [LRV.Structure K] {ϖK : K} (UP : UltraPresentation Lf 𝒰 K ϖK)
    {M' : Type} [LRV.Structure M'] [M' ⊨ Axioms.ACVF]
    (hc' : CanonicalStructure.IsCanonical (M := M')) [CharZero (VF M')]
    (ϖ' : M') (hU' : ModelsTheory ϖ' ACVFpt) (S' : PaperBase M')
    (hens' : SpecializingHK.PaperI.Section3.IsHenselian S'.base) (hϖ' : ϖ' ∈ S'.base)
    (e : K ≃[LRV] S'.base)
    (spR : KRC hc' (S'.base : Set M') →+* Filter.Germ (𝒰 : Filter I) ℝ)
    (spC : KCC (fourierSetting hc' S') →+* Filter.Germ (𝒰 : Filter I) ℂ)
    (hA : ∀ {p k : ℕ} (X : DiamondCategory.VFObject (S'.base : Set M') k) (c : VFCode p 0 k),
      c.IsQF →
      ∀ (m : Fin p → VF M') (hm : ∀ j, (m j).val ∈ (S'.base : Set M')),
        c.RealizesIn hc' S'.toGammaGroundContext.base ϖ' (vfAssign m)
          (Corollary727.forgetMVF S'.toGammaGroundContext hc' X) →
        ∀ mL : ∀ i, Fin p → (Lf i).carrier,
          (∀ j, ∀ᶠ i in (𝒰 : Filter I),
            UP.rep (e.symm ⟨(m j).val, hm j⟩) i = Sum.inl (mL i j)) →
          spR (Bounded.toKRC hc' (ModelValueGroup M') _ (Bounded.cls hc' X)) =
            ↑(fun i => qInvSqrt (Lf i).carrier ^ k * (c.volL (Lf i) (mL i) Fin.elim0).toReal))
    (hB : ∀ {p r : ℕ} (Φ : FnOmega (fourierSetting hc' S')) (k : Fin r → ℕ) (ε : Fin r → ℤ)
      (X : (j : Fin r) → DiamondCategory.VFObject (S'.base : Set M') (1 + k j))
      (c : (j : Fin r) → VFCode p 0 (1 + k j)), (∀ j, ε j = 1 ∨ ε j = -1) → (∀ j, (c j).IsQF) →
      Quotient.mk _ (signedRep k ε X) = Φ.1 →
      ∀ (m : Fin p → VF M') (hm : ∀ j, (m j).val ∈ (S'.base : Set M')),
        (∀ j, (c j).RealizesIn hc' S'.toGammaGroundContext.base ϖ' (vfAssign m)
          (Corollary727.forgetMVF S'.toGammaGroundContext hc' (X j))) →
      ∀ mL : ∀ i, Fin p → (Lf i).carrier,
        (∀ j, ∀ᶠ i in (𝒰 : Filter I), UP.rep (e.symm ⟨(m j).val, hm j⟩) i = Sum.inl (mL i j)) →
        spC (Ideal.Quotient.mk _ Φ) =
          ↑(fun i => spPsi (fun d : (Lf i).carrier => ∑ j, (ε j : ℝ) * qInvSqrt (Lf i).carrier ^ (k j) *
            ((paramFibreCode (c j)).volL (Lf i) (Fin.append (mL i) ![d]) Fin.elim0).toReal)
            (ψf i : AddChar (Lf i).carrier ℂ)))
    (x : KRC hc' (S'.base : Set M')) :
    spC (toKCC (fourierSetting hc' S') x) = (spR x).map Complex.ofReal := by
  let Sf := fourierSetting hc' S'
  let mapC : Filter.Germ (𝒰 : Filter I) ℝ →+* Filter.Germ (𝒰 : Filter I) ℂ :=
    { toFun := fun g => g.map Complex.ofReal
      map_one' := rfl
      map_mul' := fun a b => Filter.Germ.inductionOn₂ a b fun f₁ f₂ =>
        Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun i => Complex.ofReal_mul (f₁ i) (f₂ i))
      map_zero' := rfl
      map_add' := fun a b => Filter.Germ.inductionOn₂ a b fun f₁ f₂ =>
        Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun i => Complex.ofReal_add (f₁ i) (f₂ i)) }
  have heq : spC.comp (toKCC Sf) = mapC.comp spR := by
    apply Ideal.Quotient.ringHom_ext
    apply DiamondRing.hom_ext
    intro k X
    let R : HenRealization :=
      { M := M'
        hc := hc'
        S := S'
        hens := hens'
        ϖ := ϖ'
        mem := hϖ'
        point := ((modelsTheory_ACVFpt_iff ϖ').mp hU').2.2
        charZero := inferInstance
        G := ModelValueGroup M'
        hv := modelValued_compatible }
    let X0 : DiamondCategory.VFObject (S'.base : Set M') (0 + k) := (Nat.zero_add k).symm ▸ X
    have hX0_cls : Bounded.toKRC hc' (ModelValueGroup M') (S'.base : Set M') (Bounded.cls hc' X0) =
        Bounded.toKRC hc' (ModelValueGroup M') (S'.base : Set M') (Bounded.cls hc' X) := by
      have h : ∀ {a b : ℕ} (he : a = b) (Y : DiamondCategory.VFObject (S'.base : Set M') a),
          Bounded.toKRC hc' (ModelValueGroup M') (S'.base : Set M') (Bounded.cls hc' (he ▸ Y)) =
            Bounded.toKRC hc' (ModelValueGroup M') (S'.base : Set M') (Bounded.cls hc' Y) := by
        intro a b he Y; subst he; rfl
      exact h (Nat.zero_add k).symm X
    obtain ⟨p, m, c, hm, hcq, hcX0⟩ :=
      exists_vfCode_realizing_vf R (Corollary727.forgetMVF S'.toGammaGroundContext hc' X0)
    have hrep_ex (j : Fin p) : ∃ f : ∀ i, (Lf i).carrier,
        ∀ᶠ i in (𝒰 : Filter I), UP.rep (e.symm ⟨(m j).val, hm j⟩) i = Sum.inl (f i) :=
      UP.exists_vfRep Lf 𝒰 (e.symm ⟨(m j).val, hm j⟩)
        ((map_iVF e.symm.toEmbedding _).mpr ((map_iVF S'.base.subtype _).mp (m j).property))
    choose mL_raw hmL_raw using hrep_ex
    let mL (i : I) (j : Fin p) : (Lf i).carrier := mL_raw j i
    have hmL (j : Fin p) : ∀ᶠ i in (𝒰 : Filter I),
        UP.rep (e.symm ⟨(m j).val, hm j⟩) i = Sum.inl (mL i j) := hmL_raw j
    let xX : KR Sf :=
      Bounded.toKRC hc' (ModelValueGroup M') (S'.base : Set M') (Bounded.cls hc' X0)
    let Φ : FnOmega Sf := algebraMap (KR Sf) (FnOmega Sf) xX
    let Y : DiamondCategory.VFObject (S'.base : Set M') ((1 + 0) + (0 + k)) :=
      prodObj hc' (Bounded.maxObj hc' (S'.base : Set M')) X0
    have hY_rep : Quotient.mk _ (signedRep (r := 1) (n := 1) (fun _ => 0 + k) (fun _ => 1)
        (fun _ => Y)) = Φ.1 := by
      let g0 : Sf.Fun 0 := Quotient.mk _ (signedRep (r := 1) (n := 0) (fun _ => k) (fun _ => 1)
        (fun _ => X0))
      have hg0_int : Setting.Fun.integral Sf g0 = xX := by
        change Bounded.Rep.integral hc' (ModelValueGroup M') _ = xX
        simp only [Bounded.Rep.integral, signedRep, List.finRange_succ, List.finRange_zero,
          List.map_nil, List.filterMap_cons, List.filterMap_nil, ↓reduceIte, List.map_cons,
          List.sum_cons, List.sum_nil, add_zero, sub_zero, Bounded.integral]
        rfl
      have hprod := SchwartzFamiliesAux.prodFun_signedRep Sf (r₁ := 1) (n := 1) (m := 0) (r₂ := 1)
        (fun _ => 0) (fun _ => 1) (fun _ => Or.inl rfl)
        (fun _ => Bounded.maxObj hc' (S'.base : Set M'))
        (fun _ => k) (fun _ => 1) (fun _ => Or.inl rfl) (fun _ => X0)
      have hmm : (Quotient.mk _ (signedRep (r := 1) (n := 1) (fun _ => 0) (fun _ => 1)
          (fun _ => Bounded.maxObj hc' (S'.base : Set M'))) : Sf.Fun 1) = mmFun Sf := rfl
      rw [hmm, FamilyKCCLawsAux.prodFun_mmFun_zero, hg0_int] at hprod
      change _ = xX • mmFun Sf
      rw [hprod]
      refine Setting.Fun.ext fun d => ?_
      change ((signedRep (fun _ : Fin 1 => 0 + k) (fun _ => 1) (fun _ => Y)).pos.map _).sum -
          ((signedRep (fun _ : Fin 1 => 0 + k) (fun _ => 1) (fun _ => Y)).neg.map _).sum =
        ((signedRep (fun _ : Fin (1 * 1) => 0 + k) (fun _ => 1 * 1) (fun _ => Y)).pos.map _).sum -
          ((signedRep (fun _ : Fin (1 * 1) => 0 + k) (fun _ => 1 * 1) (fun _ => Y)).neg.map _).sum
      rw [signedRep_sum _ _ _ (fun _ => Or.inl rfl),
        signedRep_sum _ _ _ (fun _ => Or.inl (one_mul 1))]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul, one_mul]
    let cY : VFCode p 0 ((1 + 0) + (0 + k)) :=
      SchwartzFamiliesAux.paramExtProdCode (FamilyKCCLawsAux.paramCodeM p) c
    have hcY_qf : cY.IsQF :=
      SchwartzFamiliesAux.paramExtProdCode_isQF (FamilyKCCLawsAux.paramCodeM_isQF p) hcq
    have hcY_real : cY.RealizesIn hc' S'.toGammaGroundContext.base ϖ' (vfAssign m)
        (Corollary727.forgetMVF S'.toGammaGroundContext hc' Y) := by
      have hM := FamilyKCCLawsAux.paramCodeM_realizesIn hc' ϖ' S' Sf m S'.toGammaGroundContext
        subset_rfl
      have hX0' : c.RealizesIn hc' S'.toGammaGroundContext.base ϖ' (vfAssign m)
          (Corollary727.forgetMVF S'.toGammaGroundContext hc' (Bounded.extObj subset_rfl X0)) :=
        realizesIn_extObj subset_rfl hcX0
      have hprod := SchwartzFamiliesAux.paramExtProdCode_realizesIn hc' ϖ' m
        (Bounded.maxObj hc' (S'.base : Set M')) X0
        (FamilyKCCLawsAux.paramCodeM p) c
        S'.toGammaGroundContext subset_rfl hM hX0'
      exact hprod
    change spC (toKCC Sf (Bounded.toKRC hc' (ModelValueGroup M') (S'.base : Set M') (Bounded.cls hc' X))) =
      (spR (Bounded.toKRC hc' (ModelValueGroup M') (S'.base : Set M') (Bounded.cls hc' X))).map Complex.ofReal
    rw [← hX0_cls]
    change spC (toKCC Sf xX) = (spR xX).map Complex.ofReal
    have hL : spC (toKCC Sf xX) =
        ↑(fun i => spPsi (fun d : (Lf i).carrier =>
          ∑ _j : Fin 1, ((1 : ℤ) : ℝ) * qInvSqrt (Lf i).carrier ^ (0 + k) *
            ((paramFibreCode cY).volL (Lf i) (Fin.append (mL i) ![d]) Fin.elim0).toReal)
          (ψf i : AddChar (Lf i).carrier ℂ)) :=
      hB Φ (fun _ => 0 + k) (fun _ => 1) (fun _ => Y) (fun _ => cY) (fun _ => Or.inl rfl)
        (fun _ => hcY_qf) hY_rep m hm (fun _ => hcY_real) mL hmL
    have hR : spR xX =
        ↑(fun i => qInvSqrt (Lf i).carrier ^ (0 + k) * (c.volL (Lf i) (mL i) Fin.elim0).toReal) :=
      hA X0 c hcq m hm hcX0 mL hmL
    rw [hL, hR]
    refine Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun i => ?_)
    have hfun : (fun d : (Lf i).carrier =>
        ∑ _j : Fin 1, ((1 : ℤ) : ℝ) * qInvSqrt (Lf i).carrier ^ (0 + k) *
          ((paramFibreCode cY).volL (Lf i) (Fin.append (mL i) ![d]) Fin.elim0).toReal) =
        fun d => if d ∈ maxIdeal (Lf i).carrier then
          qInvSqrt (Lf i).carrier ^ (0 + k) * (c.volL (Lf i) (mL i) Fin.elim0).toReal else 0 := by
      funext d
      simp only [Fin.sum_univ_one, Int.cast_one, one_mul]
      have happend : Fin.append (mL i) (![d] : Fin (1 + 0) → (Lf i).carrier) =
          Fin.append (mL i) (Fin.append ![d] Fin.elim0) := by
        congr 1
        funext j
        fin_cases j
        rfl
      rw [happend, SchwartzFamiliesAux.paramFibreCode_paramExtProdCode_volL _ _
          (FamilyKCCLawsAux.paramCodeM_isQF p) hcq,
        FamilyKCCLawsAux.paramFibreCode_paramCodeM_volL,
        paramFibreCode_zero_volL c hcq (Lf i) (mL i)]
      by_cases hd : d ∈ maxIdeal (Lf i).carrier <;> simp [hd]
    dsimp only
    rw [hfun]
    exact FamilyKCCLawsAux.spPsi_indicator_mm _ (ψf i).property
  exact DFunLike.congr_fun heq x

/-- On `exp(a)` for `a ∈ VF(L*)` with representatives `aL`, `spC (exp(a)) = (ψ_i(a_i))_𝒰`. -/
theorem ultra_spC_exp {I : Type} (Lf : I → PointedLocalField) (𝒰 : Ultrafilter I)
    (ψf : ∀ i, ↥(Psi (Lf i).carrier))
    {K : Type} [LRV.Structure K] {ϖK : K} (UP : UltraPresentation Lf 𝒰 K ϖK)
    {M' : Type} [LRV.Structure M'] [M' ⊨ Axioms.ACVF]
    (hc' : CanonicalStructure.IsCanonical (M := M')) [CharZero (VF M')]
    (ϖ' : M') (S' : PaperBase M') (e : K ≃[LRV] S'.base)
    (spC : KCC (fourierSetting hc' S') →+* Filter.Germ (𝒰 : Filter I) ℂ)
    (hB : ∀ {p r : ℕ} (Φ : FnOmega (fourierSetting hc' S')) (k : Fin r → ℕ) (ε : Fin r → ℤ)
      (X : (j : Fin r) → DiamondCategory.VFObject (S'.base : Set M') (1 + k j))
      (c : (j : Fin r) → VFCode p 0 (1 + k j)), (∀ j, ε j = 1 ∨ ε j = -1) → (∀ j, (c j).IsQF) →
      Quotient.mk _ (signedRep k ε X) = Φ.1 →
      ∀ (m : Fin p → VF M') (hm : ∀ j, (m j).val ∈ (S'.base : Set M')),
        (∀ j, (c j).RealizesIn hc' S'.toGammaGroundContext.base ϖ' (vfAssign m)
          (Corollary727.forgetMVF S'.toGammaGroundContext hc' (X j))) →
      ∀ mL : ∀ i, Fin p → (Lf i).carrier,
        (∀ j, ∀ᶠ i in (𝒰 : Filter I), UP.rep (e.symm ⟨(m j).val, hm j⟩) i = Sum.inl (mL i j)) →
        spC (Ideal.Quotient.mk _ Φ) =
          ↑(fun i => spPsi (fun d : (Lf i).carrier => ∑ j, (ε j : ℝ) * qInvSqrt (Lf i).carrier ^ (k j) *
            ((paramFibreCode (c j)).volL (Lf i) (Fin.append (mL i) ![d]) Fin.elim0).toReal)
            (ψf i : AddChar (Lf i).carrier ℂ)))
    (a : VF M') (ha : a.val ∈ (S'.base : Set M'))
    (aL : ∀ i, (Lf i).carrier)
    (haL : ∀ᶠ i in (𝒰 : Filter I), UP.rep (e.symm ⟨a.val, ha⟩) i = Sum.inl (aL i)) :
    spC (kccExp (fourierSetting hc' S') a ha) =
      ↑(fun i => (ψf i : AddChar (Lf i).carrier ℂ) (aL i)) := by
  let Sf := fourierSetting hc' S'
  let Φ : FnOmega Sf := ⟨ecFun Sf a ha, ecFun_inv a ha⟩
  let τ := Sf.translation (cst a) (fun _ => ha)
  let X : (j : Fin 1) → DiamondCategory.VFObject (S'.base : Set M') (1 + 0) :=
    fun _ => τ.push 0 (Bounded.maxObj hc' (S'.base : Set M'))
  have hX_rep : Quotient.mk _ (signedRep (r := 1) (n := 1) (fun _ => 0) (fun _ => 1) X) = Φ.1 := by
    have hmm : (Quotient.mk _ (signedRep (r := 1) (n := 1) (fun _ => 0) (fun _ => 1)
        (fun _ => Bounded.maxObj hc' (S'.base : Set M'))) : Sf.Fun 1) = mmFun Sf := rfl
    change _ = ecFun Sf a ha
    rw [ecFun, ← hmm]
    change _ = (Quotient.mk _ (Bounded.Rep.push τ (signedRep (r := 1) (n := 1) (fun _ => 0)
      (fun _ => 1) (fun _ => Bounded.maxObj hc' (S'.base : Set M')))) : Sf.Fun 1)
    rw [SchwartzFamiliesAux.push_signedRep]
  have hreal : (FamilyKCCLawsAux.ecCode 0).RealizesIn hc' S'.toGammaGroundContext.base ϖ'
      (vfAssign (![a] : Fin 1 → VF M'))
      (Corollary727.forgetMVF S'.toGammaGroundContext hc' (X 0)) := by
    have h := FamilyKCCLawsAux.ecCode_realizesIn hc' ϖ' S' Sf (p := 0) ![a] ha
      S'.toGammaGroundContext subset_rfl
    exact h
  have hm : ∀ j : Fin 1, ((![a] : Fin 1 → VF M') j).val ∈ (S'.base : Set M') := fun j => by
    fin_cases j; exact ha
  have hmL : ∀ j : Fin 1, ∀ᶠ i in (𝒰 : Filter I),
      UP.rep (e.symm ⟨((![a] : Fin 1 → VF M') j).val, hm j⟩) i = Sum.inl ((![aL i] : Fin 1 → _) j) :=
    fun j => by fin_cases j; exact haL
  change spC (Ideal.Quotient.mk _ Φ) = _
  rw [hB Φ (fun _ => 0) (fun _ => 1) X (fun _ => FamilyKCCLawsAux.ecCode 0)
    (fun _ => Or.inl rfl) (fun _ => FamilyKCCLawsAux.ecCode_isQF 0) hX_rep
    ![a] hm (fun _ => hreal) (fun i => ![aL i]) hmL]
  refine Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun i => ?_)
  have hfun : (fun d : (Lf i).carrier =>
      ∑ _j : Fin 1, ((1 : ℤ) : ℝ) * qInvSqrt (Lf i).carrier ^ 0 *
        ((paramFibreCode (FamilyKCCLawsAux.ecCode 0)).volL (Lf i)
          (Fin.append ![aL i] ![d]) Fin.elim0).toReal) =
      fun d => if d - aL i ∈ maxIdeal (Lf i).carrier then (1 : ℝ) else 0 := by
    funext d
    simp only [Fin.sum_univ_one, Int.cast_one, pow_zero, one_mul,
      FamilyKCCLawsAux.paramFibreCode_ecCode_volL]
    change (if d - aL i ∈ maxIdeal (Lf i).carrier then (1 : ℝ≥0∞) else 0).toReal = _
    by_cases hd : d - aL i ∈ maxIdeal (Lf i).carrier <;> simp [hd]
  dsimp only
  rw [hfun]
  exact FamilyKCCLawsAux.spPsi_indicator_translate_mm (aL i) (ψf i).property

end Compatibility

/-! ### Proposition 3.8 over `𝕊_{E,ϖ}` and `𝔏_E` -/

section Main

/-- **Remark 6.1 (1), Proposition 3.8** (placed ultraproduct over `𝔏_E`):
Let:
(i) `D : PrimitivePolynomial`, `Tf : I → RootedLocalField D.P`, and `𝒰 : Ultrafilter I` containing
the cutoff sets `{i | N < (Tf i).toPointedLocalField.p}` for all `N : ℕ`;
(ii) `ψf : ∀ i, ↥(Psi (Tf i).toPointedLocalField.carrier)` a choice of additive characters;
(iii) `UP : UltraPresentationE Tf 𝒰 K ϖK θK` an ultraproduct presentation of `L* = ∏_𝒰 L_i` with
both `ϖ* = ϖK` and `ϑ* = θK` named;
(iv) a placement of `L*` as a henselian base `S'.base` of a saturated, strongly homogeneous model
`(M', ϖ')` of `ACVF ∪ {ϖ ∈ 𝔪 \ 0}` via `e : K ≃[LRV] S'.base` sending `ϖK ↦ ϖ'` and `θK ↦ θ'`,
together with a `PaperBase M'` `SE` having `SE.base = rootBase hc' ϖ' θ'`.

Then:
- `Rooted K ϖK θK ⊨ HEN0E D.P`, and `L*` is `ℵ₁`-saturated in both `L_RV(ϖ)` and `L_RV(ϖ, ϑ)`;
- `θ'` is a root of `D.P` in `(M', ϖ')`, `SE.base` is henselian, and `𝕊'_{E,ϖ} = SE.base ≤ S'.base`;
- there exist ring homomorphisms
  ```
  spR : KRC_{L*} →+* ∏_𝒰 ℝ   and   spC : KCC_{L*} →+* ∏_𝒰 ℂ
  ```
  (obtained directly from Section 3's `proposition_3_8` on `Lf i := (Tf i).toPointedLocalField`)
  such that:
  (a) `spR([𝐗] √u⁻ᵏ) = (q_i^{-k/2} vol_{L_i}(𝐗_{m_i}))_𝒰` for every object `𝐗` defined by a
  quantifier-free code at a tuple `m` of `VF(L*)` with representatives `mL`;
  (b) `spC([Φ]) = (sp_{ψ_i}(Φ_{m_i}))_𝒰` for every `Φ ∈ fn^b(Ω)` over `L*` given by quantifier-free
  codes at `m` with representatives `mL`;
  (c) `spC` extends `spR` on `KRC_{L*} ⊆ KCC_{L*}` and sends `exp(a)` to `(ψ_i(a_i))_𝒰`;
  (d) after base change from `𝕊'_{E,ϖ}` to `L*`, `spR` agrees with `toUltraE ∘ spE`, `spC` agrees
  with `toUltraCCE ∘ spCE`, and on `[Φ]` represented by `R0` over `𝕊'_{E,ϖ}`, `spC` evaluates to
  `(sp_{ψ_i}(loc1E R0 (Tf i)))_𝒰`. -/
theorem proposition_3_8_E_spec {I : Type} (D : PrimitivePolynomial)
    (Tf : I → RootedLocalField D.P) (𝒰 : Ultrafilter I)
    (h𝒰 : ∀ N : ℕ, {i | N < (Tf i).toPointedLocalField.p} ∈ 𝒰)
    (ψf : ∀ i, ↥(Psi (Tf i).toPointedLocalField.carrier))
    {K : Type} [LRV.Structure K] {ϖK θK : K} (UP : UltraPresentationE Tf 𝒰 K ϖK θK)
    {M' : Type} [LRV.Structure M'] [M' ⊨ Axioms.ACVF]
    (hc' : CanonicalStructure.IsCanonical (M := M')) [CharZero (VF M')]
    (ϖ' θ' : M') (hU' : ModelsTheory ϖ' ACVFpt) (S' : PaperBase M')
    (hens' : SpecializingHK.PaperI.Section3.IsHenselian S'.base)
    (hϖ' : ϖ' ∈ S'.base) (hθ' : θ' ∈ S'.base)
    (e : K ≃[LRV] S'.base) (heϖ : e ϖK = ⟨ϖ', hϖ'⟩) (heθ : e θK = ⟨θ', hθ'⟩)
    (SE : PaperBase M') (hSE : SE.base = rootBase hc' ϖ' θ') :
    (Rooted K ϖK θK ⊨ HEN0E D.P) ∧
    Aleph1Saturated ϖK ∧
    MarkerBridge.SatAt LRVptRoot (Rooted K ϖK θK) (Order.succ Cardinal.aleph0) ∧
    ∃ (hθ'root : IsRootAt ϖ' D.P θ')
      (hhensE : SpecializingHK.PaperI.Section3.IsHenselian SE.base)
      (hSEle : SE.base ≤ S'.base)
      (spR : KRC hc' (S'.base : Set M') →+* Filter.Germ (𝒰 : Filter I) ℝ)
      (spC : KCC (fourierSetting hc' S') →+* Filter.Germ (𝒰 : Filter I) ℂ),
      -- (a) value on classes of objects over `L*`
      (∀ {p k : ℕ} (X : DiamondCategory.VFObject (S'.base : Set M') k) (c : VFCode p 0 k), c.IsQF →
        ∀ (m : Fin p → VF M') (hm : ∀ j, (m j).val ∈ (S'.base : Set M')),
          c.RealizesIn hc' S'.toGammaGroundContext.base ϖ' (vfAssign m)
            (Corollary727.forgetMVF S'.toGammaGroundContext hc' X) →
          ∀ mL : ∀ i, Fin p → (Tf i).toPointedLocalField.carrier,
            (∀ j, ∀ᶠ i in (𝒰 : Filter I),
              UP.rep (e.symm ⟨(m j).val, hm j⟩) i = Sum.inl (mL i j)) →
            spR (Bounded.toKRC hc' (ModelValueGroup M') _ (Bounded.cls hc' X)) =
              ↑(fun i => qInvSqrt (Tf i).toPointedLocalField.carrier ^ k *
                (c.volL (Tf i).toPointedLocalField (mL i) Fin.elim0).toReal)) ∧
      -- (b) value on `KCC_{L*}`
      (∀ {p r : ℕ} (Φ : FnOmega (fourierSetting hc' S')) (k : Fin r → ℕ) (ε : Fin r → ℤ)
        (X : (j : Fin r) → DiamondCategory.VFObject (S'.base : Set M') (1 + k j))
        (c : (j : Fin r) → VFCode p 0 (1 + k j)), (∀ j, ε j = 1 ∨ ε j = -1) → (∀ j, (c j).IsQF) →
        Quotient.mk _ (signedRep k ε X) = Φ.1 →
        ∀ (m : Fin p → VF M') (hm : ∀ j, (m j).val ∈ (S'.base : Set M')),
          (∀ j, (c j).RealizesIn hc' S'.toGammaGroundContext.base ϖ' (vfAssign m)
            (Corollary727.forgetMVF S'.toGammaGroundContext hc' (X j))) →
        ∀ mL : ∀ i, Fin p → (Tf i).toPointedLocalField.carrier,
          (∀ j, ∀ᶠ i in (𝒰 : Filter I), UP.rep (e.symm ⟨(m j).val, hm j⟩) i = Sum.inl (mL i j)) →
          spC (Ideal.Quotient.mk _ Φ) =
            ↑(fun i => spPsi (fun d : (Tf i).toPointedLocalField.carrier =>
              ∑ j, (ε j : ℝ) * qInvSqrt (Tf i).toPointedLocalField.carrier ^ (k j) *
                ((paramFibreCode (c j)).volL (Tf i).toPointedLocalField
                  (Fin.append (mL i) ![d]) Fin.elim0).toReal)
              (ψf i : AddChar (Tf i).toPointedLocalField.carrier ℂ))) ∧
      -- (c) `spC` extends `spR` and sends `exp(a)` to `(ψ_i(a_i))_𝒰`
      (∀ x : KRC hc' (S'.base : Set M'),
        spC (toKCC (fourierSetting hc' S') x) = (spR x).map Complex.ofReal) ∧
      (∀ (a : VF M') (ha : a.val ∈ (S'.base : Set M'))
        (aL : ∀ i, (Tf i).toPointedLocalField.carrier),
        (∀ᶠ i in (𝒰 : Filter I), UP.rep (e.symm ⟨a.val, ha⟩) i = Sum.inl (aL i)) →
        spC (kccExp (fourierSetting hc' S') a ha) =
          ↑(fun i => (ψf i : AddChar (Tf i).toPointedLocalField.carrier ℂ) (aL i))) ∧
      -- (d) compatibility with `spE` and `spCE` after base change from `𝕊'_{E,ϖ}`
      (∀ x : KRC hc' (SE.base : Set M'),
        spR (Bounded.baseChangeKRC hc' (ModelValueGroup M') hSEle x) =
          toUltraE Tf 𝒰 h𝒰 (spE hc' D ϖ' θ' hU' hθ'root SE hSE hhensE x)) ∧
      (∀ z : KCC (fourierSetting hc' SE),
        spC (FourierSection4.Bdd.kccBc hSEle z) =
          toUltraCCE Tf 𝒰 h𝒰 ψf (spCE hc' D ϖ' θ' hU' hθ'root SE hSE z)) ∧
      (∀ (Φ : FnOmega (fourierSetting hc' SE))
        (R0 : Bounded.Rep (M := M') (SE.base : Set M') 1),
        Quotient.mk _ R0 = Φ.1 →
        spC (FourierSection4.Bdd.kccBc hSEle (Ideal.Quotient.mk _ Φ)) =
          ↑(fun i => spPsi (loc1E hc' ϖ' θ' hθ'root.iVF SE hSE R0 (Tf i))
            (ψf i : AddChar (Tf i).toPointedLocalField.carrier ℂ))) := by
  let Lf : I → PointedLocalField := fun i => (Tf i).toPointedLocalField
  have hθ'root : IsRootAt ϖ' D.P θ' := isRootAt_of_placement UP e heϖ heθ
  have hhensE : SpecializingHK.PaperI.Section3.IsHenselian SE.base :=
    rootBase_paperBase_isHenselian hc' ϖ' θ' hU' SE hSE
  have hSEle : SE.base ≤ S'.base := rootBase_le_ultraBase hc' ϖ' θ' S' hens' hϖ' hθ' SE hSE
  let SR : PaperBase M' := pointedBaseOf hc' ϖ' hU' S'
  have hSR : SR.base = pointedBase hc' ϖ' := pointedBaseOf_base hc' ϖ' hU' S'
  have hhensR : SpecializingHK.PaperI.Section3.IsHenselian SR.base :=
    pointedBaseOf_isHenselian hc' ϖ' hU' S'
  have hSRle : SR.base ≤ S'.base := by
    rw [hSR]
    exact (pointedBase_le_rootBase hc' ϖ' θ').trans (hSE ▸ hSEle)
  obtain ⟨spR, spC, hA, hB, _, _⟩ :=
    Section3.proposition_3_8 Lf 𝒰 h𝒰 ψf UP.toUltraPresentation hc' ϖ' hU' S' hens' hϖ' e heϖ
      SR hSR hhensR hSRle
  have hθm : ∀ j : Fin 1, ((![⟨θ', hθ'root.iVF⟩] : Fin 1 → VF M') j).val ∈ (S'.base : Set M') := by
    intro j; fin_cases j; exact hθ'
  have hθrep : ∀ j : Fin 1, ∀ᶠ i in (𝒰 : Filter I),
      UP.rep (e.symm ⟨((![⟨θ', hθ'root.iVF⟩] : Fin 1 → VF M') j).val, hθm j⟩) i =
        Sum.inl ((![(Tf i).theta] : Fin 1 → (Lf i).carrier) j) := by
    intro j
    fin_cases j
    change ∀ᶠ i in (𝒰 : Filter I), UP.rep (e.symm ⟨θ', hθ'⟩) i = Sum.inl (Tf i).theta
    have heq : e.symm ⟨θ', hθ'⟩ = θK := by
      rw [← heθ, e.symm_apply_apply]
    rw [heq]
    exact UP.rep_theta
  have hRealE : ∀ x : KRC hc' (SE.base : Set M'),
      spR (Bounded.baseChangeKRC hc' (ModelValueGroup M') hSEle x) =
        toUltraE Tf 𝒰 h𝒰 (spE hc' D ϖ' θ' hU' hθ'root SE hSE hhensE x) :=
    ultra_sp_baseChange_real_E D Tf 𝒰 h𝒰 hc' ϖ' θ' hU' hθ'root S' SE hSE hhensE hSEle spR
      (fun X c hcq hcX => hA X c hcq ![⟨θ', hθ'root.iVF⟩] hθm hcX (fun i => ![(Tf i).theta]) hθrep)
  have hLocE : ∀ (Φ : FnOmega (fourierSetting hc' SE))
      (R0 : Bounded.Rep (M := M') (SE.base : Set M') 1),
      Quotient.mk _ R0 = Φ.1 →
      spC (FourierSection4.Bdd.kccBc hSEle (Ideal.Quotient.mk _ Φ)) =
        ↑(fun i => spPsi (loc1E hc' ϖ' θ' hθ'root.iVF SE hSE R0 (Tf i))
          (ψf i : AddChar (Tf i).toPointedLocalField.carrier ℂ)) :=
    ultra_sp_baseChange_loc1_E Tf ψf hc' ϖ' θ' hθ'root.iVF S' SE hSE hSEle spC
      (fun Φ k ε X c hε hcq hrep hcX =>
        hB Φ k ε X c hε hcq hrep ![⟨θ', hθ'root.iVF⟩] hθm hcX (fun i => ![(Tf i).theta]) hθrep)
  have hComplexE : ∀ z : KCC (fourierSetting hc' SE),
      spC (FourierSection4.Bdd.kccBc hSEle z) =
        toUltraCCE Tf 𝒰 h𝒰 ψf (spCE hc' D ϖ' θ' hU' hθ'root SE hSE z) :=
    ultra_sp_baseChange_complex_E D Tf 𝒰 h𝒰 ψf hc' ϖ' θ' hU' hθ'root S' SE hSE hSEle spC hLocE
  have hToKCC : ∀ x : KRC hc' (S'.base : Set M'),
      spC (toKCC (fourierSetting hc' S') x) = (spR x).map Complex.ofReal :=
    ultra_spC_toKCC Lf 𝒰 ψf UP.toUltraPresentation hc' ϖ' hU' S' hens' hϖ' e spR spC hA hB
  have hExp : ∀ (a : VF M') (ha : a.val ∈ (S'.base : Set M'))
      (aL : ∀ i, (Tf i).toPointedLocalField.carrier),
      (∀ᶠ i in (𝒰 : Filter I), UP.rep (e.symm ⟨a.val, ha⟩) i = Sum.inl (aL i)) →
      spC (kccExp (fourierSetting hc' S') a ha) =
        ↑(fun i => (ψf i : AddChar (Tf i).toPointedLocalField.carrier ℂ) (aL i)) :=
    ultra_spC_exp Lf 𝒰 ψf UP.toUltraPresentation hc' ϖ' S' e spC hB
  exact ⟨UP.models_HEN0E h𝒰, UP.aleph1Saturated h𝒰, UP.aleph1Saturated_rooted h𝒰,
    hθ'root, hhensE, hSEle, spR, spC, hA, hB, hToKCC, hExp, hRealE, hComplexE, hLocE⟩

/-- **Remark 6.1 (1), Proposition 3.8 (bundled)** over `𝕊_{E,ϖ}` and `𝔏_E`:
bundles existence of the ultraproduct `L*` with both `ϖ*` and the ultraproduct `ϑ*` of the roots
named (`exists_ultraPresentationE`), Łoś's theorem in `L_RV(ϖ, ϑ)` (`UltraPresentationE.los_rooted`),
`L* ⊨ HEN_{0,E}` (`UltraPresentationE.models_HEN0E`), `ℵ₁`-saturation of `L*` in `L_RV(ϖ)` and
`L_RV(ϖ, ϑ)` (`UltraPresentationE.aleph1Saturated`, `UltraPresentationE.aleph1Saturated_rooted`),
existence of an ambient henselian placement containing `𝕊'_{E,ϖ}` (`exists_ultraPlacement_E`),
and the ultraproduct specialization homomorphisms `spR`, `spC` compatible with `spE` and `spCE`
via `toUltraE` and `toUltraCCE` (`proposition_3_8_E_spec`). -/
theorem proposition_3_8_E :
    (type_of% @proposition_3_8_E_spec) ∧
    (type_of% @exists_ultraPresentationE) ∧
    (type_of% @UltraPresentationE.los_rooted) ∧
    (type_of% @UltraPresentationE.models_HEN0E) ∧
    (type_of% @UltraPresentationE.aleph1Saturated) ∧
    (type_of% @UltraPresentationE.aleph1Saturated_rooted) ∧
    (type_of% @exists_ultraPlacement_E) :=
  ⟨@proposition_3_8_E_spec, @exists_ultraPresentationE, @UltraPresentationE.los_rooted,
   @UltraPresentationE.models_HEN0E, @UltraPresentationE.aleph1Saturated,
   @UltraPresentationE.aleph1Saturated_rooted, @exists_ultraPlacement_E⟩

end Main

end SpecializingHK.PaperIII.Section6
