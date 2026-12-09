import SpecializingHK.PaperI.Section4.Germs
import SpecializingHK.PaperI.Section6.Base
import SpecializingHK.PaperI.Section6.RootBridge

/-!
# Paper I, §6, Corollary 6.4 (Corollary 4.17 part): specialization homomorphisms over `𝕊_{E,ϖ}`

Over the number-field base `𝕊_{E,ϖ} = dcl(ϖ, ϑ)` constructed in `Section6/Base.lean`, the local
evaluations `ev_L` and volumes `vol_L` on rooted local fields `L ∈ 𝔏_E` induce semiring
homomorphisms

  `ev  : K₊ μRV[*] / μI_sp → [0, ∞]^{𝔏_E} / 𝔉_E`
  `vol : K₊ μVF[*] → [0, ∞]^{𝔏_E} / 𝔉_E`

with `vol = ev ∘ ∫₊^μ`. Every object over `𝕊_{E,ϖ}` has a quantifier-free code in the single `VF`
parameter `ϑ` (`exists_rvCode_root`, `exists_vfCode_root`), and its class maps to the germ along
`𝔉_E = largePE D.P` of `T ↦ ev_T(c(ϑ_T))` or `T ↦ vol_T(c(ϑ_T))`.

The logical input to `Section4.germ_hom_tuple` is `tupleMatching_root`: any downward
`L_RV(ϖ)`-formula true at `ϑ` transfers to every root of `D.P` in every pointed model of `ACVFpt`
(`holds_iff_of_root`), descends to every henselian base (`HenRealization.holds_base_of_downward`),
therefore holds universally over roots in every model of `HEN₀` (`exists_henRealization_root`), and
by compactness (`eventually_models_of_HEN0`) holds eventually at `ϑ_T` in rooted local fields of
large residue characteristic.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3
open SpecialTransformations.Section6
open DiamondIntegral.Section3

namespace SpecializingHK.PaperI.Section6

open SpecializingHK.PaperI.Section2
open SpecializingHK.PaperI.Section4

private theorem holds_relabel_fin1 {M : Type} [LRV.Structure M] (ϖ y : M)
    (φ : LRVpt.Formula (Fin 1 ⊕ Fin 0)) :
    Holds ϖ (φ.relabel (Sum.elim id Fin.elim0 : Fin 1 ⊕ Fin 0 → Fin 1)) ![y] ↔
      Holds ϖ φ (Sum.elim ![y] Fin.elim0) := by
  change (φ.relabel (Sum.elim id Fin.elim0)).Realize (M := Pointed M ϖ) ![y] ↔ _
  rw [Formula.realize_relabel]
  have he : (![y] : Fin 1 → Pointed M ϖ) ∘ Sum.elim id Fin.elim0 =
      Sum.elim ![y] Fin.elim0 := by
    funext i
    rcases i with i | i
    · rfl
    · exact i.elim0
  rw [he]
  rfl

private theorem assign_fin1_eq {M : Type} (x : Fin 1 ⊕ Fin 0 → M) :
    x = Sum.elim ![x (Sum.inl 0)] Fin.elim0 := by
  funext i
  rcases i with i | i
  · rw [Fin.eq_zero i]
    rfl
  · exact i.elim0

private theorem holds_rootFormula_inl0_iff {M : Type} [LRV.Structure M]
    (ϖ : M) (P : Polynomial ℤ) (x : Fin 1 ⊕ Fin 0 → M) :
    Holds ϖ (rootFormula P (Sum.inl (0 : Fin 1))) x ↔ IsRootAt ϖ P (x (Sum.inl 0)) := by
  change (rootFormula P (Sum.inl (0 : Fin 1))).Realize (M := Pointed M ϖ) x ↔
    (rootFormula P (0 : Fin 1)).Realize (M := Pointed M ϖ) ![x (Sum.inl 0)]
  rw [rootFormula, rootFormula, Formula.realize_relabel, Formula.realize_relabel]
  rfl

/-- For a pointed model `(M, ϖ)` of `ACVF ∪ {ϖ ∈ 𝔪 \ 0}` and a `VF` root `θ` of `D.P`, every
downward `L_RV(ϖ)`-formula true at `θ` holds eventually at `θ_T` in rooted local fields of large
residue characteristic. -/
theorem tupleMatching_root {M : Type} [LRV.Structure M] (D : PrimitivePolynomial)
    {ϖ θ : M} (hM : ModelsTheory ϖ ACVFpt) (hθ : IsVFRoot D.P θ) :
    TupleMatching ϖ (Sum.elim ![θ] Fin.elim0) (largePE D.P)
      RootedLocalField.toPointedLocalField (fun T => ![T.theta]) := by
  intro φ hφ h
  let body : LRVpt.Formula (Empty ⊕ (Fin 1 ⊕ Fin 0)) :=
    ((rootFormula D.P (Sum.inl (0 : Fin 1))).imp φ).relabel Sum.inr
  let σ : LRVpt.Sentence := allT body
  have hHEN0 : ∀ (K : Type) [LRV.Structure K] (ϖK : K), ModelsTheory ϖK HEN0 → Models ϖK σ := by
    intro K _ ϖK hK
    apply (holds_allT ϖK body default).mpr
    intro x _
    change (body.Realize (M := Pointed K ϖK) (Sum.elim default x))
    rw [Formula.realize_relabel, Sum.elim_comp_inr, Formula.realize_imp]
    intro hroot
    let y : K := x (Sum.inl 0)
    have hx : x = Sum.elim ![y] Fin.elim0 := assign_fin1_eq x
    have hrootAt : IsRootAt ϖK D.P y := (holds_rootFormula_inl0_iff ϖK D.P x).mp hroot
    have hcan : K ⊨ HenselianTheory.canonicalHen00 := ((modelsTheory_HEN0_iff ϖK).mp hK).1
    have : K ⊨ HenselianTheory.valuedField :=
      NativeValuation.valuedField_of_hen00 (hcan.mono Set.subset_union_left)
    have hy : IsVFRoot D.P y := (isRootAt_iff_isVFRoot ϖK D.P y).mp hrootAt
    obtain ⟨R, e, heϖ, _, hyAmb⟩ := exists_henRealization_root ϖK y D.P hK hy
    let φ₁ : LRVpt.Formula (Fin 1) := φ.relabel (Sum.elim id Fin.elim0)
    have hM₁ : Holds ϖ φ₁ ![θ] := (holds_relabel_fin1 ϖ θ φ).mpr h
    have hR₁ : Holds R.ϖ φ₁ ![(e y).val] :=
      (holds_iff_of_root D.P D.irrQ hM R.models_ACVFpt hθ hyAmb φ₁).mp hM₁
    have hR : Holds R.ϖ φ (Subtype.val ∘ (Sum.elim ![e y] Fin.elim0 : Fin 1 ⊕ Fin 0 → R.base)) := by
      have hcomp : Subtype.val ∘ (Sum.elim ![e y] Fin.elim0 : Fin 1 ⊕ Fin 0 → R.base) =
          Sum.elim ![(e y).val] Fin.elim0 := by
        funext i
        rcases i with i | i
        · rw [Fin.eq_zero i]
          rfl
        · exact i.elim0
      rw [hcomp]
      exact (holds_relabel_fin1 R.ϖ (e y).val φ).mp hR₁
    have hBase : Holds R.basePt φ (Sum.elim ![e y] Fin.elim0) :=
      R.holds_base_of_downward hφ (Sum.elim ![e y] Fin.elim0) hR
    have hex : e ∘ x = Sum.elim ![e y] Fin.elim0 := by
      rw [hx]
      funext i
      rcases i with i | i
      · rw [Fin.eq_zero i]
        rfl
      · exact i.elim0
    rw [← heϖ, ← hex] at hBase
    exact (holds_equiv e φ x).mp hBase
  obtain ⟨N, hN⟩ := eventually_models_of_HEN0 hHEN0
  apply (eventually_largePE_iff _).mpr
  refine ⟨N, fun T hT => ?_⟩
  let L := T.toPointedLocalField
  let a : Empty → Pointed L.K L.pt := default
  have hLσ : Holds L.pt (allT body) a := hN L hT
  have hL := (PointedLocalField.holds_allT L body a).mp hLσ ![T.theta] Fin.elim0
  change body.Realize (M := Pointed L.K L.pt) (Sum.elim a (L.assign ![T.theta] Fin.elim0)) at hL
  rw [Formula.realize_relabel, Sum.elim_comp_inr, Formula.realize_imp] at hL
  exact hL ((holdsAt_rootFormula_iff L D.P ![T.theta] Fin.elim0).mpr T.root_eq)

/-- `𝕊_{E,ϖ} = dcl(ϖ, θ)` coincides with `generatedBase hc ϖ ![θ]`. -/
theorem rootBase_eq_generatedBase {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ θ : M) :
    rootBase hc ϖ θ = generatedBase hc ϖ ![θ] := by
  have hrange : Set.range (![θ] : Fin 1 → M) = {θ} := by
    ext x
    simp
  simp [rootBase, generatedBase, hrange]

private theorem val_comp_vec1 {M : Type} [LRV.Structure M] (θ : VFType (M := M)) :
    (Subtype.val ∘ (![θ] : Fin 1 → DiamondIntegral.Section2.VF M)) = ![θ.val] := by
  funext i
  rw [Fin.eq_zero i]
  rfl

/-- Every object of `μRV[k]` over `𝕊_{E,ϖ}` has a quantifier-free code in the single `VF`
parameter `θ`. -/
theorem exists_rvCode_root {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M) (θ : VFType (M := M))
    (S : PaperBase M) (hS : S.base = rootBase hc ϖ θ.val) {k : ℕ}
    (U : GammaGroundMeasuredRVObject hc S.toGammaGroundContext.base k) :
    ∃ c : RVCode 1 0 k,
      c.IsQF ∧ c.RealizesIn hc S.toGammaGroundContext.base ϖ (Sum.elim ![θ.val] Fin.elim0) U := by
  let a : Fin 1 → DiamondIntegral.Section2.VF M := ![θ]
  have ha : (fun j => (a j).val) = ![θ.val] := val_comp_vec1 θ
  have hbase : S.base = generatedBase hc ϖ (fun j => (a j).val) := by
    rw [hS, rootBase_eq_generatedBase, ha]
  simpa only [a, val_comp_vec1 θ] using exists_rvCode_tuple hc ϖ S a hbase U

/-- Every object of `μVF[k]` over `𝕊_{E,ϖ}` has a quantifier-free code in the single `VF`
parameter `θ`. -/
theorem exists_vfCode_root {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M) (θ : VFType (M := M))
    (S : PaperBase M) (hS : S.base = rootBase hc ϖ θ.val) {k : ℕ}
    (A : GammaGroundMeasuredVFData hc S.toGammaGroundContext.base k) :
    ∃ c : VFCode 1 0 k,
      c.IsQF ∧ c.RealizesIn hc S.toGammaGroundContext.base ϖ (Sum.elim ![θ.val] Fin.elim0) A := by
  let a : Fin 1 → DiamondIntegral.Section2.VF M := ![θ]
  have ha : (fun j => (a j).val) = ![θ.val] := val_comp_vec1 θ
  have hbase : S.base = generatedBase hc ϖ (fun j => (a j).val) := by
    rw [hS, rootBase_eq_generatedBase, ha]
  simpa only [a, val_comp_vec1 θ] using exists_vfCode_tuple hc ϖ S a hbase A

/-- **Corollary 6.4 (Corollary 4.17 part)** over `𝕊_{E,ϖ} = dcl(ϖ, ϑ)` (`rootPaperBase`) for any
compatible valuation on `VF(𝕌)`: the local evaluations `ev_L` and volumes `vol_L` on rooted local
fields induce semiring homomorphisms `ev : K₊ μRV[*] / μI_sp → [0, ∞]^{𝔏_E} / 𝔉_E` and
`vol : K₊ μVF[*] → [0, ∞]^{𝔏_E} / 𝔉_E` with `vol = ev ∘ ∫₊^μ`, mapping the class of any object
coded at `θ` to the germ of `T ↦ ev_T(c(θ_T))` or `T ↦ vol_T(c(θ_T))`, and every object over
`𝕊_{E,ϖ}` has such a quantifier-free code. -/
theorem germ_hom_root
    {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (DiamondIntegral.Section2.VF M)]
    {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (DiamondIntegral.Section2.VF M) G]
    (hv : ∀ x y : DiamondIntegral.Section2.VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    (h00 : M ⊨ Axioms.ACVF00) {κ : Cardinal} (hκ : Cardinal.aleph0 < κ)
    (hsat : Saturated M κ) (hhom : StronglyHomogeneous M κ)
    (ϖ : VFType (M := M)) (hϖ : ϖ ≠ 0) (hϖ1 : Section3.ambientValuation ϖ < 1)
    (D : PrimitivePolynomial) (θ : VFType (M := M))
    (hθ : D.P.eval₂ (Int.castRingHom (VFType (M := M))) θ = 0)
    (hin : HenselizationInputFor (rootRatField ϖ θ)) :
    let S := rootPaperBase hc ϖ θ h00 hκ hsat hϖ hϖ1 hhom hin
    ∃ (ev : (gammaGroundMeasuredRVSpecialCongruence hc S.toGammaGroundContext.base).Quotient
        →+* Filter.Germ (largePE D.P) ℝ≥0∞)
      (vol : GammaGroundMeasuredVFPositiveSemiring S.toGammaGroundContext hc hv →+*
        Filter.Germ (largePE D.P) ℝ≥0∞),
      (∀ {k : ℕ} (U : GammaGroundMeasuredRVObject hc S.toGammaGroundContext.base k)
        (c : RVCode 1 0 k), c.IsQF →
        c.RealizesIn hc S.toGammaGroundContext.base ϖ.val (Sum.elim ![θ.val] Fin.elim0) U →
        ev ((gammaGroundMeasuredRVSpecialCongruence hc S.toGammaGroundContext.base).mk'
            (gammaGroundMeasuredRVSemiringClass U)) =
          ((fun T : RootedLocalField D.P => c.evL T.toPointedLocalField ![T.theta] Fin.elim0 :
            RootedLocalField D.P → ℝ≥0∞) :
            Filter.Germ (largePE D.P) ℝ≥0∞)) ∧
      (∀ {k : ℕ} (A : GammaGroundMeasuredVFData hc S.toGammaGroundContext.base k)
        (c : VFCode 1 0 k), c.IsQF →
        c.RealizesIn hc S.toGammaGroundContext.base ϖ.val (Sum.elim ![θ.val] Fin.elim0) A →
        vol (gammaGroundMeasuredVFSemiringClass S.toGammaGroundContext hc hv A) =
          ((fun T : RootedLocalField D.P => c.volL T.toPointedLocalField ![T.theta] Fin.elim0 :
            RootedLocalField D.P → ℝ≥0∞) :
            Filter.Germ (largePE D.P) ℝ≥0∞)) ∧
      (∀ x, vol x = ev (gammaGroundMeasuredPositiveIntegral
        (completedGammaGroundMeasuredLiftInput S.toGammaGroundContext hc hv) x)) ∧
      (∀ {k : ℕ} (U : GammaGroundMeasuredRVObject hc S.toGammaGroundContext.base k),
        ∃ c : RVCode 1 0 k,
          c.IsQF ∧
          c.RealizesIn hc S.toGammaGroundContext.base ϖ.val (Sum.elim ![θ.val] Fin.elim0) U) ∧
      (∀ {k : ℕ} (A : GammaGroundMeasuredVFData hc S.toGammaGroundContext.base k),
        ∃ c : VFCode 1 0 k,
          c.IsQF ∧
          c.RealizesIn hc S.toGammaGroundContext.base ϖ.val (Sum.elim ![θ.val] Fin.elim0) A) := by
  let S := rootPaperBase hc ϖ θ h00 hκ hsat hϖ hϖ1 hhom hin
  let a : Fin 1 → DiamondIntegral.Section2.VF M := ![θ]
  have ha : (fun j => (a j).val) = ![θ.val] := val_comp_vec1 θ
  have hU : ModelsTheory ϖ.val ACVFpt := modelsTheory_ACVFpt_of_pointed hc h00 hϖ hϖ1
  have hS : S.base = generatedBase hc ϖ.val (fun j => (a j).val) := by
    rw [rootPaperBase_base, rootBase_eq_generatedBase, ha]
  have hhens : Section3.IsHenselian S.base :=
    rootBase_isHenselian hc ϖ θ h00 hκ hsat hϖ hϖ1 hin
  have hMatch : TupleMatching ϖ.val (Sum.elim (Subtype.val ∘ a) Fin.elim0) (largePE D.P)
      RootedLocalField.toPointedLocalField (fun T => ![T.theta]) := by
    rw [val_comp_vec1 θ]
    exact tupleMatching_root D hU ((isVFRoot_vfType_iff D.P θ).mpr hθ)
  obtain ⟨ev, vol, hev, hvol, hcomp⟩ :=
    germ_hom_tuple hc hv ϖ.val hU S a hS hhens (largePE D.P)
      RootedLocalField.toPointedLocalField (fun T => ![T.theta]) hMatch
  rw [val_comp_vec1 θ] at hev hvol
  exact ⟨ev, vol, hev, hvol, hcomp,
    fun U => exists_rvCode_root hc ϖ.val θ S rfl U,
    fun A => exists_vfCode_root hc ϖ.val θ S rfl A⟩

/-- **Corollary 6.4 (Corollary 4.17 part)** from the primitive data and the Engler–Prestel
henselization input (`HenselizationInputFor (rootRatField ϖ θ)`) alone, deriving `[CharZero (VF M)]`,
the `Valued` instance (`Values.presentationValuation`) and its compatibility
(`Values.presentation_compatible`) from `M ⊨ ACVF(0,0)`. Over `𝕊_{E,ϖ} = dcl(ϖ, ϑ)`
(`rootPaperBase`), the maps `ev_L` and `vol_L` on rooted local fields induce semiring homomorphisms
`ev : K₊ μRV[*] / μI_sp → [0, ∞]^{𝔏_E} / 𝔉_E` and `vol : K₊ μVF[*] → [0, ∞]^{𝔏_E} / 𝔉_E` with
`vol = ev ∘ ∫₊^μ`, mapping the class of any object with a quantifier-free code in the root to the
germ of `T ↦ ev_T(c(θ_T))` or `T ↦ vol_T(c(θ_T))`, and every object over `𝕊_{E,ϖ}` has such a code.
-/
theorem corollary_6_4_germ
    {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M))
    (h00 : M ⊨ Axioms.ACVF00) {κ : Cardinal} (hκ : Cardinal.aleph0 < κ)
    (hsat : Saturated M κ) (hhom : StronglyHomogeneous M κ)
    (ϖ : VFType (M := M)) (hϖ : ϖ ≠ 0) (hϖ1 : Section3.ambientValuation ϖ < 1)
    (D : PrimitivePolynomial) (θ : VFType (M := M))
    (hθ : D.P.eval₂ (Int.castRingHom (VFType (M := M))) θ = 0)
    (hin : HenselizationInputFor (rootRatField ϖ θ)) :
    letI : CharZero (DiamondIntegral.Section2.VF M) :=
      DiamondIntegral.Section6.vf_charZero_of_model00 h00
    letI : Valued (DiamondIntegral.Section2.VF M) (Values.presentationType (M := M)) :=
      Valued.mk' Values.presentationValuation
    let hv : ∀ x y : DiamondIntegral.Section2.VF M,
        VFValued.predV x y ↔ Valued.v x ≤ Valued.v y :=
      Values.presentation_compatible
    let S := rootPaperBase hc ϖ θ h00 hκ hsat hϖ hϖ1 hhom hin
    ∃ (ev : (gammaGroundMeasuredRVSpecialCongruence hc S.toGammaGroundContext.base).Quotient
        →+* Filter.Germ (largePE D.P) ℝ≥0∞)
      (vol : GammaGroundMeasuredVFPositiveSemiring S.toGammaGroundContext hc hv →+*
        Filter.Germ (largePE D.P) ℝ≥0∞),
      (∀ {k : ℕ} (U : GammaGroundMeasuredRVObject hc S.toGammaGroundContext.base k)
        (c : RVCode 1 0 k), c.IsQF →
        c.RealizesIn hc S.toGammaGroundContext.base ϖ.val (Sum.elim ![θ.val] Fin.elim0) U →
        ev ((gammaGroundMeasuredRVSpecialCongruence hc S.toGammaGroundContext.base).mk'
            (gammaGroundMeasuredRVSemiringClass U)) =
          ((fun T : RootedLocalField D.P => c.evL T.toPointedLocalField ![T.theta] Fin.elim0 :
            RootedLocalField D.P → ℝ≥0∞) :
            Filter.Germ (largePE D.P) ℝ≥0∞)) ∧
      (∀ {k : ℕ} (A : GammaGroundMeasuredVFData hc S.toGammaGroundContext.base k)
        (c : VFCode 1 0 k), c.IsQF →
        c.RealizesIn hc S.toGammaGroundContext.base ϖ.val (Sum.elim ![θ.val] Fin.elim0) A →
        vol (gammaGroundMeasuredVFSemiringClass S.toGammaGroundContext hc hv A) =
          ((fun T : RootedLocalField D.P => c.volL T.toPointedLocalField ![T.theta] Fin.elim0 :
            RootedLocalField D.P → ℝ≥0∞) :
            Filter.Germ (largePE D.P) ℝ≥0∞)) ∧
      (∀ x, vol x = ev (gammaGroundMeasuredPositiveIntegral
        (completedGammaGroundMeasuredLiftInput S.toGammaGroundContext hc hv) x)) ∧
      (∀ {k : ℕ} (U : GammaGroundMeasuredRVObject hc S.toGammaGroundContext.base k),
        ∃ c : RVCode 1 0 k,
          c.IsQF ∧
          c.RealizesIn hc S.toGammaGroundContext.base ϖ.val (Sum.elim ![θ.val] Fin.elim0) U) ∧
      (∀ {k : ℕ} (A : GammaGroundMeasuredVFData hc S.toGammaGroundContext.base k),
        ∃ c : VFCode 1 0 k,
          c.IsQF ∧
          c.RealizesIn hc S.toGammaGroundContext.base ϖ.val (Sum.elim ![θ.val] Fin.elim0) A) := by
  let _ : CharZero (DiamondIntegral.Section2.VF M) :=
    DiamondIntegral.Section6.vf_charZero_of_model00 h00
  let _ : Valued (DiamondIntegral.Section2.VF M) (Values.presentationType (M := M)) :=
    Valued.mk' Values.presentationValuation
  exact germ_hom_root hc Values.presentation_compatible h00 hκ hsat hhom ϖ hϖ hϖ1 D θ hθ hin

end SpecializingHK.PaperI.Section6
