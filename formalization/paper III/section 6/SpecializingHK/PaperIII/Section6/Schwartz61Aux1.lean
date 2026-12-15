import SpecializingHK.PaperIII.Section6.KCC61
import SpecializingHK.PaperIII.Section3.Schwartz
import SpecializingHK.PaperIII.Section3.SchwartzFamilies
import SpecializingHK.PaperIII.Section3.Closure
import SpecializingHK.PaperIII.Section3.ClosureCorollaries
import SpecializingHK.PaperIII.Section3.FamilyKCCLaws

/-!
# Paper III, Remark 6.1 (1): auxiliary lemmas for Proposition 3.6 over `𝕊_{E,ϖ}`

Technical helpers supporting `Schwartz61.lean`:

* **Automorphism transport of `ifnBc`, `twistIFn`, `fourierIFn`, and `convIFn`**:
  `transportSettingFun_funBc`, `transportIFn_ifnBc`, `transportSettingFun_twist`,
  `transportIFn_twistIFn`, `transportIFn_fourierAt`, `transportIFn_fourierIFn`,
  `transportSettingFun_shearN`, `transportSettingFun_convN`, `transportSettingFun_ifnConv`,
  and `transportIFn_convIFn`.
* **Root conjugation compatibility with `fourierIFn` and `convIFn`**:
  `rootConjIFn_fourierIFn`, `rootConjIFn_convIFn`, `rootConjIFn_one_fourierIFn`, and
  `rootConjIFn_one_convIFn`.
* **Rational polydisc formulas and translation invariance over `𝕊_{E,ϖ}`**:
  quantifier-free formulas `ratPolyFormulaE` for open polydiscs of radius `(r/s) v(ϖ)`, parameter
  padding `padRightKRCFamily`, and `repLocalE_translate_inv_on_rat` (constancy on cosets of
  `𝔬(0, β)(T)` for `β ^ s = v(ϖ) ^ r`).
* **Maximal-ideal indicator over `𝕊_{E,ϖ}`**:
  `proposition_3_6_example_first_E`, specializing `charIFn` of `𝔪` to `𝟙_{𝔪_T}` for `p_T > N`
  independently of the choice of root `ϑ_T` and character `ψ ∈ Ψ_T`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal Matrix
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open DiamondIntegral.Section2 (VF vfValue finiteValue Gamma)
open DiamondIntegral.Section6 DiamondIntegral.Section7
open FourierSection2 FourierSection3.Bdd

namespace SpecializingHK.PaperIII.Section6

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5
open SpecializingHK.PaperI.Section6
open SpecializingHK.PaperII.Section5 (Psi IsSchwartzBruhat)
open SpecializingHK.PaperII.Section5.CertificateCodes (relabelParams relabelParams_qf relabelParams_vol)
open SpecializingHK.PaperIII.Section3
open SpecializingHK.PaperIII.Section4 (autVF transportKRC transportKCC)
open SpecializingHK.PaperIII.Section4.TransportsAux

/-! ### Transport of `ifnBc`, `twistIFn`, `fourierIFn`, and `convIFn` along automorphisms -/

section TransportFourierConv

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

private theorem autVF'_sum {ι : Type*} (τ : M ≃[LRV] M) (s : Finset ι) (f : ι → VF M) :
    autVF' τ (∑ i ∈ s, f i) = ∑ i ∈ s, autVF' τ (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [autVF'_zero]
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, autVF'_add, ih]

/-- `transportSettingFun` commutes with base change `funBc`. -/
theorem transportSettingFun_funBc {S₁ S₂ S₁' S₂' : Setting M} (τ : M ≃[LRV] M)
    (hS : τ '' (S₁.C.base : Set M) = (S₂.C.base : Set M))
    (hS' : τ '' (S₁'.C.base : Set M) = (S₂'.C.base : Set M))
    (h₁ : (S₁.C.base : Set M) ⊆ S₁'.C.base) (h₂ : (S₂.C.base : Set M) ⊆ S₂'.C.base)
    {n : ℕ} (f : S₁.Fun n) :
    transportSettingFun τ hS' (funBc S₁ S₁' h₁ f) =
      funBc S₂ S₂' h₂ (transportSettingFun τ hS f) := by
  refine Setting.Fun.ext fun b => ?_
  let a : Fin n → VF M := fun i => autVF' τ.symm (b i)
  have hb : (fun i => autVF' τ (a i)) = b := funext fun i => autVF'_symm_apply τ (b i)
  rw [← hb, transportSettingFun_value, funBc_value, funBc_value, transportSettingFun_value]
  exact transportKRCEquiv_baseChangeKRC S₁.hc τ (image_adjoinPt' τ hS a) (image_adjoinPt' τ hS' a)
    (adjoinPt_mono h₁ a) (adjoinPt_mono h₂ _) (Setting.Fun.value S₁ f a)

/-- `transportIFn` commutes with base change `ifnBc`. -/
theorem transportIFn_ifnBc {S₁ S₂ S₁' S₂' : Setting M} (τ : M ≃[LRV] M)
    (hS : τ '' (S₁.C.base : Set M) = (S₂.C.base : Set M))
    (hS' : τ '' (S₁'.C.base : Set M) = (S₂'.C.base : Set M))
    (h₁ : (S₁.C.base : Set M) ⊆ S₁'.C.base) (h₂ : (S₂.C.base : Set M) ⊆ S₂'.C.base)
    {n : ℕ} (f : IFn S₁ n) :
    transportIFn τ hS' (FourierSection4.Bdd.ifnBc h₁ f) =
      FourierSection4.Bdd.ifnBc h₂ (transportIFn τ hS f) := by
  induction f using Submodule.Quotient.induction_on with | _ F =>
    rw [FourierSection4.Bdd.ifnBc_mk, transportIFn_mk, transportIFn_mk, FourierSection4.Bdd.ifnBc_mk]
    apply congrArg (Submodule.Quotient.mk (p := irepO S₂' n))
    exact Subtype.ext (transportSettingFun_funBc τ hS hS' h₁ h₂ F.1)

/-- `transportSettingFun` commutes with the twist `FourierSection4.Bdd.twist`. -/
theorem transportSettingFun_twist {S₁ S₂ : Setting M} (τ : M ≃[LRV] M)
    (hS : τ '' (S₁.C.base : Set M) = (S₂.C.base : Set M)) {n : ℕ}
    (b : Fin n → VF M) (hb : ∀ i, (b i).val ∈ (S₁.C.base : Set M))
    (hb' : ∀ i, (autVF τ (b i)).val ∈ (S₂.C.base : Set M))
    (F : S₁.Fun (1 + n)) :
    transportSettingFun τ hS (FourierSection4.Bdd.twist S₁ b hb F) =
      FourierSection4.Bdd.twist S₂ (fun i => autVF τ (b i)) hb' (transportSettingFun τ hS F) := by
  refine Setting.Fun.ext fun p' => ?_
  let p : Fin (1 + n) → VF M := fun i => autVF' τ.symm (p' i)
  have hp' : (fun i => autVF' τ (p i)) = p' := funext fun i => autVF'_symm_apply τ (p' i)
  obtain ⟨d, x, hp_dx⟩ := exists_append p
  let d' : Fin 1 → VF M := fun i => autVF' τ (d i)
  let x' : Fin n → VF M := fun i => autVF' τ (x i)
  let b' : Fin n → VF M := fun i => autVF τ (b i)
  have happ : (fun i => autVF' τ (Fin.append d x i)) = Fin.append d' x' := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left, Fin.append_left]
    · rw [Fin.append_right, Fin.append_right]
  have htw : (fun i => autVF' τ (Fin.append (cst (d 0 - ∑ j, b j * x j)) x i)) =
      Fin.append (cst (d' 0 - ∑ j, b' j * x' j)) x' := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left, Fin.append_left]
      simp only [cst]
      rw [autVF'_sub, autVF'_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => autVF'_mul τ (b k) (x k)
    · rw [Fin.append_right, Fin.append_right]
  rw [← hp', hp_dx, happ]
  have e1 := FourierSection4.Bdd.twist_value b hb F d x
  have hImg1 : τ '' Bounded.adjoinPt (S₁.C.base : Set M) (Fin.append d x) =
      Bounded.adjoinPt (S₂.C.base : Set M) (Fin.append d' x') := by
    rw [← happ]; exact image_adjoinPt' τ hS (Fin.append d x)
  have hImg2 : τ '' Bounded.adjoinPt (S₁.C.base : Set M)
        (Fin.append (cst (d 0 - ∑ j, b j * x j)) x) =
      Bounded.adjoinPt (S₂.C.base : Set M)
        (Fin.append (cst (d' 0 - ∑ j, b' j * x' j)) x') := by
    rw [← htw]; exact image_adjoinPt' τ hS _
  have e1' : Agr S₂.hc
      (Setting.Fun.value S₂ (transportSettingFun τ hS (FourierSection4.Bdd.twist S₁ b hb F))
        (Fin.append d' x'))
      (Setting.Fun.value S₂ (transportSettingFun τ hS F)
        (Fin.append (cst (d' 0 - ∑ j, b' j * x' j)) x')) := by
    have h := (transportKRCEquiv_agr_iff S₁.hc τ hImg1 hImg2 _ _).mpr e1
    rw [transportSettingFun_value_eq τ hS (FourierSection4.Bdd.twist S₁ b hb F)
        (Fin.append d x) (Fin.append d' x') happ hImg1,
      transportSettingFun_value_eq τ hS F
        (Fin.append (cst (d 0 - ∑ j, b j * x j)) x)
        (Fin.append (cst (d' 0 - ∑ j, b' j * x' j)) x') htw hImg2]
    exact h
  have e2 := FourierSection4.Bdd.twist_value b' hb' (transportSettingFun τ hS F) d' x'
  exact Agr.eq (e1'.trans e2.symm (fun c hc =>
    (FourierSection4.Bdd.twist_params b' hb' d' x' c hc).mono Set.subset_union_left))

/-- `transportIFn` commutes with `FourierSection4.Bdd.twistIFn`. -/
theorem transportIFn_twistIFn {S₁ S₂ : Setting M} (τ : M ≃[LRV] M)
    (hS : τ '' (S₁.C.base : Set M) = (S₂.C.base : Set M)) {n : ℕ}
    (b : Fin n → VF M) (hb : ∀ i, (b i).val ∈ (S₁.C.base : Set M))
    (hb' : ∀ i, (autVF τ (b i)).val ∈ (S₂.C.base : Set M))
    (f : IFn S₁ n) :
    transportIFn τ hS (FourierSection4.Bdd.twistIFn S₁ b hb f) =
      FourierSection4.Bdd.twistIFn S₂ (fun i => autVF τ (b i)) hb' (transportIFn τ hS f) := by
  induction f using Submodule.Quotient.induction_on with | _ F =>
    rw [FourierSection4.Bdd.twistIFn_mk, transportIFn_mk, transportIFn_mk,
      FourierSection4.Bdd.twistIFn_mk]
    apply congrArg (Submodule.Quotient.mk (p := irepO S₂ n))
    exact Subtype.ext (transportSettingFun_twist τ hS b hb hb' F.1)

/-- `transportIFn` commutes with `FourierSection4.Bdd.fourierAt` and `transportKCC`. -/
theorem transportIFn_fourierAt {S₁ S₂ : Setting M} (τ : M ≃[LRV] M)
    (hS : τ '' (S₁.C.base : Set M) = (S₂.C.base : Set M)) {n : ℕ}
    (b : Fin n → VF M) (hb : ∀ i, (b i).val ∈ (S₁.C.base : Set M))
    (hb' : ∀ i, (autVF τ (b i)).val ∈ (S₂.C.base : Set M))
    (f : IFn S₁ n) :
    FourierSection4.Bdd.fourierAt S₂ (fun i => autVF τ (b i)) hb' (transportIFn τ hS f) =
      transportKCC τ hS (FourierSection4.Bdd.fourierAt S₁ b hb f) := by
  change integralIFn S₂ n (FourierSection4.Bdd.twistIFn S₂ (fun i => autVF τ (b i)) hb'
      (transportIFn τ hS f)) =
    transportKCC τ hS (integralIFn S₁ n (FourierSection4.Bdd.twistIFn S₁ b hb f))
  rw [← transportIFn_twistIFn τ hS b hb hb' f, transportIFn_integralIFn]

/-- `transportIFn` commutes with the Fourier transform `FourierSection4.Bdd.fourierIFn`. -/
theorem transportIFn_fourierIFn {S₁ S₂ : Setting M} (τ : M ≃[LRV] M)
    (hS : τ '' (S₁.C.base : Set M) = (S₂.C.base : Set M)) {n : ℕ} (f : IFn S₁ n) :
    transportIFn τ hS (FourierSection4.Bdd.fourierIFn S₁ n f) =
      FourierSection4.Bdd.fourierIFn S₂ n (transportIFn τ hS f) := by
  refine FourierSection4.Bdd.ifn_ext fun b' => ?_
  let b : Fin n → VF M := fun i => autVF τ.symm (b' i)
  have hb' : (fun i => autVF τ (b i)) = b' := funext fun i => autVF'_symm_apply τ (b' i)
  rw [← hb', transportIFn_valueKCC, FourierSection4.Bdd.valueKCC_fourierIFn,
    FourierSection4.Bdd.valueKCC_fourierIFn]
  rw [← transportIFn_ifnBc τ hS (image_ext0_base τ hS b) (base_subset_ext0 S₁ b)
      (base_subset_ext0 S₂ (fun i => autVF τ (b i))) f]
  exact (transportIFn_fourierAt τ (image_ext0_base τ hS b) b (coord_mem_ext0 (S := S₁) b)
    (coord_mem_ext0 (S := S₂) (fun i => autVF τ (b i)))
    (FourierSection4.Bdd.ifnBc (base_subset_ext0 S₁ b) f)).symm

/-- `transportSettingFun` commutes with the `m`-dimensional shear `shearN`. -/
theorem transportSettingFun_shearN {S₁ S₂ : Setting M} (τ : M ≃[LRV] M)
    (hS : τ '' (S₁.C.base : Set M) = (S₂.C.base : Set M)) {m : ℕ} (F : S₁.Fun (m + m)) :
    transportSettingFun τ hS (shearN S₁ F) =
      shearN S₂ (transportSettingFun τ hS F) := by
  refine Setting.Fun.ext fun p' => ?_
  let p : Fin (m + m) → VF M := fun i => autVF' τ.symm (p' i)
  have hp' : (fun i => autVF' τ (p i)) = p' := funext fun i => autVF'_symm_apply τ (p' i)
  obtain ⟨w, v, hp_wv⟩ := exists_append p
  let w' : Fin m → VF M := fun i => autVF' τ (w i)
  let v' : Fin m → VF M := fun i => autVF' τ (v i)
  have hpt : (fun i => autVF' τ (Fin.append w v i)) = Fin.append w' v' := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left, Fin.append_left]
    · rw [Fin.append_right, Fin.append_right]
  have hpt_sub : (fun i => autVF' τ (Fin.append (w - v) v i)) = Fin.append (w' - v') v' := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left, Fin.append_left]
      exact autVF'_sub τ (w j) (v j)
    · rw [Fin.append_right, Fin.append_right]
  rw [← hp', hp_wv, hpt]
  have e1 := shearN_value F w v
  have hImg1 : τ '' Bounded.adjoinPt (S₁.C.base : Set M) (Fin.append w v) =
      Bounded.adjoinPt (S₂.C.base : Set M) (Fin.append w' v') := by
    rw [← hpt]; exact image_adjoinPt' τ hS (Fin.append w v)
  have hImg2 : τ '' Bounded.adjoinPt (S₁.C.base : Set M) (Fin.append (w - v) v) =
      Bounded.adjoinPt (S₂.C.base : Set M) (Fin.append (w' - v') v') := by
    rw [← hpt_sub]; exact image_adjoinPt' τ hS (Fin.append (w - v) v)
  have e1' : Agr S₂.hc
      (Setting.Fun.value S₂ (transportSettingFun τ hS (shearN S₁ F)) (Fin.append w' v'))
      (Setting.Fun.value S₂ (transportSettingFun τ hS F) (Fin.append (w' - v') v')) := by
    have h := (transportKRCEquiv_agr_iff S₁.hc τ hImg1 hImg2 _ _).mpr e1
    rw [transportSettingFun_value_eq τ hS (shearN S₁ F) (Fin.append w v) (Fin.append w' v') hpt hImg1,
      transportSettingFun_value_eq τ hS F (Fin.append (w - v) v) (Fin.append (w' - v') v') hpt_sub hImg2]
    exact h
  have e2 := shearN_value (transportSettingFun τ hS F) w' v'
  exact Agr.eq (e1'.trans e2.symm (shearN_params w' v' Set.subset_union_left))

/-- `transportSettingFun` commutes with unnormalized convolution `convN`. -/
theorem transportSettingFun_convN {S₁ S₂ : Setting M} (τ : M ≃[LRV] M)
    (hS : τ '' (S₁.C.base : Set M) = (S₂.C.base : Set M)) {m : ℕ} (f g : S₁.Fun m) :
    transportSettingFun τ hS (convN S₁ f g) =
      convN S₂ (transportSettingFun τ hS f) (transportSettingFun τ hS g) := by
  unfold convN
  rw [transportSettingFun_pint, transportSettingFun_shearN, transportSettingFun_prodFun]

/-- `transportSettingFun` commutes with `ifnConv`. -/
theorem transportSettingFun_ifnConv {S₁ S₂ : Setting M} (τ : M ≃[LRV] M)
    (hS : τ '' (S₁.C.base : Set M) = (S₂.C.base : Set M)) {n : ℕ} (F G : S₁.Fun (1 + n)) :
    transportSettingFun τ hS (ifnConv S₁ F G) =
      ifnConv S₂ (transportSettingFun τ hS F) (transportSettingFun τ hS G) := by
  unfold ifnConv
  rw [transportSettingFun_smul, transportKRCEquiv_qD, transportSettingFun_convN]

/-- `transportIFn` commutes with convolution `convIFn`. -/
theorem transportIFn_convIFn {S₁ S₂ : Setting M} (τ : M ≃[LRV] M)
    (hS : τ '' (S₁.C.base : Set M) = (S₂.C.base : Set M)) {n : ℕ} (f g : IFn S₁ n) :
    transportIFn τ hS (convIFn S₁ n f g) =
      convIFn S₂ n (transportIFn τ hS f) (transportIFn τ hS g) := by
  induction f using Submodule.Quotient.induction_on with | _ F =>
  induction g using Submodule.Quotient.induction_on with | _ G =>
    rw [convIFn_mk, transportIFn_mk, transportIFn_mk, transportIFn_mk, convIFn_mk]
    apply congrArg (Submodule.Quotient.mk (p := irepO S₂ n))
    exact Subtype.ext (transportSettingFun_ifnConv τ hS F.1 G.1)

end TransportFourierConv

/-! ### Root conjugation compatibility with `fourierIFn` and `convIFn` -/

section RootConjSchwartz

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M))
  (D : PrimitivePolynomial) (ϖ θ : M)
  (hU : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ D.P θ)
  (S : PaperBase M) (hS : S.base = rootBase hc ϖ θ)

include hS in
theorem rootConjIFn_fourierIFn {p n : ℕ}
    (f : (b : Fin p → VF M) → IFn (settingAtE hc S b) n)
    (c : Fin (1 + p) → VF M)
    (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl 0)) (vfAssign c)) :
    rootConjIFn hc D ϖ θ hU hθ S hS
        (fun b => FourierSection4.Bdd.fourierIFn (settingAtE hc S b) n (f b)) c =
      FourierSection4.Bdd.fourierIFn (settingAt hc (pointedBaseOf hc ϖ hU S) c) n
        (rootConjIFn hc D ϖ θ hU hθ S hS f c) := by
  rw [rootConjIFn_of_root hc D ϖ θ hU hθ S hS _ c hcRoot,
    rootConjIFn_of_root hc D ϖ θ hU hθ S hS f c hcRoot]
  exact transportIFn_fourierIFn _ _ _

include hS in
theorem rootConjIFn_convIFn {p n : ℕ}
    (f g : (b : Fin p → VF M) → IFn (settingAtE hc S b) n)
    (c : Fin (1 + p) → VF M)
    (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl 0)) (vfAssign c)) :
    rootConjIFn hc D ϖ θ hU hθ S hS
        (fun b => convIFn (settingAtE hc S b) n (f b) (g b)) c =
      convIFn (settingAt hc (pointedBaseOf hc ϖ hU S) c) n
        (rootConjIFn hc D ϖ θ hU hθ S hS f c)
        (rootConjIFn hc D ϖ θ hU hθ S hS g c) := by
  rw [rootConjIFn_of_root hc D ϖ θ hU hθ S hS _ c hcRoot,
    rootConjIFn_of_root hc D ϖ θ hU hθ S hS f c hcRoot,
    rootConjIFn_of_root hc D ϖ θ hU hθ S hS g c hcRoot]
  exact transportIFn_convIFn _ _ _ _

include hS in
theorem rootConjIFn_one_fourierIFn {n : ℕ} (f : IFn (fourierSetting hc S) n)
    (c : Fin 1 → VF M)
    (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl (0 : Fin 1))) (vfAssign c)) :
    rootConjIFn_one hc D ϖ θ hU hθ S hS
        (FourierSection4.Bdd.fourierIFn (fourierSetting hc S) n f) c =
      FourierSection4.Bdd.fourierIFn (settingAt hc (pointedBaseOf hc ϖ hU S) c) n
        (rootConjIFn_one hc D ϖ θ hU hθ S hS f c) := by
  rw [rootConjIFn_one_of_root hc D ϖ θ hU hθ S hS _ c hcRoot,
    rootConjIFn_one_of_root hc D ϖ θ hU hθ S hS f c hcRoot]
  exact transportIFn_fourierIFn _ _ _

include hS in
theorem rootConjIFn_one_convIFn {n : ℕ} (f g : IFn (fourierSetting hc S) n)
    (c : Fin 1 → VF M)
    (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl (0 : Fin 1))) (vfAssign c)) :
    rootConjIFn_one hc D ϖ θ hU hθ S hS (convIFn (fourierSetting hc S) n f g) c =
      convIFn (settingAt hc (pointedBaseOf hc ϖ hU S) c) n
        (rootConjIFn_one hc D ϖ θ hU hθ S hS f c)
        (rootConjIFn_one hc D ϖ θ hU hθ S hS g c) := by
  rw [rootConjIFn_one_of_root hc D ϖ θ hU hθ S hS _ c hcRoot,
    rootConjIFn_one_of_root hc D ϖ θ hU hθ S hS f c hcRoot,
    rootConjIFn_one_of_root hc D ϖ θ hU hθ S hS g c hcRoot]
  exact transportIFn_convIFn _ _ _ _

end RootConjSchwartz

/-! ### Rational polydisc formulas and parameter-padded `KRCFamily` -/

section RatPolyE

/-- `VF` power term `t^s` in `LRVpt`. -/
def vfPowTermE {α : Type} (t : LRVpt.Term α) : ℕ → LRVpt.Term α
  | 0 => Term.func (Sum.inl Fn.vfOne) Fin.elim0
  | j + 1 => Term.func (Sum.inl Fn.vfMul) ![vfPowTermE t j, t]

private theorem realize_vfPowTermE {K U α : Type} [Monoid K] [LRV.Structure U]
    (point : U) (z : α → Pointed U point) (pack : K → U)
    (hone : SpecialTransformations.Milestone0.Transfer.iVFOne = pack 1)
    (hmul : ∀ x y, iVFMul (pack x) (pack y) = pack (x * y))
    (t : LRVpt.Term α) (x : K) (ht : t.realize (M := Pointed U point) z = pack x) :
    ∀ j : ℕ, (vfPowTermE t j).realize (M := Pointed U point) z = pack (x ^ j)
  | 0 => by
    rw [pow_zero]
    change Structure.funMap (L := LRV) (M := U) Fn.vfOne _ = pack 1
    have h0 : (fun i : Fin 0 => ((Fin.elim0 i : LRVpt.Term α).realize (M := Pointed U point) z : U)) =
        Fin.elim0 := funext fun i => i.elim0
    rw [h0]
    exact hone
  | j + 1 => by
    refine (Term.realize_functions_apply₂ (M := Pointed U point) (f := Sum.inl Fn.vfMul)
      (t₁ := vfPowTermE t j) (t₂ := t) (v := z)).trans ?_
    change iVFMul ((vfPowTermE t j).realize (M := Pointed U point) z)
      (t.realize (M := Pointed U point) z) = _
    rw [realize_vfPowTermE point z pack hone hmul t x ht j, ht, hmul, pow_succ]

/-- Quantifier-free formula expressing `v(x (I i)) > (r / s) v(ϖ)` for every `i : Fin n`,
via `v(x (I i)^s) > r v(ϖ)`. -/
def ratPolyFormulaE {k n : ℕ} (I : Fin n → Fin k) (r : ℤ) (s : ℕ) :
    LRVpt.Formula (Fin k ⊕ Fin 0) :=
  Formula.iInf fun i : Fin n => ∼(PtTerm.le
    (PtTerm.rv (vfPowTermE (Term.var (Sum.inl (I i))) s)) (ptRVZPow (PtTerm.rv tPt) r))

theorem ratPolyFormulaE_isQF {k n : ℕ} (I : Fin n → Fin k) (r : ℤ) (s : ℕ) :
    (ratPolyFormulaE I r s).IsQF := by
  let φ : Fin n → LRVpt.Formula (Fin k ⊕ Fin 0) := fun i => ∼(PtTerm.le
    (PtTerm.rv (vfPowTermE (Term.var (Sum.inl (I i))) s)) (ptRVZPow (PtTerm.rv tPt) r))
  have h (xs : List (Fin n)) : ((xs.map φ).foldr (· ⊓ ·) ⊤).IsQF := by
    induction xs with
    | nil => exact BoundedFormula.IsQF.top
    | cons i xs ih => exact (BoundedFormula.IsAtomic.rel _ _).isQF.not.inf ih
  unfold ratPolyFormulaE Formula.iInf BoundedFormula.iInf
  exact h _

private theorem holds_ratPolyFormulaE {K U : Type} [Monoid K] [LRV.Structure U]
    (point : U) (pack : K → U)
    (hone : SpecialTransformations.Milestone0.Transfer.iVFOne = pack 1)
    (hmul : ∀ x y, iVFMul (pack x) (pack y) = pack (x * y))
    {k n : ℕ} (I : Fin n → Fin k) (r : ℤ) (s : ℕ) (x : Fin k → K) :
    Holds point (ratPolyFormulaE I r s) (Sum.elim (pack ∘ x) Fin.elim0) ↔
      ∀ i, Holds point (SchwartzAux.openDiscFormula1 r)
        (Sum.elim (fun _ : Fin 1 => pack (x (I i) ^ s)) Fin.elim0) := by
  unfold ratPolyFormulaE Holds
  rw [Formula.realize_iInf]
  refine forall_congr' fun i => ?_
  unfold SchwartzAux.openDiscFormula1
  rw [Formula.realize_not, Formula.realize_not,
    SchwartzAux.realize_ptLe', SchwartzAux.realize_ptLe',
    SchwartzAux.realize_ptRV', SchwartzAux.realize_ptRV']
  rw [realize_vfPowTermE point _ pack hone hmul _ (x (I i)) rfl s]
  have hsize {A B : Type} (z : A → Pointed U point) (w : B → Pointed U point) :
      ∀ j : ℕ, ((ptRVPow (PtTerm.rv tPt) j).realize (M := Pointed U point) z : U) =
        ((ptRVPow (PtTerm.rv tPt) j).realize (M := Pointed U point) w : U) := by
    intro j
    induction j with
    | zero =>
      exact (SchwartzAux.realize_ptRVOne' z).trans (SchwartzAux.realize_ptRVOne' w).symm
    | succ j ih =>
      simp only [ptRVPow, SchwartzAux.realize_ptRVMul', SchwartzAux.realize_ptRV',
        SchwartzAux.realize_ptTPt']
      exact congrArg (fun q : U => iRVMul q (iRv point)) ih
  have hr {A B : Type} (z : A → Pointed U point) (w : B → Pointed U point) :
      ((ptRVZPow (PtTerm.rv tPt) r).realize (M := Pointed U point) z : U) =
        ((ptRVZPow (PtTerm.rv tPt) r).realize (M := Pointed U point) w : U) := by
    cases r with
    | ofNat j => exact hsize z w j
    | negSucc j =>
      simp only [ptRVZPow, SchwartzAux.realize_ptRVInv']
      exact congrArg iRVInvFn (hsize z w (j + 1))
  rw [hr]
  rfl

theorem holds_ratPolyFormulaE_model {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (ϖ : M) (hU : ModelsTheory ϖ ACVFpt)
    (ϖv : VF M) (hϖv : ϖv.val = ϖ) (hϖ0 : ϖv ≠ 0)
    {k n : ℕ} (I : Fin n → Fin k) (r : ℤ) (s : ℕ) (hs : 1 ≤ s) (δ : Gamma M)
    (hδ : δ ^ (s : ℤ) = vϖ ϖv hϖ0 ^ r) (x : Fin k → VF M) :
    Holds ϖ (ratPolyFormulaE I r s) (vfAssign x) ↔ ∀ i, δ.val < vfValue (x (I i)) := by
  have hone : SpecialTransformations.Milestone0.Transfer.iVFOne = ((1 : VF M)).val := rfl
  have hmul (a b : VF M) : iVFMul a.val b.val = (a * b).val := rfl
  have hpt : SchwartzAux.ptVF ϖ hU = ϖv := Subtype.ext hϖv.symm
  have hptval : SchwartzAux.ptVal ϖ hU = vϖ ϖv hϖ0 := by
    unfold SchwartzAux.ptVal vϖ
    simp only [hpt]
  rw [show vfAssign x = Sum.elim (Subtype.val ∘ x) Fin.elim0 from rfl,
    holds_ratPolyFormulaE (K := VF M) ϖ Subtype.val hone hmul]
  refine forall_congr' fun i => ?_
  have hz : Sum.elim (fun _ : Fin 1 => (x (I i) ^ s).val) Fin.elim0 =
      vfAssign ![x (I i) ^ s] := by
    funext j
    rcases j with j | j
    · rw [Fin.eq_zero j]; rfl
    · exact j.elim0
  rw [hz, SchwartzAux.holds_openDiscFormula1_model ϖ hU, hptval, ← hδ, zpow_natCast]
  by_cases hx : x (I i) = 0
  · rw [hx, zero_pow (by omega : s ≠ 0),
      (DiamondIntegral.Section2.vfValue_eq_infinity_iff (0 : VF M)).mpr rfl]
    exact ⟨fun _ => lt_of_le_of_ne (Values.le_infinity _) δ.property,
      fun _ => lt_of_le_of_ne (Values.le_infinity _) (δ ^ s).property⟩
  · let γ := DiamondIntegral.Section2.finiteValue (x (I i)) hx
    have hval : vfValue (x (I i) ^ s) = (γ ^ s).val := by
      change Values.vfValueHom (x (I i) ^ s) = _
      rw [map_pow, gamma_val_pow]
      rfl
    rw [hval]
    exact gamma_pow_lt_iff hs δ γ

theorem holdsAt_ratPolyFormulaE_local (L : PointedLocalField) {k n : ℕ}
    (I : Fin n → Fin k) (r : ℤ) (s : ℕ) (hs : 1 ≤ s) (x : Fin k → L.carrier) :
    L.HoldsAt (ratPolyFormulaE I r s) x Fin.elim0 ↔
      ∀ i, x (I i) = 0 ∨ ((r * eL L : ℚ) / s : ℚ) < (ordZ L.carrier (x (I i)) : ℚ) := by
  have hz (x : Fin k → L.carrier) : L.assign x Fin.elim0 = Sum.elim (Sum.inl ∘ x) Fin.elim0 := by
    funext j
    rcases j with j | j
    · rfl
    · exact j.elim0
  change Holds L.pt (ratPolyFormulaE I r s) (L.assign x Fin.elim0) ↔ _
  rw [hz, holds_ratPolyFormulaE L.pt Sum.inl
    (ACVFQE.Models.ConcreteValued.vfOne_eq (vL L.carrier))
    (ACVFQE.Models.ConcreteValued.vfMul_eq (vL L.carrier))]
  refine forall_congr' fun i => ?_
  have hz' : Sum.elim (fun _ : Fin 1 => Sum.inl (x (I i) ^ s)) Fin.elim0 =
      L.assign ![x (I i) ^ s] Fin.elim0 := by
    funext j
    rcases j with j | j
    · rw [Fin.eq_zero j]; rfl
    · exact j.elim0
  rw [hz']
  change L.HoldsAt (SchwartzAux.openDiscFormula1 r) ![x (I i) ^ s] Fin.elim0 ↔ _
  rw [SchwartzAux.holdsAt_openDiscFormula1_local]
  by_cases hx : x (I i) = 0
  · rw [hx, zero_pow (by omega : s ≠ 0), ord_zero]
    exact iff_of_true (WithTop.coe_lt_top _) (Or.inl rfl)
  · rw [or_iff_right hx, ord_of_ne_zero (pow_ne_zero s hx), WithTop.coe_lt_coe, ordZ_pow]
    have hspos : (0 : ℚ) < (s : ℚ) := by exact_mod_cast (show 0 < s by omega)
    rw [div_lt_iff₀ hspos, mul_comm (ordZ L.carrier (x (I i)) : ℚ) (s : ℚ)]
    exact_mod_cast Iff.rfl

/-- Lift a `KRCFamily 1 N` to a `KRCFamily (1 + p) N` by appending `p` dummy trailing parameters. -/
def padRightKRCFamily {N : ℕ} (p : ℕ) (H : KRCFamily 1 N) : KRCFamily (1 + p) N where
  r := H.r
  k := H.k
  ε := H.ε
  hε := H.hε
  code := fun i => relabelParams (H.code i) (Sum.map (Fin.castAdd p) id)
  qf := fun i => relabelParams_qf (H.qf i) _

theorem paramFibreCode_padRight_volL {p N k : ℕ} (c : VFCode 1 0 (N + k))
    (L : PointedLocalField) (y : L.carrier) (b : Fin p → L.carrier) (w : Fin N → L.carrier) :
    (paramFibreCode (relabelParams c (Sum.map (Fin.castAdd p) id))).volL L
        (Fin.append (Fin.append ![y] b) w) Fin.elim0 =
      (paramFibreCode c).volL L (Fin.append ![y] w) Fin.elim0 := by
  let sel : Fin (1 + N) → Fin ((1 + p) + N) :=
    Fin.addCases (fun j => Fin.castAdd N (Fin.castAdd p j)) (fun j => Fin.natAdd (1 + p) j)
  have hvars :
      paramFibreVars (1 + p) N k c.m ∘ Sum.map (Sum.map (Fin.castAdd p : Fin 1 → Fin (1 + p)) id) id =
        Sum.map (Sum.map sel id) id ∘ paramFibreVars 1 N k c.m := by
    funext u
    rcases u with (j | j) | (j | j)
    · simp [paramFibreVars, sel]
    · exact j.elim0
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [paramFibreVars, sel]
    · rfl
  have heq : (paramFibreCode (relabelParams c (Sum.map (Fin.castAdd p) id))).volL L
        (Fin.append (Fin.append ![y] b) w) Fin.elim0 =
      (relabelParams (paramFibreCode c) (Sum.map sel id)).volL L
        (Fin.append (Fin.append ![y] b) w) Fin.elim0 := by
    unfold VFCode.volL
    congr 1; funext t
    have hdom : (paramFibreCode (relabelParams c (Sum.map (Fin.castAdd p) id))).fibreL L
          (Fin.append (Fin.append ![y] b) w) Fin.elim0 t =
        (relabelParams (paramFibreCode c) (Sum.map sel id)).fibreL L
          (Fin.append (Fin.append ![y] b) w) Fin.elim0 t := by
      ext u
      change Holds L.pt ((c.dom.relabel _).relabel _) _ ↔ Holds L.pt ((c.dom.relabel _).relabel _) _
      simp only [Holds, Formula.realize_relabel, Function.comp_assoc]
      exact (congrArg (Formula.Realize (M := Pointed L.K L.pt) c.dom)
        (congrArg ((paramFibreCode (relabelParams c (Sum.map (Fin.castAdd p) id))).assignL L
          (Fin.append (Fin.append ![y] b) w) Fin.elim0 u t ∘ ·) hvars)).to_iff
    rw [hdom]
    congr 1; funext u; congr 1
    unfold VFCode.formL
    apply Finset.sum_congr rfl; intro j _
    change (((c.form.pres j).relabel _).relabel _).valueL L _ =
      (((c.form.pres j).relabel _).relabel _).valueL L _
    simp only [SchwartzFamiliesAux.valueL_relabel', Function.comp_assoc]
    exact congrArg ((c.form.pres j).valueL L)
      (congrArg ((paramFibreCode (relabelParams c (Sum.map (Fin.castAdd p) id))).assignL L
        (Fin.append (Fin.append ![y] b) w) Fin.elim0 u t ∘ ·) hvars)
  rw [heq]
  apply relabelParams_vol
  funext u; rcases u with j | j
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp [sel, PointedLocalField.assign, mixedAssign, Fin.append_left]
    · simp [sel, PointedLocalField.assign, mixedAssign, Fin.append_right]
  · exact j.elim0

theorem padRightKRCFamily_loc {N p : ℕ} (H : KRCFamily 1 N) (L : PointedLocalField)
    (y : L.carrier) (b : Fin p → L.carrier) (w : Fin N → L.carrier) :
    (padRightKRCFamily p H).loc L (Fin.append ![y] b) w = H.loc L ![y] w := by
  unfold KRCFamily.loc padRightKRCFamily
  dsimp only
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [paramFibreCode_padRight_volL]

theorem padRightKRCFamily_representsAt {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M)
    {N p : ℕ} {H : KRCFamily 1 N} {θv : VF M} {b : Fin p → VF M}
    {T₁ T₂ : Setting M} (hsub : (T₁.C.base : Set M) ⊆ T₂.C.base) {f : T₁.Fun N}
    (hH : H.RepresentsAt hc ϖ ![θv] T₁ f) :
    (padRightKRCFamily p H).RepresentsAt hc ϖ (Fin.append ![θv] b) T₂ (funBc T₁ T₂ hsub f) := by
  obtain ⟨X, hXrep, hXreal⟩ := hH
  refine ⟨fun i => Bounded.extObj hsub (X i), ?_, fun i C hC => ?_⟩
  · have hbc : funBc T₁ T₂ hsub (Quotient.mk _ (signedRep H.k H.ε X)) =
        Quotient.mk _ (signedRep H.k H.ε (fun i => Bounded.extObj hsub (X i))) := by
      change Quotient.mk _ (bcRep hsub (signedRep H.k H.ε X)) = _
      congr 1
      unfold bcRep signedRep
      congr 1 <;>
      · rw [List.map_filterMap]
        refine List.filterMap_congr fun i _ => ?_
        split_ifs <;> rfl
    rw [← hXrep, hbc]
    rfl
  · apply SchwartzFamiliesAux.relabelParams_realizesIn'
    have hcomp : vfAssign (Fin.append ![θv] b) ∘ Sum.map (Fin.castAdd p) id = vfAssign ![θv] := by
      funext u; rcases u with j | j
      · simp [vfAssign, Fin.append_left]
      · exact j.elim0
    rw [hcomp]
    exact hXreal i C (hsub.trans hC)

/-- Helper: translation invariance of `repLocalE` on a rational open polydisc `𝔬(0, β)`
(`β ^ s = v(ϖ) ^ r`) via `KRCFamily.exists_affine_E`, `corollary_3_4_3_family_E`, and
`corollary_3_4_1_family_indep_E`. -/
theorem repLocalE_translate_inv_on_rat {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
    (D : PrimitivePolynomial) (ϖ θ : M)
    (hU : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ D.P θ)
    (S : PaperBase M) (hS : S.base = rootBase hc ϖ θ)
    (ϖv : VF M) (hϖv : ϖv.val = ϖ) (hϖ0 : ϖv ≠ 0)
    {n : ℕ} (F : IRep (fourierSetting hc S) n)
    (R : Bounded.Rep (M := M) (S.base : Set M) (1 + n)) (hR : Quotient.mk _ R = F.1)
    (rβ : ℤ) (sβ : ℕ) (hsβ : 1 ≤ sβ) (β : Gamma M)
    (hβ : β ^ (sβ : ℤ) = vϖ ϖv hϖ0 ^ rβ)
    (hconst : FourierSection4.Bdd.ConstOnBalls β F.1) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ (d : T.toPointedLocalField.carrier) (a b : Fin n → T.toPointedLocalField.carrier),
        (∀ i, b i = 0 ∨
          ((rβ * eL T.toPointedLocalField : ℚ) / sβ : ℚ) <
            ((ordZ T.toPointedLocalField.carrier (b i) : ℤ) : ℚ)) →
        repLocalE hc ϖ θ hθ.iVF S hS R T (Fin.append ![d] (a + b)) =
          repLocalE hc ϖ θ hθ.iVF S hS R T (Fin.append ![d] a) := by
  let Sf := fourierSetting hc S
  let γ : LRVpt.Formula (Fin (1 + n) ⊕ Fin 0) :=
    ratPolyFormulaE (Fin.natAdd 1 : Fin n → Fin (1 + n)) rβ sβ
  have hγ : γ.IsQF := ratPolyFormulaE_isQF _ _ _
  have hsub (b : Fin n → VF M) : (Sf.C.base : Set M) ⊆ (settingAtE hc S b).C.base :=
    fun x hx => (subset_closureBase _).1 (Or.inl hx)
  let f (b : Fin n → VF M) : (settingAtE hc S b).Fun (1 + n) := funBc Sf (settingAtE hc S b) (hsub b) F.1
  let H : KRCFamily (1 + n) (1 + n) := padRightKRCFamily n (repToKRCFamily hc ϖ θ hθ.iVF S hS R)
  have hH (b : Fin n → VF M) (_ : Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b))) :
      H.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (f b) := by
    have hrep := repToKRCFamily_representsAt hc ϖ θ hθ.iVF S hS R
    rw [hR] at hrep
    exact padRightKRCFamily_representsAt hc ϖ (hsub b) hrep
  let Mat (_ : Fin n → VF M) : Matrix (Fin (1 + n)) (Fin (1 + n)) (VF M) := 1
  have hMat (b : Fin n → VF M) (i j : Fin (1 + n)) :
      (Mat b i j).val ∈ ((settingAtE hc S b).C.base : Set M) := by
    simp only [Mat, Matrix.one_apply]
    split_ifs
    · exact (settingAtE hc S b).one_mem_base
    · exact (settingAtE hc S b).zero_mem_base
  have hdet (b : Fin n → VF M) : (Mat b).det ≠ 0 := by
    simp only [Mat, Matrix.det_one]
    exact one_ne_zero
  let w (b : Fin n → VF M) : Fin (1 + n) → VF M := Fin.append ![0] b
  have hw (b : Fin n → VF M) (j : Fin (1 + n)) :
      (w b j).val ∈ ((settingAtE hc S b).C.base : Set M) := by
    dsimp only [w]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left, Fin.eq_zero i]
      exact (settingAtE hc S b).zero_mem_base
    · rw [Fin.append_right]
      exact (subset_closureBase _).1 (Or.inr ⟨i, rfl⟩)
  let vfZeroT : LRVpt.Term (Fin ((1 + n) + 1) ⊕ Fin 0) := Term.func (Sum.inl Fn.vfZero) Fin.elim0
  let vfOneT : LRVpt.Term (Fin ((1 + n) + 1) ⊕ Fin 0) := Term.func (Sum.inl Fn.vfOne) Fin.elim0
  let varZ : LRVpt.Term (Fin ((1 + n) + 1) ⊕ Fin 0) := Term.var (Sum.inl (Fin.last (1 + n)))
  let μ (i j : Fin (1 + n)) : LRVpt.Formula (Fin ((1 + n) + 1) ⊕ Fin 0) :=
    if i = j then varZ.equal vfOneT else varZ.equal vfZeroT
  let ν (j : Fin (1 + n)) : LRVpt.Formula (Fin ((1 + n) + 1) ⊕ Fin 0) :=
    Fin.addCases (fun _ => varZ.equal vfZeroT)
      (fun l => varZ.equal (Term.var (Sum.inl (Fin.castSucc (Fin.natAdd 1 l))))) j
  have hμq (i j : Fin (1 + n)) : (μ i j).IsQF := by
    dsimp only [μ]
    split_ifs <;> exact (BoundedFormula.IsAtomic.equal _ _).isQF
  have hνq (j : Fin (1 + n)) : (ν j).IsQF := by
    dsimp only [ν]
    refine Fin.addCases (fun _ => ?_) (fun _ => ?_) j <;>
      simp only [Fin.addCases_left, Fin.addCases_right] <;>
      exact (BoundedFormula.IsAtomic.equal _ _).isQF
  have hreal0 {K : Type} [LRV.Structure K] (pt : K) (s : Fin ((1 + n) + 1) ⊕ Fin 0 → K) :
      (vfZeroT.realize (M := Pointed K pt) s : K) =
        SpecialTransformations.Milestone0.Transfer.iVFZero := by
    change Structure.funMap (L := LRV) (M := K) Fn.vfZero _ = _
    exact congrArg (Structure.funMap (L := LRV) (M := K) Fn.vfZero)
      (Subsingleton.elim _ (Fin.elim0 : Fin 0 → K))
  have hreal1 {K : Type} [LRV.Structure K] (pt : K) (s : Fin ((1 + n) + 1) ⊕ Fin 0 → K) :
      (vfOneT.realize (M := Pointed K pt) s : K) =
        SpecialTransformations.Milestone0.Transfer.iVFOne := by
    change Structure.funMap (L := LRV) (M := K) Fn.vfOne _ = _
    exact congrArg (Structure.funMap (L := LRV) (M := K) Fn.vfOne)
      (Subsingleton.elim _ (Fin.elim0 : Fin 0 → K))
  have hμM (b : Fin n → VF M) (_ : Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)))
      (i j : Fin (1 + n)) (z : VF M) :
      Holds ϖ (μ i j) (vfAssign (Fin.snoc (Fin.append ![⟨θ, hθ.iVF⟩] b) z)) ↔ z = Mat b i j := by
    dsimp only [μ, Mat, Matrix.one_apply]
    split_ifs with hij
    · change Formula.Realize (M := Pointed M ϖ) (varZ.equal vfOneT) _ ↔ z = 1
      rw [Formula.realize_equal, hreal1]
      simp only [varZ, Term.realize_var, vfAssign, Sum.elim_inl, Fin.snoc_last]
      change z.val = (1 : VF M).val ↔ z = 1
      exact Subtype.ext_iff.symm
    · change Formula.Realize (M := Pointed M ϖ) (varZ.equal vfZeroT) _ ↔ z = 0
      rw [Formula.realize_equal, hreal0]
      simp only [varZ, Term.realize_var, vfAssign, Sum.elim_inl, Fin.snoc_last]
      change z.val = (0 : VF M).val ↔ z = 0
      exact Subtype.ext_iff.symm
  have hνM (b : Fin n → VF M) (_ : Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)))
      (j : Fin (1 + n)) (z : VF M) :
      Holds ϖ (ν j) (vfAssign (Fin.snoc (Fin.append ![⟨θ, hθ.iVF⟩] b) z)) ↔ z = w b j := by
    dsimp only [ν, w]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [Fin.addCases_left, Fin.append_left, Fin.eq_zero i, Matrix.cons_val_zero]
      change Formula.Realize (M := Pointed M ϖ) (varZ.equal vfZeroT) _ ↔ z = 0
      rw [Formula.realize_equal, hreal0]
      simp only [varZ, Term.realize_var, vfAssign, Sum.elim_inl, Fin.snoc_last]
      change z.val = (0 : VF M).val ↔ z = 0
      exact Subtype.ext_iff.symm
    · simp only [Fin.addCases_right, Fin.append_right]
      change Formula.Realize (M := Pointed M ϖ)
        (varZ.equal (Term.var (Sum.inl (Fin.castSucc (Fin.natAdd 1 i))))) _ ↔ z = b i
      rw [Formula.realize_equal]
      simp only [varZ, Term.realize_var, vfAssign, Sum.elim_inl, Fin.snoc_last,
        Fin.snoc_castSucc, Fin.append_right]
      exact Subtype.ext_iff.symm
  let MT (T : RootedLocalField D.P) (_ : Fin n → T.toPointedLocalField.carrier) :
      Matrix (Fin (1 + n)) (Fin (1 + n)) T.toPointedLocalField.carrier := 1
  let wT (T : RootedLocalField D.P) (b : Fin n → T.toPointedLocalField.carrier) :
      Fin (1 + n) → T.toPointedLocalField.carrier := Fin.append ![0] b
  have hMT : ∀ᶠ T in largePE D.P, ∀ b : Fin n → T.toPointedLocalField.carrier,
      T.toPointedLocalField.HoldsAt γ (Fin.append ![T.theta] b) Fin.elim0 →
      ∀ i j (z : T.toPointedLocalField.carrier),
        T.toPointedLocalField.HoldsAt (μ i j) (Fin.snoc (Fin.append ![T.theta] b) z) Fin.elim0 ↔
          z = MT T b i j := Filter.Eventually.of_forall fun T b _ i j z => by
    dsimp only [μ, MT, Matrix.one_apply]
    split_ifs with hij
    · change Formula.Realize (M := Pointed T.toPointedLocalField.K T.toPointedLocalField.pt)
        (varZ.equal vfOneT) _ ↔ z = 1
      rw [Formula.realize_equal, hreal1,
        ACVFQE.Models.ConcreteValued.vfOne_eq (vL T.toPointedLocalField.carrier)]
      simp only [varZ, Term.realize_var, PointedLocalField.assign, mixedAssign,
        Sum.elim_inl, Fin.snoc_last]
      exact ⟨fun h => Sum.inl.inj h, congrArg Sum.inl⟩
    · change Formula.Realize (M := Pointed T.toPointedLocalField.K T.toPointedLocalField.pt)
        (varZ.equal vfZeroT) _ ↔ z = 0
      rw [Formula.realize_equal, hreal0,
        ACVFQE.Models.ConcreteValued.vfZero_eq (vL T.toPointedLocalField.carrier)]
      simp only [varZ, Term.realize_var, PointedLocalField.assign, mixedAssign,
        Sum.elim_inl, Fin.snoc_last]
      exact ⟨fun h => Sum.inl.inj h, congrArg Sum.inl⟩
  have hwT : ∀ᶠ T in largePE D.P, ∀ b : Fin n → T.toPointedLocalField.carrier,
      T.toPointedLocalField.HoldsAt γ (Fin.append ![T.theta] b) Fin.elim0 →
      ∀ j (z : T.toPointedLocalField.carrier),
        T.toPointedLocalField.HoldsAt (ν j) (Fin.snoc (Fin.append ![T.theta] b) z) Fin.elim0 ↔
          z = wT T b j := Filter.Eventually.of_forall fun T b _ j z => by
    dsimp only [ν, wT]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [Fin.addCases_left, Fin.append_left, Fin.eq_zero i, Matrix.cons_val_zero]
      change Formula.Realize (M := Pointed T.toPointedLocalField.K T.toPointedLocalField.pt)
        (varZ.equal vfZeroT) _ ↔ z = 0
      rw [Formula.realize_equal, hreal0,
        ACVFQE.Models.ConcreteValued.vfZero_eq (vL T.toPointedLocalField.carrier)]
      simp only [varZ, Term.realize_var, PointedLocalField.assign, mixedAssign,
        Sum.elim_inl, Fin.snoc_last]
      exact ⟨fun h => Sum.inl.inj h, congrArg Sum.inl⟩
    · simp only [Fin.addCases_right, Fin.append_right]
      change Formula.Realize (M := Pointed T.toPointedLocalField.K T.toPointedLocalField.pt)
        (varZ.equal (Term.var (Sum.inl (Fin.castSucc (Fin.natAdd 1 i))))) _ ↔ z = b i
      rw [Formula.realize_equal]
      simp only [varZ, Term.realize_var, PointedLocalField.assign, mixedAssign,
        Sum.elim_inl, Fin.snoc_last, Fin.snoc_castSucc, Fin.append_right]
      exact ⟨fun h => Sum.inl.inj h, congrArg Sum.inl⟩
  obtain ⟨H', hH'⟩ := KRCFamily.exists_affine_E hc D ϖ θ hU hθ S hS γ hγ Mat w hMat hw hdet
    μ ν hμq hνq hμM hνM f H hH
  obtain ⟨N₁, hN₁⟩ := corollary_3_4_3_family_E hc D ϖ θ hU hθ S hS γ hγ Mat w hMat hw hdet
    μ ν hμq hνq hμM hνM MT wT hMT hwT f H H' hH hH'
  -- On `γ`, the translated function equals `f b` by `hconst`.
  have haff_eq (b : Fin n → VF M) (hb : Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b))) :
      Setting.Fun.affine (settingAtE hc S b) (Mat b) (hMat b) (hdet b) (w b) (hw b) (f b) = f b := by
    rw [holds_ratPolyFormulaE_model ϖ hU ϖv hϖv hϖ0 _ rβ sβ hsβ β hβ] at hb
    simp only [Fin.append_right] at hb
    refine Setting.Fun.ext fun p => ?_
    obtain ⟨d, y, rfl⟩ := exists_append p
    let x : Fin (1 + n) → VF M := Fin.append d (y - b)
    have hxy : Mat b *ᵥ x + w b = Fin.append d y := by
      simp only [Mat, Matrix.one_mulVec, x, w]
      funext j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp [Fin.append_left]
      · simp [Fin.append_right]
    have h1 := Setting.Fun.affine_value (S := settingAtE hc S b)
      (Mat b) (hMat b) (hdet b) (w b) (hw b) (f b) x (Fin.append d y) hxy
    have hconst' : Agr hc (Setting.Fun.value Sf F.1 x) (Setting.Fun.value Sf F.1 (Fin.append d y)) :=
      hconst d (y - b) y (by
        change ∀ i, β.val < vfValue (y i - (y i - b i))
        simpa only [sub_sub_cancel] using hb)
    have hconst_bc : Agr hc (Setting.Fun.value (settingAtE hc S b) (f b) x)
        (Setting.Fun.value (settingAtE hc S b) (f b) (Fin.append d y)) := by
      let Y := Bounded.adjoinPt ((settingAtE hc S b).C.base : Set M) x ∪
        Bounded.adjoinPt ((settingAtE hc S b).C.base : Set M) (Fin.append d y)
      refine agr_via Y (Set.subset_union_left.trans (subset_cl Y))
        (Set.subset_union_right.trans (subset_cl Y)) (fun c hc' => hc') ?_
      have hSx : Bounded.adjoinPt (Sf.C.base : Set M) x ⊆ cl Y :=
        (adjoinPt_mono (hsub b) x).trans (Set.subset_union_left.trans (subset_cl Y))
      have hSy : Bounded.adjoinPt (Sf.C.base : Set M) (Fin.append d y) ⊆ cl Y :=
        (adjoinPt_mono (hsub b) (Fin.append d y)).trans (Set.subset_union_right.trans (subset_cl Y))
      rw [funBc_value, funBc_value, baseChangeKRC_baseChangeKRC, baseChangeKRC_baseChangeKRC]
      exact hconst'.bc_eq hSx hSy
    have hdef : ∀ c ∈ Bounded.adjoinPt ((settingAtE hc S b).C.base : Set M) x,
        (Bounded.adjoinPt ((settingAtE hc S b).C.base : Set M) (Fin.append d y) ∪
          Bounded.adjoinPt ((settingAtE hc S b).C.base : Set M) (Fin.append d y)).Definable₁ LRV {c} := by
      have hB : ((settingAtE hc S b).C.base : Set M) ⊆
          cl (Bounded.adjoinPt ((settingAtE hc S b).C.base : Set M) (Fin.append d y)) :=
        fun c hc' => subset_cl _ (Or.inl hc')
      have hdy : ∀ j, (Fin.append d y j).val ∈
          cl (Bounded.adjoinPt ((settingAtE hc S b).C.base : Set M) (Fin.append d y)) :=
        fun j => subset_cl _ (coord_mem_adjoinPt _ j)
      have hd_cl : ∀ j, (d j).val ∈
          cl (Bounded.adjoinPt ((settingAtE hc S b).C.base : Set M) (Fin.append d y)) :=
        fun j => by simpa only [Fin.append_left] using hdy (Fin.castAdd n j)
      have hy_cl : ∀ j, (y j).val ∈
          cl (Bounded.adjoinPt ((settingAtE hc S b).C.base : Set M) (Fin.append d y)) :=
        fun j => by simpa only [Fin.append_right] using hdy (Fin.natAdd 1 j)
      have hb_cl : ∀ j, (b j).val ∈
          cl (Bounded.adjoinPt ((settingAtE hc S b).C.base : Set M) (Fin.append d y)) :=
        fun j => hB ((subset_closureBase _).1 (Or.inr ⟨j, rfl⟩))
      have hx_cl : ∀ j, (x j).val ∈
          cl (Bounded.adjoinPt ((settingAtE hc S b).C.base : Set M) (Fin.append d y)) :=
        append_closure hd_cl (fun j => vf_sub_mem_closure' (hy_cl j) (hb_cl j))
      rw [Set.union_self]
      exact adjoinPt_definable (Bounded.subset_adjoinPt _ _) x hx_cl
    exact Agr.eq (Agr.trans h1 hconst_bc hdef)
  have hH'_f (b : Fin n → VF M) (hb : Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b))) :
      H'.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (f b) := by
    rw [← haff_eq b hb]
    exact hH' b hb
  obtain ⟨N₂, hN₂⟩ := corollary_3_4_1_family_indep_E hc D ϖ θ hU hθ S hS γ hγ f H' H hH'_f hH
  refine ⟨max N₁ N₂, fun T hT d a b hb => ?_⟩
  have hγT : T.toPointedLocalField.HoldsAt γ (Fin.append ![T.theta] b) Fin.elim0 := by
    change T.toPointedLocalField.HoldsAt (ratPolyFormulaE (Fin.natAdd 1) rβ sβ)
      (Fin.append ![T.theta] b) Fin.elim0
    rw [holdsAt_ratPolyFormulaE_local T.toPointedLocalField _ rβ sβ hsβ]
    simpa only [Fin.append_right] using hb
  have h1 := hN₁ T ((le_max_left _ _).trans_lt hT) b hγT (Fin.append ![d] a)
  have h2 := hN₂ T ((le_max_right _ _).trans_lt hT) b hγT (Fin.append ![d] (a + b))
  have hvec : MT T b *ᵥ Fin.append ![d] a + wT T b = Fin.append ![d] (a + b) := by
    simp only [MT, Matrix.one_mulVec, wT]
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Fin.eq_zero i]; simp [Fin.append_left]
    · simp [Fin.append_right]
  rw [hvec] at h1
  have hEq (z : Fin (1 + n) → T.toPointedLocalField.carrier) :
      H.loc T.toPointedLocalField (Fin.append ![T.theta] b) z =
        repLocalE hc ϖ θ hθ.iVF S hS R T z := by
    rw [padRightKRCFamily_loc, repToKRCFamily_loc]
  rw [← hEq (Fin.append ![d] (a + b)), ← h2, h1, hEq (Fin.append ![d] a)]

end RatPolyE

/-! ### Maximal-ideal indicator `charIFn` over `𝕊_{E,ϖ}` -/

section ExampleFirstE

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (D : PrimitivePolynomial) (ϖ θ : M)
  (hU : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ D.P θ)
  (S : PaperBase M) (hS : S.base = rootBase hc ϖ θ)

private theorem paramFibreCode_addDummyParam_volL {m k : ℕ} (c : VFCode 0 0 (m + k))
    (L : PointedLocalField) (y : L.carrier) (a : Fin m → L.carrier) :
    (paramFibreCode c.addDummyParam).volL L (Fin.append ![y] a) Fin.elim0 =
      (fibreCode c).volL L a Fin.elim0 := by
  let sel : Fin m → Fin (1 + m) := Fin.natAdd 1
  have hvars :
      paramFibreVars 1 m k c.m ∘ liftParam0Vars (m + k) c.m =
        Sum.map (Sum.map sel id) id ∘ fibreVars m k c.m := by
    funext u
    rcases u with (j | j) | (j | j)
    · exact j.elim0
    · exact j.elim0
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
        simp [paramFibreVars, liftParam0Vars, fibreVars, sel]
    · rfl
  have heq : (paramFibreCode c.addDummyParam).volL L (Fin.append ![y] a) Fin.elim0 =
      (relabelParams (fibreCode c) (Sum.map sel id)).volL L (Fin.append ![y] a) Fin.elim0 := by
    unfold VFCode.volL
    congr 1; funext t
    have hdom : (paramFibreCode c.addDummyParam).fibreL L (Fin.append ![y] a) Fin.elim0 t =
        (relabelParams (fibreCode c) (Sum.map sel id)).fibreL L (Fin.append ![y] a) Fin.elim0 t := by
      ext u
      change Holds L.pt ((c.dom.relabel _).relabel _) _ ↔ Holds L.pt ((c.dom.relabel _).relabel _) _
      simp only [Holds, Formula.realize_relabel, Function.comp_assoc]
      exact (congrArg (Formula.Realize (M := Pointed L.K L.pt) c.dom)
        (congrArg ((paramFibreCode c.addDummyParam).assignL L
          (Fin.append ![y] a) Fin.elim0 u t ∘ ·) hvars)).to_iff
    rw [hdom]
    congr 1; funext u; congr 1
    unfold VFCode.formL
    apply Finset.sum_congr rfl; intro j _
    change (((c.form.pres j).relabel _).relabel _).valueL L _ =
      (((c.form.pres j).relabel _).relabel _).valueL L _
    simp only [SchwartzFamiliesAux.valueL_relabel', Function.comp_assoc]
    exact congrArg ((c.form.pres j).valueL L)
      (congrArg ((paramFibreCode c.addDummyParam).assignL L
        (Fin.append ![y] a) Fin.elim0 u t ∘ ·) hvars)
  rw [heq]
  apply relabelParams_vol
  funext u; rcases u with j | j
  · simp [sel, PointedLocalField.assign, mixedAssign, Fin.append_right]
  · exact j.elim0

omit [CharZero (VF M)] in
private theorem polyDiscObject_labels_E {T : Set M} {γ : Gamma M} (hγ : Bounded.GammaNamed T γ) :
    ∀ n : ℕ, (Bounded.polyDiscObject hc hγ n).labels = 0
  | 0 => rfl
  | n + 1 => by
    change (Bounded.polyDiscObject hc hγ n).labels + (Bounded.openDiscObject hc hγ).labels = 0
    rw [polyDiscObject_labels_E hγ n]; rfl

omit [CharZero (VF M)] in
private theorem polyDiscObject_form_E {T : Set M} {γ : Gamma M} (hγ : Bounded.GammaNamed T γ) :
    ∀ (n : ℕ) (p : (Bounded.polyDiscObject hc hγ n).carrier),
      gammaMapValue (Bounded.polyDiscObject hc hγ n).form p = 1
  | 0, _ => rfl
  | n + 1, ⟨⟨x, t⟩, hp⟩ => by
    refine (DiamondProduct.productForm_value hc (Bounded.polyDiscObject hc hγ n)
      (Bounded.openDiscObject hc hγ) x t hp).trans ?_
    rw [polyDiscObject_form_E hγ n, one_mul]
    rfl

include hU hS in
/-- First conjunct of Proposition 3.6's example over `𝕊_{E,ϖ}`: `𝟙_𝔪` (`charIFn` of the open disc
of radius `0`) specializes to `𝟙_{𝔪_T}` for `p_T > N` (with `N` independent of the choice of root
`ϑ_T` and character `ψ ∈ Ψ_T`). -/
theorem proposition_3_6_example_first_E (F : IRep (fourierSetting hc S) 1)
    (hF : (Submodule.Quotient.mk F : IFn (fourierSetting hc S) 1) =
      FourierSection3.Bdd.Paper.charIFn (fourierSetting hc S) 0 0
        (fun _ => (fourierSetting hc S).zero_mem_base)
        (fun _ => (fourierSetting hc S).zero_mem_base) (fun _ => 1) (fun _ => false) 0
        (fourierSetting hc S).zero_mem_base)
    (R : Bounded.Rep (M := M) (S.base : Set M) (1 + 1)) (hR : Quotient.mk _ R = F.1) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ ψ ∈ Psi T.toPointedLocalField.carrier, ∀ y : Fin 1 → T.toPointedLocalField.carrier,
        locCE hc ϖ θ hθ.iVF S hS R T ψ y =
          {x : Fin 1 → T.toPointedLocalField.carrier |
            x 0 ∈ maxIdeal T.toPointedLocalField.carrier}.indicator 1 y := by
  let Sf := fourierSetting hc S
  let cData := FourierSection3.Bdd.Paper.charData (n := 1) Sf 0 0 (fun _ => Sf.zero_mem_base)
    (fun _ => Sf.zero_mem_base) (fun _ => 1) (fun _ => false)
  have h1 : Bounded.GammaNamed (S.base : Set M) (1 : Gamma M) :=
    Bounded.gammaNamed_one hc (S.base : Set M)
  let X : DiamondCategory.VFObject (S.base : Set M) ((1 + 1) + 0) :=
    Bounded.polyDiscObject hc h1 (1 + 1)
  let R_M : Bounded.Rep (M := M) (S.base : Set M) (1 + 1) := ⟨[⟨0, X⟩], []⟩
  have hR_M_val (a : Fin (1 + 1) → VF M) :
      R_M.value hc (ModelValueGroup M) a =
        if ∀ i, (1 : Gamma M).val < vfValue (a i) then 1 else 0 := by
    have hv : R_M.value hc (ModelValueGroup M) a =
        Bounded.valueAt hc (ModelValueGroup M) (n := 1 + 1) (k := 0) X a := by
      simp [R_M, Bounded.Rep.value]
    rw [hv]
    by_cases ha : ∀ i, (1 : Gamma M).val < vfValue (a i)
    · rw [ite_eq_left_iff.mpr fun h => (h ha).elim]
      show Bounded.toKRC hc (ModelValueGroup M) _
        (Bounded.cls hc (Bounded.fibreObject (n := 1 + 1) (k := 0) X a)) = 1
      have hpt : Bounded.fibreObject (n := 1 + 1) (k := 0) X a =
          Bounded.pointObject hc (Bounded.adjoinPt (S.base : Set M) a) := by
        refine Bounded.obj_ext (polyDiscObject_labels_E hc h1 (1 + 1)) ?_ ?_
        · rintro ⟨x, t⟩
          show (Fin.append a x, t) ∈ X.carrier.carrier ↔ True
          rw [Bounded.mem_polyDiscObject]
          refine ⟨fun _ => trivial, fun _ i => ?_⟩
          have heq : Fin.append a x i = a (Fin.cast (Nat.add_zero (1 + 1)) i) := by
            change Fin.append a x (Fin.castAdd 0 (Fin.cast (Nat.add_zero (1 + 1)) i)) = _
            rw [Fin.append_left]
          rw [heq]; exact ha _
        · rintro ⟨x, t⟩ _ _
          exact polyDiscObject_form_E hc h1 (1 + 1) _
      rw [hpt]
      have hcls1 : (Bounded.cls hc (Bounded.pointObject hc (Bounded.adjoinPt (S.base : Set M) a)) :
          KD hc (Bounded.adjoinPt (S.base : Set M) a)) = 1 :=
        DiamondRing.ringClass_one _ _ _
      rw [hcls1, map_one]
    · rw [ite_eq_right_iff.mpr fun h => (ha h).elim]
      show Bounded.toKRC hc (ModelValueGroup M) _
        (Bounded.cls hc (Bounded.fibreObject (n := 1 + 1) (k := 0) X a)) = 0
      rw [Bounded.cls_of_empty hc (ModelValueGroup M) _ ?_, map_zero]
      refine Set.eq_empty_iff_forall_notMem.mpr fun ⟨x, t⟩ hp => ha fun i => ?_
      have h := (Bounded.mem_polyDiscObject hc h1 (1 + 1) (Fin.append (m := 1 + 1) (n := 0) a x) t).mp
        hp (Fin.castAdd 0 i)
      rwa [Fin.append_left] at h
  have hmk_M : (Quotient.mk _ R_M : Sf.Fun (1 + 1)) = charNGNm Sf 1 cData 0 Sf.zero_mem_base := by
    refine Setting.Fun.ext fun p => ?_
    obtain ⟨d, x, rfl⟩ := exists_append p
    change R_M.value hc (ModelValueGroup M) (Fin.append d x) =
      Setting.Fun.value Sf (charNGNm Sf 1 cData 0 Sf.zero_mem_base) (Fin.append d x)
    rw [hR_M_val (Fin.append d x), charN_valueGNm]
    have hiff : (∀ i : Fin (1 + 1), (1 : Gamma M).val < vfValue (Fin.append d x i)) ↔
        charCondGNm cData 0 d x := by
      simp only [charCondGNm, cData, FourierSection3.Bdd.Paper.charData, Pi.zero_apply,
        zero_mul, Finset.sum_const_zero, sub_zero, Fin.forall_fin_one]
      have hrad : inD false (x 0) (FourierSection3.Bdd.Paper.radiusPt (1 : Sf.Gam).val) ↔
          (1 : Gamma M).val < vfValue (x 0) := by
        show Valued.v (x 0) < Valued.v (FourierSection3.Bdd.Paper.radiusPt (1 : Sf.Gam).val) ↔ _
        rw [← vlt_iff, FourierSection3.Bdd.Paper.radiusPt_spec]
        rfl
      rw [hrad]
      constructor
      · intro h
        exact ⟨by have h0 := h (Fin.castAdd 1 0); rw [Fin.append_left] at h0; exact h0,
          by have h1' := h (Fin.natAdd 1 0); rw [Fin.append_right] at h1'; exact h1'⟩
      · rintro ⟨hd, hx⟩ i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · rw [Subsingleton.elim j 0, Fin.append_left]; exact hd
        · rw [Subsingleton.elim j 0, Fin.append_right]; exact hx
    simp only [hiff]
  let F_M : IRep Sf 1 := ⟨charNGNm Sf 1 cData 0 Sf.zero_mem_base,
    firstInv_charNGNm cData 0 Sf.zero_mem_base⟩
  obtain ⟨N₁, hN₁⟩ := locCE_eq_of_mk_eq hc D ϖ θ hU hθ S hS F F_M R R_M hR hmk_M hF
  let c0 : VFCode 0 0 ((1 + 1) + 0) := SchwartzAux.zeroDegCode (SchwartzAux.openPolyFormula (1 + 1) 0)
  have hc0_qf : c0.addDummyParam.IsQF :=
    VFCode.addDummyParam_isQF (SchwartzAux.zeroDegCode_isQF (SchwartzAux.openPolyFormula_isQF (1 + 1) 0))
  have hc0_real : c0.addDummyParam.RealizesIn hc S.toGammaGroundContext.base ϖ
      (Sum.elim ![θ] Fin.elim0) (Corollary727.forgetMVF S.toGammaGroundContext hc X) :=
    VFCode.addDummyParam_realizesIn hc S.toGammaGroundContext.base ϖ θ
      (SchwartzAux.zeroDegCode_realizes_plain hc ϖ S (SchwartzAux.openPolyFormula (1 + 1) 0) X
        (polyDiscObject_labels_E hc h1 (1 + 1)) (polyDiscObject_form_E hc h1 (1 + 1)) (fun x t => by
          rw [Bounded.mem_polyDiscObject, SchwartzAux.holds_openPolyFormula_model ϖ hU 0]
          simp only [zpow_zero]
          exact ⟨fun h i => h (Fin.castAdd 0 i), fun h i => by
            have hi : i = Fin.castAdd 0 (Fin.cast (Nat.add_zero (1 + 1)) i) := rfl
            rw [hi]; exact h _⟩))
  let cX := codeOfE hc ϖ θ hθ.iVF S hS X
  have hcX := codeOfE_spec hc ϖ θ hθ.iVF S hS X
  obtain ⟨N₂, hN₂⟩ := fibre_volL_code_indep_E hc D ϖ θ hU hθ S hS X cX c0.addDummyParam
    hcX.1 hc0_qf hcX.2 hc0_real
  refine ⟨max N₁ N₂, fun T hT ψ hψ y => ?_⟩
  rw [hN₁ T ((le_max_left _ _).trans_lt hT) ψ hψ y]
  unfold locCE
  have hrepM (z : Fin (1 + 1) → T.toPointedLocalField.carrier) :
      repLocalE hc ϖ θ hθ.iVF S hS R_M T z =
        if ∀ i, (((0 : ℤ) * eL T.toPointedLocalField : ℤ) : WithTop ℤ) <
            ord T.toPointedLocalField.carrier (z i) then 1 else 0 := by
    have hr : repLocalE hc ϖ θ hθ.iVF S hS R_M T z =
        qInvSqrt T.toPointedLocalField.carrier ^ 0 *
          ((paramFibreCode cX).volL T.toPointedLocalField (Fin.append ![T.theta] z) Fin.elim0).toReal := by
      simp [R_M, repLocalE, homLocalE, cX, X]
    rw [hr, pow_zero, one_mul, hN₂ T ((le_max_right _ _).trans_lt hT) z,
      paramFibreCode_addDummyParam_volL c0 T.toPointedLocalField T.theta z,
      SchwartzAux.fibre_zeroDegCode_volL, SchwartzAux.holdsAt_openPolyFormula_local]
    split_ifs <;> simp
  have hterm (q : T.toPointedLocalField.carrier ⧸ mmSub T.toPointedLocalField.carrier) :
      (repLocalE hc ϖ θ hθ.iVF S hS R_M T (Fin.append ![Quotient.out q] y) : ℂ) * ψ (Quotient.out q) =
        if q = 0 then {x : Fin 1 → T.toPointedLocalField.carrier |
          x 0 ∈ maxIdeal T.toPointedLocalField.carrier}.indicator 1 y else 0 := by
    rw [hrepM]
    have hcond : (∀ i : Fin (1 + 1), (((0 : ℤ) * eL T.toPointedLocalField : ℤ) : WithTop ℤ) <
          ord T.toPointedLocalField.carrier (Fin.append ![Quotient.out q] y i)) ↔
        q = 0 ∧ y 0 ∈ maxIdeal T.toPointedLocalField.carrier := by
      simp only [zero_mul, SpecializingHK.PaperII.Section5.lt_ord_iff_add_one_le_ord, zero_add]
      change (∀ i : Fin (1 + 1), Fin.append ![Quotient.out q] y i ∈
        SpecializingHK.PaperII.Section5.fracIdeal T.toPointedLocalField.carrier 1) ↔ _
      simp only [SpecializingHK.PaperII.Section5.fracIdeal_one T.toPointedLocalField.carrier]
      constructor
      · intro h
        refine ⟨(SchwartzAux.quotient_out_eq_zero_iff T.toPointedLocalField.carrier q).mp ?_, ?_⟩
        · simpa only [Fin.append_left, Matrix.cons_val_zero] using h (Fin.castAdd 1 0)
        · simpa only [Fin.append_right] using h (Fin.natAdd 1 0)
      · rintro ⟨hq0, hy0⟩ i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · rw [Subsingleton.elim j 0, Fin.append_left, Matrix.cons_val_zero]
          exact (SchwartzAux.quotient_out_eq_zero_iff T.toPointedLocalField.carrier q).mpr hq0
        · rw [Subsingleton.elim j 0, Fin.append_right]
          exact hy0
    by_cases hq : q = 0
    · subst hq
      by_cases hy : y 0 ∈ maxIdeal T.toPointedLocalField.carrier
      · have htrue : ∀ i : Fin (1 + 1), (((0 : ℤ) * eL T.toPointedLocalField : ℤ) : WithTop ℤ) <
            ord T.toPointedLocalField.carrier
              (Fin.append ![Quotient.out (0 : T.toPointedLocalField.carrier ⧸
                mmSub T.toPointedLocalField.carrier)] y i) :=
          hcond.mpr ⟨rfl, hy⟩
        rw [ite_eq_left_iff.mpr fun h => (h htrue).elim, ite_eq_left_iff.mpr fun h => (h rfl).elim,
          Set.indicator_of_mem (show y ∈ {x : Fin 1 → T.toPointedLocalField.carrier |
            x 0 ∈ maxIdeal T.toPointedLocalField.carrier} from hy),
          Pi.one_apply, hψ.1 _ (SchwartzAux.quotient_out_zero_mem_maxIdeal T.toPointedLocalField.carrier)]
        simp
      · have hfalse : ¬ ∀ i : Fin (1 + 1), (((0 : ℤ) * eL T.toPointedLocalField : ℤ) : WithTop ℤ) <
            ord T.toPointedLocalField.carrier
              (Fin.append ![Quotient.out (0 : T.toPointedLocalField.carrier ⧸
                mmSub T.toPointedLocalField.carrier)] y i) :=
          fun h => hy (hcond.mp h).2
        rw [ite_eq_right_iff.mpr fun h => (hfalse h).elim, ite_eq_left_iff.mpr fun h => (h rfl).elim,
          Set.indicator_of_notMem (show y ∉ {x : Fin 1 → T.toPointedLocalField.carrier |
            x 0 ∈ maxIdeal T.toPointedLocalField.carrier} from hy)]
        simp
    · have hfalse : ¬ ∀ i : Fin (1 + 1), (((0 : ℤ) * eL T.toPointedLocalField : ℤ) : WithTop ℤ) <
          ord T.toPointedLocalField.carrier (Fin.append ![Quotient.out q] y i) :=
        fun h => hq (hcond.mp h).1
      rw [ite_eq_right_iff.mpr fun h => (hfalse h).elim, ite_eq_right_iff.mpr fun h => (hq h).elim]
      simp
  simp_rw [hterm]
  rw [finsum_eq_single _ (0 : T.toPointedLocalField.carrier ⧸ mmSub T.toPointedLocalField.carrier)
    (fun q hq => ite_eq_right_iff.mpr fun h => (hq h).elim),
    ite_eq_left_iff.mpr fun h => (h rfl).elim]

end ExampleFirstE

end SpecializingHK.PaperIII.Section6
