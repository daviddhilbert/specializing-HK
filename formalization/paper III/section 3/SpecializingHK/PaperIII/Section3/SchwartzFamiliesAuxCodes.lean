import SpecializingHK.PaperIII.Section3.Uniform
import SpecializingHK.PaperIII.Section3.UltraAuxIntegral
import SpecializingHK.PaperIII.Section3.UltraAuxB
import SpecializingHK.PaperIII.Section3.UltraAuxCode
import SpecializingHK.PaperIII.Section3.SchwartzAuxLocal
import SpecializingHK.PaperIII.Section3.SchwartzAuxRep

/-!
# Auxiliary code, transport, and transfer lemmas for Proposition 3.6 in families

General infrastructure shared by `proposition_3_6_2_families` and `proposition_3_6_3_families`:
* `familyCoeff`, `KCCFamily.loc_eq_spPsi`, `mem_fracIdeal_ordZ_iff`, `integrable_slice_of_mmInv`;
* base-inclusion lemmas for `(fourierSetting hc S).extendVF c` and `ext0`;
* `signedRep` compatibility with `Bounded.Rep.push`, `Bounded.Rep.mulObj`, and `bcRep`;
* quantifier-free codes with VF parameters for transport substitutions (`substTransportCode`),
  external products (`paramExtProdCode`), and multiplication by `𝒪` (`paramMulObjCode`), with
  both ambient realization and exact local fibre-volume formulas;
* `bridge_fixed_base_codes'`, `familyVolFinite_eventually`, `familySupportRadius_eventually`,
  `kccFamilySupportRadius_eventually`, and `familyMMInv_eventually`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal Pointwise
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.Section9
open DiamondIntegral.Section2 (VF vfValue finiteValue Gamma)
open DiamondIntegral.Section3 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondProduct
open DiamondIntegral.Section7
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd

namespace SpecializingHK.PaperIII.Section3.SchwartzFamiliesAux

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5
open SpecializingHK.PaperII.Section5 (Psi fracIdeal dot)
open SpecializingHK.PaperII.Section5.CertificateCodes
open SpecializingHK.PaperIII.Section3.SchwartzAux

/-! ### Local coefficients and local-field measure helpers -/

section LocalHelpers

/-- The real coefficient `∑_i ε_i q_L^{-k_i/2} vol_L(X_{i,z,(d,x)})` of a `KCCFamily`. -/
def familyCoeff {p n : ℕ} (H : KCCFamily p n) (L : PointedLocalField)
    (z : Fin p → L.carrier) (d : L.carrier) (x : Fin n → L.carrier) : ℝ :=
  ∑ i, (H.ε i : ℝ) * qInvSqrt L.carrier ^ (H.k i) *
    ((paramFibreCode (H.code i)).volL L (Fin.append z (Fin.append ![d] x)) Fin.elim0).toReal

theorem loc_eq_spPsi {p n : ℕ} (H : KCCFamily p n) (L : PointedLocalField)
    (ψ : AddChar L.carrier ℂ) (z : Fin p → L.carrier) (x : Fin n → L.carrier) :
    H.loc L ψ z x = spPsi (fun d => familyCoeff H L z d x) ψ := rfl

theorem qInvSqrt_mul_qL (L : PointedLocalField) :
    qInvSqrt L.carrier * (L.q : ℝ) = (qInvSqrt L.carrier)⁻¹ := by
  have hqpos : (0 : ℝ) < ((q L.carrier : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.zero_lt_one.trans (one_lt_q L.carrier))
  unfold qInvSqrt PointedLocalField.q
  rw [show ((q L.carrier : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * ((q L.carrier : ℕ) : ℝ) =
      ((q L.carrier : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * ((q L.carrier : ℕ) : ℝ) ^ (1 : ℝ) by
        rw [Real.rpow_one],
    ← Real.rpow_add hqpos, ← Real.rpow_neg hqpos.le]
  congr 1; norm_num

theorem codeO_volL (L : PointedLocalField) :
    codeO.volL L Fin.elim0 Fin.elim0 = (L.q : ℝ≥0∞) := by
  have h := codeOM_volL L
  rw [volL_prod codeO codeM codeO_isQF codeM_isQF, codeM_volL, mul_one] at h
  exact h

theorem mem_fracIdeal_ordZ_iff {K : Type} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {u : K} (hu : u ≠ 0) (d : K) :
    d ∈ fracIdeal K (ordZ K u) ↔ vL K d ≤ vL K u := by
  change ((ordZ K u : ℤ) : WithTop ℤ) ≤ ord K d ↔ vL K d ≤ vL K u
  by_cases hd : d = 0
  · subst hd
    simp [ord_zero, zero_le]
  · rw [ord_of_ne_zero hd, WithTop.coe_le_coe, vL_le_iff hd hu]

theorem spPsi_eq_of_sub_invariant {K : Type} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {f g : K → ℝ}
    (hf : (Function.support fun x : K ⧸ mmSub K => f (Quotient.out x)).Finite)
    (hg : (Function.support fun x : K ⧸ mmSub K => g (Quotient.out x)).Finite)
    (hinv : ∀ x t, t ∈ integers K → f (x + t) - g (x + t) = f x - g x)
    {ψ : AddChar K ℂ} (hψ : ψ ∈ Psi K) :
    spPsi f ψ = spPsi g ψ := by
  have hneg : (Function.support fun x : K ⧸ mmSub K => (-g (Quotient.out x))).Finite := by
    convert hg using 1
    ext x; simp
  have hsub : (Function.support fun x : K ⧸ mmSub K => f (Quotient.out x) - g (Quotient.out x)).Finite := by
    refine (hf.union hg).subset fun x hx => ?_
    by_contra hnot
    have h1 : f (Quotient.out x) = 0 := by
      by_contra h; exact hnot (Or.inl h)
    have h2 : g (Quotient.out x) = 0 := by
      by_contra h; exact hnot (Or.inr h)
    exact hx (by simp [h1, h2])
  have h0 : spPsi (fun x => f x - g x) ψ = 0 :=
    spPsi_eq_zero_of_invariant hsub hinv hψ
  have hadd : spPsi (fun x => f x + -g x) ψ = spPsi f ψ + spPsi (fun x => -g x) ψ :=
    spPsi_add_of_finite hf hneg hψ.1
  have hneg_eq : spPsi (fun x => -g x) ψ = -spPsi g ψ := by
    unfold spPsi
    have hfin : (Function.support fun x : K ⧸ mmSub K => (g (Quotient.out x) : ℂ) * ψ (Quotient.out x)).Finite :=
      hg.subset fun x hx h0 => hx (by simp [h0])
    have hfin' : (Function.support fun x : K ⧸ mmSub K => -((g (Quotient.out x) : ℂ) * ψ (Quotient.out x))).Finite := by
      convert hfin using 1
      ext x; simp
    have hsum : (∑ᶠ x : K ⧸ mmSub K, (-((g (Quotient.out x) : ℂ) * ψ (Quotient.out x)))) +
        (∑ᶠ x : K ⧸ mmSub K, ((g (Quotient.out x) : ℂ) * ψ (Quotient.out x))) = 0 := by
      rw [← finsum_add_distrib hfin' hfin]
      simp [finsum_zero]
    have hlhs : (∑ᶠ x : K ⧸ mmSub K, ((-g (Quotient.out x) : ℝ) : ℂ) * ψ (Quotient.out x)) =
        ∑ᶠ x : K ⧸ mmSub K, (-((g (Quotient.out x) : ℂ) * ψ (Quotient.out x))) := by
      exact finsum_congr fun x => by simp
    rw [hlhs]
    exact eq_neg_of_add_eq_zero_left hsum
  simp only [sub_eq_add_neg] at h0
  rw [hadd, hneg_eq] at h0
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using h0)

private def appendEquiv1 {K : Type} [MeasurableSpace K] (n : ℕ) :
    ((Fin 1 → K) × (Fin n → K)) ≃ᵐ (Fin (1 + n) → K) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 1 ⊕ Fin n => K)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (1 + n) => K) finSumFinEquiv)

private theorem appendEquiv1_apply {K : Type} [MeasurableSpace K] (n : ℕ)
    (z : (Fin 1 → K) × (Fin n → K)) :
    appendEquiv1 n z = Fin.append z.1 z.2 := by
  funext i
  obtain ⟨j, rfl⟩ := (finSumFinEquiv : Fin 1 ⊕ Fin n ≃ Fin (1 + n)).surjective i
  change MeasurableEquiv.piCongrLeft (fun _ : Fin (1 + n) => K) finSumFinEquiv
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 1 ⊕ Fin n => K)).symm z)
    (finSumFinEquiv j) = Fin.append z.1 z.2 (finSumFinEquiv j)
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  cases j with
  | inl i => exact (Fin.append_left z.1 z.2 i).symm
  | inr i => exact (Fin.append_right z.1 z.2 i).symm

/-- If a function on `K^{1+n}` is `dx`-integrable and `𝔪_K`-invariant in its first coordinate,
then every slice at a fixed first coordinate `u₀` is `dx`-integrable on `K^n`. -/
theorem integrable_slice_of_mmInv {K : Type} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
    {n : ℕ} {f : (Fin (1 + n) → K) → ℝ}
    (hf : Integrable f (dxMeasure K (1 + n)))
    (hinv : ∀ (u e : K) (x : Fin n → K), e ∈ maxIdeal K →
      f (Fin.append ![u + e] x) = f (Fin.append ![u] x))
    (u₀ : K) :
    Integrable (fun x : Fin n → K => f (Fin.append ![u₀] x)) (dxMeasure K n) := by
  let c : ℝ≥0∞ := ENNReal.ofReal (qInvSqrt K ^ (1 + n))
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos (qInvSqrt_pos' K) (1 + n))).ne'
  have hctop : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hf_haar : Integrable f (haarPi K (1 + n)) := by
    have hsmul : Integrable f (c⁻¹ • dxMeasure K (1 + n)) :=
      hf.smul_measure (ENNReal.inv_ne_top.mpr hc0)
    have heq : c⁻¹ • dxMeasure K (1 + n) = haarPi K (1 + n) := by
      change c⁻¹ • (c • haarPi K (1 + n)) = haarPi K (1 + n)
      rw [smul_smul, ENNReal.inv_mul_cancel hc0 hctop, one_smul]
    rwa [heq] at hsmul
  have hmp : MeasurePreserving (appendEquiv1 (K := K) n)
      ((haarPi K 1).prod (haarPi K n)) (haarPi K (1 + n)) :=
    (measurePreserving_piCongrLeft (fun _ : Fin (1 + n) => haar K)
      (finSumFinEquiv : Fin 1 ⊕ Fin n ≃ Fin (1 + n))).comp
      (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin 1 ⊕ Fin n => haar K))
  have hf_prod : Integrable (f ∘ appendEquiv1 n) ((haarPi K 1).prod (haarPi K n)) :=
    (hmp.integrable_comp_emb (appendEquiv1 n).measurableEmbedding).mpr hf_haar
  have hae : ∀ᵐ u ∂(haarPi K 1), Integrable (fun x : Fin n → K => f (Fin.append u x)) (haarPi K n) := by
    filter_upwards [hf_prod.prod_right_ae] with u hu
    simpa only [Function.comp_def, appendEquiv1_apply] using hu
  let E : Set (Fin 1 → K) := {u | u 0 - u₀ ∈ maxIdeal K}
  have hE_pos : haarPi K 1 E ≠ 0 := by
    have hset : E = SpecializingHK.PaperII.Section5.cube K (fun _ => u₀) 0 := by
      ext u
      simp only [E, SpecializingHK.PaperII.Section5.cube, Set.mem_ofPred_eq, Fin.forall_fin_one,
        SpecializingHK.PaperII.Section5.lt_ord_iff_add_one_le_ord, zero_add,
        ← SpecializingHK.PaperII.Section5.fracIdeal_one K, fracIdeal]
    rw [hset, (SpecializingHK.PaperII.Section5.cubeFacts K (fun _ => u₀) 0).2]
    simp
  have hex : ∃ u₁ ∈ E, Integrable (fun x : Fin n → K => f (Fin.append u₁ x)) (haarPi K n) := by
    by_contra hnot
    push Not at hnot
    have hsub : E ⊆ {u | ¬ Integrable (fun x : Fin n → K => f (Fin.append u x)) (haarPi K n)} := hnot
    have h0 : haarPi K 1 E = 0 :=
      measure_mono_null hsub (ae_iff.mp hae)
    exact hE_pos h0
  obtain ⟨u₁, hu₁E, hu₁int⟩ := hex
  have hfun : (fun x : Fin n → K => f (Fin.append u₁ x)) =
      fun x => f (Fin.append ![u₀] x) := by
    funext x
    have hu₁_eq : u₁ = ![u₀ + (u₁ 0 - u₀)] := by
      funext j
      rw [Subsingleton.elim j 0]
      simp [add_sub_cancel]
    rw [hu₁_eq]
    exact hinv u₀ (u₁ 0 - u₀) x hu₁E
  rw [hfun] at hu₁int
  exact hu₁int.smul_measure ENNReal.ofReal_ne_top

end LocalHelpers

/-! ### Settings, base inclusions, and `signedRep` helpers -/

section SettingHelpers

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

local notation "G" => ModelValueGroup M

theorem extendVF_fourierSetting_le (hc : CanonicalStructure.IsCanonical (M := M))
    (S : PaperBase M) {V : Setting M} (hSV : (S.base : Set M) ⊆ V.C.base)
    {p : ℕ} (c : Fin p → VF M) (hcV : ∀ j, (c j).val ∈ (V.C.base : Set M)) :
    (((fourierSetting hc S).extendVF c).C.base : Set M) ⊆ V.C.base := by
  rw [extendVF_base_eq]
  have h := (closureBase_mono (M := M)
    (B := ⟨(fourierSetting hc S).base.real ∪ Set.range (fun j => (c j).val),
      (fourierSetting hc S).base.gamma ∪ ∅⟩)
    (C := V.base) ?_ ?_).1
  · rwa [V.closureBase_base] at h
  · rintro x (hx | ⟨j, rfl⟩)
    · exact hSV hx
    · exact hcV j
  · rintro γ (hγ | hγ)
    · have h2 := (closureBase_mono (M := M) (B := ⟨vfPointsOf S, ∅⟩) (C := V.base)
        (fun x hx => hSV hx.1) (Set.empty_subset _)).2 hγ
      rwa [V.closureBase_base] at h2
    · exact hγ.elim

theorem ext0_extendVF_le (hc : CanonicalStructure.IsCanonical (M := M))
    (S : PaperBase M) {V : Setting M} (hSV : (S.base : Set M) ⊆ V.C.base)
    {m n : ℕ} (c : Fin m → VF M) (y : Fin n → VF M)
    (hcV : ∀ j, (c j).val ∈ (V.C.base : Set M)) (hyV : ∀ i, (y i).val ∈ (V.C.base : Set M)) :
    ((ext0 ((fourierSetting hc S).extendVF c) y).C.base : Set M) ⊆ V.C.base :=
  reduce_extendVF_le ((fourierSetting hc S).extendVF c) V y
    (extendVF_fourierSetting_le hc S hSV c hcV) hyV

/-- The closed unit disc `𝒪` as an object of `μVF^⋄[1]` over any setting `T`. -/
def closedUnitObjT (T : Setting M) : DiamondCategory.VFObject (T.C.base : Set M) 1 :=
  Bounded.closedDiscObject T.hc (Bounded.gammaNamed_one T.hc (T.C.base : Set M))

theorem codeO_realizesIn_any (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M)
    (S : PaperBase M) (T : Setting M) (C : GammaGroundContext M)
    (hC : (T.C.base : Set M) ⊆ (C.real : Set M)) :
    codeO.RealizesIn hc C.base ϖ noParams
      (Corollary727.forgetMVF C hc (Bounded.extObj hC (closedUnitObjT T))) := by
  have h := codeO_realizes hc S ϖ
  refine ⟨rfl, h.dom, fun _ => ⟨Fin.elim0, fun j => j.elim0, ?_⟩⟩
  exact (show (∏ j : Fin 0, Fin.elim0 j : Gamma M) = 1 from Finset.prod_of_isEmpty _).symm

theorem mk_mulObj_closedUnitObjT (T : Setting M) {N : ℕ}
    (R : Bounded.Rep (M := M) (T.C.base : Set M) N) :
    (Quotient.mk _ (Bounded.Rep.mulObj T.hc (closedUnitObjT T) R) : T.Fun N) =
      HSMul.hSMul (α := KR T) (β := T.Fun N) (qS T) (Quotient.mk _ R) := by
  refine Setting.Fun.ext fun a => ?_
  rw [smul_value]
  change (Bounded.Rep.mulObj T.hc (closedUnitObjT T) R).value T.hc G a =
    Bounded.baseChangeKRC T.hc G (Bounded.subset_adjoinPt (T.C.base : Set M) a) (qS T) *
      R.value T.hc G a
  rw [Bounded.Rep.value_mulObj, mul_comm]
  rfl

theorem push_signedRep {T : Set M} {N r : ℕ}
    (τ : Bounded.Transport (M := M) T N) (k : Fin r → ℕ) (ε : Fin r → ℤ)
    (X : (j : Fin r) → DiamondCategory.VFObject T (N + k j)) :
    Bounded.Rep.push τ (signedRep k ε X) = signedRep k ε (fun j => τ.push (k j) (X j)) := by
  unfold Bounded.Rep.push signedRep
  simp only [List.map_filterMap]
  congr 1
  · apply congrArg (fun f => (List.finRange r).filterMap f)
    funext j; split <;> rfl
  · apply congrArg (fun f => (List.finRange r).filterMap f)
    funext j; split <;> rfl

theorem mulObj_signedRep (hc : CanonicalStructure.IsCanonical (M := M)) {T : Set M} {N d r : ℕ}
    (U : DiamondCategory.VFObject T d) (k : Fin r → ℕ) (ε : Fin r → ℤ)
    (X : (j : Fin r) → DiamondCategory.VFObject T (N + k j)) :
    Bounded.Rep.mulObj hc U (signedRep k ε X) =
      signedRep (fun j => k j + d) ε (fun j => Bounded.mulObj hc (X j) U) := by
  unfold Bounded.Rep.mulObj signedRep
  simp only [List.map_filterMap]
  congr 1
  · apply congrArg (fun f => (List.finRange r).filterMap f)
    funext j; split <;> rfl
  · apply congrArg (fun f => (List.finRange r).filterMap f)
    funext j; split <;> rfl

theorem bcRep_signedRep' {T₁ T₂ : Set M} (h : T₁ ⊆ T₂) {N r : ℕ}
    (k : Fin r → ℕ) (ε : Fin r → ℤ)
    (X : (j : Fin r) → DiamondCategory.VFObject T₁ (N + k j)) :
    bcRep h (signedRep k ε X) = signedRep k ε (fun j => Bounded.extObj h (X j)) := by
  unfold bcRep signedRep
  simp only [List.map_filterMap]
  congr 1
  · apply congrArg (fun f => (List.finRange r).filterMap f)
    funext j; split <;> rfl
  · apply congrArg (fun f => (List.finRange r).filterMap f)
    funext j; split <;> rfl

theorem fn_push_comp (hc : CanonicalStructure.IsCanonical (M := M)) {T : Set M} {N : ℕ}
    (τ₂ τ₁ : Bounded.Transport (M := M) T N) (f : Bounded.Fn hc G T N) :
    Bounded.Fn.push hc G (τ₂.comp τ₁) f =
      Bounded.Fn.push hc G τ₂ (Bounded.Fn.push hc G τ₁ f) := by
  induction f using Quotient.inductionOn with | _ R => ?_
  refine congrArg (Quotient.mk _) ?_
  unfold Bounded.Rep.push Bounded.HomRep.push Bounded.Transport.comp
  simp [List.map_map, Function.comp_def]

theorem fn_push_id (hc : CanonicalStructure.IsCanonical (M := M)) {T : Set M} {N : ℕ}
    (f : Bounded.Fn hc G T N) :
    Bounded.Fn.push hc G Bounded.Transport.id f = f := by
  induction f using Quotient.inductionOn with | _ R => ?_
  refine congrArg (Quotient.mk _) ?_
  unfold Bounded.Rep.push Bounded.HomRep.push Bounded.Transport.id
  simp

theorem funBc_signedRep {T₁ T₂ : Setting M} (h : (T₁.C.base : Set M) ⊆ T₂.C.base) {N r : ℕ}
    (k : Fin r → ℕ) (ε : Fin r → ℤ)
    (X : (j : Fin r) → DiamondCategory.VFObject (T₁.C.base : Set M) (N + k j)) :
    funBc T₁ T₂ h (Quotient.mk _ (signedRep k ε X)) =
      Quotient.mk _ (signedRep k ε (fun j => Bounded.extObj h (X j))) := by
  change bcFn T₁.hc G h (Quotient.mk _ (signedRep k ε X)) = _
  exact congrArg (Quotient.mk _) (bcRep_signedRep' h k ε X)

end SettingHelpers

/-! ### Code realization and substitution/product/multiplication constructions -/

section CodeOps

theorem subst_isQF' {α β : Type} {φ : LRVpt.Formula α}
    (hφ : φ.IsQF) (f : α → LRVpt.Term β) : (φ.subst f).IsQF := by
  induction hφ with
  | falsum => exact BoundedFormula.isQF_bot
  | of_isAtomic h =>
    cases h
    · exact (BoundedFormula.IsAtomic.equal _ _).isQF
    · exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ h₁ h₂ => exact h₁.imp h₂

theorem holds_subst' {K α β : Type} [LRV.Structure K] (pt : K)
    (φ : LRVpt.Formula α) (f : α → LRVpt.Term β) (v : β → K) :
    Holds pt (φ.subst f) v ↔ Holds pt φ (fun i => (f i).realize (M := Pointed K pt) v) :=
  BoundedFormula.realize_subst

def extendSubst' {α β γ : Type} (f : α → LRVpt.Term β) :
    α ⊕ γ → LRVpt.Term (β ⊕ γ) :=
  Sum.elim (fun i => (f i).relabel Sum.inl) (Term.var ∘ Sum.inr)

theorem realize_extendSubst' {K α β γ : Type} [LRV.Structure K] (pt : K)
    (f : α → LRVpt.Term β) (a : β → K) (b : γ → K) :
    (fun i => (extendSubst' f i).realize (M := Pointed K pt) (Sum.elim a b)) =
      Sum.elim (fun i => (f i).realize (M := Pointed K pt) a) b := by
  funext i
  rcases i with i | i
  · simp [extendSubst', Term.realize_relabel]
  · rfl

theorem valueL_relabel' {I J : Type} (τ : PresCode I) (f : I → J)
    (L : PointedLocalField) (a : J → L.K) :
    (τ.relabel f).valueL L a = τ.valueL L (a ∘ f) := by
  have h : (τ.relabel f).HoldsL L a = τ.HoldsL L (a ∘ f) := by
    funext t
    apply propext
    unfold PresCode.HoldsL PresCode.relabel Holds
    rw [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id]
  rw [PresCode.valueL, PresCode.valueL, h]
  rfl

theorem relabelParams_realizesIn' {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M)
    (C : GammaGroundContext M)
    {p q p' q' k : ℕ} {c : VFCode p q k} (f : (Fin p ⊕ Fin q) → (Fin p' ⊕ Fin q'))
    {s : Fin p' ⊕ Fin q' → M}
    {W : GammaGroundMeasuredVFData hc C.base k}
    (h : c.RealizesIn hc C.base ϖ (s ∘ f) W) :
    (relabelParams c f).RealizesIn hc C.base ϖ s W := by
  refine ⟨h.arity, ?_, ?_⟩
  · intro x t
    simpa only [relabelParams, AffineAux.holds_relabel, Sum.elim_comp_map, Function.comp_id] using
      h.dom x t
  · intro w
    obtain ⟨γ, hγ, hw⟩ := h.form w
    refine ⟨γ, fun j => ?_, hw⟩
    obtain ⟨u, hu, hγj⟩ := hγ j
    refine ⟨u, fun z hz => ?_, hγj⟩
    simpa only [relabelParams, FormCode.relabel, PresCode.relabel, AffineAux.holds_relabel,
      Sum.elim_comp_map, Function.comp_id] using hu z hz

private theorem paramFibreVars_assign' {M : Type} [LRV.Structure M] {p n k l : ℕ}
    (a : Fin p → VF M) (b : Fin n → VF M) (x : Fin k → VF M) (y : Fin l → M) :
    Sum.elim (vfAssign (Fin.append a b)) (Sum.elim (fun i => (x i).val) y) ∘
        paramFibreVars p n k l =
      Sum.elim (vfAssign a) (Sum.elim (fun i => (Fin.append b x i).val) y) := by
  funext u
  rcases u with (i | i) | (i | j)
  · simp [paramFibreVars, vfAssign]
  · exact i.elim0
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp [paramFibreVars, vfAssign]
  · rfl

theorem paramFibreCode_realizesIn' {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M) {T : Set M}
    {p n k : ℕ} (a : Fin p → VF M) (b : Fin n → VF M)
    (X : DiamondCategory.VFObject T (n + k))
    (c : VFCode p 0 (n + k))
    (C : GammaGroundContext M)
    (hC : Bounded.adjoinPt T b ⊆ (C.real : Set M))
    (hcX : c.RealizesIn hc C.base ϖ (vfAssign a)
      (Corollary727.forgetMVF C hc (Bounded.extObj ((Bounded.subset_adjoinPt T b).trans hC) X))) :
    (paramFibreCode c).RealizesIn hc C.base ϖ (vfAssign (Fin.append a b))
      (Corollary727.forgetMVF C hc (Bounded.extObj hC (Bounded.fibreObject X b))) := by
  refine ⟨hcX.arity, ?_, ?_⟩
  · intro x t
    refine (hcX.dom (Fin.append b x) t).trans ?_
    refine (congrArg (Holds ϖ c.dom)
      (paramFibreVars_assign' a b x (fun j => (t j).val)).symm).to_iff.trans ?_
    exact (Formula.realize_relabel (M := Pointed M ϖ) (g := paramFibreVars p n k c.m) (φ := c.dom)).symm
  · intro w
    let wX : (Corollary727.forgetMVF C hc (Bounded.extObj ((Bounded.subset_adjoinPt T b).trans hC) X)).domain :=
      ⟨(Fin.append b w.val.1, w.val.2), w.property⟩
    obtain ⟨γ, hγ, hform⟩ := hcX.form wX
    refine ⟨γ, fun j => ?_, hform⟩
    obtain ⟨t, ht, hγj⟩ := hγ j
    refine ⟨t, fun t' ht' => ?_, hγj⟩
    have hass :
        Sum.elim
            (Sum.elim (vfAssign (Fin.append a b))
              (Sum.elim (fun i => (w.val.1 i).val)
                (fun j => (w.val.2 (Fin.cast hcX.arity.symm j)).val)))
            (fun _ : Fin 1 => t') ∘
          Sum.map (paramFibreVars p n k c.m) id =
        Sum.elim
          (Sum.elim (vfAssign a)
            (Sum.elim (fun i => (wX.val.1 i).val)
              (fun j => (wX.val.2 (Fin.cast hcX.arity.symm j)).val)))
          (fun _ : Fin 1 => t') := by
      funext u
      rcases u with u | u
      · exact congrFun (paramFibreVars_assign' a b w.val.1
          (fun j => (w.val.2 (Fin.cast hcX.arity.symm j)).val)) u
      · rfl
    exact (Formula.realize_relabel (M := Pointed M ϖ)
      (g := Sum.map (paramFibreVars p n k c.m) id) (φ := (c.form.pres j).graph)).trans
      ((congrArg (Holds ϖ (c.form.pres j).graph) hass).to_iff.trans (ht t' ht'))

/-! #### General transport substitution of codes -/

/-- Lift a substitution on `(Fin p, Fin N)` (mapping parameters into `Fin p'` and the first `N`
VF variables into `(Fin p', Fin N)`) to `(Fin p ⊕ Fin 0) ⊕ (Fin (N + k) ⊕ Fin l)`, keeping the
extra `k` VF coordinates and `l` RV coordinates fixed. -/
def liftTransportSubst {p p' N k l : ℕ}
    (σP : Fin p → LRVpt.Term (Fin p' ⊕ Fin 0))
    (σV : Fin N → LRVpt.Term ((Fin p' ⊕ Fin 0) ⊕ (Fin N ⊕ Fin 0))) :
    (Fin p ⊕ Fin 0) ⊕ (Fin (N + k) ⊕ Fin l) →
      LRVpt.Term ((Fin p' ⊕ Fin 0) ⊕ (Fin (N + k) ⊕ Fin l)) :=
  Sum.elim
    (Sum.elim (fun i => (σP i).relabel Sum.inl) Fin.elim0)
    (Sum.elim
      (Fin.addCases
        (fun i => (σV i).relabel (Sum.map id (Sum.map (Fin.castAdd k) Fin.elim0)))
        (fun j => Term.var (Sum.inr (Sum.inl (Fin.natAdd N j)))))
      (fun j => Term.var (Sum.inr (Sum.inr j))))

/-- Substitute `σP` and `σV` into a `VFCode p 0 (N + k)`, producing a `VFCode p' 0 (N + k)`. -/
def substTransportCode {p p' N k : ℕ} (c : VFCode p 0 (N + k))
    (σP : Fin p → LRVpt.Term (Fin p' ⊕ Fin 0))
    (σV : Fin N → LRVpt.Term ((Fin p' ⊕ Fin 0) ⊕ (Fin N ⊕ Fin 0))) :
    VFCode p' 0 (N + k) where
  m := c.m
  dom := c.dom.subst (liftTransportSubst σP σV)
  form := ⟨c.form.r, fun j =>
    ⟨(c.form.pres j).n, (c.form.pres j).pos,
      (c.form.pres j).graph.subst (extendSubst' (liftTransportSubst σP σV))⟩⟩

theorem substTransportCode_isQF {p p' N k : ℕ} {c : VFCode p 0 (N + k)} (hcq : c.IsQF)
    (σP : Fin p → LRVpt.Term (Fin p' ⊕ Fin 0))
    (σV : Fin N → LRVpt.Term ((Fin p' ⊕ Fin 0) ⊕ (Fin N ⊕ Fin 0))) :
    (substTransportCode c σP σV).IsQF :=
  ⟨subst_isQF' hcq.1 _, fun j => subst_isQF' (hcq.2 j) _⟩

private theorem realize_liftTransportSubst {K : Type} [LRV.Structure K] (pt : K)
    {p p' N k l : ℕ}
    (σP : Fin p → LRVpt.Term (Fin p' ⊕ Fin 0))
    (σV : Fin N → LRVpt.Term ((Fin p' ⊕ Fin 0) ⊕ (Fin N ⊕ Fin 0)))
    (a' : Fin p' → K) (a : Fin p → K) (y πy : Fin N → K) (z : Fin k → K) (t : Fin l → K)
    (hP : ∀ i, (σP i).realize (M := Pointed K pt) (Sum.elim a' Fin.elim0) = a i)
    (hV : ∀ i, (σV i).realize (M := Pointed K pt)
        (Sum.elim (Sum.elim a' Fin.elim0) (Sum.elim y Fin.elim0)) = πy i) :
    (fun u => (liftTransportSubst (k := k) (l := l) σP σV u).realize (M := Pointed K pt)
        (Sum.elim (Sum.elim a' Fin.elim0) (Sum.elim (Fin.append y z) t))) =
      Sum.elim (Sum.elim a Fin.elim0) (Sum.elim (Fin.append πy z) t) := by
  funext u
  rcases u with (i | i) | (i | j)
  · simp only [liftTransportSubst, Sum.elim_inl, Term.realize_relabel, Sum.elim_comp_inl]
    exact hP i
  · exact i.elim0
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [liftTransportSubst, Sum.elim_inr, Sum.elim_inl, Fin.addCases_left,
        Term.realize_relabel, Fin.append_left]
      have hcomp :
          Sum.elim (Sum.elim a' Fin.elim0) (Sum.elim (Fin.append y z) t) ∘
            Sum.map id (Sum.map (Fin.castAdd k) Fin.elim0) =
          Sum.elim (Sum.elim a' Fin.elim0) (Sum.elim y Fin.elim0) := by
        funext v
        rcases v with (v | v) | (v | v)
        · rfl
        · exact v.elim0
        · simp [Fin.append_left]
        · exact v.elim0
      rw [hcomp]
      exact hV i
    · simp [liftTransportSubst, Fin.append_right]
  · rfl

theorem substTransportCode_realizesIn {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M) {T : Set M}
    {p p' N k : ℕ} (c : VFCode p 0 (N + k))
    (σP : Fin p → LRVpt.Term (Fin p' ⊕ Fin 0))
    (σV : Fin N → LRVpt.Term ((Fin p' ⊕ Fin 0) ⊕ (Fin N ⊕ Fin 0)))
    (τ : Bounded.Transport (M := M) T N)
    (b' : Fin p' → VF M) (b : Fin p → VF M)
    (hP : ∀ i, (σP i).realize (M := Pointed M ϖ) (vfAssign b') = (b i).val)
    (hV : ∀ (y : Fin N → VF M) (i : Fin N),
      (σV i).realize (M := Pointed M ϖ)
        (Sum.elim (vfAssign b') (Sum.elim (fun j => (y j).val) Fin.elim0)) = (τ.pt y i).val)
    (X : DiamondCategory.VFObject T (N + k))
    (C : GammaGroundContext M) (hC : T ⊆ (C.real : Set M))
    (hcX : c.RealizesIn hc C.base ϖ (vfAssign b)
      (Corollary727.forgetMVF C hc (Bounded.extObj hC X))) :
    (substTransportCode c σP σV).RealizesIn hc C.base ϖ (vfAssign b')
      (Corollary727.forgetMVF C hc (Bounded.extObj hC (τ.push k X))) := by
  have hlab : (τ.push k X).labels = X.labels :=
    show (Bounded.extObj _ (Bounded.fibreObject (τ.push k X) (fun _ => 0))).labels =
        (Bounded.extObj _ (Bounded.fibreObject X (τ.pt (fun _ => 0)))).labels from
      congrArg DiamondCategory.VFObject.labels (τ.fibre k X (fun _ => 0))
  have harity : (Corollary727.forgetMVF C hc (Bounded.extObj hC (τ.push k X))).arity = c.m :=
    hlab.trans hcX.arity
  refine ⟨harity, ?_, ?_⟩
  · intro x t
    let y : Fin N → VF M := x ∘ Fin.castAdd k
    let z : Fin k → VF M := x ∘ Fin.natAdd N
    have hxz : Fin.append y z = x := Fin.append_castAdd_natAdd (f := x)
    have hmem : (x, fun j => t (Fin.cast harity j)) ∈ (τ.push k X).carrier.carrier ↔
        (Fin.append (τ.pt y) z, fun j => t (Fin.cast hcX.arity j)) ∈ X.carrier.carrier := by
      have hfib := Bounded.obj_eq_carrier (τ.fibre k X y) (z, fun j => t (Fin.cast harity j))
      change (Fin.append y z, fun j => t (Fin.cast harity j)) ∈ (τ.push k X).carrier.carrier ↔
        (Fin.append (τ.pt y) z, (fun j => t (Fin.cast harity j)) ∘
          Fin.cast (congrArg DiamondCategory.VFObject.labels (τ.fibre k X y)).symm) ∈ X.carrier.carrier at hfib
      have hcast : (fun j => t (Fin.cast harity j)) ∘
          Fin.cast (congrArg DiamondCategory.VFObject.labels (τ.fibre k X y)).symm =
          fun j => t (Fin.cast hcX.arity j) := by
        funext j; rfl
      simpa only [hxz, hcast] using hfib
    refine hmem.trans ((hcX.dom (Fin.append (τ.pt y) z) t).trans ?_)
    change Holds ϖ c.dom (Sum.elim (vfAssign b) (Sum.elim (fun i => (Fin.append (τ.pt y) z i).val) (fun j => (t j).val))) ↔
      Holds ϖ (c.dom.subst (liftTransportSubst σP σV))
        (Sum.elim (vfAssign b') (Sum.elim (fun i => (x i).val) (fun j => (t j).val)))
    rw [holds_subst']
    have hass := realize_liftTransportSubst ϖ σP σV
      (fun i => (b' i).val) (fun i => (b i).val)
      (fun i => (y i).val) (fun i => (τ.pt y i).val)
      (fun i => (z i).val) (fun i => (t i).val)
      hP (hV y)
    have hfun : (fun i => (Fin.append y z i).val) = Fin.append (fun i => (y i).val) (fun i => (z i).val) := by
      funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
    have hfun2 : (fun i => (Fin.append (τ.pt y) z i).val) =
        Fin.append (fun i => (τ.pt y i).val) (fun i => (z i).val) := by
      funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
    have hvf_b' : vfAssign b' = Sum.elim (fun i => (b' i).val) Fin.elim0 := rfl
    have hvf_b : vfAssign b = Sum.elim (fun i => (b i).val) Fin.elim0 := rfl
    have hlhs : (fun u => (liftTransportSubst σP σV u).realize (M := Pointed M ϖ)
        (Sum.elim (vfAssign b') (Sum.elim (fun i => (x i).val) (fun j => (t j).val)))) =
        Sum.elim (vfAssign b) (Sum.elim (fun i => (Fin.append (τ.pt y) z i).val) (fun j => (t j).val)) := by
      rw [← hxz, hfun, hvf_b', hass, ← hvf_b, ← hfun2]
    exact iff_of_eq (congrArg (Holds ϖ c.dom) hlhs.symm)
  · rintro ⟨⟨x, t⟩, hp⟩
    let y : Fin N → VF M := x ∘ Fin.castAdd k
    let z : Fin k → VF M := x ∘ Fin.natAdd N
    have hxz : Fin.append y z = x := Fin.append_castAdd_natAdd (f := x)
    have hfib_eq := τ.fibre k X y
    have hpy : (z, t) ∈ (Bounded.extObj (Bounded.subset_pairBase_left T y (τ.pt y))
        (Bounded.fibreObject (τ.push k X) y)).carrier.carrier := by
      change (Fin.append y z, t) ∈ (τ.push k X).carrier.carrier
      rw [hxz]; exact hp
    have hp' : (Fin.append (τ.pt y) z, t ∘ Fin.cast (congrArg DiamondCategory.VFObject.labels hfib_eq).symm) ∈
        X.carrier.carrier :=
      (Bounded.obj_eq_carrier hfib_eq (z, t)).mp hpy
    let wX : (Corollary727.forgetMVF C hc (Bounded.extObj hC X)).domain :=
      ⟨(Fin.append (τ.pt y) z, t ∘ Fin.cast (congrArg DiamondCategory.VFObject.labels hfib_eq).symm), hp'⟩
    obtain ⟨γ, hγ, hform⟩ := hcX.form wX
    refine ⟨γ, fun j => ?_, ?_⟩
    · obtain ⟨u, hu, hγj⟩ := hγ j
      refine ⟨u, fun t' ht' => ?_, hγj⟩
      simp only [substTransportCode, holds_subst', realize_extendSubst']
      have hass := realize_liftTransportSubst ϖ σP σV
        (fun i => (b' i).val) (fun i => (b i).val)
        (fun i => (y i).val) (fun i => (τ.pt y i).val)
        (fun i => (z i).val) (fun i => (t (Fin.cast harity.symm i)).val)
        hP (hV y)
      have hfun : (fun i => (Fin.append y z i).val) = Fin.append (fun i => (y i).val) (fun i => (z i).val) := by
        funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
      have hfun2 : (fun i => (Fin.append (τ.pt y) z i).val) =
          Fin.append (fun i => (τ.pt y i).val) (fun i => (z i).val) := by
        funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
      have hcast2 : (fun i : Fin c.m => (wX.val.2 (Fin.cast hcX.arity.symm i)).val) =
          fun i : Fin c.m => (t (Fin.cast harity.symm i)).val := by
        funext i; rfl
      have hvf_b' : vfAssign b' = Sum.elim (fun i => (b' i).val) Fin.elim0 := rfl
      have hvf_b : vfAssign b = Sum.elim (fun i => (b i).val) Fin.elim0 := rfl
      have hlhs : (fun v => (liftTransportSubst σP σV v).realize (M := Pointed M ϖ)
          (Sum.elim (vfAssign b') (Sum.elim (fun i => (x i).val) (fun i => (t (Fin.cast harity.symm i)).val)))) =
          Sum.elim (vfAssign b) (Sum.elim (fun i => (wX.val.1 i).val)
            (fun i => (wX.val.2 (Fin.cast hcX.arity.symm i)).val)) := by
        rw [← hxz, hfun, hvf_b', hass, ← hvf_b, ← hfun2, hcast2]
      rw [hlhs]
      exact hu t' ht'
    · have hfeq := Bounded.obj_eq_form hfib_eq (z, t) hpy hp'
      have hkey : ∀ (a a' : Fin (N + k) → VF M) (ha : (a, t) ∈ (τ.push k X).carrier.carrier)
          (ha' : (a', t) ∈ (τ.push k X).carrier.carrier), a = a' →
          gammaMapValue (τ.push k X).form ⟨(a, t), ha⟩ = gammaMapValue (τ.push k X).form ⟨(a', t), ha'⟩ := by
        rintro a _ ha ha' rfl; rfl
      have htr : gammaMapValue (τ.push k X).form ⟨(x, t), hp⟩ =
          gammaMapValue (τ.push k X).form ⟨(Fin.append y z, t), hpy⟩ :=
        hkey x (Fin.append y z) hp hpy hxz.symm
      exact htr.trans (hfeq.trans hform)

theorem paramFibreCode_substTransportCode_volL {p p' N k : ℕ} (c : VFCode p 0 (N + k))
    (σP : Fin p → LRVpt.Term (Fin p' ⊕ Fin 0))
    (σV : Fin N → LRVpt.Term ((Fin p' ⊕ Fin 0) ⊕ (Fin N ⊕ Fin 0)))
    (L : PointedLocalField)
    (b' : Fin p' → L.carrier) (b : Fin p → L.carrier)
    (y πy : Fin N → L.carrier)
    (hP : ∀ i, (σP i).realize (M := Pointed L.K L.pt) (L.assign b' Fin.elim0) = Sum.inl (b i))
    (hV : ∀ i, (σV i).realize (M := Pointed L.K L.pt)
        (Sum.elim (L.assign b' Fin.elim0) (L.assign y Fin.elim0)) = Sum.inl (πy i)) :
    (paramFibreCode (substTransportCode c σP σV)).volL L (Fin.append b' y) Fin.elim0 =
      (paramFibreCode c).volL L (Fin.append b πy) Fin.elim0 := by
  have hL_b' : L.assign b' Fin.elim0 = Sum.elim (Sum.inl ∘ b') Fin.elim0 := by
    funext u
    rcases u with j | j
    · rfl
    · exact j.elim0
  have hL_y : L.assign y Fin.elim0 = Sum.elim (Sum.inl ∘ y) Fin.elim0 := by
    funext u
    rcases u with j | j
    · rfl
    · exact j.elim0
  have hP' : ∀ i, (σP i).realize (M := Pointed L.K L.pt) (Sum.elim (Sum.inl ∘ b') Fin.elim0) =
      (Sum.inl ∘ b) i := fun i => hL_b' ▸ hP i
  have hV' : ∀ i, (σV i).realize (M := Pointed L.K L.pt)
      (Sum.elim (Sum.elim (Sum.inl ∘ b') Fin.elim0) (Sum.elim (Sum.inl ∘ y) Fin.elim0)) =
      (Sum.inl ∘ πy) i := fun i => hL_b' ▸ hL_y ▸ hV i
  have hass (z : Fin k → L.carrier) (t : Fin c.m → L.RV) :
      (fun u => (liftTransportSubst (k := k) (l := c.m) σP σV u).realize (M := Pointed L.K L.pt)
          ((paramFibreCode (substTransportCode c σP σV)).assignL L (Fin.append b' y) Fin.elim0 z t ∘
            paramFibreVars p' N k c.m)) =
        (paramFibreCode c).assignL L (Fin.append b πy) Fin.elim0 z t ∘
          paramFibreVars p N k c.m := by
    have h1 : (paramFibreCode (substTransportCode c σP σV)).assignL L (Fin.append b' y) Fin.elim0 z t ∘
        paramFibreVars p' N k c.m =
        Sum.elim (Sum.elim (Sum.inl ∘ b') Fin.elim0)
          (Sum.elim (Fin.append (Sum.inl ∘ y) (Sum.inl ∘ z)) (Sum.inr ∘ t)) := by
      funext u
      rcases u with (i | i) | (i | j)
      · simp [paramFibreVars, VFCode.assignL, PointedLocalField.assign, mixedAssign, Fin.append_left]
      · exact i.elim0
      · refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;>
          simp [paramFibreVars, VFCode.assignL, PointedLocalField.assign, mixedAssign,
            Fin.append_left, Fin.append_right]
      · rfl
    have h2 : (paramFibreCode c).assignL L (Fin.append b πy) Fin.elim0 z t ∘
        paramFibreVars p N k c.m =
        Sum.elim (Sum.elim (Sum.inl ∘ b) Fin.elim0)
          (Sum.elim (Fin.append (Sum.inl ∘ πy) (Sum.inl ∘ z)) (Sum.inr ∘ t)) := by
      funext u
      rcases u with (i | i) | (i | j)
      · simp [paramFibreVars, VFCode.assignL, PointedLocalField.assign, mixedAssign, Fin.append_left]
      · exact i.elim0
      · refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;>
          simp [paramFibreVars, VFCode.assignL, PointedLocalField.assign, mixedAssign,
            Fin.append_left, Fin.append_right]
      · rfl
    rw [h1, h2]
    exact realize_liftTransportSubst L.pt σP σV (Sum.inl ∘ b') (Sum.inl ∘ b)
      (Sum.inl ∘ y) (Sum.inl ∘ πy) (Sum.inl ∘ z) (Sum.inr ∘ t) hP' hV'
  unfold VFCode.volL
  congr 1; funext t
  have hdom : (paramFibreCode (substTransportCode c σP σV)).fibreL L (Fin.append b' y) Fin.elim0 t =
      (paramFibreCode c).fibreL L (Fin.append b πy) Fin.elim0 t := by
    ext z
    change Holds L.pt (Formula.relabel (paramFibreVars p' N k c.m)
        (c.dom.subst (liftTransportSubst σP σV))) _ ↔
      Holds L.pt (Formula.relabel (paramFibreVars p N k c.m) c.dom) _
    rw [AffineAux.holds_relabel, AffineAux.holds_relabel, holds_subst', hass]
  rw [hdom]
  congr 1; funext z; congr 1
  unfold VFCode.formL FormCode.valueL
  apply Finset.sum_congr rfl
  intro j _
  have hholds : (((paramFibreCode (substTransportCode c σP σV)).form.pres j).HoldsL L
      ((paramFibreCode (substTransportCode c σP σV)).assignL L (Fin.append b' y) Fin.elim0 z t)) =
      (((paramFibreCode c).form.pres j).HoldsL L
      ((paramFibreCode c).assignL L (Fin.append b πy) Fin.elim0 z t)) := by
    funext r
    apply propext
    unfold PresCode.HoldsL
    let j' : Fin c.form.r := j
    change Holds L.pt (Formula.relabel (Sum.map (paramFibreVars p' N k c.m) id)
        ((c.form.pres j').graph.subst (extendSubst' (liftTransportSubst σP σV)))) _ ↔
      Holds L.pt (Formula.relabel (Sum.map (paramFibreVars p N k c.m) id)
        (c.form.pres j').graph) _
    rw [AffineAux.holds_relabel, AffineAux.holds_relabel, Sum.elim_comp_map, Sum.elim_comp_map,
      holds_subst', realize_extendSubst']
    exact iff_of_eq (congrArg (Holds L.pt (c.form.pres j').graph) (by rw [hass]))
  rw [PresCode.valueL, PresCode.valueL, hholds]
  rfl

/-! #### Parameterized external product of codes -/

private def paramCodeVars {p i j r s : ℕ} (f : Fin i → Fin j) (g : Fin r → Fin s) :
    (Fin p ⊕ Fin 0) ⊕ (Fin i ⊕ Fin r) → (Fin p ⊕ Fin 0) ⊕ (Fin j ⊕ Fin s) :=
  Sum.map id (Sum.map f g)

private def paramExtProdLeft {p n₁ k₁ n₂ k₂ r s : ℕ} :
    (Fin p ⊕ Fin 0) ⊕ (Fin (n₁ + k₁) ⊕ Fin r) →
      (Fin p ⊕ Fin 0) ⊕ (Fin ((n₁ + n₂) + (k₁ + k₂)) ⊕ Fin (r + s)) :=
  paramCodeVars (shuffle n₁ k₁ n₂ k₂ ∘ Fin.castAdd (n₂ + k₂)) (Fin.castAdd s)

private def paramExtProdRight {p n₁ k₁ n₂ k₂ r s : ℕ} :
    (Fin p ⊕ Fin 0) ⊕ (Fin (n₂ + k₂) ⊕ Fin s) →
      (Fin p ⊕ Fin 0) ⊕ (Fin ((n₁ + n₂) + (k₁ + k₂)) ⊕ Fin (r + s)) :=
  paramCodeVars (shuffle n₁ k₁ n₂ k₂ ∘ Fin.natAdd (n₁ + k₁)) (Fin.natAdd r)

/-- External product of two parameterized codes `VFCode p 0 (n₁ + k₁)` and `VFCode p 0 (n₂ + k₂)`. -/
def paramExtProdCode {p n₁ k₁ n₂ k₂ : ℕ} (A : VFCode p 0 (n₁ + k₁)) (B : VFCode p 0 (n₂ + k₂)) :
    VFCode p 0 ((n₁ + n₂) + (k₁ + k₂)) where
  m := A.m + B.m
  dom := A.dom.relabel paramExtProdLeft ⊓ B.dom.relabel paramExtProdRight
  form := ⟨A.form.r + B.form.r, Fin.append
    (A.form.relabel paramExtProdLeft).pres (B.form.relabel paramExtProdRight).pres⟩

theorem paramExtProdCode_isQF {p n₁ k₁ n₂ k₂ : ℕ}
    {A : VFCode p 0 (n₁ + k₁)} {B : VFCode p 0 (n₂ + k₂)} (hA : A.IsQF) (hB : B.IsQF) :
    (paramExtProdCode A B).IsQF := by
  refine ⟨(hA.1.relabel (Sum.inl ∘ _)).inf (hB.1.relabel (Sum.inl ∘ _)), ?_⟩
  intro j
  change (Fin.append (fun i => (A.form.pres i).relabel paramExtProdLeft)
    (fun i => (B.form.pres i).relabel paramExtProdRight) j).IsQF
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left]; exact (hA.2 i).relabel (Sum.inl ∘ _)
  · rw [Fin.append_right]; exact (hB.2 i).relabel (Sum.inl ∘ _)

theorem paramExtProdCode_realizesIn {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M) {T : Set M}
    {p n₁ k₁ n₂ k₂ : ℕ} (c : Fin p → VF M)
    (X : DiamondCategory.VFObject T (n₁ + k₁))
    (Y : DiamondCategory.VFObject T (n₂ + k₂))
    (A : VFCode p 0 (n₁ + k₁)) (B : VFCode p 0 (n₂ + k₂))
    (C : GammaGroundContext M) (hC : T ⊆ (C.real : Set M))
    (hA : A.RealizesIn hc C.base ϖ (vfAssign c)
      (Corollary727.forgetMVF C hc (Bounded.extObj hC X)))
    (hB : B.RealizesIn hc C.base ϖ (vfAssign c)
      (Corollary727.forgetMVF C hc (Bounded.extObj hC Y))) :
    (paramExtProdCode A B).RealizesIn hc C.base ϖ (vfAssign c)
      (Corollary727.forgetMVF C hc (Bounded.extObj hC (prodObj hc X Y))) := by
  rcases A with ⟨r, A, ω⟩
  rcases B with ⟨s, B, η⟩
  have hr : X.labels = r := hA.arity
  have hs : Y.labels = s := hB.arity
  subst r
  subst s
  refine ⟨rfl, ?_, ?_⟩
  · intro x t
    change (x ∘ shuffle n₁ k₁ n₂ k₂, t) ∈ (mixedProductDomain X.carrier Y.carrier).carrier ↔
      Holds ϖ (A.relabel paramExtProdLeft ⊓ B.relabel paramExtProdRight)
        (Sum.elim (vfAssign c) (Sum.elim (fun i => (x i).val) (fun i => (t i).val)))
    rw [mem_mixedProductDomain]
    simp only [Holds, Formula.realize_inf, Formula.realize_relabel, paramExtProdLeft,
      paramExtProdRight, paramCodeVars, Sum.elim_comp_map, Function.comp_id]
    exact and_congr
      (hA.dom ((x ∘ shuffle n₁ k₁ n₂ k₂) ∘ Fin.castAdd (n₂ + k₂)) (t ∘ Fin.castAdd Y.labels))
      (hB.dom ((x ∘ shuffle n₁ k₁ n₂ k₂) ∘ Fin.natAdd (n₁ + k₁)) (t ∘ Fin.natAdd X.labels))
  · rintro ⟨⟨x, t⟩, hp⟩
    have hp' : (x ∘ shuffle n₁ k₁ n₂ k₂, t) ∈
        (mixedProductDomain X.carrier Y.carrier).carrier := hp
    obtain ⟨hx, hy⟩ := (mem_mixedProductDomain _ _ _).mp hp'
    obtain ⟨γ, hγ, hω⟩ := hA.form ⟨((x ∘ shuffle n₁ k₁ n₂ k₂) ∘ Fin.castAdd (n₂ + k₂),
      t ∘ Fin.castAdd Y.labels), hx⟩
    obtain ⟨δ, hδ, hη⟩ := hB.form ⟨((x ∘ shuffle n₁ k₁ n₂ k₂) ∘ Fin.natAdd (n₁ + k₁),
      t ∘ Fin.natAdd X.labels), hy⟩
    refine ⟨Fin.append γ δ, ?_, ?_⟩
    · intro j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · obtain ⟨u, hu, hv⟩ := hγ i
        refine ⟨u, fun u' hu' => ?_, ?_⟩
        · simp only [paramExtProdCode, Fin.append_left, FormCode.relabel, PresCode.relabel,
            Holds, Formula.realize_relabel, paramExtProdLeft, paramCodeVars, Sum.elim_comp_map,
            Function.comp_id, Fin.cast_eq_self]
          exact hu u' hu'
        · simpa only [paramExtProdCode, Fin.append_left, FormCode.relabel, PresCode.relabel] using hv
      · obtain ⟨u, hu, hv⟩ := hδ i
        refine ⟨u, fun u' hu' => ?_, ?_⟩
        · simp only [paramExtProdCode, Fin.append_right, FormCode.relabel, PresCode.relabel,
            Holds, Formula.realize_relabel, paramExtProdRight, paramCodeVars, Sum.elim_comp_map,
            Function.comp_id, Fin.cast_eq_self]
          exact hu u' hu'
        · simpa only [paramExtProdCode, Fin.append_right, FormCode.relabel, PresCode.relabel] using hv
    · change gammaMapValue (prodObj hc X Y).form ⟨(x, t), hp⟩ = ∏ j, Fin.append γ δ j
      refine (DiamondProduct.productForm_value hc X Y (x ∘ shuffle n₁ k₁ n₂ k₂) t hp').trans ?_
      simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right]
      exact congrArg₂ (· * ·) hω hη

private def padLeftIdx (p n₁ n₂ : ℕ) : Fin (p + n₁) → Fin (p + (n₁ + n₂)) :=
  Fin.addCases (Fin.castAdd (n₁ + n₂)) (fun i => Fin.natAdd p (Fin.castAdd n₂ i))

private def padRightIdx (p n₁ n₂ : ℕ) : Fin (p + n₂) → Fin (p + (n₁ + n₂)) :=
  Fin.addCases (Fin.castAdd (n₁ + n₂)) (fun i => Fin.natAdd p (Fin.natAdd n₁ i))

private theorem paramFibreVars_extProdLeft {p n₁ k₁ n₂ k₂ r s : ℕ} :
    paramFibreVars p (n₁ + n₂) (k₁ + k₂) (r + s) ∘ paramExtProdLeft =
      Sum.map id (Sum.map (Fin.castAdd k₂) (Fin.castAdd s)) ∘
        Sum.map (Sum.map (padLeftIdx p n₁ n₂) id) id ∘ paramFibreVars p n₁ k₁ r := by
  funext i
  rcases i with (j | j) | (j | j)
  · simp [paramFibreVars, paramExtProdLeft, paramCodeVars, padLeftIdx, Function.comp_def]
  · exact j.elim0
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
      simp [paramFibreVars, paramExtProdLeft, paramCodeVars, padLeftIdx, shuffle, Function.comp_def]
  · rfl

private theorem paramFibreVars_extProdRight {p n₁ k₁ n₂ k₂ r s : ℕ} :
    paramFibreVars p (n₁ + n₂) (k₁ + k₂) (r + s) ∘ paramExtProdRight =
      Sum.map id (Sum.map (Fin.natAdd k₁) (Fin.natAdd r)) ∘
        Sum.map (Sum.map (padRightIdx p n₁ n₂) id) id ∘ paramFibreVars p n₂ k₂ s := by
  funext i
  rcases i with (j | j) | (j | j)
  · simp [paramFibreVars, paramExtProdRight, paramCodeVars, padRightIdx, Function.comp_def]
  · exact j.elim0
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
      simp [paramFibreVars, paramExtProdRight, paramCodeVars, padRightIdx, shuffle, Function.comp_def]
  · rfl

theorem paramFibreCode_paramExtProdCode_volL {p n₁ k₁ n₂ k₂ : ℕ}
    (A : VFCode p 0 (n₁ + k₁)) (B : VFCode p 0 (n₂ + k₂))
    (hA : A.IsQF) (hB : B.IsQF)
    (L : PointedLocalField) (c : Fin p → L.carrier)
    (a : Fin n₁ → L.carrier) (b : Fin n₂ → L.carrier) :
    (paramFibreCode (paramExtProdCode A B)).volL L (Fin.append c (Fin.append a b)) Fin.elim0 =
      (paramFibreCode A).volL L (Fin.append c a) Fin.elim0 *
        (paramFibreCode B).volL L (Fin.append c b) Fin.elim0 := by
  let AL := relabelParams (paramFibreCode A) (Sum.map (padLeftIdx p n₁ n₂) id)
  let BR := relabelParams (paramFibreCode B) (Sum.map (padRightIdx p n₁ n₂) id)
  have hprod : (paramFibreCode (paramExtProdCode A B)).volL L (Fin.append c (Fin.append a b)) Fin.elim0 =
      (AL.prod BR).volL L (Fin.append c (Fin.append a b)) Fin.elim0 := by
    unfold VFCode.volL
    congr 1; funext t
    have hdom : (paramFibreCode (paramExtProdCode A B)).fibreL L (Fin.append c (Fin.append a b)) Fin.elim0 t =
        (AL.prod BR).fibreL L (Fin.append c (Fin.append a b)) Fin.elim0 t := by
      ext x
      let z := (paramFibreCode (paramExtProdCode A B)).assignL L (Fin.append c (Fin.append a b)) Fin.elim0 x t
      change Holds L.pt ((A.dom.relabel paramExtProdLeft ⊓ B.dom.relabel paramExtProdRight).relabel
        (paramFibreVars p (n₁ + n₂) (k₁ + k₂) (A.m + B.m))) z ↔
        Holds L.pt (((A.dom.relabel (paramFibreVars p n₁ k₁ A.m)).relabel
          (Sum.map (Sum.map (padLeftIdx p n₁ n₂) id) id)).relabel
            (Sum.map id (Sum.map (Fin.castAdd k₂) (Fin.castAdd B.m))) ⊓
          ((B.dom.relabel (paramFibreVars p n₂ k₂ B.m)).relabel
            (Sum.map (Sum.map (padRightIdx p n₁ n₂) id) id)).relabel
              (Sum.map id (Sum.map (Fin.natAdd k₁) (Fin.natAdd A.m)))) z
      simp only [Holds, Formula.realize_relabel, Formula.realize_inf,
        Function.comp_assoc, paramFibreVars_extProdLeft, paramFibreVars_extProdRight]
    rw [hdom]
    congr 1; funext x; congr 1
    unfold VFCode.formL
    let z := (paramFibreCode (paramExtProdCode A B)).assignL L (Fin.append c (Fin.append a b)) Fin.elim0 x t
    show (∑ j : Fin (A.form.r + B.form.r),
        ((Fin.append (fun i => (A.form.pres i).relabel paramExtProdLeft)
          (fun i => (B.form.pres i).relabel paramExtProdRight) j).relabel
          (paramFibreVars p (n₁ + n₂) (k₁ + k₂) (A.m + B.m))).valueL L z) =
      (∑ j : Fin (A.form.r + B.form.r),
        (Fin.append
          (fun i => (((A.form.pres i).relabel (paramFibreVars p n₁ k₁ A.m)).relabel
            (Sum.map (Sum.map (padLeftIdx p n₁ n₂) id) id)).relabel
              (Sum.map id (Sum.map (Fin.castAdd k₂) (Fin.castAdd B.m))))
          (fun i => (((B.form.pres i).relabel (paramFibreVars p n₂ k₂ B.m)).relabel
            (Sum.map (Sum.map (padRightIdx p n₁ n₂) id) id)).relabel
              (Sum.map id (Sum.map (Fin.natAdd k₁) (Fin.natAdd A.m)))) j).valueL L z)
    apply Finset.sum_congr rfl
    intro j _
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left, Fin.append_left]
      simp only [valueL_relabel', Function.comp_assoc, paramFibreVars_extProdLeft]
    · rw [Fin.append_right, Fin.append_right]
      simp only [valueL_relabel', Function.comp_assoc, paramFibreVars_extProdRight]
  rw [hprod, volL_prod AL BR (relabelParams_qf (paramFibreCode_isQF A hA) _)
    (relabelParams_qf (paramFibreCode_isQF B hB) _)]
  have hAL : AL.volL L (Fin.append c (Fin.append a b)) Fin.elim0 =
      (paramFibreCode A).volL L (Fin.append c a) Fin.elim0 := by
    apply relabelParams_vol
    funext u
    rcases u with i | i
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
        simp [padLeftIdx, PointedLocalField.assign, mixedAssign, Fin.append_left, Fin.append_right]
    · exact i.elim0
  have hBR : BR.volL L (Fin.append c (Fin.append a b)) Fin.elim0 =
      (paramFibreCode B).volL L (Fin.append c b) Fin.elim0 := by
    apply relabelParams_vol
    funext u
    rcases u with i | i
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
        simp [padRightIdx, PointedLocalField.assign, mixedAssign, Fin.append_left, Fin.append_right]
    · exact i.elim0
  rw [hAL, hBR]

/-! #### Parameterized multiplication by a parameter-free object `B` (in particular `codeO`) -/

private def paramMulObjLeft {p N k d r s : ℕ} :
    (Fin p ⊕ Fin 0) ⊕ (Fin (N + k) ⊕ Fin r) →
      (Fin p ⊕ Fin 0) ⊕ (Fin (N + (k + d)) ⊕ Fin (r + s)) :=
  paramCodeVars (finCongr (Nat.add_assoc N k d) ∘ Fin.castAdd d) (Fin.castAdd s)

private def paramMulObjRight {p N k d r s : ℕ} :
    (Fin 0 ⊕ Fin 0) ⊕ (Fin d ⊕ Fin s) →
      (Fin p ⊕ Fin 0) ⊕ (Fin (N + (k + d)) ⊕ Fin (r + s)) :=
  Sum.map (Sum.map Fin.elim0 id) (Sum.map (finCongr (Nat.add_assoc N k d) ∘ Fin.natAdd (N + k)) (Fin.natAdd r))

/-- Multiply a parameterized code `VFCode p 0 (N + k)` by a parameter-free code `VFCode 0 0 d`. -/
def paramMulObjCode {p N k d : ℕ} (A : VFCode p 0 (N + k)) (B : VFCode 0 0 d) :
    VFCode p 0 (N + (k + d)) where
  m := A.m + B.m
  dom := A.dom.relabel paramMulObjLeft ⊓ B.dom.relabel paramMulObjRight
  form := ⟨A.form.r + B.form.r, Fin.append
    (A.form.relabel paramMulObjLeft).pres (B.form.relabel paramMulObjRight).pres⟩

theorem paramMulObjCode_isQF {p N k d : ℕ} {A : VFCode p 0 (N + k)} {B : VFCode 0 0 d}
    (hA : A.IsQF) (hB : B.IsQF) : (paramMulObjCode A B).IsQF := by
  refine ⟨(hA.1.relabel (Sum.inl ∘ _)).inf (hB.1.relabel (Sum.inl ∘ _)), ?_⟩
  intro j
  change (Fin.append (fun i => (A.form.pres i).relabel paramMulObjLeft)
    (fun i => (B.form.pres i).relabel paramMulObjRight) j).IsQF
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left]; exact (hA.2 i).relabel (Sum.inl ∘ _)
  · rw [Fin.append_right]; exact (hB.2 i).relabel (Sum.inl ∘ _)

theorem paramMulObjCode_realizesIn {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M) {T : Set M}
    {p N k d : ℕ} (c : Fin p → VF M)
    (X : DiamondCategory.VFObject T (N + k))
    (U : DiamondCategory.VFObject T d)
    (A : VFCode p 0 (N + k)) (B : VFCode 0 0 d)
    (C : GammaGroundContext M) (hC : T ⊆ (C.real : Set M))
    (hA : A.RealizesIn hc C.base ϖ (vfAssign c)
      (Corollary727.forgetMVF C hc (Bounded.extObj hC X)))
    (hB : B.RealizesIn hc C.base ϖ noParams
      (Corollary727.forgetMVF C hc (Bounded.extObj hC U))) :
    (paramMulObjCode A B).RealizesIn hc C.base ϖ (vfAssign c)
      (Corollary727.forgetMVF C hc (Bounded.extObj hC (Bounded.mulObj hc X U))) := by
  rcases A with ⟨r, A, ω⟩
  rcases B with ⟨s, B, η⟩
  have hr : X.labels = r := hA.arity
  have hs : U.labels = s := hB.arity
  subst r
  subst s
  have hno : vfAssign c ∘ Sum.map Fin.elim0 id = noParams := by
    funext j; rcases j with j | j <;> exact j.elim0
  refine ⟨rfl, ?_, ?_⟩
  · intro x t
    change (x ∘ finCongr (Nat.add_assoc N k d), t) ∈
        (mixedProductDomain X.carrier U.carrier).carrier ↔
      Holds ϖ (A.relabel paramMulObjLeft ⊓ B.relabel paramMulObjRight)
        (Sum.elim (vfAssign c) (Sum.elim (fun i => (x i).val) (fun i => (t i).val)))
    rw [mem_mixedProductDomain]
    simp only [Holds, Formula.realize_inf, Formula.realize_relabel, paramMulObjLeft,
      paramMulObjRight, paramCodeVars, Sum.elim_comp_map, Function.comp_id, hno]
    exact and_congr
      (hA.dom ((x ∘ finCongr (Nat.add_assoc N k d)) ∘ Fin.castAdd d) (t ∘ Fin.castAdd U.labels))
      (hB.dom ((x ∘ finCongr (Nat.add_assoc N k d)) ∘ Fin.natAdd (N + k)) (t ∘ Fin.natAdd X.labels))
  · rintro ⟨⟨x, t⟩, hp⟩
    have hp' : (x ∘ finCongr (Nat.add_assoc N k d), t) ∈
        (mixedProductDomain X.carrier U.carrier).carrier := hp
    obtain ⟨hx, hu⟩ := (mem_mixedProductDomain _ _ _).mp hp'
    obtain ⟨γ, hγ, hω⟩ := hA.form ⟨((x ∘ finCongr (Nat.add_assoc N k d)) ∘ Fin.castAdd d,
      t ∘ Fin.castAdd U.labels), hx⟩
    obtain ⟨δ, hδ, hη⟩ := hB.form ⟨((x ∘ finCongr (Nat.add_assoc N k d)) ∘ Fin.natAdd (N + k),
      t ∘ Fin.natAdd X.labels), hu⟩
    refine ⟨Fin.append γ δ, ?_, ?_⟩
    · intro j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · obtain ⟨u, hu', hv⟩ := hγ i
        refine ⟨u, fun u' hu'' => ?_, ?_⟩
        · simp only [paramMulObjCode, Fin.append_left, FormCode.relabel, PresCode.relabel,
            Holds, Formula.realize_relabel, paramMulObjLeft, paramCodeVars, Sum.elim_comp_map,
            Function.comp_id, Fin.cast_eq_self]
          exact hu' u' hu''
        · simpa only [paramMulObjCode, Fin.append_left, FormCode.relabel, PresCode.relabel] using hv
      · obtain ⟨u, hu', hv⟩ := hδ i
        refine ⟨u, fun u' hu'' => ?_, ?_⟩
        · simp only [paramMulObjCode, Fin.append_right, FormCode.relabel, PresCode.relabel,
            Holds, Formula.realize_relabel, paramMulObjRight, Sum.elim_comp_map,
            Function.comp_id, hno, Fin.cast_eq_self]
          exact hu' u' hu''
        · simpa only [paramMulObjCode, Fin.append_right, FormCode.relabel, PresCode.relabel] using hv
    · change gammaMapValue (Bounded.mulObj hc X U).form ⟨(x, t), hp⟩ = ∏ j, Fin.append γ δ j
      refine (DiamondProduct.productForm_value hc X U (x ∘ finCongr (Nat.add_assoc N k d)) t hp').trans ?_
      simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right]
      exact congrArg₂ (· * ·) hω hη

private theorem paramFibreVars_mulObjLeft {p N k d r s : ℕ} :
    paramFibreVars p N (k + d) (r + s) ∘ paramMulObjLeft =
      Sum.map id (Sum.map (Fin.castAdd d) (Fin.castAdd s)) ∘ paramFibreVars p N k r := by
  funext i
  rcases i with (j | j) | (j | j)
  · simp [paramFibreVars, paramMulObjLeft, paramCodeVars, Function.comp_def]
  · exact j.elim0
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [paramFibreVars, paramMulObjLeft, paramCodeVars, Function.comp_def,
        Sum.map_inr, Sum.map_inl, Sum.elim_inr, Sum.elim_inl, finCongr_apply]
      have hfin : Fin.cast (Nat.add_assoc N k d) (Fin.castAdd d (Fin.castAdd k i)) =
          Fin.castAdd (k + d) i := by ext; simp
      rw [hfin]; simp [Fin.addCases_left]
    · simp only [paramFibreVars, paramMulObjLeft, paramCodeVars, Function.comp_def,
        Sum.map_inr, Sum.map_inl, Sum.elim_inr, Sum.elim_inl, finCongr_apply]
      have hfin : Fin.cast (Nat.add_assoc N k d) (Fin.castAdd d (Fin.natAdd N i)) =
          Fin.natAdd N (Fin.castAdd d i) := by ext; simp
      rw [hfin]; simp [Fin.addCases_right]
  · rfl

private theorem paramFibreVars_mulObjRight {p N k d r s : ℕ} :
    paramFibreVars p N (k + d) (r + s) ∘ paramMulObjRight =
      Sum.map id (Sum.map (Fin.natAdd k) (Fin.natAdd r)) ∘
        Sum.map (Sum.map Fin.elim0 id) id := by
  funext i
  rcases i with (j | j) | (j | j)
  · exact j.elim0
  · exact j.elim0
  · simp only [paramFibreVars, paramMulObjRight, Function.comp_def,
      Sum.map_inr, Sum.map_inl, Sum.elim_inr, Sum.elim_inl, finCongr_apply]
    have hfin : Fin.cast (Nat.add_assoc N k d) (Fin.natAdd (N + k) j) =
        Fin.natAdd N (Fin.natAdd k j) := by ext; simp [Nat.add_assoc]
    rw [hfin]; simp [Fin.addCases_right]
  · rfl

theorem paramFibreCode_paramMulObjCode_volL {p N k d : ℕ}
    (A : VFCode p 0 (N + k)) (B : VFCode 0 0 d) (hA : A.IsQF) (hB : B.IsQF)
    (L : PointedLocalField) (c : Fin p → L.carrier) (a : Fin N → L.carrier) :
    (paramFibreCode (paramMulObjCode A B)).volL L (Fin.append c a) Fin.elim0 =
      (paramFibreCode A).volL L (Fin.append c a) Fin.elim0 * B.volL L Fin.elim0 Fin.elim0 := by
  let Bconst : VFCode (p + N) 0 d := relabelParams B (Sum.map Fin.elim0 id)
  have hprod : (paramFibreCode (paramMulObjCode A B)).volL L (Fin.append c a) Fin.elim0 =
      ((paramFibreCode A).prod Bconst).volL L (Fin.append c a) Fin.elim0 := by
    unfold VFCode.volL
    congr 1; funext t
    have hdom : (paramFibreCode (paramMulObjCode A B)).fibreL L (Fin.append c a) Fin.elim0 t =
        ((paramFibreCode A).prod Bconst).fibreL L (Fin.append c a) Fin.elim0 t := by
      ext x
      let z := (paramFibreCode (paramMulObjCode A B)).assignL L (Fin.append c a) Fin.elim0 x t
      change Holds L.pt ((A.dom.relabel paramMulObjLeft ⊓ B.dom.relabel paramMulObjRight).relabel
        (paramFibreVars p N (k + d) (A.m + B.m))) z ↔
        Holds L.pt (((A.dom.relabel (paramFibreVars p N k A.m)).relabel
          (Sum.map id (Sum.map (Fin.castAdd d) (Fin.castAdd B.m)))) ⊓
          ((B.dom.relabel (Sum.map (Sum.map Fin.elim0 id) id)).relabel
            (Sum.map id (Sum.map (Fin.natAdd k) (Fin.natAdd A.m))))) z
      simp only [Holds, Formula.realize_relabel, Formula.realize_inf,
        Function.comp_assoc, paramFibreVars_mulObjLeft, paramFibreVars_mulObjRight]
    rw [hdom]
    congr 1; funext x; congr 1
    unfold VFCode.formL
    let z := (paramFibreCode (paramMulObjCode A B)).assignL L (Fin.append c a) Fin.elim0 x t
    show (∑ j : Fin (A.form.r + B.form.r),
        ((Fin.append (fun i => (A.form.pres i).relabel paramMulObjLeft)
          (fun i => (B.form.pres i).relabel paramMulObjRight) j).relabel
          (paramFibreVars p N (k + d) (A.m + B.m))).valueL L z) =
      (∑ j : Fin (A.form.r + B.form.r),
        (Fin.append
          (fun i => ((A.form.pres i).relabel (paramFibreVars p N k A.m)).relabel
            (Sum.map id (Sum.map (Fin.castAdd d) (Fin.castAdd B.m))))
          (fun i => ((B.form.pres i).relabel (Sum.map (Sum.map Fin.elim0 id) id)).relabel
            (Sum.map id (Sum.map (Fin.natAdd k) (Fin.natAdd A.m)))) j).valueL L z)
    apply Finset.sum_congr rfl
    intro j _
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left, Fin.append_left]
      simp only [valueL_relabel', Function.comp_assoc, paramFibreVars_mulObjLeft]
    · rw [Fin.append_right, Fin.append_right]
      simp only [valueL_relabel', Function.comp_assoc, paramFibreVars_mulObjRight]
  rw [hprod, volL_prod (paramFibreCode A) Bconst (paramFibreCode_isQF A hA) (relabelParams_qf hB _)]
  congr 1
  apply relabelParams_vol
  funext u
  rcases u with i | i <;> exact i.elim0

end CodeOps

/-! ### Bridge, finiteness, support-radius, and `𝔪_L`-invariance transfer for families -/

section FamilyTransfer

open private isHenselian_range_of_hen00 holds_qf_embedding map_iRV map_iRv map_iLe
  from SpecializingHK.PaperIII.Section3.Bridge
open private isSorted_assign from SpecializingHK.PaperI.Section4.Compactness
open private holds_and holds_not holds_le ptValue_rv ptValue_var ptValue_vfSub ptValue_rvOne
  from SpecializingHK.PaperI.Section4.Transfer
open ACVFQE.Models.ConcreteValued (rvMap_eq rvOne_eq le_inr vfNeg_eq vfAdd_eq value_one)

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)

include hU hS in
/-- Bridge lemma for code families over parameter-dependent bases `T b ⊆ V.base`. -/
theorem bridge_fixed_base_codes' {p r : ℕ} (β : LRVpt.Formula (Fin p ⊕ Fin 0)) (hβ : β.IsQF)
    (k : Fin r → ℕ) (ε : Fin r → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (A : (i : Fin r) → VFCode p 0 (k i)) (hA : ∀ i, (A i).IsQF)
    (T : (Fin p → VF M) → Set M)
    (hT : ∀ (V : PaperBase M) (b : Fin p → VF M), S.base ≤ V.base →
      (∀ j, (b j).val ∈ V.base) → T b ⊆ (V.base : Set M))
    (D : (b : Fin p → VF M) → Holds ϖ β (vfAssign b) →
      (i : Fin r) → DiamondCategory.VFObject (T b) (k i))
    (hD : ∀ b : Fin p → VF M, (hb : Holds ϖ β (vfAssign b)) → ∀ (i : Fin r)
      (C : GammaGroundContext M) (hC : T b ⊆ (C.real : Set M)),
      (A i).RealizesIn hc C.base ϖ (vfAssign b) (Corollary727.forgetMVF C hc (Bounded.extObj hC (D b hb i))))
    (hrel : ∀ b : Fin p → VF M, (hb : Holds ϖ β (vfAssign b)) →
      ∑ i, (ε i : KRC hc (T b)) *
        Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc (D b hb i)) = 0) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ b : Fin p → L.carrier,
      L.HoldsAt β b Fin.elim0 → BridgeIdentity k ε A L b Fin.elim0 := by
  obtain ⟨N, hN⟩ := certified_eventually (BridgeIdentity k ε A) β
    (fun K _ ϖK hK _ s hs hβs => by
      obtain ⟨K₀, _, ϖ₀, eK, s₀, hcnt, hK₀, _, heKs, heKform⟩ :=
        exists_countable_elementary ϖK hK s
      have : Countable K₀ := hcnt
      have hβ₀ : Holds ϖ₀ β s₀ := (heKform β s₀).mpr (heKs.symm ▸ hβs)
      have hs₀ : IsSorted s₀ := by
        refine ⟨fun i => ?_, fun j => j.elim0⟩
        have h1 : Holds ϖ₀ (PtTerm.isVF (Term.var ())) (fun _ : Unit => s₀ (Sum.inl i)) ↔
            iVF (s₀ (Sum.inl i)) :=
          Formula.realize_rel₁ (L := LRVpt) (M := Pointed K₀ ϖ₀)
            (R := Sum.inl Rel.memVF) (t := Term.var ()) (v := fun _ : Unit => s₀ (Sum.inl i))
        have h2 : Holds ϖK (PtTerm.isVF (Term.var ())) (eK ∘ fun _ : Unit => s₀ (Sum.inl i)) ↔
            iVF (eK (s₀ (Sum.inl i))) :=
          Formula.realize_rel₁ (L := LRVpt) (M := Pointed K ϖK)
            (R := Sum.inl Rel.memVF) (t := Term.var ())
            (v := eK ∘ fun _ : Unit => s₀ (Sum.inl i))
        have hi : iVF (eK (s₀ (Sum.inl i))) := by
          simpa only [← heKs, Function.comp_apply] using hs.1 i
        exact h1.mp ((heKform (PtTerm.isVF (Term.var ())) _).mpr (h2.mpr hi))
      obtain ⟨f, hfϖ⟩ := exists_embedding_ambient ϖ hU S.uncountable S.saturated ϖ₀ hK₀
      let N₀ : LRV.Substructure M := f.toHom.range
      have hhensN₀ : SpecializingHK.PaperI.Section3.IsHenselian N₀ :=
        isHenselian_range_of_hen00 ((modelsTheory_HEN0_iff ϖ₀).mp hK₀).1 f
      have hsmallN₀ : Cardinal.mk N₀ < S.κ := by
        have hcard : Cardinal.mk N₀ = Cardinal.mk K₀ :=
          Cardinal.mk_congr f.equivRange.toEquiv.symm
        rw [hcard]
        exact (Cardinal.mk_le_aleph0_iff.mpr hcnt).trans_lt S.uncountable
      let S₀ : PaperBase M :=
        SpecializingHK.PaperI.Section3.PaperBase.ofHenselian hc S.model00 S.κ S.uncountable
          S.saturated S.homogeneous N₀ hsmallN₀ hhensN₀
      let R₀ : HenRealization :=
        { M := M, hc := hc, S := S₀, hens := hhensN₀, ϖ := ϖ, mem := ⟨ϖ₀, hfϖ⟩
          point := ((modelsTheory_ACVFpt_iff ϖ).mp hU).2.2, charZero := inferInstance
          G := ModelValueGroup M, hv := modelValued_compatible }
      let e₀ : K₀ ≃[LRV] R₀.base := f.equivRange
      have he₀ϖ : e₀ ϖ₀ = R₀.basePt :=
        Subtype.ext ((Embedding.equivRange_apply f ϖ₀).trans hfϖ)
      let sN₀ : Fin p ⊕ Fin 0 → R₀.base := e₀ ∘ s₀
      have hsN₀ : IsSorted sN₀ :=
        ⟨fun i => (map_iVF e₀.toEmbedding _).mpr (hs₀.1 i), fun j => j.elim0⟩
      let b : Fin p → VF M := fun j => ⟨f (s₀ (Sum.inl j)), (map_iVF f _).mpr (hs₀.1 j)⟩
      have hvf : Subtype.val ∘ sN₀ = vfAssign b := by
        funext u
        rcases u with j | j
        · rfl
        · exact j.elim0
      have hfvf : f ∘ s₀ = vfAssign b := by
        funext u
        rcases u with j | j
        · rfl
        · exact j.elim0
      have hβb : Holds ϖ β (vfAssign b) := by
        rw [← hfvf]
        exact (holds_qf_embedding f hfϖ hβ s₀).mpr hβ₀
      have hbase : S.base ≤ R₀.S.base := hS.symm ▸ R₀.dcl_point_le
      have hbmem (j : Fin p) : (b j).val ∈ R₀.S.base := ⟨s₀ (Sum.inl j), rfl⟩
      have hsub : T b ⊆ (R₀.S.base : Set M) := hT R₀.S b hbase hbmem
      let D₀ : (i : Fin r) → DiamondCategory.VFObject (R₀.S.base : Set R₀.M) (k i) :=
        fun i => Bounded.extObj hsub (D b hβb i)
      have hreal : ∀ i, (A i).Realizes R₀ (Subtype.val ∘ sN₀)
          (Corollary727.forgetMVF R₀.S.toGammaGroundContext R₀.hc (D₀ i)) := by
        intro i; rw [hvf]
        exact hD b hβb i R₀.S.toGammaGroundContext hsub
      have hsum : ∑ i, (ε i : Bounded.KRCD R₀.hc R₀.G (R₀.S.base : Set R₀.M)) *
          Bounded.toKRC R₀.hc R₀.G _ (Bounded.cls R₀.hc (D₀ i)) = 0 := by
        have hmap := congrArg (Bounded.baseChangeKRC hc (ModelValueGroup M) hsub) (hrel b hβb)
        simpa only [map_sum, map_mul, map_intCast, map_zero,
          Bounded.baseChangeKRC_toKRC, Bounded.baseChange_cls] using hmap
      obtain ⟨Θ, hcertΘ, hΘN₀⟩ := bridgeCore R₀ sN₀ hsN₀ k ε hε A hA D₀ hreal hsum
      have hΘ₀ : Holds ϖ₀ Θ s₀ := (holds_equiv e₀ Θ s₀).mp (he₀ϖ.symm ▸ hΘN₀)
      have hΘK : Holds ϖK Θ s := by rw [← heKs]; exact (heKform Θ s₀).mp hΘ₀
      exact ⟨Θ, hcertΘ, hΘK⟩)
  exact ⟨N, fun L hL b hβL => hN L hL b Fin.elim0 hβL⟩

include hU hS in
/-- Finiteness of all fibre volumes of a parameterized family of bounded objects. -/
theorem familyVolFinite_eventually {p N k : ℕ}
    (β : LRVpt.Formula (Fin p ⊕ Fin 0)) (hβ : β.IsQF)
    (c : VFCode p 0 (N + k)) (hcq : c.IsQF)
    (T : (Fin p → VF M) → Set M)
    (hT : ∀ (V : PaperBase M) (b : Fin p → VF M), S.base ≤ V.base →
      (∀ j, (b j).val ∈ V.base) → T b ⊆ (V.base : Set M))
    (X : (b : Fin p → VF M) → Holds ϖ β (vfAssign b) → DiamondCategory.VFObject (T b) (N + k))
    (hX : ∀ b : Fin p → VF M, (hb : Holds ϖ β (vfAssign b)) →
      ∀ (C : GammaGroundContext M) (hC : T b ⊆ (C.real : Set M)),
        c.RealizesIn hc C.base ϖ (vfAssign b)
          (Corollary727.forgetMVF C hc (Bounded.extObj hC (X b hb)))) :
    ∃ M₀ : ℕ, ∀ L : PointedLocalField, M₀ < L.p → ∀ (b : Fin p → L.carrier),
      L.HoldsAt β b Fin.elim0 → ∀ y : Fin N → L.carrier,
        (paramFibreCode c).volL L (Fin.append b y) Fin.elim0 < ⊤ := by
  let β' : LRVpt.Formula (Fin (p + N) ⊕ Fin 0) :=
    β.relabel (Sum.map (Fin.castAdd N) id)
  have hβ' : β'.IsQF := isQF_relabel hβ _
  let U (q : Fin (p + N) → VF M) : Set M :=
    Bounded.adjoinPt (T (q ∘ Fin.castAdd N)) (q ∘ Fin.natAdd p)
  have hU_sub (V : PaperBase M) (q : Fin (p + N) → VF M) (hSV : S.base ≤ V.base)
      (hq : ∀ j, (q j).val ∈ V.base) : U q ⊆ (V.base : Set M) := by
    refine Set.union_subset (hT V (q ∘ Fin.castAdd N) hSV (fun j => hq _)) ?_
    rintro _ ⟨j, rfl⟩
    exact hq _
  have hβ_of (q : Fin (p + N) → VF M) (hq : Holds ϖ β' (vfAssign q)) :
      Holds ϖ β (vfAssign (q ∘ Fin.castAdd N)) := by
    rw [AffineAux.holds_relabel] at hq
    have he : vfAssign q ∘ Sum.map (Fin.castAdd N) id = vfAssign (q ∘ Fin.castAdd N) := by
      funext u
      rcases u with j | j
      · rfl
      · exact j.elim0
    rwa [he] at hq
  let ε : Fin 2 → ℤ := ![1, -1]
  have hε (i : Fin 2) : ε i = 1 ∨ ε i = -1 := by fin_cases i <;> simp [ε]
  obtain ⟨M₀, hM₀⟩ := bridge_fixed_base_codes' hc ϖ hU S hS β' hβ'
    (fun _ : Fin 2 => k) ε hε (fun _ => paramFibreCode c)
    (fun _ => paramFibreCode_isQF c hcq) U hU_sub
    (fun q hq _ => Bounded.fibreObject (X (q ∘ Fin.castAdd N) (hβ_of q hq)) (q ∘ Fin.natAdd p))
    (fun q hq _ C hC => by
      have hq' : Fin.append (q ∘ Fin.castAdd N) (q ∘ Fin.natAdd p) = q := Fin.append_castAdd_natAdd (f := q)
      have hvfq : vfAssign q = vfAssign (Fin.append (q ∘ Fin.castAdd N) (q ∘ Fin.natAdd p)) :=
        congrArg vfAssign hq'.symm
      rw [hvfq]
      exact paramFibreCode_realizesIn' hc ϖ (q ∘ Fin.castAdd N) (q ∘ Fin.natAdd p)
        (X (q ∘ Fin.castAdd N) (hβ_of q hq)) c C hC
        (hX (q ∘ Fin.castAdd N) (hβ_of q hq) C ((Bounded.subset_adjoinPt _ _).trans hC)))
    (fun q hq => by simp [Fin.sum_univ_two, ε])
  refine ⟨M₀, fun L hL b hb y => ?_⟩
  have hβL : L.HoldsAt β' (Fin.append b y) Fin.elim0 := by
    change Holds L.pt (β.relabel (Sum.map (Fin.castAdd N) id)) (L.assign (Fin.append b y) Fin.elim0)
    rw [AffineAux.holds_relabel]
    have he : L.assign (Fin.append b y) Fin.elim0 ∘ Sum.map (Fin.castAdd N) id = L.assign b Fin.elim0 := by
      funext u; rcases u with j | j
      · simp [PointedLocalField.assign, mixedAssign, Fin.append_left]
      · exact j.elim0
    rwa [he]
  exact (hM₀ L hL (Fin.append b y) hβL).1 0

/-! #### Uniform support radius on the first coordinate `d` (independent of `x`) -/

private theorem exists_vf_lowerBound' (R : HenRealization) {n : ℕ}
    (X : DiamondCategory.VFObject (R.S.base : Set R.M) n) :
    ∃ u : VF R.M, u.val ∈ R.S.base ∧
      ∀ w ∈ X.carrier.carrier, ∀ j, vfValue u ≤ vfValue (w.1 j) := by
  let S := fourierSetting R.hc R.S
  obtain ⟨γ, hγ, hX⟩ :=
    Bounded.exists_named_lower_bound R.hc R.S.model00 X (Bounded.gammaNamed_one R.hc _)
  have hγd : γ ∈ GammaDcl (S.C.base : Set R.M) :=
    ⟨raw_definableOver_sorted R.hc _ _ _ hγ (fun z hz i => by
      fin_cases i; exact hz.choose), fun _ hz => hz.choose⟩
  have hγinv : Bounded.GammaNamed (S.C.base : Set R.M) γ⁻¹ :=
    (gammaDcl_inv hγd).1.raw_definable
  obtain ⟨u, hu, huS, _, huγ⟩ := S.exists_point_above γ⁻¹ hγinv
  refine ⟨u⁻¹, S.base_inv_mem u huS, fun w hw j => le_trans ?_ (hX w hw j)⟩
  change (γ⁻¹).val < (finiteValue u hu).val at huγ
  have h := inv_le_inv' (show γ⁻¹ ≤ finiteValue u hu from huγ.le)
  rw [inv_inv] at h
  rw [DiamondIntegral.Section2.vfValue_inv_finite _ hu]
  exact h

private def suppVars (p n k m : ℕ) :
    (Fin p ⊕ Fin 0) ⊕ (Fin ((1 + n) + k) ⊕ Fin m) →
      ((Fin p ⊕ Fin 0) ⊕ Unit) ⊕ (Fin ((1 + n) + k) ⊕ Fin m) :=
  fun v => match v with
    | Sum.inl x => Sum.inl (Sum.inl x)
    | Sum.inr x => Sum.inr x

private def suppBody {p n k : ℕ} (c : VFCode p 0 ((1 + n) + k)) :
    LRVpt.Formula (((Fin p ⊕ Fin 0) ⊕ Unit) ⊕ (Fin ((1 + n) + k) ⊕ Fin c.m)) :=
  ((sortedFormula ((1 + n) + k) c.m).relabel Sum.inr ⊓
    c.dom.relabel (suppVars p n k c.m)).imp
    (PtTerm.le (PtTerm.rv (Term.var (Sum.inl (Sum.inr ()))))
      (PtTerm.rv (Term.var (Sum.inr (Sum.inl 0)))))

private def suppFormula {p n k : ℕ} (c : VFCode p 0 ((1 + n) + k)) :
    LRVpt.Formula (Fin p ⊕ Fin 0) :=
  ((PtTerm.isVF (Term.var (Sum.inr ()))) ⊓ (suppBody c).iAlls (Fin ((1 + n) + k) ⊕ Fin c.m)).iExs Unit

private theorem suppFormula_holds {K : Type} [LRV.Structure K] {pt : K} {p n k : ℕ}
    (c : VFCode p 0 ((1 + n) + k)) (s : Fin p ⊕ Fin 0 → K) :
    Holds pt (suppFormula c) s ↔ ∃ u : K, iVF u ∧ ∀ v : Fin ((1 + n) + k) ⊕ Fin c.m → K,
      IsSorted v → Holds pt c.dom (Sum.elim s v) → iLe (iRv u) (iRv (v (Sum.inl 0))) := by
  have hbody (u : Unit → K) (v : Fin ((1 + n) + k) ⊕ Fin c.m → K) :
      Holds pt (suppBody c) (Sum.elim (Sum.elim s u) v) ↔
        (IsSorted v → Holds pt c.dom (Sum.elim s v) → iLe (iRv (u ())) (iRv (v (Sum.inl 0)))) := by
    have he : Sum.elim (Sum.elim s u) v ∘ suppVars p n k c.m = Sum.elim s v :=
      funext fun z => by cases z <;> rfl
    change ((suppBody c).Realize (M := Pointed K pt) _) ↔ _
    rw [suppBody, Formula.realize_imp, Formula.realize_inf, Formula.realize_relabel,
      Formula.realize_relabel, he, Sum.elim_comp_inr]
    change (Holds pt (sortedFormula ((1 + n) + k) c.m) v ∧ Holds pt c.dom (Sum.elim s v) →
      Holds pt _ (Sum.elim (Sum.elim s u) v)) ↔ _
    rw [holds_sortedFormula, holds_le, ptValue_rv, ptValue_rv, ptValue_var, ptValue_var]
    exact and_imp
  change ((suppFormula c).Realize (M := Pointed K pt) s) ↔ _
  have hVF (u : Unit → K) :
      Holds pt (PtTerm.isVF (Term.var (Sum.inr ()))) (Sum.elim s u) ↔ iVF (u ()) :=
    Formula.realize_rel₁ (L := LRVpt) (M := Pointed K pt)
      (R := Sum.inl Rel.memVF) (t := Term.var (Sum.inr ()))
  rw [suppFormula, Formula.realize_iExs]
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨hvf, hall⟩ := Formula.realize_inf.mp hu
    exact ⟨u (), (hVF u).mp hvf, fun v => (hbody u v).mp (Formula.realize_iAlls.mp hall v)⟩
  · rintro ⟨u, hvf, hall⟩
    exact ⟨fun _ => u, Formula.realize_inf.mpr
      ⟨(hVF _).mpr hvf, Formula.realize_iAlls.mpr fun v => (hbody _ v).mpr (hall v)⟩⟩

private theorem certifiedAt_familySupportRadius (R : HenRealization) {p n k : ℕ}
    (a : Fin p → VF R.M) (ha : ∀ j, (a j).val ∈ R.S.base)
    (X : DiamondCategory.VFObject (R.S.base : Set R.M) ((1 + n) + k))
    (c : VFCode p 0 ((1 + n) + k)) (hcq : c.IsQF)
    (hcX : c.Realizes R (vfAssign a)
      (Corollary727.forgetMVF R.S.toGammaGroundContext R.hc X)) :
    CertifiedAt (fun L m (_ : Fin 0 → L.RV) =>
      ∃ u : L.carrier, u ≠ 0 ∧ 1 ≤ vL L.carrier u ∧
        ∀ (d : L.carrier) (b : Fin n → L.carrier),
          vL L.carrier u < vL L.carrier d →
          (paramFibreCode c).volL L (Fin.append m (Fin.append ![d] b)) Fin.elim0 = 0)
      R.basePt (vfBaseAssign R.S.base a ha) := by
  refine ⟨suppFormula c, ?_, ?_⟩
  · intro L m z hz
    obtain ⟨u₀, hsort, hu₀⟩ := (suppFormula_holds c (L.assign m z)).mp hz
    obtain ⟨u₀, rfl⟩ := ACVFQE.Models.ConcreteValued.of_vf (vL L.carrier) _ hsort
    let u : L.carrier := if 1 ≤ vL L.carrier u₀ then u₀ else 1
    have hu_ne : u ≠ 0 := by
      dsimp only [u]
      split_ifs with h
      · intro h0; rw [h0, map_zero] at h; exact not_lt_of_ge h zero_lt_one
      · exact one_ne_zero
    have hu_ge1 : 1 ≤ vL L.carrier u := by
      dsimp only [u]
      split_ifs with h
      · exact h
      · rw [map_one]
    have hu₀_le : vL L.carrier u₀ ≤ vL L.carrier u := by
      dsimp only [u]
      split_ifs with h
      · exact le_rfl
      · rw [map_one]; exact (not_le.mp h).le
    refine ⟨u, hu_ne, hu_ge1, fun d b hd => ?_⟩
    have hdb : ¬ vL L.carrier d ≤ vL L.carrier u₀ := not_le.mpr (lt_of_le_of_lt hu₀_le hd)
    rw [VFCode.volL]
    trans ∑' _ : Fin c.m → L.RV, (0 : ℝ≥0∞)
    · apply tsum_congr; intro t
      have hset : (paramFibreCode c).fibreL L (Fin.append m (Fin.append ![d] b)) Fin.elim0 t = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        let v := L.assign (Fin.append (Fin.append ![d] b) x) t
        have hv : IsSorted v := isSorted_assign L _ _
        have hx' : Holds L.pt c.dom (Sum.elim (L.assign m z) v) := by
          change Holds L.pt (c.dom.relabel (paramFibreVars p (1 + n) k c.m)) _ at hx
          rw [AffineAux.holds_relabel] at hx
          have he :
              (paramFibreCode c).assignL L (Fin.append m (Fin.append ![d] b)) Fin.elim0 x t ∘
                paramFibreVars p (1 + n) k c.m = Sum.elim (L.assign m z) v := by
            funext i
            rcases i with (i | i) | (i | i)
            · simp [paramFibreVars, VFCode.assignL, PointedLocalField.assign, mixedAssign]
            · exact i.elim0
            · refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
                simp [paramFibreVars, VFCode.assignL, PointedLocalField.assign, mixedAssign, v]
            · rfl
          rwa [he] at hx
        have hb := hu₀ v hv hx'
        have hv₀ : v (Sum.inl 0) = Sum.inl d := by
          change Sum.inl ((Fin.append (Fin.append ![d] b) x) 0) = Sum.inl d
          rw [show (0 : Fin ((1 + n) + k)) = Fin.castAdd k (Fin.castAdd n (0 : Fin 1)) from rfl,
            Fin.append_left, Fin.append_left]
          rfl
        rw [hv₀] at hb
        change iLe (iRv (Sum.inl u₀)) (iRv (Sum.inl d)) at hb
        rw [rvMap_eq, rvMap_eq, le_inr, RVCalc.vrv_rv, RVCalc.vrv_rv] at hb
        exact hdb hb
      rw [hset, MeasureTheory.setLIntegral_empty]
    · simp
  · obtain ⟨u, hu, huX⟩ := exists_vf_lowerBound' R X
    refine (suppFormula_holds c _).mpr ⟨⟨u.val, hu⟩,
      (map_iVF R.S.base.subtype _).mp u.property, fun v hv hd => ?_⟩
    let x : Fin ((1 + n) + k) → VF R.M := fun i =>
      ⟨(v (Sum.inl i)).val, (map_iVF R.S.base.subtype _).mpr (hv.1 i)⟩
    let t : Fin c.m → DiamondIntegral.Section2.RVInfinity R.M := fun j =>
      ⟨(v (Sum.inr j)).val, (map_iRV R.S.base.subtype _).mpr (hv.2 j)⟩
    have hd' := (holds_qf_embedding R.S.base.subtype
      (show R.S.base.subtype R.basePt = R.ϖ from rfl) hcq.1 _).mpr hd
    have he : R.S.base.subtype ∘ Sum.elim (vfBaseAssign R.S.base a ha) v =
        Sum.elim (vfAssign a) (Sum.elim (fun i => (x i).val) (fun i => (t i).val)) := by
      funext j
      rcases j with (j | j) | (j | j)
      · rfl
      · exact j.elim0
      · rfl
      · rfl
    rw [he] at hd'
    have hx := (hcX.dom x t).mpr hd'
    have hval := (Bounded.VExpr.le_iff_iLe _ _).mp (huX _ hx 0)
    apply (map_iLe R.S.base.subtype _ _).mp
    rw [map_iRv, map_iRv]
    exact hval

include hU hS in
/-- Uniform support bound on the first coordinate `d` (independent of `x`) for a code family. -/
theorem familySupportRadius_eventually {p n k : ℕ}
    (β : LRVpt.Formula (Fin p ⊕ Fin 0)) (hβ : β.IsQF)
    (c : VFCode p 0 ((1 + n) + k)) (hcq : c.IsQF)
    (hX : ∀ (b : Fin p → VF M), Holds ϖ β (vfAssign b) →
      ∀ (V : PaperBase M), S.base ≤ V.base → (∀ j, (b j).val ∈ V.base) →
      ∃ X : DiamondCategory.VFObject (V.base : Set M) ((1 + n) + k),
        c.RealizesIn hc V.toGammaGroundContext.base ϖ (vfAssign b)
          (Corollary727.forgetMVF V.toGammaGroundContext hc X)) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ a : Fin p → L.carrier,
      L.HoldsAt β a Fin.elim0 →
        ∃ u : L.carrier, u ≠ 0 ∧ 1 ≤ vL L.carrier u ∧
          ∀ (d : L.carrier) (b : Fin n → L.carrier),
            vL L.carrier u < vL L.carrier d →
            (paramFibreCode c).volL L (Fin.append a (Fin.append ![d] b)) Fin.elim0 = 0 := by
  obtain ⟨N, hN⟩ := certified_eventually (fun L a (_ : Fin 0 → L.RV) =>
    ∃ u : L.carrier, u ≠ 0 ∧ 1 ≤ vL L.carrier u ∧
      ∀ (d : L.carrier) (b : Fin n → L.carrier),
        vL L.carrier u < vL L.carrier d →
        (paramFibreCode c).volL L (Fin.append a (Fin.append ![d] b)) Fin.elim0 = 0)
    β (fun K _ ϖK hK _ s hs hβs => by
      obtain ⟨K₀, _, ϖ₀, eK, s₀, hcnt, hK₀, _, heKs, heKform⟩ :=
        exists_countable_elementary ϖK hK s
      have : Countable K₀ := hcnt
      have hβ₀ : Holds ϖ₀ β s₀ := (heKform β s₀).mpr (heKs.symm ▸ hβs)
      have hs₀ : IsSorted s₀ := by
        refine ⟨fun i => ?_, fun j => j.elim0⟩
        have h1 : Holds ϖ₀ (PtTerm.isVF (Term.var ())) (fun _ : Unit => s₀ (Sum.inl i)) ↔
            iVF (s₀ (Sum.inl i)) :=
          Formula.realize_rel₁ (L := LRVpt) (M := Pointed K₀ ϖ₀)
            (R := Sum.inl Rel.memVF) (t := Term.var ()) (v := fun _ : Unit => s₀ (Sum.inl i))
        have h2 : Holds ϖK (PtTerm.isVF (Term.var ())) (eK ∘ fun _ : Unit => s₀ (Sum.inl i)) ↔
            iVF (eK (s₀ (Sum.inl i))) :=
          Formula.realize_rel₁ (L := LRVpt) (M := Pointed K ϖK)
            (R := Sum.inl Rel.memVF) (t := Term.var ())
            (v := eK ∘ fun _ : Unit => s₀ (Sum.inl i))
        have hi : iVF (eK (s₀ (Sum.inl i))) := by
          simpa only [← heKs, Function.comp_apply] using hs.1 i
        exact h1.mp ((heKform (PtTerm.isVF (Term.var ())) _).mpr (h2.mpr hi))
      obtain ⟨f, hfϖ⟩ := exists_embedding_ambient ϖ hU S.uncountable S.saturated ϖ₀ hK₀
      let N₀ : LRV.Substructure M := f.toHom.range
      have hhensN₀ : SpecializingHK.PaperI.Section3.IsHenselian N₀ :=
        isHenselian_range_of_hen00 ((modelsTheory_HEN0_iff ϖ₀).mp hK₀).1 f
      have hsmallN₀ : Cardinal.mk N₀ < S.κ := by
        have hcard : Cardinal.mk N₀ = Cardinal.mk K₀ :=
          Cardinal.mk_congr f.equivRange.toEquiv.symm
        rw [hcard]
        exact (Cardinal.mk_le_aleph0_iff.mpr hcnt).trans_lt S.uncountable
      let S₀ : PaperBase M :=
        SpecializingHK.PaperI.Section3.PaperBase.ofHenselian hc S.model00 S.κ S.uncountable
          S.saturated S.homogeneous N₀ hsmallN₀ hhensN₀
      let R₀ : HenRealization :=
        { M := M, hc := hc, S := S₀, hens := hhensN₀, ϖ := ϖ, mem := ⟨ϖ₀, hfϖ⟩
          point := ((modelsTheory_ACVFpt_iff ϖ).mp hU).2.2, charZero := inferInstance
          G := ModelValueGroup M, hv := modelValued_compatible }
      let e₀ : K₀ ≃[LRV] R₀.base := f.equivRange
      have he₀ϖ : e₀ ϖ₀ = R₀.basePt :=
        Subtype.ext ((Embedding.equivRange_apply f ϖ₀).trans hfϖ)
      let sN₀ : Fin p ⊕ Fin 0 → R₀.base := e₀ ∘ s₀
      let b : Fin p → VF M := fun j => ⟨f (s₀ (Sum.inl j)), (map_iVF f _).mpr (hs₀.1 j)⟩
      have hfvf : f ∘ s₀ = vfAssign b := by
        funext u
        rcases u with j | j
        · rfl
        · exact j.elim0
      have hβb : Holds ϖ β (vfAssign b) := by
        rw [← hfvf]; exact (holds_qf_embedding f hfϖ hβ s₀).mpr hβ₀
      have hB : S.base ≤ R₀.S.base := hS.symm ▸ R₀.dcl_point_le
      have hb (j : Fin p) : (b j).val ∈ R₀.S.base := ⟨s₀ (Sum.inl j), rfl⟩
      obtain ⟨X, hcX⟩ := hX b hβb R₀.S hB hb
      have hsN₀' : vfBaseAssign R₀.S.base b hb = sN₀ := by
        funext j
        rcases j with j | j
        · rfl
        · exact j.elim0
      obtain ⟨Θ, hcertΘ, hΘN₀⟩ := hsN₀' ▸ certifiedAt_familySupportRadius R₀ b hb X c hcq hcX
      have hΘ₀ : Holds ϖ₀ Θ s₀ := (holds_equiv e₀ Θ s₀).mp (he₀ϖ.symm ▸ hΘN₀)
      have hΘK : Holds ϖK Θ s := by rw [← heKs]; exact (heKform Θ s₀).mp hΘ₀
      exact ⟨Θ, hcertΘ, hΘK⟩)
  exact ⟨N, fun L hL b hβL => hN L hL b Fin.elim0 hβL⟩

include hU hS in
/-- Common support radius on `d` (independent of `x`) for a finite family of codes. -/
theorem kccFamilySupportRadius_eventually {p n r : ℕ}
    (β : LRVpt.Formula (Fin p ⊕ Fin 0)) (hβ : β.IsQF)
    (k : Fin r → ℕ) (c : (i : Fin r) → VFCode p 0 ((1 + n) + k i)) (hcq : ∀ i, (c i).IsQF)
    (hX : ∀ (b : Fin p → VF M), Holds ϖ β (vfAssign b) →
      ∀ (V : PaperBase M), S.base ≤ V.base → (∀ j, (b j).val ∈ V.base) →
      ∀ i : Fin r, ∃ X : DiamondCategory.VFObject (V.base : Set M) ((1 + n) + k i),
        (c i).RealizesIn hc V.toGammaGroundContext.base ϖ (vfAssign b)
          (Corollary727.forgetMVF V.toGammaGroundContext hc X)) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ a : Fin p → L.carrier,
      L.HoldsAt β a Fin.elim0 →
        ∃ u : L.carrier, u ≠ 0 ∧ 1 ≤ vL L.carrier u ∧
          ∀ (i : Fin r) (d : L.carrier) (b : Fin n → L.carrier),
            vL L.carrier u < vL L.carrier d →
            (paramFibreCode (c i)).volL L (Fin.append a (Fin.append ![d] b)) Fin.elim0 = 0 := by
  have hcert (i : Fin r) := familySupportRadius_eventually hc ϖ hU S hS β hβ (c i) (hcq i)
    (fun b hb V hV hbV => hX b hb V hV hbV i)
  choose N hN using hcert
  refine ⟨Finset.univ.sup N, fun L hL a ha => ?_⟩
  have hi (i : Fin r) := hN i L ((Finset.le_sup (f := N) (Finset.mem_univ i)).trans_lt hL) a ha
  choose u hu using hi
  let R : Option (Fin r) → L.carrier := fun o => o.elim 1 u
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ (fun o => vL L.carrier (R o))
    ⟨none, Finset.mem_univ _⟩
  have h1le : 1 ≤ vL L.carrier (R j₀) := by
    have hnone := hj₀ none (Finset.mem_univ _)
    simpa [R] using hnone
  have hne : R j₀ ≠ 0 := by
    intro h0; rw [h0, map_zero] at h1le; exact not_lt_of_ge h1le zero_lt_one
  refine ⟨R j₀, hne, h1le, fun i d b hd => (hu i).2.2 d b ?_⟩
  exact lt_of_le_of_lt (hj₀ (some i) (Finset.mem_univ _)) hd

/-! #### `𝔪_L`-invariance of `familyCoeff H L c · x` -/

private def mmGuard {m n : ℕ} (γ : LRVpt.Formula (Fin m ⊕ Fin 0)) :
    LRVpt.Formula (Fin (m + (n + 2)) ⊕ Fin 0) :=
  let t (i : Fin (m + (n + 2))) : LRVpt.Term (Fin (m + (n + 2)) ⊕ Fin 0) := Term.var (Sum.inl i)
  let d := t (Fin.natAdd m (Fin.natAdd n 0))
  let d' := t (Fin.natAdd m (Fin.natAdd n 1))
  γ.relabel (Sum.map (Fin.castAdd (n + 2)) id) ⊓
    ∼ (PtTerm.le (PtTerm.rv (PtTerm.vfSub d d')) PtTerm.rvOne)

private theorem mmGuard_isQF {m n : ℕ} {γ : LRVpt.Formula (Fin m ⊕ Fin 0)} (hγ : γ.IsQF) :
    (mmGuard (n := n) γ).IsQF :=
  (isQF_relabel hγ _).inf (BoundedFormula.IsAtomic.rel _ _).isQF.not

omit [CharZero (VF M)] in
private theorem mmGuard_ambient {m n : ℕ} (γ : LRVpt.Formula (Fin m ⊕ Fin 0))
    (b : Fin (m + (n + 2)) → VF M) :
    Holds ϖ (mmGuard (n := n) γ) (vfAssign b) ↔
      Holds ϖ γ (vfAssign (b ∘ Fin.castAdd (n + 2))) ∧
        b (Fin.natAdd m (Fin.natAdd n 0)) - b (Fin.natAdd m (Fin.natAdd n 1)) ∈ mmSet := by
  unfold mmGuard
  rw [holds_and, AffineAux.holds_relabel, holds_not, holds_le, ptValue_rv, ptValue_vfSub,
    ptValue_var, ptValue_var, ptValue_rvOne]
  have hcomp : vfAssign b ∘ Sum.map (Fin.castAdd (n + 2)) id =
      vfAssign (b ∘ Fin.castAdd (n + 2)) := by
    funext u
    rcases u with j | j
    · rfl
    · exact j.elim0
  rw [hcomp]
  refine and_congr Iff.rfl ?_
  have hs (x y : VF M) : iVFAdd x.val (iVFNeg y.val) = (x - y).val := by
    rw [sub_eq_add_neg]; rfl
  change ¬ iLe (iRv (iVFAdd (b _).val (iVFNeg (b _).val))) iRVOne ↔ _
  rw [hs, ← SpecialTransformations.Milestone0.RVCalc.rv_one (show M ⊨ Axioms.ACVF from inferInstance)]
  change ¬ iLe (iRv (b (Fin.natAdd m (Fin.natAdd n 0)) - b (Fin.natAdd m (Fin.natAdd n 1))).val)
      (iRv (1 : VF M).val) ↔ _
  rw [← v_lt_iff_not_iLe, map_one]
  exact (mem_mmSet_iff _).symm

private theorem mmGuard_local {m n : ℕ} (γ : LRVpt.Formula (Fin m ⊕ Fin 0))
    (L : PointedLocalField) (b : Fin (m + (n + 2)) → L.carrier) :
    L.HoldsAt (mmGuard (n := n) γ) b Fin.elim0 ↔
      L.HoldsAt γ (b ∘ Fin.castAdd (n + 2)) Fin.elim0 ∧
        b (Fin.natAdd m (Fin.natAdd n 0)) - b (Fin.natAdd m (Fin.natAdd n 1)) ∈ maxIdeal L.carrier := by
  change Holds L.pt (mmGuard (n := n) γ) (L.assign b Fin.elim0) ↔ _
  unfold mmGuard
  rw [holds_and, AffineAux.holds_relabel, holds_not, holds_le, ptValue_rv, ptValue_vfSub,
    ptValue_var, ptValue_var, ptValue_rvOne]
  have hcomp : L.assign b Fin.elim0 ∘ Sum.map (Fin.castAdd (n + 2)) id =
      L.assign (b ∘ Fin.castAdd (n + 2)) Fin.elim0 := by
    funext u; rcases u with j | j
    · simp [PointedLocalField.assign, mixedAssign]
    · exact j.elim0
  rw [hcomp]
  refine and_congr Iff.rfl ?_
  change ¬ iLe (iRv (iVFAdd (Sum.inl (b _)) (iVFNeg (Sum.inl (b _))))) iRVOne ↔ _
  rw [vfNeg_eq, vfAdd_eq, rvMap_eq, rvOne_eq, le_inr, _root_.RVCalc.vrv_rv, _root_.RVCalc.vrv_some,
    map_one, not_le, ← sub_eq_add_neg]
  rfl

private def mmSelect {m n : ℕ} (s : Fin 2) : Fin (m + (1 + n)) → Fin (m + (n + 2)) :=
  Fin.addCases (Fin.castAdd (n + 2))
    (Fin.addCases (fun _ => Fin.natAdd m (Fin.natAdd n s))
      (fun i => Fin.natAdd m (Fin.castAdd 2 i)))

private theorem mmSelect_comp {K : Type} {m n : ℕ} (b : Fin (m + (n + 2)) → K) (s : Fin 2) :
    b ∘ mmSelect s =
      Fin.append (b ∘ Fin.castAdd (n + 2))
        (Fin.append ![b (Fin.natAdd m (Fin.natAdd n s))] (fun i => b (Fin.natAdd m (Fin.castAdd 2 i)))) := by
  funext u
  refine Fin.addCases (fun j => ?_) (fun j => ?_) u
  · simp [mmSelect]
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · rw [Subsingleton.elim l 0]; simp [mmSelect]
    · simp [mmSelect]

private def mmSign (s : Fin 2) : ℤ := ![1, -1] s

private theorem mmSign_eq (s : Fin 2) : mmSign s = 1 ∨ mmSign s = -1 := by
  fin_cases s <;> simp [mmSign]

theorem sum_finProdFinEquiv {A : Type*} [AddCommMonoid A] {a b : ℕ}
    (f : Fin a × Fin b → A) :
    (∑ i : Fin (a * b), f (finProdFinEquiv.symm i)) = ∑ x : Fin a, ∑ y : Fin b, f (x, y) := by
  rw [← (finProdFinEquiv (m := a) (n := b)).sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]

include hU hS in
/-- `𝔪_L`-invariance of `d ↦ familyCoeff H L c d x` for a `KCCFamily` representing `f c`. -/
theorem familyMMInv_eventually {m n : ℕ} (γ : LRVpt.Formula (Fin m ⊕ Fin 0)) (hγ : γ.IsQF)
    (f : (c : Fin m → VF M) → IFn ((fourierSetting hc S).extendVF c) n) (H : KCCFamily m n)
    (hH : ∀ c : Fin m → VF M, Holds ϖ γ (vfAssign c) →
      H.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c) (f c)) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ c : Fin m → L.carrier,
      L.HoldsAt γ c Fin.elim0 → ∀ (d e : L.carrier) (x : Fin n → L.carrier),
        e ∈ maxIdeal L.carrier →
        familyCoeff H L c (d + e) x = familyCoeff H L c d x := by
  unfold KCCFamily.RepresentsAt at hH
  choose X F hF hrep hreal using hH
  let U (b : Fin (m + (n + 2)) → VF M) : Setting M := ext0 (fourierSetting hc S) b
  let cOf (b : Fin (m + (n + 2)) → VF M) : Fin m → VF M := b ∘ Fin.castAdd (n + 2)
  let xOf (b : Fin (m + (n + 2)) → VF M) : Fin n → VF M := fun i => b (Fin.natAdd m (Fin.castAdd 2 i))
  let dOf (b : Fin (m + (n + 2)) → VF M) (s : Fin 2) : Fin 1 → VF M := ![b (Fin.natAdd m (Fin.natAdd n s))]
  have hcU (b : Fin (m + (n + 2)) → VF M) (j : Fin m) :
      (cOf b j).val ∈ ((U b).C.base : Set M) := coord_mem_ext0 (S := fourierSetting hc S) b _
  have hxU (b : Fin (m + (n + 2)) → VF M) (i : Fin n) :
      (xOf b i).val ∈ ((U b).C.base : Set M) := coord_mem_ext0 (S := fourierSetting hc S) b _
  have hdU (b : Fin (m + (n + 2)) → VF M) (s : Fin 2) (j : Fin 1) :
      (dOf b s j).val ∈ ((U b).C.base : Set M) := by
    rw [Subsingleton.elim j 0]; exact coord_mem_ext0 (S := fourierSetting hc S) b _
  have hTcU (b : Fin (m + (n + 2)) → VF M) :
      (((fourierSetting hc S).extendVF (cOf b)).C.base : Set M) ⊆ ((U b).C.base : Set M) :=
    extendVF_fourierSetting_le hc S (base_subset_ext0 (fourierSetting hc S) b) (cOf b) (hcU b)
  have hsub (b : Fin (m + (n + 2)) → VF M) (s : Fin 2) :
      Bounded.adjoinPt (((fourierSetting hc S).extendVF (cOf b)).C.base : Set M)
        (Fin.append (dOf b s) (xOf b)) ⊆ ((U b).C.base : Set M) :=
    adjoinPt_sub_base (hTcU b) (Fin.append (dOf b s) (xOf b))
      (Fin.addCases (fun j => by simpa only [Fin.append_left] using hdU b s j)
        (fun j => by simpa only [Fin.append_right] using hxU b j))
  let equiv : Fin 2 × Fin H.r ≃ Fin (2 * H.r) := finProdFinEquiv
  let codeP (j : Fin 2 × Fin H.r) : VFCode (m + (n + 2)) 0 (H.k j.2) :=
    relabelParams (paramFibreCode (H.code j.2)) (Sum.map (mmSelect j.1) id)
  let D (b : Fin (m + (n + 2)) → VF M) (hb : Holds ϖ (mmGuard (n := n) γ) (vfAssign b))
      (j : Fin 2 × Fin H.r) : DiamondCategory.VFObject ((U b).C.base : Set M) (H.k j.2) :=
    Bounded.extObj (hsub b j.1)
      (Bounded.fibreObject (X (cOf b) ((mmGuard_ambient ϖ γ b).mp hb).1 j.2)
        (Fin.append (dOf b j.1) (xOf b)))
  have hsign (i : Fin (2 * H.r)) :
      mmSign (equiv.symm i).1 * H.ε (equiv.symm i).2 = 1 ∨
        mmSign (equiv.symm i).1 * H.ε (equiv.symm i).2 = -1 := by
    rcases mmSign_eq (equiv.symm i).1 with h1 | h1 <;>
      rcases H.hε (equiv.symm i).2 with h2 | h2 <;> simp [h1, h2]
  obtain ⟨N, hN⟩ := bridge_fixed_base_codes' hc ϖ hU S hS (mmGuard (n := n) γ) (mmGuard_isQF hγ)
    (fun i => H.k (equiv.symm i).2)
    (fun i => mmSign (equiv.symm i).1 * H.ε (equiv.symm i).2)
    hsign (fun i => codeP (equiv.symm i))
    (fun i => relabelParams_qf (paramFibreCode_isQF _ (H.qf _)) _)
    (fun b => ((U b).C.base : Set M))
    (fun V b hSV hb => reduce_extendVF_le (fourierSetting hc S) (fourierSetting hc V) b hSV hb)
    (fun b hb i => D b hb (equiv.symm i))
    (fun b hb i C hC => by
      dsimp only [codeP]
      apply relabelParams_realizesIn'
      have hsel : vfAssign b ∘ Sum.map (mmSelect (equiv.symm i).1) id =
          vfAssign (Fin.append (cOf b) (Fin.append (dOf b (equiv.symm i).1) (xOf b))) := by
        rw [← mmSelect_comp b (equiv.symm i).1]
        funext u
        rcases u with u | u
        · rfl
        · exact u.elim0
      rw [hsel]
      dsimp only [D]
      rw [Bounded.extObj_comp]
      apply paramFibreCode_realizesIn'
      exact hreal (cOf b) ((mmGuard_ambient ϖ γ b).mp hb).1 (equiv.symm i).2 C ((hTcU b).trans hC))
    (fun b hb => by
      have hγc := ((mmGuard_ambient ϖ γ b).mp hb).1
      have hdd := ((mmGuard_ambient ϖ γ b).mp hb).2
      have hinv := (F (cOf b) hγc).2 (dOf b 0) (dOf b 1) (xOf b) hdd
      have hbc := hinv.bc_eq (hsub b 0) (hsub b 1)
      have hval (s : Fin 2) :
          Bounded.baseChangeKRC hc (ModelValueGroup M) (hsub b s)
              (Setting.Fun.value ((fourierSetting hc S).extendVF (cOf b)) (F (cOf b) hγc).1
                (Fin.append (dOf b s) (xOf b))) =
            ∑ i : Fin H.r, (H.ε i : KR (U b)) *
              Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc (D b hb (s, i))) := by
        rw [hrep (cOf b) hγc]
        change Bounded.baseChangeKRC hc (ModelValueGroup M) (hsub b s)
          (((signedRep H.k H.ε (X (cOf b) hγc)).pos.map fun Y =>
              Bounded.valueAt hc (ModelValueGroup M) Y.2 (Fin.append (dOf b s) (xOf b))).sum -
            ((signedRep H.k H.ε (X (cOf b) hγc)).neg.map fun Y =>
              Bounded.valueAt hc (ModelValueGroup M) Y.2 (Fin.append (dOf b s) (xOf b))).sum) = _
        rw [signedRep_sum H.k H.ε (X (cOf b) hγc) H.hε]
        simp only [map_sum, map_mul, map_intCast, Bounded.valueAt, Bounded.baseChangeKRC_toKRC,
          Bounded.baseChange_cls]
        rfl
      rw [hval 0, hval 1] at hbc
      rw [sum_finProdFinEquiv (f := fun j : Fin 2 × Fin H.r =>
        ((mmSign j.1 * H.ε j.2 : ℤ) : KR (U b)) *
          Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc (D b hb j)))]
      simp only [Fin.sum_univ_two, mmSign, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, one_mul, neg_mul, Int.cast_neg, Finset.sum_neg_distrib,
        ← sub_eq_add_neg]
      exact sub_eq_zero.mpr hbc)
  refine ⟨N, fun L hL c hcL d e x he => ?_⟩
  let b : Fin (m + (n + 2)) → L.carrier := Fin.append c (Fin.append x ![d + e, d])
  have hb : L.HoldsAt (mmGuard (n := n) γ) b Fin.elim0 := by
    apply (mmGuard_local γ L b).mpr
    refine ⟨?_, ?_⟩
    · have hc_eq : b ∘ Fin.castAdd (n + 2) = c := funext fun j => Fin.append_left c _ j
      rwa [hc_eq]
    · have hd0 : b (Fin.natAdd m (Fin.natAdd n 0)) = d + e := by
        simp [b, Fin.append_right]
      have hd1 : b (Fin.natAdd m (Fin.natAdd n 1)) = d := by
        simp [b, Fin.append_right]
      rw [hd0, hd1, add_sub_cancel_left]
      exact he
  have hid := (hN L hL b hb).2
  simp only [mul_assoc] at hid
  rw [sum_finProdFinEquiv (f := fun j : Fin 2 × Fin H.r =>
    ((mmSign j.1 * H.ε j.2 : ℤ) : ℝ) *
      (qInvSqrt L.carrier ^ H.k j.2 * ((codeP j).volL L b Fin.elim0).toReal))] at hid
  simp only [Fin.sum_univ_two, mmSign, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, one_mul, neg_mul, Int.cast_neg, Finset.sum_neg_distrib,
    ← sub_eq_add_neg] at hid
  have hvol (s : Fin 2) (i : Fin H.r) :
      (codeP (s, i)).volL L b Fin.elim0 =
        (paramFibreCode (H.code i)).volL L
          (Fin.append c (Fin.append ![b (Fin.natAdd m (Fin.natAdd n s))] x)) Fin.elim0 := by
    apply relabelParams_vol
    have hcomp := mmSelect_comp b s
    have hc_eq : b ∘ Fin.castAdd (n + 2) = c := funext fun j => Fin.append_left c _ j
    have hx_eq : (fun j : Fin n => b (Fin.natAdd m (Fin.castAdd 2 j))) = x := by
      funext j; simp [b, Fin.append_right, Fin.append_left]
    rw [hc_eq, hx_eq] at hcomp
    funext u
    rcases u with u | u
    · change Sum.inl ((b ∘ mmSelect s) u) = _
      rw [hcomp]; rfl
    · exact u.elim0
  have hd0 : b (Fin.natAdd m (Fin.natAdd n 0)) = d + e := by simp [b, Fin.append_right]
  have hd1 : b (Fin.natAdd m (Fin.natAdd n 1)) = d := by simp [b, Fin.append_right]
  simp only [hvol, hd0, hd1] at hid
  unfold familyCoeff
  simpa only [mul_assoc] using sub_eq_zero.mp hid

end FamilyTransfer

end SpecializingHK.PaperIII.Section3.SchwartzFamiliesAux
