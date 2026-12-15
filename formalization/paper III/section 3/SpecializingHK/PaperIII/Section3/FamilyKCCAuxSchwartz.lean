import SpecializingHK.PaperIII.Section3.SchwartzFamilies

/-!
# Auxiliary lemmas for `FamilyKCC`: Proposition 3.6 (1) for definable families

Proves that for a `KCCFamily m n` representing a definable family `f_c ∈ 𝒮_n` over `𝕊_ϖ⟨c⟩`
under a quantifier-free guard `γ(c)`, the specializations `H.loc L ψ c` are Schwartz–Bruhat
functions on `L^n` for `p_L` large, uniformly in `c` and `ψ`:

* Part 1 (`kccFamilyAllSupportRadius_eventually`): uniform support radius `u ∈ L^×` (depending on `c`)
  on all `n` spatial coordinates `a_0, …, a_{n-1}` (generalizing `kccFamilySupportRadius_eventually`
  from coordinate `0` to all `1 + n` coordinates);
* Part 2 (`family_loc_constancy`): uniform constancy radius `r ∈ L^×` (depending on `c`) for
  `H.loc L ψ c` (generalizing `UniformCodeConstancy` from 1 parameter to `m` parameters with QF guard `γ`);
* Part 3 (`proposition_3_6_1_family_aux`): combines both via `SchwartzAux.isSchwartzBruhat_of_vanish_const`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.Section9
open DiamondIntegral.Section2 (VF vfValue finiteValue Gamma)
open DiamondIntegral.Section3 DiamondIntegral.Section6 DiamondIntegral.Section7
open FourierSection2 FourierSection3.Bdd

namespace SpecializingHK.PaperIII.Section3.FamilyKCCAux

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5
open SpecializingHK.PaperII.Section5 (Psi IsSchwartzBruhat fracIdeal lt_ord_iff_add_one_le_ord)
open SpecializingHK.PaperII.Section5.CertificateCodes
open SpecializingHK.PaperIII.Section3.SchwartzAux
open SpecializingHK.PaperIII.Section3.SchwartzFamiliesAux

/-! ### Part 1: Uniform support radius on all `1 + n` coordinates -/

section AllSupport

open private isHenselian_range_of_hen00 holds_qf_embedding map_iRV map_iRv map_iLe
  from SpecializingHK.PaperIII.Section3.Bridge
open private isSorted_assign from SpecializingHK.PaperI.Section4.Compactness
open private holds_le ptValue_rv ptValue_var from SpecializingHK.PaperI.Section4.Transfer
open ACVFQE.Models.ConcreteValued (rvMap_eq le_inr)

private theorem exists_vf_lowerBound_all (R : HenRealization) {n : ℕ}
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

private def allSuppVars (p n k m : ℕ) :
    (Fin p ⊕ Fin 0) ⊕ (Fin ((1 + n) + k) ⊕ Fin m) →
      ((Fin p ⊕ Fin 0) ⊕ Unit) ⊕ (Fin ((1 + n) + k) ⊕ Fin m) :=
  fun v => match v with
    | Sum.inl x => Sum.inl (Sum.inl x)
    | Sum.inr x => Sum.inr x

private def allSuppBody {p n k : ℕ} (c : VFCode p 0 ((1 + n) + k)) :
    LRVpt.Formula (((Fin p ⊕ Fin 0) ⊕ Unit) ⊕ (Fin ((1 + n) + k) ⊕ Fin c.m)) :=
  ((sortedFormula ((1 + n) + k) c.m).relabel Sum.inr ⊓
    c.dom.relabel (allSuppVars p n k c.m)).imp
    (Formula.iInf fun j : Fin (1 + n) =>
      PtTerm.le (PtTerm.rv (Term.var (Sum.inl (Sum.inr ()))))
        (PtTerm.rv (Term.var (Sum.inr (Sum.inl (Fin.castAdd k j))))))

private def allSuppFormula {p n k : ℕ} (c : VFCode p 0 ((1 + n) + k)) :
    LRVpt.Formula (Fin p ⊕ Fin 0) :=
  ((PtTerm.isVF (Term.var (Sum.inr ()))) ⊓
    (allSuppBody c).iAlls (Fin ((1 + n) + k) ⊕ Fin c.m)).iExs Unit

private theorem allSuppFormula_holds {K : Type} [LRV.Structure K] {pt : K} {p n k : ℕ}
    (c : VFCode p 0 ((1 + n) + k)) (s : Fin p ⊕ Fin 0 → K) :
    Holds pt (allSuppFormula c) s ↔ ∃ u : K, iVF u ∧ ∀ v : Fin ((1 + n) + k) ⊕ Fin c.m → K,
      IsSorted v → Holds pt c.dom (Sum.elim s v) →
        ∀ j : Fin (1 + n), iLe (iRv u) (iRv (v (Sum.inl (Fin.castAdd k j)))) := by
  have hbody (u : Unit → K) (v : Fin ((1 + n) + k) ⊕ Fin c.m → K) :
      Holds pt (allSuppBody c) (Sum.elim (Sum.elim s u) v) ↔
        (IsSorted v → Holds pt c.dom (Sum.elim s v) →
          ∀ j : Fin (1 + n), iLe (iRv (u ())) (iRv (v (Sum.inl (Fin.castAdd k j))))) := by
    have he : Sum.elim (Sum.elim s u) v ∘ allSuppVars p n k c.m = Sum.elim s v :=
      funext fun z => by cases z <;> rfl
    change ((allSuppBody c).Realize (M := Pointed K pt) _) ↔ _
    rw [allSuppBody, Formula.realize_imp, Formula.realize_inf, Formula.realize_relabel,
      Formula.realize_relabel, he, Sum.elim_comp_inr]
    change (Holds pt (sortedFormula ((1 + n) + k) c.m) v ∧ Holds pt c.dom (Sum.elim s v) →
      (Formula.iInf _).Realize (M := Pointed K pt) (Sum.elim (Sum.elim s u) v)) ↔ _
    rw [holds_sortedFormula, Formula.realize_iInf]
    refine and_imp.trans (imp_congr_right fun _ => imp_congr_right fun _ => forall_congr' fun j => ?_)
    change Holds pt (PtTerm.le _ _) _ ↔ _
    rw [holds_le, ptValue_rv, ptValue_rv, ptValue_var, ptValue_var]
    rfl
  change ((allSuppFormula c).Realize (M := Pointed K pt) s) ↔ _
  have hVF (u : Unit → K) :
      Holds pt (PtTerm.isVF (Term.var (Sum.inr ()))) (Sum.elim s u) ↔ iVF (u ()) :=
    Formula.realize_rel₁ (L := LRVpt) (M := Pointed K pt)
      (R := Sum.inl Rel.memVF) (t := Term.var (Sum.inr ()))
  rw [allSuppFormula, Formula.realize_iExs]
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨hvf, hall⟩ := Formula.realize_inf.mp hu
    exact ⟨u (), (hVF u).mp hvf, fun v => (hbody u v).mp (Formula.realize_iAlls.mp hall v)⟩
  · rintro ⟨u, hvf, hall⟩
    exact ⟨fun _ => u, Formula.realize_inf.mpr
      ⟨(hVF _).mpr hvf, Formula.realize_iAlls.mpr fun v => (hbody _ v).mpr (hall v)⟩⟩

private theorem certifiedAt_familyAllSupportRadius (R : HenRealization) {p n k : ℕ}
    (a : Fin p → VF R.M) (ha : ∀ j, (a j).val ∈ R.S.base)
    (X : DiamondCategory.VFObject (R.S.base : Set R.M) ((1 + n) + k))
    (c : VFCode p 0 ((1 + n) + k)) (hcq : c.IsQF)
    (hcX : c.Realizes R (vfAssign a)
      (Corollary727.forgetMVF R.S.toGammaGroundContext R.hc X)) :
    CertifiedAt (fun L m (_ : Fin 0 → L.RV) =>
      ∃ u : L.carrier, u ≠ 0 ∧ 1 ≤ vL L.carrier u ∧
        ∀ (d : L.carrier) (b : Fin n → L.carrier),
          (∃ i : Fin n, vL L.carrier u < vL L.carrier (b i)) →
          (paramFibreCode c).volL L (Fin.append m (Fin.append ![d] b)) Fin.elim0 = 0)
      R.basePt (vfBaseAssign R.S.base a ha) := by
  refine ⟨allSuppFormula c, ?_, ?_⟩
  · intro L m z hz
    obtain ⟨u₀, hsort, hu₀⟩ := (allSuppFormula_holds c (L.assign m z)).mp hz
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
    refine ⟨u, hu_ne, hu_ge1, fun d b ⟨i₀, hi₀⟩ => ?_⟩
    have hdb : ¬ vL L.carrier (b i₀) ≤ vL L.carrier u₀ := not_le.mpr (lt_of_le_of_lt hu₀_le hi₀)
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
        have hb := hu₀ v hv hx' (Fin.natAdd 1 i₀)
        have hv₀ : v (Sum.inl (Fin.castAdd k (Fin.natAdd 1 i₀))) = Sum.inl (b i₀) := by
          change Sum.inl ((Fin.append (Fin.append ![d] b) x) (Fin.castAdd k (Fin.natAdd 1 i₀))) =
            Sum.inl (b i₀)
          rw [Fin.append_left, Fin.append_right]
        rw [hv₀] at hb
        change iLe (iRv (Sum.inl u₀)) (iRv (Sum.inl (b i₀))) at hb
        rw [rvMap_eq, rvMap_eq, le_inr, RVCalc.vrv_rv, RVCalc.vrv_rv] at hb
        exact hdb hb
      rw [hset, MeasureTheory.setLIntegral_empty]
    · simp
  · obtain ⟨u, hu, huX⟩ := exists_vf_lowerBound_all R X
    refine (allSuppFormula_holds c _).mpr ⟨⟨u.val, hu⟩,
      (map_iVF R.S.base.subtype _).mp u.property, fun v hv hd j => ?_⟩
    let x : Fin ((1 + n) + k) → VF R.M := fun i =>
      ⟨(v (Sum.inl i)).val, (map_iVF R.S.base.subtype _).mpr (hv.1 i)⟩
    let t : Fin c.m → DiamondIntegral.Section2.RVInfinity R.M := fun j =>
      ⟨(v (Sum.inr j)).val, (map_iRV R.S.base.subtype _).mpr (hv.2 j)⟩
    have hd' := (holds_qf_embedding R.S.base.subtype
      (show R.S.base.subtype R.basePt = R.ϖ from rfl) hcq.1 _).mpr hd
    have he : R.S.base.subtype ∘ Sum.elim (vfBaseAssign R.S.base a ha) v =
        Sum.elim (vfAssign a) (Sum.elim (fun i => (x i).val) (fun i => (t i).val)) := by
      funext l
      rcases l with (l | l) | (l | l)
      · rfl
      · exact l.elim0
      · rfl
      · rfl
    rw [he] at hd'
    have hx := (hcX.dom x t).mpr hd'
    have hval := (Bounded.VExpr.le_iff_iLe _ _).mp (huX _ hx (Fin.castAdd k j))
    apply (map_iLe R.S.base.subtype _ _).mp
    rw [map_iRv, map_iRv]
    exact hval

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)

include hU hS in
theorem familyAllSupportRadius_eventually {p n k : ℕ}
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
            (∃ i : Fin n, vL L.carrier u < vL L.carrier (b i)) →
            (paramFibreCode c).volL L (Fin.append a (Fin.append ![d] b)) Fin.elim0 = 0 := by
  obtain ⟨N, hN⟩ := certified_eventually (fun L a (_ : Fin 0 → L.RV) =>
    ∃ u : L.carrier, u ≠ 0 ∧ 1 ≤ vL L.carrier u ∧
      ∀ (d : L.carrier) (b : Fin n → L.carrier),
        (∃ i : Fin n, vL L.carrier u < vL L.carrier (b i)) →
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
        funext u; rcases u with j | j; rfl; exact j.elim0
      have hβb : Holds ϖ β (vfAssign b) := by
        rw [← hfvf]; exact (holds_qf_embedding f hfϖ hβ s₀).mpr hβ₀
      have hB : S.base ≤ R₀.S.base := hS.symm ▸ R₀.dcl_point_le
      have hb (j : Fin p) : (b j).val ∈ R₀.S.base := ⟨s₀ (Sum.inl j), rfl⟩
      obtain ⟨X, hcX⟩ := hX b hβb R₀.S hB hb
      have hsN₀' : vfBaseAssign R₀.S.base b hb = sN₀ := by
        funext j; rcases j with j | j; rfl; exact j.elim0
      obtain ⟨Θ, hcertΘ, hΘN₀⟩ := hsN₀' ▸ certifiedAt_familyAllSupportRadius R₀ b hb X c hcq hcX
      have hΘ₀ : Holds ϖ₀ Θ s₀ := (holds_equiv e₀ Θ s₀).mp (he₀ϖ.symm ▸ hΘN₀)
      have hΘK : Holds ϖK Θ s := by rw [← heKs]; exact (heKform Θ s₀).mp hΘ₀
      exact ⟨Θ, hcertΘ, hΘK⟩)
  exact ⟨N, fun L hL b hβL => hN L hL b Fin.elim0 hβL⟩

include hU hS in
theorem kccFamilyAllSupportRadius_eventually {p n : ℕ}
    (β : LRVpt.Formula (Fin p ⊕ Fin 0)) (hβ : β.IsQF)
    (f : (c : Fin p → VF M) → IFn ((fourierSetting hc S).extendVF c) n) (H : KCCFamily p n)
    (hH : ∀ c, Holds ϖ β (vfAssign c) → H.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c) (f c)) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ c : Fin p → L.carrier,
      L.HoldsAt β c Fin.elim0 →
        ∃ u : L.carrier, u ≠ 0 ∧ 1 ≤ vL L.carrier u ∧
          ∀ (ψ : AddChar L.carrier ℂ) (a : Fin n → L.carrier),
            (∃ i : Fin n, vL L.carrier u < vL L.carrier (a i)) →
            H.loc L ψ c a = 0 := by
  have hcert (i : Fin H.r) := familyAllSupportRadius_eventually hc ϖ hU S hS β hβ (H.code i) (H.qf i)
    (fun b hb V hV hbV => by
      obtain ⟨X, _, _, _, hreal⟩ := hH b hb
      have hsub : (((fourierSetting hc S).extendVF b).C.base : Set M) ⊆ (V.base : Set M) :=
        extendVF_fourierSetting_le hc S (V := fourierSetting hc V) hV b hbV
      exact ⟨Bounded.extObj hsub (X i), hreal i V.toGammaGroundContext hsub⟩)
  choose N hN using hcert
  refine ⟨Finset.univ.sup N, fun L hL c hcL => ?_⟩
  have hi (i : Fin H.r) := hN i L ((Finset.le_sup (f := N) (Finset.mem_univ i)).trans_lt hL) c hcL
  choose u hu using hi
  let R : Option (Fin H.r) → L.carrier := fun o => o.elim 1 u
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ (fun o => vL L.carrier (R o))
    ⟨none, Finset.mem_univ _⟩
  have h1le : 1 ≤ vL L.carrier (R j₀) := by
    have hnone := hj₀ none (Finset.mem_univ _)
    simpa [R] using hnone
  have hne : R j₀ ≠ 0 := by
    intro h0; rw [h0, map_zero] at h1le; exact not_lt_of_ge h1le zero_lt_one
  refine ⟨R j₀, hne, h1le, fun ψ a ⟨i₀, hi₀⟩ => ?_⟩
  unfold KCCFamily.loc
  have hz (d : L.carrier ⧸ mmSub L.carrier) :
      ((∑ i, (H.ε i : ℝ) * qInvSqrt L.carrier ^ (H.k i) *
        ((paramFibreCode (H.code i)).volL L (Fin.append c (Fin.append ![Quotient.out d] a))
          Fin.elim0).toReal : ℝ) : ℂ) * ψ (Quotient.out d) = 0 := by
    have hsum : (∑ i, (H.ε i : ℝ) * qInvSqrt L.carrier ^ (H.k i) *
        ((paramFibreCode (H.code i)).volL L (Fin.append c (Fin.append ![Quotient.out d] a))
          Fin.elim0).toReal) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hlt : vL L.carrier (u i) < vL L.carrier (a i₀) :=
        lt_of_le_of_lt (hj₀ (some i) (Finset.mem_univ _)) hi₀
      rw [(hu i).2.2 (Quotient.out d) a ⟨i₀, hlt⟩]
      simp
    rw [hsum, Complex.ofReal_zero, zero_mul]
  simp_rw [hz]
  exact finsum_zero

end AllSupport

/-! ### Part 2: Multi-parameter local constancy of `H.loc L ψ c` -/

section ParamCodeConstancy

open private weightSpec weightSpec_downward weightSpec_model weightSpec_local ambientForm realize_rv
  nonzeroRV FormWitness holds_inf isQF_iInf modelTuple realize_rvOne modelRV holds_nonzeroRV
  from SpecializingHK.PaperI.Section4.Jacobian
open private holds_le ptValue ptValue_rv ptValue_rvOne ptValue_var ptValue_vfSub holds_not
  holds_imp holds_relabel from SpecializingHK.PaperI.Section4.Transfer
open private valueL_relabel from SpecializingHK.PaperIII.Section3.Fn
open private holds_qf_embedding isHenselian_range_of_hen00
  from SpecializingHK.PaperIII.Section3.Bridge
open ACVFQE.Models.ConcreteValued

private abbrev Param (p : ℕ) := Fin p ⊕ Fin 0
private abbrev VF1 := Fin 1 ⊕ Fin 0
private abbrev RadiusParamsP (p : ℕ) := Param p ⊕ VF1
private abbrev ConstVarsP (p k m : ℕ) := (RadiusParamsP p ⊕ (Fin k ⊕ Fin m)) ⊕ (Fin k ⊕ Fin 0)

private def leftConstVarsP {p k m : ℕ} : Param p ⊕ (Fin k ⊕ Fin m) → ConstVarsP p k m :=
  Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr)

private def rightConstVarsP {p k m : ℕ} : Param p ⊕ (Fin k ⊕ Fin m) → ConstVarsP p k m :=
  Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl)
    (Sum.elim (Sum.inr ∘ Sum.inl) (Sum.inl ∘ Sum.inr ∘ Sum.inr))

private def nonzeroFormulaP {α : Type} (i : α) : LRVpt.Formula α :=
  ∼ ((PtTerm.rv (Term.var i)).equal PtTerm.rvZero)

private theorem nonzeroFormulaP_isQF {α : Type} (i : α) : (nonzeroFormulaP i).IsQF :=
  (BoundedFormula.IsAtomic.equal _ _).isQF.not

private def closeFormulaP (p k m : ℕ) : LRVpt.Formula (ConstVarsP p k m) :=
  Formula.iInf fun i : Fin k =>
    ∼ (PtTerm.le
      (PtTerm.rv (PtTerm.vfSub (Term.var (.inl (.inr (.inl i)))) (Term.var (.inr (.inl i)))))
      (PtTerm.rv (Term.var (.inl (.inl (.inr (.inl 0)))))))

private def constBodyP {p k : ℕ} (c : VFCode p 0 k) : LRVpt.Formula (ConstVarsP p k c.m) :=
  let l := c.dom.relabel leftConstVarsP
  let r := c.dom.relabel rightConstVarsP
  (closeFormulaP p k c.m).imp
    ((l.imp r) ⊓ ((r.imp l) ⊓
      l.imp (weightSpec c.form c.form leftConstVarsP rightConstVarsP PtTerm.rvOne)))

private def atRadiusP {p k : ℕ} (c : VFCode p 0 k) : LRVpt.Formula (RadiusParamsP p) :=
  allT (allT (constBodyP c))

private def hasRadiusP {p k : ℕ} (c : VFCode p 0 k) : LRVpt.Formula (Param p) :=
  exT (nonzeroFormulaP (.inr (.inl 0)) ⊓ atRadiusP c)

private theorem closeFormulaP_isQF (p k m : ℕ) : (closeFormulaP p k m).IsQF :=
  isQF_iInf _ fun _ => (BoundedFormula.IsAtomic.rel _ _).isQF.not

private theorem atRadiusP_downward {p k : ℕ} (c : VFCode p 0 k) (hc : c.IsQF) :
    Downward (atRadiusP c) := by
  unfold atRadiusP constBodyP
  let hl := isQF_relabel hc.1 (@leftConstVarsP p k c.m)
  let hr := isQF_relabel hc.1 (@rightConstVarsP p k c.m)
  exact ((Downward.imp_of_isQF (closeFormulaP_isQF p k c.m)
    ((downward_of_isQF (hl.imp hr)).inf ((downward_of_isQF (hr.imp hl)).inf
      (Downward.imp_of_isQF hl (weightSpec_downward hc.2 hc.2 _ _ _))))).allT).allT

private theorem constBodyP_semantics {K : Type} [LRV.Structure K] {pt : K} {p k : ℕ}
    (c : VFCode p 0 k) (s : RadiusParamsP p → K)
    (x x' : Fin k → K) (t : Fin c.m → K) :
    let v := Sum.elim (Sum.elim s (Sum.elim x t)) (Sum.elim x' Fin.elim0)
    Holds pt (constBodyP c) v ↔
      (Holds pt (closeFormulaP p k c.m) v →
        (Holds pt c.dom (Sum.elim (s ∘ Sum.inl) (Sum.elim x t)) ↔
          Holds pt c.dom (Sum.elim (s ∘ Sum.inl) (Sum.elim x' t))) ∧
        (Holds pt c.dom (Sum.elim (s ∘ Sum.inl) (Sum.elim x t)) →
          Holds pt (weightSpec c.form c.form leftConstVarsP rightConstVarsP PtTerm.rvOne) v)) := by
  dsimp only
  let v := Sum.elim (Sum.elim s (Sum.elim x t)) (Sum.elim x' Fin.elim0)
  have hl : v ∘ leftConstVarsP = Sum.elim (s ∘ Sum.inl) (Sum.elim x t) := by
    funext i; cases i <;> rfl
  have hr : v ∘ rightConstVarsP = Sum.elim (s ∘ Sum.inl) (Sum.elim x' t) := by
    funext i; rcases i with i | (i | i) <;> rfl
  change Holds pt (constBodyP c) v ↔ _
  simp only [constBodyP, holds_imp, holds_inf, holds_relabel, hl, hr]
  tauto

private theorem holds_closeFormulaP {K : Type} [LRV.Structure K] {pt : K} {p k m : ℕ}
    (s : RadiusParamsP p → K) (x x' : Fin k → K) (t : Fin m → K) :
    Holds pt (closeFormulaP p k m) (Sum.elim (Sum.elim s (Sum.elim x t)) (Sum.elim x' Fin.elim0)) ↔
      ∀ i, ¬iLe (iRv (iVFAdd (x i) (iVFNeg (x' i)))) (iRv (s (.inr (.inl 0)))) := by
  unfold closeFormulaP
  refine (Formula.realize_iInf (M := Pointed K pt)).trans ?_
  refine forall_congr' fun i => ?_
  change Holds pt (∼ _) _ ↔ _
  simp only [holds_not, holds_le, ptValue_rv, ptValue_vfSub, ptValue_var, Sum.elim_inl, Sum.elim_inr]

private theorem local_nonzeroFormulaP (L : PointedLocalField) {α : Type} (a : α → L.K)
    (i : α) (x : L.carrier) (hx : a i = Sum.inl x) :
    Holds L.pt (nonzeroFormulaP i) a ↔ x ≠ 0 := by
  change Holds L.pt (nonzeroRV (PtTerm.rv (Term.var i))) a ↔ _
  rw [holds_nonzeroRV, realize_rv, Term.realize_var]
  change (iRv (a i) ≠ iRVZero) ↔ _
  rw [hx, rvMap_eq, rvZero_eq]
  by_cases hx0 : x = 0 <;> simp [RVCalc.rv, hx0]

private theorem model_nonzeroFormulaP {M α : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (pt : M) (a : α → M) (i : α) (x : VF M) (hx : a i = x.val) :
    Holds pt (nonzeroFormulaP i) a ↔ x ≠ 0 := by
  change Holds pt (nonzeroRV (PtTerm.rv (Term.var i))) a ↔ _
  rw [holds_nonzeroRV, realize_rv, Term.realize_var]
  change (iRv (a i) ≠ iRVZero) ↔ _
  rw [hx]
  exact not_congr (CanonicalRV.encodedRv_zero_iff x)

private theorem local_atRadiusP {p k : ℕ} (c : VFCode p 0 k)
    (L : PointedLocalField) (b : Fin p → L.carrier) (r : L.carrier)
    (h : Holds L.pt (atRadiusP c) (Sum.elim (L.assign b Fin.elim0) (L.assign ![r] Fin.elim0)))
    (x x' : Fin k → L.carrier) (hx : ∀ i, vL L.carrier (x i - x' i) < vL L.carrier r)
    (t : Fin c.m → L.RV) :
    (x ∈ c.fibreL L b Fin.elim0 t ↔ x' ∈ c.fibreL L b Fin.elim0 t) ∧
    (x ∈ c.fibreL L b Fin.elim0 t →
      c.formL L b Fin.elim0 x t = c.formL L b Fin.elim0 x' t) := by
  let s := Sum.elim (L.assign b Fin.elim0) (L.assign ![r] Fin.elim0)
  let a := Sum.elim (Sum.elim s (L.assign x t)) (L.assign x' Fin.elim0)
  have ha : a =
      Sum.elim (Sum.elim s (Sum.elim (Sum.inl ∘ x) (Sum.inr ∘ t)))
        (Sum.elim (Sum.inl ∘ x') Fin.elim0) := by
    funext u
    rcases u with _ | j | j
    · rfl
    · rfl
    · exact j.elim0
  have hbody : Holds L.pt (constBodyP c) a :=
    (PointedLocalField.holds_allT L _ _).mp
      ((PointedLocalField.holds_allT L _ _).mp h x t) x' Fin.elim0
  have hclose : Holds L.pt (closeFormulaP p k c.m) a := by
    rw [ha]
    apply (holds_closeFormulaP (pt := L.pt) s (Sum.inl ∘ x) (Sum.inl ∘ x') (Sum.inr ∘ t)).mpr
    intro i
    change ¬ iLe (iRv (iVFAdd (Sum.inl (x i)) (iVFNeg (Sum.inl (x' i))))) (iRv (Sum.inl r))
    rw [vfNeg_eq, vfAdd_eq, rvMap_eq, rvMap_eq, le_inr, RVCalc.vrv_rv, RVCalc.vrv_rv, ← sub_eq_add_neg]
    exact not_le.mpr (hx i)
  have hc := (constBodyP_semantics (pt := L.pt) c s (Sum.inl ∘ x) (Sum.inl ∘ x') (Sum.inr ∘ t)).mp
    (ha ▸ hbody) (ha ▸ hclose)
  refine ⟨hc.1, fun hxmem => ?_⟩
  have hw := hc.2 hxmem
  have hj : PtTerm.rvOne.realize (M := Pointed L.K L.pt) a = Sum.inr (rvL L.carrier (1 : L.carrier)) := by
    change ptValue L.pt a PtTerm.rvOne = _
    rw [ptValue_rvOne, rvOne_eq]
    have hrv : rvL L.carrier (1 : L.carrier) = some 1 :=
      ACVFQE.Models.ConcreteValued.rv_one (vL L.carrier)
    exact congrArg (Sum.inr : L.RV → L.K) hrv.symm
  have he := (weightSpec_local L c.form c.form leftConstVarsP rightConstVarsP PtTerm.rvOne
    a 1 one_ne_zero hj (ha.symm ▸ hw)).2
  have hl : a ∘ leftConstVarsP = c.assignL L b Fin.elim0 x t := by
    funext i; rcases i with i | (i | i) <;> rfl
  have hr : a ∘ rightConstVarsP = c.assignL L b Fin.elim0 x' t := by
    funext i; rcases i with i | (i | i) <;> rfl
  rw [hl, hr, ordZ_one, Int.cast_zero, WithTop.coe_zero, add_zero] at he
  exact he

private theorem paramFibreCode_volL_congrP {p n k : ℕ} (c : VFCode p 0 (n + k)) (hc : c.IsQF)
    (L : PointedLocalField) (b : Fin p → L.carrier) (r : L.carrier)
    (h : Holds L.pt (atRadiusP c) (Sum.elim (L.assign b Fin.elim0) (L.assign ![r] Fin.elim0)))
    (x x' : Fin n → L.carrier) (hx : ∀ i, vL L.carrier (x i - x' i) < vL L.carrier r)
    (hr : r ≠ 0) :
    (paramFibreCode c).volL L (Fin.append b x) Fin.elim0 =
      (paramFibreCode c).volL L (Fin.append b x') Fin.elim0 := by
  unfold VFCode.volL
  apply tsum_congr
  intro t
  have assignFibre (u : Fin n → L.carrier) (y : Fin k → L.carrier) :
      (paramFibreCode c).assignL L (Fin.append b u) Fin.elim0 y t ∘
        paramFibreVars p n k c.m = c.assignL L b Fin.elim0 (Fin.append u y) t := by
    funext v
    rcases v with (i | i) | (i | i)
    · simp [VFCode.assignL, paramFibreVars, PointedLocalField.assign, mixedAssign]
    · exact i.elim0
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
        simp [VFCode.assignL, paramFibreVars, PointedLocalField.assign, mixedAssign]
    · rfl
  have hb (y : Fin k → L.carrier) :=
    local_atRadiusP c L b r h (Fin.append x y) (Fin.append x' y) (fun i => by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [Fin.append_left] using hx j
      · simp only [Fin.append_right, sub_self, map_zero]
        exact lt_of_le_of_ne zero_le (Ne.symm ((Valuation.ne_zero_iff _).mpr hr))) t
  have hm (u : Fin n → L.carrier) (y : Fin k → L.carrier) :
      y ∈ (paramFibreCode c).fibreL L (Fin.append b u) Fin.elim0 t ↔
        Fin.append u y ∈ c.fibreL L b Fin.elim0 t := by
    change (c.dom.relabel (paramFibreVars p n k c.m)).Realize (M := Pointed L.K L.pt)
        ((paramFibreCode c).assignL L (Fin.append b u) Fin.elim0 y t) ↔ _
    rw [Formula.realize_relabel, assignFibre]
    rfl
  have hset : (paramFibreCode c).fibreL L (Fin.append b x) Fin.elim0 t =
      (paramFibreCode c).fibreL L (Fin.append b x') Fin.elim0 t :=
    Set.ext fun y => (hm x y).trans ((hb y).1.trans (hm x' y).symm)
  rw [hset]
  apply setLIntegral_congr_fun
  · exact borel L (paramFibreCode c).dom
      (hc.1.relabel (Sum.inl ∘ paramFibreVars p n k c.m)) _ _ _
  · intro y hy
    have hform (u : Fin n → L.carrier) :
        (paramFibreCode c).formL L (Fin.append b u) Fin.elim0 y t =
          c.formL L b Fin.elim0 (Fin.append u y) t := by
      change ∑ i, ((c.form.pres i).relabel (paramFibreVars p n k c.m)).valueL L
        ((paramFibreCode c).assignL L (Fin.append b u) Fin.elim0 y t) =
          ∑ i, (c.form.pres i).valueL L (c.assignL L b Fin.elim0 (Fin.append u y) t)
      simp_rw [valueL_relabel, assignFibre]
    dsimp only
    rw [hform, hform, (hb y).2 ((hm x y).mp (hset.symm ▸ hy))]

private theorem ambient_atRadiusP {p k : ℕ} (c : VFCode p 0 k) (R : HenRealization)
    (b : Fin p → VF R.M) (X : DiamondCategory.VFObject (R.S.base : Set R.M) k)
    (hX : c.Realizes R (vfAssign b)
      (Corollary727.forgetMVF R.S.toGammaGroundContext R.hc X)) :
    ∃ r : VF R.M, r ≠ 0 ∧ r.val ∈ R.S.base ∧
      Holds R.ϖ (atRadiusP c) (Sum.elim (vfAssign b) (vfAssign ![r])) := by
  let S := fourierSetting R.hc R.S
  obtain ⟨δ, hδ, -, hclose⟩ := obj_uniform_radius (S := S) X
  obtain ⟨r, hr, hrS, _, hrv⟩ := S.exists_point_above δ hδ
  refine ⟨r, hr, hrS, ?_⟩
  let s := Sum.elim (vfAssign b) (vfAssign ![r])
  refine (holds_allT R.ϖ _ s).mpr (fun u hu => (holds_allT R.ϖ _ _).mpr (fun u' hu' => ?_))
  let x := (modelTuple R.M k c.m).symm ⟨u, hu⟩
  let x' := (modelTuple R.M k 0).symm ⟨u', hu'⟩
  have hxu : mixedValues x = u := congrArg Subtype.val
    ((modelTuple R.M k c.m).apply_symm_apply ⟨u, hu⟩)
  have hxu' : mixedValues x' = u' := congrArg Subtype.val
    ((modelTuple R.M k 0).apply_symm_apply ⟨u', hu'⟩)
  rw [← hxu, ← hxu']
  let a := Sum.elim (Sum.elim s (mixedValues x)) (mixedValues x')
  change Holds R.ϖ (constBodyP c) a
  have h00 : a = Sum.elim (Sum.elim s (Sum.elim (fun i => (x.1 i).val) (fun i => (x.2 i).val)))
      (Sum.elim (fun i => (x'.1 i).val) Fin.elim0) := by
    funext i
    rcases i with i | (i | i)
    · rfl
    · rfl
    · exact i.elim0
  rw [h00]
  refine (constBodyP_semantics c s _ _ _).mpr (fun hx => ?_)
  have hrad : Congruent (fun _ => δ) x.1 x'.1 := fun i => by
    have hi := (holds_closeFormulaP (pt := R.ϖ) s (fun i => (x.1 i).val)
      (fun i => (x'.1 i).val) (fun i => (x.2 i).val)).mp hx i
    change ¬ iLe (iRv ((x.1 i - x'.1 i).val)) (iRv r.val) at hi
    exact hrv.trans ((vlt_iff r _).mpr ((FourierSection4.Bdd.v_lt_iff_not_iLe _ _).mpr hi))
  let t := fun i => x.2 (Fin.cast hX.arity i)
  have hforms := hclose x.1 x'.1 hrad t
  let v := Sum.elim (Sum.elim s (Sum.elim (fun i => (x.1 i).val) (fun i => (x.2 i).val)))
      (Sum.elim (fun i => (x'.1 i).val) Fin.elim0)
  have hl : v ∘ leftConstVarsP = Sum.elim (vfAssign b) (mixedValues x) := by
    funext i; rcases i with i | (i | i) <;> rfl
  have hright : v ∘ rightConstVarsP =
      Sum.elim (vfAssign b) (mixedValues (x'.1, x.2)) := by
    funext i; rcases i with i | (i | i) <;> rfl
  have hleftDOM (x₀ : Fin k → VF R.M) :
      Holds R.ϖ c.dom (Sum.elim (vfAssign b) (mixedValues (x₀, x.2))) ↔
        (x₀, t) ∈ X.carrier.carrier := (hX.dom x₀ x.2).symm
  refine ⟨(hleftDOM x.1).trans (hforms.1.trans (hleftDOM x'.1).symm), fun hdom => ?_⟩
  let hxL := (hleftDOM x.1).mp hdom
  let hxR := hforms.1.mp hxL
  let W := Corollary727.forgetMVF R.S.toGammaGroundContext R.hc X
  obtain ⟨u1, g1, hf1, hp1, he1⟩ := ambientForm R _ W hX ⟨(x.1, t), hxL⟩
  obtain ⟨u2, g2, hf2, hp2, he2⟩ := ambientForm R _ W hX ⟨(x'.1, t), hxR⟩
  have ht (i : Fin c.m) : t (Fin.cast hX.arity.symm i) = x.2 i := by dsimp [t]
  have hω : gammaGroundFormValue W.form ⟨(x.1, t), hxL⟩ =
      gammaGroundFormValue W.form ⟨(x'.1, t), hxR⟩ := hforms.2 hxL hxR
  have hj : PtTerm.rvOne.realize (M := Pointed R.M R.ϖ) v = (CanonicalRV.encodedRv (1 : VF R.M)).val := by
    exact (realize_rvOne (modelRV R.M) R.ϖ v).trans (by
      change (1 : CanonicalRV.RVSort R.M).val = _
      rw [RVOperations.rv_one])
  refine weightSpec_model R.ϖ c.form c.form leftConstVarsP rightConstVarsP PtTerm.rvOne v 1 hj u1 u2
    ?_ ?_ g1 g2 hp1 hp2 ?_
  · rw [hl]
    change FormWitness R.ϖ c.form
      (Sum.elim (vfAssign b) (Sum.elim (fun i => (x.1 i).val) (fun i => (x.2 i).val))) Subtype.val u1
    simpa only [ht] using hf1
  · rw [hright]
    change FormWitness R.ϖ c.form
      (Sum.elim (vfAssign b) (Sum.elim (fun i => (x'.1 i).val) (fun i => (x.2 i).val))) Subtype.val u2
    simpa only [ht] using hf2
  · rw [map_one, mul_one, ← he1, ← he2, hω]

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)

include hU hS in
theorem eventually_param_code_radius {p k : ℕ}
    (γ : LRVpt.Formula (Fin p ⊕ Fin 0)) (hγ : γ.IsQF)
    (c : VFCode p 0 k) (hcq : c.IsQF)
    (hX : ∀ (b : Fin p → VF M), Holds ϖ γ (vfAssign b) →
      ∀ (V : PaperBase M), S.base ≤ V.base → (∀ j, (b j).val ∈ V.base) →
      ∃ X : DiamondCategory.VFObject (V.base : Set M) k,
        c.RealizesIn hc V.toGammaGroundContext.base ϖ (vfAssign b)
          (Corollary727.forgetMVF V.toGammaGroundContext hc X)) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ b : Fin p → L.carrier,
      L.HoldsAt γ b Fin.elim0 →
        ∃ r : L.carrier, r ≠ 0 ∧ Holds L.pt (atRadiusP c)
          (Sum.elim (L.assign b Fin.elim0) (L.assign ![r] Fin.elim0)) := by
  let P : LocalProperty p 0 := fun L u v =>
    ∃ r : L.carrier, r ≠ 0 ∧ Holds L.pt (atRadiusP c)
      (Sum.elim (L.assign u v) (L.assign ![r] Fin.elim0))
  obtain ⟨N, hN⟩ := certified_eventually P γ (by
    intro K _ ϖK hK _ s hs hγs
    obtain ⟨K₀, _, ϖ₀, eK, s₀, hcount, hK₀, _, heKs, heKform⟩ :=
      exists_countable_elementary ϖK hK s
    have : Countable K₀ := hcount
    have hγ₀ : Holds ϖ₀ γ s₀ := (heKform γ s₀).mpr (heKs.symm ▸ hγs)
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
    let B : LRV.Substructure M := f.toHom.range
    have hB := isHenselian_range_of_hen00 ((modelsTheory_HEN0_iff ϖ₀).mp hK₀).1 f
    have hsmall : Cardinal.mk B < S.κ := by
      have hcard : Cardinal.mk B = Cardinal.mk K₀ := Cardinal.mk_congr f.equivRange.toEquiv.symm
      rw [hcard]
      exact (Cardinal.mk_le_aleph0_iff.mpr hcount).trans_lt S.uncountable
    let S₀ : PaperBase M := SpecializingHK.PaperI.Section3.PaperBase.ofHenselian hc S.model00
      S.κ S.uncountable S.saturated S.homogeneous B hsmall hB
    let R : HenRealization :=
      { M := M, hc := hc, S := S₀, hens := hB, ϖ := ϖ, mem := ⟨ϖ₀, hfϖ⟩
        point := ((modelsTheory_ACVFpt_iff ϖ).mp hU).2.2
        charZero := inferInstance, G := ModelValueGroup M, hv := modelValued_compatible }
    let e₀ : K₀ ≃[LRV] R.base := f.equivRange
    let b : Fin p → VF M := fun j => ⟨f (s₀ (.inl j)), (map_iVF f _).mpr (hs₀.1 j)⟩
    have hfvf : f ∘ s₀ = vfAssign b := by
      funext i; rcases i with i | i; rfl; exact i.elim0
    have hγb : Holds ϖ γ (vfAssign b) := by
      rw [← hfvf]; exact (holds_qf_embedding f hfϖ hγ s₀).mpr hγ₀
    have hsub : S.base ≤ R.S.base := hS.symm ▸ R.dcl_point_le
    have hbB (j : Fin p) : (b j).val ∈ R.S.base := ⟨s₀ (.inl j), rfl⟩
    obtain ⟨X, hreal⟩ := hX b hγb R.S hsub hbB
    obtain ⟨r, hr, hrB, hrad⟩ := ambient_atRadiusP c R b X hreal
    let a := e₀ ∘ s₀
    let u : VF1 → R.base := Sum.elim (fun _ => ⟨r.val, hrB⟩) Fin.elim0
    have had : Subtype.val ∘ a = vfAssign b := hfvf
    have hud : Subtype.val ∘ u = vfAssign ![r] := by
      funext i; rcases i with i | i
      · rw [Subsingleton.elim i 0]; rfl
      · exact i.elim0
    have hassign : Subtype.val ∘ Sum.elim a u = Sum.elim (vfAssign b) (vfAssign ![r]) := by
      funext i; rcases i with i | i
      · exact congrFun had i
      · exact congrFun hud i
    have hsoru : IsSorted u :=
      ⟨fun _ => (map_iVF R.S.base.subtype _).mp r.property, fun i => i.elim0⟩
    have hbody : Holds R.basePt (hasRadiusP c) a := by
      refine (holds_exT R.basePt _ a).mpr ⟨u, hsoru, holds_inf.mpr ⟨?_, ?_⟩⟩
      · apply R.holds_base_of_downward (downward_of_isQF (nonzeroFormulaP_isQF _))
        rw [hassign]
        exact (model_nonzeroFormulaP R.ϖ (Sum.elim (vfAssign b) (vfAssign ![r]))
          (.inr (.inl 0)) r rfl).mpr hr
      · apply R.holds_base_of_downward (atRadiusP_downward c hcq)
        rw [hassign]
        exact hrad
    have he₀ϖ : e₀ ϖ₀ = R.basePt := Subtype.ext ((Embedding.equivRange_apply f ϖ₀).trans hfϖ)
    have hΘ : Holds ϖ₀ (hasRadiusP c) s₀ := (holds_equiv e₀ _ s₀).mp (he₀ϖ.symm ▸ hbody)
    refine ⟨hasRadiusP c, ?_, heKs ▸ (heKform _ _).mp hΘ⟩
    intro L uL vL h
    obtain ⟨r, z, hr⟩ := (PointedLocalField.holds_exT L _ _).mp h
    obtain ⟨h0, hc⟩ := holds_inf.mp hr
    have hr' : r 0 ≠ 0 := (local_nonzeroFormulaP L (Sum.elim (L.assign uL vL) (L.assign r z))
      (.inr (.inl 0)) (r 0) rfl).mp h0
    have hv : r = ![r 0] := funext fun i => by rw [Subsingleton.elim i 0]; rfl
    have hz : z = Fin.elim0 := funext fun i => i.elim0
    exact ⟨r 0, hr', hv ▸ hz ▸ hc⟩)
  exact ⟨N, fun L hL b hbL => hN L hL b Fin.elim0 hbL⟩

include hU hS in
theorem family_loc_constancy {m n : ℕ} (γ : LRVpt.Formula (Fin m ⊕ Fin 0)) (hγ : γ.IsQF)
    (f : (c : Fin m → VF M) → IFn ((fourierSetting hc S).extendVF c) n) (H : KCCFamily m n)
    (hH : ∀ c, Holds ϖ γ (vfAssign c) → H.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c) (f c)) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ c : Fin m → L.carrier,
      L.HoldsAt γ c Fin.elim0 →
        ∃ r : L.carrier, r ≠ 0 ∧ ∀ (ψ : AddChar L.carrier ℂ) (x x' : Fin n → L.carrier),
          (∀ i, vL L.carrier (x i - x' i) < vL L.carrier r) →
          H.loc L ψ c x = H.loc L ψ c x' := by
  have hN (i : Fin H.r) := eventually_param_code_radius hc ϖ hU S hS γ hγ (H.code i) (H.qf i)
    (fun b hb V hV hbV => by
      obtain ⟨X, _, _, _, hreal⟩ := hH b hb
      have hsub : (((fourierSetting hc S).extendVF b).C.base : Set M) ⊆ (V.base : Set M) :=
        extendVF_fourierSetting_le hc S (V := fourierSetting hc V) hV b hbV
      exact ⟨Bounded.extObj hsub (X i), hreal i V.toGammaGroundContext hsub⟩)
  choose N hN using hN
  refine ⟨Finset.univ.sup N, fun L hL c hcL => ?_⟩
  have hi (i : Fin H.r) := hN i L
    ((Finset.le_sup (f := N) (Finset.mem_univ i)).trans_lt hL) c hcL
  choose r hr using hi
  let R : Option (Fin H.r) → L.carrier := fun o => o.elim 1 r
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ
    (fun o => vL L.carrier (R o)) ⟨none, Finset.mem_univ _⟩
  have hR : R j ≠ 0 := by cases j with
    | none => exact one_ne_zero
    | some i => exact (hr i).1
  refine ⟨R j, hR, fun ψ x x' hx => ?_⟩
  unfold KCCFamily.loc
  congr 1
  funext d
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  have hrj : vL L.carrier (R j) ≤ vL L.carrier (r i) := hj (some i) (Finset.mem_univ _)
  have hab (l : Fin (1 + n)) :
      vL L.carrier (Fin.append ![Quotient.out d] x l - Fin.append ![Quotient.out d] x' l) <
        vL L.carrier (r i) := by
    refine Fin.addCases (fun _ => ?_) (fun a => ?_) l
    · simp only [Fin.append_left, sub_self, map_zero]
      exact lt_of_le_of_ne zero_le (Ne.symm ((Valuation.ne_zero_iff _).mpr (hr i).1))
    · simpa only [Fin.append_right] using (hx a).trans_le hrj
  rw [paramFibreCode_volL_congrP _ (H.qf i) L c (r i) (hr i).2 _ _ hab (hr i).1]

end ParamCodeConstancy

/-! ### Part 3: Proposition 3.6 (1) for definable families -/

section Proposition361

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)

include hU hS in
/-- **Proposition 3.6 (1) for definable families** (proved). -/
theorem proposition_3_6_1_family_aux {m n : ℕ} (γ : LRVpt.Formula (Fin m ⊕ Fin 0)) (hγ : γ.IsQF)
    (f : (c : Fin m → VF M) → IFn ((fourierSetting hc S).extendVF c) n) (H : KCCFamily m n)
    (hH : ∀ c, Holds ϖ γ (vfAssign c) → H.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c) (f c)) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier, ∀ c : Fin m → L.carrier,
      L.HoldsAt γ c Fin.elim0 → IsSchwartzBruhat L.carrier (H.loc L ψ c) := by
  obtain ⟨N_supp, hN_supp⟩ := kccFamilyAllSupportRadius_eventually hc ϖ hU S hS γ hγ f H hH
  obtain ⟨N_const, hN_const⟩ := family_loc_constancy hc ϖ hU S hS γ hγ f H hH
  refine ⟨max N_supp N_const, fun L hL ψ _ c hcL => ?_⟩
  obtain ⟨u, hu_ne, _, hu⟩ := hN_supp L ((le_max_left _ _).trans_lt hL) c hcL
  obtain ⟨r, hr_ne, hr⟩ := hN_const L ((le_max_right _ _).trans_lt hL) c hcL
  let γ₁ : ℤ := ordZ L.carrier u - 1
  let γ₂ : ℤ := ordZ L.carrier r
  refine isSchwartzBruhat_of_vanish_const L.carrier γ₁ γ₂ ?_ ?_
  · intro a ⟨i, hi⟩
    apply hu ψ a ⟨i, ?_⟩
    refine not_le.mp fun hle => hi ?_
    have hmem : a i ∈ fracIdeal L.carrier (ordZ L.carrier u) := (mem_fracIdeal_ordZ_iff hu_ne (a i)).mpr hle
    refine (lt_ord_iff_add_one_le_ord L.carrier γ₁ (a i)).mpr ?_
    rw [show γ₁ + 1 = ordZ L.carrier u by omega]
    exact hmem
  · intro a b hb
    apply hr ψ (a + b) a
    intro i
    simp only [Pi.add_apply, add_sub_cancel_left]
    by_cases hbi : b i = 0
    · rw [hbi, map_zero]
      exact lt_of_le_of_ne zero_le (Ne.symm ((Valuation.ne_zero_iff _).mpr hr_ne))
    · have hi := hb i
      rw [ord_of_ne_zero hbi, WithTop.coe_lt_coe] at hi
      exact (vL_lt_iff hbi hr_ne).mpr hi

end Proposition361

end SpecializingHK.PaperIII.Section3.FamilyKCCAux
