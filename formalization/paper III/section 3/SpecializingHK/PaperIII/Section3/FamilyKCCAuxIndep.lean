import SpecializingHK.PaperIII.Section3.SchwartzFamilies

/-!
# Auxiliary lemmas for `FamilyKCC`: independence, slices, addition, and Proposition 3.7 witness independence

Proves:
* `KCCFamily.RepresentsAt.baseChange`: base-change monotonicity of `RepresentsAt`;
* `KCCFamily.zero` and `KCCFamily.add`: the empty family (representing `0`) and concatenated family (representing `f + g`);
* `family_finite_support_eventually`: uniform ball bound `j : ℤ` and finite quotient support from
  `kccFamilySupportRadius_eventually`;
* `family_diff_ooInv_eventually`: `𝒪`-invariance of `familyCoeff H - familyCoeff H'` when both represent `f c`;
* `proposition_3_5_family_indep_aux`, `proposition_3_5_family_slices_aux`, `proposition_3_5_family_add_aux`,
  and `proposition_3_7_witness_indep_aux`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section2 (VF)
open DiamondIntegral.Section3 DiamondIntegral.Section6 DiamondIntegral.Section7
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd FourierSection5.Bdd

namespace SpecializingHK.PaperIII.Section3.FamilyKCCAux

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5
open SpecializingHK.PaperII.Section5 (Psi fracIdeal lt_ord_iff_add_one_le_ord)
open SpecializingHK.PaperII.Section5.CertificateCodes
open SpecializingHK.PaperIII.Section3.SchwartzAux
open SpecializingHK.PaperIII.Section3.SchwartzFamiliesAux

/-! ### Base change, zero family, and additive concatenation of `KCCFamily` -/

section FamilyOps

/-- The empty `KCCFamily` (representing `0`). -/
def zeroFamily (p n : ℕ) : KCCFamily p n where
  r := 0
  k := Fin.elim0
  ε := Fin.elim0
  hε := fun i => i.elim0
  code := fun i => i.elim0
  qf := fun i => i.elim0

theorem zeroFamily_loc {p n : ℕ} (L : PointedLocalField) (ψ : AddChar L.carrier ℂ)
    (c : Fin p → L.carrier) (a : Fin n → L.carrier) :
    (zeroFamily p n).loc L ψ c a = 0 := by
  unfold KCCFamily.loc zeroFamily
  simp

private def addCode {p n : ℕ} (H G : KCCFamily p n) :
    (s : Fin H.r ⊕ Fin G.r) → VFCode p 0 ((1 + n) + Sum.elim H.k G.k s)
  | Sum.inl i => H.code i
  | Sum.inr j => G.code j

/-- Concatenation of two `KCCFamily`s, representing the sum of the functions. -/
def addFamily {p n : ℕ} (H G : KCCFamily p n) : KCCFamily p n where
  r := H.r + G.r
  k i := Sum.elim H.k G.k (finSumFinEquiv.symm i)
  ε i := Sum.elim H.ε G.ε (finSumFinEquiv.symm i)
  hε i := by
    cases finSumFinEquiv.symm i with
    | inl j => exact H.hε j
    | inr j => exact G.hε j
  code i := addCode H G (finSumFinEquiv.symm i)
  qf i := by
    have hsum : ∀ s : Fin H.r ⊕ Fin G.r, (addCode H G s).IsQF := by
      rintro (j | j)
      · exact H.qf j
      · exact G.qf j
    exact hsum (finSumFinEquiv.symm i)

theorem addFamily_coeff {p n : ℕ} (H G : KCCFamily p n) (L : PointedLocalField)
    (c : Fin p → L.carrier) (d : L.carrier) (a : Fin n → L.carrier) :
    familyCoeff (addFamily H G) L c d a = familyCoeff H L c d a + familyCoeff G L c d a := by
  unfold familyCoeff addFamily
  dsimp only
  rw [sum_finSumFinEquiv (f := fun s : Fin H.r ⊕ Fin G.r =>
    ((Sum.elim H.ε G.ε s : ℤ) : ℝ) * qInvSqrt L.carrier ^ (Sum.elim H.k G.k s) *
      ((paramFibreCode (addCode H G s)).volL L (Fin.append c (Fin.append ![d] a)) Fin.elim0).toReal)]
  rfl

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M)

/-- Base change preserves `KCCFamily.RepresentsAt`. -/
theorem representsAt_baseChange {p n : ℕ} {H : KCCFamily p n} {z : Fin p → VF M}
    {T₁ T₂ : Setting M} (hsub : (T₁.C.base : Set M) ⊆ T₂.C.base) {f : IFn T₁ n}
    (hH : H.RepresentsAt hc ϖ z T₁ f) :
    H.RepresentsAt hc ϖ z T₂ (ifnBc hsub f) := by
  obtain ⟨X, F, hF, hrep, hreal⟩ := hH
  refine ⟨fun i => Bounded.extObj hsub (X i), irepBc hsub F, ?_, ?_, ?_⟩
  · rw [← hF, ifnBc_mk]
  · change funBc T₁ T₂ hsub F.1 = _
    rw [hrep, funBc_signedRep]
  · intro i C hC
    rw [Bounded.extObj_comp]
    exact hreal i C (hsub.trans hC)

/-- `zeroFamily` represents `0` over any setting `T`. -/
theorem zeroFamily_representsAt {p n : ℕ} (z : Fin p → VF M) (T : Setting M) :
    (zeroFamily p n).RepresentsAt hc ϖ z T 0 := by
  refine ⟨fun i => i.elim0, 0, rfl, ?_, fun i => i.elim0⟩
  change (0 : T.Fun (1 + n)) = Quotient.mk _ (signedRep (zeroFamily p n).k (zeroFamily p n).ε (fun i => i.elim0))
  refine Setting.Fun.ext fun a => ?_
  change (0 : Bounded.KRCD T.hc (ModelValueGroup M) (Bounded.adjoinPt (T.C.base : Set M) a)) = _
  change 0 = ((signedRep _ _ _).pos.map _).sum - ((signedRep _ _ _).neg.map _).sum
  rw [signedRep_sum _ _ _ (zeroFamily p n).hε]
  simp [zeroFamily]

/-- `addFamily H G` represents `f + g` whenever `H` represents `f` and `G` represents `g`. -/
theorem addFamily_representsAt {p n : ℕ} {H G : KCCFamily p n} {z : Fin p → VF M} {T : Setting M}
    {f g : IFn T n}
    (hH : H.RepresentsAt hc ϖ z T f) (hG : G.RepresentsAt hc ϖ z T g) :
    (addFamily H G).RepresentsAt hc ϖ z T (f + g) := by
  obtain ⟨XH, FH, hFH, hrepH, hrealH⟩ := hH
  obtain ⟨XG, FG, hFG, hrepG, hrealG⟩ := hG
  let XSum : (s : Fin H.r ⊕ Fin G.r) →
      DiamondCategory.VFObject (T.C.base : Set M) ((1 + n) + Sum.elim H.k G.k s)
    | Sum.inl i => XH i
    | Sum.inr j => XG j
  refine ⟨fun i => XSum (finSumFinEquiv.symm i), FH + FG, ?_, ?_, ?_⟩
  · rw [Submodule.Quotient.mk_add, hFH, hFG]
  · refine Setting.Fun.ext fun a => ?_
    change Setting.Fun.value T (FH.1 + FG.1) a = _
    rw [Setting.Fun.value_add, hrepH, hrepG]
    change (((signedRep H.k H.ε XH).pos.map _).sum - ((signedRep H.k H.ε XH).neg.map _).sum) +
        (((signedRep G.k G.ε XG).pos.map _).sum - ((signedRep G.k G.ε XG).neg.map _).sum) =
      ((signedRep (addFamily H G).k (addFamily H G).ε _).pos.map _).sum -
        ((signedRep (addFamily H G).k (addFamily H G).ε _).neg.map _).sum
    rw [signedRep_sum H.k H.ε XH H.hε, signedRep_sum G.k G.ε XG G.hε,
      signedRep_sum (addFamily H G).k (addFamily H G).ε _ (addFamily H G).hε]
    symm
    exact sum_finSumFinEquiv (f := fun s : Fin H.r ⊕ Fin G.r =>
      ((Sum.elim H.ε G.ε s : ℤ) : Bounded.KRCD T.hc (ModelValueGroup M) (Bounded.adjoinPt (T.C.base : Set M) a)) *
        Bounded.valueAt T.hc (ModelValueGroup M) (XSum s) a)
  · intro i C hC
    have hsum : ∀ s : Fin H.r ⊕ Fin G.r,
        (addCode H G s).RealizesIn hc C.base ϖ (vfAssign z)
          (Corollary727.forgetMVF C hc (Bounded.extObj hC (XSum s))) := by
      rintro (j | j)
      · exact hrealH j C hC
      · exact hrealG j C hC
    exact hsum (finSumFinEquiv.symm i)

end FamilyOps

/-! ### Uniform slice support, `𝒪`-invariance of differences, and independence -/

section Pointed

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)

include hU hS in
/-- Uniform support bound `j : ℤ` on the character coordinate and finiteness of quotient support. -/
theorem family_finite_support_eventually {m n : ℕ} (γ : LRVpt.Formula (Fin m ⊕ Fin 0)) (hγ : γ.IsQF)
    (f : (c : Fin m → VF M) → IFn ((fourierSetting hc S).extendVF c) n) (H : KCCFamily m n)
    (hH : ∀ c, Holds ϖ γ (vfAssign c) → H.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c) (f c)) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ c : Fin m → L.carrier, L.HoldsAt γ c Fin.elim0 →
      ∃ j : ℤ,
        (∀ (a : Fin n → L.carrier) (d : L.carrier), ¬ ((j : WithTop ℤ) < ord L.carrier d) →
          familyCoeff H L c d a = 0) ∧
        (∀ a : Fin n → L.carrier,
          (Function.support fun q : L.carrier ⧸ mmSub L.carrier =>
            familyCoeff H L c (Quotient.out q) a).Finite) := by
  obtain ⟨N, hN⟩ := kccFamilySupportRadius_eventually hc ϖ hU S hS γ hγ H.k H.code H.qf
    (fun c hcM V hV hcV i => by
      obtain ⟨X, _, _, _, hreal⟩ := hH c hcM
      have hsub : (((fourierSetting hc S).extendVF c).C.base : Set M) ⊆ (V.base : Set M) :=
        extendVF_fourierSetting_le hc S (V := fourierSetting hc V) hV c hcV
      exact ⟨Bounded.extObj hsub (X i), hreal i V.toGammaGroundContext hsub⟩)
  refine ⟨N, fun L hL c hcL => ?_⟩
  obtain ⟨u, hu_ne, _, hu⟩ := hN L hL c hcL
  let j : ℤ := ordZ L.carrier u - 1
  have hvan (a : Fin n → L.carrier) (d : L.carrier) (hd : ¬ ((j : WithTop ℤ) < ord L.carrier d)) :
      familyCoeff H L c d a = 0 := by
    have hlt : vL L.carrier u < vL L.carrier d := by
      refine not_le.mp fun hle => hd ?_
      have hmem : d ∈ fracIdeal L.carrier (ordZ L.carrier u) := (mem_fracIdeal_ordZ_iff hu_ne d).mpr hle
      refine (lt_ord_iff_add_one_le_ord L.carrier j d).mpr ?_
      rw [show j + 1 = ordZ L.carrier u by omega]
      exact hmem
    unfold familyCoeff
    exact Finset.sum_eq_zero fun i _ => by rw [hu i d a hlt]; simp
  refine ⟨j, hvan, fun a => ?_⟩
  refine (finite_quotient_fracIdeal L.carrier (ordZ L.carrier u)).subset fun q hq => ?_
  by_contra hnot
  apply hq
  apply hvan a (Quotient.out q)
  intro hlt
  have hmem := (lt_ord_iff_add_one_le_ord L.carrier j (Quotient.out q)).mp hlt
  rw [show j + 1 = ordZ L.carrier u by omega] at hmem
  exact hnot hmem

set_option maxHeartbeats 1600000 in
include hU hS in
/-- If `H` and `H'` represent the same family `f`, then `familyCoeff H - familyCoeff H'` is
uniformly `𝒪_L`-invariant in the character coordinate for `p_L` large. -/
theorem family_diff_ooInv_eventually {m n : ℕ} (γ : LRVpt.Formula (Fin m ⊕ Fin 0)) (hγ : γ.IsQF)
    (f : (c : Fin m → VF M) → IFn ((fourierSetting hc S).extendVF c) n) (H H' : KCCFamily m n)
    (hH : ∀ c, Holds ϖ γ (vfAssign c) → H.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c) (f c))
    (hH' : ∀ c, Holds ϖ γ (vfAssign c) → H'.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c) (f c)) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ c : Fin m → L.carrier,
      L.HoldsAt γ c Fin.elim0 → ∀ (a : Fin n → L.carrier) (d t : L.carrier),
        t ∈ integers L.carrier →
        familyCoeff H L c (d + t) a - familyCoeff H' L c (d + t) a =
          familyCoeff H L c d a - familyCoeff H' L c d a := by
  unfold KCCFamily.RepresentsAt at hH hH'
  choose X F hF hrep hreal using hH
  choose X' F' hF' hrep' hreal' using hH'
  let U (b : Fin (m + (n + 2)) → VF M) : Setting M := ext0 (fourierSetting hc S) b
  let cOf (b : Fin (m + (n + 2)) → VF M) : Fin m → VF M := b ∘ Fin.castAdd (n + 2)
  let aOf (b : Fin (m + (n + 2)) → VF M) : Fin n → VF M := fun i => b (Fin.natAdd m (Fin.castAdd 2 i))
  let dOf (b : Fin (m + (n + 2)) → VF M) (s : Fin 2) : Fin 1 → VF M := ![b (Fin.natAdd m (Fin.natAdd n s))]
  have hcU (b : Fin (m + (n + 2)) → VF M) (j : Fin m) :
      (cOf b j).val ∈ ((U b).C.base : Set M) := coord_mem_ext0 (S := fourierSetting hc S) b _
  have haU (b : Fin (m + (n + 2)) → VF M) (i : Fin n) :
      (aOf b i).val ∈ ((U b).C.base : Set M) := coord_mem_ext0 (S := fourierSetting hc S) b _
  have hdU (b : Fin (m + (n + 2)) → VF M) (s : Fin 2) (j : Fin 1) :
      (dOf b s j).val ∈ ((U b).C.base : Set M) := by
    rw [Subsingleton.elim j 0]; exact coord_mem_ext0 (S := fourierSetting hc S) b _
  let Tc (b : Fin (m + (n + 2)) → VF M) : Setting M := (fourierSetting hc S).extendVF (cOf b)
  have hTcU (b : Fin (m + (n + 2)) → VF M) : ((Tc b).C.base : Set M) ⊆ ((U b).C.base : Set M) :=
    extendVF_fourierSetting_le hc S (base_subset_ext0 (fourierSetting hc S) b) (cOf b) (hcU b)
  have hsub (b : Fin (m + (n + 2)) → VF M) (s : Fin 2) :
      Bounded.adjoinPt ((Tc b).C.base : Set M) (Fin.append (dOf b s) (aOf b)) ⊆ ((U b).C.base : Set M) :=
    adjoinPt_sub_base (hTcU b) (Fin.append (dOf b s) (aOf b))
      (Fin.addCases (fun j => by simpa only [Fin.append_left] using hdU b s j)
        (fun j => by simpa only [Fin.append_right] using haU b j))
  let e1 : Fin 2 × Fin H.r ≃ Fin (2 * H.r) := finProdFinEquiv
  let e2 : Fin 2 × Fin H'.r ≃ Fin (2 * H'.r) := finProdFinEquiv
  let degSum : Fin (2 * H.r) ⊕ Fin (2 * H'.r) → ℕ :=
    Sum.elim (fun v => H.k (e1.symm v).2) (fun v => H'.k (e2.symm v).2)
  let epsSum : Fin (2 * H.r) ⊕ Fin (2 * H'.r) → ℤ :=
    Sum.elim
      (fun v => sgn2 (e1.symm v).1 * H.ε (e1.symm v).2)
      (fun v => -(sgn2 (e2.symm v).1 * H'.ε (e2.symm v).2))
  let degAll (u : Fin (2 * H.r + 2 * H'.r)) : ℕ := degSum (finSumFinEquiv.symm u)
  let epsAll (u : Fin (2 * H.r + 2 * H'.r)) : ℤ := epsSum (finSumFinEquiv.symm u)
  have hepsAll (u : Fin (2 * H.r + 2 * H'.r)) : epsAll u = 1 ∨ epsAll u = -1 := by
    dsimp only [epsAll, epsSum]
    cases finSumFinEquiv.symm u with
    | inl v =>
      rcases sgn2_eq (e1.symm v).1 with h1 | h1 <;>
        rcases H.hε (e1.symm v).2 with h2 | h2 <;> simp [h1, h2]
    | inr v =>
      rcases sgn2_eq (e2.symm v).1 with h1 | h1 <;>
        rcases H'.hε (e2.symm v).2 with h2 | h2 <;> simp [h1, h2]
  let code1 (j : Fin 2 × Fin H.r) : VFCode (m + (n + 2)) 0 (H.k j.2) :=
    relabelParams (paramFibreCode (H.code j.2)) (Sum.map (hatSelect j.1) id)
  let code2 (j : Fin 2 × Fin H'.r) : VFCode (m + (n + 2)) 0 (H'.k j.2) :=
    relabelParams (paramFibreCode (H'.code j.2)) (Sum.map (hatSelect j.1) id)
  let codeSum : (s : Fin (2 * H.r) ⊕ Fin (2 * H'.r)) → VFCode (m + (n + 2)) 0 (degSum s)
    | Sum.inl v => code1 (e1.symm v)
    | Sum.inr v => code2 (e2.symm v)
  let codeAll (u : Fin (2 * H.r + 2 * H'.r)) : VFCode (m + (n + 2)) 0 (degAll u) :=
    codeSum (finSumFinEquiv.symm u)
  have hcodeAllQF (u : Fin (2 * H.r + 2 * H'.r)) : (codeAll u).IsQF := by
    have hsum : ∀ s : Fin (2 * H.r) ⊕ Fin (2 * H'.r), (codeSum s).IsQF := by
      rintro (v | v)
      · exact relabelParams_qf (paramFibreCode_isQF _ (H.qf _)) _
      · exact relabelParams_qf (paramFibreCode_isQF _ (H'.qf _)) _
    exact hsum (finSumFinEquiv.symm u)
  let D1 (b : Fin (m + (n + 2)) → VF M) (hb : Holds ϖ (ooGuard (n := n) γ) (vfAssign b))
      (j : Fin 2 × Fin H.r) : DiamondCategory.VFObject ((U b).C.base : Set M) (H.k j.2) :=
    Bounded.extObj (hsub b j.1)
      (Bounded.fibreObject (X (cOf b) ((ooGuard_ambient ϖ γ b).mp hb).1 j.2)
        (Fin.append (dOf b j.1) (aOf b)))
  let D2 (b : Fin (m + (n + 2)) → VF M) (hb : Holds ϖ (ooGuard (n := n) γ) (vfAssign b))
      (j : Fin 2 × Fin H'.r) : DiamondCategory.VFObject ((U b).C.base : Set M) (H'.k j.2) :=
    Bounded.extObj (hsub b j.1)
      (Bounded.fibreObject (X' (cOf b) ((ooGuard_ambient ϖ γ b).mp hb).1 j.2)
        (Fin.append (dOf b j.1) (aOf b)))
  let DSum (b : Fin (m + (n + 2)) → VF M) (hb : Holds ϖ (ooGuard (n := n) γ) (vfAssign b)) :
      (s : Fin (2 * H.r) ⊕ Fin (2 * H'.r)) → DiamondCategory.VFObject ((U b).C.base : Set M) (degSum s)
    | Sum.inl v => D1 b hb (e1.symm v)
    | Sum.inr v => D2 b hb (e2.symm v)
  let DAll (b : Fin (m + (n + 2)) → VF M) (hb : Holds ϖ (ooGuard (n := n) γ) (vfAssign b))
      (u : Fin (2 * H.r + 2 * H'.r)) : DiamondCategory.VFObject ((U b).C.base : Set M) (degAll u) :=
    DSum b hb (finSumFinEquiv.symm u)
  obtain ⟨N, hN⟩ := bridge_fixed_base_codes' hc ϖ hU S hS (ooGuard (n := n) γ) (ooGuard_isQF hγ)
    degAll epsAll hepsAll codeAll hcodeAllQF
    (fun b => ((U b).C.base : Set M))
    (fun V b hSV hb => reduce_extendVF_le (fourierSetting hc S) (fourierSetting hc V) b hSV hb)
    DAll
    (fun b hb u C hC => by
      have hsum : ∀ s : Fin (2 * H.r) ⊕ Fin (2 * H'.r),
          (codeSum s).RealizesIn hc C.base ϖ (vfAssign b)
            (Corollary727.forgetMVF C hc (Bounded.extObj hC (DSum b hb s))) := by
        rintro (v | v)
        · dsimp only [codeSum, DSum, code1, D1]
          apply relabelParams_realizesIn'
          have hsel : vfAssign b ∘ Sum.map (hatSelect (e1.symm v).1) id =
              vfAssign (Fin.append (cOf b) (Fin.append (dOf b (e1.symm v).1) (aOf b))) := by
            rw [← hatSelect_comp b (e1.symm v).1]
            funext w; rcases w with w | w; rfl; exact w.elim0
          rw [hsel, Bounded.extObj_comp]
          apply paramFibreCode_realizesIn'
          exact hreal (cOf b) ((ooGuard_ambient ϖ γ b).mp hb).1 (e1.symm v).2 C ((hTcU b).trans hC)
        · dsimp only [codeSum, DSum, code2, D2]
          apply relabelParams_realizesIn'
          have hsel : vfAssign b ∘ Sum.map (hatSelect (e2.symm v).1) id =
              vfAssign (Fin.append (cOf b) (Fin.append (dOf b (e2.symm v).1) (aOf b))) := by
            rw [← hatSelect_comp b (e2.symm v).1]
            funext w; rcases w with w | w; rfl; exact w.elim0
          rw [hsel, Bounded.extObj_comp]
          apply paramFibreCode_realizesIn'
          exact hreal' (cOf b) ((ooGuard_ambient ϖ γ b).mp hb).1 (e2.symm v).2 C ((hTcU b).trans hC)
      exact hsum (finSumFinEquiv.symm u))
    (fun b hb => by
      have hγc := ((ooGuard_ambient ϖ γ b).mp hb).1
      have hdd := ((ooGuard_ambient ϖ γ b).mp hb).2
      have hquot : (Submodule.Quotient.mk (F (cOf b) hγc) : IFn (Tc b) n) =
          Submodule.Quotient.mk (F' (cOf b) hγc) :=
        (hF (cOf b) hγc).trans (hF' (cOf b) hγc).symm
      have hmemO : F (cOf b) hγc - F' (cOf b) hγc ∈ irepO (Tc b) n :=
        (Submodule.Quotient.eq (irepO (Tc b) n)).mp hquot
      have hinv : FirstInv (Tc b) ooSet ((F (cOf b) hγc).1 - (F' (cOf b) hγc).1) := hmemO
      have hinv_dd := hinv (dOf b 0) (dOf b 1) (aOf b) hdd
      simp only [FourierSection4.Bdd.value_sub_fun] at hinv_dd
      have hbc := hinv_dd.bc_eq (hsub b 0) (hsub b 1)
      simp only [map_sub] at hbc
      have hVal1 (s : Fin 2) :
          Bounded.baseChangeKRC hc (ModelValueGroup M) (hsub b s)
              (Setting.Fun.value (Tc b) (F (cOf b) hγc).1 (Fin.append (dOf b s) (aOf b))) =
            ∑ j : Fin H.r, (H.ε j : KR (U b)) *
              Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc (D1 b hb (s, j))) := by
        rw [hrep (cOf b) hγc]
        change Bounded.baseChangeKRC hc (ModelValueGroup M) (hsub b s)
          (((signedRep H.k H.ε (X (cOf b) hγc)).pos.map fun Y =>
              Bounded.valueAt hc (ModelValueGroup M) Y.2 (Fin.append (dOf b s) (aOf b))).sum -
            ((signedRep H.k H.ε (X (cOf b) hγc)).neg.map fun Y =>
              Bounded.valueAt hc (ModelValueGroup M) Y.2 (Fin.append (dOf b s) (aOf b))).sum) = _
        rw [signedRep_sum H.k H.ε (X (cOf b) hγc) H.hε]
        simp only [map_sum, map_mul, map_intCast, Bounded.valueAt, Tc, Bounded.baseChangeKRC_toKRC,
          Bounded.baseChange_cls]
        rfl
      have hVal2 (s : Fin 2) :
          Bounded.baseChangeKRC hc (ModelValueGroup M) (hsub b s)
              (Setting.Fun.value (Tc b) (F' (cOf b) hγc).1 (Fin.append (dOf b s) (aOf b))) =
            ∑ j : Fin H'.r, (H'.ε j : KR (U b)) *
              Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc (D2 b hb (s, j))) := by
        rw [hrep' (cOf b) hγc]
        change Bounded.baseChangeKRC hc (ModelValueGroup M) (hsub b s)
          (((signedRep H'.k H'.ε (X' (cOf b) hγc)).pos.map fun Y =>
              Bounded.valueAt hc (ModelValueGroup M) Y.2 (Fin.append (dOf b s) (aOf b))).sum -
            ((signedRep H'.k H'.ε (X' (cOf b) hγc)).neg.map fun Y =>
              Bounded.valueAt hc (ModelValueGroup M) Y.2 (Fin.append (dOf b s) (aOf b))).sum) = _
        rw [signedRep_sum H'.k H'.ε (X' (cOf b) hγc) H'.hε]
        simp only [map_sum, map_mul, map_intCast, Bounded.valueAt, Tc, Bounded.baseChangeKRC_toKRC,
          Bounded.baseChange_cls]
        rfl
      rw [hVal1 0, hVal1 1, hVal2 0, hVal2 1] at hbc
      rw [sum_finSumFinEquiv (f := fun s : Fin (2 * H.r) ⊕ Fin (2 * H'.r) =>
        (epsSum s : KR (U b)) * Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc (DSum b hb s)))]
      dsimp only [epsSum, DSum, Sum.elim_inl, Sum.elim_inr]
      rw [sum_finProdFinEquiv (f := fun j : Fin 2 × Fin H.r =>
            ((sgn2 j.1 * H.ε j.2 : ℤ) : KR (U b)) *
              Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc (D1 b hb j))),
          sum_finProdFinEquiv (f := fun j : Fin 2 × Fin H'.r =>
            ((-(sgn2 j.1 * H'.ε j.2) : ℤ) : KR (U b)) *
              Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc (D2 b hb j)))]
      simp only [Fin.sum_univ_two, sgn2,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, neg_mul,
        Int.cast_neg, Finset.sum_neg_distrib]
      have hbc' := sub_eq_zero.mpr hbc
      linear_combination hbc')
  refine ⟨N, fun L hL c hcL a d t ht => ?_⟩
  let b : Fin (m + (n + 2)) → L.carrier := Fin.append c (Fin.append a ![d + t, d])
  have hb : L.HoldsAt (ooGuard (n := n) γ) b Fin.elim0 := by
    apply (ooGuard_local γ L b).mpr
    refine ⟨?_, ?_⟩
    · have hc_eq : b ∘ Fin.castAdd (n + 2) = c := funext fun j => Fin.append_left c _ j
      rwa [hc_eq]
    · have hd0 : b (Fin.natAdd m (Fin.natAdd n 0)) = d + t := by simp [b, Fin.append_right]
      have hd1 : b (Fin.natAdd m (Fin.natAdd n 1)) = d := by simp [b, Fin.append_right]
      rw [hd0, hd1, add_sub_cancel_left]
      exact ht
  have hid := (hN L hL b hb).2
  simp only [mul_assoc] at hid
  rw [sum_finSumFinEquiv (f := fun s : Fin (2 * H.r) ⊕ Fin (2 * H'.r) =>
    (epsSum s : ℝ) * (qInvSqrt L.carrier ^ degSum s * ((codeSum s).volL L b Fin.elim0).toReal))] at hid
  dsimp only [epsSum, degSum, codeSum, Sum.elim_inl, Sum.elim_inr] at hid
  rw [sum_finProdFinEquiv (f := fun j : Fin 2 × Fin H.r =>
        ((sgn2 j.1 * H.ε j.2 : ℤ) : ℝ) *
          (qInvSqrt L.carrier ^ H.k j.2 * ((code1 j).volL L b Fin.elim0).toReal)),
      sum_finProdFinEquiv (f := fun j : Fin 2 × Fin H'.r =>
        ((-(sgn2 j.1 * H'.ε j.2) : ℤ) : ℝ) *
          (qInvSqrt L.carrier ^ H'.k j.2 * ((code2 j).volL L b Fin.elim0).toReal))] at hid
  simp only [Fin.sum_univ_two, sgn2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, neg_mul,
    Int.cast_neg, Finset.sum_neg_distrib] at hid
  have hc_eq : b ∘ Fin.castAdd (n + 2) = c := funext fun j => Fin.append_left c _ j
  have ha_eq : (fun j : Fin n => b (Fin.natAdd m (Fin.castAdd 2 j))) = a := by
    funext j; simp [b, Fin.append_right, Fin.append_left]
  have hd0 : b (Fin.natAdd m (Fin.natAdd n 0)) = d + t := by simp [b, Fin.append_right]
  have hd1 : b (Fin.natAdd m (Fin.natAdd n 1)) = d := by simp [b, Fin.append_right]
  have hvol1 (s : Fin 2) (j : Fin H.r) :
      (code1 (s, j)).volL L b Fin.elim0 =
        (paramFibreCode (H.code j)).volL L
          (Fin.append c (Fin.append ![b (Fin.natAdd m (Fin.natAdd n s))] a)) Fin.elim0 := by
    apply relabelParams_vol
    have hcomp := hatSelect_comp b s
    rw [hc_eq, ha_eq] at hcomp
    funext u; rcases u with u | u
    · change Sum.inl ((b ∘ hatSelect s) u) = _; rw [hcomp]; rfl
    · exact u.elim0
  have hvol2 (s : Fin 2) (j : Fin H'.r) :
      (code2 (s, j)).volL L b Fin.elim0 =
        (paramFibreCode (H'.code j)).volL L
          (Fin.append c (Fin.append ![b (Fin.natAdd m (Fin.natAdd n s))] a)) Fin.elim0 := by
    apply relabelParams_vol
    have hcomp := hatSelect_comp b s
    rw [hc_eq, ha_eq] at hcomp
    funext u; rcases u with u | u
    · change Sum.inl ((b ∘ hatSelect s) u) = _; rw [hcomp]; rfl
    · exact u.elim0
  simp only [hvol1, hvol2, hd0, hd1] at hid
  unfold familyCoeff
  simp only [mul_assoc]
  linear_combination hid

include hU hS in
/-- **Proposition 3.5 (5) for families, independence of the representatives** (proved). -/
theorem proposition_3_5_family_indep_aux {m n : ℕ} (γ : LRVpt.Formula (Fin m ⊕ Fin 0)) (hγ : γ.IsQF)
    (f : (c : Fin m → VF M) → IFn ((fourierSetting hc S).extendVF c) n) (H H' : KCCFamily m n)
    (hH : ∀ c, Holds ϖ γ (vfAssign c) → H.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c) (f c))
    (hH' : ∀ c, Holds ϖ γ (vfAssign c) → H'.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c) (f c)) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier, ∀ c : Fin m → L.carrier,
      L.HoldsAt γ c Fin.elim0 → ∀ a : Fin n → L.carrier, H.loc L ψ c a = H'.loc L ψ c a := by
  obtain ⟨N_oo, hN_oo⟩ := family_diff_ooInv_eventually hc ϖ hU S hS γ hγ f H H' hH hH'
  obtain ⟨N_H, hN_H⟩ := family_finite_support_eventually hc ϖ hU S hS γ hγ f H hH
  obtain ⟨N_H', hN_H'⟩ := family_finite_support_eventually hc ϖ hU S hS γ hγ f H' hH'
  refine ⟨max N_oo (max N_H N_H'), fun L hL ψ hψ c hcL a => ?_⟩
  have hL_oo : N_oo < L.p := (le_max_left _ _).trans_lt hL
  have hL_H : N_H < L.p := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hL
  have hL_H' : N_H' < L.p := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hL
  obtain ⟨_, _, hfinH⟩ := hN_H L hL_H c hcL
  obtain ⟨_, _, hfinH'⟩ := hN_H' L hL_H' c hcL
  rw [loc_eq_spPsi, loc_eq_spPsi]
  exact spPsi_eq_of_sub_invariant (hfinH a) (hfinH' a) (hN_oo L hL_oo c hcL a) hψ

include hU hS in
/-- **Proposition 3.5 (1), (2) for families** (proved). -/
theorem proposition_3_5_family_slices_aux {m n : ℕ} (γ : LRVpt.Formula (Fin m ⊕ Fin 0)) (hγ : γ.IsQF)
    (f : (c : Fin m → VF M) → IFn ((fourierSetting hc S).extendVF c) n) (H : KCCFamily m n)
    (hH : ∀ c, Holds ϖ γ (vfAssign c) → H.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c) (f c)) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ c : Fin m → L.carrier, L.HoldsAt γ c Fin.elim0 →
      (∀ (a : Fin n → L.carrier) (d e : L.carrier), e ∈ maxIdeal L.carrier →
        familyCoeff H L c (d + e) a = familyCoeff H L c d a) ∧
      (∃ j : ℤ, ∀ (a : Fin n → L.carrier) (d : L.carrier), ¬ ((j : WithTop ℤ) < ord L.carrier d) →
        familyCoeff H L c d a = 0) ∧
      ((∀ c : Fin m → VF M, Holds ϖ γ (vfAssign c) → f c = 0) →
        ∀ ψ ∈ Psi L.carrier, ∀ a : Fin n → L.carrier, H.loc L ψ c a = 0) := by
  obtain ⟨N_mm, hN_mm⟩ := familyMMInv_eventually hc ϖ hU S hS γ hγ f H hH
  obtain ⟨N_supp, hN_supp⟩ := family_finite_support_eventually hc ϖ hU S hS γ hγ f H hH
  have hzero : ∃ N_z : ℕ, (∀ c : Fin m → VF M, Holds ϖ γ (vfAssign c) → f c = 0) →
      ∀ L : PointedLocalField, N_z < L.p → ∀ ψ ∈ Psi L.carrier, ∀ c : Fin m → L.carrier,
        L.HoldsAt γ c Fin.elim0 → ∀ a : Fin n → L.carrier, H.loc L ψ c a = 0 := by
    by_cases hf0 : ∀ c : Fin m → VF M, Holds ϖ γ (vfAssign c) → f c = 0
    · obtain ⟨N_z, hN_z⟩ := proposition_3_5_family_indep_aux hc ϖ hU S hS γ hγ f H (zeroFamily m n) hH
        (fun c hcM => hf0 c hcM ▸ zeroFamily_representsAt hc ϖ c ((fourierSetting hc S).extendVF c))
      refine ⟨N_z, fun _ L hL ψ hψ c hcL a => ?_⟩
      rw [hN_z L hL ψ hψ c hcL a, zeroFamily_loc]
    · exact ⟨0, fun h => (hf0 h).elim⟩
  obtain ⟨N_z, hN_z⟩ := hzero
  refine ⟨max N_mm (max N_supp N_z), fun L hL c hcL => ?_⟩
  have hL_mm : N_mm < L.p := (le_max_left _ _).trans_lt hL
  have hL_supp : N_supp < L.p := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hL
  have hL_z : N_z < L.p := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hL
  obtain ⟨j, hj, _⟩ := hN_supp L hL_supp c hcL
  refine ⟨fun a d e he => hN_mm L hL_mm c hcL d e a he, ⟨j, hj⟩,
    fun hf0 ψ hψ a => hN_z hf0 L hL_z ψ hψ c hcL a⟩

include hU hS in
/-- **Proposition 3.5 (5) for families, sum of values.** -/
theorem proposition_3_5_family_add_aux {m n : ℕ} (γ : LRVpt.Formula (Fin m ⊕ Fin 0)) (hγ : γ.IsQF)
    (f g : (c : Fin m → VF M) → IFn ((fourierSetting hc S).extendVF c) n) (H G Hs : KCCFamily m n)
    (hH : ∀ c, Holds ϖ γ (vfAssign c) → H.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c) (f c))
    (hG : ∀ c, Holds ϖ γ (vfAssign c) → G.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c) (g c))
    (hHs : ∀ c, Holds ϖ γ (vfAssign c) →
      Hs.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c) (f c + g c)) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier, ∀ c : Fin m → L.carrier,
      L.HoldsAt γ c Fin.elim0 → ∀ a : Fin n → L.carrier,
        Hs.loc L ψ c a = H.loc L ψ c a + G.loc L ψ c a := by
  obtain ⟨N_ind, hN_ind⟩ := proposition_3_5_family_indep_aux hc ϖ hU S hS γ hγ
    (fun c => f c + g c) Hs (addFamily H G) hHs
    (fun c hcM => addFamily_representsAt hc ϖ (hH c hcM) (hG c hcM))
  obtain ⟨N_H, hN_H⟩ := family_finite_support_eventually hc ϖ hU S hS γ hγ f H hH
  obtain ⟨N_G, hN_G⟩ := family_finite_support_eventually hc ϖ hU S hS γ hγ g G hG
  refine ⟨max N_ind (max N_H N_G), fun L hL ψ hψ c hcL a => ?_⟩
  have hL_ind : N_ind < L.p := (le_max_left _ _).trans_lt hL
  have hL_H : N_H < L.p := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hL
  have hL_G : N_G < L.p := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hL
  obtain ⟨_, _, hfinH⟩ := hN_H L hL_H c hcL
  obtain ⟨_, _, hfinG⟩ := hN_G L hL_G c hcL
  rw [hN_ind L hL_ind ψ hψ c hcL a, loc_eq_spPsi, loc_eq_spPsi, loc_eq_spPsi]
  have hfun : (fun d => familyCoeff (addFamily H G) L c d a) =
      fun d => familyCoeff H L c d a + familyCoeff G L c d a :=
    funext fun d => addFamily_coeff H G L c d a
  rw [hfun]
  exact spPsi_add_of_finite (hfinH a) (hfinG a) hψ.1

/-! ### Proposition 3.7: witness independence for uniform almost integrable functions and distributions -/

open private holds_rvEqZero holds_and ptValue_var from SpecializingHK.PaperI.Section4.Transfer

private def nonzeroParam {p : ℕ} (i : Fin p) : LRVpt.Formula (Fin p ⊕ Fin 0) :=
  ∼ ((PtTerm.rv (Term.var (Sum.inl i))).equal PtTerm.rvZero)

private theorem nonzeroParam_isQF {p : ℕ} (i : Fin p) : (nonzeroParam i).IsQF :=
  (BoundedFormula.IsAtomic.equal _ _).isQF.not

omit [CharZero (VF M)] in
private theorem nonzeroParam_model {p : ℕ} (b : Fin p → VF M) (i : Fin p) :
    Holds ϖ (nonzeroParam i) (vfAssign b) ↔ b i ≠ 0 := by
  change ¬ Holds ϖ ((PtTerm.rv (Term.var (Sum.inl i))).equal PtTerm.rvZero) (vfAssign b) ↔ b i ≠ 0
  rw [holds_rvEqZero, ptValue_var]
  exact not_congr (CanonicalRV.encodedRv_zero_iff (b i))

private theorem nonzeroParam_local (L : PointedLocalField) {p : ℕ} (b : Fin p → L.carrier) (i : Fin p) :
    L.HoldsAt (nonzeroParam i) b Fin.elim0 ↔ b i ≠ 0 := by
  change ¬ Holds L.pt ((PtTerm.rv (Term.var (Sum.inl i))).equal PtTerm.rvZero)
    (L.assign b Fin.elim0) ↔ b i ≠ 0
  rw [holds_rvEqZero, ptValue_var]
  change (iRv (Sum.inl (b i) : L.K) ≠ iRVZero) ↔ b i ≠ 0
  rw [ACVFQE.Models.ConcreteValued.rvMap_eq, ACVFQE.Models.ConcreteValued.rvZero_eq]
  by_cases hb : b i = 0 <;> simp [RVCalc.rv, hb]

include hU hS in
/-- **Proposition 3.7, witness independence** (proved). -/
theorem proposition_3_7_witness_indep_aux {n : ℕ} :
    (∀ (h : FourierSection5.Bdd.AlmostInt (fourierSetting hc S) n) (H H' : KCCFamily 1 n),
      UniformAlmostInt hc ϖ S h H → UniformAlmostInt hc ϖ S h H' →
      ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier, ∀ (e : L.carrier)
        (x : Fin n → L.carrier), e ≠ 0 → H.loc L ψ ![e] x = H'.loc L ψ ![e] x) ∧
    (∀ (D : FourierSection5.Bdd.Dist (fourierSetting hc S) n) (H H' : KCCFamily 2 n),
      UniformDist hc ϖ S D H → UniformDist hc ϖ S D H' →
      ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier, ∀ (c e : L.carrier)
        (x : Fin n → L.carrier), c ≠ 0 → e ≠ 0 → H.loc L ψ ![c, e] x = H'.loc L ψ ![c, e] x) := by
  constructor
  · intro h H H' hH hH'
    let γ₁ : LRVpt.Formula (Fin 1 ⊕ Fin 0) := nonzeroParam (0 : Fin 1)
    have hγ₁ : γ₁.IsQF := nonzeroParam_isQF _
    have hsub (b : Fin 1 → VF M) :
        ((sbox (fourierSetting hc S) (b 0)).C.base : Set M) ⊆
          (((fourierSetting hc S).extendVF b).C.base : Set M) :=
      sbox_le ((fourierSetting hc S).base_le_extendVF b).1 ((fourierSetting hc S).extendVF_contains b 0)
    let f (b : Fin 1 → VF M) : IFn ((fourierSetting hc S).extendVF b) n :=
      if hb : b 0 ≠ 0 then ifnBc (hsub b) (h.piece (b 0) hb) else 0
    have hrep (K : KCCFamily 1 n) (hK : UniformAlmostInt hc ϖ S h K) :
        ∀ b : Fin 1 → VF M, Holds ϖ γ₁ (vfAssign b) →
          K.RepresentsAt hc ϖ b ((fourierSetting hc S).extendVF b) (f b) := by
      intro b hb
      have hne : b 0 ≠ 0 := (nonzeroParam_model ϖ b 0).mp hb
      have hb' : ![b 0] = b := funext fun j => by rw [Subsingleton.elim j 0]; rfl
      have hrep0 := hK (b 0) hne
      rw [hb'] at hrep0
      have hfb : f b = ifnBc (hsub b) (h.piece (b 0) hne) := by simp [f, hne]
      rw [hfb]
      exact representsAt_baseChange hc ϖ (hsub b) hrep0
    obtain ⟨N, hN⟩ := proposition_3_5_family_indep_aux hc ϖ hU S hS γ₁ hγ₁ f H H'
      (hrep H hH) (hrep H' hH')
    refine ⟨N, fun L hL ψ hψ e x he => hN L hL ψ hψ ![e] ?_ x⟩
    exact (nonzeroParam_local L ![e] 0).mpr he
  · intro D H H' hH hH'
    let γ₂ : LRVpt.Formula (Fin 2 ⊕ Fin 0) := nonzeroParam (0 : Fin 2) ⊓ nonzeroParam (1 : Fin 2)
    have hγ₂ : γ₂.IsQF := (nonzeroParam_isQF _).inf (nonzeroParam_isQF _)
    have hsub (b : Fin 2 → VF M) :
        ((sce (fourierSetting hc S) (b 0) (b 1)).C.base : Set M) ⊆
          (((fourierSetting hc S).extendVF b).C.base : Set M) :=
      sce_le ((fourierSetting hc S).base_le_extendVF b).1
        ((fourierSetting hc S).extendVF_contains b 0)
        ((fourierSetting hc S).extendVF_contains b 1)
    let f (b : Fin 2 → VF M) : IFn ((fourierSetting hc S).extendVF b) n :=
      if hb : b 0 ≠ 0 ∧ b 1 ≠ 0 then ifnBc (hsub b) (D.fam (b 0) (b 1) hb.1 hb.2) else 0
    have hrep (K : KCCFamily 2 n) (hK : UniformDist hc ϖ S D K) :
        ∀ b : Fin 2 → VF M, Holds ϖ γ₂ (vfAssign b) →
          K.RepresentsAt hc ϖ b ((fourierSetting hc S).extendVF b) (f b) := by
      intro b hb
      obtain ⟨hb0, hb1⟩ := (holds_and _ _ _).mp hb
      have hc0 : b 0 ≠ 0 := (nonzeroParam_model ϖ b 0).mp hb0
      have he0 : b 1 ≠ 0 := (nonzeroParam_model ϖ b 1).mp hb1
      have hb' : ![b 0, b 1] = b := funext fun j => by fin_cases j <;> rfl
      have hrep0 := hK (b 0) (b 1) hc0 he0
      rw [hb'] at hrep0
      have hfb : f b = ifnBc (hsub b) (D.fam (b 0) (b 1) hc0 he0) := by simp [f, hc0, he0]
      rw [hfb]
      exact representsAt_baseChange hc ϖ (hsub b) hrep0
    obtain ⟨N, hN⟩ := proposition_3_5_family_indep_aux hc ϖ hU S hS γ₂ hγ₂ f H H'
      (hrep H hH) (hrep H' hH')
    refine ⟨N, fun L hL ψ hψ c e x hc0 he0 => hN L hL ψ hψ ![c, e] ?_ x⟩
    exact (holds_and _ _ _).mpr ⟨(nonzeroParam_local L ![c, e] 0).mpr hc0,
      (nonzeroParam_local L ![c, e] 1).mpr he0⟩

end Pointed

end SpecializingHK.PaperIII.Section3.FamilyKCCAux
