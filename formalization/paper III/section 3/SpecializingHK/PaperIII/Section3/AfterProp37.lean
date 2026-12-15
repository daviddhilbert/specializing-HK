import SpecializingHK.PaperIII.Section3.Uniform
import SpecializingHK.PaperIII.Section3.AfterProp37AuxCoherence
import SpecializingHK.PaperIII.Section3.AfterProp37AuxExp

/-!
# Paper III, §3.4: remarks around Proposition 3.7

The surrounding text explains the distinction between a bounded function and a uniform family
of representatives, specialization on a fixed bounded range, and uniformity of the characters
restricted to boxes.
-/

set_option autoImplicit false

noncomputable section

open Classical FirstOrder FirstOrder.Language Filter MeasureTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section2 (VF)
open DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd FourierSection5.Bdd

namespace SpecializingHK.PaperIII.Section3

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5
open SpecializingHK.PaperII.Section5 (Psi IsSchwartzBruhat cube)
open UniformAux (twistTransport)

open private cube_subset_of_mem_of_le from SpecializingHK.PaperII.Section5.Schwartz
open private uniformInBoxL_iff from SpecializingHK.PaperIII.Section3.Uniform

private theorem boundedRange_partition {n : ℕ} (L : PointedLocalField)
    (H : L.carrier → (Fin n → L.carrier) → ℂ)
    {e c c' : L.carrier} (hc : c ≠ 0)
    {a : Fin n → L.carrier} (ha : ∀ i, vL L.carrier (a i) ≤ vL L.carrier e)
    (hcc' : ordZ L.carrier c ≤ ordZ L.carrier c')
    (hce : vL L.carrier c ≤ vL L.carrier e)
    (hInv : ∀ b x : Fin n → L.carrier,
      (∀ i, vL L.carrier (b i) ≤ vL L.carrier e) →
      (∀ i, vL L.carrier (x i) ≤ vL L.carrier e) →
      x ∈ cube L.carrier b (ordZ L.carrier c') →
      H c' b = H c' x)
    (hCoh : ((dxMeasure L.carrier n (cube L.carrier 0 (ordZ L.carrier c'))).toReal : ℂ) * H c a =
      ∫ x in cube L.carrier a (ordZ L.carrier c), H c' x ∂(dxMeasure L.carrier n))
    (s : Finset (Fin n → L.carrier))
    (hsub : ∀ b ∈ s, b ∈ cube L.carrier a (ordZ L.carrier c))
    (hdis : ∀ b ∈ s, ∀ b' ∈ s, b' ∈ cube L.carrier b (ordZ L.carrier c') → b = b')
    (hcov : ∀ x ∈ cube L.carrier a (ordZ L.carrier c), ∃ b ∈ s, x ∈ cube L.carrier b (ordZ L.carrier c')) :
    H c a = ∑ b ∈ s, H c' b := by
  have hconst : ∀ b ∈ s, ∀ x ∈ cube L.carrier b (ordZ L.carrier c'), H c' x = H c' b := by
    intro b hb x hx
    have hba := hsub b hb
    have hxa := cube_subset_of_mem_of_le L.carrier hba hcc' hx
    exact (hInv b x (UniformAux.vL_le_of_mem_cube L.carrier hc ha hce hba)
      (UniformAux.vL_le_of_mem_cube L.carrier hc ha hce hxa) hx).symm
  have hIntegral := UniformAux.integral_cube_of_partition_const L.carrier a (ordZ L.carrier c)
    (ordZ L.carrier c') hcc' s hsub hdis hcov (H c') hconst
  have hpos : ((dxMeasure L.carrier n (cube L.carrier 0 (ordZ L.carrier c'))).toReal : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (UniformAux.dxMeasure_cube_toReal_pos L.carrier 0 _).ne'
  exact mul_left_cancel₀ hpos (hCoh.trans hIntegral)

/-- Center invariance and finite additivity within a box and a prescribed interval of radii. -/
def CubeAdditiveOnRange {n : ℕ} (L : PointedLocalField) (e c₁ c₂ : L.carrier)
    (g : (Fin n → L.carrier) → ℤ → ℂ) : Prop :=
  (∀ a b γ, ordZ L.carrier c₁ ≤ γ → γ ≤ ordZ L.carrier c₂ →
    InBoxL e a → InBoxL e b → b ∈ cube L.carrier a γ → g a γ = g b γ) ∧
  ∀ a γ γ', ordZ L.carrier c₁ ≤ γ → γ ≤ γ' → γ' ≤ ordZ L.carrier c₂ →
    InBoxL e a →
    ∀ s : Finset (Fin n → L.carrier),
      (∀ b ∈ s, b ∈ cube L.carrier a γ) →
      (∀ b ∈ s, ∀ b' ∈ s, b' ∈ cube L.carrier b γ' → b = b') →
      (∀ x ∈ cube L.carrier a γ, ∃ b ∈ s, x ∈ cube L.carrier b γ') →
      g a γ = ∑ b ∈ s, g b γ'

private theorem cubeAdditiveOnRange_of_coh {n : ℕ} (L : PointedLocalField)
    (e c₁ c₂ : L.carrier) (he : e ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hcontain : vL L.carrier c₁ ≤ vL L.carrier e)
    (g : L.carrier → (Fin n → L.carrier) → ℂ)
    (hCompat : ∀ c d, c ≠ 0 → d ≠ 0 → ordZ L.carrier c = ordZ L.carrier d →
      vL L.carrier c₂ ≤ vL L.carrier c → vL L.carrier c ≤ vL L.carrier c₁ →
      ∀ a, InBoxL e a → g c a = g d a)
    (hInv : ∀ c, c ≠ 0 →
      vL L.carrier c₂ ≤ vL L.carrier c → vL L.carrier c ≤ vL L.carrier c₁ →
      ∀ a b, InBoxL e a → InBoxL e b → b ∈ cube L.carrier a (ordZ L.carrier c) →
        g c a = g c b)
    (hCoh : ∀ c c', c ≠ 0 → c' ≠ 0 →
      vL L.carrier c₂ ≤ vL L.carrier c' → vL L.carrier c' ≤ vL L.carrier c →
      vL L.carrier c ≤ vL L.carrier c₁ → vL L.carrier c ≤ vL L.carrier e →
      ∀ a, InBoxL e a →
        ((dxMeasure L.carrier n (cube L.carrier 0 (ordZ L.carrier c'))).toReal : ℂ) * g c a =
          ∫ x in cube L.carrier a (ordZ L.carrier c), g c' x ∂(dxMeasure L.carrier n)) :
    ∃ gL : (Fin n → L.carrier) → ℤ → ℂ, CubeAdditiveOnRange L e c₁ c₂ gL ∧
      ∀ c, c ≠ 0 → vL L.carrier c₂ ≤ vL L.carrier c → vL L.carrier c ≤ vL L.carrier c₁ →
        ∀ a, InBoxL e a → gL a (ordZ L.carrier c) = g c a := by
  let cOf (γ : ℤ) : L.carrier := Classical.choose (ordZ_surjective (L := L.carrier) γ)
  have hne (γ : ℤ) : cOf γ ≠ 0 :=
    (Classical.choose_spec (ordZ_surjective (L := L.carrier) γ)).1
  have hord (γ : ℤ) : ordZ L.carrier (cOf γ) = γ :=
    (Classical.choose_spec (ordZ_surjective (L := L.carrier) γ)).2
  have hlo {γ : ℤ} (h : γ ≤ ordZ L.carrier c₂) : vL L.carrier c₂ ≤ vL L.carrier (cOf γ) :=
    (vL_le_iff hc₂ (hne γ)).2 (by rw [hord]; exact h)
  have hhi {γ : ℤ} (h : ordZ L.carrier c₁ ≤ γ) : vL L.carrier (cOf γ) ≤ vL L.carrier c₁ :=
    (vL_le_iff (hne γ) hc₁).2 (by rw [hord]; exact h)
  refine ⟨fun a γ => g (cOf γ) a, ⟨?_, ?_⟩, ?_⟩
  · intro a b γ h₁ h₂ ha hb hba
    apply hInv (cOf γ) (hne γ) (hlo h₂) (hhi h₁) a b ha hb
    simpa only [hord] using hba
  · intro a γ γ' h₁ hcc' h₂ ha s hsub hdis hcov
    have hle : vL L.carrier (cOf γ') ≤ vL L.carrier (cOf γ) :=
      (vL_le_iff (hne γ') (hne γ)).2 (by simpa only [hord] using hcc')
    have he' : vL L.carrier (cOf γ) ≤ vL L.carrier e := (hhi h₁).trans hcontain
    have hC := hCoh (cOf γ) (cOf γ') (hne γ) (hne γ') (hlo h₂) hle (hhi h₁) he' a ha
    have hI := hInv (cOf γ') (hne γ') (hlo h₂) (hhi (h₁.trans hcc'))
    exact boundedRange_partition L g (hne γ)
      ((uniformInBoxL_iff he a).1 ha) (by simpa only [hord] using hcc') he'
      (fun b x hb hx hxb => hI b x ((uniformInBoxL_iff he b).2 hb) ((uniformInBoxL_iff he x).2 hx) hxb)
      hC s (by simpa only [hord] using hsub) (by simpa only [hord] using hdis)
      (by simpa only [hord] using hcov)
  · intro c hc hlo hhi a ha
    exact (hCompat c (cOf (ordZ L.carrier c)) hc (hne _) (hord _).symm hlo hhi a ha).symm


open ACVFQE.Models.ConcreteValued (rvMap_eq le_inr)
open private holds_and holds_le holds_imp ptValue_rv ptValue_var
  from SpecializingHK.PaperI.Section4.Transfer
open private isQF_iInf from SpecializingHK.PaperI.Section4.Guards
open private vfAssign_one local_assign_one from SpecializingHK.PaperIII.Section3.Fn
open private singletonAt holds_singletonAt from SpecializingHK.PaperIII.Section3.AfterProp37AuxRange

private theorem localVal_le_of_IsSpecOf {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {ϖ : M} (hU : ModelsTheory ϖ ACVFpt) {a b : VF M}
    {aL bL : ∀ L : PointedLocalField, L.carrier}
    (ha : IsSpecOf ϖ a aL) (hb : IsSpecOf ϖ b bL) (hab : Valued.v a ≤ Valued.v b) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → vL L.carrier (aL L) ≤ vL L.carrier (bL L) := by
  obtain ⟨φ, hφ, hφM, hφL⟩ := ha
  obtain ⟨ψ, hψ, hψM, hψL⟩ := hb
  let sorted := vfSorts (Sum.inl : Fin 2 → Fin 2 ⊕ Fin 0)
  let guard := sorted ⊓ (singletonAt φ 0 ⊓ singletonAt ψ 1)
  let cmp : LRVpt.Formula (Fin 2 ⊕ Fin 0) :=
    PtTerm.le (PtTerm.rv (Term.var (Sum.inl 1))) (PtTerm.rv (Term.var (Sum.inl 0)))
  let χ := guard.imp cmp
  have hsortQF : sorted.IsQF := isQF_iInf _ fun _ => .of_isAtomic (.rel _ _)
  have hχ : χ.IsQF := (hsortQF.inf ((hφ.relabel _).inf (hψ.relabel _))).imp
    (.of_isAtomic (.rel _ _))
  have hM (z : Fin 2 ⊕ Fin 0 → M) : Holds ϖ χ z := by
    refine (holds_imp _ _ _).mpr fun hz => ?_
    have hzsort := (holds_vfSorts _ _).mp ((holds_and _ _ _).mp hz).1
    have hzend := (holds_and _ _ _).mp ((holds_and _ _ _).mp hz).2
    let a' : VF M := ⟨z (Sum.inl 0), hzsort 0⟩
    let b' : VF M := ⟨z (Sum.inl 1), hzsort 1⟩
    have ha' : a' = a := (hφM a').mp (by
      rw [vfAssign_one]
      exact (holds_singletonAt _ _ _).mp hzend.1)
    have hb' : b' = b := (hψM b').mp (by
      rw [vfAssign_one]
      exact (holds_singletonAt _ _ _).mp hzend.2)
    simp only [cmp, holds_le, ptValue_rv, ptValue_var]
    exact (modelValued_compatible a' b').mpr (ha'.symm ▸ hb'.symm ▸ hab)
  obtain ⟨N, hN⟩ := (eventually_largeP_iff _).mp
    ((AffineAux.eventually_holds hU hχ hM).and (hφL.and hψL))
  refine ⟨N, fun L hL => ?_⟩
  obtain ⟨hχL, hφL, hψL⟩ := hN L hL
  let x : Fin 2 → L.carrier := ![aL L, bL L]
  let z := L.assign x Fin.elim0
  have hz₀ : z (Sum.inl 0) = Sum.inl (aL L) := rfl
  have hz₁ : z (Sum.inl 1) = Sum.inl (bL L) := rfl
  have hsort : Holds L.pt sorted z := (holds_vfSorts _ _).mpr fun i =>
    ACVFQE.Models.ConcreteValued.vf_inl (vL L.carrier) (x i)
  have hφx : Holds L.pt (singletonAt φ 0) z := (holds_singletonAt _ _ _).mpr (by
    simpa only [hz₀, PointedLocalField.HoldsAt, local_assign_one] using (hφL (aL L)).mpr rfl)
  have hψx : Holds L.pt (singletonAt ψ 1) z := (holds_singletonAt _ _ _).mpr (by
    simpa only [hz₁, PointedLocalField.HoldsAt, local_assign_one] using (hψL (bL L)).mpr rfl)
  have hx := (holds_imp _ _ _).mp (hχL z) ((holds_and _ _ _).mpr
    ⟨hsort, (holds_and _ _ _).mpr ⟨hφx, hψx⟩⟩)
  simpa only [cmp, z, x, holds_le, ptValue_rv, ptValue_var, PointedLocalField.assign,
    mixedAssign, Sum.elim_inl, rvMap_eq, le_inr, _root_.RVCalc.vrv_rv,
    Matrix.cons_val_zero, Matrix.cons_val_one] using hx


section Pointed

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
  (hhens : SpecializingHK.PaperI.Section3.IsHenselian S.base)

omit [CharZero (VF M)] in
/-- “A single function of the bounded setting on `VF^× × VF^n` would vanish for
`v(e)` small, and so would only describe the zero function.” -/
theorem almostInt_bounded_family_zero {n : ℕ}
    (h : AlmostInt (fourierSetting hc S) n) (G : IFn (fourierSetting hc S) (1 + n))
    (hG : ∀ (T : Setting M) (hST : ((fourierSetting hc S).C.base : Set M) ⊆ T.C.base)
      (e : VF M) (he : e ≠ 0) (heT : e.val ∈ (T.C.base : Set M))
      (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (T.C.base : Set M))
      (hex : ∀ i, ((Fin.append ![e] x) i).val ∈ (T.C.base : Set M)),
      InBox e x → valAt (ifnBc hST G) (Fin.append ![e] x) hex = valAt (h.on T hST e he heT) x hx) :
    ∀ (e : VF M) (he : e ≠ 0), h.piece e he = 0 := by
  obtain ⟨data⟩ := exists_sdata G
  intro e he
  refine ifn_ext fun x => ?_
  rw [valueKCC_zero']
  by_cases hbox : InBox e x
  · let U := ext0 (sbox (fourierSetting hc S) e) x
    have hSU : ((fourierSetting hc S).C.base : Set M) ⊆ U.C.base :=
      (base_subset_ext0 (fourierSetting hc S) _).trans (base_subset_ext0 (sbox (fourierSetting hc S) e) x)
    have heU : e.val ∈ (U.C.base : Set M) :=
      base_subset_ext0 (sbox (fourierSetting hc S) e) x (e_mem_sbox (fourierSetting hc S) e)
    have hxU : ∀ i, (x i).val ∈ (U.C.base : Set M) := coord_mem_ext0 x
    let E := maxPt data.e₁ e
    have hE : E ≠ 0 := maxPt_ne_zero data.he₁0 he
    have hEU : E.val ∈ (U.C.base : Set M) := maxPt_mem (hSU data.he₁) heU
    have hboxE : InBox E x := fun i => (hbox i).trans (le_maxPt_right _ _)
    have hEx : ∀ i, ((Fin.append ![E] x) i).val ∈ (U.C.base : Set M) := by
      apply Fin.addCases
      · intro i
        rw [Subsingleton.elim i 0, Fin.append_left]
        exact hEU
      · intro i
        simpa only [Fin.append_right] using hxU i
    have hzero : valueKCC G (Fin.append ![E] x) = 0 := data.supp _ (fun hl => by
      have hlt := hl (Fin.castAdd n (0 : Fin 1))
      simp only [Fin.append_left, Matrix.cons_val_zero] at hlt
      exact (not_lt_of_ge (le_maxPt_left data.e₁ e)) hlt)
    have hval := valAt_ifnBc_of_zero hSU hzero hEx
    have hcompat := h.compat U hSU e E he hE heU hEU x hxU hbox hboxE
    rw [valueKCC_eq_valAt]
    exact hcompat.trans ((hG U hSU E hE hEU x hxU hEx hboxE).symm.trans hval)
  · exact h.vanish e he x hbox

/-- “For an almost integrable function or a distribution that is not uniform, the argument applies to the
restriction to each bounded range of boxes and radii, but the bound `N` may depend on the range.”
On one box named over `𝕊_ϖ`, the restriction of an almost integrable function specializes to a
Schwartz–Bruhat function by Proposition 3.6 (1). -/
theorem almostInt_one_box_spec {n : ℕ} (h : AlmostInt (fourierSetting hc S) n)
    (e₁ : VF M) (he₁ : e₁ ≠ 0) (he₁S : e₁.val ∈ (S.base : Set M)) :
    ∃ (F : IRep (fourierSetting hc S) n)
      (R : Bounded.Rep (M := M) (S.base : Set M) (1 + n)),
      (Submodule.Quotient.mk F : IFn (fourierSetting hc S) n) =
        h.on (fourierSetting hc S) subset_rfl e₁ he₁ he₁S ∧
      Quotient.mk _ R = F.1 ∧
      ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier,
        IsSchwartzBruhat L.carrier (locC hc ϖ hU S hS R L ψ) := by
  obtain ⟨F, hF⟩ := Submodule.Quotient.mk_surjective _
    (h.on (fourierSetting hc S) subset_rfl e₁ he₁ he₁S)
  let R := Quotient.out F.1
  have hR : Quotient.mk _ R = F.1 := Quotient.out_eq _
  obtain ⟨_, _, N, hN⟩ := proposition_3_6_1 hc ϖ hU S hS F R hR
  exact ⟨F, R, hF, hR, N, fun L hL ψ hψ => (hN L hL ψ hψ).2.2⟩


open private nonzeroFormula nonzeroFormula_isQF model_nonzeroFormula local_nonzeroFormula
  from SpecializingHK.PaperIII.Section3.Uniform
open private mem_cube_self from SpecializingHK.PaperII.Section5.Schwartz

include hU hS in
omit [CharZero (VF M)] in
private theorem exists_nonzero_spec_of_mem (a : VF M) (ha : a ≠ 0) (haS : a.val ∈ (S.base : Set M)) :
    ∃ aL : ∀ L : PointedLocalField, L.carrier, IsSpecOf ϖ a aL ∧
      ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → aL L ≠ 0 := by
  obtain ⟨φ, hφ, hφa, hunique⟩ := base_spec_1 hc hU a.val (hS ▸ haS) a.property
  obtain ⟨N₀, hN₀⟩ := base_spec_1_local φ hunique
  let aL := localValue φ
  have hs (y : VF M) : Holds ϖ φ (vfAssign ![y]) ↔ y = a := by
    rw [vfAssign_one]
    exact (hφa y.val y.property).trans Subtype.val_inj
  have hsingle (L : PointedLocalField) (hL : N₀ < L.p) (y : L.carrier) :
      L.HoldsAt φ ![y] Fin.elim0 ↔ y = aL L := by
    have h := hN₀ L hL
    change _ ↔ y = localValue φ L
    rw [localValue, dite_eq_left h]
    exact ⟨h.choose_spec.2 y, fun e => e.symm ▸ h.choose_spec.1⟩
  refine ⟨aL, ⟨φ, hφ, hs, (eventually_largeP_iff _).mpr ⟨N₀, hsingle⟩⟩, ?_⟩
  let y : Fin 1 ⊕ Fin 0 := Sum.inl 0
  let s : LRVpt.Formula (Fin 1 ⊕ Fin 0) := PtTerm.isVF (Term.var y)
  let ψ := s.imp (φ.imp (nonzeroFormula y))
  have hψ : ψ.IsQF := (BoundedFormula.IsAtomic.rel _ _).isQF.imp
    (hφ.imp (nonzeroFormula_isQF y))
  have hsort {K : Type} [LRV.Structure K] {pt : K} (z : Fin 1 ⊕ Fin 0 → K) :
      Holds pt s z ↔ iVF (z y) := Formula.realize_rel₁
  have himp {K : Type} [LRV.Structure K] {pt : K} (z : Fin 1 ⊕ Fin 0 → K) :
      Holds pt ψ z ↔ (iVF (z y) → Holds pt φ z → Holds pt (nonzeroFormula y) z) := by
    simp only [Holds, ψ]
    change (Holds pt s z → Holds pt φ z → Holds pt (nonzeroFormula y) z) ↔ _
    rw [hsort]
    rfl
  have hM (z : Fin 1 ⊕ Fin 0 → M) : Holds ϖ ψ z := by
    refine (himp z).mpr fun hz hzφ => ?_
    let b : VF M := ⟨z y, hz⟩
    have hz' : z = vfAssign ![b] := by
      funext i
      rcases i with i | i
      · rw [Subsingleton.elim i 0]
        rfl
      · exact i.elim0
    have hb : b = a := (hs b).mp (hz' ▸ hzφ)
    exact (model_nonzeroFormula ϖ z y b rfl).mpr (fun h => ha (hb.symm.trans h))
  obtain ⟨N₁, hN₁⟩ := (eventually_largeP_iff _).mp (AffineAux.eventually_holds hU hψ hM)
  refine ⟨max N₀ N₁, fun L hL => ?_⟩
  let z := L.assign ![aL L] Fin.elim0
  have hz : z y = Sum.inl (aL L) := rfl
  exact (local_nonzeroFormula L z y (aL L) hz).mp <|
    (himp z).mp (hN₁ L ((le_max_right _ _).trans_lt hL) z)
      (hz.symm ▸ ACVFQE.Models.ConcreteValued.vf_inl (vL L.carrier) (aL L))
      ((hsingle L ((le_max_left _ _).trans_lt hL) (aL L)).mpr rfl)


/-- “For an almost integrable function or a distribution that is not uniform, the argument applies to the
restriction to each bounded range of boxes and radii, but the bound `N` may depend on the range.”
On the box of `e` and the radii between `v(c₁)` and `v(c₂)`, a representative of a function supplied
by `D.unif` specializes to a finitely additive cube function. Its values agree with that
representative at every allowed center and radius. -/
theorem dist_bounded_range_spec {n : ℕ} (D : Dist (fourierSetting hc S) n)
    (e c₁ c₂ : VF M) (he : e ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (heS : e.val ∈ (S.base : Set M)) (hc₁S : c₁.val ∈ (S.base : Set M)) (hc₂S : c₂.val ∈ (S.base : Set M)) :
    ∃ (eL c₁L c₂L : ∀ L : PointedLocalField, L.carrier),
      IsSpecOf ϖ e eL ∧ IsSpecOf ϖ c₁ c₁L ∧ IsSpecOf ϖ c₂ c₂L ∧
      ∃ (F : IRep (fourierSetting hc S) (1 + n))
        (R : Bounded.Rep (S.base : Set M) (1 + (1 + n))),
        (∀ (T : Setting M) (hST : ((fourierSetting hc S).C.base : Set M) ⊆ T.C.base)
          (c : VF M) (hc : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M))
          (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)),
          Valued.v c₂ ≤ Valued.v c → Valued.v c ≤ Valued.v c₁ → InBox e x →
            valAt (ifnBc hST (Submodule.Quotient.mk F)) (Fin.append (fun _ : Fin 1 => c) x)
              (append_mem_base (fun _ => hcT) hx) =
            valAt (ifnBc (sce_le hST hcT (hST heS)) (D.fam c e hc he)) x hx) ∧
        Quotient.mk _ R = F.1 ∧
        ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p →
          eL L ≠ 0 ∧ c₁L L ≠ 0 ∧ c₂L L ≠ 0 ∧
          ∀ ψ ∈ Psi L.carrier,
            ∃ DL : (Fin n → L.carrier) → ℤ → ℂ, CubeAdditiveOnRange L (eL L) (c₁L L) (c₂L L) DL ∧
              ∀ (c : L.carrier), c ≠ 0 → vL L.carrier (c₂L L) ≤ vL L.carrier c →
                vL L.carrier c ≤ vL L.carrier (c₁L L) → ∀ a, InBoxL (eL L) a →
                  DL a (ordZ L.carrier c) = locC hc ϖ hU S hS R L ψ (Fin.append ![c] a) := by
  obtain ⟨eL, heSpec, Ne, hNe⟩ := exists_nonzero_spec_of_mem hc ϖ hU S hS e he heS
  obtain ⟨c₁L, h₁Spec, N₁, hN₁⟩ := exists_nonzero_spec_of_mem hc ϖ hU S hS c₁ hc₁ hc₁S
  obtain ⟨c₂L, h₂Spec, N₂, hN₂⟩ := exists_nonzero_spec_of_mem hc ϖ hU S hS c₂ hc₂ hc₂S
  -- Use a box containing every cube of an allowed radius around an allowed center.
  let E := maxPt c₁ e
  have hE0 : E ≠ 0 := maxPt_ne_zero hc₁ he
  have hES : E.val ∈ (S.base : Set M) := maxPt_mem (T := fourierSetting hc S) hc₁S heS
  obtain ⟨EL, hESpec, NE, hNE⟩ := exists_nonzero_spec_of_mem hc ϖ hU S hS E hE0 hES
  obtain ⟨Nbox, hNbox⟩ := localVal_le_of_IsSpecOf hU heSpec hESpec (le_maxPt_right c₁ e)
  obtain ⟨Nrad, hNrad⟩ := localVal_le_of_IsSpecOf hU h₁Spec hESpec (le_maxPt_left c₁ e)
  obtain ⟨f, hf⟩ := D.unif E c₁ c₂ hE0 hc₂ hES hc₁S hc₂S
  obtain ⟨F, hF⟩ := Submodule.Quotient.mk_surjective _ f
  rw [← hF] at hf
  let R := Quotient.out F.1
  have hR : Quotient.mk _ R = F.1 := Quotient.out_eq _
  obtain ⟨Ni, hNi⟩ := dist_bounded_range_invariance hc ϖ hU S hS D E c₁ c₂ hE0 hES
    EL c₁L c₂L hESpec h₁Spec h₂Spec F hf R hR
  obtain ⟨Nc, hNc⟩ := boundedRange_coherence_spec hc ϖ hU S hS D F R hR E c₁ c₂ hE0 hES
    hf EL c₁L c₂L hESpec h₁Spec h₂Spec
  refine ⟨eL, c₁L, c₂L, heSpec, h₁Spec, h₂Spec, F, R, ?_, hR, ?_⟩
  · intro T hST c hc hcT x hx hlo hhi hxbox
    have hxE : InBox E x := fun i => (hxbox i).trans (le_maxPt_right c₁ e)
    exact (hf T hST c hc hcT x hx hlo hhi hxE).trans
      (D.compat T hST c c E e hc hc hE0 he hcT hcT (hST hES) (hST heS) rfl x hx hxE hxbox)
  · let bounds : Fin 8 → ℕ := ![Ne, N₁, N₂, NE, Nbox, Nrad, Ni, Nc]
    refine ⟨Finset.univ.sup bounds, fun L hL => ?_⟩
    have hlarge (i : Fin 8) : bounds i < L.p := (Finset.le_sup (f := bounds) (Finset.mem_univ i)).trans_lt hL
    have heL := hNe L (hlarge 0)
    have hC₁ := hN₁ L (hlarge 1)
    have hC₂ := hN₂ L (hlarge 2)
    have hEL := hNE L (hlarge 3)
    have hELbox {a : Fin n → L.carrier} (ha : InBoxL (eL L) a) : InBoxL (EL L) a :=
      (uniformInBoxL_iff hEL a).mpr fun i =>
        ((uniformInBoxL_iff heL a).mp ha i).trans (hNbox L (hlarge 4))
    refine ⟨heL, hC₁, hC₂, fun ψ hψ => ?_⟩
    have hInv := hNi L (hlarge 6) ψ hψ
    obtain ⟨DL, hDL, hagree⟩ := cubeAdditiveOnRange_of_coh L (EL L) (c₁L L) (c₂L L) hEL hC₁ hC₂
      (hNrad L (hlarge 5)) (fun c a => locC hc ϖ hU S hS R L ψ (Fin.append ![c] a))
      (fun c d hc hd hord hlo hhi a ha => by
        have hv : vL L.carrier c = vL L.carrier d :=
          le_antisymm ((vL_le_iff hc hd).mpr hord.ge) ((vL_le_iff hd hc).mpr hord.le)
        exact hInv c d a a hEL hc hd hlo hhi hv ha ha (mem_cube_self L.carrier a _))
      (fun c hc hlo hhi a b ha hb hba => hInv c c a b hEL hc hc hlo hhi rfl ha hb hba)
      (fun c c' hc hc' hlo hcc hhi hce a ha => hNc L (hlarge 7) ψ hψ c c' a hc hc' hEL hlo hhi hcc hce ha)
    refine ⟨DL, ⟨?_, ?_⟩, ?_⟩
    · intro a b γ hlo hhi ha hb hba
      exact hDL.1 a b γ hlo hhi (hELbox ha) (hELbox hb) hba
    · intro a γ γ' hlo hcc hhi ha s hsub hdis hcov
      exact hDL.2 a γ γ' hlo hcc hhi (hELbox ha) s hsub hdis hcov
    · intro c hc hlo hhi a ha
      exact hagree c hc hlo hhi a (hELbox ha)


open private exists_expCode boxCharObj expPiece_representative expCode_realizes
  from SpecializingHK.PaperIII.Section3.AfterProp37AuxExp

include hS in
omit [CharZero (VF M)] in
/-- “The objects used in applications, such as the characters `exp_b` restricted to boxes
and the distributions built from them, are uniform.” The character family is represented
by the code of `(d, x)` with `v(d - b · x) > 0` and `v(xᵢ) ≥ v(e)`, with zero form. -/
theorem exp_uniform {n : ℕ} (b : Fin n → VF M)
    (hb : ∀ i, (b i).val ∈ (S.base : Set M)) :
    ∃ (A : LRVpt.Formula ((Fin 1 ⊕ Fin 0) ⊕ (Fin (1 + n) ⊕ Fin 0))) (hq : A.IsQF),
      (∀ (e d : VF M) (x : Fin n → VF M),
        Holds ϖ A (Sum.elim (vfAssign ![e])
            (Sum.elim (fun j => (Fin.append ![d] x j).val) Fin.elim0)) ↔
          d - ∑ i, b i * x i ∈ mmSet ∧ InBox e x) ∧
      UniformAlmostInt hc ϖ S (expAlmostInt (fourierSetting hc S) b hb) (expFamily A hq) := by
  obtain ⟨A, hq, hA⟩ := exists_expCode hc ϖ b (fun i => hS ▸ hb i)
  refine ⟨A, hq, ?_, fun e he => ?_⟩
  · intro e d x
    simpa only [Fin.append_left, Fin.append_right, Function.comp_def, Matrix.cons_val_zero]
      using hA e (Fin.append ![d] x)
  · let T := sbox (fourierSetting hc S) e
    let hbT : ∀ i, (b i).val ∈ (T.C.base : Set M) :=
      fun i => base_subset_ext0 (fourierSetting hc S) _ (hb i)
    let X := (twistTransport T b hbT).push 0 (boxCharObj T n e he (e_mem_sbox _ e))
    obtain ⟨F, hF, hrep⟩ := expPiece_representative T b hbT e he (e_mem_sbox _ e)
    refine ⟨fun _ => X, F, hF, ?_, fun _ C hC => ?_⟩
    · simpa [expFamily, signedRep, indFun, List.finRange] using hrep
    · exact expCode_realizes hc ϖ b T hbT e he (e_mem_sbox _ e) A (hA e) C hC


end Pointed

end SpecializingHK.PaperIII.Section3
