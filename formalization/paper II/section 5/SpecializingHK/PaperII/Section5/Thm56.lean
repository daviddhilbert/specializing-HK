import SpecializingHK.PaperII.Section5.ExpData
import SpecializingHK.PaperII.Section3.JacobianMorphism
import «section 3».GammaGroundFunctionalRelations
import Section4.FiniteCorrespondence
import Integration7.FrozenGenericCoefficientFields

/-!
# Theorem 5.6: phase fibres and averaging

The polynomials from Lemma 5.9 control the phase fibres on the frequency
ball after a shift and a cutoff. The resulting averaging relation fixes
the averaging variable and induces a measure-preserving essential bijection.
Lemma 5.11 then gives condition (5.1) over the prescribed parameter base.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section4
open DiamondIntegral.Section2 (VF vfValue finiteValue)
open DiamondIntegral.Section3

namespace SpecializingHK.PaperII.Section5

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section5

open SpecialTransformations.Milestone0.Transfer

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

private abbrev baseField (S : PaperBase M) : Subfield (VF M) :=
  SpecializingHK.PaperI.Section3.vfSubfield S.base S.vf_inv_mem

private abbrev v := Values.presentationValuation (M := M)

private abbrev leadingTerm := SpecialTransformations.Section5.rv (M := M)

private theorem value_le_iff (x y : VF M) : vfValue y ≤ vfValue x ↔ v x ≤ v y :=
  (Values.vf_pred_iff_gamma_le x y).symm.trans (Values.presentation_compatible x y)

private theorem value_lt_iff (x y : VF M) : vfValue y < vfValue x ↔ v x < v y := by
  rw [lt_iff_not_ge, lt_iff_not_ge, value_le_iff]

private theorem inMax_iff (x : VF M) : InMax x ↔ v x < 1 := by
  change (1 : Γ M).val < vfValue x ↔ _
  have h : (1 : Γ M).val = vfValue (1 : VF M) :=
    Values.gamma_val_one.trans Values.vf_value_one.symm
  simpa only [h, Valuation.map_one] using value_lt_iff x (1 : VF M)

/-- Nontriviality of the base value group gives a nonzero field element in its maximal ideal. -/
private theorem exists_base_inMax_nonzero (S : PaperBase M) :
    ∃ x : baseField S, (x : VF M) ≠ 0 ∧ InMax (x : VF M) := by
  obtain ⟨γ, hγ, hne⟩ := S.isBase.nontrivial
  have hgt : ∃ δ ∈ valueGroup (S.base : Set M), (1 : Γ M) < δ := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨γ⁻¹, S.valueSubgroup.inv_mem hγ, one_lt_inv'.mpr hlt⟩
    · exact ⟨γ, hγ, hgt⟩
  obtain ⟨δ, ⟨t, htS, htv⟩, hδ⟩ := hgt
  obtain ⟨a, haS, haVF, harv⟩ := S.isBase.vfGenerated t.val.val htS t.val.property
  let x : VF M := ⟨a, haVF⟩
  have hrv : DiamondIntegral.Section2.rv M x = t.val := Subtype.ext harv
  have hx : x ≠ 0 := fun h => t.property (hrv.symm.trans (h ▸ DiamondIntegral.Section2.rv_zero))
  refine ⟨⟨x, haS⟩, hx, ?_⟩
  change (1 : Γ M).val < vfValue x
  have hval : finiteValue x hx = δ := by
    rw [← htv]
    apply Subtype.ext
    show vfValue x = (DiamondIntegral.Section2.rvFiniteValue t).val
    rw [DiamondIntegral.Section2.rvFiniteValue_val]
    exact congrArg Values.vrv hrv
  exact show (1 : Γ M) < finiteValue x hx from hval.symm ▸ hδ

private theorem leadingTerm_mul_congr {x y : VF M} (h : leadingTerm x = leadingTerm y)
    (s : VF M) : leadingTerm (x * s) = leadingTerm (y * s) := by
  change CanonicalRV.encodedRv (x * s) = CanonicalRV.encodedRv (y * s)
  rw [RVOperations.rv_mul, RVOperations.rv_mul]
  exact congrArg (· * CanonicalRV.encodedRv s) h

private theorem val_eq_of_leadingTerm_eq {x y : VF M}
    (h : leadingTerm x = leadingTerm y) : v x = v y := by
  apply le_antisymm
  · exact (value_le_iff _ _).mp (congrArg Values.vrv h).ge
  · exact (value_le_iff _ _).mp (congrArg Values.vrv h).le

private theorem leadingTerm_sum_eq {ι : Type} [DecidableEq ι] (I : Finset ι) (i : ι) (hi : i ∈ I)
    (f : ι → VF M) (hfi : f i ≠ 0)
    (h : ∀ j ∈ I.erase i, v (f j) < v (f i)) :
    leadingTerm (∑ j ∈ I, f j) = leadingTerm (f i) := by
  apply Subtype.ext
  apply Balls.rv_eq_of_sub_lt v Values.presentation_compatible _ _ hfi
  have hsum := Finset.sum_erase_add I f hi
  rw [← hsum, add_sub_cancel_right]
  exact v.map_sum_lt ((Valuation.ne_zero_iff v).mpr hfi) h

private theorem exists_smaller_value (S : PaperBase M) (I : Finset (baseField S))
    (hI : ∀ x ∈ I, x ≠ 0) :
    ∃ s : baseField S, (s : VF M) ≠ 0 ∧ v (s : VF M) < 1 ∧
      ∀ x ∈ I, v (s : VF M) < v (x : VF M) := by
  obtain ⟨π, hπ, hvπ⟩ := exists_base_inMax_nonzero S
  have hπlt := (inMax_iff _).mp hvπ
  induction I using Finset.induction_on with
  | empty => exact ⟨π, hπ, hπlt, by simp⟩
  | @insert x I hx ih =>
    have hx0 : (x : VF M) ≠ 0 := by exact_mod_cast hI x (Finset.mem_insert_self x I)
    obtain ⟨s, hs, hs1, hsI⟩ := ih (fun y hy => hI y (Finset.mem_insert_of_mem hy))
    by_cases hxs : v (s : VF M) < v (x : VF M)
    · exact ⟨s, hs, hs1, fun y hy => (Finset.mem_insert.mp hy).elim
        (fun h => h ▸ hxs) (hsI y)⟩
    · have hlt : v ((x * π : baseField S) : VF M) < v (x : VF M) := by
        rw [Subfield.coe_mul, Valuation.map_mul]
        exact mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr hx0)) hπlt
      have hls := hlt.trans_le (le_of_not_gt hxs)
      exact ⟨x * π, mul_ne_zero hx0 hπ, hls.trans hs1, fun y hy =>
        (Finset.mem_insert.mp hy).elim (fun h => h ▸ hlt) (fun hy => hls.trans (hsI y hy))⟩

private theorem coeffsIn_iff_range {σ : Type} (S : PaperBase M)
    (P : MvPolynomial σ (VF M)) :
    CoeffsIn S P ↔ P ∈ (MvPolynomial.map (baseField S).subtype).range := by
  change CoeffsIn S P ↔ P ∈ Set.range (MvPolynomial.map (baseField S).subtype)
  rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
  constructor
  · intro h c hcp
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hcp
    exact ⟨⟨P.coeff d, h d⟩, rfl⟩
  · intro h d
    by_cases hd : P.coeff d = 0
    · rw [hd]
      exact (baseField S).zero_mem
    · obtain ⟨x, hx⟩ := h (MvPolynomial.coeff_mem_coeffs d hd)
      rw [← hx]
      exact x.property

private theorem eval_mem_base {σ : Type} {S : PaperBase M} {P : MvPolynomial σ (VF M)}
    (hP : CoeffsIn S P) {a : σ → VF M} (ha : ∀ i, (a i).val ∈ (S.base : Set M)) :
    (MvPolynomial.eval a P).val ∈ (S.base : Set M) := by
  obtain ⟨p, rfl⟩ := (coeffsIn_iff_range S P).mp hP
  let b : σ → baseField S := fun i => ⟨a i, ha i⟩
  have he := MvPolynomial.map_eval (baseField S).subtype b p
  change ((MvPolynomial.eval b p : baseField S) : VF M) =
    MvPolynomial.eval a (MvPolynomial.map (baseField S).subtype p) at he
  rw [← he]
  exact (MvPolynomial.eval b p).property

private theorem coeffsIn_inZ_coeff {S : PaperBase M} {n : ℕ}
    {P : MvPolynomial (Fin (n + 1)) (VF M)} (hP : CoeffsIn S P) (k : ℕ) :
    CoeffsIn S ((inZ P).coeff k) := by
  intro d
  rw [inZ, MvPolynomial.optionEquivLeft_coeff_coeff]
  let q := (d.optionElim k).mapDomain (finSuccEquivLast.symm : Option (Fin n) → Fin (n + 1))
  have hq : q.mapDomain finSuccEquivLast = d.optionElim k := by
    dsimp only [q]
    rw [← Finsupp.mapDomain_fun_comp]
    simp
  rw [← hq, MvPolynomial.coeff_rename_mapDomain _ finSuccEquivLast.injective]
  exact hP q

private theorem inZ_ne_zero {n : ℕ} {P : MvPolynomial (Fin (n + 1)) (VF M)}
    (hP : P ≠ 0) : inZ P ≠ 0 := by
  intro h
  apply hP
  exact (MvPolynomial.renameEquiv (VF M) finSuccEquivLast).injective
    ((MvPolynomial.optionEquivLeft (VF M) (Fin n)).injective (h.trans (map_zero _).symm))

private theorem eval_snoc_eq_sum {n : ℕ} (P : MvPolynomial (Fin (n + 1)) (VF M))
    (a : Fin n → VF M) (s : VF M) :
    MvPolynomial.eval (Fin.snoc a s) P =
      ∑ k ∈ (inZ P).support, MvPolynomial.eval a ((inZ P).coeff k) * s ^ k := by
  let b : Option (Fin n) → VF M := fun j => j.elim s a
  have hb : b ∘ finSuccEquivLast = Fin.snoc a s := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [b]
    · simp [b, finSuccEquivLast_castSucc]
  rw [← hb, ← MvPolynomial.eval_rename]
  rw [MvPolynomial.optionEquivLeft_elim_eval, ← Polynomial.eval₂_eq_eval_map]
  exact Polynomial.eval₂_eq_sum

/-- When every later term has smaller valuation, evaluation has the leading term
of the coefficient of the lowest power times that power. -/
private theorem eval_snoc_leadingTerm {n : ℕ} (P : MvPolynomial (Fin (n + 1)) (VF M))
    (a : Fin n → VF M) (s : VF M) (hs : s ≠ 0) (k : ℕ) (hk : k ∈ (inZ P).support)
    (hcoeff : MvPolynomial.eval a ((inZ P).coeff k) ≠ 0)
    (h : ∀ j ∈ (inZ P).support.erase k,
      v (MvPolynomial.eval a ((inZ P).coeff j) * s ^ j) <
        v (MvPolynomial.eval a ((inZ P).coeff k) * s ^ k)) :
    leadingTerm (MvPolynomial.eval (Fin.snoc a s) P) =
      leadingTerm (MvPolynomial.eval a ((inZ P).coeff k) * s ^ k) := by
  rw [eval_snoc_eq_sum]
  exact leadingTerm_sum_eq _ _ hk _ (mul_ne_zero hcoeff (pow_ne_zero _ hs)) h

/-- Uniform control on a frequency ball for an arbitrary finite collection of
polynomials in frequency, phase, and cutoff variables. -/
theorem thm56_polynomial_control (h510 : Lemma510 (M := M)) (S : PaperBase M) {n N : ℕ}
    (R : Fin N → MvPolynomial (Fin ((n + 1) + 1)) (VF M)) (hR : ∀ i, CoeffsIn S (R i)) :
    ∃ (P : MvPolynomial (Fin n) (VF M)) (e : (Fin n → VF M) → VF M),
      P ≠ 0 ∧ CoeffsIn S P ∧ DefinableFunOn S {a | MvPolynomial.eval a P ≠ 0} e ∧
      ∀ a, MvPolynomial.eval a P ≠ 0 →
        e a ≠ 0 ∧ (∀ u ∈ ball a (e a), MvPolynomial.eval u P ≠ 0) ∧
        ∀ (T : PaperBase M), S.base ≤ T.base →
          (∀ i, (a i).val ∈ (T.base : Set M)) →
          ∀ (r : VF M), r ≠ 0 → r.val ∈ (T.base : Set M) →
          ∀ (z : Fin 2 → VF M), (∀ l, (z l).val ∈ (T.base : Set M)) →
          ∃ (s : VF M) (z' : Fin 2 → VF M), s ≠ 0 ∧ s.val ∈ (T.base : Set M) ∧
            vfValue r ≤ vfValue s ∧ (∀ l, (z' l).val ∈ (T.base : Set M) ∧ InMax (z' l - z l)) ∧
            ∀ l, ∀ u ∈ ball a (e a), ∀ i,
              leadingTerm (MvPolynomial.eval (Fin.snoc (Fin.snoc u (z' l)) s) (R i)) =
                leadingTerm (MvPolynomial.eval (Fin.snoc (Fin.snoc a (z' l)) s) (R i)) := by
  let I := (Finset.univ : Finset (Fin N)).sigma fun i => (inZ (R i)).support
  let τ := Option I
  let F : Fin (Fintype.card τ) ≃ τ := (Fintype.equivFin τ).symm
  let Q₀ : τ → MvPolynomial (Fin (n + 1)) (VF M) :=
    fun j => j.elim 1 (fun ik => (inZ (R ik.val.1)).coeff ik.val.2)
  let Q := Q₀ ∘ F
  have hQ0 (j : τ) : Q₀ j ≠ 0 := by
    cases j with
    | none => exact one_ne_zero
    | some ik => exact Polynomial.mem_support_iff.mp (Finset.mem_sigma.mp ik.property).2
  have hQS (j : τ) : CoeffsIn S (Q₀ j) := by
    cases j with
    | none => exact (coeffsIn_iff_range S 1).mpr ((MvPolynomial.map (baseField S).subtype).range.one_mem)
    | some ik => exact coeffsIn_inZ_coeff (hR ik.val.1) _
  obtain ⟨π, hπ0, hπ⟩ := exists_base_inMax_nonzero S
  obtain ⟨e, he, heprop⟩ := h510 S (π : VF M) π.property hπ0 hπ Q
    (fun j => hQ0 (F j)) (fun j => hQS (F j))
  let L : Fin (Fintype.card τ) → MvPolynomial (Fin n) (VF M) := fun j => (inZ (Q j)).leadingCoeff
  let P := ∏ j, L j
  have hPeval (a : Fin n → VF M) : MvPolynomial.eval a P = ∏ j, MvPolynomial.eval a (L j) :=
    map_prod (MvPolynomial.eval a) L Finset.univ
  refine ⟨P, e, Finset.prod_ne_zero_iff.mpr (fun j _ =>
    Polynomial.leadingCoeff_ne_zero.mpr (inZ_ne_zero (hQ0 (F j)))), ?_, ?_, ?_⟩
  · exact (coeffsIn_iff_range S P).mpr
      ((MvPolynomial.map (baseField S).subtype).range.prod_mem fun j _ =>
        (coeffsIn_iff_range S _).mp (coeffsIn_inZ_coeff (hQS (F j)) _))
  · simpa only [hPeval] using he
  intro a ha
  obtain ⟨he0, hball, hz⟩ := heprop a ((hPeval a) ▸ ha)
  refine ⟨he0, fun u hu => (hPeval u).symm ▸ hball u hu, ?_⟩
  intro T hST haT r hr hrT z hzT
  choose shift _ hshift using fun l => hz (z l)
  let πT : baseField T := ⟨π, hST π.property⟩
  let zT (l : Fin 2) : baseField T := ⟨z l, hzT l⟩
  let zstar (l : Fin 2) : baseField T := zT l + (shift l : baseField T) * πT
  have hzstar (l : Fin 2) : (zstar l : VF M) = z l + (shift l : VF M) * (π : VF M) := by
    simp [zstar, zT, πT]
  have hstar (l : Fin 2) : InMax ((zstar l : VF M) - z l) := by
    rw [hzstar, add_sub_cancel_left, inMax_iff, Valuation.map_mul]
    have hnat (j : ℕ) : v (j : VF M) ≤ 1 := by
      induction j with
      | zero => rw [Nat.cast_zero, Valuation.map_zero]; exact zero_le
      | succ j ih =>
        rw [Nat.cast_succ]
        exact v.map_add_le ih v.map_one.le
    have hn := hnat (shift l)
    exact (mul_le_mul_of_nonneg_right hn zero_le).trans_lt (by
      rw [one_mul]
      exact (inMax_iff _).mp hπ)
  have haBall : a ∈ ball a (e a) := by
    intro j
    rw [sub_self, value_lt_iff, Valuation.map_zero]
    exact pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr he0)
  have hconst (l : Fin 2) (u : Fin n → VF M) (hu : u ∈ ball a (e a)) (ik : I) :
      leadingTerm (MvPolynomial.eval (Fin.snoc u (zstar l : VF M)) (Q₀ (some ik))) =
        leadingTerm (MvPolynomial.eval (Fin.snoc a (zstar l : VF M)) (Q₀ (some ik))) ∧
      MvPolynomial.eval (Fin.snoc a (zstar l : VF M)) (Q₀ (some ik)) ≠ 0 := by
    rw [hzstar]
    simpa only [Q, Function.comp_apply, Equiv.apply_symm_apply] using
      hshift l u hu (F.symm (some ik))
  let C (l : Fin 2) (ik : I) : baseField T :=
    ⟨MvPolynomial.eval (Fin.snoc a (zstar l : VF M)) (Q₀ (some ik)),
      eval_mem_base (fun d => hST (hQS (some ik) d)) (fun j =>
        Fin.lastCases (by rw [Fin.snoc_last]; exact (zstar l).property)
          (fun i => by rw [Fin.snoc_castSucc]; exact haT i) j)⟩
  have hC (l : Fin 2) (ik : I) : C l ik ≠ 0 :=
    fun h => (hconst l a haBall ik).2 (congrArg Subtype.val h)
  let rT : baseField T := ⟨r, hrT⟩
  let cutoffs := insert rT ((Finset.univ : Finset (Fin 2 × I × I)).image
    fun ⟨l, i, j⟩ => C l i / C l j)
  have hcut (x : baseField T) (hx : x ∈ cutoffs) : x ≠ 0 := by
    rcases Finset.mem_insert.mp hx with h | h
    · subst x
      exact fun h => hr (congrArg Subtype.val h)
    · obtain ⟨⟨l, i, j⟩, _, rfl⟩ := Finset.mem_image.mp h
      exact div_ne_zero (hC l i) (hC l j)
  obtain ⟨s, hs, hs1, hsmall⟩ := exists_smaller_value T cutoffs hcut
  refine ⟨s, fun l => zstar l, hs, s.property, (value_le_iff _ _).mpr
    ((hsmall rT (Finset.mem_insert_self _ _)).le),
    fun l => ⟨(zstar l).property, hstar l⟩, ?_⟩
  intro l u hu i
  by_cases hRi : R i = 0
  · simp [hRi]
  let D := (inZ (R i)).support
  have hD : D.Nonempty := Polynomial.support_nonempty.mpr (inZ_ne_zero hRi)
  let k := D.min' hD
  have hk : k ∈ D := Finset.min'_mem _ _
  let index (j : ℕ) (hj : j ∈ D) : I := ⟨⟨i, j⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let c (w : Fin n → VF M) (j : ℕ) := MvPolynomial.eval (Fin.snoc w (zstar l : VF M))
    ((inZ (R i)).coeff j)
  have hRV (w : Fin n → VF M) (hw : w ∈ ball a (e a)) (j : ℕ) (hj : j ∈ D) :
      leadingTerm (c w j) = leadingTerm (c a j) ∧ c a j ≠ 0 :=
    hconst l w hw (index j hj)
  have hdom (w : Fin n → VF M) (hw : w ∈ ball a (e a)) (j : ℕ) (hj : j ∈ D.erase k) :
      v (c w j * (s : VF M) ^ j) < v (c w k * (s : VF M) ^ k) := by
    have hjD := Finset.mem_of_mem_erase hj
    have hkj : k < j := lt_of_le_of_ne (Finset.min'_le _ _ hjD) (Ne.symm (Finset.ne_of_mem_erase hj))
    have hratio := hsmall _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
      (Finset.mem_univ (l, index k hk, index j hjD))))
    change v (s : VF M) < v (c a k / c a j) at hratio
    have hpos : 0 < v (c a j) := pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr (hRV a haBall j hjD).2)
    rw [Valuation.map_div, lt_div_iff₀ hpos] at hratio
    simp only [Valuation.map_mul, Valuation.map_pow,
      val_eq_of_leadingTerm_eq (hRV w hw j hjD).1, val_eq_of_leadingTerm_eq (hRV w hw k hk).1]
    have hpow : v (s : VF M) ^ (j - k) ≤ v (s : VF M) := by
      conv_rhs => rw [← pow_one (v (s : VF M))]
      exact pow_le_pow_right_of_le_one' hs1.le (by omega)
    have hm : v (c a j) * v (s : VF M) ^ (j - k) < v (c a k) :=
      (mul_le_mul_of_nonneg_left hpow zero_le).trans_lt (by simpa [mul_comm] using hratio)
    have hjk : j = j - k + k := by omega
    have hp : v (s : VF M) ^ j = v (s : VF M) ^ (j - k) * v (s : VF M) ^ k :=
      (congrArg ((v (s : VF M)) ^ ·) hjk).trans (pow_add _ _ _)
    rw [hp, ← mul_assoc]
    exact mul_lt_mul_of_pos_right hm (pow_pos (pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr hs)) _)
  have hu0 : c u k ≠ 0 := v.ne_zero_iff.mp (by
    rw [val_eq_of_leadingTerm_eq (hRV u hu k hk).1]
    exact v.ne_zero_iff.mpr (hRV a haBall k hk).2)
  rw [eval_snoc_leadingTerm _ _ _ hs k hk hu0 (hdom u hu),
    eval_snoc_leadingTerm _ _ _ hs k hk (hRV a haBall k hk).2 (hdom a haBall)]
  exact leadingTerm_mul_congr (hRV u hu k hk).1 _

/-- Small fibres in the second VF block imply small total VF dimension. -/
theorem thm56_vfDimension_lt_of_fibres {G : Type} [LinearOrderedCommGroupWithZero G]
    [Valued (VF M) G] {m n : ℕ} (E : Set (DiamondIntegral.Section2.Mixed M (m + n) 0))
    (hE : ∀ a : Fin m → VF M, DiamondIntegral.Section2.vfDimension
      {q : DiamondIntegral.Section2.Mixed M n 0 | (Fin.append a q.1, q.2) ∈ E} < (n : WithBot ℕ)) :
    DiamondIntegral.Section2.vfDimension E < ((m + n : ℕ) : WithBot ℕ) := by
  apply lt_of_le_of_ne (DiamondIntegral.Section2.vfDimension_le_arity E)
  intro he
  obtain ⟨t, D, hD⟩ := (DiamondIntegral.Section2.lemma_2_17 E).mp he
  let a := D.centre ∘ Fin.castAdd n
  let D' : ValuedPolydisc (Valued.v : Valuation (VF M) G) n :=
    ⟨D.centre ∘ Fin.natAdd m, D.step ∘ Fin.natAdd m, fun i => D.step_ne_zero (Fin.natAdd m i)⟩
  have hbox : D'.carrier ⊆ DiamondIntegral.Section2.vfFibre
      {q : DiamondIntegral.Section2.Mixed M n 0 | (Fin.append a q.1, q.2) ∈ E} t := by
    intro y hy
    apply hD
    change ∀ i, Valued.v (Fin.append a y i - D.centre i) < Valued.v (D.step i)
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      change Valued.v (D.centre (Fin.castAdd n j) - D.centre (Fin.castAdd n j)) < _
      rw [sub_self, Valuation.map_zero]
      exact pos_iff_ne_zero.mpr (Valued.v.ne_zero_iff.mpr (D.step_ne_zero _))
    · rw [Fin.append_right]
      exact hy j
  exact (hE a).ne ((DiamondIntegral.Section2.lemma_2_17 _).mpr ⟨t, D', hbox⟩)

/-- A perturbation by a vector in the maximal ideal stays in the original frequency ball. -/
theorem thm56_affine_mem_ball {n : ℕ} {a b h : Fin n → VF M} {e r : VF M}
    (hb : b ∈ ball a e) (hr : vfValue e ≤ vfValue r) (hh : ∀ i, InMax (h i)) :
    (fun i => b i + r * h i) ∈ ball a e := by
  intro i
  apply (value_lt_iff _ _).mpr
  rw [show b i + r * h i - a i = (b i - a i) + r * h i by ring]
  apply v.map_add_lt ((value_lt_iff _ _).mp (hb i))
  rw [Valuation.map_mul]
  have hp : 0 < v e := (zero_le : 0 ≤ v (b i - a i)).trans_lt ((value_lt_iff _ _).mp (hb i))
  exact (mul_le_mul_of_nonneg_right ((value_le_iff _ _).mp hr) zero_le).trans_lt
    (mul_lt_of_lt_one_right hp ((inMax_iff _).mp (hh i)))

section Averaging

variable {hc : CanonicalStructure.IsCanonical (M := M)}

private theorem ext_mem (S : PaperBase M) {n : ℕ} (a : Fin n → VF M) (i : Fin n) :
    (a i).val ∈ ((ext hc S a).base : Set M) :=
  S.mem_extend hc (vfTup a) (vfTup_iVF a) i

private theorem ext_le_of_parameters {S T : PaperBase M} (hST : S.base ≤ T.base)
    {n : ℕ} (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (T.base : Set M)) :
    (ext hc S a).base ≤ T.base := by
  intro x hx
  apply T.isBase.dclClosed
  refine definableClosure_mono ?_ hx
  rintro y (hy | ⟨i, rfl⟩)
  · exact hST hy
  · exact ha i

private theorem add_mem_base (S : PaperBase M) {x y : VF M}
    (hx : x.val ∈ (S.base : Set M)) (hy : y.val ∈ (S.base : Set M)) :
    (x + y).val ∈ (S.base : Set M) :=
  (baseField S).add_mem hx hy

private theorem bdd_eq_of_arity_zero {T : PaperBase M} {n : ℕ} {A B : BddObj hc T n}
    (hA : A.1.arity = 0) (hB : B.1.arity = 0)
    (hdom : ∀ y (tA : Fin A.1.arity → CanonicalRV.RVSort M)
      (tB : Fin B.1.arity → CanonicalRV.RVSort M),
      (y, tA) ∈ A.1.domain.carrier ↔ (y, tB) ∈ B.1.domain.carrier)
    (hform : ∀ (p : A.1.domain) (q : B.1.domain), p.val.1 = q.val.1 →
      (gammaGroundFormValue A.1.form p).val = (gammaGroundFormValue B.1.form q).val) : A = B := by
  apply Subtype.ext
  obtain ⟨⟨kA, XA, fA, ωA⟩, hBA⟩ := A
  obtain ⟨⟨kB, XB, fB, ωB⟩, hBB⟩ := B
  dsimp only at hA hB
  subst kA
  subst kB
  have hX : XA = XB := by
    have he : XA.carrier = XB.carrier := Set.ext (fun (y, t) => hdom y t t)
    cases XA
    cases XB
    cases he
    rfl
  subst XB
  have hω : ωA = ωB := by
    apply GammaGroundMap.ext
    intro p
    apply Subtype.ext
    apply (Equiv.cast (gammaCarrier hc)).injective
    exact Subtype.ext (hform p p rfl)
  subst ωB
  rfl

/-- The domain and form of a phase shift of a Bernstein datum, on any permitted base. -/
def IsBernShift {T : PaperBase M} {n : ℕ} (G : MvPolynomial (Fin n) (VF M))
    (b : Fin n → VF M) (γ : Γ M) (ζ : VF M) (A : Obj hc T n) : Prop :=
  A.arity = 0 ∧
    (∀ p : (rawMixedSpace (M := M) n A.arity).Carrier, p ∈ A.domain.carrier ↔
      MvPolynomial.eval p.1 G ≠ 0 ∧ (∀ i, (γ⁻¹).val ≤ vfValue (p.1 i)) ∧
        InMax (dotVF b p.1 - ζ)) ∧
    ∀ p : A.domain, (gammaGroundFormValue A.form p).val = vfValue (MvPolynomial.eval p.val.1 G)

private theorem isBernShift_of_isShift {S T : PaperBase M} (hST : S.base ≤ T.base)
    {n : ℕ} {G : MvPolynomial (Fin n) (VF M)} {b : Fin n → VF M} {γ : Γ M}
    {D : ExpDatum hc S n} {ζ : VF M} {A : Obj hc T n}
    (hD : IsBernD hc G b γ D) (hA : IsShift hST D ζ A) :
    IsBernShift G b γ ζ A := by
  obtain ⟨hd0, hdmem, hdf, hdξ⟩ := hD
  obtain ⟨X, hX, hζ, rfl⟩ := hA
  refine ⟨hd0, fun p => ?_, fun p => hdf ⟨p.val, hX p.property⟩⟩
  change p ∈ X.carrier ↔ _
  rw [hζ]
  constructor
  · rintro ⟨hp, hphase⟩
    exact ⟨(hdmem p).mp hp |>.1, (hdmem p).mp hp |>.2, by rwa [hdξ] at hphase⟩
  · rintro ⟨hnz, hbox, hphase⟩
    exact ⟨(hdmem p).mpr ⟨hnz, hbox⟩, by rwa [hdξ]⟩

private theorem isBernShift_baseChange {S T : PaperBase M} (hST : S.base ≤ T.base)
    {n : ℕ} {G : MvPolynomial (Fin n) (VF M)} {b : Fin n → VF M} {γ : Γ M}
    {ζ : VF M} {A : Obj hc S n} (h : IsBernShift G b γ ζ A) :
    IsBernShift G b γ ζ (objBaseChange hc hST A) :=
  h

private theorem isAvg_baseChange {S T : PaperBase M} (hST : S.base ≤ T.base)
    {n : ℕ} {G : MvPolynomial (Fin n) (VF M)} {b : Fin n → VF M} {r s ζ : VF M}
    {A : Obj hc S (n + n)} (h : IsAvg hc G b r s ζ A) :
    IsAvg hc G b r s ζ (objBaseChange hc hST A) :=
  h

private theorem avg_unique {T : PaperBase M} {n : ℕ} {G : MvPolynomial (Fin n) (VF M)}
    {b : Fin n → VF M} {r s ζ : VF M} {A B : BddObj hc T (n + n)}
    (hA : IsAvg hc G b r s ζ A.1) (hB : IsAvg hc G b r s ζ B.1) : A = B := by
  refine bdd_eq_of_arity_zero hA.1 hB.1 (fun y tA tB => ?_)
    (fun p q h => ?_)
  · exact ((hA.2.1 (y, tA))).trans ((hB.2.1 (y, tB))).symm
  · rw [hA.2.2, hB.2.2, h]

private theorem bernShift_unique {T : PaperBase M} {n : ℕ} {G : MvPolynomial (Fin n) (VF M)}
    {b : Fin n → VF M} {γ : Γ M} {ζ : VF M} {A B : BddObj hc T n}
    (hA : IsBernShift G b γ ζ A.1) (hB : IsBernShift G b γ ζ B.1) : A = B := by
  refine bdd_eq_of_arity_zero hA.1 hB.1 (fun y tA tB => ?_)
    (fun p q h => ?_)
  · exact ((hA.2.1 (y, tA))).trans ((hB.2.1 (y, tB))).symm
  · rw [hA.2.2, hB.2.2, h]

private theorem bddProduct_baseChange {S T : PaperBase M} (hST : S.base ≤ T.base)
    {m n : ℕ} (A : BddObj hc S m) (B : BddObj hc S n) :
    bddObjBaseChange hc hST (bddProduct hc S A B) =
      bddProduct hc T (bddObjBaseChange hc hST A) (bddObjBaseChange hc hST B) := by
  apply Subtype.ext
  change objBaseChange hc hST (A.1.product B.1) =
    (objBaseChange hc hST A.1).product (objBaseChange hc hST B.1)
  unfold objBaseChange GammaGroundMeasuredVFData.monoBase GammaGroundMeasuredVFData.product
  congr 1

private theorem mPow_baseChange {S T : PaperBase M} (hST : S.base ≤ T.base) (n : ℕ) :
    bddObjBaseChange hc hST (mPow hc S n) = mPow hc T n := by
  induction n with
  | zero =>
    apply Subtype.ext
    unfold mPow bddObjBaseChange bddUnit objBaseChange GammaGroundMeasuredVFData.monoBase
      GammaGroundMeasuredVFData.unit
    congr 1
  | succ n ih =>
    have hM : bddObjBaseChange hc hST (bddM hc S) = bddM hc T := by
      apply Subtype.ext
      unfold bddObjBaseChange bddM objBaseChange GammaGroundMeasuredVFData.monoBase objM
      congr 1
    rw [mPow, bddProduct_baseChange, ih, hM, mPow]

variable [CharZero (VF M)] {Gv : Type} [LinearOrderedCommGroupWithZero Gv] [Valued (VF M) Gv]
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

/-- Lemma 5.11(b) over any base containing the parameters of the averaging identity. -/
private theorem lemma511_over (h511 : Lemma511 hc hv)
    {S T : PaperBase M} (hST : S.base ≤ T.base) {n : ℕ}
    {G : MvPolynomial (Fin n) (VF M)} (hG : G ≠ 0) (hGS : CoeffsIn S G)
    {b : Fin n → VF M} (hb : ∀ i, (b i).val ∈ (T.base : Set M))
    {r s c t : VF M} (hr : r ≠ 0) (hs : s ≠ 0) (hrs : vfValue r ≤ vfValue s)
    (hrT : r.val ∈ (T.base : Set M)) (hsT : s.val ∈ (T.base : Set M))
    (hcT : c.val ∈ (T.base : Set M)) (htT : t.val ∈ (T.base : Set M)) (ht : InO t)
    {Ac Act : BddObj hc T (n + n)} {Wc Wct : BddObj hc T n}
    (hAc : IsAvg hc G b r s c Ac.1) (hAct : IsAvg hc G b r s (c + t) Act.1)
    (hWc : IsBernShift G b (finiteValue r hr) c Wc.1)
    (hWct : IsBernShift G b (finiteValue r hr) (c + t) Wct.1) :
    bddKClass hc hv T Ac - bddKClass hc hv T Act =
      bddKClass hc hv T (bddProduct hc T (mPow hc T n) Wc) -
        bddKClass hc hv T (bddProduct hc T (mPow hc T n) Wct) := by
  let a := Fin.append b ![r, s, c, t]
  let U := ext hc S a
  have hSU : S.base ≤ U.base := le_ext hc S a
  have hUT : U.base ≤ T.base := ext_le_of_parameters hST a (fun j => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa only [a, Fin.append_left] using hb i
    · dsimp only [a]
      rw [Fin.append_right]
      fin_cases i
      · exact hrT
      · exact hsT
      · exact hcT
      · exact htT)
  have hbU (i : Fin n) : (b i).val ∈ (U.base : Set M) := by
    simpa only [a, Fin.append_left] using (ext_mem (hc := hc) S a (Fin.castAdd 4 i))
  have hparam (i : Fin 4) : (![r,s,c,t] i : VF M).val ∈ (U.base : Set M) := by
    simpa only [a, Fin.append_right] using (ext_mem (hc := hc) S a (Fin.natAdd n i))
  have hrU : r.val ∈ (U.base : Set M) := hparam 0
  have hsU : s.val ∈ (U.base : Set M) := hparam 1
  have hcU : c.val ∈ (U.base : Set M) := hparam 2
  have htU : t.val ∈ (U.base : Set M) := hparam 3
  have hctU := add_mem_base U hcU htU
  obtain ⟨hA, heq⟩ := h511 S G hG hGS b r s hr hs hrs
  obtain ⟨Bc, hBc⟩ := hA U hSU c hbU hrU hsU hcU
  obtain ⟨Bct, hBct⟩ := hA U hSU (c + t) hbU hrU hsU hctU
  obtain ⟨D, hD⟩ := (bernDatum hc S G hG hGS).1 U hSU b r hr hbU hrU
  obtain ⟨Vc, hVc⟩ := def51Shift hc U U (le_refl _) D c hcU
  obtain ⟨Vct, hVct⟩ := def51Shift hc U U (le_refl _) D (c + t) hctU
  have hLocal :
      bddKClass hc hv U Bc - bddKClass hc hv U Bct =
        bddKClass hc hv U (bddProduct hc U (mPow hc U n) Vc) -
          bddKClass hc hv U (bddProduct hc U (mPow hc U n) Vct) :=
    heq c t ht Bc Bct D Vc Vct hBc hBct hD hVc hVct
  have h := congrArg (bddKBaseChange hc hUT hv (n + n)) hLocal
  simp only [map_sub, bddKBaseChange_class, bddProduct_baseChange, mPow_baseChange] at h
  have hcEq : bddObjBaseChange hc hUT Bc = Ac :=
    avg_unique (isAvg_baseChange hUT hBc) hAc
  have hctEq : bddObjBaseChange hc hUT Bct = Act :=
    avg_unique (isAvg_baseChange hUT hBct) hAct
  have hVcEq : bddObjBaseChange hc hUT Vc = Wc :=
    bernShift_unique (isBernShift_baseChange hUT (isBernShift_of_isShift _ hD hVc)) hWc
  have hVctEq : bddObjBaseChange hc hUT Vct = Wct :=
    bernShift_unique (isBernShift_baseChange hUT (isBernShift_of_isShift _ hD hVct)) hWct
  rw [hcEq, hctEq, hVcEq, hVctEq] at h
  exact h

end Averaging

section Jacobian

open SpecialTransformations.Section9

private theorem single_castAdd_left {m n : ℕ} (j : Fin m) (t : VF M) :
    (Pi.single (Fin.castAdd n j) t : Fin (m + n) → VF M) ∘ Fin.castAdd n = Pi.single j t := by
  funext i
  simp only [Function.comp_apply, Pi.single_apply, Fin.castAdd_inj]

private theorem single_natAdd_right {m n : ℕ} (j : Fin n) (t : VF M) :
    (Pi.single (Fin.natAdd m j) t : Fin (m + n) → VF M) ∘ Fin.natAdd m = Pi.single j t := by
  funext i
  simp only [Function.comp_apply, Pi.single_apply, Fin.natAdd_inj]

private theorem single_natAdd_left {m n : ℕ} (j : Fin n) (t : VF M) :
    (Pi.single (Fin.natAdd m j) t : Fin (m + n) → VF M) ∘ Fin.castAdd n = 0 := by
  funext i
  simp only [Function.comp_apply, Pi.single_apply, Pi.zero_apply]
  apply ite_eq_right
  intro h
  have he : i.val = m + j.val := congrArg Fin.val h
  omega

private theorem partial_of_fixed_prefix {m n : ℕ}
    {f : (Fin (m + n) → VF M) → Fin (m + n) → VF M} {x : Fin (m + n) → VF M}
    (hf : ∀ y i, f y (Fin.castAdd n i) = y (Fin.castAdd n i))
    (i : Fin m) (j : Fin (m + n)) :
    HasVFPartialAt f x j (Fin.castAdd n i) (if Fin.castAdd n i = j then 1 else 0) := by
  intro ε
  refine ⟨1, fun t ht _ => ?_⟩
  rw [hf, hf]
  have he : (x + (Pi.single j t : Fin (m + n) → VF M)) (Fin.castAdd n i) - x (Fin.castAdd n i) -
      (if Fin.castAdd n i = j then 1 else 0) * t = 0 := by
    by_cases he : Fin.castAdd n i = j <;> simp [he]
  rw [he]
  exact gamma_lt_value_zero (ε * finiteValue t ht)

set_option maxHeartbeats 600000 in
/-- A VF map that fixes the first block has the Jacobian of its second-block slice. -/
theorem thm56_jacobian_eq_slice {m n : ℕ}
    {f : (Fin (m + n) → VF M) → Fin (m + n) → VF M} {x : Fin (m + n) → VF M}
    (hf : ∀ y i, f y (Fin.castAdd n i) = y (Fin.castAdd n i)) {J : VF M}
    (hJ : HasVFJacobianAt f x J) :
    HasVFJacobianAt (fun y => f (Fin.append (x ∘ Fin.castAdd n) y) ∘ Fin.natAdd m)
      (x ∘ Fin.natAdd m) J := by
  obtain ⟨A, hd, rfl⟩ := hJ
  let B := A.submatrix (Fin.natAdd m) (Fin.natAdd m)
  refine ⟨B, fun i j => ?_, ?_⟩
  · intro ε
    obtain ⟨δ, hδ⟩ := hd (Fin.natAdd m i) (Fin.natAdd m j) ε
    refine ⟨δ, fun t ht hnear => ?_⟩
    have hshift : Fin.append (x ∘ Fin.castAdd n)
        (x ∘ Fin.natAdd m + (Pi.single j t : Fin n → VF M)) = x + Pi.single (Fin.natAdd m j) t := by
      funext l
      refine Fin.addCases (fun k => ?_) (fun k => ?_) l
      · rw [Fin.append_left, Pi.add_apply]
        change x (Fin.castAdd n k) = x (Fin.castAdd n k) +
          ((Pi.single (Fin.natAdd m j) t : Fin (m + n) → VF M) ∘ Fin.castAdd n) k
        rw [single_natAdd_left, Pi.zero_apply, add_zero]
      · rw [Fin.append_right, Pi.add_apply, Pi.add_apply]
        change x (Fin.natAdd m k) + (Pi.single j t : Fin n → VF M) k =
          x (Fin.natAdd m k) +
          ((Pi.single (Fin.natAdd m j) t : Fin (m + n) → VF M) ∘ Fin.natAdd m) k
        rw [single_natAdd_right]
    have hcentre : Fin.append (x ∘ Fin.castAdd n) (x ∘ Fin.natAdd m) = x := by
      funext k
      refine Fin.addCases (fun j => ?_) (fun j => ?_) k
      · simp only [Fin.append_left, Function.comp_apply]
      · simp only [Fin.append_right, Function.comp_apply]
    simp only [Function.comp_apply, hshift, hcentre, B, Matrix.submatrix_apply]
    exact hδ t ht hnear
  · let e : Fin m ⊕ Fin n ≃ Fin (m + n) := finSumFinEquiv
    let C := A.submatrix (Fin.natAdd m) (Fin.castAdd n)
    have hblock : A.submatrix e e = Matrix.fromBlocks 1 0 C B := by
      ext i j
      rcases i with i | i <;> rcases j with j | j
      · have h := (hd (Fin.castAdd n i) (Fin.castAdd n j)).unique
          (partial_of_fixed_prefix hf i (Fin.castAdd n j))
        simpa only [e, finSumFinEquiv_apply_left, Matrix.submatrix_apply,
          Matrix.fromBlocks_apply₁₁, Matrix.one_apply, Fin.castAdd_inj] using h
      · have hne : Fin.castAdd n i ≠ Fin.natAdd m j := by
          intro he
          have h : i.val = m + j.val := congrArg Fin.val he
          omega
        have h := (hd (Fin.castAdd n i) (Fin.natAdd m j)).unique
          (partial_of_fixed_prefix hf i (Fin.natAdd m j))
        simpa only [e, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, ite_eq_right hne] using h
      · rfl
      · rfl
    rw [← Matrix.det_submatrix_equiv_self e A, hblock, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, one_mul]

end Jacobian

section Family

set_option allowUnsafeReducibility true in
attribute [local reducible] SpecialTransformations.DefinableGeometry.Space.prod
  SpecialTransformations.DefinableGeometry.Space.ofEmbedding
  SpecialTransformations.Section4.rawMixedSpace
  SpecialTransformations.Section4.rawVFSpace SpecialTransformations.Section4.rawRVSpace

open IntegrationInACVF.Section7

variable {hc : CanonicalStructure.IsCanonical (M := M)}

omit [M ⊨ Axioms.ACVF] in
private theorem definable_symbol {ι : Type} {S : Set M} {k : ℕ} (fn : LRV.Functions k)
    (f : Fin k → (ι → M) → M) (hf : ∀ i, S.DefinableFun LRV (f i)) :
    S.DefinableFun LRV (fun z => Structure.funMap (L := LRV) fn (fun i => f i z)) :=
  ((Set.DefinableFun.fun_symbol (M := M) (L := LRV) fn).of_empty).comp hf

omit [M ⊨ Axioms.ACVF] in
private theorem definable_rv {ι : Type} {S : Set M} {f : (ι → M) → M}
    (hf : S.DefinableFun LRV f) : S.DefinableFun LRV (fun z => iRv (f z)) := by
  have h := definable_symbol Fn.rvMap ![f] (fun i => by fin_cases i; exact hf)
  convert h using 1
  funext z
  exact congrArg (Structure.funMap (L := LRV) Fn.rvMap) (funext fun i => by fin_cases i; rfl)

omit [M ⊨ Axioms.ACVF] in
private theorem definable_rvOne {ι : Type} (S : Set M) :
    S.DefinableFun LRV (fun _ : ι → M => (iRVOne : M)) := by
  have h := definable_symbol Fn.rvOne (Fin.elim0 : Fin 0 → (ι → M) → M)
    (S := S) (fun i => i.elim0)
  convert h using 1
  funext z
  exact congrArg (Structure.funMap (L := LRV) Fn.rvOne) (funext fun i => i.elim0)

omit [M ⊨ Axioms.ACVF] in
private theorem definable_rv_le {ι : Type} {S : Set M} {f g : (ι → M) → M}
    (hf : S.DefinableFun LRV f) (hg : S.DefinableFun LRV g) :
    S.Definable LRV {z | iLe (f z) (g z)} := by
  have hrel : (∅ : Set M).Definable LRV {w : Fin 2 → M | iLe (w 0) (w 1)} :=
    Set.empty_definable_iff.mpr
      ⟨Relations.formula₂ (L := LRV) Rel.rvLe (.var 0) (.var 1), Set.ext fun w =>
        (Formula.realize_rel₂ (L := LRV) (R := Rel.rvLe)
          (t₁ := .var 0) (t₂ := .var 1) (v := w)).symm⟩
  let F (z : ι → M) : Fin 2 → M := ![f z, g z]
  have hF : S.DefinableMap LRV F := by
    intro i
    fin_cases i
    · exact hf
    · exact hg
  exact (hrel.mono (Set.empty_subset _)).preimage_map hF

private theorem definable_poly_eval (S : PaperBase M) {ι σ : Type} (j : σ → ι)
    (P : MvPolynomial σ (VF M)) (hP : CoeffsIn S P) :
    ∃ f : (ι → M) → M, (S.base : Set M).DefinableFun LRV f ∧
      ∀ (w : ι → M) (y : σ → VF M), (∀ i, w (j i) = (y i).val) →
        f w = (MvPolynomial.eval y P).val := by
  obtain ⟨Q, rfl⟩ := (coeffsIn_iff_range S P).mp hP
  clear hP
  induction Q using MvPolynomial.induction_on with
  | C a =>
    exact ⟨fun _ => (a : VF M).val, LRV.definableFun_const ι a.property, by simp⟩
  | add p q ihp ihq =>
    obtain ⟨f, hf, hfv⟩ := ihp
    obtain ⟨g, hg, hgv⟩ := ihq
    have h := definable_symbol Fn.vfAdd ![f, g] (fun i => by fin_cases i <;> assumption)
    refine ⟨fun w => iVFAdd (f w) (g w), ?_, ?_⟩
    · convert h using 1
      funext w
      exact congrArg (Structure.funMap (L := LRV) Fn.vfAdd) (funext fun i => by fin_cases i <;> rfl)
    · intro w y hy
      rw [(MvPolynomial.map (baseField S).subtype).map_add,
        (MvPolynomial.eval y).map_add]
      change iVFAdd (f w) (g w) = _
      rw [hfv w y hy, hgv w y hy]
      rfl
  | mul_X p i ih =>
    obtain ⟨f, hf, hfv⟩ := ih
    let g (w : ι → M) := w (j i)
    have hg : (S.base : Set M).DefinableFun LRV g := Set.DefinableFun.proj LRV
    have h := definable_symbol Fn.vfMul ![f, g] (fun i => by fin_cases i <;> assumption)
    refine ⟨fun w => iVFMul (f w) (g w), ?_, ?_⟩
    · convert h using 1
      funext w
      exact congrArg (Structure.funMap (L := LRV) Fn.vfMul) (funext fun i => by fin_cases i <;> rfl)
    · intro w y hy
      rw [(MvPolynomial.map (baseField S).subtype).map_mul, MvPolynomial.map_X,
        (MvPolynomial.eval y).map_mul, MvPolynomial.eval_X]
      change iVFMul (f w) (w (j i)) = _
      rw [hfv w y hy, hy]
      rfl

private theorem inO_iff_iLe (a : VF M) : InO a ↔ iLe iRVOne (iRv a.val) := by
  let t := DiamondIntegral.Section2.rv M a
  change (1 : Γ M).val ≤ Values.vrv t ↔ iLe iRVOne t.val
  simpa only [RVOperations.one_val, RVOperations.vrv_one, Values.gamma_val_one] using
    (Values.vrv_le_iff 1 t)

private theorem inMax_iff_iLe (a : VF M) : InMax a ↔ ¬ iLe (iRv a.val) iRVOne := by
  let t := DiamondIntegral.Section2.rv M a
  have h : iLe t.val iRVOne ↔ Values.vrv t ≤ (1 : Γ M).val := by
    simpa only [RVOperations.one_val, RVOperations.vrv_one, Values.gamma_val_one] using
      (Values.vrv_le_iff t 1).symm
  exact lt_iff_not_ge.trans (not_congr h.symm)

def bernParam {n : ℕ} (u : Fin n → VF M) (z s : VF M) : Fin ((n + 1) + 1) → VF M :=
  Fin.snoc (Fin.snoc u z) s

def bernParameterSet (n : ℕ) : Set (Fin ((n + 1) + 1) → VF M) :=
  {p | p (Fin.last (n + 1)) ≠ 0}

private theorem bernParameterSet_definable (S : PaperBase M) (n : ℕ) :
    (S.base : Set M).Definable LRV (vfTup '' bernParameterSet (M := M) n) := by
  let d := (n + 1) + 1
  let Q := rawVFSpace (M := M) d
  have hne : (S.base : Set M).Definable LRV
      {w : Fin d → M | w (Fin.last (n + 1)) ≠ iVFZero} :=
    ((Set.DefinableFun.proj (L := LRV) (A := (S.base : Set M)) (i := Fin.last (n + 1))).ofPred_eq
      (LRV.definableFun_const _ (show (0 : VF M).val ∈ (S.base : Set M) from (baseField S).zero_mem))).compl
  have hEq : vfTup '' bernParameterSet (M := M) n =
      Q.domain ∩ {w : Fin d → M | w (Fin.last (n + 1)) ≠ iVFZero} := by
    ext w
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, rfl⟩, fun h => hp (Subtype.ext h)⟩
    · rintro ⟨⟨p, rfl⟩, hp⟩
      exact ⟨p, fun h => hp (congrArg Subtype.val h), rfl⟩
  rw [hEq]
  exact (Q.domain_definable.mono (Set.empty_subset _)).inter hne

set_option maxHeartbeats 2400000 in
/-- A definable family for the phase fibres used in Lemma 5.9. -/
private theorem exists_bern_family (S : PaperBase M) {n : ℕ}
    (G : MvPolynomial (Fin n) (VF M)) (hG : CoeffsIn S G) :
    ∃ (X : GammaGroundDefSet hc S.toGammaGroundContext.base
        (rawMixedSpace (M := M) (((n + 1) + 1) + n) 0))
      (ω : GammaGroundVolumeForm hc S.toGammaGroundContext.base X),
      (∀ (u : Fin n → VF M) (z s : VF M) (y : Fin n → VF M),
        (Fin.append (bernParam u z s) y, Fin.elim0) ∈ X.carrier ↔
          s ≠ 0 ∧ MvPolynomial.eval y G ≠ 0 ∧
            (∀ i, InO (s * y i)) ∧ InMax (dotVF u y - z)) ∧
      ∀ p : X, (gammaGroundFormValue ω p).val =
        vfValue (MvPolynomial.eval (fun i => p.val.1 (Fin.natAdd ((n + 1) + 1) i)) G) := by
  let l := (n + 1) + 1
  let k := l + n
  let Q := rawMixedSpace (M := M) k 0
  let S₀ := (S.base : Set M)
  let xi (j : Fin n) : Fin k := Fin.castAdd n (Fin.castSucc (Fin.castSucc j))
  let zi : Fin k := Fin.castAdd n (Fin.castSucc (Fin.last n))
  let si : Fin k := Fin.castAdd n (Fin.last (n + 1))
  let yi : Fin n → Fin k := Fin.natAdd l
  let P : MvPolynomial (Fin k) (VF M) :=
    (∑ i, MvPolynomial.X (xi i) * MvPolynomial.X (yi i)) - MvPolynomial.X zi
  let C (i : Fin n) : MvPolynomial (Fin k) (VF M) := MvPolynomial.X si * MvPolynomial.X (yi i)
  let f := MvPolynomial.map (σ := Fin k) (baseField S).subtype
  have hXmem (i : Fin k) : MvPolynomial.X i ∈ f.range :=
    ⟨MvPolynomial.X i, MvPolynomial.map_X _ _⟩
  have hP : CoeffsIn S P := (coeffsIn_iff_range S P).mpr
    (f.range.sub_mem (f.range.sum_mem fun i _ => f.range.mul_mem (hXmem (xi i)) (hXmem (yi i)))
      (hXmem zi))
  have hC (i : Fin n) : CoeffsIn S (C i) := (coeffsIn_iff_range S (C i)).mpr
    (f.range.mul_mem (hXmem si) (hXmem (yi i)))
  obtain ⟨g, hg, hgv⟩ := definable_poly_eval S (fun i => Sum.inl (yi i) : Fin n → Fin k ⊕ Fin 0) G hG
  obtain ⟨ph, hph, hphv⟩ := definable_poly_eval S (Sum.inl : Fin k → Fin k ⊕ Fin 0) P hP
  choose bd hbd hbdv using fun i => definable_poly_eval S (Sum.inl : Fin k → Fin k ⊕ Fin 0) (C i) (hC i)
  let pred (w : Fin k ⊕ Fin 0 → M) : Prop :=
    w (.inl si) ≠ iVFZero ∧ g w ≠ iVFZero ∧
      (∀ i, iLe iRVOne (iRv (bd i w))) ∧ ¬ iLe (iRv (ph w)) iRVOne
  have hzero : S₀.DefinableFun LRV (fun _ : (Fin k ⊕ Fin 0) → M => (iVFZero : M)) :=
    LRV.definableFun_const _ (show (0 : VF M).val ∈ S₀ from (baseField S).zero_mem)
  have hbdDef : S₀.Definable LRV {w | ∀ i, iLe iRVOne (iRv (bd i w))} := by
    have h := Set.definable_iInter_of_finite (fun i => definable_rv_le (definable_rvOne S₀)
      (definable_rv (hbd i)))
    convert h using 1
    ext w
    simp
  have hpred : S₀.Definable LRV {w | pred w} :=
    ((Set.DefinableFun.proj LRV).ofPred_eq hzero).compl.inter
      ((hg.ofPred_eq hzero).compl.inter (hbdDef.inter
        (definable_rv_le (definable_rv hph) (definable_rvOne S₀)).compl))
  let X : GammaGroundDefSet hc S.toGammaGroundContext.base Q :=
    ⟨{x | pred (mixedValues x)}, GammaGroundDefinable.of_real (by
      change S₀.Definable LRV (Q.preimage {x | pred (mixedValues x)})
      have he : Q.preimage {x | pred (mixedValues x)} = Q.domain ∩ {w | pred w} := by
        ext w
        constructor
        · rintro ⟨hw, hp⟩
          refine ⟨hw, ?_⟩
          change pred (mixedValues ((rawMixedSpace k 0).decode ⟨w, hw⟩)) at hp
          rw [mixedValues_decode] at hp
          exact hp
        · rintro ⟨hw, hp⟩
          refine ⟨hw, ?_⟩
          change pred (mixedValues ((rawMixedSpace k 0).decode ⟨w, hw⟩))
          rw [mixedValues_decode]
          exact hp
      rw [he]
      exact (Q.domain_definable.mono (Set.empty_subset _)).inter hpred)⟩
  let Y := GammaGroundDefSet.univ hc S.toGammaGroundContext.base (rawVFSpace (M := M) 1)
  let evalG : GammaGroundMap X Y :=
    GammaGroundMap.ofGlobal X Y (Map.ofCodes (DefSet.univ Q S₀)
      (fun x _ => MvPolynomial.eval (x.1 ∘ yi) G)
      (fun w _ => g w) (fun _ => hg)
      (fun w => ⟨fun _ => MvPolynomial.eval ((Q.decode w).1 ∘ yi) G, funext fun _ =>
        (hgv w.val ((Q.decode w).1 ∘ yi) (fun i =>
          (congrFun (mixedValues_decode w) (Sum.inl (yi i))).symm)).symm⟩)
      (fun w => by
        apply vfValues_injective
        rw [vfValues_decode]
        funext i
        exact hgv w.val ((Q.decode w).1 ∘ yi) (fun j =>
          (congrFun (mixedValues_decode w) (Sum.inl (yi j))).symm)))
      (fun _ => Set.mem_univ _)
  let Yval := GammaGroundDefSet.univ hc S.toGammaGroundContext.base (gammaTopSpace (M := M))
  let top : GammaGroundTopForm hc S.toGammaGroundContext.base X :=
    (GammaGroundMap.ofGlobal Y Yval (gammaTopValuationMap S₀) (fun _ => Set.mem_univ _)).comp evalG
  have htop (p : X) : (top p).val = vfValue (MvPolynomial.eval (p.val.1 ∘ yi) G) := rfl
  have hfinite (p : X) : (top p).val ≠ Values.infinity := by
    rw [htop]
    apply (DiamondIntegral.Section2.vfValue_eq_infinity_iff _).not.mpr
    have h := p.property
    change pred (mixedValues p.val) at h
    exact fun hz => h.2.1 ((hgv (mixedValues p.val) (p.val.1 ∘ yi) (fun _ => rfl)).trans
      (congrArg Subtype.val hz))
  refine ⟨X, top.finite hfinite, ?_, htop⟩
  intro u z s y
  let p : Q.Carrier := (Fin.append (bernParam u z s) y, Fin.elim0)
  have hxi (i : Fin n) : p.1 (xi i) = u i := by simp [p, xi, bernParam]
  have hzi : p.1 zi = z := by simp [p, zi, bernParam]
  have hsi : p.1 si = s := by simp [p, si, bernParam]
  have hyi (i : Fin n) : p.1 (yi i) = y i := by simp [p, yi]
  change pred (mixedValues p) ↔ _
  unfold pred
  simp only [hgv (mixedValues p) (p.1 ∘ yi) (fun _ => rfl),
    hphv (mixedValues p) p.1 (fun _ => rfl),
    hbdv _ (mixedValues p) p.1 (fun _ => rfl)]
  have hpy : p.1 ∘ yi = y := funext hyi
  let ev : MvPolynomial (Fin k) (VF M) →+* VF M := MvPolynomial.eval p.1
  let term (i : Fin n) : MvPolynomial (Fin k) (VF M) :=
    MvPolynomial.X (xi i) * MvPolynomial.X (yi i)
  have hterm (i : Fin n) : ev (term i) = u i * y i := by
    change ev (MvPolynomial.X (xi i) * MvPolynomial.X (yi i)) = _
    rw [ev.map_mul]
    change MvPolynomial.eval p.1 (MvPolynomial.X (xi i)) *
      MvPolynomial.eval p.1 (MvPolynomial.X (yi i)) = _
    rw [MvPolynomial.eval_X, MvPolynomial.eval_X, hxi, hyi]
  have hsum : ev (∑ i : Fin n, term i) = dotVF u y := by
    calc
      _ = ∑ i : Fin n, ev (term i) := MvPolynomial.eval_sum (Finset.univ : Finset (Fin n)) term p.1
      _ = _ := Finset.sum_congr rfl (fun i _ => hterm i)
  have hphase : MvPolynomial.eval p.1 P = dotVF u y - z := by
    change ev ((∑ i : Fin n, term i) - MvPolynomial.X zi) = _
    rw [ev.map_sub, hsum]
    have he : ev (MvPolynomial.X zi) = z := by
      change MvPolynomial.eval p.1 (MvPolynomial.X zi) = z
      rw [MvPolynomial.eval_X, hzi]
    rw [he]
  have hbound (i : Fin n) : MvPolynomial.eval p.1 (C i) = s * y i := by
    change ev (MvPolynomial.X si * MvPolynomial.X (yi i)) = _
    rw [ev.map_mul]
    change MvPolynomial.eval p.1 (MvPolynomial.X si) *
      MvPolynomial.eval p.1 (MvPolynomial.X (yi i)) = _
    rw [MvPolynomial.eval_X, MvPolynomial.eval_X, hsi, hyi]
  rw [hpy, hphase]
  simp only [mixedValues, Sum.elim_inl, vfValues, hsi, hbound,
    ← inO_iff_iLe, ← inMax_iff_iLe]
  have hne (x : VF M) : x.val ≠ iVFZero ↔ x ≠ 0 :=
    ⟨fun h e => h (congrArg Subtype.val e), fun h e => h (Subtype.ext e)⟩
  exact and_congr (hne s) (and_congr (hne (MvPolynomial.eval y G)) Iff.rfl)

end Family

section AveragingConclusion

variable {hc : CanonicalStructure.IsCanonical (M := M)}
variable [CharZero (VF M)] {Gv : Type} [LinearOrderedCommGroupWithZero Gv] [Valued (VF M) Gv]
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

/-- Equal averaging classes at the two phases give condition (5.1) with (j=n). -/
theorem thm56_cond51Over_of_avg_classes (h511 : Lemma511 hc hv)
    {S U T : PaperBase M} (hST : S.base ≤ T.base) (hUT : U.base ≤ T.base) {n : ℕ}
    {G : MvPolynomial (Fin n) (VF M)} (hG : G ≠ 0) (hGS : CoeffsIn S G)
    (b : Fin 2 → Fin n → VF M) (hb : ∀ i j, (b i j).val ∈ (T.base : Set M))
    (r : Fin 2 → VF M) (hr : ∀ i, r i ≠ 0)
    (hrT : ∀ i, (r i).val ∈ (T.base : Set M))
    {s c t : VF M} (hs : s ≠ 0) (hsT : s.val ∈ (T.base : Set M))
    (hrs : ∀ i, vfValue (r i) ≤ vfValue s)
    (hcT : c.val ∈ (T.base : Set M)) (htT : t.val ∈ (T.base : Set M)) (ht : InO t)
    (D : Fin 2 → ExpDatum hc U n)
    (hD : ∀ i, IsBernD hc G (b i) (finiteValue (r i) (hr i)) (D i))
    (Ac Act : Fin 2 → BddObj hc T (n + n))
    (hAc : ∀ i, IsAvg hc G (b i) (r i) s c (Ac i).1)
    (hAct : ∀ i, IsAvg hc G (b i) (r i) s (c + t) (Act i).1)
    (hcEq : bddKClass hc hv T (Ac 0) = bddKClass hc hv T (Ac 1))
    (hctEq : bddKClass hc hv T (Act 0) = bddKClass hc hv T (Act 1)) :
    Cond51Over hc hv T hUT D ![1, -1] c t n := by
  intro Wc Wct hWc hWct
  have he (i : Fin 2) := lemma511_over hv h511 hST hG hGS (hb i) (hr i) hs (hrs i)
    (hrT i) hsT hcT htT ht (hAc i) (hAct i)
    (isBernShift_of_isShift hUT (hD i) (hWc i))
    (isBernShift_of_isShift hUT (hD i) (hWct i))
  have heq := (he 0).symm.trans ((congrArg₂ Sub.sub hcEq hctEq).trans (he 1))
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_zsmul, neg_one_zsmul, sub_eq_add_neg] using sub_eq_sub_iff_sub_eq_sub.mp heq

end AveragingConclusion

section FibreIsomorphisms

variable {hc : CanonicalStructure.IsCanonical (M := M)}
variable {Gv : Type} [LinearOrderedCommGroupWithZero Gv] [Valued (VF M) Gv]

private theorem inO_mul_iff {s : VF M} (hs : s ≠ 0) (y : VF M) :
    InO (s * y) ↔ ((finiteValue s hs)⁻¹).val ≤ vfValue y := by
  let γ := finiteValue s hs
  change (1 : Γ M).val ≤ Values.vfValueHom (s * y) ↔ (γ⁻¹).val ≤ vfValue y
  rw [map_mul]
  change (1 : Γ M).val ≤ γ.val * vfValue y ↔ (γ⁻¹).val ≤ vfValue y
  constructor
  · intro h
    have hmul := mul_le_mul' (le_refl (γ⁻¹).val) h
    rw [Values.gamma_val_one, mul_one, ← mul_assoc, ← Values.gamma_val_mul, inv_mul_cancel,
      Values.gamma_val_one, one_mul] at hmul
    exact hmul
  · intro h
    have hmul := mul_le_mul' (le_refl γ.val) h
    rw [← Values.gamma_val_mul, mul_inv_cancel] at hmul
    exact hmul

private theorem inMax_sub_iff {z z' : VF M} (hz : InMax (z' - z)) (q : VF M) :
    InMax (q - z') ↔ InMax (q - z) := by
  simp only [inMax_iff] at hz ⊢
  constructor
  · intro h
    rw [show q - z = (q - z') + (z' - z) by ring]
    exact v.map_add_lt h hz
  · intro h
    rw [show q - z' = (q - z) + -(z' - z) by ring]
    exact v.map_add_lt h (by rwa [Valuation.map_neg])

/-- The uniform graph furnished by Lemma 5.9 for Bernstein phase fibres.
The phase used in the graph can differ by an element of the maximal ideal. -/
def BernGraph (S : PaperBase M) {n N : ℕ}
    (G : MvPolynomial (Fin n) (VF M)) (R : Fin N → MvPolynomial (Fin ((n + 1) + 1)) (VF M))
    (Φ : GammaGroundDefSet hc S.toGammaGroundContext.base
      (rawMixedSpace (M := M) (((n + 1) + 1) + ((n + 1) + 1) + (n + n)) 0)) : Prop :=
  ∀ (u a : Fin n → VF M) (z z' s : VF M) (hs : s ≠ 0), InMax (z' - z) →
    (∀ i, leadingTerm (MvPolynomial.eval (bernParam u z' s) (R i)) =
      leadingTerm (MvPolynomial.eval (bernParam a z' s) (R i))) →
    let T := ext hc S (Fin.append (bernParam u z' s) (bernParam a z' s))
    ∀ U V : Obj hc T n, IsBernShift G u (finiteValue s hs) z U →
      IsBernShift G a (finiteValue s hs) z V →
      ∃ F : GammaGroundEssentialVFMap U.domain V.domain,
        F.Preserves Values.vfValueHom (gammaGroundMeasuredVFWeight U)
          (gammaGroundMeasuredVFWeight V) ∧
          ∀ (x : F.source) (y : (rawMixedSpace (M := M) n V.arity).Carrier),
            (Fin.append (Fin.append (bernParam u z' s) (bernParam a z' s))
              (Fin.append x.val.1 y.1), Fin.elim0) ∈ Φ.carrier ↔
            y = (F.map x).val

/-- Apply Lemma 5.9 to the family of the two-parameter phase and cutoff restrictions. -/
theorem thm56_exists_bernGraph (h59 : Lemma59 hc (G := Gv)) (S : PaperBase M) {n : ℕ}
    (G : MvPolynomial (Fin n) (VF M)) (hG : CoeffsIn S G) :
    ∃ (N : ℕ) (R : Fin N → MvPolynomial (Fin ((n + 1) + 1)) (VF M))
      (Φ : GammaGroundDefSet hc S.toGammaGroundContext.base
        (rawMixedSpace (M := M) (((n + 1) + 1) + ((n + 1) + 1) + (n + n)) 0)),
      (∀ i, CoeffsIn S (R i)) ∧ BernGraph S G R Φ := by
  obtain ⟨X, ω, hX, hω⟩ := exists_bern_family (hc := hc) S G hG
  have hW (p : Fin ((n + 1) + 1) → VF M) :
      ∃ (u : Fin n → VF M) (z s : VF M), p = bernParam u z s := by
    refine ⟨fun j => p (Fin.castSucc (Fin.castSucc j)), p (Fin.castSucc (Fin.last n)),
      p (Fin.last (n + 1)), ?_⟩
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [bernParam, Fin.snoc_last]
    · rw [bernParam, Fin.snoc_castSucc]
      refine Fin.lastCases ?_ (fun k => ?_) j
      · rw [Fin.snoc_last]
      · rw [Fin.snoc_castSucc]
  have hproj (x : (rawMixedSpace (M := M) (((n + 1) + 1) + n) 0).Carrier) (hx : x ∈ X.carrier) :
      (fun i => x.1 (Fin.castAdd n i)) ∈ bernParameterSet n := by
    let p := x.1 ∘ Fin.castAdd n
    let y := x.1 ∘ Fin.natAdd ((n + 1) + 1)
    obtain ⟨u, z, s, hp⟩ := hW p
    have he : x = (Fin.append (bernParam u z s) y, Fin.elim0) := by
      apply Prod.ext
      · rw [← hp]
        exact (Fin.append_castAdd_natAdd (m := (n + 1) + 1) (n := n) (f := x.1)).symm
      · exact Subsingleton.elim _ _
    have hs := (hX u z s y).mp (he ▸ hx)
    change p (Fin.last (n + 1)) ≠ 0
    rw [hp, bernParam, Fin.snoc_last]
    exact hs.1
  obtain ⟨N, R, Φ, hR, hF⟩ := h59 S (bernParameterSet n)
    (bernParameterSet_definable S n) X ω hproj (fun _ _ _ => Set.toFinite _)
  refine ⟨N, R, Φ, hR, ?_⟩
  intro u a z z' s hs hz htest T U V hU hV
  have hfibre (b : Fin n → VF M) (B : Obj hc T n)
      (hB : IsBernShift G b (finiteValue s hs) z B) :
      IsFibreObj hc X ω (bernParam b z' s) B := by
    refine ⟨hB.1, fun y t => ?_, fun y t hy hx => ?_⟩
    · have ht : t = Fin.elim0 := Subsingleton.elim _ _
      rw [ht, hB.2.1, hX b z' s y]
      simp only [inO_mul_iff hs, inMax_sub_iff hz]
      exact (and_iff_right hs).symm
    · apply Subtype.ext
      rw [hB.2.2, hω]
      have he : (fun i => Fin.append (bernParam b z' s) y (Fin.natAdd ((n + 1) + 1) i)) = y :=
        funext fun i => Fin.append_right _ _ i
      change vfValue (MvPolynomial.eval y G) = vfValue (MvPolynomial.eval _ G)
      rw [he]
  have hparam (b : Fin n → VF M) : bernParam b z' s ∈ bernParameterSet n := by
    change bernParam b z' s (Fin.last (n + 1)) ≠ 0
    rwa [bernParam, Fin.snoc_last]
  obtain ⟨F, hFp, hFg⟩ := hF _ (hparam u) _ (hparam a) htest U V
    (hfibre u U hU) (hfibre a V hV)
  refine ⟨F, hFp, fun x y => (Iff.trans ?_ (hFg x y))⟩
  constructor
  · intro h
    refine ⟨hU.1, hV.1, ?_⟩
    convert h using 1
    congr
    exact funext (fun i => i.elim0)
  · rintro ⟨hu, hv, h⟩
    convert h using 1
    congr
    exact funext (fun i => i.elim0)

end FibreIsomorphisms

section Assembly

variable {hc : CanonicalStructure.IsCanonical (M := M)}
variable [CharZero (VF M)] {Gv : Type} [LinearOrderedCommGroupWithZero Gv] [Valued (VF M) Gv]
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

/-- The class comparison obtained by adjoining the averaging variable to the
fibre isomorphisms supplied by Lemma 5.9. -/
def BernAveragingClassComparison : Prop :=
  ∀ {S T : PaperBase M} (_ : S.base ≤ T.base) {n N : ℕ}
    (G : MvPolynomial (Fin n) (VF M)) (_ : G ≠ 0) (_ : CoeffsIn S G)
    (R : Fin N → MvPolynomial (Fin ((n + 1) + 1)) (VF M))
    (Φ : GammaGroundDefSet hc S.toGammaGroundContext.base
      (rawMixedSpace (M := M) (((n + 1) + 1) + ((n + 1) + 1) + (n + n)) 0)),
    BernGraph (Gv := Gv) S G R Φ →
    ∀ (a b : Fin n → VF M) (e r s z z' : VF M) (hs : s ≠ 0),
      (∀ i, (a i).val ∈ (T.base : Set M)) → (∀ i, (b i).val ∈ (T.base : Set M)) →
      r.val ∈ (T.base : Set M) → s.val ∈ (T.base : Set M) → z'.val ∈ (T.base : Set M) →
      b ∈ ball a e → vfValue e ≤ vfValue r → InMax (z' - z) →
      (∀ u ∈ ball a e, ∀ i, leadingTerm (MvPolynomial.eval (bernParam u z' s) (R i)) =
        leadingTerm (MvPolynomial.eval (bernParam a z' s) (R i))) →
      ∀ (A : BddObj hc T (n + n)) (W : BddObj hc T n),
        IsAvg hc G b r s z A.1 → IsBernShift G a (finiteValue s hs) z W.1 →
        bddKClass hc hv T A = bddKClass hc hv T (bddProduct hc T (mPow hc T n) W)

omit [CharZero (VF M)] in
private theorem definable_fun_value_mem (hc : CanonicalStructure.IsCanonical (M := M)) {S T : PaperBase M} (hST : S.base ≤ T.base)
    {n : ℕ} {V : Set (Fin n → VF M)} {e : (Fin n → VF M) → VF M}
    (he : DefinableFunOn S V e) {a : Fin n → VF M} (ha : a ∈ V)
    (haT : ∀ i, (a i).val ∈ (T.base : Set M)) : (e a).val ∈ (T.base : Set M) := by
  apply T.isBase.dclClosed
  apply (mem_definableClosure_iff_raw hc _ _).mpr
  let f (x : Fin 1 → M) : Fin (n + 1) → M := Fin.snoc (vfTup a) (x 0)
  have hf : (T.base : Set M).DefinableMap LRV f := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [f, Fin.snoc_last] using
        (Set.DefinableFun.proj (L := LRV) (A := (T.base : Set M)) (i := (0 : Fin 1)))
    · simpa only [f, Fin.snoc_castSucc, vfTup] using LRV.definableFun_const (Fin 1) (haT j)
  have hpre := (he.mono hST).preimage_map hf
  have hfib : f ⁻¹' (Set.range fun a : V => Fin.snoc (vfTup a.1) (e a.1).val) =
      {x : Fin 1 → M | x 0 ∈ ({(e a).val} : Set M)} := by
    ext x
    constructor
    · rintro ⟨p, hp⟩
      have hpa : p.1 = a := by
        funext j
        apply Subtype.ext
        simpa only [f, Fin.snoc_castSucc, vfTup] using congrFun hp (Fin.castSucc j)
      change x 0 = (e a).val
      simpa only [f, Fin.snoc_last, hpa] using (congrFun hp (Fin.last n)).symm
    · intro hx
      change x 0 = (e a).val at hx
      refine ⟨⟨a, ha⟩, ?_⟩
      change Fin.snoc (α := fun _ => M) (vfTup a) (e a).val =
        Fin.snoc (α := fun _ => M) (vfTup a) (x 0)
      rw [hx]
  rwa [hfib] at hpre

set_option maxHeartbeats 1200000 in
/-- The two polynomial and fibre lemmas and the averaging identity yield Theorem 5.6
once the averaging classes have been compared via the uniform graph. -/
theorem thm56_of_averagingClassComparison (h59 : Lemma59 hc (G := Gv))
    (h510 : Lemma510 (M := M)) (h511 : Lemma511 hc hv)
    (hcmp : BernAveragingClassComparison (hc := hc) hv) : Thm56 hc hv := by
  intro S n G hG hGS
  obtain ⟨N, R, Φ, hRS, hΦ⟩ := thm56_exists_bernGraph h59 S G hGS
  obtain ⟨P, e, hP, hPS, he, hctrl⟩ := thm56_polynomial_control h510 S R hRS
  let he0 (a : Fin n → VF M) (ha : MvPolynomial.eval a P ≠ 0) : e a ≠ 0 := (hctrl a ha).1
  refine ⟨P, e, hP, hPS, he, he0, fun a ha => ⟨(hctrl a ha).2.1, ?_⟩⟩
  intro a' ha' r' hr' hr'e D₁ D₂ hD₁ hD₂
  let q := Fin.append (Fin.append a a') ![r']
  let U := ext hc S q
  have hcond : ∀ c t : VF M, InO t → Cond51 hc hv (le_refl U.base) ![D₁, D₂] ![1, -1] c t n := by
    intro c t ht
    let T := ext hc U ![c,t]
    have hUT : U.base ≤ T.base := le_ext hc U ![c,t]
    have hST : S.base ≤ T.base := (le_ext hc S q).trans hUT
    have haT (i : Fin n) : (a i).val ∈ (T.base : Set M) := hUT (by
      change (a i).val ∈ (U.base : Set M)
      simpa only [q, U, Fin.append_left] using
        (ext_mem (hc := hc) S q (Fin.castAdd 1 (Fin.castAdd n i))))
    have ha'T (i : Fin n) : (a' i).val ∈ (T.base : Set M) := hUT (by
      change (a' i).val ∈ (U.base : Set M)
      simpa only [q, U, Fin.append_left, Fin.append_right] using
        (ext_mem (hc := hc) S q (Fin.castAdd 1 (Fin.natAdd n i))))
    have hr'T : r'.val ∈ (T.base : Set M) := hUT (by
      change r'.val ∈ (U.base : Set M)
      have hh := ext_mem (hc := hc) S q (Fin.natAdd (n + n) 0)
      simp only [q, Fin.append_right] at hh
      exact hh)
    have hcT : c.val ∈ (T.base : Set M) := ext_mem (hc := hc) U ![c,t] 0
    have htT : t.val ∈ (T.base : Set M) := ext_mem (hc := hc) U ![c,t] 1
    have hctT := add_mem_base T hcT htT
    have heT : (e a).val ∈ (T.base : Set M) := definable_fun_value_mem hc hST he ha haT
    have haBall : a ∈ ball a (e a) := by
      intro i
      rw [sub_self, value_lt_iff, Valuation.map_zero]
      exact pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr (he0 a ha))
    let z : Fin 2 → VF M := ![c, c + t]
    have hz (i : Fin 2) : (z i).val ∈ (T.base : Set M) := by
      fin_cases i
      · exact hcT
      · exact hctT
    obtain ⟨s, z', hs, hsT, hrs, hz', htests⟩ :=
      (hctrl a ha).2.2 T hST haT r' hr' hr'T z hz
    let b : Fin 2 → Fin n → VF M := ![a', a]
    let r : Fin 2 → VF M := ![r', e a]
    have hbT (i : Fin 2) (j : Fin n) : (b i j).val ∈ (T.base : Set M) := by
      fin_cases i
      · exact ha'T j
      · exact haT j
    have hb (i : Fin 2) : b i ∈ ball a (e a) := by
      fin_cases i
      · exact ha'
      · exact haBall
    have hr (i : Fin 2) : r i ≠ 0 := by
      fin_cases i
      · exact hr'
      · exact he0 a ha
    have hrT (i : Fin 2) : (r i).val ∈ (T.base : Set M) := by
      fin_cases i
      · exact hr'T
      · exact heT
    have her (i : Fin 2) : vfValue (e a) ≤ vfValue (r i) := by
      fin_cases i
      · exact hr'e
      · exact le_rfl
    have hrs (i : Fin 2) : vfValue (r i) ≤ vfValue s := by
      fin_cases i
      · exact hrs
      · exact hr'e.trans hrs
    have hAvg (i j : Fin 2) : ∃ A : BddObj hc T (n + n),
        IsAvg hc G (b i) (r i) s (z j) A.1 :=
      (h511 S G hG hGS (b i) (r i) s (hr i) hs (hrs i)).1 T hST (z j)
        (hbT i) (hrT i) hsT (hz j)
    choose A hA using hAvg
    obtain ⟨D, hD⟩ := (bernDatum hc S G hG hGS).1 T hST a s hs haT hsT
    have hShift (j : Fin 2) : ∃ W : BddObj hc T n, IsShift (le_refl T.base) D (z j) W.1 :=
      def51Shift hc T T (le_refl _) D (z j) (hz j)
    choose W hW using hShift
    have hclass (i j : Fin 2) :
        bddKClass hc hv T (A i j) =
          bddKClass hc hv T (bddProduct hc T (mPow hc T n) (W j)) :=
      hcmp hST G hG hGS R Φ hΦ a (b i) (e a) (r i) s (z j) (z' j) hs haT (hbT i)
        (hrT i) hsT (hz' j).1 (hb i) (her i) (hz' j).2 (htests j)
        (A i j) (W j) (hA i j) (isBernShift_of_isShift _ hD (hW j))
    exact thm56_cond51Over_of_avg_classes hv h511 hST hUT hG hGS b hbT r hr hrT hs hsT hrs
      hcT htT ht ![D₁,D₂] (fun i => by fin_cases i <;> assumption)
      (fun i => A i 0) (fun i => A i 1) (fun i => hA i 0) (fun i => hA i 1)
      ((hclass 0 0).trans (hclass 1 0).symm) ((hclass 0 1).trans (hclass 1 1).symm)
  exact ⟨hcond, fun c t ht => ⟨n, hcond c t ht⟩⟩

end Assembly

/-- A generically measure-preserving essential bijection identifies the bounded classes. -/
theorem thm56_class_eq_of_preservesGeneric
    {hc : CanonicalStructure.IsCanonical (M := M)}
    [CharZero (VF M)] {Gv : Type} [LinearOrderedCommGroupWithZero Gv] [Valued (VF M) Gv]
    (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    {T : PaperBase M} {k : ℕ} (A B : BddObj hc T k)
    (F : GammaGroundEssentialVFMap A.1.domain B.1.domain)
    (hF : F.PreservesGeneric Values.vfValueHom
      (gammaGroundMeasuredVFWeight A.1) (gammaGroundMeasuredVFWeight B.1)) :
    bddKClass hc hv T A = bddKClass hc hv T B := by
  let C := T.toGammaGroundContext
  have hIso : BddIso hc hv T A B :=
    ⟨gammaMeasuredHomOfGenericEssential C.uncountable.le C.saturated C.small_real hv F hF⟩
  exact congrArg Algebra.GrothendieckAddGroup.of (positiveClass_iso (bddPresentation hc hv T k) hIso)

section ReferenceProduct

variable {hc : CanonicalStructure.IsCanonical (M := M)}

private theorem mPow_arity (T : PaperBase M) (j : ℕ) : (mPow hc T j).1.arity = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (mPow hc T j).1.arity + (objM hc T).arity = 0
    rw [ih, objM_arity]

private theorem mPow_mem (T : PaperBase M) (j : ℕ)
    (p : (rawMixedSpace (M := M) j (mPow hc T j).1.arity).Carrier) :
    p ∈ (mPow hc T j).1.domain.carrier ↔ ∀ i : Fin j, InMax (p.1 i) := by
  induction j with
  | zero =>
    constructor
    · intro _ i
      exact i.elim0
    · intro _
      exact Set.mem_univ _
  | succ j ih =>
    change p ∈ (gammaGroundMixedProductDomain (mPow hc T j).1.domain (objM hc T).domain).carrier ↔ _
    rw [mem_gammaGroundMixedProductDomain, ih, objM_mem]
    constructor
    · rintro ⟨h1, h2⟩ i
      exact Fin.lastCases h2 h1 i
    · intro h
      exact ⟨fun i => h (Fin.castAdd 1 i), h (Fin.natAdd j 0)⟩

private theorem mPow_form (T : PaperBase M) (j : ℕ) (p : (mPow hc T j).1.domain) :
    gammaGroundFormValue (mPow hc T j).1.form p = 1 := by
  induction j with
  | zero => exact gammaGroundOneForm_value _ p
  | succ j ih =>
    change gammaGroundFormValue ((mPow hc T j).1.product (objM hc T)).form p = 1
    rw [GammaGroundMeasuredVFData.product_form, ih, objM_form, one_mul]

private theorem productRight_vf {T : PaperBase M} {m n : ℕ} (A : Obj hc T m) (B : Obj hc T n)
    (p : (A.product B).domain) :
    (gammaGroundMeasuredVFProductRight A B p).val.1 = p.val.1 ∘ Fin.natAdd m := by
  let u := gammaGroundMixedUnpack A.domain B.domain p
  have hpack : (vfAppend u.val.1.1 u.val.2.1, rvAppend u.val.1.2 u.val.2.2) = p.val := by
    have h := (gammaGroundMixedPack A.domain B.domain).toImage.apply_inverse
      ((gammaGroundMixedPack A.domain B.domain).toImage_bijective
        (gammaGroundMixedPack_injective A.domain B.domain)) p
    exact congrArg Subtype.val h
  change u.val.2.1 = _
  rw [← hpack]
  funext i
  exact (Fin.append_right _ _ i).symm

/-- The weighted target of the averaging map has the averaging predicate with
the frequency held fixed. -/
theorem thm56_isAvg_reference_product {T : PaperBase M} {n : ℕ}
    {G : MvPolynomial (Fin n) (VF M)} {a : Fin n → VF M} {s z : VF M}
    (hs : s ≠ 0) {W : BddObj hc T n} (hW : IsBernShift G a (finiteValue s hs) z W.1) :
    IsAvg hc G a 0 s z (bddProduct hc T (mPow hc T n) W).1 := by
  let U := (mPow hc T n).1
  refine ⟨?_, fun p => ?_, fun p => ?_⟩
  · change U.arity + W.1.arity = 0
    rw [mPow_arity T n, hW.1]
  · change p ∈ (gammaGroundMixedProductDomain U.domain W.1.domain).carrier ↔ _
    rw [mem_gammaGroundMixedProductDomain, mPow_mem, hW.2.1]
    simp only [Function.comp_apply, zero_mul, add_zero, inO_mul_iff hs]
    exact ⟨fun ⟨hm, hg, ho, hz⟩ => ⟨hm, hg, ho, hz⟩, fun ⟨hm, hg, ho, hz⟩ => ⟨hm, hg, ho, hz⟩⟩
  · change (gammaGroundFormValue (U.product W.1).form p).val = _
    rw [GammaGroundMeasuredVFData.product_form, mPow_form, one_mul, hW.2.2,
      productRight_vf]
    rfl

end ReferenceProduct

section LocalJacobian

open SpecialTransformations.Section9

/-- The two chart Jacobians agree when the total chart fixes the prefix locally
and its tail agrees locally with the fibre chart. -/
theorem thm56_local_jacobian_eq_slice {m n : ℕ}
    {F : (Fin (m + n) → VF M) → Fin (m + n) → VF M}
    {f : (Fin n → VF M) → Fin n → VF M} {x : Fin (m + n) → VF M}
    (ρ : Γ M)
    (hF : ∀ y ∈ vfBall x ρ, ∀ i, F y (Fin.castAdd n i) = y (Fin.castAdd n i))
    (hf : Set.EqOn (fun y => F (Fin.append (x ∘ Fin.castAdd n) y) ∘ Fin.natAdd m)
      f (vfBall (x ∘ Fin.natAdd m) ρ))
    {J j : VF M} (hJ : HasVFJacobianAt F x J)
    (hj : HasVFJacobianAt f (x ∘ Fin.natAdd m) j) : J = j := by
  let H (y : Fin (m + n) → VF M) :=
    Fin.append (y ∘ Fin.castAdd n) (F y ∘ Fin.natAdd m)
  have hH : Set.EqOn F H (vfBall x ρ) := by
    intro y hy
    funext i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simpa only [H, Fin.append_left, Function.comp_apply] using hF y hy k
    · simp only [H, Fin.append_right, Function.comp_apply]
  have hHj := thm56_jacobian_eq_slice (f := H) (x := x)
    (fun y i => by simp only [H, Fin.append_left, Function.comp_apply])
    (hJ.congr_on_vfBall hH)
  have hslice :
      (fun y => H (Fin.append (x ∘ Fin.castAdd n) y) ∘ Fin.natAdd m) =
        (fun y => F (Fin.append (x ∘ Fin.castAdd n) y) ∘ Fin.natAdd m) := by
    funext y i
    simp only [H, Function.comp_apply, Fin.append_right]
  rw [hslice] at hHj
  exact (hHj.congr_on_vfBall hf).unique hj

end LocalJacobian

section GraphRestriction

variable {hc : CanonicalStructure.IsCanonical (M := M)}
variable {T : PaperBase M} {n : ℕ}

local notation "P" => rawMixedSpace (M := M) n 0
local notation "B" => T.toGammaGroundContext.base

/-- The domain on which the relation has exactly one forward value. -/
def bernGraphFunctionalDomain (R : GammaGroundDefSet hc B (Space.prod P P)) :
    GammaGroundDefSet hc B P :=
  ⟨{x | ∃! y, (x, y) ∈ R.carrier}, gammaGroundDefinable_unique_fibre R.definable⟩

private abbrev functionalGraphMap (R : GammaGroundDefSet hc B (Space.prod P P)) :
    GammaGroundMap (bernGraphFunctionalDomain R) (GammaGroundDefSet.univ hc B P) :=
  gammaGroundUniqueFibreFunction R

private def inverseFunctionalGraph (R : GammaGroundDefSet hc B (Space.prod P P)) :
    GammaGroundDefSet hc B (Space.prod P P) :=
  ⟨{p | ∃ x : bernGraphFunctionalDomain R, x.val = p.2 ∧ (functionalGraphMap R x).val = p.1},
    (functionalGraphMap R).graph_definable.preimage (universalProductSwap P P (B).real)⟩

/-- The points with a unique inverse on the forward functional domain. -/
def bernGraphBijectionTarget (R : GammaGroundDefSet hc B (Space.prod P P)) :
    GammaGroundDefSet hc B P :=
  bernGraphFunctionalDomain (inverseFunctionalGraph R)

/-- The preimage of the unique inverse locus under the forward map. -/
def bernGraphBijectionSource (R : GammaGroundDefSet hc B (Space.prod P P)) :
    GammaGroundDefSet hc B P :=
  (functionalGraphMap R).preimage (bernGraphBijectionTarget R)

private def bernGraphBijectionMap (R : GammaGroundDefSet hc B (Space.prod P P)) :
    GammaGroundMap (bernGraphBijectionSource R) (bernGraphBijectionTarget R) :=
  ((functionalGraphMap R).restrict
      ((functionalGraphMap R).preimage_subset (bernGraphBijectionTarget R))).corestrict (by
    intro x
    obtain ⟨y, hy, ht⟩ := x.property
    have he : (⟨x.val, (functionalGraphMap R).preimage_subset _ x.property⟩ :
      bernGraphFunctionalDomain R) = y := Subtype.ext hy.symm
    change (functionalGraphMap R ⟨x.val, _⟩).val ∈ (bernGraphBijectionTarget R).carrier
    rwa [he])

private theorem bernGraphBijectionMap_spec (R : GammaGroundDefSet hc B (Space.prod P P))
    (x : bernGraphBijectionSource R) : (x.val, (bernGraphBijectionMap R x).val) ∈ R.carrier :=
  gammaGroundUniqueFibreFunction_spec R
    ⟨x.val, (functionalGraphMap R).preimage_subset _ x.property⟩

private theorem bernGraphBijectionMap_bijective (R : GammaGroundDefSet hc B (Space.prod P P)) :
    Function.Bijective (bernGraphBijectionMap R) := by
  let f := functionalGraphMap R
  constructor
  · intro x y hxy
    let z := bernGraphBijectionMap R x
    have hx : (z.val, x.val) ∈ (inverseFunctionalGraph R).carrier :=
      ⟨⟨x.val, f.preimage_subset _ x.property⟩, rfl, rfl⟩
    have hy : (z.val, y.val) ∈ (inverseFunctionalGraph R).carrier :=
      ⟨⟨y.val, f.preimage_subset _ y.property⟩, rfl, congrArg (fun p : bernGraphBijectionTarget R => p.val) hxy.symm⟩
    obtain ⟨w, _, hw⟩ := z.property
    exact Subtype.ext ((hw _ hx).trans (hw _ hy).symm)
  · intro z
    obtain ⟨x, ⟨u, hu, hv⟩, _⟩ := z.property
    let p : bernGraphBijectionSource R := ⟨x, ⟨u, hu, hv.symm ▸ z.property⟩⟩
    refine ⟨p, Subtype.ext ?_⟩
    change (f ⟨x, f.preimage_subset _ p.property⟩).val = z.val
    rw [show (⟨x, f.preimage_subset _ p.property⟩ : bernGraphFunctionalDomain R) = u from
      Subtype.ext hu.symm]
    exact hv

/-- A definable relation between the two objects gives an essential bijection
once the complements of its bijective restriction have small dimension. -/
theorem thm56_essentialVFMap_of_relation
    [TopologicalSpace (VF M)] (R : GammaGroundDefSet hc B (Space.prod P P))
    {A D : GammaGroundDefSet hc B P} (hR : R.carrier ⊆ A.carrier ×ˢ D.carrier)
    (hA : DiamondIntegral.Section2.vfDimension (A.sdiff (bernGraphBijectionSource R)).carrier <
      (n : WithBot ℕ))
    (hD : DiamondIntegral.Section2.vfDimension (D.sdiff (bernGraphBijectionTarget R)).carrier <
      (n : WithBot ℕ)) :
    ∃ F : GammaGroundEssentialVFMap A D, ∀ x : F.source, (x.val, (F.map x).val) ∈ R.carrier := by
  let f := bernGraphBijectionMap R
  have hbij := bernGraphBijectionMap_bijective R
  have hsrc : (bernGraphBijectionSource R).carrier ⊆ A.carrier :=
    fun x hx => (hR (bernGraphBijectionMap_spec R ⟨x, hx⟩)).1
  have htar : (bernGraphBijectionTarget R).carrier ⊆ D.carrier := by
    intro y hy
    obtain ⟨x, hx⟩ := hbij.surjective ⟨y, hy⟩
    have he : (f x).val = y :=
      congrArg (fun p : bernGraphBijectionTarget R => p.val) hx
    rw [← he]
    exact (hR (bernGraphBijectionMap_spec R x)).2
  exact ⟨⟨_, _, hsrc, htar, hA, hD, f, hbij⟩, bernGraphBijectionMap_spec R⟩

end GraphRestriction

/-- A definable map of equal VF arity cannot send a dependent input to an
independent output. This also applies to the map on the forward unique-fibre locus. -/
theorem thm56_independent_preimage {hc : CanonicalStructure.IsCanonical (M := M)}
    {T : PaperBase M} {n : ℕ}
    {A D : GammaGroundDefSet hc T.toGammaGroundContext.base (rawMixedSpace (M := M) n 0)}
    (F : GammaGroundMap A D) (p : A)
    (hp : AlgebraicIndependent (vfParameterField T.toGammaGroundContext.base.real) (F p).val.1) :
    AlgebraicIndependent (vfParameterField T.toGammaGroundContext.base.real) p.val.1 := by
  let f := realMap T F
  let q : realDomain T A := ⟨p.val, p.property⟩
  have halg (i : Fin n) :=
    map_output_vf_coordinate_isAlgebraic hc f q i
  have hle := tupleField_trdeg_mono_of_isAlgebraic (vfParameterField (T.base : Set M))
    q.val.1 (f q).val.1 halg
  change vfTupleTrdeg (T.base : Set M) (F p).val.1 ≤ vfTupleTrdeg (T.base : Set M) p.val.1 at hle
  have he : vfTupleTrdeg (T.base : Set M) (F p).val.1 = (n : Cardinal) :=
    (tupleField_trdeg_eq_arity_iff (vfParameterField (T.base : Set M)) (F p).val.1).mpr hp
  rw [he] at hle
  exact (tupleField_trdeg_eq_arity_iff (vfParameterField (T.base : Set M)) p.val.1).mp
    ((vfTupleTrdeg_le_arity (T.base : Set M) p.val.1).antisymm hle)

section GenericGraph

variable {hc : CanonicalStructure.IsCanonical (M := M)}
variable {T : PaperBase M} {n : ℕ}
variable {Gv : Type} [LinearOrderedCommGroupWithZero Gv] [Valued (VF M) Gv]

local notation "P" => rawMixedSpace (M := M) n 0
local notation "B" => T.toGammaGroundContext.base

/-- A relation that gives a bijection of independent points has a definable
essential representative. The unique forward-value restriction prevents
arbitrary edges at dependent inputs from creating extra inverse branches. -/
theorem thm56_essentialVFMap_of_generic_relation
    (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    (hn : 0 < n) (R : GammaGroundDefSet hc B (Space.prod P P))
    {A D : GammaGroundDefSet hc B P} (hR : R.carrier ⊆ A.carrier ×ˢ D.carrier)
    (hfun : ∀ x : GammaGroundGeneric A, ∃! y, (x.val.val, y) ∈ R.carrier)
    (hind : ∀ (x : GammaGroundGeneric A) (y : (P).Carrier), (x.val.val, y) ∈ R.carrier →
      AlgebraicIndependent (vfParameterField (B).real) y.1)
    (hinj : ∀ (x x' : GammaGroundGeneric A) (y : (P).Carrier),
      (x.val.val, y) ∈ R.carrier → (x'.val.val, y) ∈ R.carrier → x.val.val = x'.val.val)
    (hsurj : ∀ y : GammaGroundGeneric D, ∃ x : GammaGroundGeneric A, (x.val.val, y.val.val) ∈ R.carrier) :
    ∃ F : GammaGroundEssentialVFMap A D, ∀ x : F.source, (x.val, (F.map x).val) ∈ R.carrier := by
  let f := functionalGraphMap R
  have hs (x : bernGraphFunctionalDomain R) : (x.val, (f x).val) ∈ R.carrier :=
    gammaGroundUniqueFibreFunction_spec R x
  have htarget (x : GammaGroundGeneric A) (y : (P).Carrier) (hxy : (x.val.val, y) ∈ R.carrier) :
      y ∈ (bernGraphBijectionTarget R).carrier := by
    let x₀ : bernGraphFunctionalDomain R := ⟨x.val.val, hfun x⟩
    have he : (f x₀).val = y := (ExistsUnique.unique (hfun x) (hs x₀) hxy)
    change ∃! z, (y, z) ∈ (inverseFunctionalGraph R).carrier
    refine ⟨x.val.val, ⟨x₀, rfl, he⟩, ?_⟩
    rintro z ⟨q, hq, hfy⟩
    have hgen : AlgebraicIndependent (vfParameterField (B).real) (f q).val.1 := by
      rw [hfy]
      exact hind x y hxy
    let x' : GammaGroundGeneric A :=
      ⟨⟨q.val, (hR (hs q)).1⟩, thm56_independent_preimage f q hgen⟩
    have hfy' : (f q).val = y := hfy
    have hqy : (q.val, y) ∈ R.carrier := by
      exact (congrArg (fun a => (q.val, a) ∈ R.carrier) hfy').mp (hs q)
    have he := hinj x' x y hqy hxy
    exact hq.symm.trans he
  let C := T.toGammaGroundContext
  apply thm56_essentialVFMap_of_relation R hR
  · apply gammaGround_small_complement_of_generic A _ C.uncountable.le C.saturated C.small_real hv hn
    intro x
    let q : bernGraphFunctionalDomain R := ⟨x.val.val, hfun x⟩
    exact ⟨q, rfl, htarget x (f q).val (hs q)⟩
  · apply gammaGround_small_complement_of_generic D _ C.uncountable.le C.saturated C.small_real hv hn
    intro y
    obtain ⟨x, hx⟩ := hsurj y
    exact htarget x y.val.val hx

end GenericGraph

section Independence

open IntegrationInACVF.Section7

variable {hc : CanonicalStructure.IsCanonical (M := M)}

private theorem independent_append_swap {m n : ℕ} {E : Subfield (VF M)}
    {x : Fin m → VF M} {y : Fin n → VF M}
    (h : AlgebraicIndependent E (Fin.append x y)) :
    AlgebraicIndependent E (Fin.append y x) := by
  have hcomp := h.comp (finAddFlip : Fin (n + m) → Fin (m + n)) finAddFlip.injective
  convert hcomp using 1
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Function.comp_apply, finAddFlip_apply_castAdd, Fin.append_left, Fin.append_right]
  · simp only [Function.comp_apply, finAddFlip_apply_natAdd, Fin.append_left, Fin.append_right]

/-- An independent total VF point has an independent tail after the prefix
has been named in the paper base. -/
theorem thm56_independent_tail_over_extension (T : PaperBase M) {m n : ℕ}
    (x : Fin m → VF M) (y : Fin n → VF M)
    (h : AlgebraicIndependent (vfParameterField (T.base : Set M)) (Fin.append x y)) :
    AlgebraicIndependent (vfParameterField ((ext hc T x).base : Set M)) y := by
  let S := (T.base : Set M) ∪ Set.range (vfTup x)
  let E := vfParameterField S
  have hy : AlgebraicIndependent E y := by
    change AlgebraicIndependent (vfParameterField ((T.base : Set M) ∪ Set.range (vfValues x))) y
    rw [vfParameterField_union_tuple]
    exact independent_prefix_over_tail_field _ x y (independent_append_swap h)
  have ha : AlgebraicIndependent (algebraicClosure E (VF M)) y :=
    hy.extendScalars (algebraicClosure E (VF M))
  have hle : vfParameterField ((ext hc T x).base : Set M) ≤
      (algebraicClosure E (VF M)).toSubfield := by
    apply Subfield.closure_le.mpr
    intro a ha
    have hadcl : a.val ∈ definableClosure S := ha
    have hdef : DefinableClosureAt S .vf a.val :=
      (definableClosureAt_iff_raw hc S .vf a.val).mpr
        ⟨(mem_definableClosure_iff_raw hc S a.val).mp hadcl, a.property⟩
    exact mem_algebraicClosure_iff.mpr (algebraicAt_vf_parameterField S a hdef.algebraic)
  exact independent_over_subfield hle ha

/-- Independent prefix and tail points over the indicated bases form an
independent total VF point. -/
theorem thm56_independent_append_of_independent_tail (T : PaperBase M) {m n : ℕ}
    (x : Fin m → VF M) (y : Fin n → VF M)
    (hx : AlgebraicIndependent (vfParameterField (T.base : Set M)) x)
    (hy : AlgebraicIndependent (vfParameterField ((ext hc T x).base : Set M)) y) :
    AlgebraicIndependent (vfParameterField (T.base : Set M)) (Fin.append x y) := by
  have hle : vfParameterField ((T.base : Set M) ∪ Set.range (vfValues x)) ≤
      vfParameterField ((ext hc T x).base : Set M) :=
    Subfield.closure_mono (fun a ha => subset_definableClosure _ ha)
  have hy' := independent_over_subfield hle hy
  rw [vfParameterField_union_tuple] at hy'
  exact independent_append_swap (independent_append_over_tuple_field _ x y hx hy')

end Independence

section AveragingGraph

variable {hc : CanonicalStructure.IsCanonical (M := M)}

set_option allowUnsafeReducibility true in
attribute [local reducible] SpecialTransformations.DefinableGeometry.Space.prod
  SpecialTransformations.DefinableGeometry.Space.ofEmbedding
  SpecialTransformations.Section4.rawMixedSpace
  SpecialTransformations.Section4.rawVFSpace SpecialTransformations.Section4.rawRVSpace

set_option maxHeartbeats 1200000 in
/-- Pull back the graph of Lemma 5.9 to a definable relation on the averaging
objects. Its edges fix the averaging parameter. -/
theorem thm56_exists_averaging_graph {S T : PaperBase M} (hST : S.base ≤ T.base) {n : ℕ}
    (Φ : GammaGroundDefSet hc S.toGammaGroundContext.base
      (rawMixedSpace (M := M) (((n + 1) + 1) + ((n + 1) + 1) + (n + n)) 0))
    (a b : Fin n → VF M) (r z s : VF M)
    (ha : ∀ i, (a i).val ∈ (T.base : Set M)) (hb : ∀ i, (b i).val ∈ (T.base : Set M))
    (hr : r.val ∈ (T.base : Set M)) (hz : z.val ∈ (T.base : Set M))
    (hs : s.val ∈ (T.base : Set M))
    (A D : GammaGroundDefSet hc T.toGammaGroundContext.base (rawMixedSpace (M := M) (n + n) 0)) :
    ∃ R : GammaGroundDefSet hc T.toGammaGroundContext.base
        (Space.prod (rawMixedSpace (M := M) (n + n) 0) (rawMixedSpace (M := M) (n + n) 0)),
      ∀ x y, (x, y) ∈ R.carrier ↔ x ∈ A.carrier ∧ y ∈ D.carrier ∧
        (∀ i : Fin n, x.1 (Fin.castAdd n i) = y.1 (Fin.castAdd n i)) ∧
        (Fin.append (Fin.append (bernParam (fun i => b i + r * x.1 (Fin.castAdd n i)) z s)
          (bernParam a z s))
          (Fin.append (x.1 ∘ Fin.natAdd n) (y.1 ∘ Fin.natAdd n)), Fin.elim0) ∈ Φ.carrier := by
  let l := (n + 1) + 1
  let k := l + l + (n + n)
  let P := rawMixedSpace (M := M) (n + n) 0
  let Q := rawMixedSpace (M := M) k 0
  let B := T.toGammaGroundContext.base
  let K := baseField T
  let ι := Fin (n + n) ⊕ Fin (n + n)
  let idx : ι → (P.prod P).Index :=
    Sum.elim (fun i => .inl (.inl i)) (fun i => .inr (.inl i))
  let assign (w : (P.prod P).Carrier) : ι → VF M := Sum.elim w.1.1 w.2.1
  let coeffMap := MvPolynomial.map (σ := ι) K.subtype
  let co (x : VF M) (hx : x.val ∈ (T.base : Set M)) : MvPolynomial ι K := MvPolynomial.C ⟨x, hx⟩
  let h (i : Fin n) : MvPolynomial ι K := MvPolynomial.X (.inl (Fin.castAdd n i))
  let u (i : Fin n) := co (b i) (hb i) + co r hr * h i
  let snoc₂ (p : Fin n → MvPolynomial ι K) : Fin l → MvPolynomial ι K :=
    Fin.snoc (Fin.snoc p (co z hz)) (co s hs)
  let left (i : Fin n) : MvPolynomial ι K := MvPolynomial.X (.inl (Fin.natAdd n i))
  let right (i : Fin n) : MvPolynomial ι K := MvPolynomial.X (.inr (Fin.natAdd n i))
  let poly : Fin k → MvPolynomial ι K :=
    Fin.append (Fin.append (snoc₂ u) (snoc₂ (fun i => co (a i) (ha i)))) (Fin.append left right)
  let q (w : (P.prod P).Carrier) : Q.Carrier :=
    (fun i => MvPolynomial.eval (assign w) (coeffMap (poly i)), Fin.elim0)
  choose f hf hfv using fun i => definable_poly_eval T idx (coeffMap (poly i))
    ((coeffsIn_iff_range T (coeffMap (poly i))).mpr ⟨poly i, rfl⟩)
  let fcode (w : (P.prod P).Index → M) : Q.Index → M := Sum.elim (fun i => f i w) Fin.elim0
  have hdecode (w : (P.prod P).domain) :
      fcode w.val = mixedValues (q ((P.prod P).decode w)) := by
    funext i
    rcases i with i | i
    · apply hfv
      intro j
      cases j with
      | inl j =>
        exact (congrFun (mixedValues_decode ⟨w.val ∘ Sum.inl, w.property.1⟩) (.inl j)).symm
      | inr j =>
        exact (congrFun (mixedValues_decode ⟨w.val ∘ Sum.inr, w.property.2⟩) (.inl j)).symm
    · exact i.elim0
  let qMap : Map (DefSet.univ (P.prod P) B.real) (DefSet.univ Q B.real) :=
    Map.ofCodes _ q fcode
      (fun i => by rcases i with i | i; exact hf i; exact i.elim0)
      (fun w => hdecode w ▸ mixedValues_mem_domain _)
      (fun w => mixedValues_injective ((mixedValues_decode _).trans (hdecode w)))
  have hΦGamma : S.toGammaGroundContext.base.gamma ⊆ B.gamma := by
    rintro γ ⟨u, hu, rfl⟩
    exact ⟨u, hST hu, rfl⟩
  let C : GammaGroundDefSet hc B (Space.prod P P) :=
    ⟨{w | q w ∈ Φ.carrier}, (Φ.definable.monoBase (show S.toGammaGroundContext.base.real ⊆ B.real from hST) hΦGamma).preimage qMap⟩
  let same (w : (Space.prod P P).Carrier) : Prop :=
    ∀ i : Fin n, w.1.1 (Fin.castAdd n i) = w.2.1 (Fin.castAdd n i)
  let R₀ : GammaGroundDefSet hc B (Space.prod P P) :=
    ⟨{w | same w}, GammaGroundDefinable.of_real (by
      let test (w : (P.prod P).Index → M) :=
        ∀ i : Fin n, w (idx (.inl (Fin.castAdd n i))) = w (idx (.inr (Fin.castAdd n i)))
      have htest : B.real.Definable LRV {w | test w} := by
        have hd : ∀ i : Fin n, B.real.Definable LRV
            {w : (P.prod P).Index → M |
              w (idx (.inl (Fin.castAdd n i))) = w (idx (.inr (Fin.castAdd n i)))} :=
          fun _ => (Set.DefinableFun.proj LRV).ofPred_eq (Set.DefinableFun.proj LRV)
        simpa only [test, Set.iInter_ofPred] using Set.definable_iInter_of_finite hd
      have he : (P.prod P).preimage {w | same w} = (P.prod P).domain ∩ {w | test w} := by
        ext w
        have h (hw : w ∈ (P.prod P).domain) : same ((P.prod P).decode ⟨w, hw⟩) ↔ test w := by
          refine forall_congr' (fun i => ?_)
          have h₁ := congrFun (mixedValues_decode ⟨w ∘ Sum.inl, hw.1⟩) (.inl (Fin.castAdd n i))
          have h₂ := congrFun (mixedValues_decode ⟨w ∘ Sum.inr, hw.2⟩) (.inl (Fin.castAdd n i))
          exact Subtype.ext_iff.trans (congrArg₂ Eq h₁ h₂).to_iff
        exact ⟨fun ⟨hw, hh⟩ => ⟨hw, (h hw).mp hh⟩, fun ⟨hw, hh⟩ => ⟨hw, (h hw).mpr hh⟩⟩
      rw [Space.Definable, he]
      exact ((P.prod P).domain_definable.mono (Set.empty_subset _)).inter htest)⟩
  refine ⟨(A.prod D).inter (R₀.inter C), fun x y => ?_⟩
  change (x ∈ A.carrier ∧ y ∈ D.carrier) ∧ same (x, y) ∧ q (x, y) ∈ Φ.carrier ↔ _
  have he : q (x, y) =
      (Fin.append (Fin.append (bernParam (fun i => b i + r * x.1 (Fin.castAdd n i)) z s)
        (bernParam a z s))
        (Fin.append (x.1 ∘ Fin.natAdd n) (y.1 ∘ Fin.natAdd n)), Fin.elim0) := by
    apply Prod.ext ?_ (funext fun i => i.elim0)
    let ev := MvPolynomial.eval (assign (x, y))
    let E (p : MvPolynomial ι K) : VF M := ev (coeffMap p)
    have hE_const (v : VF M) (hv : v.val ∈ (T.base : Set M)) : E (co v hv) = v := by
      change ev (MvPolynomial.map K.subtype (MvPolynomial.C (⟨v, hv⟩ : K))) = _
      rw [MvPolynomial.map_C]
      exact MvPolynomial.eval_C _
    have hE_X (j : ι) : E (MvPolynomial.X j) = assign (x, y) j := by
      change MvPolynomial.eval _ (MvPolynomial.map K.subtype (MvPolynomial.X j)) = _
      rw [MvPolynomial.map_X, MvPolynomial.eval_X]
    have hE_append {m p : ℕ} (a : Fin m → MvPolynomial ι K) (b : Fin p → MvPolynomial ι K) :
        E ∘ Fin.append a b = Fin.append (E ∘ a) (E ∘ b) := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [Function.comp_apply, Fin.append_left]
      · simp only [Function.comp_apply, Fin.append_right]
    have hE_snoc (p : Fin n → MvPolynomial ι K) :
        E ∘ snoc₂ p = Fin.snoc (Fin.snoc (E ∘ p) z) s := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Function.comp_apply, snoc₂, Fin.snoc_last, hE_const]
      · dsimp only [Function.comp_apply, snoc₂]
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        refine Fin.lastCases ?_ (fun j => ?_) j
        · simp only [Fin.snoc_last, hE_const]
        · simp only [Function.comp_apply, Fin.snoc_castSucc]
    have hE_u : E ∘ u = fun i => b i + r * x.1 (Fin.castAdd n i) := by
      funext i
      change ev (coeffMap (co (b i) (hb i) + co r hr * h i)) = _
      rw [coeffMap.map_add, coeffMap.map_mul, ev.map_add, ev.map_mul]
      change E (co (b i) (hb i)) + E (co r hr) * E (MvPolynomial.X (.inl (Fin.castAdd n i))) = _
      rw [hE_const, hE_const, hE_X]
      rfl
    have hE_a : (E ∘ (fun i => co (a i) (ha i))) = a := funext (fun i => hE_const _ _)
    have hE_left : E ∘ left = x.1 ∘ Fin.natAdd n := funext (fun i => hE_X _)
    have hE_right : E ∘ right = y.1 ∘ Fin.natAdd n := funext (fun i => hE_X _)
    change E ∘ poly = _
    dsimp only [poly]
    rw [hE_append, hE_append, hE_append, hE_snoc, hE_snoc, hE_u, hE_a, hE_left, hE_right]
    rfl
  rw [he]
  exact and_assoc

end AveragingGraph

section AveragingFibres

variable {hc : CanonicalStructure.IsCanonical (M := M)} {Gv : Type}
variable [LinearOrderedCommGroupWithZero Gv] [Valued (VF M) Gv]

private structure AveragingFibreWitness {S T : PaperBase M} {n : ℕ}
    (Φ : GammaGroundDefSet hc S.toGammaGroundContext.base
      (rawMixedSpace (M := M) (((n + 1) + 1) + ((n + 1) + 1) + (n + n)) 0))
    (G : MvPolynomial (Fin n) (VF M)) (u a h : Fin n → VF M) (z z' s : VF M)
    (hs : s ≠ 0) where
  fromObj : Obj hc (ext hc T h) n
  toObj : Obj hc (ext hc T h) n
  fromShift : IsBernShift G u (finiteValue s hs) z fromObj
  toShift : IsBernShift G a (finiteValue s hs) z toObj
  map : GammaGroundEssentialVFMap fromObj.domain toObj.domain
  preserves : map.Preserves Values.vfValueHom (gammaGroundMeasuredVFWeight fromObj)
    (gammaGroundMeasuredVFWeight toObj)
  graph : ∀ (x : map.source) (y : (rawMixedSpace (M := M) n toObj.arity).Carrier),
    (Fin.append (Fin.append (bernParam u z' s) (bernParam a z' s))
      (Fin.append x.val.1 y.1), Fin.elim0) ∈ Φ.carrier ↔ y = (map.map x).val

private theorem bernShift_phase_congr {T : PaperBase M} {n : ℕ}
    {G : MvPolynomial (Fin n) (VF M)} {b : Fin n → VF M} {γ : Γ M}
    {z z' : VF M} (hz : InMax (z' - z)) {A : Obj hc T n} (hA : IsBernShift G b γ z' A) :
    IsBernShift G b γ z A :=
  ⟨hA.1, fun p => by simpa only [inMax_sub_iff hz] using hA.2.1 p, hA.2.2⟩

set_option maxHeartbeats 1000000 in
private theorem exists_averagingFibreWitness {S T : PaperBase M} (hST : S.base ≤ T.base) {n N : ℕ}
    {G : MvPolynomial (Fin n) (VF M)} (hG : G ≠ 0) (hGS : CoeffsIn S G)
    {R : Fin N → MvPolynomial (Fin ((n + 1) + 1)) (VF M)}
    {Φ : GammaGroundDefSet hc S.toGammaGroundContext.base
      (rawMixedSpace (M := M) (((n + 1) + 1) + ((n + 1) + 1) + (n + n)) 0)}
    (hΦ : BernGraph (Gv := Gv) S G R Φ)
    (a b h : Fin n → VF M) (r z z' s : VF M) (hs : s ≠ 0)
    (haT : ∀ i, (a i).val ∈ (T.base : Set M)) (hbT : ∀ i, (b i).val ∈ (T.base : Set M))
    (hrT : r.val ∈ (T.base : Set M)) (hz'T : z'.val ∈ (T.base : Set M))
    (hsT : s.val ∈ (T.base : Set M)) (hz : InMax (z' - z))
    (hRV : ∀ i, leadingTerm (MvPolynomial.eval (bernParam (fun j => b j + r * h j) z' s) (R i)) =
      leadingTerm (MvPolynomial.eval (bernParam a z' s) (R i))) :
    Nonempty (AveragingFibreWitness (Gv := Gv) (T := T) Φ G (fun j => b j + r * h j) a h z z' s hs) := by
  let l := (n + 1) + 1
  let u := fun j => b j + r * h j
  let p := bernParam u z' s
  let p' := bernParam a z' s
  let q := Fin.append p p'
  let B := ext hc S q
  let L := ext hc T h
  have hTL : T.base ≤ L.base := le_ext hc T h
  have hSL : S.base ≤ L.base := hST.trans hTL
  have huL (i : Fin n) : (u i).val ∈ (L.base : Set M) :=
    (baseField L).add_mem (hTL (hbT i))
      ((baseField L).mul_mem (hTL hrT) (ext_mem (hc := hc) T h i))
  have haL (i : Fin n) : (a i).val ∈ (L.base : Set M) := hTL (haT i)
  have hparamL (v : Fin n → VF M) (hv : ∀ i, (v i).val ∈ (L.base : Set M))
      (i : Fin l) : (bernParam v z' s i).val ∈ (L.base : Set M) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [bernParam, Fin.snoc_last]
      exact hTL hsT
    · rw [bernParam, Fin.snoc_castSucc]
      refine Fin.lastCases ?_ (fun k => ?_) j
      · rw [Fin.snoc_last]
        exact hTL hz'T
      · rw [Fin.snoc_castSucc]
        exact hv k
  have hBL : B.base ≤ L.base := ext_le_of_parameters hSL q (fun i => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · change (Fin.append p p' (Fin.castAdd l j)).val ∈ (L.base : Set M)
      rw [Fin.append_left]
      exact hparamL u huL j
    · change (Fin.append p p' (Fin.natAdd l j)).val ∈ (L.base : Set M)
      rw [Fin.append_right]
      exact hparamL a haL j)
  have hpB (j : Fin l) : (p j).val ∈ (B.base : Set M) := by
    have hm := ext_mem (hc := hc) S q (Fin.castAdd l j)
    change (Fin.append p p' (Fin.castAdd l j)).val ∈ (B.base : Set M) at hm
    rwa [Fin.append_left] at hm
  have hp'B (j : Fin l) : (p' j).val ∈ (B.base : Set M) := by
    have hm := ext_mem (hc := hc) S q (Fin.natAdd l j)
    change (Fin.append p p' (Fin.natAdd l j)).val ∈ (B.base : Set M) at hm
    rwa [Fin.append_right] at hm
  have huB (i : Fin n) : (u i).val ∈ (B.base : Set M) := by
    have hm := hpB (Fin.castSucc (Fin.castSucc i))
    simpa only [p, bernParam, Fin.snoc_castSucc] using hm
  have haB (i : Fin n) : (a i).val ∈ (B.base : Set M) := by
    have hm := hp'B (Fin.castSucc (Fin.castSucc i))
    simpa only [p', bernParam, Fin.snoc_castSucc] using hm
  have hsB : s.val ∈ (B.base : Set M) := by
    have hm := hpB (Fin.last (n + 1))
    simpa only [p, bernParam, Fin.snoc_last] using hm
  have hz'B : z'.val ∈ (B.base : Set M) := by
    have hm := hpB (Fin.castSucc (Fin.last n))
    simpa only [p, bernParam, Fin.snoc_castSucc, Fin.snoc_last] using hm
  have hSB : S.base ≤ B.base := le_ext hc S q
  obtain ⟨D₁, hD₁⟩ := (bernDatum hc S G hG hGS).1 B hSB u s hs huB hsB
  obtain ⟨D₂, hD₂⟩ := (bernDatum hc S G hG hGS).1 B hSB a s hs haB hsB
  obtain ⟨W₁, hW₁⟩ := def51Shift hc B B (le_refl _) D₁ z' hz'B
  obtain ⟨W₂, hW₂⟩ := def51Shift hc B B (le_refl _) D₂ z' hz'B
  have h₁ := bernShift_phase_congr hz (isBernShift_of_isShift _ hD₁ hW₁)
  have h₂ := bernShift_phase_congr hz (isBernShift_of_isShift _ hD₂ hW₂)
  obtain ⟨F, hF, hgraph⟩ := hΦ u a z z' s hs hz hRV W₁.1 W₂.1 h₁ h₂
  have hγBL : B.toGammaGroundContext.base.gamma ⊆ L.toGammaGroundContext.base.gamma := by
    rintro γ ⟨v, hv, rfl⟩
    exact ⟨v, hBL hv, rfl⟩
  exact ⟨⟨objBaseChange hc hBL W₁.1, objBaseChange hc hBL W₂.1,
    isBernShift_baseChange hBL h₁, isBernShift_baseChange hBL h₂,
    F.monoBase hBL hγBL, F.preserves_monoBase hBL hγBL hF, hgraph⟩⟩

private theorem avg_mem_iff_shift {T L : PaperBase M} {n : ℕ}
    {G : MvPolynomial (Fin n) (VF M)} {b h y : Fin n → VF M} {r s z : VF M}
    (hs : s ≠ 0) (hh : ∀ i, InMax (h i))
    {A : Obj hc T (n + n)} {W : Obj hc L n}
    (hA : IsAvg hc G b r s z A)
    (hW : IsBernShift G (fun j => b j + r * h j) (finiteValue s hs) z W)
    (tA : Fin A.arity → CanonicalRV.RVSort M) (tW : Fin W.arity → CanonicalRV.RVSort M) :
    (Fin.append h y, tA) ∈ A.domain.carrier ↔ (y, tW) ∈ W.domain.carrier := by
  rw [hA.2.1, hW.2.1]
  simp only [Fin.append_left, Fin.append_right, inO_mul_iff hs]
  exact and_iff_right hh

end AveragingFibres

section AssembledGraph

variable {hc : CanonicalStructure.IsCanonical (M := M)} {Gv : Type}
variable [LinearOrderedCommGroupWithZero Gv] [Valued (VF M) Gv]

set_option allowUnsafeReducibility true in
attribute [local reducible] SpecialTransformations.DefinableGeometry.Space.prod
  SpecialTransformations.DefinableGeometry.Space.ofEmbedding
  SpecialTransformations.Section4.rawMixedSpace
  SpecialTransformations.Section4.rawVFSpace SpecialTransformations.Section4.rawRVSpace

private abbrev packVF {n : ℕ} (h y : Fin n → VF M) :
    (rawMixedSpace (M := M) (n + n) 0).Carrier := (Fin.append h y, Fin.elim0)

omit [M ⊨ Axioms.ACVF] [Valued (VF M) Gv] [LinearOrderedCommGroupWithZero Gv] in
private theorem packVF_parts {n : ℕ} (p : (rawMixedSpace (M := M) (n + n) 0).Carrier) :
    packVF (p.1 ∘ Fin.castAdd n) (p.1 ∘ Fin.natAdd n) = p :=
  Prod.ext Fin.append_castAdd_natAdd (Subsingleton.elim _ _)

omit [M ⊨ Axioms.ACVF] [Valued (VF M) Gv] [LinearOrderedCommGroupWithZero Gv] in
private theorem eq_mixed_of_eq_vf {n r : ℕ} (hr : r = 0)
    {x y : (rawMixedSpace (M := M) n r).Carrier} (h : x.1 = y.1) : x = y := by
  subst r
  exact Prod.ext h (Subsingleton.elim _ _)

set_option maxHeartbeats 1400000 in
private theorem generic_averaging_relation {S T : PaperBase M} {n : ℕ} (hn : 0 < n)
    (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    {G : MvPolynomial (Fin n) (VF M)}
    {Φ : GammaGroundDefSet hc S.toGammaGroundContext.base
      (rawMixedSpace (M := M) (((n + 1) + 1) + ((n + 1) + 1) + (n + n)) 0)}
    (a b : Fin n → VF M) (r z z' s : VF M) (hs : s ≠ 0)
    (A D : Obj hc T (n + n)) (hA : IsAvg hc G b r s z A) (hD : IsAvg hc G a 0 s z D)
    (hA0 : A.arity = 0) (hD0 : D.arity = 0)
    (W : ∀ h : Fin n → VF M, (∀ i, InMax (h i)) →
      AveragingFibreWitness (Gv := Gv) (T := T) Φ G (fun j => b j + r * h j) a h z z' s hs) :
    ∀ (A₀ D₀ : GammaGroundDefSet hc T.toGammaGroundContext.base
      (rawMixedSpace (M := M) (n + n) 0)),
      (∀ h y t, packVF h y ∈ A₀.carrier ↔ (Fin.append h y, t) ∈ A.domain.carrier) →
      (∀ h y t, packVF h y ∈ D₀.carrier ↔ (Fin.append h y, t) ∈ D.domain.carrier) →
      ∀ R : GammaGroundDefSet hc T.toGammaGroundContext.base
        (Space.prod (rawMixedSpace (M := M) (n + n) 0) (rawMixedSpace (M := M) (n + n) 0)),
        (∀ x y, (x, y) ∈ R.carrier ↔ x ∈ A₀.carrier ∧ y ∈ D₀.carrier ∧
          (∀ i : Fin n, x.1 (Fin.castAdd n i) = y.1 (Fin.castAdd n i)) ∧
          (Fin.append (Fin.append (bernParam (fun i => b i + r * x.1 (Fin.castAdd n i)) z' s)
            (bernParam a z' s))
            (Fin.append (x.1 ∘ Fin.natAdd n) (y.1 ∘ Fin.natAdd n)), Fin.elim0) ∈ Φ.carrier) →
        ∃ F : GammaGroundEssentialVFMap A₀ D₀, ∀ x : F.source, (x.val, (F.map x).val) ∈ R.carrier := by
  intro A₀ D₀ hA₀ hD₀ R hR
  let H := {h : Fin n → VF M // ∀ i, InMax (h i)}
  let U (h : H) := (W h.val h.property).fromObj
  let V (h : H) := (W h.val h.property).toObj
  let F (h : H) := (W h.val h.property).map
  let ucoord (h : H) (y : Fin n → VF M) : (rawMixedSpace (M := M) n (U h).arity).Carrier :=
    (y, fun j => (Fin.cast (W h.val h.property).fromShift.1 j).elim0)
  let vcoord (h : H) (y : Fin n → VF M) : (rawMixedSpace (M := M) n (V h).arity).Carrier :=
    (y, fun j => (Fin.cast (W h.val h.property).toShift.1 j).elim0)
  have hmemA (h : H) (y : Fin n → VF M) :
      packVF h.val y ∈ A₀.carrier ↔ ucoord h y ∈ (U h).domain.carrier :=
    (hA₀ h.val y (fun j => (Fin.cast hA0 j).elim0)).trans
      (avg_mem_iff_shift hs h.property hA (W h.val h.property).fromShift _ _)
  have hmemD (h : H) (y : Fin n → VF M) :
      packVF h.val y ∈ D₀.carrier ↔ vcoord h y ∈ (V h).domain.carrier := by
    have hV : IsBernShift G (fun j => a j + 0 * h.val j) (finiteValue s hs) z (V h) := by
      simpa only [zero_mul, add_zero] using (W h.val h.property).toShift
    exact (hD₀ h.val y (fun j => (Fin.cast hD0 j).elim0)).trans
      (avg_mem_iff_shift hs h.property hD hV _ _)
  have hu (h : H) (x : (F h).source) : ucoord h x.val.1 = x.val :=
    eq_mixed_of_eq_vf (W h.val h.property).fromShift.1 rfl
  have hvcoord (h : H) (x : (F h).target) : vcoord h x.val.1 = x.val :=
    eq_mixed_of_eq_vf (W h.val h.property).toShift.1 rfl
  have hlift (h : H) (x : (F h).source) (y : Fin n → VF M) :
      (packVF h.val x.val.1, packVF h.val y) ∈ R.carrier ↔ y = ((F h).map x).val.1 := by
    rw [hR]
    have hxF : (packVF h.val x.val.1).1 ∘ Fin.natAdd n = x.val.1 :=
      funext (fun i => Fin.append_right _ _ i)
    have hyF : (packVF h.val y).1 ∘ Fin.natAdd n = y :=
      funext (fun i => Fin.append_right _ _ i)
    rw [hxF, hyF]
    have hgraph := (W h.val h.property).graph x (vcoord h y)
    simp only [packVF, Fin.append_left]
    constructor
    · intro he
      exact congrArg Prod.fst (hgraph.mp he.2.2.2)
    · intro he
      have hey : vcoord h y = ((F h).map x).val :=
        eq_mixed_of_eq_vf (W h.val h.property).toShift.1 he
      have hxU : ucoord h x.val.1 ∈ (U h).domain.carrier := by
        rw [hu]
        exact (F h).source_subset x.property
      have hyV : vcoord h y ∈ (V h).domain.carrier := by
        rw [hey]
        exact (F h).target_subset ((F h).map x).property
      exact ⟨(hmemA h x.val.1).mpr hxU, (hmemD h y).mpr hyV, fun _ => True.intro, hgraph.mpr hey⟩
  have hsource (h : H) (y : Fin n → VF M)
      (hy : packVF h.val y ∈ A₀.carrier)
      (hgen : AlgebraicIndependent (vfParameterField (T.base : Set M)) (Fin.append h.val y)) :
      ucoord h y ∈ (F h).source.carrier := by
    let C := (ext hc T h.val).toGammaGroundContext
    exact gammaGround_mem_of_small_complement (F h).source C.uncountable.le
      C.saturated C.small_real hv hn (F h).source_small
      ⟨⟨ucoord h y, (hmemA h y).mp hy⟩, thm56_independent_tail_over_extension (hc := hc) T h.val y hgen⟩
  have htarget (h : H) (y : Fin n → VF M)
      (hy : packVF h.val y ∈ D₀.carrier)
      (hgen : AlgebraicIndependent (vfParameterField (T.base : Set M)) (Fin.append h.val y)) :
      vcoord h y ∈ (F h).target.carrier := by
    let C := (ext hc T h.val).toGammaGroundContext
    exact gammaGround_mem_of_small_complement (F h).target C.uncountable.le
      C.saturated C.small_real hv hn (F h).target_small
      ⟨⟨vcoord h y, (hmemD h y).mp hy⟩, thm56_independent_tail_over_extension (hc := hc) T h.val y hgen⟩
  let P := rawMixedSpace (M := M) (n + n) 0
  let head (x : P.Carrier) := x.1 ∘ Fin.castAdd n
  let tail (x : P.Carrier) := x.1 ∘ Fin.natAdd n
  have hp (x : P.Carrier) : packVF (head x) (tail x) = x := packVF_parts x
  have hheadA (x : A₀) : ∀ i, InMax (head x.val i) := by
    have h := (hA₀ (head x.val) (tail x.val) (fun j => (Fin.cast hA0 j).elim0)).mp
      ((hp x.val).symm ▸ x.property)
    exact fun i => by
      have hh := ((hA.2.1 _).mp h).1 i
      change InMax (Fin.append (head x.val) (tail x.val) (Fin.castAdd n i)) at hh
      rwa [Fin.append_left] at hh
  have hheadD (x : D₀) : ∀ i, InMax (head x.val i) := by
    have h := (hD₀ (head x.val) (tail x.val) (fun j => (Fin.cast hD0 j).elim0)).mp
      ((hp x.val).symm ▸ x.property)
    exact fun i => by
      have hh := ((hD.2.1 _).mp h).1 i
      change InMax (Fin.append (head x.val) (tail x.val) (Fin.castAdd n i)) at hh
      rwa [Fin.append_left] at hh
  have hlo (x y : P.Carrier) (h : (x, y) ∈ R.carrier) : head x = head y :=
    funext ((hR x y).mp h).2.2.1
  have hgen_head (x : P.Carrier)
      (hx : AlgebraicIndependent (vfParameterField (T.base : Set M)) x.1) :
      AlgebraicIndependent (vfParameterField (T.base : Set M)) (head x) :=
    hx.comp (Fin.castAdd n) (Fin.castAdd_injective n n)
  have hgen_pack (x : P.Carrier)
      (hx : AlgebraicIndependent (vfParameterField (T.base : Set M)) x.1) :
      AlgebraicIndependent (vfParameterField (T.base : Set M)) (Fin.append (head x) (tail x)) := by
    have e : Fin.append (head x) (tail x) = x.1 := congrArg Prod.fst (hp x)
    rwa [e]
  apply thm56_essentialVFMap_of_generic_relation hv (by omega : 0 < n + n) R
    (fun w hw => ⟨((hR _ _).mp hw).1, ((hR _ _).mp hw).2.1⟩)
  · intro x
    let h : H := ⟨head x.val.val, hheadA x.val⟩
    let p : (F h).source := ⟨ucoord h (tail x.val.val),
      hsource h _ ((hp x.val.val).symm ▸ x.val.property) (hgen_pack _ x.property)⟩
    let y := packVF h.val ((F h).map p).val.1
    refine ⟨y, ?_, fun y' hy' => ?_⟩
    · exact (hp x.val.val) ▸ (hlift h p _).mpr rfl
    · have he := hlo _ _ hy'
      have he' : packVF h.val (tail y') = y' := by
        change head x.val.val = head y' at he
        change packVF (head x.val.val) (tail y') = y'
        rw [he, hp]
      have ht : tail y' = ((F h).map p).val.1 :=
        (hlift h p _).mp (he'.symm ▸ (hp x.val.val).symm ▸ hy')
      exact he'.symm.trans (congrArg (packVF h.val) ht)
  · intro x y hxy
    let h : H := ⟨head x.val.val, hheadA x.val⟩
    let p : (F h).source := ⟨ucoord h (tail x.val.val),
      hsource h _ ((hp x.val.val).symm ▸ x.val.property) (hgen_pack _ x.property)⟩
    have he := hlo _ _ hxy
    have he' : packVF h.val (tail y) = y := by
      change head x.val.val = head y at he
      change packVF (head x.val.val) (tail y) = y
      rw [he, hp]
    have ht : tail y = ((F h).map p).val.1 :=
      (hlift h p _).mp (he'.symm ▸ (hp x.val.val).symm ▸ hxy)
    let C := (ext hc T h.val).toGammaGroundContext
    have hy := gammaGround_independent_map (F h).map
      (GammaGroundMap.finiteFibres_of_injective (F h).bijective.injective)
      C.uncountable.le C.small_real p
      (thm56_independent_tail_over_extension (hc := hc) T h.val (tail x.val.val) (hgen_pack _ x.property))
    rw [← ht] at hy
    exact (congrArg Prod.fst he') ▸
      thm56_independent_append_of_independent_tail (hc := hc) T h.val (tail y) (hgen_head _ x.property) hy
  · intro x x' y hxy hx'y
    let h : H := ⟨head x.val.val, hheadA x.val⟩
    have he : head x.val.val = head x'.val.val := (hlo _ _ hxy).trans (hlo _ _ hx'y).symm
    have he' : packVF h.val (tail x'.val.val) = x'.val.val := by
      change packVF (head x.val.val) (tail x'.val.val) = x'.val.val
      rw [he, hp]
    have hy' : packVF h.val (tail y) = y := by
      change packVF (head x.val.val) (tail y) = y
      rw [hlo _ _ hxy, hp]
    let p : (F h).source := ⟨ucoord h (tail x.val.val),
      hsource h _ ((hp x.val.val).symm ▸ x.val.property) (hgen_pack _ x.property)⟩
    have hx'gen : AlgebraicIndependent (vfParameterField (T.base : Set M)) (Fin.append h.val (tail x'.val.val)) := by
      have h₀ : Fin.append h.val (tail x'.val.val) = x'.val.val.1 := congrArg Prod.fst he'
      rw [h₀]
      exact x'.property
    let p' : (F h).source := ⟨ucoord h (tail x'.val.val),
      hsource h _ (he'.symm ▸ x'.val.property) hx'gen⟩
    have ht := (hlift h p (tail y)).mp (hy'.symm ▸ (hp x.val.val).symm ▸ hxy)
    have ht' := (hlift h p' (tail y)).mp (hy'.symm ▸ he'.symm ▸ hx'y)
    have hm : (F h).map p = (F h).map p' := Subtype.ext
      (eq_mixed_of_eq_vf (W h.val h.property).toShift.1 (ht.symm.trans ht'))
    have htail : tail x.val.val = tail x'.val.val :=
      congrArg (fun a : (F h).source => a.val.1) ((F h).bijective.injective hm)
    exact (hp x.val.val).symm.trans ((congrArg (packVF h.val) htail).trans he')
  · intro y
    let h : H := ⟨head y.val.val, hheadD y.val⟩
    let q : (F h).target := ⟨vcoord h (tail y.val.val),
      htarget h _ ((hp y.val.val).symm ▸ y.val.property) (hgen_pack _ y.property)⟩
    let p := (F h).symm.map q
    have hmap : (F h).map p = q := (F h).map.apply_inverse (F h).bijective q
    let C := (ext hc T h.val).toGammaGroundContext
    have hpgen := gammaGround_independent_map (F h).symm.map
      (GammaGroundMap.finiteFibres_of_injective (F h).symm.bijective.injective)
      C.uncountable.le C.small_real q
      (thm56_independent_tail_over_extension (hc := hc) T h.val (tail y.val.val) (hgen_pack _ y.property))
    let x := packVF h.val p.val.1
    have hpU : ucoord h p.val.1 ∈ (U h).domain.carrier := by
      rw [hu h p]
      exact (F h).source_subset p.property
    have hx : x ∈ A₀.carrier := (hmemA h p.val.1).mpr hpU
    refine ⟨⟨⟨x, hx⟩, thm56_independent_append_of_independent_tail (hc := hc) T h.val p.val.1
      (hgen_head _ y.property) hpgen⟩, ?_⟩
    have he : packVF h.val (tail y.val.val) = y.val.val := hp y.val.val
    change (packVF h.val p.val.1, y.val.val) ∈ R.carrier
    rw [← he]
    exact (hlift h p (tail y.val.val)).mpr (congrArg (fun a : (F h).target => a.val.1) hmap.symm)

end AssembledGraph

section AveragingComparison

open SpecialTransformations.Section9

variable {hc : CanonicalStructure.IsCanonical (M := M)}
variable [CharZero (VF M)] {Gv : Type} [LinearOrderedCommGroupWithZero Gv] [Valued (VF M) Gv]
variable (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

set_option allowUnsafeReducibility true in
attribute [local reducible] SpecialTransformations.DefinableGeometry.Space.prod
  SpecialTransformations.DefinableGeometry.Space.ofEmbedding
  SpecialTransformations.Section4.rawMixedSpace
  SpecialTransformations.Section4.rawVFSpace SpecialTransformations.Section4.rawRVSpace

set_option maxHeartbeats 1600000 in
private theorem compare_averaging_classes {S T : PaperBase M} (hST : S.base ≤ T.base)
    {n N : ℕ} (hn : 0 < n) {G : MvPolynomial (Fin n) (VF M)} (hG : G ≠ 0) (hGS : CoeffsIn S G)
    {R : Fin N → MvPolynomial (Fin ((n + 1) + 1)) (VF M)}
    {Φ : GammaGroundDefSet hc S.toGammaGroundContext.base
      (rawMixedSpace (M := M) (((n + 1) + 1) + ((n + 1) + 1) + (n + n)) 0)}
    (hΦ : BernGraph (Gv := Gv) S G R Φ) (a b : Fin n → VF M) (e r s z z' : VF M)
    (hs : s ≠ 0) (haT : ∀ i, (a i).val ∈ (T.base : Set M)) (hbT : ∀ i, (b i).val ∈ (T.base : Set M))
    (hrT : r.val ∈ (T.base : Set M)) (hsT : s.val ∈ (T.base : Set M))
    (hz'T : z'.val ∈ (T.base : Set M)) (hb : b ∈ ball a e)
    (her : vfValue e ≤ vfValue r) (hz : InMax (z' - z))
    (hRV : ∀ u ∈ ball a e, ∀ i, leadingTerm (MvPolynomial.eval (bernParam u z' s) (R i)) =
      leadingTerm (MvPolynomial.eval (bernParam a z' s) (R i)))
    (A D : BddObj hc T (n + n)) (hA : IsAvg hc G b r s z A.1) (hD : IsAvg hc G a 0 s z D.1) :
    bddKClass hc hv T A = bddKClass hc hv T D := by
  obtain ⟨⟨kA, domA, finA, formA⟩, bddA⟩ := A
  obtain ⟨⟨kD, domD, finD, formD⟩, bddD⟩ := D
  have hkA : kA = 0 := hA.1
  have hkD : kD = 0 := hD.1
  subst kA
  subst kD
  let A : BddObj hc T (n + n) := ⟨⟨0, domA, finA, formA⟩, bddA⟩
  let D : BddObj hc T (n + n) := ⟨⟨0, domD, finD, formD⟩, bddD⟩
  have hmemA (h y : Fin n → VF M) (t : Fin 0 → CanonicalRV.RVSort M) :
      packVF h y ∈ domA.carrier ↔ (Fin.append h y, t) ∈ A.1.domain.carrier := by
    have ht : t = Fin.elim0 := Subsingleton.elim _ _
    rw [ht]
  have hmemD (h y : Fin n → VF M) (t : Fin 0 → CanonicalRV.RVSort M) :
      packVF h y ∈ domD.carrier ↔ (Fin.append h y, t) ∈ D.1.domain.carrier := by
    have ht : t = Fin.elim0 := Subsingleton.elim _ _
    rw [ht]
  have hW (h : Fin n → VF M) (hh : ∀ i, InMax (h i)) :=
    exists_averagingFibreWitness hST hG hGS hΦ a b h r z z' s hs haT hbT hrT hz'T hsT hz
      (hRV _ (thm56_affine_mem_ball hb her hh))
  let W (h : Fin n → VF M) (hh : ∀ i, InMax (h i)) := Classical.choice (hW h hh)
  obtain ⟨Q, hQ⟩ := thm56_exists_averaging_graph hST Φ a b r z' s haT hbT hrT hz'T hsT domA domD
  obtain ⟨F, hF⟩ := generic_averaging_relation hn hv a b r z z' s hs A.1 D.1
    hA hD rfl rfl W domA domD hmemA hmemD Q hQ
  apply thm56_class_eq_of_preservesGeneric hv A D F
  intro p hp
  let h := p.val.1 ∘ Fin.castAdd n
  let y := p.val.1 ∘ Fin.natAdd n
  have hh : ∀ i, InMax (h i) := ((hA.2.1 p.val).mp (F.source_subset p.property)).1
  let W₀ := W h hh
  let f := W₀.map
  let y₀ : (rawMixedSpace (M := M) n W₀.fromObj.arity).Carrier :=
    (y, fun j => (Fin.cast W₀.fromShift.1 j).elim0)
  have hpA : packVF h y ∈ A.1.domain.carrier := by
    have he : packVF h y = p.val := packVF_parts p.val
    rw [he]
    exact F.source_subset p.property
  have hy : y₀ ∈ W₀.fromObj.domain.carrier :=
    (avg_mem_iff_shift hs hh hA W₀.fromShift Fin.elim0 y₀.2).mp hpA
  let Cₕ := (ext hc T h).toGammaGroundContext
  let C := T.toGammaGroundContext
  have hpEq : Fin.append h y = p.val.1 := congrArg Prod.fst (packVF_parts p.val)
  have hyGen := thm56_independent_tail_over_extension (hc := hc) T h y (hpEq.symm ▸ hp)
  let py : f.source := ⟨y₀, gammaGround_mem_of_small_complement f.source Cₕ.uncountable.le
    Cₕ.saturated Cₕ.small_real hv hn f.source_small ⟨⟨y₀, hy⟩, hyGen⟩⟩
  obtain ⟨j, ⟨fChart, ⟨σ, hσ⟩, hj⟩, hweight⟩ := W₀.preserves py
  obtain ⟨L, FChart, ⟨ρ, hρ⟩, hder⟩ := gammaGround_differentiable_of_independent
    C.uncountable.le C.saturated C.small_real hv F.map p hp
  let δ := max ρ σ
  have hfixed (x) (hx : x ∈ vfBall p.val.1 δ) (i : Fin n) :
      FChart x (Fin.castAdd n i) = x (Fin.castAdd n i) := by
    obtain ⟨hxF, he⟩ := hρ x (vfBall_anti (le_max_left _ _) hx)
    have hh := ((hQ _ _).mp (hF ⟨(x, p.val.2), hxF⟩)).2.2.1 i
    have hval := congrFun (congrArg Prod.fst he) (Fin.castAdd n i)
    exact hval.symm.trans hh.symm
  have hslice : Set.EqOn (fun y' => FChart (Fin.append h y') ∘ Fin.natAdd n)
      fChart (vfBall y δ) := by
    intro y' hy'
    have htotal : Fin.append h y' ∈ vfBall p.val.1 ρ := by
      have ht := vfBall_anti (le_max_left ρ σ) hy'
      intro i
      refine Fin.addCases (fun k => ?_) (fun k => ?_) i
      · rw [Fin.append_left]
        change ρ.val < Values.vfValueHom (p.val.1 (Fin.castAdd n k) - p.val.1 (Fin.castAdd n k))
        rw [sub_self]
        exact gamma_lt_value_zero _
      · change ρ.val < Values.vfValueHom (Fin.append h y' (Fin.natAdd n k) - y k)
        rw [Fin.append_right]
        exact ht k
    obtain ⟨hx, he⟩ := hρ (Fin.append h y') htotal
    obtain ⟨hyf, hef⟩ := hσ y' (vfBall_anti (le_max_right _ _) hy')
    let x : F.source := ⟨(Fin.append h y', p.val.2), hx⟩
    let w : f.source := ⟨(y', py.val.2), hyf⟩
    let v : (rawMixedSpace (M := M) n W₀.toObj.arity).Carrier :=
      (FChart (Fin.append h y') ∘ Fin.natAdd n, fun j => (Fin.cast W₀.toShift.1 j).elim0)
    have hg := ((hQ _ _).mp (hF x)).2.2.2
    have heF : (F.map x).val.1 = FChart (Fin.append h y') := congrArg Prod.fst he
    have hg' : (Fin.append
        (Fin.append (bernParam (fun i => b i + r * h i) z' s) (bernParam a z' s))
        (Fin.append w.val.1 v.1), Fin.elim0) ∈ Φ.carrier := by
      change (Fin.append (Fin.append
        (bernParam (fun i => b i + r * Fin.append h y' (Fin.castAdd n i)) z' s) (bernParam a z' s))
        (Fin.append (Fin.append h y' ∘ Fin.natAdd n) ((F.map x).val.1 ∘ Fin.natAdd n)),
        Fin.elim0) ∈ Φ.carrier at hg
      have hy'' : Fin.append h y' ∘ Fin.natAdd n = y' := funext (fun k => Fin.append_right _ _ k)
      rw [hy'', heF] at hg
      simpa only [Fin.append_left] using hg
    exact (congrArg Prod.fst ((W₀.graph w v).mp hg')).trans (congrArg Prod.fst hef)
  have hJac : (LinearMap.toMatrix' L).det = j :=
    thm56_local_jacobian_eq_slice δ hfixed hslice hder.hasJacobianAt hj
  have htail : (F.map p).val.1 ∘ Fin.natAdd n = (f.map py).val.1 := by
    obtain ⟨hpF, he⟩ := hρ p.val.1 (mem_vfBall_self _ _)
    have hp₀ : (⟨(p.val.1, p.val.2), hpF⟩ : F.source) = p := Subtype.ext (Prod.eta _)
    obtain ⟨hpy, hef⟩ := hσ y (mem_vfBall_self _ _)
    have hpy₀ : (⟨(y, py.val.2), hpy⟩ : f.source) = py :=
      Subtype.ext (Prod.ext rfl rfl)
    rw [hp₀] at he
    rw [hpy₀] at hef
    have hsl := hslice (mem_vfBall_self y δ)
    change FChart (Fin.append h y) ∘ Fin.natAdd n = fChart y at hsl
    rw [hpEq] at hsl
    rw [congrArg Prod.fst he, hsl, congrArg Prod.fst hef]
  refine ⟨j, ⟨FChart, ⟨ρ, hρ⟩, hJac ▸ hder.hasJacobianAt⟩, ?_⟩
  change (gammaGroundFormValue formA ⟨p.val, _⟩).val =
    (gammaGroundFormValue formD ⟨(F.map p).val, _⟩).val * Values.vfValueHom j
  rw [hA.2.2, hD.2.2]
  change gammaGroundMeasuredVFWeight W₀.fromObj ⟨py.val, _⟩ =
    gammaGroundMeasuredVFWeight W₀.toObj ⟨(f.map py).val, _⟩ * Values.vfValueHom j at hweight
  rw [gammaGroundMeasuredVFWeight, gammaGroundMeasuredVFWeight, W₀.fromShift.2.2,
    W₀.toShift.2.2] at hweight
  change vfValue (MvPolynomial.eval y G) =
    vfValue (MvPolynomial.eval ((F.map p).val.1 ∘ Fin.natAdd n) G) * Values.vfValueHom j
  rw [htail]
  exact hweight

/-- The class of the average is the class of the product with the fixed
reference phase fibre. -/
theorem thm56_averagingClassComparison :
    BernAveragingClassComparison (hc := hc) hv := by
  intro S T hST n N G hG hGS R Φ hΦ a b e r s z z' hs haT hbT hrT hsT hz'T hb her hz hRV A W hA hW
  let D := bddProduct hc T (mPow hc T n) W
  have hD : IsAvg hc G a 0 s z D.1 := thm56_isAvg_reference_product hs hW
  cases n with
  | zero =>
    have hA' : IsAvg hc G a 0 s z A.1 := by
      refine ⟨hA.1, fun p => ?_, hA.2.2⟩
      rw [hA.2.1]
      have he : (fun i : Fin 0 => b i + r * p.1 (Fin.castAdd 0 i)) =
          (fun i : Fin 0 => a i + 0 * p.1 (Fin.castAdd 0 i)) :=
        Subsingleton.elim _ _
      rw [he]
    exact congrArg (bddKClass hc hv T) (avg_unique hA' hD)
  | succ n =>
    exact compare_averaging_classes hv hST (Nat.succ_pos n) hG hGS hΦ a b e r s z z' hs
      haT hbT hrT hsT hz'T hb her hz hRV A D hA hD

/-- Theorem 5.6 follows from Lemmas 5.9, 5.10, and 5.11. -/
theorem thm56_of (h59 : Lemma59 hc (G := Gv)) (h510 : Lemma510 (M := M))
    (h511 : Lemma511 hc hv) : Thm56 hc hv :=
  thm56_of_averagingClassComparison hv h59 h510 h511 (thm56_averagingClassComparison (hc := hc) hv)

end AveragingComparison

end SpecializingHK.PaperII.Section5
