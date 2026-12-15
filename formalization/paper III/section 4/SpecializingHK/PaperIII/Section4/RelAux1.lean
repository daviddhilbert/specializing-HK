import SpecializingHK.PaperIII.Section4.Exp
import FourierSection3.BoundedLemma33

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language AlgebraicGeometry CategoryTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecializingHK.PaperI.Section2
open DiamondIntegral.Section2 DiamondIntegral.Section6
open FourierSection2 FourierSection3.Bdd

namespace SpecializingHK.PaperIII.Section4.LaurentSetting

section Padding

variable {k : Type} [Field k]

private def paddingVar {m : ℕ} (B B' : Box m) (hhi : B'.hi = B.hi)
    (hlo : ∀ i, B'.lo i ≤ B.lo i) (p : Σ i, Fin (B'.hi i - B'.lo i).toNat) :
    MvPolynomial (Fin B.dim) k :=
  if h : B.lo p.1 ≤ B'.lo p.1 + (p.2 : ℤ) then
    MvPolynomial.X (B.idx p.1 ⟨(B'.lo p.1 + (p.2 : ℤ) - B.lo p.1).toNat, by
      have hj := p.2.2
      have hlow := hlo p.1
      have hhigh := congrFun hhi p.1
      omega⟩)
  else 0

/-- Pullback of coordinate polynomials under the map that pads the newly added degrees with zero. -/
def paddingAlg {m : ℕ} (B B' : Box m) (hhi : B'.hi = B.hi) (hlo : ∀ i, B'.lo i ≤ B.lo i) :
    MvPolynomial (Fin B'.dim) k →ₐ[k] MvPolynomial (Fin B.dim) k :=
  MvPolynomial.aeval (paddingVar B B' hhi hlo ∘ finSigmaFinEquiv.symm)

/-- Zero padding is the spectrum map of the substitution of its coordinate polynomials. -/
theorem zeroPadding_hom_eq_specMap {m : ℕ} (B B' : Box m)
    (hhi : B'.hi = B.hi) (hlo : ∀ i, B'.lo i ≤ B.lo i) :
    (zeroPadding (k := k) B B' hhi hlo).hom =
      Spec.map (CommRingCat.ofHom (paddingAlg (k := k) B B' hhi hlo).toRingHom) := rfl

/-- On each coordinate, zero padding gives the retained coordinate of the same degree, or zero. -/
theorem paddingAlg_X_idx {m : ℕ} (B B' : Box m) (hhi : B'.hi = B.hi)
    (hlo : ∀ i, B'.lo i ≤ B.lo i) (i : Fin m) (j : Fin (B'.hi i - B'.lo i).toNat) :
    paddingAlg (k := k) B B' hhi hlo (MvPolynomial.X (B'.idx i j)) =
      if h : B.lo i ≤ B'.lo i + (j : ℤ) then
        MvPolynomial.X (B.idx i ⟨(B'.lo i + (j : ℤ) - B.lo i).toNat, by
          have hhigh := congrFun hhi i
          have _hj := j.isLt
          have hlow := hlo i
          omega⟩)
      else 0 := by
  rw [paddingAlg, MvPolynomial.aeval_X]
  exact congrArg (paddingVar (k := k) B B' hhi hlo) (finSigmaFinEquiv.symm_apply_apply ⟨i, j⟩)

end Padding

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable [CharZero (VF M)] {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)

/-- Finitely many objects have a common support bound and cutoff, with support bound at most zero. -/
theorem exists_list_cutoff {m : ℕ}
    (xs : List (Σ n : ℕ, DiamondCategory.VFObject (L.S.base : Set M) (m + n))) :
    ∃ l N : ℤ, l ≤ 0 ∧ l < N ∧ ∀ X ∈ xs, L.IsCutoff X.2 l N := by
  induction xs with
  | nil => exact ⟨0, 1, le_rfl, by decide, by simp⟩
  | cons X xs ih =>
    obtain ⟨l, N, hl, hlN, hs⟩ := ih
    obtain ⟨a, C, hX⟩ := L.exists_cutoff X.2
    refine ⟨min a l, max C N, (min_le_right _ _).trans hl,
      (min_le_right _ _).trans_lt (hlN.trans_le (le_max_right _ _)), ?_⟩
    intro Y hY
    rcases List.mem_cons.mp hY with rfl | hY
    · exact hX.mono L (min_le_left _ _) (le_max_left _ _)
    · exact (hs Y hY).mono L (min_le_right _ _) (le_max_right _ _)

omit [CharZero (VF M)] in
private theorem cutoffB_of_coset {n : ℕ}
    {X : DiamondCategory.VFObject (L.S.base : Set M) (1 + n)} {l N : ℤ}
    (hl : l ≤ 0) (hX : L.IsCutoff X l N)
    (hcoset : ∀ a b : Fin 1 → VF M, a 0 - b 0 ∈ mmSet → FibresCo X a b) :
    L.IsCutoffB X (Box.const 1 l 1 (by omega)) l N := by
  refine ⟨hX.1, fun p hp => ⟨fun i => hX.2.1 p hp _, fun i => hX.2.1 p hp _⟩, ?_⟩
  intro x y s hy hy'
  let a : Fin 1 → VF M := fun i => x (Fin.castAdd n i)
  let b : Fin 1 → VF M := fun i => (x + y) (Fin.castAdd n i)
  let v : Fin n → VF M := fun i => x (Fin.natAdd 1 i)
  let w : Fin n → VF M := fun i => y (Fin.natAdd 1 i)
  have ha : Fin.append a v = x := by
    funext i
    exact Fin.addCases (fun j => by simp [a]) (fun j => by simp [v]) i
  have hb : Fin.append b (v + w) = x + y := by
    funext i
    exact Fin.addCases (fun j => by simp [b]) (fun j => by simp [v, w]) i
  have hw : ∀ i, (L.vt ^ N).val ≤ vfValue ((Fin.append (0 : Fin 1 → VF M) w) i) := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left, Pi.zero_apply] using L.vt_zpow_le_vfValue_zero N
    · simpa only [Fin.append_right, w] using hy' j
  have hm : b 0 - a 0 ∈ mmSet := by
    change (1 : Gamma M).val < vfValue ((x _ + y _) - x _)
    rw [add_sub_cancel_left]
    have h01 : (L.vt ^ (0 : ℤ)).val < (L.vt ^ (1 : ℤ)).val :=
      lt_of_not_ge fun h => (by decide : ¬ (1 : ℤ) ≤ 0) ((L.vt_zpow_le_iff 1 0).mp h)
    exact lt_of_lt_of_le (by simpa only [zpow_zero, Box.const] using h01) (hy 0)
  have hadd : Fin.append a v + Fin.append (0 : Fin 1 → VF M) w = Fin.append a (v + w) := by
    funext i
    exact Fin.addCases (fun j => by simp) (fun j => by simp) i
  have hstep := hX.2.2 (Fin.append a v) (Fin.append (0 : Fin 1 → VF M) w) s hw
  rw [hadd] at hstep
  have hco := hcoset b a hm
  have hA : ((Fin.append a v, s) : Mixed M (1 + n) X.labels) = (x, s) := Prod.ext ha rfl
  have hB : ((Fin.append b (v + w), s) : Mixed M (1 + n) X.labels) = (x + y, s) := Prod.ext hb rfl
  have hAm := Iff.of_eq (congrArg (fun p : Mixed M (1 + n) X.labels => p ∈ X.carrier.carrier) hA)
  have hBm := Iff.of_eq (congrArg (fun p : Mixed M (1 + n) X.labels => p ∈ X.carrier.carrier) hB)
  refine ⟨hAm.symm.trans (hstep.1.trans ((hco.1 (v + w, s)).symm.trans hBm)), ?_⟩
  intro hx hxy
  have hx' := hAm.mpr hx
  have hxy' := hBm.mpr hxy
  have hmid := (hco.1 (v + w, s)).mp hxy'
  exact (gmv_congr X hx hx' hA.symm).trans
    ((hstep.2 hx' hmid).trans ((hco.2 (v + w, s) hxy' hmid).symm.trans (gmv_congr X hxy' hxy hB)))

/-- An invariant function has a representative with phase cutoff one and uniform cutoffs in its
other variables. -/
theorem existsNormalizedPhaseRep (Φ : FnOmega L.SetK) :
    ∃ (R : Bounded.Rep (M := M) (L.S.base : Set M) 1) (h : ℕ) (l' N : ℤ),
      (Quotient.mk _ R : L.SetK.Fun 1) = Φ.1 ∧ L.CosetFibres R ∧
      L.WorksB R (Box.const 1 (-(h : ℤ)) 1 (by omega)) l' N := by
  obtain ⟨R, hR, hcoset⟩ := lemma_3_3_MM Φ.1 Φ.2
  obtain ⟨l, N, hl, _, hcut⟩ := L.exists_list_cutoff (R.pos ++ R.neg)
  have heq : -(l.natAbs : ℤ) = l := by omega
  refine ⟨R, l.natAbs, l, N, hR, fun X hX a b hab => (hcoset X hX a b hab).extObj_eq, ?_⟩
  intro X hX
  simpa only [heq] using L.cutoffB_of_coset hl (hcut X hX) (hcoset X hX)

end SpecializingHK.PaperIII.Section4.LaurentSetting
