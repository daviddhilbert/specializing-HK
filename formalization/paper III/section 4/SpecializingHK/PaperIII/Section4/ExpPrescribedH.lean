import SpecializingHK.PaperIII.Section4.RelAux1
import FourierSection2.BoundedBasePoints
import FourierSection2.BoundedSL2Hecke

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open FourierSection2 FourierSection2.Bounded.SL2Psi FourierSection3 FourierSection3.Bdd

namespace SpecializingHK.PaperIII.Section4

namespace LaurentSetting

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)

private theorem phaseRadius_named [CharZero (VF M)] (h : ℕ) :
    Bounded.GammaNamed (L.S.base : Set M) (L.vt ^ (-(h : ℤ))) := by
  let a : LaurentSeries k := HahnSeries.single (-(h : ℤ)) 1
  have ha : a ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have hιa : L.ι a ≠ 0 := (map_ne_zero L.ι).mpr ha
  have heq : finiteValue (L.ι a) hιa = L.vt ^ (-(h : ℤ)) := by
    apply Subtype.ext
    change vfValue (L.ι a) = _
    rw [L.vfValue_iota_eq a ha, HahnSeries.order_single one_ne_zero]
  rw [← heq]
  exact L.SetK.finiteValue_named_of_mem (L.ι a) hιa ((L.base_vf _).mpr ⟨a, rfl⟩)

private theorem phaseDisc_mem_iff (h : ℕ) {x x' : Fin 1 → VF M}
    (hxx' : x 0 - x' 0 ∈ mmSet) :
    x ∈ Bounded.closedDiscSet (L.vt ^ (-(h : ℤ))) ↔
      x' ∈ Bounded.closedDiscSet (L.vt ^ (-(h : ℤ))) := by
  apply Bounded.closedDisc_invariant
  intro i
  fin_cases i
  have hb := (L.vt_zpow_le_iff (-(h : ℤ)) 0).mpr (by omega)
  rw [L.vt_zpow_zero_val] at hb
  exact hb.trans_lt hxx'

variable [CharZero (VF M)]

private def restrictPhase (h : ℕ) {n : ℕ}
    (X : VFObject (L.S.base : Set M) (1 + n)) : VFObject (L.S.base : Set M) (1 + n) :=
  restrictTo L.SetK.C.model00 L.hc L.SetK.C.uncountable L.SetK.C.saturated
    (modelValued_compatible (M := M)) (Bounded.closedDiscSet (L.vt ^ (-(h : ℤ))))
    (Bounded.closedDiscSet_definable (L.phaseRadius_named h))
    ((Bounded.closedDisc_invariant _).isClopen modelValued_compatible) X

private theorem mem_restrictPhase (h : ℕ) {n : ℕ}
    (X : VFObject (L.S.base : Set M) (1 + n)) (p : Mixed M (1 + n) X.labels) :
    p ∈ (L.restrictPhase h X).carrier.carrier ↔
      p ∈ X.carrier.carrier ∧ headPt p.1 ∈ Bounded.closedDiscSet (L.vt ^ (-(h : ℤ))) :=
  Iff.rfl

private theorem restrictPhase_fibresCo (h : ℕ) {n : ℕ}
    {X : VFObject (L.S.base : Set M) (1 + n)} {x x' : Fin 1 → VF M}
    (hxx' : x 0 - x' 0 ∈ mmSet) (hco : FibresCo X x x') :
    FibresCo (L.restrictPhase h X) x x' := by
  refine ⟨fun p => ?_, fun p hp hp' => hco.2 p hp.1 hp'.1⟩
  rw [L.mem_restrictPhase, L.mem_restrictPhase, headPt_append, headPt_append]
  exact and_congr (hco.1 p) (L.phaseDisc_mem_iff h hxx')

private theorem restrictPhase_isCutoffB (h : ℕ) {n : ℕ}
    {X : VFObject (L.S.base : Set M) (1 + n)} {B : Box 1} {l' N : ℤ}
    (hB : B.hi 0 = 1) (hX : L.IsCutoffB X B l' N) :
    L.IsCutoffB (L.restrictPhase h X) (Box.const 1 (-(h : ℤ)) 1 (by omega)) l' N := by
  refine ⟨hX.1, fun p hp => ⟨fun i => ?_, (hX.2.1 p hp.1).2⟩, ?_⟩
  · exact Fin.fin_one_eq_zero i ▸ hp.2
  · intro x y s hy hy'
    have hshift : headPt (n := 1) x 0 - headPt (x + y) 0 ∈ mmSet := by
      apply L.mem_mmSet_of_vt_zpow_one
      simpa [headPt, Box.const] using L.vt_zpow_le_vfValue_neg (hy 0)
    have hstep := hX.2.2 x y s (fun i => by
      have hi : B.hi i = 1 := by rw [Fin.fin_one_eq_zero i, hB]
      rw [hi]
      exact hy i) hy'
    refine ⟨?_, fun hx hxy => hstep.2 hx.1 hxy.1⟩
    rw [L.mem_restrictPhase, L.mem_restrictPhase]
    exact and_congr hstep.1 (L.phaseDisc_mem_iff h hshift)

private theorem valueAt_restrictPhase (h : ℕ) {n : ℕ}
    (X : VFObject (L.S.base : Set M) (1 + n)) (x : Fin 1 → VF M) :
    Bounded.valueAt L.hc (ModelValueGroup M) (L.restrictPhase h X) x =
      if x ∈ Bounded.closedDiscSet (L.vt ^ (-(h : ℤ))) then
        Bounded.valueAt L.hc (ModelValueGroup M) X x else 0 :=
  valueAt_restrictTo L.hc (ModelValueGroup M) L.SetK.C.model00 L.SetK.C.uncountable
    L.SetK.C.saturated modelValued_compatible _ _ _ X x

/-- **Definition before Theorem 4.11, representative at a prescribed support bound.**
Assume (i) `Φ ∈ fn^b(Ω)` over `K` and (ii) `Φ` vanishes outside `t^{-h} 𝒪` for the given
nonnegative integer `h`, encoded by `h : ℕ`. The support ball is the closed disc of valuation
at least `v(t^{-h})` in the ambient valued field. Vanishing is tested there in `KRC^⋄` over
the base with the point adjoined.

There is a representative with equal fibres modulo `𝔐` in the sense of [F, Lemma 3.3]. Its
working box has lower bound `-h` and cutoff `H = 1` in the phase variable. Its coefficient
space `D_Φ = 𝔸^{h+1}_k` records the coefficients of degrees `-h` through `0`, the coordinates
of `t^{-h} 𝒪 / 𝔐` over `K`. -/
theorem existsNormalizedPhaseRep_prescribedH (h : ℕ) (Φ : FnOmega L.SetK)
    (hSupport : ∀ x : Fin 1 → VF M, x ∉ Bounded.closedDiscSet (L.vt ^ (-(h : ℤ))) →
      Setting.Fun.value L.SetK Φ.1 x = 0) :
    ∃ (R : Bounded.Rep (M := M) (L.S.base : Set M) 1) (l' N : ℤ),
      (Quotient.mk _ R : L.SetK.Fun 1) = Φ.1 ∧ L.CosetFibres R ∧
        L.WorksB R (Box.const 1 (-(h : ℤ)) 1 (by omega)) l' N := by
  obtain ⟨R, h₀, l', N, hR, hco, hW⟩ := L.existsNormalizedPhaseRep Φ
  let restrictTerm (X : Bounded.HomRep (M := M) (L.S.base : Set M) 1) :
      Bounded.HomRep (M := M) (L.S.base : Set M) 1 := ⟨X.1, L.restrictPhase h X.2⟩
  let T : Bounded.Rep (M := M) (L.S.base : Set M) 1 :=
    ⟨R.pos.map restrictTerm, R.neg.map restrictTerm⟩
  have preimage (Y : Bounded.HomRep (M := M) (L.S.base : Set M) 1)
      (hY : Y ∈ T.pos ++ T.neg) : ∃ X ∈ R.pos ++ R.neg, restrictTerm X = Y := by
    apply List.mem_map.mp
    rw [List.map_append]
    exact hY
  refine ⟨T, l', N, ?_, ?_, ?_⟩
  · apply Setting.Fun.ext
    intro x
    change T.value L.hc (ModelValueGroup M) x = Setting.Fun.value L.SetK Φ.1 x
    by_cases hx : x ∈ Bounded.closedDiscSet (L.vt ^ (-(h : ℤ)))
    · rw [← hR]
      change T.value L.hc (ModelValueGroup M) x = R.value L.hc (ModelValueGroup M) x
      simp only [Bounded.Rep.value, T, List.map_map, Function.comp_def, restrictTerm,
        L.valueAt_restrictPhase, ite_eq_left hx]
    · rw [hSupport x hx]
      simp only [Bounded.Rep.value, T, List.map_map, Function.comp_def, restrictTerm,
        L.valueAt_restrictPhase, ite_eq_right hx]
      simp
  · intro Y hY x x' hxx'
    obtain ⟨X, hX, rfl⟩ := preimage Y hY
    exact (L.restrictPhase_fibresCo h hxx' (fibresCo_of_extObj_eq (hco X hX x x' hxx'))).extObj_eq
  · intro Y hY
    obtain ⟨X, hX, rfl⟩ := preimage Y hY
    exact L.restrictPhase_isCutoffB h (B := Box.const 1 (-(h₀ : ℤ)) 1 (by omega)) rfl (hW X hX)

/-- **Definition before Theorem 4.11, evaluation at a prescribed support bound.**
Assume (i) `Φ ∈ fn^b(Ω)` over `K` vanishes outside `t^{-h} 𝒪` for the given `h ≥ 0`, and
(ii) `R` represents `Φ`, has equal fibres modulo `𝔐`, and works with lower bound `-h` and
cutoff `H = 1` in the phase variable and bounds `(l', N)` in the other variables. Here `h : ℕ`
encodes the nonnegative integer, and vanishing is evaluated in the ambient valued field.

Through the image of `Φ` in `KCC_K`, the value is

`μ^exp_K(Φ) = ∑ [Y, a_0 ∘ ρ]` if `I_{Φ/D_Φ} = ∑ [Y →ρ D_Φ]`,

with the relative class computed from `R`. The phase map extends this formula to formal
combinations with powers of `𝕃`. The equality holds for every such bound and representative. -/
theorem muExpK_eq_of_prescribedH (h : ℕ) (Φ : FnOmega L.SetK)
    (_hSupport : ∀ x : Fin 1 → VF M, x ∉ Bounded.closedDiscSet (L.vt ^ (-(h : ℤ))) →
      Setting.Fun.value L.SetK Φ.1 x = 0)
    (R : Bounded.Rep (M := M) (L.S.base : Set M) 1) (l' N : ℤ)
    (hR : (Quotient.mk _ R : L.SetK.Fun 1) = Φ.1) (hco : L.CosetFibres R)
    (hW : L.WorksB R (Box.const 1 (-(h : ℤ)) 1 (by omega)) l' N) :
    L.muExpK (Ideal.Quotient.mk _ Φ) = L.muExpOf R h l' N :=
  L.theorem_4_11.1 Φ R h l' N hR hco hW

end LaurentSetting

end SpecializingHK.PaperIII.Section4
