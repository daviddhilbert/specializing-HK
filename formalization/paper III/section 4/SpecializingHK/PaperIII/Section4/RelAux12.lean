import SpecializingHK.PaperIII.Section4.RelAux2
import FourierSection2.BoundedNotationFacts

/-! # Cutoffs for transported representatives -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open FourierSection2

namespace SpecializingHK.PaperIII.Section4.LaurentSetting

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)

/-- The bound by an integer power of the uniformizer has equivalent forms in the two valuation conventions. -/
theorem vt_zpow_le_vfValue_iff_ambientValuation (d : ℤ) (x : VF M) :
    (L.vt ^ d).val ≤ vfValue x ↔
      PaperI.Section3.ambientValuation x ≤ PaperI.Section3.ambientValuation L.t ^ d := by
  let a : LaurentSeries k := HahnSeries.single d 1
  have ha : a ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have hd : a.order = d := HahnSeries.order_single one_ne_zero
  rw [← hd, ← L.vfValue_iota_eq a ha, vfValue_le_iff_ambientValuation_le, L.val_ι a ha]
  rfl

private theorem isCutoffB_transport {m n : ℕ} {B B' : Box m} {l N : ℤ}
    (τ : Bounded.Transport (M := M) (L.S.base : Set M) m)
    (X : VFObject (M := M) (L.S.base : Set M) (m + n))
    (h : L.IsCutoffB X B l N)
    (hlo : ∀ p ∈ X.carrier.carrier, ∀ y : Fin m → VF M,
      τ.pt y = (fun i => p.1 (Fin.castAdd n i)) →
      ∀ i, (L.vt ^ B'.lo i).val ≤ vfValue (y i))
    (hhi : ∀ x y : Fin m → VF M,
      (∀ i, (L.vt ^ B'.hi i).val ≤ vfValue (y i)) →
      ∀ i, (L.vt ^ B.hi i).val ≤ vfValue (τ.pt (x + y) i - τ.pt x i)) :
    L.IsCutoffB (τ.push n X) B' l N := by
  let Y := τ.push n X
  have e : Y.labels = X.labels := by
    have hlabels := congrArg VFObject.labels (τ.fibre n X 0)
    exact hlabels
  let labels (s : Fin Y.labels → RVInfinity M) : Fin X.labels → RVInfinity M :=
    s ∘ Fin.cast e.symm
  have hmem (a : Fin m → VF M) (z : Fin n → VF M) (s : Fin Y.labels → RVInfinity M) :
      (Fin.append a z, s) ∈ Y.carrier.carrier ↔
        (Fin.append (τ.pt a) z, labels s) ∈ X.carrier.carrier :=
    τ.mem_push_iff X a z s
  have hform (a : Fin m → VF M) (z : Fin n → VF M) (s : Fin Y.labels → RVInfinity M)
      (ha : (Fin.append a z, s) ∈ Y.carrier.carrier)
      (ha' : (Fin.append (τ.pt a) z, labels s) ∈ X.carrier.carrier) :
      gammaMapValue Y.form ⟨_, ha⟩ = gammaMapValue X.form ⟨_, ha'⟩ :=
    τ.form_push X a z s ha ha'
  refine ⟨h.1, ?_, ?_⟩
  · rintro ⟨u, s⟩ hp
    obtain ⟨a, z, rfl⟩ := FourierSection3.Bdd.exists_append u
    have hp' := (hmem a z s).mp hp
    exact ⟨fun i => by simpa using hlo _ hp' a (by simp only [Fin.append_left]) i,
      fun i => by simpa using (h.2.1 _ hp').2 i⟩
  · intro u v s hu hv
    obtain ⟨a, z, rfl⟩ := FourierSection3.Bdd.exists_append u
    obtain ⟨b, w, rfl⟩ := FourierSection3.Bdd.exists_append v
    have hab : ∀ i, (L.vt ^ B.hi i).val ≤ vfValue (τ.pt (a + b) i - τ.pt a i) :=
      hhi a b (fun i => by simpa using hu i)
    have hadd (a₀ a₁ : Fin m → VF M) (z₀ z₁ : Fin n → VF M) :
        Fin.append a₀ z₀ + Fin.append a₁ z₁ = Fin.append (a₀ + a₁) (z₀ + z₁) := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
    have hcut := h.2.2 (Fin.append (τ.pt a) z) (Fin.append (τ.pt (a + b) - τ.pt a) w)
      (labels s) (fun i => by simpa using hab i) (fun i => by simpa using hv i)
    rw [hadd, add_sub_cancel] at hcut
    rw [hadd]
    refine ⟨(hmem a z s).trans (hcut.1.trans (hmem (a + b) (z + w) s).symm), ?_⟩
    intro ha ha'
    have hx := (hmem a z s).mp ha
    have hx' := (hmem (a + b) (z + w) s).mp ha'
    exact (hform a z s ha hx).trans ((hcut.2 hx hx').trans (hform (a + b) (z + w) s ha' hx').symm)

/-- A transport preserves working boxes when its inverse image has the new lower bounds and the point map sends allowed shifts to allowed shifts. -/
theorem worksB_transport {m : ℕ} {R : Bounded.Rep (M := M) (L.S.base : Set M) m}
    {B B' : Box m} {l N : ℤ} (τ : Bounded.Transport (M := M) (L.S.base : Set M) m)
    (h : L.WorksB R B l N)
    (hlo : ∀ X ∈ R.pos ++ R.neg, ∀ p ∈ X.2.carrier.carrier, ∀ y : Fin m → VF M,
      τ.pt y = (fun i => p.1 (Fin.castAdd X.1 i)) →
      ∀ i, (L.vt ^ B'.lo i).val ≤ vfValue (y i))
    (hhi : ∀ x y : Fin m → VF M,
      (∀ i, (L.vt ^ B'.hi i).val ≤ vfValue (y i)) →
      ∀ i, (L.vt ^ B.hi i).val ≤ vfValue (τ.pt (x + y) i - τ.pt x i)) :
    L.WorksB (R.push τ) B' l N := by
  intro X hX
  change X ∈ R.pos.map (Bounded.HomRep.push τ) ++ R.neg.map (Bounded.HomRep.push τ) at hX
  rw [← List.map_append] at hX
  obtain ⟨W, hW, rfl⟩ := List.mem_map.mp hX
  exact L.isCutoffB_transport τ W.2 (h W hW) (hlo W hW) hhi

end SpecializingHK.PaperIII.Section4.LaurentSetting
