import SpecializingHK.PaperIII.Section4.FibreDetectionAux3
import SpecializingHK.PaperIII.Section4.FibreDetectionAux5
import SpecializingHK.PaperIII.Section4.FibreDetectionAux6
import SpecializingHK.PaperIII.Section4.FibreDetectionAux7
import SpecializingHK.PaperIII.Section4.FibreDetectionAux9
import SpecializingHK.PaperIII.Section4.KRings

/-! # Applying the finite family of cancellation witnesses -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open AlgebraicGeometry CategoryTheory Topology FirstOrder FirstOrder.Language
open scoped BigOperators

namespace SpecializingHK.PaperIII.Section4

variable {k : Type} [Field k] [CharZero k] {D : ConsSet k} {e : Bool}
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] [Algebra k K]

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing ParamModels.baseConstantsStructure

private theorem presentation_cls_congr (P Q : ConsPres D e) (hn : P.N = Q.N)
    (hZ : HEq P.Z Q.Z) (hφ : HEq P.phase Q.phase) : P.cls = Q.cls := by
  cases P
  cases Q
  cases hn
  have hZ' := eq_of_heq hZ
  have hφ' := eq_of_heq hφ
  cases hZ'
  cases hφ'
  rfl

omit [CharZero k] [IsAlgClosed K] [CharZero K] in
private theorem phaseFormula_wellFormed (P : ConsPres D e) (a : Fin D.dim → K) :
    P.phaseFormula.WellFormedAt e a := by
  constructor
  · intro v z₁ z₂ hz₁ hz₂
    rw [ConsPres.phaseFormula, FibreFormula.fibre_ofCons _ _ _ (fun _ => rfl)] at hz₁ hz₂
    exact hz₁.2.trans hz₂.2.symm
  · intro he v z hz
    rw [ConsPres.phaseFormula, FibreFormula.fibre_ofCons _ _ _ (fun _ => rfl),
      P.phase_zero he, map_zero] at hz
    exact hz.2

private theorem phaseFormula_class (P : ConsPres D e)
    (S : Set (Aff k D.dim)) (hS : IsConstructible S) (hSD : S ⊆ D.carrier) :
    defClass (P.phaseFormula.toDefOver S hS hSD
      (fun (a : Fin D.dim → K) _ => phaseFormula_wellFormed P a)) = (P.cut S hS).cls := by
  let A := P.phaseFormula.toDefOver S hS hSD
    (fun (a : Fin D.dim → K) _ => phaseFormula_wellFormed P a)
  let B := (P.cut S hS).defPoints (K := K)
  have hZ : A.graphCarrier = B.graphCarrier := by
    apply constructible_eq_of_tuplePoints (𝕂 := K) _ _ A.graphCarrier_spec.1 B.graphCarrier_spec.1
    intro v
    change Fin (D.dim + P.N + 1) → K at v
    let a : Fin D.dim → K := v ∘ Fin.castAdd (P.N + 1)
    let y : Fin (P.N + 1) → K := v ∘ Fin.natAdd D.dim
    have he : v = Fin.append a (Fin.snoc (Fin.init y) (y (Fin.last P.N))) := by
      rw [Fin.snoc_init_self]
      exact (Fin.append_castAdd_natAdd (m := D.dim) (n := P.N + 1) (f := v)).symm
    rw [he]
    change tuplePoint (Fin.append a (Fin.snoc (Fin.init y) (y (Fin.last P.N)))) ∈ A.graphCarrier ↔
      tuplePoint (Fin.append a (Fin.snoc (Fin.init y) (y (Fin.last P.N)))) ∈ B.graphCarrier
    rw [FibreFormula.toDefOver_graphCarrier, ConsPres.phaseFormula,
      FibreFormula.fibre_ofCons _ _ _ (fun _ => rfl), Fin.append_snoc, B.graphCarrier_spec.2]
    simp only [Fin.init_snoc]
    change _ ↔ tuplePoint (k := k) (Fin.append a (Fin.init y)) ∈ (P.cut S hS).Z ∧
      Fin.snoc (α := fun _ => K) (n := D.dim + P.N)
        (Fin.append a (Fin.init y)) (y (Fin.last P.N)) (Fin.last (D.dim + P.N)) =
        MvPolynomial.aeval (Fin.append a (Fin.init y)) P.phase
    simp only [Fin.snoc_last, ConsPres.cut, Set.mem_inter_iff, Set.mem_preimage, affProj_tuplePoint,
      Fin.append_left]
    tauto
  rw [← (P.cut S hS).defClass_defPoints (K := K)]
  change defClass A = defClass B
  rw [← A.graphPresentation_cls, ← B.graphPresentation_cls]
  exact presentation_cls_congr _ _ rfl (heq_of_eq hZ) (by rfl)

private theorem toDefOver_add_class {n d : ℕ}
    (φ : FibreFormula k D.dim (Fin (n + 1))) (ψ : FibreFormula k D.dim (Fin (d + 1)))
    (S : Set (Aff k D.dim)) (hS : IsConstructible S) (hSD : S ⊆ D.carrier)
    (hφ : ∀ a : Fin D.dim → K, tuplePoint a ∈ S → φ.WellFormedAt e a)
    (hψ : ∀ a : Fin D.dim → K, tuplePoint a ∈ S → ψ.WellFormedAt e a)
    (hadd : ∀ a : Fin D.dim → K, tuplePoint a ∈ S → (φ.add ψ).WellFormedAt e a) :
    defClass ((φ.add ψ).toDefOver S hS hSD hadd) =
      defClass (φ.toDefOver S hS hSD hφ) + defClass (ψ.toDefOver S hS hSD hψ) := by
  apply DefOver.defClass_eq_add_of_paddedGraph _ _ _ rfl
  intro a v z
  rw [FibreFormula.toDefOver_graphCarrier, FibreFormula.fibre_add]
  simp only [FibreFormula.toDefOver_graphCarrier, Fin.cast_refl, Function.comp_id]
  constructor
  · rintro ⟨ha, ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩⟩
    · exact Or.inl ⟨x, ⟨ha, hx⟩, rfl⟩
    · exact Or.inr ⟨y, ⟨ha, hy⟩, rfl⟩
  · rintro (⟨x, ⟨ha, hx⟩, rfl⟩ | ⟨y, ⟨ha, hy⟩, rfl⟩)
    · exact ⟨ha, Or.inl ⟨x, hx, rfl⟩⟩
    · exact ⟨ha, Or.inr ⟨y, hy, rfl⟩⟩

set_option maxHeartbeats 1400000 in
/-- A cancellation witness valid over a constructible piece equates the presentation
classes cut down to that piece. -/
theorem FibreWitness.cls_cut_eq (P Q : ConsPres D e) (w : FibreWitness k D.dim P.N Q.N e)
    (S : Set (Aff k D.dim)) (hS : IsConstructible S) (hSD : S ⊆ D.carrier)
    (hw : ∀ a : Fin D.dim → K, tuplePoint a ∈ S →
      (w.valid P.phaseFormula Q.phaseFormula).Realize a) :
    (P.cut S hS).cls = (Q.cut S hS).cls := by
  let φ := P.phaseFormula
  let ψ := Q.phaseFormula
  let hφ (a : Fin D.dim → K) (_ : tuplePoint (k := k) a ∈ S) := phaseFormula_wellFormed P a
  let hψ (a : Fin D.dim → K) (_ : tuplePoint (k := k) a ∈ S) := phaseFormula_wellFormed Q a
  have hv (a : Fin D.dim → K) (ha : tuplePoint (k := k) a ∈ S) :=
    (w.realize_valid φ ψ a).mp (hw a ha)
  have hc (a : Fin D.dim → K) (ha : tuplePoint (k := k) a ∈ S) := (hv a ha).1
  rw [← phaseFormula_class (K := K) P S hS hSD, ← phaseFormula_class (K := K) Q S hS hSD]
  cases e with
  | false =>
    have hL (a : Fin D.dim → K) (ha : tuplePoint (k := k) a ∈ S) :=
      (hφ a ha).add (hc a ha)
    have hR (a : Fin D.dim → K) (ha : tuplePoint (k := k) a ∈ S) :=
      (hψ a ha).add (hc a ha)
    have h := defClass_iso (FibreFormula.toDefOver_iso (φ.add w.common) (ψ.add w.common)
      w.bijection S hS hSD hL hR (fun a ha => (hv a ha).2.2.2))
    rw [toDefOver_add_class φ w.common S hS hSD hφ hc,
      toDefOver_add_class ψ w.common S hS hSD hψ hc] at h
    exact add_right_cancel h
  | true =>
    have hn (a : Fin D.dim → K) (ha : tuplePoint (k := k) a ∈ S) := (hv a ha).2.1
    have hp (a : Fin D.dim → K) (ha : tuplePoint (k := k) a ∈ S) := (hv a ha).2.2.1
    have hnl (a : Fin D.dim → K) (ha : tuplePoint (k := k) a ∈ S) := (hn a ha).timesLine
    have hpl (a : Fin D.dim → K) (ha : tuplePoint (k := k) a ∈ S) := (hp a ha).timesLine
    have hn' (a : Fin D.dim → K) (ha : tuplePoint (k := k) a ∈ S) :=
      (hnl a ha).add (hc a ha)
    have hp' (a : Fin D.dim → K) (ha : tuplePoint (k := k) a ∈ S) :=
      (hpl a ha).add (hc a ha)
    have hL (a : Fin D.dim → K) (ha : tuplePoint (k := k) a ∈ S) :=
      (hφ a ha).add (hn' a ha)
    have hR (a : Fin D.dim → K) (ha : tuplePoint (k := k) a ∈ S) :=
      (hψ a ha).add (hp' a ha)
    have h := defClass_iso (FibreFormula.toDefOver_iso
      (φ.add (w.negative.timesLine.add w.common)) (ψ.add (w.positive.timesLine.add w.common))
      w.bijection S hS hSD hL hR (fun a ha => (hv a ha).2.2.2))
    rw [toDefOver_add_class φ _ S hS hSD hφ hn', toDefOver_add_class ψ _ S hS hSD hψ hp',
      toDefOver_add_class w.negative.timesLine w.common S hS hSD hnl hc,
      toDefOver_add_class w.positive.timesLine w.common S hS hSD hpl hc,
      FibreFormula.defClass_toDefOver_timesLine w.negative S hS hSD hn,
      FibreFormula.defClass_toDefOver_timesLine w.positive S hS hSD hp, zero_add] at h
    exact add_right_cancel h

/-- A class whose fibres are killed by powers of the affine line is killed by one power over
the whole constructible base. -/
theorem fibreDetection0_of_compactness (D : ConsSet k) (e : Bool) : FibreDetection0 D e := by
  classical
  intro x hx
  choose P Q hPQ using fun n : ℕ => K0.exists_cons_sub (K0.L D e ^ n * x)
  have hf (p : D.carrier) : ∃ n, K0.fibre p (P n).cls = K0.fibre p (Q n).cls := by
    obtain ⟨n, hn⟩ := hx p
    refine ⟨n, sub_eq_zero.mp ?_⟩
    rw [← map_sub, ← hPQ n, map_mul, map_pow, K0.fibre_L, hn]
  obtain ⟨s, hs⟩ := finite_presentation_witnesses P Q hf
  let K := AlgebraicClosure k
  let V (i : s) := i.val.2.valid (P i.val.1).phaseFormula (Q i.val.1).phaseFormula
  have hregion (i : s) := kdef_constructible (k := k) (𝕂 := K)
    {a | (V i).Realize a} (named_formula_kdef (V i))
  choose W hW hWspec using hregion
  let S (i : s) := D.carrier ∩ W i
  have hS (i : s) : IsConstructible (S i) := D.isConstructible.inter (hW i)
  have hcover : D.carrier = ⋃ i, S i := by
    apply constructible_eq_of_tuplePoints (𝕂 := K) _ _ D.isConstructible (IsConstructible.iUnion hS)
    intro a
    constructor
    · intro ha
      obtain ⟨i, hi, hv⟩ := hs a ha
      exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, ha, (hWspec ⟨i, hi⟩ a).mp hv⟩
    · intro ha
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
      exact hi.1
  apply K0.exists_pow_mul_eq_zero_of_cover x S hS hcover (fun i => i.val.1)
  intro i U hU hUS hUD
  have hw (a : Fin D.dim → K) (ha : tuplePoint (k := k) a ∈ U) : (V i).Realize a :=
    (hWspec i a).mpr (hUS ha).2
  have heq := i.val.2.cls_cut_eq (P i.val.1) (Q i.val.1) U hU hUD hw
  rw [ConsPres.cls_cut _ _ _ hUD, ConsPres.cls_cut _ _ _ hUD] at heq
  rw [hPQ, mul_sub, heq, sub_self]

end SpecializingHK.PaperIII.Section4
