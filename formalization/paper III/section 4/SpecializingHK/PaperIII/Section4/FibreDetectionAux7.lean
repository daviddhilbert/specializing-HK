import SpecializingHK.PaperIII.Section4.FibreDetectionAux1
import SpecializingHK.PaperIII.Section4.FibreDetectionAux2
import SpecializingHK.PaperIII.Section4.FibreDetectionAux4
import Mathlib.Order.Disjointed
import Mathlib.FieldTheory.AlgebraicClosure

/-! # Finite covers and powers of the affine line -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open AlgebraicGeometry CategoryTheory Topology FirstOrder FirstOrder.Language FirstOrder.Ring
open scoped BigOperators

namespace SpecializingHK.PaperIII.Section4

variable {k : Type} [Field k] [CharZero k] {D : ConsSet k} {e : Bool}

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing
  ParamModels.baseConstantsStructure ParamModels.ringStructure
  ParamModels.acfModel ParamModels.fieldModel ParamModels.fieldStructure ParamModels.compatibleRing
  ParamModels.characteristicZero ParamModels.algebraicallyClosed ParamModels.algebra

/-- The formula describing the phase graph of a constructible presentation on tuples. -/
def ConsPres.phaseFormula (P : ConsPres D e) : FibreFormula k D.dim (Fin (P.N + 1)) :=
  FibreFormula.ofCons P.Z P.isConstructible P.phase

/-- At a tuple the phase formula describes the definable points of the scheme fibre. -/
theorem ConsPres.phaseFormula_matchesAt {M : Type} [Field M] [IsAlgClosed M] [CharZero M]
    [Algebra k M] [(Language.ring[[k]]).Structure M] [CompatibleRing M]
    [(Language.ring.lhomWithConstants k).IsExpansionOn M]
    (P : ConsPres D e) (a : Fin D.dim → M)
    (hc : ∀ c : k, algebraMap k M c = ((Language.ring.con c : (Language.ring[[k]]).Constants) : M)) :
    let := ConsPres.tupleResidueAlgebra (k := k) a
    FibreFormula.MatchesAt (P.fibrePoints a) P.phaseFormula a := by
  let := ConsPres.tupleResidueAlgebra (k := k) a
  change ∀ v z, _
  intro v z
  change P.phaseFormula.fibre a (Fin.snoc v z) ↔ v ∈ (P.fibrePoints a).carrier ∧
    z = (P.fibrePoints a).phase v
  rw [ConsPres.phaseFormula, FibreFormula.fibre_ofCons _ _ _ hc,
    ConsPres.fibrePoints_mem, ConsPres.fibrePoints_phase]

/-- There are finitely many formula witnesses whose validity regions cover all algebraic closure
points of the base. -/
theorem finite_presentation_witnesses (P Q : ℕ → ConsPres D e)
    (h : ∀ p : D.carrier, ∃ n, K0.fibre p (P n).cls = K0.fibre p (Q n).cls) :
    ∃ s : Finset (Σ n : ℕ, FibreWitness k D.dim (P n).N (Q n).N e),
      ∀ a : Fin D.dim → AlgebraicClosure k, tuplePoint (k := k) a ∈ D.carrier →
        ∃ i ∈ s, (i.2.valid (P i.1).phaseFormula (Q i.1).phaseFormula).Realize a := by
  let K := AlgebraicClosure k
  let T := ParamModels.theory k K
  let φ := constructibleFormula D.carrier D.isConstructible
  let I := Σ n : ℕ, FibreWitness k D.dim (P n).N (Q n).N e
  let ψ (i : I) := i.2.valid (P i.1).phaseFormula (Q i.1).phaseFormula
  have hcover (M : Theory.ModelType.{0, 0, 0} T) (a : Fin D.dim → M)
      (ha : φ.Realize a) : ∃ i, (ψ i).Realize a := by
    let : CompatibleRing M := ParamModels.compatibleRing k K M
    let : (Language.ring.lhomWithConstants k).IsExpansionOn M :=
      LHom.isExpansionOn_reduct (Language.ring.lhomWithConstants k) M
    have hc (c : k) : algebraMap k M c = ((Language.ring.con c : (Language.ring[[k]]).Constants) : M) :=
      ParamModels.coefficientHom_constant k K M c
    have ha' : tuplePoint (k := k) a ∈ D.carrier :=
      (constructibleFormula_realize D.carrier D.isConstructible a hc).mp ha
    obtain ⟨n, hn⟩ := h ⟨tuplePoint a, ha'⟩
    let := ConsPres.tupleResidueAlgebra (k := k) a
    have hrat (c : ResField D.dim (tuplePoint (k := k) a)) :
        ∃ p q : MvPolynomial (Fin D.dim) k, MvPolynomial.aeval a q ≠ 0 ∧
          algebraMap _ M c = MvPolynomial.aeval a p / MvPolynomial.aeval a q :=
      tupleResidueHom_exists_div a c
    obtain ⟨w, hw⟩ := FibreWitness.exists_of_cls_eq a hc hrat
      ((P n).phaseFormula_matchesAt a hc) ((Q n).phaseFormula_matchesAt a hc)
      ((P n).fibrePoints_cls_eq (Q n) a ha' hn)
    exact ⟨⟨n, w⟩, hw⟩
  obtain ⟨s, hs⟩ := DiamondIntegral.Section5.finite_formula_cover T φ ψ hcover
  refine ⟨s, fun a ha => ?_⟩
  exact hs (ParamModels.baseModel k K) a
    ((constructibleFormula_realize D.carrier D.isConstructible a (fun _ => rfl)).mpr ha)

private theorem disjoint_constructible_cover {ι : Type} [Fintype ι]
    (S : ι → Set (Aff k D.dim)) (hS : ∀ i, IsConstructible (S i))
    (hcover : D.carrier = ⋃ i, S i) :
    ∃ U : ι → Set (Aff k D.dim), (∀ i, IsConstructible (U i)) ∧ (∀ i, U i ⊆ S i) ∧
      (∀ p, p ∈ D.carrier ↔ ∃! i, p ∈ U i) := by
  classical
  let E := Fintype.equivFin ι
  let W (i : Fin (Fintype.card ι)) := S (E.symm i)
  let U (i : ι) := disjointed W (E i)
  have hU (i : ι) : U i ⊆ S i := by
    simpa [U, W] using disjointed_le W (E i)
  have hUc (i : ι) : IsConstructible (U i) := by
    change IsConstructible (disjointed W (E i))
    rw [disjointed_apply, Finset.sup_set_eq_biUnion]
    exact (hS _).sdiff (IsConstructible.biUnion (Finset.finite_toSet _) fun _ _ => hS _)
  have hUcov : (⋃ i, U i) = D.carrier := by
    rw [hcover]
    have hs (f : ι → Set (Aff k D.dim)) : Finset.univ.sup f = ⋃ i, f i := by
      rw [Finset.sup_set_eq_biUnion]
      simp
    rw [← hs U, ← hs S]
    have hW (f : Fin (Fintype.card ι) → Set (Aff k D.dim)) :
        Finset.univ.sup (f ∘ E) = Finset.univ.sup f := by
      rw [← Finset.sup_image, Finset.image_univ_equiv]
    change Finset.univ.sup (disjointed W ∘ E) = Finset.univ.sup S
    rw [hW, Fintype.sup_disjointed, ← hW]
    simp [W, Function.comp_def]
  refine ⟨U, hUc, hU, ?_⟩
  intro p
  rw [← hUcov, Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, hi, ?_⟩
    intro j hj
    by_contra hji
    exact Set.disjoint_left.mp (disjoint_disjointed W (E.injective.ne hji)) hj hi
  · rintro ⟨i, hi, _⟩
    exact ⟨i, hi⟩

/-- A uniform power of the affine line kills a class that vanishes up to such a power
on each member of a finite constructible cover. -/
theorem K0.exists_pow_mul_eq_zero_of_cover (x : K0 D e) {ι : Type} [Fintype ι]
    (S : ι → Set (Aff k D.dim)) (hS : ∀ i, IsConstructible (S i))
    (hcover : D.carrier = ⋃ i, S i) (n : ι → ℕ)
    (hkill : ∀ i (U : Set (Aff k D.dim)) (hU : IsConstructible U) (hUS : U ⊆ S i)
        (hUD : U ⊆ D.carrier), K0.indicator (e := e) D U hU hUD * (K0.L D e ^ n i * x) = 0) :
    ∃ m, K0.L D e ^ m * x = 0 := by
  classical
  obtain ⟨U, hUc, hUS, hU⟩ := disjoint_constructible_cover S hS hcover
  have hUD i : U i ⊆ D.carrier := by
    intro p hp
    rw [hcover]
    exact Set.mem_iUnion.mpr ⟨i, hUS i hp⟩
  let m := Finset.univ.sup n
  refine ⟨m, ?_⟩
  have hlarge i : n i ≤ m := Finset.le_sup (Finset.mem_univ i)
  let c i := K0.indicator (e := e) D (U i) (hUc i) (hUD i)
  have hc : ∑ i, c i = 1 := K0.sum_indicator D U hUc hUD hU
  have hz i : c i * (K0.L D e ^ m * x) = 0 := by
    have hsmall := hkill i (U i) (hUc i) (hUS i) (hUD i)
    calc
      c i * (K0.L D e ^ m * x) =
          K0.L D e ^ (m - n i) * (c i * (K0.L D e ^ n i * x)) := by
        nth_rw 1 [← Nat.sub_add_cancel (hlarge i)]
        rw [pow_add]
        ac_rfl
      _ = 0 := by rw [hsmall, mul_zero]
  rw [← one_mul (K0.L D e ^ m * x), ← hc, Finset.sum_mul]
  exact Finset.sum_eq_zero fun i _ => hz i

end SpecializingHK.PaperIII.Section4
