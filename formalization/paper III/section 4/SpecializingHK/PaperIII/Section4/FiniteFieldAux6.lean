import SpecializingHK.PaperIII.Section4.FiniteFieldAux1
import SpecializingHK.PaperIII.Section4.FiniteFieldAux4

/-! Simultaneous specialization of finitely many constructible class equalities. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open AlgebraicGeometry FirstOrder FirstOrder.Language FirstOrder.Ring

namespace SpecializingHK.PaperIII.Section4

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing ParamModels.baseConstantsStructure

namespace FormulaPresentation

variable {k : Type} [Field k] [CharZero k] {d : ℕ} {ι : Type} [Finite ι]

/-- Interpret the constants in the coefficient ring by specialization and all other names by zero. -/
def specializedConstants {A : Subring k} {F : Type} [Field F] (φ : A →+* F) (a : k) : F := by
  classical
  exact if ha : a ∈ A then φ ⟨a, ha⟩ else 0

/-- Specialization evaluates a named coefficient in the coefficient ring by the ring map. -/
@[simp] theorem specializedConstants_apply {A : Subring k} {F : Type} [Field F]
    (φ : A →+* F) (a : A) : specializedConstants φ a = φ a := by
  simp [specializedConstants, a.property]

/-- Finitely many equalities of constructible classes specialize simultaneously to equalities
of exponential sums, after adjoining coefficients and excluding one nonzero element. -/
theorem specialize_presentation_sums (R : Subring k)
    (L U : ι → List (FormulaPresentation (ConsSet.univ k d)))
    (h : ∀ i, ((L i).map fun P => P.pres.cls).sum = ((U i).map fun P => P.pres.cls).sum)
    (hmatch : ∀ (M : Type) [Field M] [IsAlgClosed M] [CharZero M] [Algebra k M]
      [(Language.ring[[k]]).Structure M] [CompatibleRing M]
      [(Language.ring.lhomWithConstants k).IsExpansionOn M]
      (_ : ∀ c : k, algebraMap k M c = ((Language.ring.con c : (Language.ring[[k]]).Constants) : M))
      (a : Fin d → M) (P : FormulaPresentation (ConsSet.univ k d)),
      (∃ i, P ∈ L i ∨ P ∈ U i) →
        let := ConsPres.tupleResidueAlgebra (D := ConsSet.univ k d) a
        FibreFormula.MatchesAt (P.pres.fibrePoints a) P.formula a) :
    ∃ (s : Finset k) (f : Subring.closure ((R : Set k) ∪ (s : Set k))), f ≠ 0 ∧
      ∀ (F : Type) [Field F] [Fintype F]
        (φ : Subring.closure ((R : Set k) ∪ (s : Set k)) →+* F), φ f ≠ 0 →
        ∀ χ : AddChar F ℂ, χ ≠ 1 → ∀ (a : Fin d → F) (i : ι),
          let M := AlgebraicClosure F
          let c := algebraMap F M ∘ specializedConstants φ
          letI := namedRingStructure c
          ((L i).map fun P => P.formula.finiteSum (M := M) a χ).sum =
            ((U i).map fun P => P.formula.finiteSum (M := M) a χ).sum := by
  classical
  let K := AlgebraicClosure k
  choose ws hws using fun i => finite_sum_witnesses (L i) (U i) (h i)
    (fun M _ _ _ _ _ _ _ hc a P hP => hmatch M hc a P ⟨i, hP⟩)
  let oneFormula (i : ι) : (Language.ring[[k]]).Formula (Fin d) :=
    let l := (sumFormula (L i)).2
    let u := (sumFormula (U i)).2
    l.wellFormed true ⊓ (u.wellFormed true ⊓
      Formula.iSup (fun w : ws i => w.val.valid l u))
  let θ := Formula.iInf oneFormula
  have hθ (a : Fin d → K) : realizeNamed (algebraMap k K) θ a := by
    change θ.Realize a
    simp only [θ, oneFormula, Formula.realize_iInf, Formula.realize_inf, Formula.realize_iSup,
      FibreFormula.realize_wellFormed]
    intro i
    have wellFormed (P : FormulaPresentation (ConsSet.univ k d)) (hP : P ∈ L i ∨ P ∈ U i) :
        P.formula.WellFormedAt true a := by
      let := ConsPres.tupleResidueAlgebra (D := ConsSet.univ k d) a
      have hm := hmatch K (fun _ => rfl) a P ⟨i, hP⟩
      constructor
      · intro v z z' hz hz'
        exact ((hm v z).mp hz).2.trans ((hm v z').mp hz').2.symm
      · intro hf
        cases hf
    obtain ⟨w, hw, hval⟩ := hws i a (Set.mem_univ _)
    exact ⟨sumFormula_wellFormed _ a (fun P hP => wellFormed P (Or.inl hP)),
      sumFormula_wellFormed _ a (fun P hP => wellFormed P (Or.inr hP)), ⟨⟨w, hw⟩, hval⟩⟩
  obtain ⟨s, _, f, hf, hθ'⟩ := specialize_namedFormula R ∅ θ hθ
  refine ⟨s, f, hf, fun F _ _ φ hfφ χ hχ a i => ?_⟩
  let M := AlgebraicClosure F
  let j := algebraMap F M
  let c := j ∘ specializedConstants φ
  letI := namedRingStructure c
  letI : (Language.ring.lhomWithConstants k).IsExpansionOn M := inferInstance
  have hθ'' : θ.Realize (j ∘ a) :=
    hθ' M (j.comp φ) (fun h => hfφ (j.injective (h.trans (map_zero j).symm)))
      c (fun t => congrArg j (specializedConstants_apply φ t)) _
  have hi := Formula.realize_iInf.mp hθ'' i
  simp only [oneFormula, Formula.realize_inf, Formula.realize_iSup,
    FibreFormula.realize_wellFormed] at hi
  obtain ⟨hL, hU, ⟨w, hw⟩⟩ := hi
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic F M
  have hσ (x : F) : σ (j x) = j x := σ.commutes x
  have hfix (x : M) (hx : σ x = x) : x ∈ Set.range j :=
    mem_range_of_frobenius_eq x (by
      simpa only [σ, FiniteField.frobeniusAlgEquivOfAlgebraic_apply,
        FiniteField.coe_frobeniusAlgHom] using hx)
  have hG v (hv : w.val.bijection.fibre (j ∘ a) v) :
      w.val.bijection.fibre (j ∘ a) (σ ∘ v) := by
    have hh := (namedFormula_realize_ringEquiv σ.toRingEquiv c
      (fun x => hσ (specializedConstants φ x)) w.val.bijection (Sum.elim (j ∘ a) v)).mpr hv
    have he : σ ∘ Sum.elim (j ∘ a) v = Sum.elim (j ∘ a) (σ ∘ v) := by
      funext x
      rcases x with x | x
      · exact hσ (a x)
      · rfl
    change w.val.bijection.Realize (Sum.elim (j ∘ a) (σ ∘ v))
    rw [← he]
    exact hh
  have heq := FibreFormula.finiteSum_eq_of_valid a (sumFormula (L i)).2 (sumFormula (U i)).2
    w.val σ hσ hfix hG hL hU hw χ hχ
  exact (finiteSum_sumFormula (M := M) (L i) a χ).symm.trans
    (heq.trans (finiteSum_sumFormula (M := M) (U i) a χ))

end FormulaPresentation

end SpecializingHK.PaperIII.Section4
