import SpecializingHK.PaperIII.Section4.FiniteFieldAux2
import Mathlib.AlgebraicGeometry.ResidueField

/-! Uniform cancellation witnesses for sums of constructible presentations. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open AlgebraicGeometry FirstOrder FirstOrder.Language FirstOrder.Ring

namespace SpecializingHK.PaperIII.Section4

namespace FibreFormula

variable {k M F : Type} {m : ℕ} {e : Bool} [Field F] [Field M] [Algebra F M]
  [(Language.ring[[k]]).Structure M] [CompatibleRing M]
  [(Language.ring.lhomWithConstants k).IsExpansionOn M]

private theorem matchesAt_add {A B : DefObj F M e} {φ : FibreFormula k m (Fin (A.n + 1))}
    {ψ : FibreFormula k m (Fin (B.n + 1))} {a : Fin m → M}
    (hA : MatchesAt A φ a) (hB : MatchesAt B ψ a) :
    MatchesAt (A.add B) (φ.add ψ) a := by
  classical
  let rA : Fin A.n → Fin (max A.n B.n + 1) := fun i => (Fin.castLE (le_max_left _ _) i).castSucc
  let rB : Fin B.n → Fin (max A.n B.n + 1) := fun i => (Fin.castLE (le_max_right _ _) i).castSucc
  change ∀ (v : Fin (max A.n B.n + 1) → M) (z : M),
    (φ.add ψ).fibre a (Fin.snoc v z) ↔
      (v ∈ pad 0 '' A.carrier ∨ v ∈ pad 1 '' B.carrier) ∧
      z = if v (Fin.last (max A.n B.n)) = 0 then A.phase (v ∘ rA) else B.phase (v ∘ rB)
  intro v z
  rw [fibre_add]
  unfold MatchesAt at hA hB
  simp only [hA, hB]
  have hpA (x : Fin A.n → M) : pad (d := max A.n B.n) 0 x (Fin.last _) = 0 :=
    Fin.snoc_last _ _
  have hpB (y : Fin B.n → M) : pad (d := max A.n B.n) 1 y (Fin.last _) ≠ 0 := by
    simp [pad]
  have hrA (x : Fin A.n → M) : pad 0 x ∘ rA = x := pad_read _ _ _
  have hrB (y : Fin B.n → M) : pad 1 y ∘ rB = y := pad_read _ _ _
  constructor
  · rintro (⟨x, ⟨hx, rfl⟩, rfl⟩ | ⟨y, ⟨hy, rfl⟩, rfl⟩)
    · exact ⟨Or.inl ⟨x, hx, rfl⟩, by rw [ite_eq_left (hpA x), hrA]⟩
    · exact ⟨Or.inr ⟨y, hy, rfl⟩, by rw [ite_eq_right (hpB y), hrB]⟩
  · rintro ⟨(⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩), hz⟩
    · rw [ite_eq_left (hpA x), hrA] at hz
      exact Or.inl ⟨x, ⟨hx, hz⟩, rfl⟩
    · rw [ite_eq_right (hpB y), hrB] at hz
      exact Or.inr ⟨y, ⟨hy, hz⟩, rfl⟩

end FibreFormula

variable {k : Type} [Field k] [CharZero k] {D : ConsSet k}

/-- A constructible presentation with a formula for the phase graph of its fibres. -/
structure FormulaPresentation (D : ConsSet k) where
  /-- The constructible presentation. -/
  pres : ConsPres D true
  /-- The formula with free variables for the base, the fibre, and the phase. -/
  formula : FibreFormula k D.dim (Fin (pres.N + 1))

namespace FormulaPresentation

/-- The formula for the tagged disjoint union of a list of presentations. -/
def sumFormula : List (FormulaPresentation D) →
    Σ n : ℕ, FibreFormula k D.dim (Fin (n + 1))
  | [] => ⟨0, ⊥⟩
  | P :: Ps =>
    let rest := sumFormula Ps
    ⟨max P.pres.N rest.1 + 1, P.formula.add rest.2⟩


section FiniteSum

variable {M F : Type} [Field F] [Fintype F] [Field M] [Algebra F M]
  [(Language.ring[[k]]).Structure M] [CompatibleRing M]
  [(Language.ring.lhomWithConstants k).IsExpansionOn M]

/-- A tagged union of well-formed phase graphs is well formed. -/
theorem sumFormula_wellFormed (Ps : List (FormulaPresentation D)) (a : Fin D.dim → M)
    (h : ∀ P ∈ Ps, P.formula.WellFormedAt true a) :
    (sumFormula Ps).2.WellFormedAt true a := by
  induction Ps with
  | nil => constructor <;> simp [sumFormula, FibreFormula.fibre]
  | cons P Ps ih =>
    exact (h P List.mem_cons_self).add (ih fun Q hQ => h Q (List.mem_cons_of_mem _ hQ))

/-- The sum on a tagged union is the sum of the exponential sums of its constituents. -/
theorem finiteSum_sumFormula (Ps : List (FormulaPresentation D)) (a : Fin D.dim → F)
    (χ : AddChar F ℂ) :
    (sumFormula Ps).2.finiteSum (M := M) a χ =
      (Ps.map fun P => P.formula.finiteSum (M := M) a χ).sum := by
  classical
  induction Ps with
  | nil =>
    simp only [sumFormula, FibreFormula.finiteSum, List.map_nil, List.sum_nil]
    apply Finset.sum_eq_zero
    intro p _
    apply ite_eq_right
    change ¬ (⊥ : FibreFormula k D.dim (Fin (0 + 1))).fibre
      (algebraMap F M ∘ a) (Fin.snoc (algebraMap F M ∘ p.1) (algebraMap F M p.2))
    simp [FibreFormula.fibre]
  | cons P Ps ih =>
    rw [sumFormula, FibreFormula.finiteSum_add, ih]
    rfl

end FiniteSum

variable {M : Type} [Field M] [IsAlgClosed M] [CharZero M] [Algebra k M]
  [(Language.ring[[k]]).Structure M] [CompatibleRing M]
  [(Language.ring.lhomWithConstants k).IsExpansionOn M]

private def sumObj (a : Fin D.dim → M) : List (FormulaPresentation D) →
    @DefObj (ResField D.dim (tuplePoint (k := k) a)) M _ _
      (ConsPres.tupleResidueAlgebra a) true
  | [] =>
    letI := ConsPres.tupleResidueAlgebra (k := k) a
    DefObj.empty
  | P :: Ps =>
    letI := ConsPres.tupleResidueAlgebra (k := k) a
    (P.pres.fibrePoints a).add (sumObj a Ps)

private theorem sumObj_dim (a : Fin D.dim → M) (Ps : List (FormulaPresentation D)) :
    letI := ConsPres.tupleResidueAlgebra (k := k) a
    (sumObj a Ps).n = (sumFormula Ps).1 := by
  letI := ConsPres.tupleResidueAlgebra (k := k) a
  induction Ps with
  | nil => rfl
  | cons P Ps h => change max P.pres.N (sumObj a Ps).n + 1 = _
                   simp only [h, sumFormula]

private theorem add_cast {m n n' : ℕ} (h : n = n')
    (φ : FibreFormula k D.dim (Fin (m + 1))) (θ : FibreFormula k D.dim (Fin (n' + 1))) :
    (congrArg (fun r => max m r + 1) h).symm ▸ (φ.add θ) =
      φ.add (h.symm ▸ θ) := by
  cases h
  rfl

private theorem sumObj_matches (a : Fin D.dim → M) (Ps : List (FormulaPresentation D))
    (h : ∀ P ∈ Ps, let := ConsPres.tupleResidueAlgebra (k := k) a
      FibreFormula.MatchesAt (P.pres.fibrePoints a) P.formula a) :
    let := ConsPres.tupleResidueAlgebra (k := k) a
    FibreFormula.MatchesAt (sumObj a Ps)
      ((sumObj_dim a Ps).symm ▸ (sumFormula Ps).2) a := by
  letI := ConsPres.tupleResidueAlgebra (k := k) a
  induction Ps with
  | nil => intro v z; simp [sumFormula, sumObj, DefObj.empty, FibreFormula.fibre]
  | cons P Ps ih =>
    have hP := h P (List.mem_cons_self)
    have htail := ih (fun Q hQ => h Q (List.mem_cons_of_mem _ hQ))
    have hsum := FibreFormula.matchesAt_add hP htail
    have he : (sumObj_dim a (P :: Ps)).symm ▸ (sumFormula (P :: Ps)).2 =
        P.formula.add ((sumObj_dim a Ps).symm ▸ (sumFormula Ps).2) :=
      add_cast (sumObj_dim a Ps) P.formula (sumFormula Ps).2
    rw [he]
    exact hsum


private theorem defObj_eq_fields {E : Type} [Field E] [Algebra E M] (A B : DefObj E M true)
    (hn : A.n = B.n) (hc : HEq A.carrier B.carrier) (hp : HEq A.phase B.phase) : A = B := by
  cases A
  cases B
  cases hn
  cases eq_of_heq hc
  cases eq_of_heq hp
  rfl

private theorem sumObj_cls (a : Fin D.dim → M) (ha : tuplePoint (k := k) a ∈ D.carrier)
    (Ps : List (FormulaPresentation D)) :
    letI := ConsPres.tupleResidueAlgebra (k := k) a
    DefRing.cls (sumObj a Ps) =
      K0.pts (ResField D.dim (tuplePoint (k := k) a)) M true
        (K0.fibre ⟨tuplePoint a, ha⟩ (Ps.map fun P => P.pres.cls).sum) := by
  letI := ConsPres.tupleResidueAlgebra (k := k) a
  induction Ps with
  | nil => simp [sumObj, DefRing.cls_empty]
  | cons P Ps ih =>
    simp only [sumObj, List.map_cons, List.sum_cons, DefRing.cls_add, map_add, ih]
    apply congrArg (· + _)
    rw [ConsPres.fibreAt_cls, K0.pts_consPres]
    simp only [ConsPres.fibrePoints]
    apply congrArg DefRing.cls
    let Q := P.pres.fibreAt (tuplePoint a)
    let A := consPoints (N := M) Q.Z Q.isConstructible Q.phase Q.phase_zero
    have e : A.n = P.pres.N := Nat.zero_add P.pres.N
    refine defObj_eq_fields _ _ e.symm ?_ ?_
    · change HEq (e ▸ A.carrier) A.carrier
      exact eqRec_heq (φ := fun r => Set (Fin r → M)) e A.carrier
    · change HEq (e ▸ A.phase) A.phase
      exact eqRec_heq (φ := fun r => (Fin r → M) → M) e A.phase

private theorem cast_valid {m n m' n' : ℕ} (hm : m = m') (hn : n = n')
    (a : Fin D.dim → M) (φ : FibreFormula k D.dim (Fin (m' + 1)))
    (ψ : FibreFormula k D.dim (Fin (n' + 1))) (w : FibreWitness k D.dim m n true)
    (hw : (w.valid (hm.symm ▸ φ) (hn.symm ▸ ψ)).Realize a) :
    ∃ w' : FibreWitness k D.dim m' n' true, (w'.valid φ ψ).Realize a := by
  cases hm
  cases hn
  exact ⟨w, hw⟩

attribute [local instance] ParamModels.baseConstantsStructure ParamModels.ringStructure
  ParamModels.acfModel ParamModels.fieldModel ParamModels.fieldStructure ParamModels.compatibleRing
  ParamModels.characteristicZero ParamModels.algebraicallyClosed ParamModels.algebra
  FirstOrder.Ring.compatibleRingOfRing

/-- Finitely many definable cancellation witnesses suffice when two lists have the same class.
The formulas for individual presentations may be chosen in advance. -/
theorem finite_sum_witnesses (L U : List (FormulaPresentation D))
    (h : (L.map fun P => P.pres.cls).sum = (U.map fun P => P.pres.cls).sum)
    (hmatch : ∀ (M : Type) [Field M] [IsAlgClosed M] [CharZero M] [Algebra k M]
      [(Language.ring[[k]]).Structure M] [CompatibleRing M]
      [(Language.ring.lhomWithConstants k).IsExpansionOn M]
      (_ : ∀ c : k, algebraMap k M c = ((Language.ring.con c : (Language.ring[[k]]).Constants) : M))
      (a : Fin D.dim → M) (P : FormulaPresentation D), P ∈ L ∨ P ∈ U →
        let := ConsPres.tupleResidueAlgebra (k := k) a
        FibreFormula.MatchesAt (P.pres.fibrePoints a) P.formula a) :
    ∃ s : Finset (FibreWitness k D.dim (sumFormula L).1 (sumFormula U).1 true),
      ∀ a : Fin D.dim → AlgebraicClosure k, tuplePoint (k := k) a ∈ D.carrier →
        ∃ w ∈ s, (w.valid (sumFormula L).2 (sumFormula U).2).Realize a := by
  let K := AlgebraicClosure k
  let T := ParamModels.theory k K
  let φ := constructibleFormula D.carrier D.isConstructible
  let I := FibreWitness k D.dim (sumFormula L).1 (sumFormula U).1 true
  let ψ (w : I) := w.valid (sumFormula L).2 (sumFormula U).2
  have hcover (M : Theory.ModelType.{0, 0, 0} T) (a : Fin D.dim → M)
      (ha : φ.Realize a) : ∃ w, (ψ w).Realize a := by
    let : CompatibleRing M := ParamModels.compatibleRing k K M
    let : (Language.ring.lhomWithConstants k).IsExpansionOn M :=
      LHom.isExpansionOn_reduct (Language.ring.lhomWithConstants k) M
    have hc (c : k) : algebraMap k M c = ((Language.ring.con c : (Language.ring[[k]]).Constants) : M) :=
      ParamModels.coefficientHom_constant k K M c
    have ha' := (constructibleFormula_realize D.carrier D.isConstructible a hc).mp ha
    letI := ConsPres.tupleResidueAlgebra (k := k) a
    have hrat (c : ResField D.dim (tuplePoint (k := k) a)) :
        ∃ p q : MvPolynomial (Fin D.dim) k, MvPolynomial.aeval a q ≠ 0 ∧
          algebraMap _ M c = MvPolynomial.aeval a p / MvPolynomial.aeval a q :=
      tupleResidueHom_exists_div a c
    have hL := sumObj_matches a L (fun P hP => hmatch M hc a P (Or.inl hP))
    have hU := sumObj_matches a U (fun P hP => hmatch M hc a P (Or.inr hP))
    have hcls : DefRing.cls (sumObj a L) = DefRing.cls (sumObj a U) := by
      rw [sumObj_cls a ha', sumObj_cls a ha', h]
    obtain ⟨w, hw⟩ := FibreWitness.exists_of_cls_eq a hc hrat hL hU hcls
    exact cast_valid (sumObj_dim a L) (sumObj_dim a U) a
      (sumFormula L).2 (sumFormula U).2 w hw
  obtain ⟨s, hs⟩ := DiamondIntegral.Section5.finite_formula_cover T φ ψ hcover
  refine ⟨s, fun a ha => ?_⟩
  exact hs (ParamModels.baseModel k K) a
    ((constructibleFormula_realize D.carrier D.isConstructible a (fun _ => rfl)).mpr ha)

end FormulaPresentation

end SpecializingHK.PaperIII.Section4
