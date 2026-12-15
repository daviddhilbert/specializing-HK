import ProvedACFExtension
import HilbertMathlib.Foundation.ModelTheory.PolynomialTerms
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.FieldTheory.Finite.Basic

/-! Specialization of named ring formulas and descent along finite-field Frobenius. -/

set_option autoImplicit false

noncomputable section

open FirstOrder FirstOrder.Language FirstOrder.Ring

namespace SpecializingHK.PaperIII.Section4

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- The ring-language structure with each named constant interpreted by the given map. -/
abbrev namedRingStructure {k M : Type} [CommRing M] (c : k → M) :
    (Language.ring[[k]]).Structure M :=
  @Language.withConstantsStructure Language.ring M _ k (constantsOn.structure c)

/-- Realization of a formula when its named constants are interpreted by the given map. -/
abbrev realizeNamed {k M ι : Type} [CommRing M] (c : k → M)
    (θ : (Language.ring[[k]]).Formula ι) (v : ι → M) : Prop :=
  @Formula.Realize _ M (namedRingStructure c) ι θ v

private theorem realize_term_ringHom {A M α : Type} [CommRing A] [CommRing M]
    (φ : A →+* M) (t : Language.ring.Term α) (v : α → A) :
    t.realize (φ ∘ v) = φ (t.realize v) :=
  HomClass.realize_term (ACFValidation.homOfRingHom φ)

private theorem restrictFreeVar_qf {α β : Type} [DecidableEq α] {n : ℕ}
    {θ : Language.ring.BoundedFormula α n} (hθ : θ.IsQF) (j : θ.freeVarFinset → β) :
    (θ.restrictFreeVar j).IsQF := by
  induction hθ with
  | falsum => exact BoundedFormula.IsQF.falsum
  | of_isAtomic ha =>
    cases ha with
    | equal t u => exact (BoundedFormula.IsAtomic.equal _ _).isQF
    | rel r _ => exact isEmptyElim r
  | imp _ _ ihα ihβ => exact (ihα _).imp (ihβ _)

private theorem preserve_qf {A α : Type} [CommRing A] [IsDomain A] {n : ℕ}
    {θ : Language.ring.BoundedFormula α n} (hθ : θ.IsQF) (a : α → A) (x : Fin n → A) :
    ∃ f : A, f ≠ 0 ∧ ∀ (M : Type) [Field M] (φ : A →+* M), φ f ≠ 0 →
      (θ.Realize (φ ∘ a) (φ ∘ x) ↔ θ.Realize a x) := by
  classical
  induction hθ with
  | falsum => exact ⟨1, one_ne_zero, fun _ _ _ _ => Iff.rfl⟩
  | of_isAtomic h =>
    cases h with
    | rel r _ => exact isEmptyElim r
    | equal t u =>
      let b := t.realize (Sum.elim a x) - u.realize (Sum.elim a x)
      have he (M : Type) [Field M] (φ : A →+* M) :
          (t =' u).Realize (φ ∘ a) (φ ∘ x) ↔ φ b = 0 := by
        change t.realize (Sum.elim (φ ∘ a) (φ ∘ x)) =
          u.realize (Sum.elim (φ ∘ a) (φ ∘ x)) ↔ φ b = 0
        rw [← Sum.comp_elim, realize_term_ringHom, realize_term_ringHom, map_sub, sub_eq_zero]
      by_cases hb : b = 0
      · refine ⟨1, one_ne_zero, fun M _ φ _ => ?_⟩
        rw [he M φ, hb, map_zero]
        exact ⟨fun _ => sub_eq_zero.mp hb, fun _ => rfl⟩
      · refine ⟨b, hb, fun M _ φ hφ => ?_⟩
        rw [he M φ]
        exact iff_of_false hφ (fun hh => hb (sub_eq_zero.mpr hh))
  | imp _ _ hα hβ =>
    obtain ⟨f, hf, hα⟩ := hα
    obtain ⟨g, hg, hβ⟩ := hβ
    refine ⟨f * g, mul_ne_zero hf hg, fun M _ φ hφ => ?_⟩
    rw [map_mul, mul_ne_zero_iff] at hφ
    simp only [BoundedFormula.realize_imp, hα M φ hφ.1, hβ M φ hφ.2]

/-- A universally true formula over an algebraically closed field specializes after adjoining
finitely many named constants and excluding the vanishing of one element. -/
theorem specialize_namedFormula {k K ι : Type} [Field k] [Field K] [IsAlgClosed K]
    [Algebra k K] [Finite ι] (R : Subring k) (s₀ : Finset k)
    (θ : (Language.ring[[k]]).Formula ι)
    (hθ : ∀ v : ι → K, realizeNamed (algebraMap k K) θ v) :
    ∃ s : Finset k, s₀ ⊆ s ∧
      ∃ f : Subring.closure ((R : Set k) ∪ (s : Set k)), f ≠ 0 ∧
        ∀ (M : Type) [Field M] [IsAlgClosed M]
          (φ : Subring.closure ((R : Set k) ∪ (s : Set k)) →+* M),
          φ f ≠ 0 → ∀ (c : k → M),
          (∀ a : Subring.closure ((R : Set k) ∪ (s : Set k)), c a = φ a) →
          ∀ v : ι → M, realizeNamed c θ v := by
  classical
  let θ' : Language.ring.Formula k := Formula.iAlls ι (BoundedFormula.constantsVarsEquiv θ)
  have named_transport (M : Type) [Field M] (c : k → M) :
      θ'.Realize c ↔ ∀ v : ι → M, realizeNamed c θ v := by
    let := constantsOn.structure c
    change (Formula.iAlls ι (BoundedFormula.constantsVarsEquiv θ)).Realize c ↔
      ∀ v : ι → M, θ.Realize v
    rw [Formula.realize_iAlls]
    refine forall_congr' fun v => ?_
    exact BoundedFormula.realize_constantsVarsEquiv (φ := θ)
  obtain ⟨η, hη, hqe⟩ := ProvedACFExtension.fullQE k 0 θ'
  let s := s₀ ∪ η.freeVarFinset
  let A := Subring.closure ((R : Set k) ∪ (s : Set k))
  let j : η.freeVarFinset → A :=
    fun a => ⟨a, Subring.subset_closure (Or.inr (Finset.mem_union_right _ a.property))⟩
  have hj : ∀ a, (j a : k) = a := fun _ => rfl
  obtain ⟨f, hf, hp⟩ := preserve_qf (restrictFreeVar_qf hη j) id (default : Fin 0 → A)
  have hA : (η.restrictFreeVar j).Realize (id : A → A) default := by
    have hh := (hqe K inferInstance (algebraMap k K) default).mp
      ((named_transport K (algebraMap k K)).mpr hθ)
    have he := (BoundedFormula.realize_restrictFreeVar (f := j)
      (v := (algebraMap k K).comp A.subtype) (algebraMap k K) (fun a => by simp [hj])).mpr hh
    have hi : Function.Injective ((algebraMap k K).comp A.subtype) :=
      (algebraMap k K).injective.comp Subtype.val_injective
    exact (hp K ((algebraMap k K).comp A.subtype)
      (fun h => hf (hi (h.trans (map_zero _).symm)))).mp
        (by simpa only [Function.comp_id, Unique.eq_default _] using he)
  refine ⟨s, Finset.subset_union_left, f, hf, fun M _ _ φ hfφ c hc => ?_⟩
  refine (named_transport M c).mp ((hqe M inferInstance c default).mpr ?_)
  exact (BoundedFormula.realize_restrictFreeVar (f := j) c (fun a => (hc (j a)).symm)).mp
    (by simpa only [Function.comp_id, Unique.eq_default _] using (hp M φ hfφ).mpr hA)

/-- Applying a ring automorphism that fixes the named constants preserves realization. -/
theorem namedFormula_realize_ringEquiv {k M ι : Type} [CommRing M]
    (σ : M ≃+* M) (c : k → M) (hc : ∀ a, σ (c a) = c a)
    (θ : (Language.ring[[k]]).Formula ι) (v : ι → M) :
    realizeNamed c θ (σ ∘ v) ↔
      realizeNamed c θ v := by
  let := constantsOn.structure c
  let σ' : M ≃[Language.ring] M :=
    ⟨σ.toEquiv, ACFValidation.ringHom_map_fun σ.toRingHom, fun r _ => isEmptyElim r⟩
  have he : σ' ∘ Sum.elim c v = Sum.elim c (σ ∘ v) := by
    funext i
    cases i with
    | inl a => exact hc a
    | inr i => rfl
  have hconst (w : ι → M) :
      (Formula.Realize (BoundedFormula.constantsVarsEquiv θ : Language.ring.Formula (k ⊕ ι))
        (Sum.elim c w)) ↔ θ.Realize w :=
    BoundedFormula.realize_constantsVarsEquiv (φ := θ)
  change θ.Realize (σ ∘ v) ↔ θ.Realize v
  rw [← hconst, ← hconst, ← he]
  exact StrongHomClass.realize_formula σ' (BoundedFormula.constantsVarsEquiv θ)

/-- The elements fixed by finite-field Frobenius belong to the base field. -/
theorem mem_range_of_frobenius_eq {F L : Type} [Field F] [Fintype F] [Field L] [Algebra F L]
    (x : L) (h : FiniteField.frobeniusAlgHom F L x = x) :
    x ∈ Set.range (algebraMap F L) := by
  classical
  let p : Polynomial F := Polynomial.X ^ Fintype.card F - Polynomial.X
  have hp : p ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero F Fintype.one_lt_card
  have hc : p.roots.card = p.natDegree := by
    rw [FiniteField.roots_X_pow_card_sub_X, ← Finset.card_def, Finset.card_univ,
      FiniteField.X_pow_card_sub_X_natDegree_eq F Fintype.one_lt_card]
  have hm := Polynomial.roots_map_of_injective_of_card_eq_natDegree
    (algebraMap F L).injective hc
  have hr : x ∈ (p.map (algebraMap F L)).roots := by
    rw [Polynomial.mem_roots_map_of_injective (algebraMap F L).injective hp]
    simpa [p, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, sub_eq_zero] using h
  rw [← hm] at hr
  obtain ⟨a, _, ha⟩ := Multiset.mem_map.mp hr
  exact ⟨a, ha⟩

/-- A term for a polynomial over a subring, naming its coefficients in the ambient field. -/
def namedSubringPolynomialTerm {k ι : Type} [Field k] {R : Subring k}
    (p : MvPolynomial ι R) : (Language.ring[[k]]).Term ι :=
  ((DiamondIntegral.Section5.polynomialTerm p).relabel (Sum.map Subtype.val id)).varsToConstants

private theorem namedSubringPolynomialTerm_realize_of_names {k M ι : Type} [Field k] [CommRing M]
    [CompatibleRing M] [(Language.ring[[k]]).Structure M]
    [(Language.ring.lhomWithConstants k).IsExpansionOn M]
    {R : Subring k} (p : MvPolynomial ι R) (φ : R →+* M)
    (hc : ∀ a : R, (Language.ring.con (a : k) : M) = φ a) (v : ι → M) :
    (namedSubringPolynomialTerm p).realize v = p.eval₂ φ v := by
  rw [namedSubringPolynomialTerm, Term.realize_varsToConstants, Term.realize_relabel]
  have he : Sum.elim (fun a => (Language.ring.con a : M)) v ∘
      Sum.map (Subtype.val : R → k) id = Sum.elim φ v := by
    funext i
    cases i with
    | inl a => exact hc a
    | inr i => rfl
  rw [he, DiamondIntegral.Section5.polynomialTerm_realize]

private def modelPieceFormula {k ι : Type} [Field k] {R : Subring k}
    (p : List (MvPolynomial ι R) × MvPolynomial ι R) :
    (Language.ring[[k]]).Formula ι :=
  ((namedSubringPolynomialTerm p.2).equal (namedSubringPolynomialTerm (R := R) 0)).not ⊓
    Formula.iInf (fun i : Fin p.1.length =>
      (namedSubringPolynomialTerm p.1[i]).equal (namedSubringPolynomialTerm (R := R) 0))

private theorem realize_modelPieceFormula {k M ι : Type} [Field k] [CommRing M]
    [CompatibleRing M] [(Language.ring[[k]]).Structure M]
    [(Language.ring.lhomWithConstants k).IsExpansionOn M] {R : Subring k}
    (p : List (MvPolynomial ι R) × MvPolynomial ι R) (φ : R →+* M)
    (hc : ∀ a : R, (Language.ring.con (a : k) : M) = φ a) (v : ι → M) :
    (modelPieceFormula p).Realize v ↔
      (∀ f ∈ p.1, f.eval₂ φ v = 0) ∧ p.2.eval₂ φ v ≠ 0 := by
  simp only [modelPieceFormula, Formula.realize_inf, Formula.realize_iInf, Formula.realize_equal,
    Formula.realize_not, namedSubringPolynomialTerm_realize_of_names _ φ hc, MvPolynomial.eval₂_zero]
  rw [and_comm]
  refine and_congr_left' ⟨?_, ?_⟩
  · intro h f hf
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hf
    exact h i
  · exact fun h i => h _ (List.get_mem _ _)

private def modelPointCoords {d n : ℕ} : Fin (d + n) → Fin d ⊕ Fin (n + 1) :=
  Fin.append Sum.inl (Sum.inr ∘ Fin.castSucc)

private theorem modelPointCoords_append {M : Type} {d n : ℕ} (a : Fin d → M)
    (v : Fin n → M) (z : M) :
    Sum.elim a (Fin.snoc v z) ∘ modelPointCoords = Fin.append a v := by
  funext i
  induction i using Fin.addCases <;> simp [modelPointCoords]

/-- A formula for the phase graph of a finite union of pieces given by polynomial equations
and one inequation. Its coefficients are named in the ambient field. -/
def modelPhaseFormula {k : Type} [Field k] {R : Subring k} {d n : ℕ}
    (pieces : List (List (MvPolynomial (Fin (d + n)) R) × MvPolynomial (Fin (d + n)) R))
    (p : MvPolynomial (Fin (d + n)) R) : (Language.ring[[k]]).Formula (Fin d ⊕ Fin (n + 1)) :=
  (Formula.iSup (fun i : Fin pieces.length => modelPieceFormula pieces[i])).relabel modelPointCoords ⊓
    (Term.var (.inr (Fin.last n))).equal ((namedSubringPolynomialTerm p).relabel modelPointCoords)

/-- The phase-graph formula tests membership in the union of the pieces and evaluates the phase
polynomial, for any interpretation agreeing with the coefficient ring homomorphism. -/
theorem realize_modelPhaseFormula {k M : Type} [Field k] [CommRing M]
    [CompatibleRing M] [(Language.ring[[k]]).Structure M]
    [(Language.ring.lhomWithConstants k).IsExpansionOn M] {R : Subring k} {d n : ℕ}
    (pieces : List (List (MvPolynomial (Fin (d + n)) R) × MvPolynomial (Fin (d + n)) R))
    (p : MvPolynomial (Fin (d + n)) R) (φ : R →+* M)
    (hc : ∀ a : R, (Language.ring.con (a : k) : M) = φ a)
    (a : Fin d → M) (v : Fin n → M) (z : M) :
    (modelPhaseFormula (d := d) (n := n) pieces p).Realize (Sum.elim a (Fin.snoc v z)) ↔
      (∃ b ∈ pieces, (∀ f ∈ b.1, f.eval₂ φ (Fin.append a v) = 0) ∧
        b.2.eval₂ φ (Fin.append a v) ≠ 0) ∧ z = p.eval₂ φ (Fin.append a v) := by
  simp only [modelPhaseFormula, Formula.realize_inf, Formula.realize_relabel, Formula.realize_iSup,
    realize_modelPieceFormula _ φ hc, Formula.realize_equal, Term.realize_var,
    Term.realize_relabel, modelPointCoords_append, Sum.elim_inr, Fin.snoc_last,
    namedSubringPolynomialTerm_realize_of_names _ φ hc]
  refine and_congr_left' ⟨?_, ?_⟩
  · rintro ⟨i, h⟩
    exact ⟨_, List.get_mem _ _, h⟩
  · rintro ⟨b, hb, h⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hb
    exact ⟨i, h⟩

end SpecializingHK.PaperIII.Section4
