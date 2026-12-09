import SpecializingHK.PaperII.Section3.Statements

/-!
# Proposition 3.5

Lemma 3.3 supplies RV labels in each direction of the given bijection. The two labels
together give a partial bijection in the ambient ACVF model. Quantifier elimination makes
its graph testable in the henselian substructure, and compactness gives finitely many
such tests. Taking the first successful test gives the partition.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section6
open SpecialTransformations.Milestone0.Transfer (VFType)
open SpecialTransformations.Section3.Values
open SpecializingHK.PaperI SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4

namespace SpecializingHK.PaperII.Section3

private theorem definable_with_params {L : Language} {M P A : Type} [L.Structure M]
    (p : P → M) (s : Set (A → M)) :
    (Set.range p).Definable L s ↔ ∃ φ : L.Formula (P ⊕ A),
      ∀ a, a ∈ s ↔ φ.Realize (Sum.elim p a) := by
  classical
  rw [Set.definable_iff_exists_formula_sum]
  let u : P → Set.range p := Set.rangeFactorization p
  let v : Set.range p → P := fun x => x.property.choose
  have hv : (fun x : Set.range p => p (v x)) = Subtype.val :=
    funext fun x => x.property.choose_spec
  constructor
  · rintro ⟨φ, rfl⟩
    refine ⟨φ.relabel (Sum.map v id), fun a => ?_⟩
    rw [Formula.realize_relabel]
    change φ.Realize (Sum.elim Subtype.val a) ↔ φ.Realize (Sum.elim p a ∘ Sum.map v id)
    have he : Sum.elim p a ∘ Sum.map v id = Sum.elim Subtype.val a := by
      funext x
      cases x with
      | inl x => exact congrFun hv x
      | inr x => rfl
    rw [he]
  · rintro ⟨φ, hφ⟩
    refine ⟨φ.relabel (Sum.map u id), Set.ext fun a => (hφ a).trans ?_⟩
    change φ.Realize (Sum.elim p a) ↔ (φ.relabel (Sum.map u id)).Realize _
    rw [Formula.realize_relabel]
    have he : Sum.elim Subtype.val a ∘ Sum.map u id = Sum.elim p a := by
      funext x
      cases x <;> rfl
    rw [he]

private def tupleEqual {L : Language} {A B : Type} [Finite B] (f g : B → A) : L.Formula A :=
  Formula.iInf fun i => (Term.var (f i)).equal (Term.var (g i))

@[simp] private theorem realize_tupleEqual {L : Language} {M A B : Type} [L.Structure M]
    [Finite B] (f g : B → A) (a : A → M) :
    (tupleEqual (L := L) f g).Realize a ↔ a ∘ f = a ∘ g := by
  simp [tupleEqual, funext_iff, Function.comp_def]

/-- Keep the pairs at which the relation has a unique output. -/
private def functional {L : Language} {A B : Type} [Finite B]
    (φ : L.Formula (A ⊕ B)) : L.Formula (A ⊕ B) :=
  φ ⊓ ((φ.relabel (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr)).imp
    (tupleEqual (Sum.inl ∘ Sum.inr) Sum.inr)).iAlls B

private theorem realize_functional {L : Language} {M A B : Type} [L.Structure M]
    [Finite B] (φ : L.Formula (A ⊕ B)) (a : A → M) (b : B → M) :
    (functional φ).Realize (Sum.elim a b) ↔
      φ.Realize (Sum.elim a b) ∧ ∀ b', φ.Realize (Sum.elim a b') → b' = b := by
  simp only [functional, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_relabel, realize_tupleEqual]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro y
  have he : Sum.elim (Sum.elim a b) y ∘ Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr =
      Sum.elim a y := by funext x; cases x <;> rfl
  rw [he]
  exact imp_congr_right fun _ => eq_comm

/-- Compactness for a cover tested in elementary extensions, with the original parameters fixed. -/
private theorem finite_cover {L : FirstOrder.Language.{0, 0}} {M P A I : Type} [L.Structure M] [Nonempty M]
    (p : P → M) (χ : L.Formula (P ⊕ A)) (ξ : I → L.Formula (P ⊕ A))
    (cover : ∀ (N : Type) [L.Structure N] (j : M ↪ₑ[L] N) (a : A → N),
      χ.Realize (Sum.elim (j ∘ p) a) → ∃ i, (ξ i).Realize (Sum.elim (j ∘ p) a)) :
    ∃ t : Finset I, ∀ a : A → M, χ.Realize (Sum.elim p a) →
      ∃ i ∈ t, (ξ i).Realize (Sum.elim p a) := by
  classical
  by_contra! h
  let ι := L.lhomWithConstantsMap (Sum.inl : M → M ⊕ A)
  let close : L.Formula (P ⊕ A) → L[[M ⊕ A]].Sentence :=
    fun φ => Formula.equivSentence (φ.relabel (Sum.map p id))
  let T := ι.onTheory (L.elementaryDiagram M) ∪ {close χ} ∪
    Set.range (fun i => (close (ξ i)).not)
  have hT : T.IsSatisfiable := by
    apply Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr
    intro s hs
    have hfinite : (↑s ∩ Set.range (fun i => (close (ξ i)).not) :
        Set L[[M ⊕ A]].Sentence).Finite := s.finite_toSet.subset Set.inter_subset_left
    have hsub : (↑s ∩ Set.range (fun i => (close (ξ i)).not) :
        Set L[[M ⊕ A]].Sentence) ⊆ (fun i => (close (ξ i)).not) '' Set.univ := by
      rw [Set.image_univ]
      exact Set.inter_subset_right
    obtain ⟨t, _, htf, ht⟩ := hfinite.exists_subset_finite_image_eq hsub
    obtain ⟨a, ha, havoid⟩ := h htf.toFinset
    let : (constantsOn (M ⊕ A)).Structure M := constantsOn.structure (Sum.elim id a)
    have hι : ι.IsExpansionOn M := by
      let := constantsOnMap_isExpansionOn
        (f := Sum.inl) (fα := id) (fβ := Sum.elim id a) (by rfl)
      exact LHom.sumMap_isExpansionOn _ _ M
    have hclose (φ : L.Formula (P ⊕ A)) :
        M ⊨ close φ ↔ φ.Realize (Sum.elim p a) := by
      change (Formula.equivSentence (φ.relabel (Sum.map p id))).Realize M ↔ _
      rw [Formula.realize_equivSentence, Formula.realize_relabel]
      have he : (fun c : M ⊕ A => (L.con c : M)) ∘ Sum.map p id = Sum.elim p a := by
        funext x
        cases x <;> rfl
      rw [he]
    have : M ⊨ (↑s : L[[M ⊕ A]].Theory) := by
      constructor
      intro σ hσ
      have hσs : σ ∈ s := hσ
      rcases hs hσ with (hbase | hχ) | hξ
      · have hm : M ⊨ ι.onTheory (L.elementaryDiagram M) :=
          (LHom.onTheory_model ι _).mpr inferInstance
        exact hm.realize_of_mem σ hbase
      · obtain rfl : σ = close χ := hχ
        exact (hclose χ).mpr ha
      · have hm : σ ∈ (fun i => (close (ξ i)).not) '' t := by
          rw [ht]
          exact ⟨hσs, hξ⟩
        obtain ⟨i, hi, rfl⟩ := hm
        exact fun hh =>
          havoid i (htf.mem_toFinset.mpr hi) ((hclose (ξ i)).mp hh)
    exact Theory.Model.isSatisfiable M
  obtain ⟨N⟩ := hT
  let := ι.reduct N
  let := (L.lhomWithConstants M).reduct N
  have : N ⊨ L.elementaryDiagram M :=
    (LHom.onTheory_model ι _).mp (N.is_model.mono fun _ hh => Or.inl (Or.inl hh))
  let j : M ↪ₑ[L] N := ElementaryEmbedding.ofModelsElementaryDiagram L M N
  let a : A → N := fun i => (L.con (Sum.inr i : M ⊕ A) : N)
  have hclose (φ : L.Formula (P ⊕ A)) :
      N ⊨ close φ ↔ φ.Realize (Sum.elim (j ∘ p) a) := by
    change (Formula.equivSentence (φ.relabel (Sum.map p id))).Realize N ↔ _
    rw [Formula.realize_equivSentence, Formula.realize_relabel]
    have he : (fun c : M ⊕ A => (L.con c : N)) ∘ Sum.map p id = Sum.elim (j ∘ p) a := by
      funext x
      cases x <;> rfl
    rw [he]
  have ha := (hclose χ).mp (N.is_model.realize_of_mem _ (Or.inl (Or.inr rfl)))
  obtain ⟨i, hi⟩ := cover N j a ha
  have hn : ¬ N ⊨ close (ξ i) := N.is_model.realize_of_mem _ (Or.inr ⟨i, rfl⟩)
  exact hn ((hclose (ξ i)).mpr hi)

/-- The first-order henselian theory holds in the henselian substructures of Paper I. -/
private theorem henselian_model {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := U)) (h00 : U ⊨ Axioms.ACVF00)
    (Mb : LRV.Substructure U) (hMb : Section3.IsHenselian Mb) :
    Mb ⊨ HenselianTheory.canonicalHen00 := by
  let := valuedField_of_acvf (M := U)
  let F := Section3.vfSubfield Mb hMb.isField
  let w := Section3.ambientValuation (M := U)
  let u := w.comap F.subtype
  let e := nativeVFEquiv U
  let v := w.comap e.toRingHom
  have hv (x y : NativeField.VF U) : NativeValuation.predV x y ↔ v x ≤ v y :=
    presentation_compatible (e x) (e y)
  let : Algebra F (NativeField.VF U) := (e.symm.toRingHom.comp F.subtype).toAlgebra
  let : u.HasExtension v := ⟨by
    intro x y
    change w x.val ≤ w y.val ↔ w (e (e.symm x.val)) ≤ w (e (e.symm y.val))
    rw [e.apply_symm_apply, e.apply_symm_apply]⟩
  let : LRV.Structure (ConcreteValued.Carrier u) := ConcreteValued.nativeStructure u
  let : LRV.Structure (ConcreteValued.Carrier v) := ConcreteValued.nativeStructure v
  let presentation := NativePresentation.presentation v hv (native_of_canonical hc)
  let f := presentation.toEmbedding.comp (ConcreteValued.extension u v)
  have hf (x : F) : f (Sum.inl x) = x.val.val := by
    change (e.symm x.val).val = x.val.val
    exact nativeVFEquiv_symm_val x.val
  have hrv (x : F) : f (Sum.inr (RVCalc.rv u x)) = iRv x.val.val := by
    have he := f.map_fun Fn.rvMap ![Sum.inl x]
    have he' : f ∘ ![Sum.inl x] = ![f (Sum.inl x)] := by funext i; fin_cases i; rfl
    rw [he'] at he
    change f (iRv (Sum.inl x)) = iRv (f (Sum.inl x)) at he
    simpa only [ConcreteValued.rvMap_eq, hf] using he
  have range_f : f.toHom.range = Mb := by
    apply SetLike.ext
    intro z
    constructor
    · rintro ⟨x | q, rfl⟩
      · change f (Sum.inl x) ∈ Mb
        rw [hf]
        exact (Section3.mem_vfSubfield hMb.isField _).mp x.property
      · obtain ⟨x, rfl⟩ := ConcreteValued.rv_surjective u q
        change f (Sum.inr (RVCalc.rv u x)) ∈ Mb
        rw [hrv]
        exact Mb.fun_mem Fn.rvMap ![x.val.val] (by
          intro i
          fin_cases i
          exact (Section3.mem_vfSubfield hMb.isField _).mp x.property)
    · intro hz
      have hsort : iVF z ∨ iRV z := by
        obtain ⟨a | q, rfl⟩ := presentation.surjective z
        · exact Or.inl ((NativePresentation.pack_sort v hv .vf (.inl a)).mpr trivial)
        · exact Or.inr ((NativePresentation.pack_sort v hv .rv (.inr q)).mpr trivial)
      rcases hsort with hz' | hz'
      · exact ⟨.inl ⟨⟨z, hz'⟩, (Section3.mem_vfSubfield hMb.isField _).mpr hz⟩, hf _⟩
      · obtain ⟨a, ha, has, rfl⟩ := hMb.vfGenerated z hz hz'
        exact ⟨.inr (RVCalc.rv u ⟨⟨a, has⟩,
          (Section3.mem_vfSubfield hMb.isField _).mpr ha⟩), hrv _⟩
  let : CharZero (VFType (M := U)) := DiamondIntegral.Section6.vf_charZero_of_model00 h00
  let : CharZero (ConcreteRV.Residue u) := subfield_residueField_charZero h00 F
  let : HenselianLocalRing u.valuationSubring := hMb.henselian
  have hnt : ∃ x : F, x ≠ 0 ∧ u x < 1 := by
    obtain ⟨x, hx, hzero, hval⟩ := hMb.nontrivial
    let y : F := ⟨x, (Section3.mem_vfSubfield hMb.isField _).mpr hx⟩
    have hy : y ≠ 0 := fun h => hzero (congrArg Subtype.val h)
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · exact ⟨y, hy, hlt⟩
    · exact ⟨y⁻¹, inv_ne_zero hy, by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt⟩
  have hm := ConcreteValued.model_canonicalHen00 u hnt
  have h := (f.equivRange.toElementaryEmbedding.theory_model_iff HenselianTheory.canonicalHen00).mp hm
  exact range_f ▸ h

private theorem henselian_envelope {M : Type} [LRV.Structure M]
    (hM : M ⊨ HenselianTheory.canonicalHen00) :
    ∃ (U : Type) (_ : LRV.Structure U) (_ : U ⊨ Axioms.ACVF)
      (f : M ↪[LRV] U), CanonicalStructure.IsCanonical (M := U) ∧
      U ⊨ Axioms.ACVF00 ∧ Section3.IsHenselian f.toHom.range := by
  have hhen : M ⊨ HenselianTheory.hen00 := hM.mono Set.subset_union_left
  let := NativeValuation.valuedField_of_hen00 hhen
  obtain ⟨Γ, _, v, hv⟩ := NativeValuation.exists_valuation_predV (M := M)
  obtain ⟨x, hx, hxv⟩ := NativeValuation.nontrivial v hv
  have hpoint := (models_point_iff_native v hv x.val).mpr ⟨x, rfl, hx, hxv⟩
  obtain ⟨U, _, _, t, ht, f, _, hf⟩ :=
    exists_henselian_embedding x.val ((modelsTheory_HEN0_iff _).mpr ⟨hM, hpoint⟩)
  obtain ⟨h00, hc, _⟩ := (modelsTheory_ACVFpt_iff t).mp ht
  exact ⟨U, inferInstance, inferInstance, f, canonical_of_native hc, h00, hf⟩

private def reduct_elementary {L L' : Language} {M N : Type}
    [L.Structure M] [L.Structure N] [L'.Structure M] [L'.Structure N]
    (ι : L →ᴸ L') [ι.IsExpansionOn M] [ι.IsExpansionOn N] (j : M ↪ₑ[L'] N) :
    M ↪ₑ[L] N where
  toFun := j
  map_formula' := by
    intro n φ a
    simpa only [LHom.realize_onFormula] using j.map_formula (ι.onFormula φ) a

private theorem realize_qf {K U : Type} [LRV.Structure K] [LRV.Structure U] {A : Type}
    {ψ : LRV.Formula A} (hq : ψ.IsQF) (f : K ↪[LRV] U) (a : A → K) :
    ψ.Realize (f ∘ a) ↔ ψ.Realize a := by
  simpa only [Formula.Realize, Unique.eq_default] using
    hq.realize_embedding f (v := a) (xs := (default : Fin 0 → K))

private def qfFormula {A : Type} (φ : LRV.Formula A) : LRV.Formula A :=
  (LocalAssembly.fullQE A 0 φ).choose

private theorem qfFormula_isQF {A : Type} (φ : LRV.Formula A) : (qfFormula φ).IsQF :=
  (LocalAssembly.fullQE A 0 φ).choose_spec.1

private theorem realize_qfFormula {U A : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := U)) (φ : LRV.Formula A) (a : A → U) :
    (qfFormula φ).Realize a ↔ φ.Realize a :=
  ((LocalAssembly.fullQE A 0 φ).choose_spec.2 U
    (CanonicalTheory.model_CanonicalACVF_iff.mpr ⟨inferInstance, hc⟩) a default).symm

private def sortedFormula (n m : ℕ) : LRV.Formula (Fin n ⊕ Fin m) :=
  (Formula.iInf fun i : Fin n => Relations.formula₁ (L := LRV) Rel.memVF (Term.var (Sum.inl i))) ⊓
  (Formula.iInf fun i : Fin m => Relations.formula₁ (L := LRV) Rel.memRV (Term.var (Sum.inr i)))

@[simp] private theorem realize_sortedFormula {K : Type} [LRV.Structure K] {n m : ℕ}
    (a : Fin n ⊕ Fin m → K) : (sortedFormula n m).Realize a ↔ IsSorted a := by
  simp [sortedFormula, IsSorted, iVF, iRV]

private def unitsFormula (l : ℕ) : LRV.Formula (Fin l) :=
  Formula.iInf fun i : Fin l =>
    (Relations.formula₁ (L := LRV) Rel.memRV (Term.var i)) ⊓
      ((Term.var i).equal (Term.func Fn.rvZero Fin.elim0)).not

@[simp] private theorem realize_unitsFormula {K : Type} [LRV.Structure K] {l : ℕ} (z : Fin l → K) :
    (unitsFormula l).Realize z ↔ ∀ i, IsRVUnit (z i) := by
  simp only [unitsFormula, Formula.realize_iInf, Formula.realize_inf, Formula.realize_rel₁,
    Formula.realize_not, Formula.realize_equal, Term.realize_var, Term.realize_func, IsRVUnit, iRV]
  exact forall_congr' fun i => and_congr_right fun _ =>
    by rw [show (fun j => (Fin.elim0 j : LRV.Term (Fin l)).realize z) = Fin.elim0 from
      Subsingleton.elim _ _]

/-- Swap input and output while retaining the parameters. -/
private def swapGraph {P A B : Type} : (P ⊕ A) ⊕ B → (P ⊕ B) ⊕ A :=
  Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) (Sum.inl ∘ Sum.inr)

@[simp] private theorem realize_swapGraph {L : Language} {M P A B : Type} [L.Structure M]
    (φ : L.Formula ((P ⊕ A) ⊕ B)) (p : P → M) (a : A → M) (b : B → M) :
    (φ.relabel swapGraph).Realize (Sum.elim (Sum.elim p b) a) ↔
      φ.Realize (Sum.elim (Sum.elim p a) b) := by
  rw [Formula.realize_relabel]
  have he : Sum.elim (Sum.elim p b) a ∘ swapGraph = Sum.elim (Sum.elim p a) b := by
    funext i
    rcases i with (i | i) | i <;> rfl
  rw [he]

private def partialBij {L : Language} {P A B : Type} [Finite A] [Finite B]
    (φ : L.Formula ((P ⊕ A) ⊕ B)) : L.Formula ((P ⊕ A) ⊕ B) :=
  functional φ ⊓ (functional (φ.relabel swapGraph)).relabel swapGraph

private theorem realize_partialBij {L : Language} {M P A B : Type} [L.Structure M]
    [Finite A] [Finite B] (φ : L.Formula ((P ⊕ A) ⊕ B)) (p : P → M) (a : A → M) (b : B → M) :
    (partialBij φ).Realize (Sum.elim (Sum.elim p a) b) ↔
      φ.Realize (Sum.elim (Sum.elim p a) b) ∧
      (∀ b', φ.Realize (Sum.elim (Sum.elim p a) b') → b' = b) ∧
      (∀ a', φ.Realize (Sum.elim (Sum.elim p a') b) → a' = a) := by
  simp only [partialBij, Formula.realize_inf, realize_swapGraph, realize_functional]
  tauto

private theorem transfer_graph {L : Language} {M N P A B : Type} [L.Structure M] [L.Structure N]
    [Finite A] [Finite B] (j : M ↪ₑ[L] N) (p : P → M) (χ : L.Formula (P ⊕ A))
    (φ : L.Formula ((P ⊕ A) ⊕ B))
    (h : ∀ a : A → M, χ.Realize (Sum.elim p a) →
      ∃ b : B → M, (partialBij φ).Realize (Sum.elim (Sum.elim p a) b)) :
    ∀ a : A → N, χ.Realize (Sum.elim (j ∘ p) a) →
      ∃ b : B → N, (partialBij φ).Realize (Sum.elim (Sum.elim (j ∘ p) a) b) := by
  let τ := (χ.imp ((partialBij φ).iExs B)).iAlls A
  have hm : τ.Realize p := by simpa [τ] using h
  have hn : τ.Realize (M := N) (j ∘ p) := (j.map_formula τ p).mpr hm
  simpa only [τ, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_iExs] using hn

private theorem range_sum_elim {M A B : Type} (a : A → M) (b : B → M) :
    Set.range (Sum.elim a b) = Set.range a ∪ Set.range b := by
  ext x
  constructor
  · rintro ⟨i | i, rfl⟩
    · exact Or.inl (Set.mem_range_self i)
    · exact Or.inr (Set.mem_range_self i)
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨Sum.inl i, rfl⟩
    · exact ⟨Sum.inr i, rfl⟩

private theorem singleton_formula {L : Language} {K P A B : Type} [L.Structure K]
    (p : P → K) (a : A → K) (b : B → K)
    (h : (Set.range p ∪ Set.range a).Definable L ({b} : Set (B → K))) :
    ∃ φ : L.Formula ((P ⊕ A) ⊕ B),
      ∀ y, φ.Realize (Sum.elim (Sum.elim p a) y) ↔ y = b := by
  rw [← range_sum_elim] at h
  obtain ⟨φ, hφ⟩ := (definable_with_params (Sum.elim p a) {b}).mp h
  exact ⟨φ, fun y => (hφ y).symm.trans Set.mem_singleton_iff⟩

private theorem singleton_of_relation {L : Language} {K P A B : Type} [L.Structure K]
    (p : P → K) (a : A → K) (b : B → K) (φ : L.Formula ((P ⊕ A) ⊕ B))
    (h : ∀ y, φ.Realize (Sum.elim (Sum.elim p a) y) ↔ y = b) :
    (Set.range p ∪ Set.range a).Definable L ({b} : Set (B → K)) := by
  rw [← range_sum_elim]
  exact (definable_with_params (Sum.elim p a) {b}).mpr ⟨φ, fun y => Set.mem_singleton_iff.trans (h y).symm⟩

private theorem reindex_singleton {L : Language} {M A B : Type} [L.Structure M]
    {s : Set M} {a : A → M} (h : s.Definable L ({a} : Set (A → M))) (e : B ≃ A) :
    s.Definable L ({a ∘ e} : Set (B → M)) := by
  have he : {a ∘ e} = (fun w : B → M => w ∘ e.symm) ⁻¹' ({a} : Set (A → M)) := by
    ext w
    change w = a ∘ e ↔ w ∘ e.symm = a
    constructor
    · rintro rfl
      funext i
      exact congrArg a (e.apply_symm_apply i)
    · intro hw
      funext i
      simpa only [Function.comp_apply, e.symm_apply_apply] using congrFun hw (e i)
  rw [he]
  exact h.preimage_comp e.symm

private theorem range_reindex {M A B : Type} (a : A → M) (e : B ≃ A) :
    Set.range (a ∘ e) = Set.range a := by
  rw [Set.range_comp, e.range_eq_univ, Set.image_univ]

/-- Apply Lemma 3.3 to a tuple with any finite coordinate type and open its parameters into
free variables. -/
private theorem point_label (h : Lemma33) {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := U)) (h00 : U ⊨ Axioms.ACVF00)
    (Mb : LRV.Substructure U) (hMb : Section3.IsHenselian Mb)
    {E : Language} [(Expanded E).Structure Mb] [(LHom.sumInl : LRV →ᴸ Expanded E).IsExpansionOn Mb]
    (hE : Mb ⊨ HenselianTheory.extraSortAxioms E) (S : LRV.Substructure U) (hS : S ≤ Mb)
    {P A B : Type} [Fintype A] [Fintype B] (p : P → Mb)
    (hp : Set.range p = Subtype.val ⁻¹' (S : Set U)) (a : A → Mb) (b : B → Mb)
    (hb : (Set.range p ∪ Set.range a).Definable (Expanded E) ({b} : Set (B → Mb))) :
    ∃ (l : ℕ) (z : Fin l → Mb), (∀ i, IsRVUnit (z i : U)) ∧
      (∃ ε : (Expanded E).Formula ((P ⊕ A) ⊕ Fin l),
        ∀ z', ε.Realize (Sum.elim (Sum.elim p a) z') ↔ z' = z) ∧
      (∃ φ : LRV.Formula ((P ⊕ (A ⊕ Fin l)) ⊕ B), ∀ b' : B → U,
        φ.Realize (Sum.elim (Sum.elim (Subtype.val ∘ p)
          (Sum.elim (Subtype.val ∘ a) (Subtype.val ∘ z))) b') ↔ b' = Subtype.val ∘ b) := by
  let i := (Fintype.equivFin A).symm
  let j := (Fintype.equivFin B).symm
  have hd := reindex_singleton hb j
  rw [hp, ← range_reindex a i] at hd
  obtain ⟨l, z, hz, hε, hφ⟩ := h hc h00 Mb hMb E hE S hS (a ∘ i) (b ∘ j) hd
  rw [range_reindex a i, ← hp] at hε
  refine ⟨l, z, hz, singleton_formula p a z hε, ?_⟩
  have hpU : Set.range (Subtype.val ∘ p) = (S : Set U) := by
    rw [Set.range_comp, hp]
    exact Set.image_preimage_eq_of_subset (fun x hx => ⟨⟨x, hS hx⟩, rfl⟩)
  change ((S : Set U) ∪ Set.range ((Subtype.val ∘ a) ∘ i) ∪
    Set.range (Subtype.val ∘ z)).Definable LRV {((Subtype.val ∘ b) ∘ j)} at hφ
  rw [range_reindex (Subtype.val ∘ a) i, ← hpU, Set.union_assoc, ← range_sum_elim] at hφ
  have hφ' := reindex_singleton hφ j.symm
  have he : ((Subtype.val ∘ b) ∘ j) ∘ j.symm = Subtype.val ∘ b := by
    funext x
    exact congrArg (Subtype.val ∘ b) (j.apply_symm_apply x)
  rw [he] at hφ'
  exact singleton_formula (Subtype.val ∘ p) (Sum.elim (Subtype.val ∘ a) (Subtype.val ∘ z))
    (Subtype.val ∘ b) hφ'

private structure Scheme (E : Language) (P A B : Type) where
  l : ℕ
  label : (Expanded E).Formula ((P ⊕ A) ⊕ Fin l)
  forward : LRV.Formula ((P ⊕ (A ⊕ Fin l)) ⊕ B)
  reverse : LRV.Formula ((P ⊕ (B ⊕ Fin l)) ⊕ A)

private def ambientFormula {E : Language} {P : Type} {n m n' m' : ℕ}
    (c : Scheme E P (Fin n ⊕ Fin m) (Fin n' ⊕ Fin m')) :
    LRV.Formula (P ⊕ (((Fin n ⊕ Fin m) ⊕ (Fin n' ⊕ Fin m')) ⊕ Fin c.l)) :=
  let x := Sum.inr ∘ Sum.inl ∘ Sum.inl
  let y := Sum.inr ∘ Sum.inl ∘ Sum.inr
  let z := Sum.inr ∘ Sum.inr
  (sortedFormula n m).relabel x ⊓ (sortedFormula n' m').relabel y ⊓ (unitsFormula c.l).relabel z ⊓
    (functional c.forward).relabel (Sum.elim (Sum.elim Sum.inl (Sum.elim x z)) y) ⊓
    (functional c.reverse).relabel (Sum.elim (Sum.elim Sum.inl (Sum.elim y z)) x)

private theorem realize_ambientFormula {E : Language} {K P : Type} [LRV.Structure K]
    {n m n' m' : ℕ} (c : Scheme E P (Fin n ⊕ Fin m) (Fin n' ⊕ Fin m'))
    (p : P → K) (a : Fin n ⊕ Fin m → K) (b : Fin n' ⊕ Fin m' → K) (z : Fin c.l → K) :
    (ambientFormula c).Realize (Sum.elim p (Sum.elim (Sum.elim a b) z)) ↔
      (((IsSorted a ∧ IsSorted b) ∧ (∀ j, IsRVUnit (z j))) ∧
        (functional c.forward).Realize (Sum.elim (Sum.elim p (Sum.elim a z)) b)) ∧
        (functional c.reverse).Realize (Sum.elim (Sum.elim p (Sum.elim b z)) a) := by
  simp only [ambientFormula, Formula.realize_inf, Formula.realize_relabel, realize_sortedFormula,
    realize_unitsFormula, ← Function.comp_assoc, Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hf : Sum.elim p (Sum.elim (Sum.elim a b) z) ∘
      Sum.elim (Sum.elim Sum.inl (Sum.elim (Sum.inr ∘ Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inr)))
        (Sum.inr ∘ Sum.inl ∘ Sum.inr) = Sum.elim (Sum.elim p (Sum.elim a z)) b := by
    funext i
    rcases i with ((i | (i | i)) | i) <;> rfl
  have hr : Sum.elim p (Sum.elim (Sum.elim a b) z) ∘
      Sum.elim (Sum.elim Sum.inl (Sum.elim (Sum.inr ∘ Sum.inl ∘ Sum.inr) (Sum.inr ∘ Sum.inr)))
        (Sum.inr ∘ Sum.inl ∘ Sum.inl) = Sum.elim (Sum.elim p (Sum.elim b z)) a := by
    funext i
    rcases i with ((i | (i | i)) | i) <;> rfl
  simp only [← Function.comp_assoc] at hf hr
  rw [hf, hr]

private def coverFormula {E : Language} {P : Type} {n m n' m' : ℕ}
    (φ : (Expanded E).Formula ((P ⊕ (Fin n ⊕ Fin m)) ⊕ (Fin n' ⊕ Fin m')))
    (c : Scheme E P (Fin n ⊕ Fin m) (Fin n' ⊕ Fin m')) :
    (Expanded E).Formula (P ⊕ (Fin n ⊕ Fin m)) :=
  let x := Sum.inl ∘ Sum.inr
  let y := Sum.inr ∘ Sum.inl
  let z := Sum.inr ∘ Sum.inr
  let θ := (LHom.sumInl : LRV →ᴸ Expanded E).onFormula (qfFormula (ambientFormula c))
  ((φ.relabel (Sum.elim Sum.inl y)) ⊓
    ((functional c.label).relabel (Sum.elim Sum.inl z)) ⊓
    (θ.relabel (Sum.elim (Sum.inl ∘ Sum.inl) (Sum.elim (Sum.elim x y) z)))).iExs _

private theorem realize_coverFormula {E : Language} {K P : Type} [LRV.Structure K]
    [(Expanded E).Structure K] [(LHom.sumInl : LRV →ᴸ Expanded E).IsExpansionOn K]
    {n m n' m' : ℕ}
    (φ : (Expanded E).Formula ((P ⊕ (Fin n ⊕ Fin m)) ⊕ (Fin n' ⊕ Fin m')))
    (c : Scheme E P (Fin n ⊕ Fin m) (Fin n' ⊕ Fin m'))
    (p : P → K) (a : Fin n ⊕ Fin m → K) :
    (coverFormula φ c).Realize (Sum.elim p a) ↔
      ∃ (b : Fin n' ⊕ Fin m' → K) (z : Fin c.l → K),
        (φ.Realize (Sum.elim (Sum.elim p a) b) ∧
          (functional c.label).Realize (Sum.elim (Sum.elim p a) z)) ∧
        (qfFormula (ambientFormula c)).Realize (Sum.elim p (Sum.elim (Sum.elim a b) z)) := by
  simp only [coverFormula, Formula.realize_iExs, Formula.realize_inf, Formula.realize_relabel,
    LHom.realize_onFormula]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v ∘ Sum.inl, v ∘ Sum.inr, ?_⟩
    convert hv using 3 <;> funext i <;>
      first | (rcases i with (i | i) | i <;> rfl) | (rcases i with i | ((i | i) | i) <;> rfl)
  · rintro ⟨b, z, h⟩
    refine ⟨Sum.elim b z, ?_⟩
    convert h using 3 <;> funext i <;>
      first | (rcases i with (i | i) | i <;> rfl) | (rcases i with i | ((i | i) | i) <;> rfl)

private def joinedLabel {L : Language} {P A B : Type} [Finite B] {l k : ℕ}
    (φ : L.Formula ((P ⊕ A) ⊕ B)) (ε : L.Formula ((P ⊕ A) ⊕ Fin l))
    (ε' : L.Formula ((P ⊕ B) ⊕ Fin k)) : L.Formula ((P ⊕ A) ⊕ Fin (l + k)) :=
  ((φ.relabel (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr)) ⊓
    (ε.relabel (Sum.inl ∘ Sum.map id (Fin.castAdd k))) ⊓
    (ε'.relabel (Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl) Sum.inr)
      (Sum.inl ∘ Sum.inr ∘ Fin.natAdd l)))).iExs B

private theorem realize_joinedLabel {L : Language} {K P A B : Type} [L.Structure K] [Finite B]
    {l k : ℕ} (φ : L.Formula ((P ⊕ A) ⊕ B)) (ε : L.Formula ((P ⊕ A) ⊕ Fin l))
    (ε' : L.Formula ((P ⊕ B) ⊕ Fin k)) (p : P → K) (a : A → K) (z : Fin (l + k) → K) :
    (joinedLabel φ ε ε').Realize (Sum.elim (Sum.elim p a) z) ↔
    ∃ b : B → K,
      (φ.Realize (Sum.elim (Sum.elim p a) b) ∧
        ε.Realize (Sum.elim (Sum.elim p a) (z ∘ Fin.castAdd k))) ∧
      ε'.Realize (Sum.elim (Sum.elim p b) (z ∘ Fin.natAdd l)) := by
  simp only [joinedLabel, Formula.realize_iExs, Formula.realize_inf, Formula.realize_relabel]
  apply exists_congr
  intro b
  have hf : Sum.elim (Sum.elim (Sum.elim p a) z) b ∘
      Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr = Sum.elim (Sum.elim p a) b := by
    funext i
    cases i <;> rfl
  have hl : Sum.elim (Sum.elim (Sum.elim p a) z) b ∘
      (Sum.inl ∘ Sum.map id (Fin.castAdd k)) = Sum.elim (Sum.elim p a) (z ∘ Fin.castAdd k) := by
    funext i
    cases i <;> rfl
  have hr : Sum.elim (Sum.elim (Sum.elim p a) z) b ∘
      Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl) Sum.inr)
        (Sum.inl ∘ Sum.inr ∘ Fin.natAdd l) = Sum.elim (Sum.elim p b) (z ∘ Fin.natAdd l) := by
    funext i
    rcases i with (i | i) | i <;> rfl
  rw [hf, hl, hr]

private def extendLabel {P A B Z Z' : Type} (f : Z → Z')
    (φ : LRV.Formula ((P ⊕ (A ⊕ Z)) ⊕ B)) : LRV.Formula ((P ⊕ (A ⊕ Z')) ⊕ B) :=
  φ.relabel (Sum.map (Sum.map id (Sum.map id f)) id)

@[simp] private theorem realize_extendLabel {K P A B Z Z' : Type} [LRV.Structure K]
    (f : Z → Z') (φ : LRV.Formula ((P ⊕ (A ⊕ Z)) ⊕ B))
    (p : P → K) (a : A → K) (z : Z' → K) (b : B → K) :
    (extendLabel f φ).Realize (Sum.elim (Sum.elim p (Sum.elim a z)) b) ↔
    φ.Realize (Sum.elim (Sum.elim p (Sum.elim a (z ∘ f))) b) := by
  rw [extendLabel, Formula.realize_relabel]
  have he : Sum.elim (Sum.elim p (Sum.elim a z)) b ∘ Sum.map (Sum.map id (Sum.map id f)) id =
      Sum.elim (Sum.elim p (Sum.elim a (z ∘ f))) b := by
    funext i
    rcases i with (i | (i | i)) | i <;> rfl
  rw [he]

private def sortedGraph {E : Language} {P : Type} {n m n' m' : ℕ}
    (φ : (Expanded E).Formula ((P ⊕ (Fin n ⊕ Fin m)) ⊕ (Fin n' ⊕ Fin m'))) :
    (Expanded E).Formula ((P ⊕ (Fin n ⊕ Fin m)) ⊕ (Fin n' ⊕ Fin m')) :=
  let ι : LRV →ᴸ Expanded E := LHom.sumInl
  φ ⊓ (ι.onFormula (sortedFormula n m)).relabel (Sum.inl ∘ Sum.inr) ⊓
    (ι.onFormula (sortedFormula n' m')).relabel Sum.inr

private theorem realize_sortedGraph {E : Language} {K P : Type} [LRV.Structure K]
    [(Expanded E).Structure K] [(LHom.sumInl : LRV →ᴸ Expanded E).IsExpansionOn K]
    {n m n' m' : ℕ} (φ : (Expanded E).Formula ((P ⊕ (Fin n ⊕ Fin m)) ⊕ (Fin n' ⊕ Fin m')))
    (p : P → K) (a : Fin n ⊕ Fin m → K) (b : Fin n' ⊕ Fin m' → K) :
    (sortedGraph φ).Realize (Sum.elim (Sum.elim p a) b) ↔
      (φ.Realize (Sum.elim (Sum.elim p a) b) ∧ IsSorted a) ∧ IsSorted b := by
  simp only [sortedGraph, Formula.realize_inf, Formula.realize_relabel, LHom.realize_onFormula,
    realize_sortedFormula, ← Function.comp_assoc, Sum.elim_comp_inl, Sum.elim_comp_inr]

private theorem sorted_of_embedding {K U : Type} [LRV.Structure K] [LRV.Structure U]
    (f : K ↪[LRV] U) {n m : ℕ} (a : Fin n ⊕ Fin m → K) (ha : IsSorted a) :
    IsSorted (f ∘ a) := by
  refine ⟨fun i => (map_iVF f _).mpr (ha.1 i), fun j => ?_⟩
  have hr := f.map_rel Rel.memRV ![a (Sum.inr j)]
  have he : f ∘ ![a (Sum.inr j)] = ![f (a (Sum.inr j))] := by
    funext i
    fin_cases i
    rfl
  rw [he] at hr
  exact hr.mpr (ha.2 j)

private theorem label_at_point (h : Lemma33) {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := U)) (h00 : U ⊨ Axioms.ACVF00)
    (Mb : LRV.Substructure U) (hMb : Section3.IsHenselian Mb)
    {E : Language} [(Expanded E).Structure Mb] [(LHom.sumInl : LRV →ᴸ Expanded E).IsExpansionOn Mb]
    (hE : Mb ⊨ HenselianTheory.extraSortAxioms E) (S : LRV.Substructure U) (hS : S ≤ Mb)
    {P : Type} {n m n' m' : ℕ} (p : P → Mb)
    (hp : Set.range p = Subtype.val ⁻¹' (S : Set U))
    (φ : (Expanded E).Formula ((P ⊕ (Fin n ⊕ Fin m)) ⊕ (Fin n' ⊕ Fin m')))
    (a : Fin n ⊕ Fin m → Mb) (b : Fin n' ⊕ Fin m' → Mb)
    (hab : (partialBij (sortedGraph φ)).Realize (Sum.elim (Sum.elim p a) b)) :
    ∃ c : Scheme E P (Fin n ⊕ Fin m) (Fin n' ⊕ Fin m'),
      (coverFormula (sortedGraph φ) c).Realize (Sum.elim p a) := by
  let ψ := sortedGraph φ
  obtain ⟨ht, hforward, hreverse⟩ := (realize_partialBij ψ p a b).mp hab
  have hsort := (realize_sortedGraph φ p a b).mp ht
  have hba : ∀ b', ψ.Realize (Sum.elim (Sum.elim p a) b') ↔ b' = b :=
    fun b' => ⟨hforward b', fun he => he.symm ▸ ht⟩
  have hab' : ∀ a', (ψ.relabel swapGraph).Realize (Sum.elim (Sum.elim p b) a') ↔ a' = a :=
    fun a' => (realize_swapGraph ψ p a' b).trans
      ⟨hreverse a', fun he => he.symm ▸ ht⟩
  obtain ⟨l, e, he, ⟨ε, hε⟩, ⟨g, hg⟩⟩ :=
    point_label h hc h00 Mb hMb hE S hS p hp a b (singleton_of_relation p a b ψ hba)
  obtain ⟨k, e', he', ⟨ε', hε'⟩, ⟨g', hg'⟩⟩ :=
    point_label h hc h00 Mb hMb hE S hS p hp b a
      (singleton_of_relation p b a (ψ.relabel swapGraph) hab')
  let c : Scheme E P (Fin n ⊕ Fin m) (Fin n' ⊕ Fin m') :=
    ⟨l + k, joinedLabel ψ ε ε', extendLabel (Fin.castAdd k) g, extendLabel (Fin.natAdd l) g'⟩
  let z := Fin.append e e'
  have hz₁ : z ∘ Fin.castAdd k = e := by funext i; simp [z]
  have hz₂ : z ∘ Fin.natAdd l = e' := by funext i; simp [z]
  refine ⟨c, (realize_coverFormula ψ c p a).mpr ⟨b, z, ⟨ht, ?_⟩, ?_⟩⟩
  · apply (realize_functional c.label (Sum.elim p a) z).mpr
    change (joinedLabel ψ ε ε').Realize _ ∧ ∀ z', (joinedLabel ψ ε ε').Realize _ → z' = z
    refine ⟨(realize_joinedLabel ψ ε ε' p a z).mpr
      ⟨b, ⟨ht, (hε _).mpr hz₁⟩, (hε' _).mpr hz₂⟩, ?_⟩
    intro z' hz'
    obtain ⟨b', ⟨hb', ha'⟩, hb''⟩ := (realize_joinedLabel ψ ε ε' p a z').mp hz'
    have hbb := hforward b' hb'
    subst b'
    have h₁ := (hε _).mp ha'
    have h₂ := (hε' _).mp hb''
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · exact (congrFun h₁ i).trans (congrFun hz₁ i).symm
    · exact (congrFun h₂ i).trans (congrFun hz₂ i).symm
  · apply (realize_qf (qfFormula_isQF (ambientFormula c)) Mb.subtype _).mp
    rw [Sum.comp_elim, Sum.comp_elim, Sum.comp_elim]
    apply (realize_qfFormula hc _ _).mpr
    apply (realize_ambientFormula c _ _ _ _).mpr
    have hu : ∀ i, IsRVUnit (z i : U) := by
      intro i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simpa [z] using he i
      · simpa [z] using he' i
    refine ⟨⟨⟨⟨sorted_of_embedding Mb.subtype a hsort.1.2,
      sorted_of_embedding Mb.subtype b hsort.2⟩, hu⟩, ?_⟩, ?_⟩
    · have hzU : (Mb.subtype ∘ z) ∘ Fin.castAdd k = Subtype.val ∘ e := by
        funext i
        exact congrArg Subtype.val (congrFun hz₁ i)
      rw [realize_functional]
      change (extendLabel (Fin.castAdd k) g).Realize _ ∧
        ∀ y, (extendLabel (Fin.castAdd k) g).Realize _ → y = _
      simp only [realize_extendLabel, hzU]
      exact ⟨(hg _).mpr rfl, fun y hy => (hg y).mp hy⟩
    · have hzU : (Mb.subtype ∘ z) ∘ Fin.natAdd l = Subtype.val ∘ e' := by
        funext i
        exact congrArg Subtype.val (congrFun hz₂ i)
      rw [realize_functional]
      change (extendLabel (Fin.natAdd l) g').Realize _ ∧
        ∀ y, (extendLabel (Fin.natAdd l) g').Realize _ → y = _
      simp only [realize_extendLabel, hzU]
      exact ⟨(hg' _).mpr rfl, fun y hy => (hg' y).mp hy⟩


/-- A graph in the ambient field, with a single shared RV label. -/
private def ambientGraph {E : Language} {P U : Type} [LRV.Structure U]
    {n m n' m' : ℕ} (c : Scheme E P (Fin n ⊕ Fin m) (Fin n' ⊕ Fin m')) (p : P → U) :
    Set ((((Fin n ⊕ Fin m) ⊕ Fin c.l) ⊕ ((Fin n' ⊕ Fin m') ⊕ Fin c.l)) → U) :=
  {w | (ambientFormula c).Realize (Sum.elim p
      (Sum.elim (Sum.elim (w ∘ Sum.inl ∘ Sum.inl) (w ∘ Sum.inr ∘ Sum.inl))
        (w ∘ Sum.inl ∘ Sum.inr))) ∧
    (w ∘ Sum.inr ∘ Sum.inr) = (w ∘ Sum.inl ∘ Sum.inr)}

private theorem mem_ambientGraph {E : Language} {P U : Type} [LRV.Structure U]
    {n m n' m' : ℕ} (c : Scheme E P (Fin n ⊕ Fin m) (Fin n' ⊕ Fin m')) (p : P → U)
    (a : Fin n ⊕ Fin m → U) (b : Fin n' ⊕ Fin m' → U) (z z' : Fin c.l → U) :
    Sum.elim (Sum.elim a z) (Sum.elim b z') ∈ ambientGraph c p ↔
      (ambientFormula c).Realize (Sum.elim p (Sum.elim (Sum.elim a b) z)) ∧ z' = z :=
  Iff.rfl

private theorem definable_ambientGraph {E : Language} {P U : Type} [LRV.Structure U]
    {n m n' m' : ℕ} (c : Scheme E P (Fin n ⊕ Fin m) (Fin n' ⊕ Fin m')) (p : P → U) :
    (Set.range p).Definable LRV (ambientGraph c p) := by
  apply (definable_with_params p _).mpr
  let pick : (((Fin n ⊕ Fin m) ⊕ (Fin n' ⊕ Fin m')) ⊕ Fin c.l) →
      (((Fin n ⊕ Fin m) ⊕ Fin c.l) ⊕ ((Fin n' ⊕ Fin m') ⊕ Fin c.l)) :=
    Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inl)) (Sum.inl ∘ Sum.inr)
  refine ⟨(ambientFormula c).relabel (Sum.map id pick) ⊓
    (tupleEqual (Sum.inr ∘ Sum.inr) (Sum.inl ∘ Sum.inr)).relabel Sum.inr, ?_⟩
  intro w
  rw [Formula.realize_inf, Formula.realize_relabel, Formula.realize_relabel, realize_tupleEqual]
  have he : Sum.elim p w ∘ Sum.map id pick = Sum.elim p
      (Sum.elim (Sum.elim (w ∘ Sum.inl ∘ Sum.inl) (w ∘ Sum.inr ∘ Sum.inl))
        (w ∘ Sum.inl ∘ Sum.inr)) := by
    funext i
    rcases i with i | ((i | i) | i) <;> rfl
  rw [he]
  rfl

private theorem ambientGraph_commutes {E : Language} {P U : Type} [LRV.Structure U]
    {n m n' m' : ℕ} (c : Scheme E P (Fin n ⊕ Fin m) (Fin n' ⊕ Fin m')) (p : P → U) :
    IsCommutingBijGraph (ambientGraph c p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    have hw' := (realize_ambientFormula c p _ _ _).mp hw.1
    exact ⟨hw'.1.1.1.1, fun i => (hw'.1.1.2 i).1, hw'.1.1.1.2, congrFun hw.2⟩
  · intro u v v' h₁ h₂
    let a := u ∘ Sum.inl
    let z := u ∘ Sum.inr
    let b := v ∘ Sum.inl
    let b' := v' ∘ Sum.inl
    have h₁' := (realize_ambientFormula c p a b z).mp h₁.1
    have h₂' := (realize_ambientFormula c p a b' z).mp h₂.1
    have hb := (realize_functional c.forward _ b).mp h₁'.1.2
    have hb' := (realize_functional c.forward _ b').mp h₂'.1.2
    funext i
    cases i with
    | inl i => exact congrFun (hb.2 b' hb'.1).symm i
    | inr i => exact congrFun (h₁.2.trans h₂.2.symm) i
  · intro u u' v h₁ h₂
    let a := u ∘ Sum.inl
    let a' := u' ∘ Sum.inl
    let z := u ∘ Sum.inr
    let z' := u' ∘ Sum.inr
    let b := v ∘ Sum.inl
    have hz : z = z' := h₁.2.symm.trans h₂.2
    have h₁' := (realize_ambientFormula c p a b z).mp h₁.1
    have h₂' := (realize_ambientFormula c p a' b z').mp h₂.1
    have ha := (realize_functional c.reverse _ a).mp h₁'.2
    have ha' := (realize_functional c.reverse _ a').mp (hz.symm ▸ h₂'.2)
    funext i
    cases i with
    | inl i => exact congrFun (ha.2 a' ha'.1).symm i
    | inr i => exact congrFun hz i

private theorem cover_in_extension (h : Lemma33) {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF]
    (Mb : LRV.Substructure U) {E : Language} [(Expanded E).Structure Mb]
    [(LHom.sumInl : LRV →ᴸ Expanded E).IsExpansionOn Mb]
    (hMb : Mb ⊨ HenselianTheory.canonicalHen00) (hE : Mb ⊨ HenselianTheory.extraSortAxioms E)
    (S : LRV.Substructure U)
    {n m n' m' : ℕ} (χ : (Expanded E).Formula (S ⊕ (Fin n ⊕ Fin m)))
    (φ : (Expanded E).Formula ((S ⊕ (Fin n ⊕ Fin m)) ⊕ (Fin n' ⊕ Fin m')))
    (p : S → Mb) (hp : ∀ s, (p s : U) = s.val)
    (hF : ∀ a : Fin n ⊕ Fin m → Mb, χ.Realize (Sum.elim p a) →
      ∃ b : Fin n' ⊕ Fin m' → Mb,
        (partialBij (sortedGraph φ)).Realize (Sum.elim (Sum.elim p a) b))
    (N : Type) [(Expanded E).Structure N] (j : Mb ↪ₑ[Expanded E] N)
    (a : Fin n ⊕ Fin m → N) (ha : χ.Realize (Sum.elim (j ∘ p) a)) :
    ∃ c, (coverFormula (sortedGraph φ) c).Realize (Sum.elim (j ∘ p) a) := by
  let ι : LRV →ᴸ Expanded E := LHom.sumInl
  let : LRV.Structure N := ι.reduct N
  let j₀ := reduct_elementary ι j
  have hN := (j₀.theory_model_iff _).mp hMb
  have hEN := (j.theory_model_iff _).mp hE
  obtain ⟨V, _, _, f, hc, h00, hf⟩ := henselian_envelope hN
  let M' := f.toHom.range
  let laws := ExtraSortSemantics.laws_of_model hEN
  let := ExpandedImages.extraStructure f laws
  let : (Expanded E).Structure M' := CommonEnvelopeComparison.expandedStructure (E := E) M'
  have : ι.IsExpansionOn M' := by
    change (LHom.sumInl : LRV →ᴸ Expanded E).IsExpansionOn M'
    exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  let g := (ExpandedImages.expandedEquiv f laws).toElementaryEmbedding
  let f₀ := (f.comp j₀.toEmbedding).toHom
  let S' := (S.comap Mb.subtype.toHom).map f₀
  have hS' : S' ≤ M' := by
    rintro _ ⟨x, _, rfl⟩
    exact ⟨j₀ x, rfl⟩
  let p' := g ∘ (j ∘ p)
  have hp' : Set.range p' = Subtype.val ⁻¹' (S' : Set V) := by
    ext x
    constructor
    · rintro ⟨s, rfl⟩
      refine ⟨p s, ?_, rfl⟩
      change (p s : U) ∈ S
      rw [hp s]
      exact s.property
    · rintro ⟨y, hy, hxy⟩
      have hy' : (y : U) ∈ S := hy
      refine ⟨⟨y, hy'⟩, Subtype.ext ?_⟩
      change f (j₀ (p ⟨y, hy'⟩)) = x.val
      rw [show p ⟨y, hy'⟩ = y from Subtype.ext (hp ⟨y, hy'⟩)]
      exact hxy
  obtain ⟨b, hb⟩ := transfer_graph j p χ (sortedGraph φ) hF a ha
  have hb' : (partialBij (sortedGraph φ)).Realize
      (Sum.elim (Sum.elim p' (g ∘ a)) (g ∘ b)) := by
    simpa only [Sum.comp_elim, p'] using
      (g.map_formula (partialBij (sortedGraph φ)) _).mpr hb
  have hEM' := (g.theory_model_iff _).mp hEN
  obtain ⟨c, hcover⟩ := label_at_point h hc h00 M' hf hEM' S' hS' p' hp' φ (g ∘ a) (g ∘ b) hb'
  exact ⟨c, (g.map_formula (coverFormula (sortedGraph φ) c) (Sum.elim (j ∘ p) a)).mp
    (by simpa only [Sum.comp_elim, p'] using hcover)⟩


/-- Proposition 3.5 follows from the RV parameters supplied by Lemma 3.3. -/
theorem prop35_of_lemma33 (h : Lemma33) : Prop35 := by
  classical
  intro U _ _ hc h00 Mb hMb E _ _ hE S hSM n m n' m' X Y hX hY dX _ F hF dF
  let A := Fin n ⊕ Fin m
  let B := Fin n' ⊕ Fin m'
  let p : S → Mb := fun s => ⟨s.val, hSM s.property⟩
  have hp : Set.range p = Subtype.val ⁻¹' (S : Set U) := by
    ext x
    exact ⟨by rintro ⟨s, rfl⟩; exact s.property,
      fun hx => ⟨⟨x.val, hx⟩, rfl⟩⟩
  let pU : S → U := Subtype.val ∘ p
  have hpU : Set.range pU = (S : Set U) := by
    exact Subtype.range_coe
  rw [← hp] at dX dF
  obtain ⟨χ, hχ⟩ := (definable_with_params p X).mp dX
  obtain ⟨φ₀, hφ₀⟩ := (definable_with_params p _).mp dF
  let φ : (Expanded E).Formula ((S ⊕ A) ⊕ B) := φ₀.relabel (Sum.elim (Sum.inl ∘ Sum.inl)
    (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr))
  have hφ (a : A → Mb) (b : B → Mb) :
      φ.Realize (Sum.elim (Sum.elim p a) b) ↔ a ∈ X ∧ b = F a := by
    dsimp only [φ]
    rw [Formula.realize_relabel]
    have he : Sum.elim (Sum.elim p a) b ∘
        Sum.elim (Sum.inl ∘ Sum.inl) (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr) =
        Sum.elim p (Sum.elim a b) := by
      funext i
      rcases i with i | (i | i) <;> rfl
    rw [he]
    exact (hφ₀ (Sum.elim a b)).symm
  have hfull (a : A → Mb) (ha : χ.Realize (Sum.elim p a)) :
      ∃ b : B → Mb, (partialBij (sortedGraph φ)).Realize (Sum.elim (Sum.elim p a) b) := by
    have hxa := (hχ a).mpr ha
    refine ⟨F a, (realize_partialBij (sortedGraph φ) p a (F a)).mpr ⟨?_, ?_, ?_⟩⟩
    · exact (realize_sortedGraph φ p a (F a)).mpr
        ⟨⟨(hφ a (F a)).mpr ⟨hxa, rfl⟩, hX a hxa⟩, hY (F a) (hF.mapsTo hxa)⟩
    · intro b hb
      exact ((hφ a b).mp ((realize_sortedGraph φ p a b).mp hb).1.1).2
    · intro a' ha'
      obtain ⟨hxa', he⟩ := (hφ a' (F a)).mp ((realize_sortedGraph φ p a' (F a)).mp ha').1.1
      exact hF.injOn hxa' hxa he.symm
  let zero : Mb := ⟨Structure.funMap (L := LRV) Fn.vfZero Fin.elim0,
    Mb.fun_mem Fn.vfZero Fin.elim0 (fun i => i.elim0)⟩
  have : Nonempty Mb := ⟨zero⟩
  let ψ := sortedGraph φ
  obtain ⟨t, ht⟩ := finite_cover p χ (coverFormula ψ)
    (cover_in_extension h Mb (henselian_model hc h00 Mb hMb) hE S χ φ p (fun _ => rfl) hfull)
  let r := Fintype.card (↥t)
  let e : Fin r ≃ ↥t := (Fintype.equivFin (↥t)).symm
  let c : Fin r → Scheme E S A B := fun i => (e i).val
  let D : Fin r → Set (A → Mb) := fun i => {a | (coverFormula ψ (c i)).Realize (Sum.elim p a)}
  let Xi : Fin r → Set (A → Mb) := fun i =>
    (X ∩ D i) \ ⋃ j : {j : Fin r // j < i}, D j.val
  have hXi (i : Fin r) : (Set.range p).Definable (Expanded E) (Xi i) := by
    have hD (j : Fin r) : (Set.range p).Definable (Expanded E) (D j) :=
      (definable_with_params p _).mpr ⟨coverFormula ψ (c j), fun _ => Iff.rfl⟩
    exact (dX.inter (hD i)).sdiff (Set.definable_iUnion_of_finite fun j => hD j.val)
  have hpartition (a : A → Mb) (ha : a ∈ X) : ∃! i, a ∈ Xi i := by
    obtain ⟨sc, hsc, hD⟩ := ht a ((hχ a).mp ha)
    let candidates := Finset.univ.filter (fun i : Fin r => a ∈ D i)
    have hne : candidates.Nonempty := by
      refine ⟨e.symm ⟨sc, hsc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      change (coverFormula ψ (e (e.symm ⟨sc, hsc⟩)).val).Realize _
      rw [e.apply_symm_apply]
      exact hD
    let i := candidates.min' hne
    have hi : a ∈ D i := (Finset.mem_filter.mp (candidates.min'_mem hne)).2
    have hmin (j : Fin r) (hj : a ∈ D j) : i ≤ j :=
      candidates.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
    refine ⟨i, ⟨⟨ha, hi⟩, ?_⟩, ?_⟩
    · intro hi'
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hi'
      exact (not_lt_of_ge (hmin j.val hj)) j.property
    · intro j hj
      apply le_antisymm ?_ (hmin j hj.1.2)
      exact le_of_not_gt fun hij => hj.2 (Set.mem_iUnion.mpr ⟨⟨i, hij⟩, hi⟩)
  have witness (i : Fin r) (a : A → Mb) (ha : a ∈ Xi i) :
      ∃ z : Fin (c i).l → Mb, (functional (c i).label).Realize (Sum.elim (Sum.elim p a) z) ∧
        (ambientFormula (c i)).Realize (Sum.elim pU (Sum.elim
          (Sum.elim (Subtype.val ∘ a) (Subtype.val ∘ F a)) (Subtype.val ∘ z))) := by
    obtain ⟨b, z, ⟨hb, hz⟩, hq⟩ := (realize_coverFormula ψ (c i) p a).mp ha.1.2
    have hbF := ((hφ a b).mp ((realize_sortedGraph φ p a b).mp hb).1.1).2
    subst b
    refine ⟨z, hz, (realize_qfFormula hc _ _).mp ?_⟩
    have he : Mb.subtype ∘ Sum.elim p (Sum.elim (Sum.elim a (F a)) z) =
        Sum.elim pU (Sum.elim (Sum.elim (Subtype.val ∘ a) (Subtype.val ∘ F a))
          (Subtype.val ∘ z)) := by
      funext j
      rcases j with j | ((j | j) | j) <;> rfl
    rw [← he]
    exact (realize_qf (qfFormula_isQF (ambientFormula (c i))) Mb.subtype _).mpr hq
  let ε (i : Fin r) (a : A → Mb) : Fin (c i).l → Mb :=
    if ha : a ∈ Xi i then (witness i a ha).choose else fun _ => zero
  have hε (i : Fin r) (a : A → Mb) (ha : a ∈ Xi i) :
      (functional (c i).label).Realize (Sum.elim (Sum.elim p a) (ε i a)) ∧
        (ambientFormula (c i)).Realize (Sum.elim pU (Sum.elim
          (Sum.elim (Subtype.val ∘ a) (Subtype.val ∘ F a)) (Subtype.val ∘ ε i a))) := by
    rw [show ε i a = (witness i a ha).choose from dite_eq_left ha]
    exact (witness i a ha).choose_spec
  let G (i : Fin r) := ambientGraph (c i) pU
  refine ⟨r, Xi, fun i => (c i).l, ε, G, fun i a ha => ha.1.1, hpartition,
    fun i => hp ▸ hXi i, ?_, ?_, fun i => hpU ▸ definable_ambientGraph (c i) pU,
    fun i => ambientGraph_commutes (c i) pU, ?_⟩
  · intro i a ha
    exact ((realize_ambientFormula (c i) pU _ _ _).mp (hε i a ha).2).1.1.2
  · intro i
    rw [← hp]
    let Z := Fin (c i).l
    let R : Set ((A ⊕ Z) → Mb) := {w |
      (functional (c i).label).Realize (Sum.elim (Sum.elim p (w ∘ Sum.inl)) (w ∘ Sum.inr))}
    have hR : (Set.range p).Definable (Expanded E) R := by
      apply (definable_with_params p R).mpr
      refine ⟨(functional (c i).label).relabel
        (Sum.elim (Sum.map id Sum.inl) (Sum.inr ∘ Sum.inr)), fun w => ?_⟩
      rw [Formula.realize_relabel]
      have he : Sum.elim p w ∘ Sum.elim (Sum.map id Sum.inl) (Sum.inr ∘ Sum.inr) =
          Sum.elim (Sum.elim p (w ∘ Sum.inl)) (w ∘ Sum.inr) := by
        funext x
        rcases x with (x | x) | x <;> rfl
      rw [he]
      rfl
    have hdef := ((hXi i).preimage_comp (Sum.inl : A → A ⊕ Z)).inter hR
    convert hdef using 1
    ext w
    change (_ ∧ w ∘ Sum.inr = ε i (w ∘ Sum.inl)) ↔
      (w ∘ Sum.inl ∈ Xi i ∧ w ∈ R)
    apply and_congr_right
    intro hw
    have hl := (realize_functional (c i).label _ _).mp (hε i _ hw).1
    constructor
    · intro he
      change (functional (c i).label).Realize
        (Sum.elim (Sum.elim p (w ∘ Sum.inl)) (w ∘ Sum.inr))
      rw [he]
      exact (hε i _ hw).1
    · intro hR
      exact hl.2 _ ((realize_functional (c i).label _ _).mp hR).1
  · intro i a ha
    exact (mem_ambientGraph (c i) pU _ _ _ _).mpr ⟨(hε i a ha).2, rfl⟩

end SpecializingHK.PaperII.Section3
