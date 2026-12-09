import SpecializingHK.PaperI.Section4.VolEv
import SpecializingHK.PaperI.Section4.Transfer
import «section 2».RVUnionDimension

/-!
# The Jacobian sentence after Corollary 4.15

Sorted unique-existence certificates transfer the graphs of the map, the Jacobian,
and the form presentations by Fact 3.2 and Lemma 4.6 (1). Clearing the positive
denominators expresses (2.1) by equality of two RV valuations. Corollary 4.16 gives
the null exceptional fibres.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open DiamondIntegral.Section3
open ACVFQE.Models.ConcreteValued

namespace SpecializingHK.PaperI.Section4

open SpecializingHK.PaperI.Section2

/-! ## Formulas for graphs and presentation values -/

private abbrev SortedTuple (K : Type) [LRV.Structure K] (n m : ℕ) :=
  {s : Fin n ⊕ Fin m → K // IsSorted s}

private def modelTuple (M : Type) [LRV.Structure M] (n m : ℕ) :
    DiamondIntegral.Section2.Mixed M n m ≃ SortedTuple M n m where
  toFun a := ⟨mixedValues a, fun i => (a.1 i).property, fun j => (a.2 j).property⟩
  invFun s := (fun i => ⟨s.val (.inl i), s.property.1 i⟩,
    fun j => ⟨s.val (.inr j), s.property.2 j⟩)
  left_inv _ := rfl
  right_inv s := Subtype.ext (funext (fun i => show mixedValues _ i = s.val i from
    Sum.casesOn i (fun _ => rfl) (fun _ => rfl)))

private def localTuple (L : PointedLocalField) (n m : ℕ) :
    ((Fin n → L.carrier) × (Fin m → L.RV)) ≃ SortedTuple L.K n m :=
  Equiv.ofBijective (fun a => ⟨L.assign a.1 a.2,
    (PointedLocalField.isSorted_iff L _).mpr ⟨a.1, a.2, rfl⟩⟩) (by
    constructor
    · intro a b h
      exact Prod.ext (funext fun i => Sum.inl.inj (congrArg (fun s => s.val (.inl i)) h))
        (funext fun j => Sum.inr.inj (congrArg (fun s => s.val (.inr j)) h))
    · intro s
      obtain ⟨x, t, h⟩ := (PointedLocalField.isSorted_iff L _).mp s.property
      exact ⟨(x, t), Subtype.ext h.symm⟩)

private def scalarTuple (V T : Type) : V ≃ (Fin 1 → V) × (Fin 0 → T) where
  toFun j := (fun _ => j, Fin.elim0)
  invFun a := a.1 0
  left_inv _ := rfl
  right_inv a := Prod.ext (funext fun i => congrArg a.1 (Fin.eq_zero i).symm)
    (Subsingleton.elim _ _)

private def rvTuple (V T : Type) (r : ℕ) : (Fin r → T) ≃ (Fin 0 → V) × (Fin r → T) where
  toFun w := (Fin.elim0, w)
  invFun a := a.2
  left_inv _ := rfl
  right_inv _ := Prod.ext (Subsingleton.elim _ _) rfl

private theorem holds_relabel {K α β : Type} [LRV.Structure K] {pt : K}
    (φ : LRVpt.Formula α) (f : α → β) (s : β → K) :
    Holds pt (φ.relabel f) s ↔ Holds pt φ (s ∘ f) :=
  Formula.realize_relabel

private theorem holds_inf {K α : Type} [LRV.Structure K] {pt : K}
    {φ ψ : LRVpt.Formula α} {a : α → K} :
    Holds pt (φ ⊓ ψ) a ↔ Holds pt φ a ∧ Holds pt ψ a :=
  Formula.realize_inf

private theorem isQF_iInf {α : Type} {r : ℕ} (φ : Fin r → LRVpt.Formula α)
    (h : ∀ i, (φ i).IsQF) : (Formula.iInf φ).IsQF := by
  have aux (xs : List (Fin r)) : ((xs.map φ).foldr (· ⊓ ·) ⊤).IsQF := by
    induction xs with
    | nil => exact BoundedFormula.IsQF.top
    | cons i xs ih => exact (h i).inf ih
  exact aux _

/-- The graph has exactly one sorted output, and that output satisfies the predicate. -/
private def functionSpec {α : Type} {n m : ℕ}
    (G P : LRVpt.Formula (α ⊕ (Fin n ⊕ Fin m))) : LRVpt.Formula α :=
  exUniqueT G ⊓ allT (G.imp P)

private theorem functionSpec_downward {α : Type} {n m : ℕ}
    {G P : LRVpt.Formula (α ⊕ (Fin n ⊕ Fin m))} (hG : G.IsQF) (hP : Downward P) :
    Downward (functionSpec G P) :=
  (downward_exUniqueT hG).inf (Downward.imp_of_isQF hG hP).allT

private theorem holds_functionSpec {K α T : Type} [LRV.Structure K] {n m : ℕ} (pt : K)
    (a : α → K) (e : T ≃ SortedTuple K n m)
    (G P : LRVpt.Formula (α ⊕ (Fin n ⊕ Fin m))) :
    Holds pt (functionSpec G P) a ↔
      ∃ y : T, (∀ z : T, Holds pt G (Sum.elim a (e z).val) ↔ z = y) ∧
        Holds pt P (Sum.elim a (e y).val) := by
  rw [functionSpec, holds_inf, holds_exUniqueT, holds_allT]
  constructor
  · rintro ⟨hu, hp⟩
    obtain ⟨y, hy, hyu⟩ := e.existsUnique_congr_right.symm.mp hu
    refine ⟨y, fun z => ⟨hyu z, fun hz => hz.symm ▸ hy⟩, ?_⟩
    exact Formula.realize_imp.mp (hp (e y).val (e y).property) hy
  · rintro ⟨y, hy, hp⟩
    refine ⟨e.existsUnique_congr_right.mp ⟨y, (hy y).mpr rfl, fun z => (hy z).mp⟩, ?_⟩
    intro z hs
    apply Formula.realize_imp.mpr
    obtain ⟨v, hv⟩ := e.surjective ⟨z, hs⟩
    have hz : z = (e v).val := (congrArg Subtype.val hv).symm
    rw [hz]
    exact fun hg => ((hy v).mp hg).symm ▸ hp

private def formGraph {α β : Type} (ω : FormCode α) (f : α → β) :
    LRVpt.Formula (β ⊕ (Fin 0 ⊕ Fin ω.r)) :=
  Formula.iInf fun i : Fin ω.r =>
    (ω.pres i).graph.relabel (Sum.elim (Sum.inl ∘ f) fun _ => .inr (.inr i))

private theorem formGraph_isQF {α β : Type} {ω : FormCode α} (h : ω.IsQF) (f : α → β) :
    (formGraph ω f).IsQF :=
  isQF_iInf _ fun i => isQF_relabel (h i) _

private theorem holds_formGraph {K α β : Type} [LRV.Structure K] (pt : K) (ω : FormCode α)
    (f : α → β) (a : β → K) (w : Fin ω.r → K) :
    Holds pt (formGraph ω f) (Sum.elim a (Sum.elim Fin.elim0 w)) ↔
      ∀ i, Holds pt (ω.pres i).graph (Sum.elim (a ∘ f) (fun _ => w i)) := by
  unfold formGraph
  refine (Formula.realize_iInf (M := Section2.Pointed K pt)).trans ?_
  refine forall_congr' fun i => (holds_relabel (pt := pt) (ω.pres i).graph _ _).trans ?_
  exact Iff.of_eq (congrArg (Holds pt (ω.pres i).graph)
    (funext fun j => Sum.casesOn j (fun _ => rfl) (fun _ => rfl)))

private def nonzeroRV {α : Type} (t : LRVpt.Term α) : LRVpt.Formula α :=
  ∼(t.equal PtTerm.rvZero)

private theorem nonzeroRV_isQF {α : Type} (t : LRVpt.Term α) : (nonzeroRV t).IsQF :=
  (BoundedFormula.IsAtomic.equal _ _).isQF.not

private theorem holds_nonzeroRV {K α : Type} [LRV.Structure K] (pt : K) (a : α → K)
    (t : LRVpt.Term α) :
    Holds pt (nonzeroRV t) a ↔ t.realize (M := Section2.Pointed K pt) a ≠ iRVZero := by
  rw [nonzeroRV]
  refine Formula.realize_not.trans (not_congr (Formula.realize_equal.trans ?_))
  have hz : PtTerm.rvZero.realize (M := Section2.Pointed K pt) a = iRVZero :=
    (Term.realize_func (L := LRVpt) (M := Section2.Pointed K pt) (Section2.Pointed.mk pt ∘ a)
      (Sum.inl Fn.rvZero) Fin.elim0).trans
      (congrArg (Structure.funMap (L := LRV) (M := K) Fn.rvZero) (Subsingleton.elim _ _))
  rw [hz]

private theorem realize_rv {K α : Type} [LRV.Structure K] (pt : K) (a : α → K) (t : LRVpt.Term α) :
    (PtTerm.rv t).realize (M := Section2.Pointed K pt) a = iRv (t.realize (M := Section2.Pointed K pt) a) :=
  Term.realize_functions_apply₁ (L := LRVpt) (f := Sum.inl Fn.rvMap)

private def finiteWitnesses {α : Type} (r : ℕ) : LRVpt.Formula (α ⊕ (Fin 0 ⊕ Fin r)) :=
  Formula.iInf fun i : Fin r => nonzeroRV (Term.var (.inr (.inr i)))

private theorem finiteWitnesses_isQF {α : Type} (r : ℕ) : (finiteWitnesses (α := α) r).IsQF :=
  isQF_iInf _ fun _ => nonzeroRV_isQF _

private theorem holds_finiteWitnesses {K α : Type} [LRV.Structure K] (pt : K) (a : α → K)
    {r : ℕ} (w : Fin r → K) :
    Holds pt (finiteWitnesses r) (Sum.elim a (Sum.elim Fin.elim0 w)) ↔ ∀ i, w i ≠ iRVZero := by
  unfold finiteWitnesses
  refine (Formula.realize_iInf (M := Section2.Pointed K pt)).trans ?_
  exact forall_congr' fun _ => holds_nonzeroRV _ _ _

/-! ## The weight equation with denominators cleared -/

private def rvMul {α : Type} (t u : LRVpt.Term α) : LRVpt.Term α :=
  Term.func (Sum.inl Fn.rvMul) ![t, u]

private def rvPow {α : Type} (t : LRVpt.Term α) : ℕ → LRVpt.Term α
  | 0 => PtTerm.rvOne
  | n + 1 => rvMul (rvPow t n) t

private def rvProd {α : Type} : (r : ℕ) → (Fin r → LRVpt.Term α) → LRVpt.Term α
  | 0, _ => PtTerm.rvOne
  | r + 1, t => rvMul (t 0) (rvProd r (t ∘ Fin.succ))

/-- The operations used to interpret RV monomials. -/
private structure RVEncoding (K T : Type) [LRV.Structure K] [CommMonoid T] where
  enc : T → K
  one : enc 1 = iRVOne
  mul (x y : T) : enc (x * y) = iRVMul (enc x) (enc y)

section RVTerms

variable {K T α : Type} [LRV.Structure K] [CommMonoid T] (E : RVEncoding K T) (pt : K)

private theorem realize_rvOne (a : α → K) :
    PtTerm.rvOne.realize (M := Section2.Pointed K pt) a = E.enc 1 := by
  rw [E.one]
  exact (Term.realize_func (L := LRVpt) (M := Section2.Pointed K pt) (Section2.Pointed.mk pt ∘ a)
    (Sum.inl Fn.rvOne) Fin.elim0).trans
    (congrArg (Structure.funMap (L := LRV) (M := K) Fn.rvOne) (Subsingleton.elim _ _))

private theorem realize_rvMul (a : α → K) (t u : LRVpt.Term α) {x y : T}
    (ht : t.realize (M := Section2.Pointed K pt) a = E.enc x)
    (hu : u.realize (M := Section2.Pointed K pt) a = E.enc y) :
    (rvMul t u).realize (M := Section2.Pointed K pt) a = E.enc (x * y) := by
  have h := Term.realize_functions_apply₂ (L := LRVpt) (M := Section2.Pointed K pt) (f := Sum.inl Fn.rvMul)
    (t₁ := t) (t₂ := u) (v := a)
  change (rvMul t u).realize (M := Section2.Pointed K pt) a =
    iRVMul (t.realize (M := Section2.Pointed K pt) a) (u.realize (M := Section2.Pointed K pt) a) at h
  exact h.trans (by rw [ht, hu]; exact (E.mul _ _).symm)

private theorem realize_rvPow (a : α → K) (t : LRVpt.Term α) {x : T}
    (ht : t.realize (M := Section2.Pointed K pt) a = E.enc x) (n : ℕ) :
    (rvPow t n).realize (M := Section2.Pointed K pt) a = E.enc (x ^ n) := by
  induction n with
  | zero => exact (realize_rvOne E pt a).trans (congrArg E.enc (pow_zero x).symm)
  | succ n ih =>
    rw [rvPow, pow_succ]
    exact realize_rvMul E pt a _ _ ih ht

private theorem realize_rvProd (a : α → K) {r : ℕ} (t : Fin r → LRVpt.Term α) (x : Fin r → T)
    (ht : ∀ i, (t i).realize (M := Section2.Pointed K pt) a = E.enc (x i)) :
    (rvProd r t).realize (M := Section2.Pointed K pt) a = E.enc (∏ i, x i) := by
  induction r with
  | zero =>
    rw [Fin.prod_univ_zero]
    exact realize_rvOne E pt a
  | succ r ih =>
    rw [rvProd, Fin.prod_univ_succ]
    exact realize_rvMul E pt a _ _ (ht 0) (ih _ _ fun i => ht i.succ)

end RVTerms

private def denominator {α β : Type} (ω : FormCode α) (σ : FormCode β) : ℕ :=
  (∏ i, (ω.pres i).n) * ∏ i, (σ.pres i).n

private theorem denominator_pos {α β : Type} (ω : FormCode α) (σ : FormCode β) :
    0 < denominator ω σ :=
  Nat.mul_pos (Finset.prod_pos fun i _ => (ω.pres i).pos)
    (Finset.prod_pos fun i _ => (σ.pres i).pos)

private theorem denominator_dvd {α β : Type} (ω : FormCode α) (σ : FormCode β) :
    (∀ i, (ω.pres i).n ∣ denominator ω σ) ∧ (∀ i, (σ.pres i).n ∣ denominator ω σ) :=
  ⟨fun i => (Finset.dvd_prod_of_mem (fun i => (ω.pres i).n) (Finset.mem_univ i)).trans
      (dvd_mul_right _ _),
    fun i => (Finset.dvd_prod_of_mem (fun i => (σ.pres i).n) (Finset.mem_univ i)).trans
      (dvd_mul_left _ _)⟩

private theorem product_clear_denominators {T : Type} [CommMonoid T] {α : Type}
    (ω : FormCode α) (g v : Fin ω.r → T) (N : ℕ)
    (hg : ∀ i, (g i) ^ (ω.pres i).n = v i) (hd : ∀ i, (ω.pres i).n ∣ N) :
    (∏ i, v i ^ (N / (ω.pres i).n)) = (∏ i, g i) ^ N := by
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  rw [← hg i, ← pow_mul, Nat.mul_div_cancel' (hd i)]

private def sameValue {α : Type} (t u : LRVpt.Term α) : LRVpt.Formula α :=
  PtTerm.le t u ⊓ PtTerm.le u t

private theorem sameValue_isQF {α : Type} (t u : LRVpt.Term α) : (sameValue t u).IsQF :=
  (BoundedFormula.IsAtomic.rel _ _).isQF.inf (BoundedFormula.IsAtomic.rel _ _).isQF

private theorem holds_sameValue {K α : Type} [LRV.Structure K] (pt : K) (a : α → K)
    (t u : LRVpt.Term α) :
    Holds pt (sameValue t u) a ↔
      iLe (M := K) (t.realize (M := Section2.Pointed K pt) a) (u.realize (M := Section2.Pointed K pt) a) ∧
      iLe (M := K) (u.realize (M := Section2.Pointed K pt) a) (t.realize (M := Section2.Pointed K pt) a) :=
  Formula.realize_inf.trans (and_congr
    (Formula.realize_rel₂ (L := LRVpt) (R := Sum.inl Rel.rvLe))
    (Formula.realize_rel₂ (L := LRVpt) (R := Sum.inl Rel.rvLe)))

private abbrev WeightVars (δ : Type) (r s : ℕ) :=
  (δ ⊕ (Fin 0 ⊕ Fin r)) ⊕ (Fin 0 ⊕ Fin s)

private def weightEquation {α β δ : Type} (ω : FormCode α) (σ : FormCode β)
    (jac : LRVpt.Term δ) : LRVpt.Formula (WeightVars δ ω.r σ.r) :=
  let N := denominator ω σ
  let u := rvProd ω.r fun i =>
    rvPow (Term.var (.inl (.inr (.inr i)))) (N / (ω.pres i).n)
  let v := rvProd σ.r fun i =>
    rvPow (Term.var (.inr (.inr i))) (N / (σ.pres i).n)
  sameValue u (rvMul v (rvPow (jac.relabel (Sum.inl ∘ Sum.inl)) N))

private theorem holds_weightEquation {K T Γ₀ α β δ : Type}
    [LRV.Structure K] [CommMonoid T] [CommMonoid Γ₀]
    (E : RVEncoding K T) (ν : T →* Γ₀)
    (hν : ∀ x y, (iLe (E.enc x) (E.enc y) ∧ iLe (E.enc y) (E.enc x)) ↔ ν x = ν y)
    (pt : K) (ω : FormCode α) (σ : FormCode β) (jac : LRVpt.Term δ) (a : δ → K)
    (u : Fin ω.r → T) (v : Fin σ.r → T) (j : T)
    (hj : jac.realize (M := Section2.Pointed K pt) a = E.enc j) :
    Holds pt (weightEquation ω σ jac)
        (Sum.elim (Sum.elim a (Sum.elim Fin.elim0 (E.enc ∘ u)))
          (Sum.elim Fin.elim0 (E.enc ∘ v))) ↔
      (∏ i, ν (u i) ^ (denominator ω σ / (ω.pres i).n)) =
        (∏ i, ν (v i) ^ (denominator ω σ / (σ.pres i).n)) * ν j ^ denominator ω σ := by
  let b : WeightVars δ ω.r σ.r → K :=
    Sum.elim (Sum.elim a (Sum.elim Fin.elim0 (E.enc ∘ u))) (Sum.elim Fin.elim0 (E.enc ∘ v))
  let N := denominator ω σ
  let t (i : Fin ω.r) : LRVpt.Term (WeightVars δ ω.r σ.r) := Term.var (.inl (.inr (.inr i)))
  let w (i : Fin σ.r) : LRVpt.Term (WeightVars δ ω.r σ.r) := Term.var (.inr (.inr i))
  let j' : LRVpt.Term (WeightVars δ ω.r σ.r) := jac.relabel (Sum.inl ∘ Sum.inl)
  have hu := realize_rvProd E pt b (fun i => rvPow (t i) (N / (ω.pres i).n))
    (fun i => u i ^ (N / (ω.pres i).n)) (fun i => realize_rvPow E pt b (t i) rfl _)
  have hv := realize_rvProd E pt b (fun i => rvPow (w i) (N / (σ.pres i).n))
    (fun i => v i ^ (N / (σ.pres i).n)) (fun i => realize_rvPow E pt b (w i) rfl _)
  have hj' : j'.realize (M := Section2.Pointed K pt) b = E.enc j := Term.realize_relabel.trans hj
  have hr := realize_rvMul E pt b _ _ hv (realize_rvPow E pt b j' hj' N)
  unfold weightEquation
  rw [holds_sameValue]
  rw [hu, hr, hν, map_mul, map_pow, map_prod, map_prod]
  simp only [map_pow]
  rfl

private def weightSpec {α β δ : Type} (ω : FormCode α) (σ : FormCode β)
    (eω : α → δ) (eσ : β → δ) (jac : LRVpt.Term δ) : LRVpt.Formula δ :=
  functionSpec (formGraph ω eω) (finiteWitnesses ω.r ⊓
    functionSpec (formGraph σ (Sum.inl ∘ eσ)) (finiteWitnesses σ.r ⊓ weightEquation ω σ jac))

private theorem weightSpec_downward {α β δ : Type} {ω : FormCode α} {σ : FormCode β}
    (hω : ω.IsQF) (hσ : σ.IsQF) (eω : α → δ) (eσ : β → δ) (jac : LRVpt.Term δ) :
    Downward (weightSpec ω σ eω eσ jac) :=
  functionSpec_downward (formGraph_isQF hω _) ((downward_of_isQF (finiteWitnesses_isQF _)).inf
    (functionSpec_downward (formGraph_isQF hσ _) ((downward_of_isQF (finiteWitnesses_isQF _)).inf
      (downward_of_isQF (sameValue_isQF _ _)))))

private theorem tuple_graph_iff {T : Type} {r : ℕ} (P : Fin r → T → Prop) (u : Fin r → T) :
    (∀ v, (∀ i, P i (v i)) ↔ v = u) ↔ ∀ i v, P i v ↔ v = u i := by
  constructor
  · intro h i v
    have hu := (h u).mpr rfl
    refine ⟨fun hv => ?_, fun hv => hv.symm ▸ hu i⟩
    have he := (h (Function.update u i v)).mp (by
      intro j
      by_cases hj : j = i
      · subst j
        simpa only [Function.update_self] using hv
      · simpa only [Function.update_of_ne hj] using hu j)
    simpa only [Function.update_self] using congrFun he i
  · intro h v
    exact ⟨fun hv => funext fun i => (h i _).mp (hv i),
      fun hv i => (h i _).mpr (congrFun hv i)⟩

private def FormWitness {K T α : Type} [LRV.Structure K] (pt : K) (ω : FormCode α)
    (a : α → K) (enc : T → K) (u : Fin ω.r → T) : Prop :=
  (∀ i, enc (u i) ≠ iRVZero) ∧
    ∀ i v, Holds pt (ω.pres i).graph (Sum.elim a (fun _ => enc v)) ↔ v = u i

private theorem holds_weightSpec {K T α β δ : Type} [LRV.Structure K] (pt : K)
    (enc : T → K) (e : ∀ r, (Fin r → T) ≃ SortedTuple K 0 r)
    (he : ∀ r w, (e r w).val = Sum.elim Fin.elim0 (enc ∘ w))
    (ω : FormCode α) (σ : FormCode β) (eω : α → δ) (eσ : β → δ)
    (jac : LRVpt.Term δ) (a : δ → K) :
    Holds pt (weightSpec ω σ eω eσ jac) a ↔
      ∃ (u : Fin ω.r → T) (v : Fin σ.r → T),
        FormWitness pt ω (a ∘ eω) enc u ∧ FormWitness pt σ (a ∘ eσ) enc v ∧
        Holds pt (weightEquation ω σ jac)
          (Sum.elim (Sum.elim a (Sum.elim Fin.elim0 (enc ∘ u)))
            (Sum.elim Fin.elim0 (enc ∘ v))) := by
  simp only [weightSpec, holds_functionSpec pt _ (e _), he, holds_inf,
    holds_formGraph, holds_finiteWitnesses]
  refine ⟨fun ⟨u, hu, huf, v, hv, hvf, hw⟩ => ⟨u, v, ⟨huf, ?_⟩, ⟨hvf, ?_⟩, hw⟩,
    fun ⟨u, v, ⟨huf, hu⟩, ⟨hvf, hv⟩, hw⟩ => ⟨u, ?_, huf, v, ?_, hvf, hw⟩⟩
  · exact (tuple_graph_iff _ u).mp hu
  · exact (tuple_graph_iff _ v).mp hv
  · exact (tuple_graph_iff _ u).mpr hu
  · exact (tuple_graph_iff _ v).mpr hv

/-! ## Weight semantics in the ambient model and the local field -/

private abbrev modelRV (M : Type) [LRV.Structure M] [M ⊨ Axioms.ACVF] :
    RVEncoding M (CanonicalRV.RVSort M) :=
  ⟨Subtype.val, RVOperations.one_val, RVOperations.mul_val⟩

private theorem model_sameValue {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (x y : CanonicalRV.RVSort M) :
    (iLe x.val y.val ∧ iLe y.val x.val) ↔ RVOperations.vrvHom x = RVOperations.vrvHom y := by
  change (iLe x.val y.val ∧ iLe y.val x.val) ↔ Values.vrv x = Values.vrv y
  rw [← Values.vrv_le_iff, ← Values.vrv_le_iff, le_antisymm_iff]

private theorem weightSpec_model {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] (ϖ : M)
    {α β δ : Type}
    (ω : FormCode α) (σ : FormCode β) (eω : α → δ) (eσ : β → δ) (jac : LRVpt.Term δ)
    (a : δ → M) (j : DiamondIntegral.Section2.VF M)
    (hj : jac.realize (M := Section2.Pointed M ϖ) a = (CanonicalRV.encodedRv j).val)
    (u : Fin ω.r → CanonicalRV.RVSort M) (v : Fin σ.r → CanonicalRV.RVSort M)
    (hu : FormWitness ϖ ω (a ∘ eω) Subtype.val u)
    (hv : FormWitness ϖ σ (a ∘ eσ) Subtype.val v)
    (g : Fin ω.r → Values.GammaTop (M := M)) (g' : Fin σ.r → Values.GammaTop (M := M))
    (hg : ∀ i, g i ^ (ω.pres i).n = RVOperations.vrvHom (u i))
    (hg' : ∀ i, g' i ^ (σ.pres i).n = RVOperations.vrvHom (v i))
    (hw : (∏ i, g i) = (∏ i, g' i) * Values.vfValueHom j) :
    Holds ϖ (weightSpec ω σ eω eσ jac) a := by
  apply (holds_weightSpec ϖ Subtype.val
    (fun r => (rvTuple _ _ r).trans (modelTuple M 0 r))
    (fun _ _ => funext (Sum.rec (fun i => i.elim0) (fun _ => rfl))) ω σ eω eσ jac a).mpr
  refine ⟨u, v, hu, hv, ?_⟩
  apply (holds_weightEquation (modelRV M) RVOperations.vrvHom.toMonoidHom
    (model_sameValue (M := M)) ϖ ω σ jac a u v (CanonicalRV.encodedRv j) hj).mpr
  change (∏ i, RVOperations.vrvHom (u i) ^ (denominator ω σ / (ω.pres i).n)) =
    (∏ i, RVOperations.vrvHom (v i) ^ (denominator ω σ / (σ.pres i).n)) *
      Values.vfValueHom j ^ denominator ω σ
  rw [product_clear_denominators ω g _ _ hg (denominator_dvd ω σ).1,
    product_clear_denominators σ g' _ _ hg' (denominator_dvd ω σ).2, hw, mul_pow]

private abbrev localRV (L : PointedLocalField) : RVEncoding L.K (RVLUnit L.carrier) :=
  ⟨L.rvPt, (rvOne_eq (vL L.carrier)).symm,
    fun u v => (rvMul_eq (vL L.carrier) (some u) (some v)).symm⟩

private def localValue (L : PointedLocalField) : RVLUnit L.carrier →* Multiplicative ℚ where
  toFun t := Multiplicative.ofAdd (vrvZ L.carrier t : ℚ)
  map_one' := by
    have he := vrvZ_rv (L := L.carrier) one_ne_zero (rv_one (vL L.carrier))
    change Multiplicative.ofAdd (vrvZ L.carrier 1 : ℚ) = Multiplicative.ofAdd (0 : ℚ)
    rw [he, ordZ_one, Int.cast_zero]
  map_mul' u v := by
    change Multiplicative.ofAdd (vrvZ L.carrier (u * v) : ℚ) =
      Multiplicative.ofAdd ((vrvZ L.carrier u : ℚ) + (vrvZ L.carrier v : ℚ))
    rw [vrvZ_mul, Int.cast_add]

private theorem local_sameValue (L : PointedLocalField) (x y : RVLUnit L.carrier) :
    (iLe (L.rvPt x) (L.rvPt y) ∧ iLe (L.rvPt y) (L.rvPt x)) ↔
      localValue L x = localValue L y := by
  obtain ⟨a, ha, hx⟩ := RVCalc.rv_surjective (vL L.carrier) x
  obtain ⟨b, hb, hy⟩ := RVCalc.rv_surjective (vL L.carrier) y
  rw [PointedLocalField.rvPt, PointedLocalField.rvPt,
    le_inr (vL L.carrier), le_inr (vL L.carrier), and_comm, ← le_antisymm_iff,
    ← hx, ← hy, RVCalc.vrv_rv, RVCalc.vrv_rv, vL_eq_iff ha hb]
  change _ ↔ Multiplicative.ofAdd (vrvZ L.carrier x : ℚ) =
    Multiplicative.ofAdd (vrvZ L.carrier y : ℚ)
  rw [vrvZ_rv ha hx, vrvZ_rv hb hy]
  exact (Int.cast_inj (α := ℚ)).symm

private theorem form_valueL_eq {α : Type} (L : PointedLocalField) (ω : FormCode α)
    (a : α → L.K) (u : Fin ω.r → RVLUnit L.carrier)
    (hu : FormWitness L.pt ω a Sum.inr (some ∘ u)) :
    ω.valueL L a = ((∑ i, (vrvZ L.carrier (u i) : ℚ) / (ω.pres i).n : ℚ) : WithTop ℚ) := by
  unfold FormCode.valueL
  rw [WithTop.coe_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hg (w : RVLUnit L.carrier) : (ω.pres i).HoldsL L a w ↔ w = u i :=
    (hu.2 i (some w)).trans Option.some_inj
  have h : ∃! w, (ω.pres i).HoldsL L a w := ⟨u i, (hg _).mpr rfl, fun w => (hg w).mp⟩
  rw [PresCode.valueL, dite_eq_left h, (hg _).mp h.choose_spec.1]

private theorem finite_localWitness (L : PointedLocalField) {u : L.RV}
    (hu : (Sum.inr u : L.K) ≠ iRVZero) : ∃ w : RVLUnit L.carrier, u = some w := by
  cases u with
  | none => exact (hu (rvZero_eq (vL L.carrier)).symm).elim
  | some w => exact ⟨w, rfl⟩

private theorem localRoots (L : PointedLocalField) {α : Type} (ω : FormCode α)
    (u : Fin ω.r → RVLUnit L.carrier) (i : Fin ω.r) :
    (Multiplicative.ofAdd ((vrvZ L.carrier (u i) : ℚ) / (ω.pres i).n)) ^ (ω.pres i).n =
      localValue L (u i) := by
  change ((ω.pres i).n : ℚ) * ((vrvZ L.carrier (u i) : ℚ) / (ω.pres i).n) = _
  exact mul_div_cancel₀ _ (by exact_mod_cast (ω.pres i).pos.ne')

private theorem weightSpec_local (L : PointedLocalField) {α β δ : Type}
    (ω : FormCode α) (σ : FormCode β) (eω : α → δ) (eσ : β → δ) (jac : LRVpt.Term δ)
    (a : δ → L.K) (j : L.carrier) (hj : j ≠ 0)
    (hjac : jac.realize (M := Section2.Pointed L.K L.pt) a = Sum.inr (rvL L.carrier j))
    (h : Holds L.pt (weightSpec ω σ eω eσ jac) a) :
    ω.valueL L (a ∘ eω) ≠ ⊤ ∧
      ω.valueL L (a ∘ eω) = σ.valueL L (a ∘ eσ) + ((ordZ L.carrier j : ℚ) : WithTop ℚ) := by
  obtain ⟨u, v, hu, hv, hw⟩ := (holds_weightSpec L.pt Sum.inr
    (fun r => (rvTuple _ _ r).trans (localTuple L 0 r))
    (fun _ _ => funext (Sum.rec (fun i => i.elim0) (fun _ => rfl))) ω σ eω eσ jac a).mp h
  choose U hU using fun i => finite_localWitness L (hu.1 i)
  choose V hV using fun i => finite_localWitness L (hv.1 i)
  obtain rfl : u = some ∘ U := funext hU
  obtain rfl : v = some ∘ V := funext hV
  let J := QuotientGroup.mk (s := RVCalc.principalUnits (vL L.carrier)) (Units.mk0 j hj)
  have hJ : rvL L.carrier j = some J := RVCalc.rv_of_ne hj
  rw [hJ] at hjac
  have he := (holds_weightEquation (localRV L) (localValue L) (local_sameValue L)
    L.pt ω σ jac a U V J hjac).mp hw
  rw [product_clear_denominators ω _ _ _ (localRoots L ω U) (denominator_dvd ω σ).1,
    product_clear_denominators σ _ _ _ (localRoots L σ V) (denominator_dvd ω σ).2,
    ← ofAdd_sum, ← ofAdd_sum] at he
  have he' := congrArg Multiplicative.toAdd he
  change (denominator ω σ : ℚ) * (∑ i, (vrvZ L.carrier (U i) : ℚ) / (ω.pres i).n) =
    (denominator ω σ : ℚ) * (∑ i, (vrvZ L.carrier (V i) : ℚ) / (σ.pres i).n) +
      (denominator ω σ : ℚ) * (vrvZ L.carrier J : ℚ) at he'
  rw [vrvZ_rv hj hJ, ← mul_add] at he'
  refine ⟨by rw [form_valueL_eq L ω _ U hu]; exact WithTop.coe_ne_top, ?_⟩
  rw [form_valueL_eq L ω _ U hu, form_valueL_eq L σ _ V hv, ← WithTop.coe_add]
  exact WithTop.coe_inj.mpr (mul_left_cancel₀ (by exact_mod_cast (denominator_pos ω σ).ne') he')

/-! ## Codes for the map, its Jacobian and the exceptional set -/

/-- The formulas for `X_b`, `F_b` and `J_b`, with source and target RV arities `m` and `m'`.
The graph variables follow the parameter and source variables. The Jacobian output is one VF
variable. -/
structure JacobianCode (p q k m m' : ℕ) where
  exceptional : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin m))
  mapGraph : LRVpt.Formula (((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin m)) ⊕ (Fin k ⊕ Fin m'))
  jacobianGraph : LRVpt.Formula (((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin m)) ⊕ (Fin 1 ⊕ Fin 0))

namespace JacobianCode

variable {p q k : ℕ} {A A₂ : VFCode p q k}

/-- The three formulas are quantifier-free, as in Convention 4.2. -/
def IsQF {m m' : ℕ} (C : JacobianCode p q k m m') : Prop :=
  C.exceptional.IsQF ∧ C.mapGraph.IsQF ∧ C.jacobianGraph.IsQF

/-- At `s` in the ambient model of `R`, the codes define the exceptional subset and,
off that subset, the essential bijection and its nonvanishing VF Jacobian satisfying (2.1).
The identity in the last clause uses the multiplicative encoding of the value group. -/
def Realizes (C : JacobianCode p q k A.m A₂.m) (R : HenRealization)
    (s : Fin p ⊕ Fin q → R.M) : Prop :=
  let X : Set (DiamondIntegral.Section2.Mixed R.M k A.m) :=
    {x | Holds R.ϖ C.exceptional (Sum.elim s (mixedValues x))}
  X ⊆ {x | Holds R.ϖ A.dom (Sum.elim s (mixedValues x))} ∧
  DiamondIntegral.Section2.vfDimension X < (k : WithBot ℕ) ∧
  ∃ (W W₂ : VFCode.Obj R k) (hW : A.Realizes R s W) (hW₂ : A₂.Realizes R s W₂)
    (f : GammaGroundEssentialVFMap W.domain W₂.domain),
    ∀ w : W.domain,
      let x : DiamondIntegral.Section2.Mixed R.M k A.m :=
        (w.val.1, fun i => w.val.2 (Fin.cast hW.arity.symm i))
      x ∉ X →
      ∃ (a : f.source) (_ : a.val = w.val) (j : DiamondIntegral.Section2.VF R.M),
        let y : W₂.domain := ⟨(f.map a).val, f.target_subset (f.map a).property⟩
        let ax := Sum.elim s (mixedValues x)
        (∀ z : DiamondIntegral.Section2.Mixed R.M k A₂.m,
          Holds R.ϖ C.mapGraph (Sum.elim ax (mixedValues z)) ↔
            z = (y.val.1, fun i => y.val.2 (Fin.cast hW₂.arity.symm i))) ∧
        (∀ d : DiamondIntegral.Section2.VF R.M,
          Holds R.ϖ C.jacobianGraph (Sum.elim ax (mixedValues (fun _ => d, Fin.elim0))) ↔ d = j) ∧
        j ≠ 0 ∧ HasMixedVFJacobianAt f.map a j ∧
        (gammaGroundFormValue W.form w).val =
          (gammaGroundFormValue W₂.form y).val * Values.vfValueHom j

/-- At `s` in a pointed ambient model `M ⊨ ACVF`, the exceptional set lies in `A_s` and has
VF-dimension `< k`, and off it `mapGraph` assigns a unique value `y ∈ (A₂)_s`, `jacobianGraph`
assigns a unique value `j ≠ 0`, the form presentations of `A` at `x` and of `A₂` at `y` assign
unique values in `RV`, and the form identity (2.1) holds between them (written multiplicatively
in `Γ(M)`). -/
def PointwiseM (C : JacobianCode p q k A.m A₂.m) {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (DiamondIntegral.Section2.VF M) G]
    (ϖ : M) (s : Fin p ⊕ Fin q → M) : Prop :=
  let X : Set (DiamondIntegral.Section2.Mixed M k A.m) :=
    {x | Holds ϖ C.exceptional (Sum.elim s (mixedValues x))}
  X ⊆ {x | Holds ϖ A.dom (Sum.elim s (mixedValues x))} ∧
  DiamondIntegral.Section2.vfDimension X < (k : WithBot ℕ) ∧
  ∀ x : DiamondIntegral.Section2.Mixed M k A.m,
    Holds ϖ A.dom (Sum.elim s (mixedValues x)) → x ∉ X →
    let ax := Sum.elim s (mixedValues x)
    ∃ (y : DiamondIntegral.Section2.Mixed M k A₂.m) (j : DiamondIntegral.Section2.VF M)
      (u : Fin A.form.r → DiamondIntegral.Section2.RV M)
      (v : Fin A₂.form.r → DiamondIntegral.Section2.RV M)
      (g : Fin A.form.r → Section2.Γ M) (g' : Fin A₂.form.r → Section2.Γ M),
      (∀ z : DiamondIntegral.Section2.Mixed M k A₂.m,
        Holds ϖ C.mapGraph (Sum.elim ax (mixedValues z)) ↔ z = y) ∧
      Holds ϖ A₂.dom (Sum.elim s (mixedValues y)) ∧
      (∀ d : DiamondIntegral.Section2.VF M,
        Holds ϖ C.jacobianGraph (Sum.elim ax (mixedValues (fun _ => d, Fin.elim0))) ↔ d = j) ∧
      j ≠ 0 ∧
      (∀ i (w : CanonicalRV.RVSort M),
        Holds ϖ (A.form.pres i).graph (Sum.elim ax (fun _ => w.val)) ↔ w = (u i).val) ∧
      (∀ i (w : CanonicalRV.RVSort M),
        Holds ϖ (A₂.form.pres i).graph
          (Sum.elim (Sum.elim s (mixedValues y)) (fun _ => w.val)) ↔ w = (v i).val) ∧
      (∀ i, g i ^ (A.form.pres i).n = DiamondIntegral.Section2.rvFiniteValue (u i)) ∧
      (∀ i, g' i ^ (A₂.form.pres i).n = DiamondIntegral.Section2.rvFiniteValue (v i)) ∧
      (∏ i, g i).val = (∏ i, g' i).val * Values.vfValueHom j

open Classical in
/-- The coded value `F_b(x, t)` in `L^k × RV_∞(L)^{m'}` assigned by `C.mapGraph`, or
`(0, fun _ => none)` if there is no unique value. -/
def mapL {m m' : ℕ} (C : JacobianCode p q k m m') (L : PointedLocalField)
    (b : Fin p → L.carrier) (c : Fin q → L.RV) (x : Fin k → L.carrier) (t : Fin m → L.RV) :
    (Fin k → L.carrier) × (Fin m' → L.RV) :=
  if h : ∃! y : (Fin k → L.carrier) × (Fin m' → L.RV),
      Holds L.pt C.mapGraph
        (Sum.elim (Sum.elim (L.assign b c) (L.assign x t)) (L.assign y.1 y.2))
  then h.choose else (0, fun _ => none)

open Classical in
/-- The coded Jacobian value `J_b(x, t)` in `L` assigned by `C.jacobianGraph`, or `0` if there is
no unique value. -/
def jacobianL {m m' : ℕ} (C : JacobianCode p q k m m') (L : PointedLocalField)
    (b : Fin p → L.carrier) (c : Fin q → L.RV) (x : Fin k → L.carrier) (t : Fin m → L.RV) :
    L.carrier :=
  if h : ∃! j : L.carrier,
      Holds L.pt C.jacobianGraph
        (Sum.elim (Sum.elim (L.assign b c) (L.assign x t)) (L.assign (fun _ => j) Fin.elim0))
  then h.choose else 0

/-- The local pointwise assertion, parts (a) and (b). The graph equivalences give existence
and uniqueness among all sorted outputs, and the codomain conditions hold at those outputs. The
form value `ω(x)` is finite there: the certificate asks the presentations to take values in `RV`,
not `∞`, as in the paper. -/
def PointwiseL (C : JacobianCode p q k A.m A₂.m) (L : PointedLocalField)
    (b : Fin p → L.carrier) (c : Fin q → L.RV) : Prop :=
  ∀ (x : Fin k → L.carrier) (t : Fin A.m → L.RV), x ∈ A.fibreL L b c t →
    ¬ L.HoldsAt₂ C.exceptional b c x t →
    ∃ (y : (Fin k → L.carrier) × (Fin A₂.m → L.RV)) (j : L.carrier),
      (∀ z : (Fin k → L.carrier) × (Fin A₂.m → L.RV),
        Holds L.pt C.mapGraph (Sum.elim (A.assignL L b c x t) (L.assign z.1 z.2)) ↔ z = y) ∧
      (∀ d : L.carrier,
        Holds L.pt C.jacobianGraph
          (Sum.elim (A.assignL L b c x t) (L.assign (fun _ => d) Fin.elim0)) ↔ d = j) ∧
      y.1 ∈ A₂.fibreL L b c y.2 ∧ j ≠ 0 ∧ A.formL L b c x t ≠ ⊤ ∧
      A.formL L b c x t = A₂.formL L b c y.1 y.2 + ((ordZ L.carrier j : ℚ) : WithTop ℚ)

private abbrev SourceVars (p q k m : ℕ) :=
  (Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin m)

private abbrev PairVars (p q k m m' : ℕ) :=
  SourceVars p q k m ⊕ (Fin k ⊕ Fin m')

private def targetVars {p q k m m' : ℕ} : SourceVars p q k m' → PairVars p q k m m' :=
  Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr

private theorem targetVars_assign {K : Type} {p q k m m' : ℕ}
    (s : Fin p ⊕ Fin q → K) (x : Fin k ⊕ Fin m → K) (y : Fin k ⊕ Fin m' → K) :
    Sum.elim (Sum.elim s x) y ∘ targetVars = Sum.elim s y := by
  funext i
  cases i <;> rfl

private def jacTerm {α : Type} : LRVpt.Term (α ⊕ (Fin 1 ⊕ Fin 0)) :=
  PtTerm.rv (Term.var (.inr (.inl 0)))

/-- The first-order certificate for the pointwise Jacobian law off the exceptional set. -/
def pointwiseCert (C : JacobianCode p q k A.m A₂.m) : LRVpt.Formula (Fin p ⊕ Fin q) :=
  allT ((A.dom ⊓ ∼C.exceptional).imp
    (functionSpec C.mapGraph (A₂.dom.relabel targetVars ⊓
      functionSpec (C.jacobianGraph.relabel (Sum.map Sum.inl id)) (nonzeroRV jacTerm ⊓
        weightSpec A.form A₂.form (Sum.inl ∘ Sum.inl) (Sum.inl ∘ targetVars) jacTerm))))

private theorem pointwiseCert_downward (C : JacobianCode p q k A.m A₂.m) (hC : C.IsQF)
    (hA : A.IsQF) (hA₂ : A₂.IsQF) : Downward (pointwiseCert (A := A) (A₂ := A₂) C) :=
  (Downward.imp_of_isQF (hA.1.inf hC.1.not)
    (functionSpec_downward hC.2.1 ((downward_of_isQF (isQF_relabel hA₂.1 _)).inf
      (functionSpec_downward (isQF_relabel hC.2.2 _)
        ((downward_of_isQF (nonzeroRV_isQF _)).inf
          (weightSpec_downward hA.2 hA₂.2 _ _ _)))))).allT

private theorem holds_jacobianGraph {K : Type} [LRV.Structure K] (pt : K)
    (C : JacobianCode p q k A.m A₂.m) (a : SourceVars p q k A.m → K)
    (y : Fin k ⊕ Fin A₂.m → K) (j : Fin 1 ⊕ Fin 0 → K) :
    Holds pt (C.jacobianGraph.relabel (Sum.map Sum.inl id)) (Sum.elim (Sum.elim a y) j) ↔
      Holds pt C.jacobianGraph (Sum.elim a j) :=
  (holds_relabel _ _ _).trans (Iff.of_eq (congrArg (Holds pt C.jacobianGraph)
    (funext fun i => Sum.casesOn i (fun _ => rfl) (fun _ => rfl))))

private theorem ambientForm (R : HenRealization) (s : Fin p ⊕ Fin q → R.M)
    (W : VFCode.Obj R k) (hW : A.Realizes R s W) (w : W.domain) :
    ∃ (u : Fin A.form.r → CanonicalRV.RVSort R.M) (g : Fin A.form.r → Values.GammaTop (M := R.M)),
      FormWitness R.ϖ A.form
        (Sum.elim s (Sum.elim (fun i => (w.val.1 i).val)
          (fun i => (w.val.2 (Fin.cast hW.arity.symm i)).val))) Subtype.val u ∧
      (∀ i, g i ^ (A.form.pres i).n = RVOperations.vrvHom (u i)) ∧
      (gammaGroundFormValue W.form w).val = ∏ i, g i := by
  obtain ⟨γ, hγ, hform⟩ := hW.form w
  choose u hu hpow using hγ
  refine ⟨fun i => (u i).val, fun i => (γ i).val, ⟨fun i he => (u i).property (Subtype.ext he),
    fun i v => (hu i v.val v.property).trans Subtype.ext_iff.symm⟩, ?_, ?_⟩
  · intro i
    exact (map_pow Values.gammaValHom (γ i) _).symm.trans
      (congrArg Subtype.val (hpow i))
  · exact (congrArg Subtype.val hform).trans (map_prod Values.gammaValHom γ Finset.univ)

private theorem pointwiseCert_model (C : JacobianCode p q k A.m A₂.m)
    (R : HenRealization) (s : Fin p ⊕ Fin q → R.M) (h : C.Realizes (A := A) (A₂ := A₂) R s) :
    Holds R.ϖ (pointwiseCert (A := A) (A₂ := A₂) C) s := by
  obtain ⟨_, _, W, W₂, hW, hW₂, f, hf⟩ := h
  unfold pointwiseCert
  apply (holds_allT R.ϖ _ s).mpr
  intro xt hxt
  let x := (modelTuple R.M k A.m).symm ⟨xt, hxt⟩
  have hx : mixedValues x = xt :=
    congrArg Subtype.val ((modelTuple R.M k A.m).apply_symm_apply ⟨xt, hxt⟩)
  rw [← hx]
  apply Formula.realize_imp.mpr
  intro hSource
  obtain ⟨hA, hX⟩ := holds_inf.mp hSource
  let w : W.domain := ⟨(x.1, fun i => x.2 (Fin.cast hW.arity i)), (hW.dom x.1 x.2).mpr hA⟩
  have hcast : (fun i => w.val.2 (Fin.cast hW.arity.symm i)) = x.2 := by
    funext i
    change x.2 (Fin.cast hW.arity (Fin.cast hW.arity.symm i)) = x.2 i
    rw [Fin.cast_cast]
    rfl
  have hw := hf w
  change (¬ Holds R.ϖ C.exceptional
    (Sum.elim s (mixedValues (x.1, fun i => w.val.2 (Fin.cast hW.arity.symm i))))) → _ at hw
  simp only [hcast] at hw
  obtain ⟨a, _, j, hF, hJ, hj, _, hweight⟩ := hw (Formula.realize_not.mp hX)
  let yw : W₂.domain := ⟨(f.map a).val, f.target_subset (f.map a).property⟩
  let y : DiamondIntegral.Section2.Mixed R.M k A₂.m :=
    (yw.val.1, fun i => yw.val.2 (Fin.cast hW₂.arity.symm i))
  let ax := Sum.elim s (mixedValues x)
  let ay := Sum.elim ax (mixedValues y)
  let ej := (scalarTuple _ _).trans (modelTuple R.M 1 0)
  let aj := Sum.elim ay (ej j).val
  have hJac : jacTerm.realize (M := Section2.Pointed R.M R.ϖ) aj = (CanonicalRV.encodedRv j).val :=
    realize_rv _ _ _
  apply (holds_functionSpec R.ϖ ax (modelTuple R.M k A₂.m) _ _).mpr
  refine ⟨y, hF, holds_inf.mpr ⟨?_, ?_⟩⟩
  · rw [holds_relabel, targetVars_assign]
    apply (hW₂.dom y.1 y.2).mp
    have he : (fun i => y.2 (Fin.cast hW₂.arity i)) = yw.val.2 := by
      funext i
      change yw.val.2 (Fin.cast hW₂.arity.symm (Fin.cast hW₂.arity i)) = yw.val.2 i
      rw [Fin.cast_cast]
      rfl
    rw [he]
    exact yw.property
  · apply (holds_functionSpec R.ϖ ay ej _ _).mpr
    refine ⟨j, fun d => (holds_jacobianGraph R.ϖ C ax (mixedValues y) (ej d).val).trans (hJ d),
      holds_inf.mpr ⟨?_, ?_⟩⟩
    · apply (holds_nonzeroRV R.ϖ aj jacTerm).mpr
      rw [hJac]
      exact fun he => hj ((CanonicalRV.encodedRv_zero_iff j).mp he)
    · obtain ⟨u, g, hu, hg, hgu⟩ := ambientForm R s W hW w
      obtain ⟨v, g', hv, hg', hgv⟩ := ambientForm R s W₂ hW₂ yw
      refine weightSpec_model R.ϖ A.form A₂.form (Sum.inl ∘ Sum.inl) (Sum.inl ∘ targetVars)
        jacTerm aj j hJac u v ?_ ?_ g g' hg hg'
        (hgu.symm.trans (hweight.trans (congrArg (· * Values.vfValueHom j) hgv)))
      · change FormWitness R.ϖ A.form ax Subtype.val u
        change FormWitness R.ϖ A.form
          (Sum.elim s (mixedValues (x.1, fun i => w.val.2 (Fin.cast hW.arity.symm i)))) Subtype.val u
          at hu
        rwa [hcast] at hu
      · change FormWitness R.ϖ A₂.form
          (Sum.elim (Sum.elim s (mixedValues x)) (mixedValues y) ∘ targetVars) Subtype.val v
        rw [targetVars_assign]
        exact hv

/-- The ambient pointwise Jacobian hypothesis implies the first-order certificate. -/
theorem pointwiseCert_of_pointwiseM (C : JacobianCode p q k A.m A₂.m)
    {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (DiamondIntegral.Section2.VF M) G]
    (ϖ : M) (s : Fin p ⊕ Fin q → M) (h : C.PointwiseM (A := A) (A₂ := A₂) ϖ s) :
    Holds ϖ (pointwiseCert (A := A) (A₂ := A₂) C) s := by
  unfold pointwiseCert
  apply (holds_allT ϖ _ s).mpr
  intro xt hxt
  let x := (modelTuple M k A.m).symm ⟨xt, hxt⟩
  have hx : mixedValues x = xt :=
    congrArg Subtype.val ((modelTuple M k A.m).apply_symm_apply ⟨xt, hxt⟩)
  rw [← hx]
  apply Formula.realize_imp.mpr
  intro hSource
  obtain ⟨hA, hX⟩ := holds_inf.mp hSource
  obtain ⟨y, j, u, v, g, g', hF, hY, hJ, hj, hu, hv, hg, hg', hweight⟩ :=
    h.2.2 x hA (Formula.realize_not.mp hX)
  let ax := Sum.elim s (mixedValues x)
  let ay := Sum.elim ax (mixedValues y)
  let ej := (scalarTuple _ _).trans (modelTuple M 1 0)
  let aj := Sum.elim ay (ej j).val
  have hJac : jacTerm.realize (M := Section2.Pointed M ϖ) aj = (CanonicalRV.encodedRv j).val :=
    realize_rv _ _ _
  apply (holds_functionSpec ϖ ax (modelTuple M k A₂.m) _ _).mpr
  refine ⟨y, hF, holds_inf.mpr ⟨?_, ?_⟩⟩
  · rw [holds_relabel, targetVars_assign]
    exact hY
  · apply (holds_functionSpec ϖ ay ej _ _).mpr
    refine ⟨j, fun d => (holds_jacobianGraph ϖ C ax (mixedValues y) (ej d).val).trans (hJ d),
      holds_inf.mpr ⟨?_, ?_⟩⟩
    · apply (holds_nonzeroRV ϖ aj jacTerm).mpr
      rw [hJac]
      exact fun he => hj ((CanonicalRV.encodedRv_zero_iff j).mp he)
    · refine weightSpec_model ϖ A.form A₂.form (Sum.inl ∘ Sum.inl) (Sum.inl ∘ targetVars)
        jacTerm aj j hJac (fun i => (u i).val) (fun i => (v i).val) ?_ ?_
        (fun i => (g i).val) (fun i => (g' i).val) ?_ ?_ ?_
      · exact ⟨fun i he => (u i).property (Subtype.ext he), hu⟩
      · change FormWitness ϖ A₂.form
          (Sum.elim (Sum.elim s (mixedValues x)) (mixedValues y) ∘ targetVars) Subtype.val
          (fun i => (v i).val)
        rw [targetVars_assign]
        exact ⟨fun i he => (v i).property (Subtype.ext he), hv⟩
      · intro i
        exact (map_pow Values.gammaValHom (g i) _).symm.trans (congrArg Subtype.val (hg i))
      · intro i
        exact (map_pow Values.gammaValHom (g' i) _).symm.trans (congrArg Subtype.val (hg' i))
      · exact (map_prod Values.gammaValHom g Finset.univ).symm.trans
          (hweight.trans (congrArg (· * Values.vfValueHom j)
            (map_prod Values.gammaValHom g' Finset.univ)))

private theorem pointwiseCert_local (C : JacobianCode p q k A.m A₂.m) :
    IsCertificate (C.PointwiseL (A := A) (A₂ := A₂)) (pointwiseCert (A := A) (A₂ := A₂) C) := by
  intro L b c h x t hx hX
  let s := L.assign b c
  let ax := A.assignL L b c x t
  have hF := Formula.realize_imp.mp ((PointedLocalField.holds_allT L _ s).mp h x t)
    (holds_inf.mpr ⟨hx, Formula.realize_not.mpr hX⟩)
  obtain ⟨y, hy, h⟩ := (holds_functionSpec L.pt ax (localTuple L k A₂.m) _ _).mp hF
  let ay := Sum.elim ax (L.assign y.1 y.2)
  obtain ⟨hY, hJ⟩ := holds_inf.mp h
  have hproj : ay ∘ targetVars = A₂.assignL L b c y.1 y.2 :=
    targetVars_assign s (L.assign x t) (L.assign y.1 y.2)
  have hY' : y.1 ∈ A₂.fibreL L b c y.2 := by
    have hy' := (holds_relabel (pt := L.pt) A₂.dom targetVars ay).mp hY
    rwa [hproj] at hy'
  let ej := (scalarTuple L.carrier L.RV).trans (localTuple L 1 0)
  obtain ⟨j, hj, h⟩ := (holds_functionSpec L.pt ay ej _ _).mp hJ
  let aj := Sum.elim ay (ej j).val
  obtain ⟨hn, hw⟩ := holds_inf.mp h
  have hrv : jacTerm.realize (M := Section2.Pointed L.K L.pt) aj = Sum.inr (rvL L.carrier j) :=
    (realize_rv _ _ _).trans (rvMap_eq (vL L.carrier) j)
  have hj' : j ≠ 0 := by
    intro he
    apply (holds_nonzeroRV _ _ _).mp hn
    have h0 : rvL L.carrier 0 = none := by simp [rvL, RVCalc.rv]
    rw [hrv, he, h0]
    exact (rvZero_eq (vL L.carrier)).symm
  refine ⟨y, j, hy, fun d => (holds_jacobianGraph L.pt C ax (L.assign y.1 y.2) (ej d).val).symm.trans
    (hj d), hY', hj', ?_⟩
  have he := weightSpec_local L A.form A₂.form _ _ jacTerm aj j hj' hrv hw
  change A.form.valueL L ax ≠ ⊤ ∧ A.form.valueL L ax =
    A₂.form.valueL L (ay ∘ targetVars) + ((ordZ L.carrier j : ℚ) : WithTop ℚ) at he
  rwa [hproj] at he

end JacobianCode

/-! ## Nullity of exceptional fibres and uniform specialization -/

private theorem exceptional_fibre_dimension (R : HenRealization) {k m : ℕ}
    (X : Set (DiamondIntegral.Section2.Mixed R.M k m))
    (hX : DiamondIntegral.Section2.vfDimension X < (k : WithBot ℕ))
    (t : Fin m → CanonicalRV.RVSort R.M) :
    DiamondIntegral.Section2.vfDimension
      {x : DiamondIntegral.Section2.Mixed R.M k 0 | (x.1, t) ∈ X} < (k : WithBot ℕ) := by
  apply lt_of_not_ge
  intro h
  have he := le_antisymm (DiamondIntegral.Section2.vfDimension_le_arity _) h
  obtain ⟨_, ht⟩ := (DiamondIntegral.Section2.vfDimension_eq_full_iff _).mp he
  exact (ne_of_lt hX) ((DiamondIntegral.Section2.vfDimension_eq_full_iff X).mpr ⟨t, ht⟩)

private theorem exceptional_null_sets {p q k m : ℕ}
    (B : LRVpt.Formula (Fin p ⊕ Fin q)) (hB : B.IsQF)
    (X : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin m))) (hX : X.IsQF)
    (hdim : ∀ (R : HenRealization) (s : Fin p ⊕ Fin q → R.M), IsSorted s →
      (∀ i, s i ∈ R.S.base) → Holds R.ϖ B s →
      DiamondIntegral.Section2.vfDimension
        {x : DiamondIntegral.Section2.Mixed R.M k m | Holds R.ϖ X (Sum.elim s (mixedValues x))} <
          (k : WithBot ℕ)) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ (b : Fin p → L.carrier) (c : Fin q → L.RV),
      L.HoldsAt B b c → ∀ t : Fin m → L.RV,
        haarPi L.carrier k {x | L.HoldsAt₂ X b c x t} = 0 := by
  let f : Fin p ⊕ Fin q → Fin p ⊕ Fin (q + m) := Sum.map id (Fin.castAdd m)
  let g : ((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin m)) → ((Fin p ⊕ Fin (q + m)) ⊕ (Fin k ⊕ Fin 0)) :=
    Sum.elim (Sum.inl ∘ f) (Sum.elim (Sum.inr ∘ Sum.inl) (Sum.inl ∘ Sum.inr ∘ Fin.natAdd q))
  obtain ⟨N, hN⟩ := null_sets (B.relabel f) (isQF_relabel hB f) (X.relabel g) (isQF_relabel hX g)
    (by
      intro R s hs hmem hb
      let t : Fin m → CanonicalRV.RVSort R.M :=
        fun i => ⟨s (.inr (Fin.natAdd q i)), hs.2 (Fin.natAdd q i)⟩
      have hs' : IsSorted (s ∘ f) := ⟨hs.1, fun j => hs.2 (Fin.castAdd m j)⟩
      have hb' : Holds R.ϖ B (s ∘ f) := (holds_relabel B f s).mp hb
      have hd := hdim R (s ∘ f) hs' (fun i => hmem (f i)) hb'
      have he (x : DiamondIntegral.Section2.Mixed R.M k 0) :
          Sum.elim s (Sum.elim (fun i => (x.1 i).val) Fin.elim0) ∘ g =
            Sum.elim (s ∘ f) (mixedValues (x.1, t)) := by
        funext i
        rcases i with i | (i | i) <;> rfl
      simp only [holds_relabel, he]
      exact exceptional_fibre_dimension R _ hd t)
  refine ⟨N, fun L hp b c hb t => ?_⟩
  have hs : L.assign b (Fin.append c t) ∘ f = L.assign b c := by
    funext i
    rcases i with i | i
    · rfl
    · exact congrArg Sum.inr (Fin.append_left c t i)
  have hb' : L.HoldsAt (B.relabel f) b (Fin.append c t) :=
    (holds_relabel B f _).mpr (hs.symm ▸ hb)
  have he (x : Fin k → L.carrier) :
      Sum.elim (L.assign b (Fin.append c t)) (L.assign x (Fin.elim0 : Fin 0 → L.RV)) ∘ g =
        Sum.elim (L.assign b c) (L.assign x t) := by
    funext i
    rcases i with i | (i | i)
    · exact congrFun hs i
    · rfl
    · exact congrArg Sum.inr (Fin.append_right c t i)
  simpa only [PointedLocalField.HoldsAt₂, holds_relabel, he] using
    hN L hp b (Fin.append c t) hb'

private theorem sorted_in_model (R : HenRealization) {p q : ℕ}
    (s : Fin p ⊕ Fin q → R.base) (hs : IsSorted s) : IsSorted (Subtype.val ∘ s) := by
  have hrel (r : LRV.Relations 1) (y : R.base) :
      Structure.RelMap r ![(y : R.M)] ↔ Structure.RelMap r ![y] := by
    have he : R.S.base.subtype ∘ (![y] : Fin 1 → R.base) = ![(y : R.M)] := by
      funext i
      rw [Fin.eq_zero i]
      rfl
    rw [← he]
    exact R.S.base.subtype.map_rel r ![y]
  exact ⟨fun i => (hrel Rel.memVF _).mpr (hs.1 i), fun i => (hrel Rel.memRV _).mpr (hs.2 i)⟩

/-- **The sentence after Corollary 4.15.** For sufficiently large residue characteristic, the
codes for `F_b` and `J_b` define functions on `A_b(L) \ X_b(L)` into the target and `Lˣ`.
The local forms satisfy (2.1) there, and every VF fibre of `X_b(L)` has Haar measure zero. -/
theorem change_of_variables_jacobian {p q k : ℕ}
    (B : LRVpt.Formula (Fin p ⊕ Fin q)) (hB : B.IsQF) (A A₂ : VFCode p q k)
    (hA : A.IsQF) (hA₂ : A₂.IsQF) (C : JacobianCode p q k A.m A₂.m) (hC : C.IsQF)
    (h : ∀ (R : HenRealization) (s : Fin p ⊕ Fin q → R.M), IsSorted s → (∀ i, s i ∈ R.S.base) →
      Holds R.ϖ B s → C.Realizes (A := A) (A₂ := A₂) R s) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ (b : Fin p → L.carrier) (c : Fin q → L.RV),
      L.HoldsAt B b c → C.PointwiseL (A := A) (A₂ := A₂) L b c ∧
        ∀ t : Fin A.m → L.RV, haarPi L.carrier k {x | L.HoldsAt₂ C.exceptional b c x t} = 0 := by
  obtain ⟨N, hN⟩ := certified_eventually_of_realizations (C.PointwiseL (A := A) (A₂ := A₂)) B (by
    intro R s hs hb
    have hh := h R (Subtype.val ∘ s) (sorted_in_model R s hs) (fun i => (s i).property)
      ((holds_substructure_iff_of_isQF R.S.base R.mem hB s).mp hb)
    exact ⟨_, JacobianCode.pointwiseCert_local C,
      R.holds_base_of_downward (JacobianCode.pointwiseCert_downward C hC hA hA₂) s
        (JacobianCode.pointwiseCert_model C R (Subtype.val ∘ s) hh)⟩)
  obtain ⟨N', hN'⟩ := exceptional_null_sets B hB C.exceptional hC.1
    (fun R s hs hmem hb => (h R s hs hmem hb).2.1)
  exact ⟨max N N', fun L hp b c hb =>
    ⟨hN L ((le_max_left _ _).trans_lt hp) b c hb, hN' L ((le_max_right _ _).trans_lt hp) b c hb⟩⟩

/-- The pointwise certificate and the first-order exceptional dimension bound in one pointed
ambient model suffice for the local Jacobian law and exceptional Haar-nullity. -/
theorem change_of_variables_jacobian_single_model_of_cert {p q k : ℕ}
    {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (DiamondIntegral.Section2.VF M) G]
    {ϖ : M} (hM : ModelsTheory ϖ ACVFpt)
    (hv : ∀ x y : DiamondIntegral.Section2.VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    (B : LRVpt.Formula (Fin p ⊕ Fin q)) (hB : B.IsQF) (A A₂ : VFCode p q k)
    (hA : A.IsQF) (hA₂ : A₂.IsQF) (C : JacobianCode p q k A.m A₂.m) (hC : C.IsQF)
    (h : ∀ s : Fin p ⊕ Fin q → M, IsSorted s → Holds ϖ B s →
      Holds ϖ (JacobianCode.pointwiseCert (A := A) (A₂ := A₂) C ⊓
        ∼ (hasFibrePolydisc C.exceptional)) s) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ (b : Fin p → L.carrier) (c : Fin q → L.RV),
      L.HoldsAt B b c → C.PointwiseL (A := A) (A₂ := A₂) L b c ∧
        ∀ t : Fin A.m → L.RV, haarPi L.carrier k {x | L.HoldsAt₂ C.exceptional b c x t} = 0 := by
  let θ : LRVpt.Formula (Fin p ⊕ Fin q) :=
    (familyBase B).imp (JacobianCode.pointwiseCert (A := A) (A₂ := A₂) C)
  have hθM : ∀ s : Fin p ⊕ Fin q → M, Holds ϖ θ s := by
    intro s
    apply Formula.realize_imp.mpr
    intro hsB
    obtain ⟨hs, hBs⟩ := (holds_familyBase B s).mp hsB
    exact (Formula.realize_inf.mp (h s hs hBs)).1
  obtain ⟨N, hN⟩ := certified_eventually_of_realizations (C.PointwiseL (A := A) (A₂ := A₂)) B (by
    intro R s hs hb
    have hθR := transfer_forall hM R.models_ACVFpt θ hθM (Subtype.val ∘ s)
    have hcertR := Formula.realize_imp.mp hθR ((holds_familyBase B _).mpr
      ⟨sorted_in_model R s hs, (holds_substructure_iff_of_isQF R.S.base R.mem hB s).mp hb⟩)
    exact ⟨_, JacobianCode.pointwiseCert_local C,
      R.holds_base_of_downward (JacobianCode.pointwiseCert_downward C hC hA hA₂) s hcertR⟩)
  obtain ⟨N', hN'⟩ := exceptional_null_sets B hB C.exceptional hC.1 (by
    intro R s hs _ hb
    exact vfDimension_lt_transfer hM R.models_ACVFpt hv R.hv B C.exceptional
      (fun t ht hBt => (holds_noFibrePolydisc hv C.exceptional t).mp
        (Formula.realize_inf.mp (h t ht hBt)).2) s hs hb)
  exact ⟨max N N', fun L hp b c hb =>
    ⟨hN L ((le_max_left _ _).trans_lt hp) b c hb, hN' L ((le_max_right _ _).trans_lt hp) b c hb⟩⟩

/-- **The sentence after Corollary 4.15**, single-ambient form: from the semantic hypotheses
`C.PointwiseM` in one pointed ambient model `M ⊨ ACVFpt` (the fixed ambient `𝕌` of the paper),
for sufficiently large residue characteristic the codes for `F_b` and `J_b` define functions on
`A_b(L) \ X_b(L)` into the target and `Lˣ`, the local forms satisfy (2.1) there, and every VF
fibre of `X_b(L)` has Haar measure zero. -/
theorem change_of_variables_jacobian_single_model {p q k : ℕ}
    {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (DiamondIntegral.Section2.VF M) G]
    {ϖ : M} (hM : ModelsTheory ϖ ACVFpt)
    (hv : ∀ x y : DiamondIntegral.Section2.VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    (B : LRVpt.Formula (Fin p ⊕ Fin q)) (hB : B.IsQF) (A A₂ : VFCode p q k)
    (hA : A.IsQF) (hA₂ : A₂.IsQF) (C : JacobianCode p q k A.m A₂.m) (hC : C.IsQF)
    (h : ∀ s : Fin p ⊕ Fin q → M, IsSorted s → Holds ϖ B s →
      C.PointwiseM (A := A) (A₂ := A₂) ϖ s) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ (b : Fin p → L.carrier) (c : Fin q → L.RV),
      L.HoldsAt B b c → C.PointwiseL (A := A) (A₂ := A₂) L b c ∧
        ∀ t : Fin A.m → L.RV, haarPi L.carrier k {x | L.HoldsAt₂ C.exceptional b c x t} = 0 := by
  apply change_of_variables_jacobian_single_model_of_cert hM hv B hB A A₂ hA hA₂ C hC
  intro s hs hBs
  have hh := h s hs hBs
  exact Formula.realize_inf.mpr ⟨JacobianCode.pointwiseCert_of_pointwiseM C ϖ s hh,
    (holds_noFibrePolydisc hv C.exceptional s).mpr hh.2.1⟩

private theorem qpowQ_add_jacobian (L : PointedLocalField) (a b : WithTop ℚ) :
    qpowQ L.carrier (a + b) = qpowQ L.carrier a * qpowQ L.carrier b := by
  have hq : (Section2.q L.carrier : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_one.trans (one_lt_q L.carrier)).ne'
  cases a using WithTop.recTopCoe <;> cases b using WithTop.recTopCoe <;>
    simp only [WithTop.top_add, WithTop.add_top, ← WithTop.coe_add, qpowQ, zero_mul, mul_zero]
  rw [Rat.cast_add, neg_add, ENNReal.rpow_add _ _ hq (ENNReal.natCast_ne_top _)]

/-- **The sentence after Corollary 4.15**, almost-everywhere weight identity: from the local
conclusion of `change_of_variables_jacobian` (or `change_of_variables_jacobian_single_model`),
for `p_L` large, `(b, c) ∈ B(L)` and every RV tuple `t`, the weight on the fibre `(A_b)_t(L)`
satisfies `q_L^{-ω(x, t)} = q_L^{-σ(F_b(x, t))} · q_L^{-v(J_b(x, t))}` for `haarPi`-almost
every `x ∈ (A_b)_t(L)`, using the coded values `C.mapL` and `C.jacobianL`. -/
theorem change_of_variables_jacobian_weight_ae {p q k : ℕ}
    (B : LRVpt.Formula (Fin p ⊕ Fin q)) (A A₂ : VFCode p q k) (hA : A.IsQF)
    (C : JacobianCode p q k A.m A₂.m)
    (hloc : ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p →
      ∀ (b : Fin p → L.carrier) (c : Fin q → L.RV), L.HoldsAt B b c →
        C.PointwiseL (A := A) (A₂ := A₂) L b c ∧
          ∀ t : Fin A.m → L.RV,
            haarPi L.carrier k {x | L.HoldsAt₂ C.exceptional b c x t} = 0) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p →
      ∀ (b : Fin p → L.carrier) (c : Fin q → L.RV), L.HoldsAt B b c →
        ∀ t : Fin A.m → L.RV,
          ∀ᵐ x ∂((haarPi L.carrier k).restrict (A.fibreL L b c t)),
            qpowQ L.carrier (A.formL L b c x t) =
              qpowQ L.carrier (A₂.formL L b c (C.mapL L b c x t).1 (C.mapL L b c x t).2) *
                qpowQ L.carrier ((ordZ L.carrier (C.jacobianL L b c x t) : ℚ) : WithTop ℚ) := by
  obtain ⟨N, hN⟩ := hloc
  refine ⟨N, fun L hp b c hb t => ?_⟩
  obtain ⟨hpt, hnull⟩ := hN L hp b c hb
  have hmeas : MeasurableSet (A.fibreL L b c t) := borel L A.dom hA.1 b c t
  rw [ae_restrict_iff' hmeas, ae_iff]
  refine measure_mono_null (fun x hx => ?_) (hnull t)
  simp only [Set.mem_ofPred_eq, not_imp] at hx
  obtain ⟨hxA, hne⟩ := hx
  by_contra hX
  obtain ⟨y, j, hy, hj, _, _, _, hform⟩ := hpt x t hxA hX
  have hyEx : ∃! z : (Fin k → L.carrier) × (Fin A₂.m → L.RV),
      Holds L.pt C.mapGraph
        (Sum.elim (Sum.elim (L.assign b c) (L.assign x t)) (L.assign z.1 z.2)) :=
    ⟨y, (hy y).mpr rfl, fun z => (hy z).mp⟩
  have hmap : C.mapL L b c x t = y := by
    simp only [JacobianCode.mapL, dite_eq_left hyEx]
    exact (hy hyEx.choose).mp hyEx.choose_spec.1
  have hjEx : ∃! d : L.carrier,
      Holds L.pt C.jacobianGraph
        (Sum.elim (Sum.elim (L.assign b c) (L.assign x t)) (L.assign (fun _ => d) Fin.elim0)) :=
    ⟨j, (hj j).mpr rfl, fun d => (hj d).mp⟩
  have hjac : C.jacobianL L b c x t = j := by
    simp only [JacobianCode.jacobianL, dite_eq_left hjEx]
    exact (hj hjEx.choose).mp hjEx.choose_spec.1
  apply hne
  rw [hmap, hjac, hform, qpowQ_add_jacobian]

end SpecializingHK.PaperI.Section4
