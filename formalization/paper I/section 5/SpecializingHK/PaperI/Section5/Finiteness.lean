import SpecializingHK.PaperI.Section5.Bounded

/-!
# Paper I, Lemma 5.3 (second half): bounded objects have certified finite volume

The finiteness part of the proof of Lemma 5.3, stated on its own (paper II uses it alone):
if `𝐀` is a bounded object of `μVF[k]_𝕄` defined by a quantifier-free code `A` at a tuple
`m` of `𝕄`, then `vol_L(𝐀_{m'}) < ∞` is certified at `(𝕄, m)`
(`bounded_finite_certified`).
The certificate says that the VF coordinates and the form are bounded below by `vv(c)` for a
nonzero `c` of `𝕄`, and that the fibres over `VF^k` have at most `n₁` points; then
`vol_L ≤ n₁ q_L^{-vv(c)} μ_L(c𝒪_L)^k < ∞`.

Over `dcl(ϖ, a)` for a VF tuple `a`, bounded objects with a quantifier-free code at `a` have
finite volume at local tuples matching `a` along a filter (`bounded_eventually_finite_tuple`,
under `TupleMatching`). Over `𝕊_ϖ`, the empty tuple gives finite volume for `p_L` large
(`bounded_eventually_finite`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4
open DiamondIntegral.Section3
open DiamondIntegral.Section2 (VF vfValue)

namespace SpecializingHK.PaperI.Section5

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4

open private holds_relabel holds_inf holds_imp holds_not holds_le holds_iInf qf_iInf
  allRV holds_allRV downward_allRV RVView localView modelView monomial realize_monomial
  RVView.powTerm rvPow product_weight_pow realize_rvZero from SpecializingHK.PaperI.Section4.EvIsp
open private pointedDefinable from SpecializingHK.PaperI.Section4.Families
open private isSorted_embedding_iff from SpecializingHK.PaperI.Section4.FormulaKit
open private rvTermVal countableRV from SpecializingHK.PaperI.Section4.ResolutionCert
open private pointedRealization tupleRealization generatedBase_zero
  from SpecializingHK.PaperI.Section4.Germs

private abbrev Params (p q : ℕ) := Fin p ⊕ Fin q
private abbrev BoundVar := Fin 1 ⊕ Fin 0

/-! ### A uniform bound on the number of RV labels -/

private def fibreAt {p q k : ℕ} (A : VFCode p q k) :
    LRVpt.Formula ((Params p q ⊕ Fin k) ⊕ Fin A.m) :=
  A.dom.relabel (Sum.elim (Sum.inl ∘ Sum.inl)
    (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr))

private theorem holds_fibreAt {p q k : ℕ} (A : VFCode p q k)
    {K : Type} [LRV.Structure K] (pt : K)
    (s : Params p q → K) (x : Fin k → K) (t : Fin A.m → K) :
    Holds pt (fibreAt A) (Sum.elim (Sum.elim s x) t) ↔
      Holds pt A.dom (Sum.elim s (Sum.elim x t)) := by
  rw [fibreAt, holds_relabel]
  exact (congrArg (Holds pt A.dom) (by funext i; rcases i with i | (i | i) <;> rfl)).to_iff

private def rowBound {α : Type} {m : ℕ} (D : LRVpt.Formula (α ⊕ Fin m)) (N : ℕ) :
    LRVpt.Formula α := by
  classical
  let slot (i : Fin (N + 1)) (j : Fin m) : α ⊕ Fin ((N + 1) * m) :=
    Sum.inr (finProdFinEquiv (i, j))
  exact allRV (∼((Formula.iInf fun i => D.relabel (Sum.elim Sum.inl (slot i))) ⊓
    (Formula.iInf fun ij : Fin (N + 1) × Fin (N + 1) =>
      if ij.1 = ij.2 then ⊤ else
        ∼(Formula.iInf fun j => (Term.var (slot ij.1 j)).equal (Term.var (slot ij.2 j))))))

private theorem rowBound_down {α : Type} {m : ℕ} {D : LRVpt.Formula (α ⊕ Fin m)}
    (hD : D.IsQF) (N : ℕ) : Downward (rowBound D N) := by
  unfold rowBound
  apply downward_allRV
  apply BoundedFormula.IsQF.not
  refine (qf_iInf _ fun i => isQF_relabel hD _).inf (qf_iInf _ fun ij => ?_)
  split
  · exact BoundedFormula.IsQF.top
  · exact (qf_iInf _ fun j => (BoundedFormula.IsAtomic.equal _ _).isQF).not

private theorem holds_rowBound {K T α : Type} [LRV.Structure K] (pt : K)
    (enc : T → K) (hinj : Function.Injective enc) (hRV : ∀ z, iRV z ↔ ∃ t, enc t = z)
    {m : ℕ} (D : LRVpt.Formula (α ⊕ Fin m)) (N : ℕ) (a : α → K) :
    Holds pt (rowBound D N) a ↔
      {t : Fin m → T | Holds pt D (Sum.elim a (enc ∘ t))}.Finite ∧
      {t : Fin m → T | Holds pt D (Sum.elim a (enc ∘ t))}.ncard ≤ N := by
  classical
  rw [← GammaParameters.no_injection_iff_finite_ncard_le, rowBound,
    holds_allRV pt enc hinj hRV]
  let row (w : Fin ((N + 1) * m) → T) (i : Fin (N + 1)) (j : Fin m) :=
    w (finProdFinEquiv (i, j))
  have hrow : Function.Surjective row := by
    intro f
    refine ⟨fun a => f (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2, ?_⟩
    funext i j
    simp only [row, Equiv.symm_apply_apply]
  have hd (w : Fin ((N + 1) * m) → T) :
      (∀ ij : Fin (N + 1) × Fin (N + 1),
        Holds pt (if ij.1 = ij.2 then ⊤ else
          ∼(Formula.iInf fun j : Fin m => (Term.var (Sum.inr (finProdFinEquiv (ij.1, j)))).equal
            (Term.var (Sum.inr (finProdFinEquiv (ij.2, j))))))
          (Sum.elim a (enc ∘ w))) ↔ Function.Injective (row w) := by
    constructor
    · intro h i j he
      by_contra hn
      have hh := h (i, j)
      rw [ite_eq_right hn, holds_not, holds_iInf] at hh
      exact hh (fun l => Formula.realize_equal.mpr (congrArg enc (congrFun he l)))
    · intro h ij
      by_cases he : ij.1 = ij.2
      · rw [ite_eq_left he]
        exact (Formula.realize_top (L := LRVpt) (M := Pointed K pt)).mpr trivial
      · rw [ite_eq_right he, holds_not, holds_iInf]
        exact fun hall => he (h (funext fun l => hinj (Formula.realize_equal.mp (hall l))))
  have ha (w : Fin ((N + 1) * m) → T) (i : Fin (N + 1)) :
      Sum.elim a (enc ∘ w) ∘ Sum.elim Sum.inl (fun j => Sum.inr (finProdFinEquiv (i, j))) =
        Sum.elim a (enc ∘ row w i) := by
    funext j
    cases j <;> rfl
  simp only [holds_not, holds_inf, holds_iInf, holds_relabel]
  simp only [ha]
  constructor
  · rintro h ⟨f, hf, hm⟩
    obtain ⟨w, rfl⟩ := hrow f
    exact h w ⟨hm, (hd w).mpr hf⟩
  · intro h w hw
    exact h ⟨row w, (hd w).mp hw.2, hw.1⟩

private theorem uniform_rows (R : HenRealization) {p q k : ℕ} (A : VFCode p q k)
    (s : Params p q → R.base) {W : VFCode.Obj R k}
    (hW : A.Realizes R (Subtype.val ∘ s) W) :
    ∃ N : ℕ, ∀ x : Fin k → VF R.M,
      Holds R.ϖ (rowBound (fibreAt A) N)
        (Sum.elim (Subtype.val ∘ s) (fun i => (x i).val)) := by
  classical
  let X := (rawVFSpace (M := R.M) k).domain
  let E (N : ℕ) : Set (Fin k → R.M) :=
    {x | Holds R.ϖ (rowBound (fibreAt A) N) (Sum.elim (Subtype.val ∘ s) x)}
  let row (x : Fin k → R.M) : Set (Fin A.m → CanonicalRV.RVSort R.M) :=
    {t | Holds R.ϖ (fibreAt A) (Sum.elim (Sum.elim (Subtype.val ∘ s) x) (Subtype.val ∘ t))}
  have hE (N : ℕ) (x : Fin k → R.M) :
      x ∈ E N ↔ (row x).Finite ∧ (row x).ncard ≤ N :=
    holds_rowBound R.ϖ Subtype.val Subtype.val_injective
      (fun z => ⟨fun h => ⟨⟨z, h⟩, rfl⟩, fun ⟨t, h⟩ => h ▸ t.property⟩)
      (fibreAt A) N _
  have hfin (x : Fin k → VF R.M) : (row (vfValues x)).Finite := by
    refine ((W.finite x).preimage (f := fun t j => t (Fin.cast hW.arity j)) ?_).subset ?_
    · intro t _ u _ e
      exact funext fun j => by
        simpa only [Fin.cast_cast, Fin.cast_refl, id_eq] using
          congrFun e (Fin.cast hW.arity.symm j)
    · intro t ht
      exact (hW.dom x t).mpr ((holds_fibreAt A _ _ _ _).mp ht)
  obtain ⟨D, hD, hsub, hcov⟩ := R.S.saturated.definable_finite_subcover_tuple
    (R.S.base : Set R.M) R.S.small X ((rawVFSpace k).definable_domain _)
    (Set.range E) (by rintro _ ⟨d, rfl⟩; exact pointedDefinable R.S R.ϖ R.mem (Subtype.val ∘ s) (fun i => (s i).property) _)
    (by
      intro x hx
      let y := (rawVFSpace k).decode ⟨x, hx⟩
      have hy : vfValues y = x := vfValues_decode ⟨x, hx⟩
      exact ⟨_, Set.mem_range_self (row x).ncard,
        (hE _ _).mpr ⟨hy ▸ hfin y, le_rfl⟩⟩)
  choose index hi using fun V : D => hsub V.property
  let : Fintype D := hD.fintype
  refine ⟨Finset.univ.sup index, fun x => ?_⟩
  obtain ⟨V, hV, hx⟩ := hcov (vfValues x) ⟨x, rfl⟩
  let v : D := ⟨V, hV⟩
  have hv : vfValues x ∈ E (index v) := by rw [hi v]; exact hx
  obtain ⟨hf, hn⟩ := (hE _ _).mp hv
  exact (hE _ _).mpr ⟨hf, hn.trans (Finset.le_sup (Finset.mem_univ v))⟩

/-! ### Coordinate and form bounds -/

private theorem downward_relabel {α β : Type} {φ : LRVpt.Formula α}
    (h : Downward φ) (f : α → β) : Downward (φ.relabel f) := by
  intro M _ _ hc h00 B hB pt hpt s hs
  exact (holds_relabel ⟨pt, hpt⟩ _ f s).mpr
    (h M hc h00 B hB pt hpt (s ∘ f) ((holds_relabel _ _ f _).mp hs))

private def fibreClause {p q k : ℕ} (A : VFCode p q k) (N : ℕ) :
    LRVpt.Formula (Params p q ⊕ BoundVar) :=
  allT (n := k) (m := 0) ((rowBound (fibreAt A) N).relabel
    (Sum.elim (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inl)))

private abbrev den {α : Type} (ω : FormCode α) (j : Fin ω.r) := (ω.pres j).n

private def commonDen {α : Type} (ω : FormCode α) : ℕ := ∏ j, den ω j

private theorem commonDen_pos {α : Type} (ω : FormCode α) : 0 < commonDen ω :=
  Finset.prod_pos fun j _ => (ω.pres j).pos

private theorem den_dvd {α : Type} (ω : FormCode α) (j : Fin ω.r) :
    den ω j ∣ commonDen ω := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)

private def rvVarTerm {α : Type} (i : α) : LRVpt.Term α := PtTerm.rv (Term.var i)

private def formComparison {α β : Type} (ω : FormCode α) (b : β) :
    LRVpt.Formula (β ⊕ Fin ω.r) :=
  PtTerm.le (rvPow (rvVarTerm (Sum.inl b)) (commonDen ω))
    (monomial (den ω) (commonDen ω) Sum.inr)

private def formClause {α β : Type} (ω : FormCode α) (f : α → β) (b : β) :
    LRVpt.Formula β :=
  allRV ((Formula.iInf fun j : Fin ω.r =>
    (ω.pres j).graph.relabel (Sum.elim (Sum.inl ∘ f) (fun _ => Sum.inr j))).imp
      (formComparison ω b))

private theorem formClause_down {α β : Type} {ω : FormCode α} (hω : ω.IsQF)
    (f : α → β) (b : β) : Downward (formClause ω f b) :=
  downward_allRV ((qf_iInf _ fun j => isQF_relabel (hω j) _).imp
    (BoundedFormula.IsAtomic.rel _ _).isQF)

private theorem holds_formClause {α β K T : Type} [LRV.Structure K] (pt : K)
    (enc : T → K) (hinj : Function.Injective enc) (hRV : ∀ z, iRV z ↔ ∃ t, enc t = z)
    (ω : FormCode α) (f : α → β) (b : β) (a : β → K) :
    Holds pt (formClause ω f b) a ↔
      ∀ w : Fin ω.r → T, (∀ j, Holds pt (ω.pres j).graph
        (Sum.elim (a ∘ f) (fun _ => enc (w j)))) →
        Holds pt (formComparison ω b) (Sum.elim a (enc ∘ w)) := by
  rw [formClause, holds_allRV pt enc hinj hRV]
  simp only [holds_imp, holds_iInf, holds_relabel]
  have he (w : Fin ω.r → T) (j : Fin ω.r) :
      Sum.elim a (enc ∘ w) ∘ Sum.elim (Sum.inl ∘ f) (fun _ : Fin 1 => Sum.inr j) =
        Sum.elim (a ∘ f) (fun _ : Fin 1 => enc (w j)) := by
    funext i
    cases i <;> rfl
  simp only [he]

private def addBound {α β : Type} : α ⊕ β → (α ⊕ BoundVar) ⊕ β := Sum.map Sum.inl id

private def boundIndex {α β : Type} : (α ⊕ BoundVar) ⊕ β :=
  Sum.inl (Sum.inr (Sum.inl 0))

private def nonzeroBound {α : Type} : LRVpt.Formula (α ⊕ BoundVar) :=
  ∼((rvVarTerm (Sum.inr (Sum.inl 0))).equal PtTerm.rvZero)

private def coordinateClause {p q k m : ℕ} :
    LRVpt.Formula ((Params p q ⊕ BoundVar) ⊕ (Fin k ⊕ Fin m)) :=
  Formula.iInf fun i : Fin k =>
    PtTerm.le (rvVarTerm boundIndex) (rvVarTerm (Sum.inr (Sum.inl i)))

private def finiteVolumeFormula {p q k : ℕ} (A : VFCode p q k) (N : ℕ) :
    LRVpt.Formula (Params p q ⊕ BoundVar) :=
  nonzeroBound ⊓ fibreClause A N ⊓ allT ((A.dom.relabel addBound).imp
    (coordinateClause ⊓ formClause A.form addBound boundIndex))

private theorem finiteVolumeFormula_down {p q k : ℕ} {A : VFCode p q k}
    (hA : A.IsQF) (N : ℕ) : Downward (finiteVolumeFormula A N) := by
  unfold finiteVolumeFormula nonzeroBound fibreClause coordinateClause
  refine ((downward_of_isQF (BoundedFormula.IsAtomic.equal _ _).isQF.not).inf
    (Downward.allT (downward_relabel (rowBound_down (isQF_relabel hA.1 _) N) _))).inf ?_
  exact (Downward.imp_of_isQF (isQF_relabel hA.1 _)
    ((downward_of_isQF (qf_iInf _ fun _ => (BoundedFormula.IsAtomic.rel _ _).isQF)).inf
      (formClause_down hA.2 _ _))).allT

private theorem realize_model_rv {K α : Type} [LRV.Structure K] (pt : K)
    (a : α → K) (i : α) :
    (rvVarTerm i).realize (M := Pointed K pt) a = iRv (a i) :=
  Term.realize_functions_apply₁ (L := LRVpt) (f := Sum.inl Fn.rvMap) (t := Term.var i)

private theorem model_value_le {M α : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (pt : M) (a : α → M) (u v : LRVpt.Term α) (x y : CanonicalRV.RVSort M)
    (hx : u.realize (M := Pointed M pt) a = x.val)
    (hy : v.realize (M := Pointed M pt) a = y.val) :
    Holds pt (PtTerm.le u v) a ↔ Values.vrv x ≤ Values.vrv y := by
  rw [holds_le, hx, hy, Values.vrv_le_iff]

private theorem holds_model_allT {M α : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (pt : M) {n m : ℕ} (φ : LRVpt.Formula (α ⊕ (Fin n ⊕ Fin m))) (a : α → M) :
    Holds pt (allT φ) a ↔ ∀ (x : Fin n → VF M) (t : Fin m → CanonicalRV.RVSort M),
      Holds pt φ (Sum.elim a (mixedValues (x, t))) := by
  rw [holds_allT]
  constructor
  · exact fun h x t => h _ ⟨fun i => (x i).property, fun i => (t i).property⟩
  · intro h z hz
    let x (i : Fin n) : VF M := ⟨z (Sum.inl i), hz.1 i⟩
    let t (i : Fin m) : CanonicalRV.RVSort M := ⟨z (Sum.inr i), hz.2 i⟩
    have he : mixedValues (x, t) = z := by funext i; cases i <;> rfl
    rw [← he]
    exact h x t

private def boundTuple {K : Type} (e : K) : BoundVar → K :=
  Sum.elim (fun _ => e) Fin.elim0

private theorem bound_witness (R : HenRealization) {p q k : ℕ} (A : VFCode p q k)
    (s : Params p q → R.base) {W : VFCode.Obj R k} (hW : A.Realizes R (Subtype.val ∘ s) W)
    (hb : IsBounded R.hc R.S W) :
    ∃ (e : R.base) (N : ℕ), IsSorted (boundTuple e) ∧
      Holds R.ϖ (finiteVolumeFormula A N)
        (Sum.elim (Subtype.val ∘ s) (boundTuple e.val)) := by
  obtain ⟨γ, ⟨r, hr, hγ⟩, hbounds⟩ := hb
  obtain ⟨e, he, heVF, her⟩ := R.S.isBase.vfGenerated r.val.val hr r.val.property
  obtain ⟨N, hN⟩ := uniform_rows R A s hW
  let v : Params p q → R.M := Subtype.val ∘ s
  let a := Sum.elim v (boundTuple e)
  let z : VF R.M := ⟨e, heVF⟩
  have hz : DiamondIntegral.Section2.rv R.M z = r.val := Subtype.ext her
  have hval : vfValue z = γ.val :=
    (congrArg Values.vrv hz).trans (congrArg Subtype.val hγ)
  have hr₀ : r.val.val ≠ iRVZero := fun h => r.property (Subtype.ext h)
  refine ⟨⟨e, he⟩, N, (isSorted_embedding_iff R.S.base.subtype _).mp
    ⟨fun i => heVF, fun i => i.elim0⟩, ?_⟩
  change Holds R.ϖ (finiteVolumeFormula A N) a
  simp only [finiteVolumeFormula, holds_inf]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [nonzeroBound, holds_not]
    intro h
    have heq := Formula.realize_equal.mp h
    rw [realize_model_rv, realize_rvZero] at heq
    exact hr₀ (her.symm.trans heq)
  · rw [fibreClause, holds_model_allT]
    intro x t
    rw [holds_relabel]
    have heq : Sum.elim a (mixedValues (x, t)) ∘
        Sum.elim (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inl) =
          Sum.elim v (vfValues x) := by funext i; cases i <;> rfl
    rw [heq]
    exact hN x
  · rw [holds_model_allT]
    intro x t
    let y := Sum.elim a (mixedValues (x, t))
    have hy : y ∘ addBound = Sum.elim v (mixedValues (x, t)) := by
      funext i
      cases i <;> rfl
    rw [holds_imp, holds_relabel, hy, holds_inf]
    intro hdom
    let w : W.domain := ⟨(x, fun j => t (Fin.cast hW.arity j)), (hW.dom x t).mpr hdom⟩
    refine ⟨?_, ?_⟩
    · rw [coordinateClause, holds_iInf]
      intro i
      apply (model_value_le R.ϖ y _ _ (DiamondIntegral.Section2.rv R.M z)
        (DiamondIntegral.Section2.rv R.M (x i)) (realize_model_rv _ _ _)
        (realize_model_rv _ _ _)).mpr
      change vfValue z ≤ vfValue (x i)
      rw [hval]
      exact (hbounds w).1 i
    · obtain ⟨δ, hδ, hω⟩ := hW.form w
      have hw : (fun j => (w.val.2 (Fin.cast hW.arity.symm j)).val) = rvValues t := by
        funext j
        change (t (Fin.cast hW.arity (Fin.cast hW.arity.symm j))).val = (t j).val
        rw [Fin.cast_cast, Fin.cast_refl, id_eq]
      apply (holds_formClause R.ϖ Subtype.val Subtype.val_injective
        (fun z => ⟨fun h => ⟨⟨z, h⟩, rfl⟩, fun ⟨t, h⟩ => h ▸ t.property⟩)
        _ _ _ y).mpr
      intro u hu
      have huval (j : Fin A.form.r) : Values.vrv (u j) = (δ j ^ den A.form j).val := by
        obtain ⟨rj, hgraph, hpower⟩ := hδ j
        have hj := hu j
        rw [hy] at hj
        have hm := (hgraph (u j).val (u j).property).mp (by
          rw [hw]
          exact hj)
        rw [show u j = rj.val from Subtype.ext hm, hpower]
        rfl
      let l := commonDen A.form
      let y' := Sum.elim y (rvValues u)
      have hleft := RVView.powTerm (modelView R) R.ϖ y' (rvVarTerm (Sum.inl boundIndex))
        (x := DiamondIntegral.Section2.rv R.M z) (realize_model_rv _ _ _) l
      have hright := realize_monomial (modelView R) R.ϖ y' (den A.form) l Sum.inr u rfl
      apply (model_value_le R.ϖ y' _ _ _ _ hleft hright).mpr
      change RVOperations.vrvHom ((DiamondIntegral.Section2.rv R.M z) ^ l) ≤
        RVOperations.vrvHom (∏ j, u j ^ (l / den A.form j))
      rw [map_pow, map_prod]
      simp only [map_pow]
      change (vfValue z) ^ l ≤ ∏ j, (Values.vrv (u j)) ^ (l / den A.form j)
      rw [hval]
      have hprod : (∏ j, (Values.vrv (u j)) ^ (l / den A.form j)) =
          ((∏ j, δ j) ^ l).val := by
        change _ = Values.gammaValHom ((∏ j, δ j) ^ l)
        rw [map_pow Values.gammaValHom, map_prod Values.gammaValHom]
        exact product_weight_pow _ _ _ _ (fun j => by
          rw [← map_pow Values.gammaValHom]; exact (huval j).symm) (den_dvd A.form)
      rw [hprod]
      change Values.gammaValHom γ ^ l ≤ Values.gammaValHom ((∏ j, δ j) ^ l)
      rw [← map_pow Values.gammaValHom]
      exact pow_le_pow_left' (show γ ≤ ∏ j, δ j from hω ▸ (hbounds w).2) l

/-! ### Local interpretation and the volume estimate -/

private theorem localRV_sorted (L : PointedLocalField) (z : L.K) :
    iRV z ↔ ∃ r : L.RV, Sum.inr r = z :=
  ⟨fun h => (ACVFQE.Models.ConcreteValued.of_rv (vL L.carrier) z h).imp (fun _ e => e.symm),
    fun ⟨r, h⟩ => h ▸ ACVFQE.Models.ConcreteValued.rv_inr (vL L.carrier) r⟩

private theorem local_value_le (L : PointedLocalField) {α : Type} (a : α → L.K)
    (u v : LRVpt.Term α) (r s : L.RV)
    (hr : u.realize (M := Pointed L.K L.pt) a = Sum.inr r)
    (hs : v.realize (M := Pointed L.K L.pt) a = Sum.inr s) :
    Holds L.pt (PtTerm.le u v) a ↔
      RVCalc.vrv (vL L.carrier) s ≤ RVCalc.vrv (vL L.carrier) r := by
  rw [holds_le, hr, hs]
  exact ACVFQE.Models.ConcreteValued.le_inr (vL L.carrier) r s

private theorem local_unit_value_le (L : PointedLocalField) (r s : RVLUnit L.carrier) :
    RVCalc.vrv (vL L.carrier) (some s) ≤ RVCalc.vrv (vL L.carrier) (some r) ↔
      vrvZ L.carrier r ≤ vrvZ L.carrier s := by
  obtain ⟨e, he, her⟩ := RVCalc.rv_surjective (vL L.carrier) r
  obtain ⟨f, hf, hfs⟩ := RVCalc.rv_surjective (vL L.carrier) s
  rw [vrvZ_rv he her, vrvZ_rv hf hfs, ← her, ← hfs, RVCalc.vrv_rv, RVCalc.vrv_rv]
  exact vL_le_iff hf he

private def rvOrder (L : PointedLocalField) : RVLUnit L.carrier →* Multiplicative ℚ where
  toFun r := Multiplicative.ofAdd (vrvZ L.carrier r : ℚ)
  map_one' := by
    rw [vrvZ_rv one_ne_zero (ACVFQE.Models.ConcreteValued.rv_one (vL L.carrier)), ordZ_one]
    rfl
  map_mul' r s := by simp only [vrvZ_mul, Int.cast_add, ofAdd_add]

private theorem local_form_bound (L : PointedLocalField) {α β : Type}
    (ω : FormCode α) (f : α → β) (b : β) (a : β → L.K) (e : L.carrier)
    (he : a b = Sum.inl e) (he₀ : e ≠ 0) (h : Holds L.pt (formClause ω f b) a) :
    ((ordZ L.carrier e : ℚ) : WithTop ℚ) ≤ ω.valueL L (a ∘ f) := by
  classical
  -- The comparison uses the unique local graph witnesses when all of them exist.
  by_cases hall : ∀ j : Fin ω.r, ∃! w, (ω.pres j).HoldsL L (a ∘ f) w
  · let w (j : Fin ω.r) := (hall j).choose
    have hw (j : Fin ω.r) : (ω.pres j).HoldsL L (a ∘ f) (w j) := (hall j).choose_spec.1
    obtain ⟨r, hr⟩ : ∃ r : RVLUnit L.carrier, rvL L.carrier e = some r :=
      ⟨_, RVCalc.rv_of_ne he₀⟩
    let d := commonDen ω
    let y := Sum.elim a (fun j => L.rvPt (w j))
    have hcmp := (holds_formClause L.pt Sum.inr Sum.inr_injective (localRV_sorted L)
      ω f b a).mp h (fun j => some (w j)) hw
    have hl := RVView.powTerm (localView L) L.pt y (rvVarTerm (Sum.inl b))
      (x := (r : WithZero (RVLUnit L.carrier)))
      ((rvTermVal L y (Term.var (Sum.inl b)) e he).trans (congrArg Sum.inr hr)) d
    have hu := realize_monomial (localView L) L.pt y (den ω) d Sum.inr
      (fun j => (w j : WithZero (RVLUnit L.carrier))) rfl
    let v := ∏ j, w j ^ (d / den ω j)
    have hv : (v : WithZero (RVLUnit L.carrier)) =
        ∏ j, (w j : WithZero (RVLUnit L.carrier)) ^ (d / den ω j) := by
      have hcoe := map_prod (WithZero.coeMonoidHom (α := RVLUnit L.carrier))
        (fun j => w j ^ (d / den ω j)) Finset.univ
      change (v : WithZero (RVLUnit L.carrier)) =
        ∏ j, ((w j ^ (d / den ω j) : RVLUnit L.carrier) : WithZero (RVLUnit L.carrier)) at hcoe
      simpa only [WithZero.coe_pow] using hcoe
    have hl' : (rvPow (rvVarTerm (Sum.inl b)) d).realize (M := Pointed L.K L.pt) y =
        Sum.inr (some (r ^ d)) := by
      rw [← WithZero.coe_pow] at hl
      exact hl
    have hpow := (local_unit_value_le L (r ^ d) v).mp
      ((local_value_le L y _ _ (some (r ^ d)) (some v)
        hl' (by rw [← hv] at hu; exact hu)).mp hcmp)
    have hpowQ : (vrvZ L.carrier (r ^ d) : ℚ) ≤ (vrvZ L.carrier v : ℚ) := by
      exact_mod_cast hpow
    change rvOrder L (r ^ d) ≤ rvOrder L v at hpowQ
    have hv' : rvOrder L v = ∏ j, (rvOrder L (w j)) ^ (d / den ω j) := by
      simp only [v, map_prod, map_pow]
    rw [map_pow, hv'] at hpowQ
    change Multiplicative.ofAdd ((d : ℚ) * (vrvZ L.carrier r : ℚ)) ≤
      ∏ j, Multiplicative.ofAdd (((d / den ω j : ℕ) : ℚ) * (vrvZ L.carrier (w j) : ℚ))
      at hpowQ
    rw [← ofAdd_sum, vrvZ_rv he₀ hr] at hpowQ
    change (d : ℚ) * (ordZ L.carrier e : ℚ) ≤
      ∑ j, ((d / den ω j : ℕ) : ℚ) * (vrvZ L.carrier (w j) : ℚ) at hpowQ
    have hd (j : Fin ω.r) : (den ω j : ℚ) ≠ 0 := by
      exact_mod_cast (ω.pres j).pos.ne'
    have hcoef (j : Fin ω.r) : ((d / den ω j : ℕ) : ℚ) = (d : ℚ) / (den ω j : ℚ) := by
      apply (eq_div_iff (hd j)).mpr
      exact_mod_cast Nat.div_mul_cancel (den_dvd ω j)
    simp only [hcoef, div_mul_eq_mul_div, mul_div_assoc, ← Finset.mul_sum] at hpowQ
    have hval (j : Fin ω.r) : (ω.pres j).valueL L (a ∘ f) =
        (((vrvZ L.carrier (w j) : ℚ) / (den ω j : ℚ) : ℚ) : WithTop ℚ) := by
      rw [PresCode.valueL, dite_eq_left (hall j)]
    rw [FormCode.valueL, Finset.sum_congr rfl (fun j _ => hval j), ← WithTop.coe_sum,
      WithTop.coe_le_coe]
    exact le_of_mul_le_mul_left hpowQ (by exact_mod_cast commonDen_pos ω)
  · push Not at hall
    -- A presentation without a unique value gives the form value ∞.
    obtain ⟨j, hj⟩ := hall
    have htop : ω.valueL L (a ∘ f) = ⊤ := by
      rw [FormCode.valueL, WithTop.sum_eq_top]
      exact ⟨j, Finset.mem_univ j, by rw [PresCode.valueL, dite_eq_right hj]⟩
    rw [htop]
    exact le_top

private theorem qpowQ_mono_bound (L : PointedLocalField) (e : L.carrier) (ω : WithTop ℚ)
    (h : ((ordZ L.carrier e : ℚ) : WithTop ℚ) ≤ ω) :
    qpowQ L.carrier ω ≤ qpow L.carrier (ordZ L.carrier e) := by
  rw [← qpowQ_coe_int]
  cases ω using WithTop.recTopCoe with
  | top => exact zero_le
  | coe r =>
    apply ENNReal.rpow_le_rpow_of_exponent_le
    · exact_mod_cast (one_lt_q L.carrier).le
    · exact neg_le_neg (by exact_mod_cast (WithTop.coe_le_coe.mp h))

private theorem volume_lt_top_of_bounds {p q k : ℕ} (A : VFCode p q k) (hA : A.IsQF)
    (L : PointedLocalField) (b : Fin p → L.carrier) (c : Fin q → L.RV)
    (e : L.carrier) (N : ℕ)
    (hrows : ∀ x,
      {t | x ∈ A.fibreL L b c t}.Finite ∧ {t | x ∈ A.fibreL L b c t}.ncard ≤ N)
    (hbound : ∀ x t, x ∈ A.fibreL L b c t →
      (∀ i, vL L.carrier (x i) ≤ vL L.carrier e) ∧
        ((ordZ L.carrier e : ℚ) : WithTop ℚ) ≤ A.formL L b c x t) :
    A.volL L b c < ⊤ := by
  classical
  let μ := haarPi L.carrier k
  let ball : Set L.carrier := {z | vL L.carrier z ≤ vL L.carrier e}
  let cube : Set (Fin k → L.carrier) := Set.univ.pi (fun _ => ball)
  let C := qpow L.carrier (ordZ L.carrier e)
  let F (t : Fin A.m → L.RV) := A.fibreL L b c t
  -- Use measurable constant bounds on the fibres before exchanging the sum and integral.
  let g (t : Fin A.m → L.RV) := (F t).indicator (fun _ => C)
  have hm (t : Fin A.m → L.RV) : MeasurableSet (F t) := borel L A.dom hA.1 b c t
  let _ : Countable L.RV := countableRV L
  have hsum (x : Fin k → L.carrier) :
      ∑' t, g t x ≤ cube.indicator (fun _ => (N : ℝ≥0∞) * C) x := by
    by_cases hx : x ∈ cube
    · rw [Set.indicator_of_mem hx]
      let row := {t | x ∈ F t}
      obtain ⟨hf, hn⟩ := hrows x
      let _ : Fintype row := hf.fintype
      have heq (t : Fin A.m → L.RV) : g t x = row.indicator (fun _ => C) t := by
        change (F t).indicator (fun _ => C) x = row.indicator (fun _ => C) t
        by_cases ht : t ∈ row
        · rw [Set.indicator_of_mem (show x ∈ F t from ht), Set.indicator_of_mem ht]
        · rw [Set.indicator_of_notMem (show x ∉ F t from ht), Set.indicator_of_notMem ht]
      simp_rw [heq]
      rw [← tsum_subtype row (fun _ => C), tsum_fintype, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, Set.fintypeCard_eq_ncard]
      exact mul_le_mul_left (by exact_mod_cast hn) C
    · rw [Set.indicator_of_notMem hx]
      have hzero (t : Fin A.m → L.RV) : g t x = 0 := by
        apply Set.indicator_of_notMem
        exact fun ht => hx (fun i _ => (hbound x t ht).1 i)
      simp only [hzero, tsum_zero, le_rfl]
  have hball : haar L.carrier ball < ⊤ :=
    (IsNonarchimedeanLocalField.isCompact_closedBall L.carrier (vL L.carrier e)).measure_lt_top
  have hcube : μ cube < ⊤ := by
    change haarPi L.carrier k cube < ⊤
    rw [haarPi_pi]
    exact ENNReal.prod_lt_top (fun _ _ => hball)
  have hC : C < ⊤ := by
    have hq : (Section2.q L.carrier : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (Nat.zero_lt_one.trans (one_lt_q L.carrier)).ne'
    exact ENNReal.zpow_lt_top hq (ENNReal.natCast_ne_top _) _
  calc
    A.volL L b c ≤ ∑' t, ∫⁻ x, g t x ∂μ := by
      apply ENNReal.tsum_le_tsum
      intro t
      rw [show g t = (F t).indicator (fun _ => C) from rfl, lintegral_indicator (hm t)]
      exact setLIntegral_mono' (hm t) fun x hx =>
        qpowQ_mono_bound L e _ (hbound x t hx).2
    _ = ∫⁻ x, (∑' t, g t x) ∂μ :=
      (lintegral_tsum fun t => (measurable_const.indicator (hm t)).aemeasurable).symm
    _ ≤ ∫⁻ x, cube.indicator (fun _ => (N : ℝ≥0∞) * C) x ∂μ := lintegral_mono hsum
    _ ≤ ((N : ℝ≥0∞) * C) * μ cube := lintegral_indicator_const_le _ _
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hC) hcube

private theorem finiteVolumeFormula_local {p q k : ℕ} (A : VFCode p q k) (hA : A.IsQF)
    (L : PointedLocalField) (b : Fin p → L.carrier) (c : Fin q → L.RV)
    (e : L.carrier) (N : ℕ)
    (h : Holds L.pt (finiteVolumeFormula A N) (Sum.elim (L.assign b c) (boundTuple (Sum.inl e)))) :
    A.volL L b c < ⊤ := by
  let a := Sum.elim (L.assign b c) (boundTuple (Sum.inl e))
  change Holds L.pt (finiteVolumeFormula A N) a at h
  simp only [finiteVolumeFormula, holds_inf] at h
  obtain ⟨⟨hne, hrows⟩, hbdd⟩ := h
  have he : e ≠ 0 := by
    rw [nonzeroBound, holds_not] at hne
    intro he
    apply hne
    apply Formula.realize_equal.mpr
    rw [rvVarTerm, rvTermVal L a _ e rfl, realize_rvZero,
      ACVFQE.Models.ConcreteValued.rvZero_eq]
    simp only [he, rvL, RVCalc.rv_zero]
  apply volume_lt_top_of_bounds A hA L b c e N
  · intro x
    rw [fibreClause, PointedLocalField.holds_allT] at hrows
    have hh := (holds_relabel _ _ _ _).mp (hrows x Fin.elim0)
    have heq : Sum.elim a (L.assign x (Fin.elim0 : Fin 0 → L.RV)) ∘
        Sum.elim (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inl) =
          Sum.elim (L.assign b c) (fun i => Sum.inl (x i)) := by
      funext i
      cases i <;> rfl
    rw [heq] at hh
    have hr := (holds_rowBound L.pt Sum.inr Sum.inr_injective (localRV_sorted L)
      (fibreAt A) N _).mp hh
    have heq' : {t | x ∈ A.fibreL L b c t} =
        {t | Holds L.pt (fibreAt A)
          (Sum.elim (Sum.elim (L.assign b c) (fun i => Sum.inl (x i))) (Sum.inr ∘ t))} := by
      ext t
      exact (holds_fibreAt A L.pt _ _ _).symm
    rwa [heq']
  · intro x t hx
    rw [PointedLocalField.holds_allT] at hbdd
    let y := Sum.elim a (L.assign x t)
    have hy : y ∘ addBound = A.assignL L b c x t := by funext i; cases i <;> rfl
    have hh := (holds_imp _ _ _ y).mp (hbdd x t) ((holds_relabel _ _ _ _).mpr (hy ▸ hx))
    obtain ⟨hcoord, hform⟩ := (holds_inf _ _ _ y).mp hh
    refine ⟨?_, ?_⟩
    · rw [coordinateClause, holds_iInf] at hcoord
      intro i
      have hle := (local_value_le L y _ _ (rvL L.carrier e) (rvL L.carrier (x i))
        (rvTermVal L y (Term.var boundIndex) e rfl)
        (rvTermVal L y (Term.var (Sum.inr (Sum.inl i))) (x i) rfl)).mp (hcoord i)
      simpa only [rvL, RVCalc.vrv_rv] using hle
    · rw [VFCode.formL, ← hy]
      exact local_form_bound L _ _ _ y e rfl he hform

set_option linter.unusedVariables false in
/-- **Lemma 5.3, the finite-volume certificate.** Let `𝕄 ⊨ HEN₀`
(a henselian realization `R`) and let `W` be a bounded object of `μVF[k]_𝕄` defined by the
quantifier-free code `A` at the sorted tuple `s` of `𝕄`. Then `vol_L(A_{b, c}) < ∞` is
certified at `(𝕄, s)`. -/
theorem bounded_finite_certified (R : HenRealization) {p q k : ℕ} (A : VFCode p q k)
    (hA : A.IsQF) (s : Fin p ⊕ Fin q → R.base) (hs : IsSorted s) (W : VFCode.Obj R k)
    (hW : A.Realizes R (Subtype.val ∘ s) W) (hb : IsBounded R.hc R.S W) :
    CertifiedAt (fun L b c => A.volL L b c < ⊤) R.basePt s := by
  obtain ⟨e, N, he, h⟩ := bound_witness R A s hW hb
  let Θ := finiteVolumeFormula A N
  refine ⟨exT Θ, ?_, (holds_exT _ _ _).mpr ⟨boundTuple e, he, ?_⟩⟩
  · intro L b c hlocal
    obtain ⟨f, t, hf⟩ := (PointedLocalField.holds_exT L Θ (L.assign b c)).mp hlocal
    have htuple : L.assign f t = boundTuple (Sum.inl (f 0)) := by
      funext i
      rcases i with i | i
      · rw [Fin.eq_zero i]
        rfl
      · exact i.elim0
    rw [htuple] at hf
    exact finiteVolumeFormula_local A hA L b c (f 0) N hf
  · apply R.holds_base_of_downward (finiteVolumeFormula_down hA N)
    have hassign : Subtype.val ∘ Sum.elim s (boundTuple e) =
        Sum.elim (Subtype.val ∘ s) (boundTuple e.val) := by
      funext i
      rcases i with i | (i | i)
      · rfl
      · rfl
      · exact i.elim0
    rwa [hassign]

section Tuple

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
  (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M)
  {r : ℕ} (a : Fin r → VF M)
  (hS : S.base = generatedBase hc ϖ (fun j => (a j).val))
  (hhens : Section3.IsHenselian S.base)
  {I : Type 1} (F : Filter I) (localField : I → PointedLocalField)
  (aL : (i : I) → Fin r → (localField i).carrier)

local notation "s" => (Sum.elim (Subtype.val ∘ a) Fin.elim0)

variable (hMatch : TupleMatching ϖ (Sum.elim (Subtype.val ∘ a) Fin.elim0) F localField aL)

include hv hU hS hhens hMatch in
/-- Over `dcl(ϖ, a)` for a VF tuple `a`, a bounded object with a quantifier-free code `c` at `a`
has `vol_L(c) < ∞` at the local tuples `aL i`, for `F`-almost every `i`, whenever these tuples
match `a` along `F` (`TupleMatching`). The bound witness of `bound_witness` lies in `dcl(ϖ, a)`;
it is defined by a singleton formula at `a`, and the resulting downward formula at `a` is
transferred by the matching hypothesis. -/
theorem bounded_eventually_finite_tuple {k : ℕ} (A : Obj hc S k) (hA : IsBounded hc S A)
    (c : VFCode r 0 k) (hcq : c.IsQF)
    (hcA : c.RealizesIn hc S.toGammaGroundContext.base ϖ s A) :
    ∀ᶠ i in F, c.volL (localField i) (aL i) Fin.elim0 < ⊤ := by
  let R := tupleRealization hc hv ϖ hU S (fun j => (a j).val) hS hhens
  have hmem (j : Fin r) : (a j).val ∈ S.base := by
    rw [hS]
    exact subset_definableClosure _ (Set.mem_insert_of_mem _ ⟨j, rfl⟩)
  let sb : Params r 0 → R.base := Sum.elim (fun j => ⟨(a j).val, hmem j⟩) Fin.elim0
  have hsb : Subtype.val ∘ sb = s := by
    funext i
    rcases i with i | i
    · rfl
    · exact i.elim0
  have hreal : c.Realizes R (Subtype.val ∘ sb) A := by
    rw [hsb]
    exact hcA
  obtain ⟨e, N, he, hbound⟩ := bound_witness R c sb hreal hA
  rw [hsb] at hbound
  have hemem : e.val ∈ generatedBase hc ϖ (fun j => (a j).val) := hS ▸ e.property
  obtain ⟨ψ, hψq, hψ⟩ := singletonFormula_tuple hc (pt := ϖ) (fun j => (a j).val) hemem
  let g : Fin r ⊕ Fin 1 → Params r 0 ⊕ BoundVar :=
    Sum.elim (Sum.inl ∘ Sum.inl) (fun _ => Sum.inr (Sum.inl 0))
  let D : LRVpt.Formula (Params r 0 ⊕ BoundVar) := ψ.relabel g
  let Θ := finiteVolumeFormula c N
  -- The unique definable VF witness at `a` survives passage to each henselian base.
  let σ : LRVpt.Formula (Params r 0) := exUniqueT D ⊓ allT (D.imp Θ)
  have hD : D.IsQF := isQF_relabel hψq _
  have hdown : Downward σ :=
    (downward_exUniqueT hD).inf
      (Downward.imp_of_isQF hD (finiteVolumeFormula_down hcq N)).allT
  have hdef (u : BoundVar → M) :
      Holds ϖ D (Sum.elim s u) ↔ u (Sum.inl 0) = e.val := by
    change Holds ϖ (ψ.relabel g) _ ↔ _
    rw [holds_relabel]
    have hcomp : Sum.elim s u ∘ g =
        Sum.elim (fun j => (a j).val) (fun _ : Fin 1 => u (Sum.inl 0)) := by
      funext i
      rcases i with i | i
      · rfl
      · rfl
    rw [hcomp, hψ]
  have heq (u : BoundVar → M) (hu : u (Sum.inl 0) = e.val) : u = boundTuple e.val := by
    funext i
    rcases i with i | i
    · rw [Fin.eq_zero i]
      exact hu
    · exact i.elim0
  have hholds : Holds ϖ σ s := by
    change Holds ϖ (exUniqueT D ⊓ allT (D.imp Θ)) s
    rw [holds_inf, holds_exUniqueT, holds_allT]
    have hes : IsSorted (boundTuple e.val) := by
      have hcomp : R.S.base.subtype ∘ boundTuple e = boundTuple e.val := by
        funext i
        rcases i with i | i
        · rfl
        · exact i.elim0
      rw [← hcomp]
      exact (isSorted_embedding_iff R.S.base.subtype (boundTuple e)).mpr he
    refine ⟨⟨⟨boundTuple e.val, hes⟩, (hdef _).mpr rfl,
      fun u hu => Subtype.ext (heq u.val ((hdef _).mp hu))⟩, ?_⟩
    intro u _
    rw [holds_imp]
    intro hu
    rw [heq u ((hdef _).mp hu)]
    exact hbound
  filter_upwards [hMatch σ hdown hholds] with i hi
  let L := localField i
  change Holds L.pt (exUniqueT D ⊓ allT (D.imp Θ)) (L.assign (aL i) Fin.elim0) at hi
  rw [holds_inf] at hi
  obtain ⟨x, hx, _⟩ := (PointedLocalField.holds_exUniqueT L D _).mp hi.1
  have hΘ := (holds_imp _ _ _ _).mp ((PointedLocalField.holds_allT L _ _).mp
    hi.2 x.1 x.2) hx
  have htuple : L.assign x.1 x.2 = boundTuple (Sum.inl (x.1 0)) := by
    funext j
    rcases j with j | j
    · rw [Fin.eq_zero j]
      rfl
    · exact j.elim0
  rw [htuple] at hΘ
  exact finiteVolumeFormula_local c hcq L (aL i) Fin.elim0 (x.1 0) N hΘ

end Tuple

section Pointed

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
  (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
  (hhens : Section3.IsHenselian S.base)

omit [M ⊨ Axioms.ACVF] [CharZero (VF M)] in
/-- The empty VF tuple: its assignment is `noParams`. -/
private theorem emptyTuple_assign :
    Sum.elim (Subtype.val ∘ (Fin.elim0 : Fin 0 → VF M)) Fin.elim0 =
      (noParams : Fin 0 ⊕ Fin 0 → M) :=
  Subsingleton.elim _ _

omit [CharZero (VF M)] in
include hS in
/-- `𝕊_ϖ = dcl(ϖ, ∅)`. -/
private theorem pointedBase_generated :
    S.base = generatedBase hc ϖ (fun j => ((Fin.elim0 : Fin 0 → VF M) j).val) :=
  hS.trans (generatedBase_zero hc ϖ _).symm

include hv hU hS hhens in
/-- The empty local tuples match the empty VF tuple along `largeP`. -/
private theorem pointed_tupleMatching :
    TupleMatching ϖ (Sum.elim (Subtype.val ∘ (Fin.elim0 : Fin 0 → VF M)) Fin.elim0)
      largeP id (fun _ => Fin.elim0) := by
  rw [emptyTuple_assign]
  exact tupleMatching_noParams (pointedRealization hc hv ϖ hU S hS hhens) hU

include hv hU hS hhens in
/-- Over `𝕊_ϖ`, a bounded object with a parameter-free quantifier-free code `c` has
`vol_L(c) < ∞` for `p_L` large. -/
theorem bounded_eventually_finite {k : ℕ} (A : Obj hc S k) (hA : IsBounded hc S A)
    (c : VFCode 0 0 k) (hcq : c.IsQF)
    (hcA : c.RealizesIn hc S.toGammaGroundContext.base ϖ noParams A) :
    ∀ᶠ L in largeP, c.volL L Fin.elim0 Fin.elim0 < ⊤ := by
  have hcA' : c.RealizesIn hc S.toGammaGroundContext.base ϖ
      (Sum.elim (Subtype.val ∘ (Fin.elim0 : Fin 0 → VF M)) Fin.elim0) A := by
    rw [emptyTuple_assign]
    exact hcA
  exact bounded_eventually_finite_tuple hc hv ϖ hU S Fin.elim0
    (pointedBase_generated hc ϖ S hS) hhens largeP id (fun _ => Fin.elim0)
    (pointed_tupleMatching hc hv ϖ hU S hS hhens) A hA c hcq hcA'

end Pointed

end SpecializingHK.PaperI.Section5
