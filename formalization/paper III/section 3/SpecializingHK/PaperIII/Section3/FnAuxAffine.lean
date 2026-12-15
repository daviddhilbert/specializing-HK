import SpecializingHK.PaperIII.Section3.Bridge

/-!
# Affine transport of fibre codes

Quantifier elimination gives a code for the inverse image of each domain and form formula
under an affine substitution. Quantifier-free transfer compares these codes at corresponding
points over local fields of large residue characteristic.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal Matrix
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section2 (VF)
open DiamondIntegral.Section6 DiamondIntegral.Section7 FourierSection2
open ACVFQE.Models.HenselianTheory (FieldInterpretation)

namespace SpecializingHK.PaperIII.Section3.AffineAux

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5

private theorem subst_isQF {α β : Type} {p : LRVpt.Formula α} (hp : p.IsQF)
    (f : α → LRVpt.Term β) : (p.subst f).IsQF := by
  induction hp with
  | falsum => exact BoundedFormula.isQF_bot
  | of_isAtomic h =>
    cases h
    · exact (BoundedFormula.IsAtomic.equal _ _).isQF
    · exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ h₁ h₂ => exact h₁.imp h₂

theorem pointed_qe {M α : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (pt : M) (p : LRVpt.Formula α) :
    ∃ q : LRVpt.Formula α, q.IsQF ∧ ∀ a, Holds pt q a ↔ Holds pt p a := by
  let θ : LRV.Formula (Unit ⊕ α) := BoundedFormula.constantsVarsEquiv p
  obtain ⟨χ, hχ, hqe⟩ := LocalAssembly.fullQE (Unit ⊕ α) 0 θ
  let f : (Unit ⊕ α) ⊕ Fin 0 → LRVpt.Term α :=
    Sum.elim (Sum.elim (fun _ => tPt) Term.var) Fin.elim0
  have liftQF {q : LRV.BoundedFormula (Unit ⊕ α) 0} (hq : q.IsQF) :
      (incl.onFormula q.toFormula).IsQF := by
    induction hq with
    | falsum => exact BoundedFormula.isQF_bot
    | of_isAtomic h =>
      cases h
      · exact (BoundedFormula.IsAtomic.equal _ _).isQF
      · exact (BoundedFormula.IsAtomic.rel _ _).isQF
    | imp _ _ h₁ h₂ => exact h₁.imp h₂
  refine ⟨(incl.onFormula χ.toFormula).subst f, subst_isQF (liftQF hχ) f, fun a => ?_⟩
  change ((incl.onBoundedFormula χ.toFormula).subst f).Realize
    (M := Pointed M pt) a default ↔ p.Realize (M := Pointed M pt) a
  rw [BoundedFormula.realize_subst, LHom.realize_onBoundedFormula]
  have ha : (fun i => (f i).realize (M := Pointed M pt) a) =
      Sum.elim (Sum.elim (fun _ => pt) a) Fin.elim0 := by
    funext i
    rcases i with (i | i) | i
    · rfl
    · rfl
    · exact i.elim0
  rw [ha]
  change χ.toFormula.Realize (M := M) (Sum.elim (Sum.elim (fun _ => pt) a) Fin.elim0) ↔ _
  rw [BoundedFormula.realize_toFormula, Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hm : M ⊨ CanonicalTheory.CanonicalACVF :=
    CanonicalTheory.model_CanonicalACVF_iff.mpr ⟨inferInstance, hc⟩
  exact (hqe M hm _ Fin.elim0).symm.trans
    (BoundedFormula.realize_constantsVarsEquiv (M := Pointed M pt) (φ := p)
      (v := a) (xs := default))

theorem holds_relabel {M α β : Type} [LRV.Structure M] {pt : M}
    (p : LRVpt.Formula α) (f : α → β) (a : β → M) :
    Holds pt (p.relabel f) a ↔ Holds pt p (a ∘ f) := by
  apply Formula.realize_relabel

private theorem iInf_isQF {α β : Type} [Finite β] (f : β → LRVpt.Formula α)
    (hf : ∀ i, (f i).IsQF) : (Formula.iInf f).IsQF := by
  have fold (l : List β) : ((l.map f).foldr (· ⊓ ·) ⊤).IsQF := by
    induction l with
    | nil => exact BoundedFormula.IsQF.top
    | cons a l ih => exact (hf a).inf ih
  unfold Formula.iInf BoundedFormula.iInf
  exact fold _

/-- Transfer a universally valid quantifier-free formula to local fields. -/
theorem eventually_holds {M α : Type} [LRV.Structure M] [Finite α]
    {pt : M} (hU : ModelsTheory pt ACVFpt) {p : LRVpt.Formula α} (hp : p.IsQF)
    (h : ∀ a, Holds pt p a) : ∀ᶠ L in largeP, ∀ a, Holds L.pt p a := by
  let q : LRVpt.Formula (Empty ⊕ α) := p.relabel Sum.inr
  let σ := Formula.iAlls α q
  have hsem {K : Type} [LRV.Structure K] (u : K) (a : Empty → K) :
      Holds u σ a ↔ ∀ b : α → K, Holds u p b := by
    change σ.Realize (M := Pointed K u) a ↔ _
    rw [Formula.realize_iAlls]
    exact forall_congr' fun b => (holds_relabel p Sum.inr (Sum.elim a b)).trans
      (by rw [Sum.elim_comp_inr])
  have hdown : Downward σ := by
    intro K _ _ hcan h00 N hN u hu a ha
    apply (hsem _ _).mpr
    intro b
    apply downward_of_isQF hp K hcan h00 N hN u hu b
    exact (hsem _ _).mp ha (Subtype.val ∘ b)
  have hσ : Models pt σ := (hsem pt default).mpr h
  exact ((eventually_largeP_iff _).mpr (eventually_of_downward hdown hU hσ)).mono
    fun L hL => (hsem L.pt Empty.elim).mp (by
      change σ.Realize (M := Pointed L.K L.pt) _
      change σ.Realize (M := Pointed L.K L.pt) _ at hL
      exact (congrArg (σ.Realize (M := Pointed L.K L.pt)) (Subsingleton.elim _ _)).mp hL)

private def singletonTuple {ι : Type} [Finite ι]
    (p : ι → LRVpt.Formula (Fin 1 ⊕ Fin 0)) : LRVpt.Formula ι :=
  Formula.iInf fun i => (p i).relabel (Sum.elim (fun _ => i) Fin.elim0)

private theorem singletonTuple_isQF {ι : Type} [Finite ι]
    {p : ι → LRVpt.Formula (Fin 1 ⊕ Fin 0)} (hp : ∀ i, (p i).IsQF) :
    (singletonTuple p).IsQF := iInf_isQF _ fun i => isQF_relabel (hp i) _

private theorem holds_singletonTuple {M ι : Type} [LRV.Structure M] [Finite ι]
    {pt : M} (p : ι → LRVpt.Formula (Fin 1 ⊕ Fin 0)) (a : ι → M) :
    Holds pt (singletonTuple p) a ↔ ∀ i, Holds pt (p i) (Sum.elim ![a i] Fin.elim0) := by
  change (Formula.iInf _).Realize (M := Pointed M pt) a ↔ _
  rw [Formula.realize_iInf]
  refine forall_congr' fun i => (holds_relabel _ _ _).trans ?_
  apply iff_of_eq
  apply congrArg (Holds pt (p i))
  funext j
  rcases j with j | j
  · rw [Fin.eq_zero j]; rfl
  · exact j.elim0

private def vfSorts {α ι : Type} [Finite ι] (f : ι → α) : LRVpt.Formula α :=
  Formula.iInf fun i => PtTerm.isVF (Term.var (f i))

private theorem vfSorts_isQF {α ι : Type} [Finite ι] (f : ι → α) : (vfSorts f).IsQF :=
  iInf_isQF _ fun _ => (BoundedFormula.IsAtomic.rel _ _).isQF

private theorem holds_vfSorts {M α ι : Type} [LRV.Structure M] [Finite ι]
    {pt : M} (f : ι → α) (a : α → M) : Holds pt (vfSorts f) a ↔ ∀ i, iVF (a (f i)) := by
  change (Formula.iInf _).Realize (M := Pointed M pt) a ↔ _
  rw [Formula.realize_iInf]
  exact forall_congr' fun _ => Formula.realize_rel₁

private def vfZero {α : Type} : LRVpt.Term α := Term.func (Sum.inl Fn.vfZero) Fin.elim0

private def vfAdd {α : Type} (s t : LRVpt.Term α) : LRVpt.Term α :=
  Term.func (Sum.inl Fn.vfAdd) ![s, t]

private def vfMul {α : Type} (s t : LRVpt.Term α) : LRVpt.Term α :=
  Term.func (Sum.inl Fn.vfMul) ![s, t]

private def vfSum {α : Type} : {n : ℕ} → (Fin n → LRVpt.Term α) → LRVpt.Term α
  | 0, _ => vfZero
  | n + 1, t => vfAdd (t 0) (vfSum (fun j : Fin n => t j.succ))

section Field

variable {K Γ M α : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] [LRV.Structure M]
  {v : Valuation K Γ} (F : FieldInterpretation (M := M) v) (pt : M) (a : α → M)

private lemma realize_zero : (vfZero : LRVpt.Term α).realize (M := Pointed M pt) a = F.pack 0 := by
  change Structure.funMap (L := LRV) (M := M) Fn.vfZero _ = _
  exact (congrArg (Structure.funMap (L := LRV) (M := M) Fn.vfZero)
    (Subsingleton.elim _ (Fin.elim0 : Fin 0 → M))).trans F.zero.symm

private lemma realize_add {s t : LRVpt.Term α} {x y : K}
    (hs : s.realize (M := Pointed M pt) a = F.pack x)
    (ht : t.realize (M := Pointed M pt) a = F.pack y) :
    (vfAdd s t).realize (M := Pointed M pt) a = F.pack (x + y) := by
  refine (Term.realize_functions_apply₂ (M := Pointed M pt) (f := Sum.inl Fn.vfAdd)
    (t₁ := s) (t₂ := t) (v := a)).trans ?_
  change iVFAdd _ _ = _
  rw [hs, ht, F.add]

private lemma realize_mul {s t : LRVpt.Term α} {x y : K}
    (hs : s.realize (M := Pointed M pt) a = F.pack x)
    (ht : t.realize (M := Pointed M pt) a = F.pack y) :
    (vfMul s t).realize (M := Pointed M pt) a = F.pack (x * y) := by
  refine (Term.realize_functions_apply₂ (M := Pointed M pt) (f := Sum.inl Fn.vfMul)
    (t₁ := s) (t₂ := t) (v := a)).trans ?_
  change iVFMul _ _ = _
  rw [hs, ht, F.mul]

private lemma realize_sum {n : ℕ} (t : Fin n → LRVpt.Term α) (x : Fin n → K)
    (h : ∀ j, (t j).realize (M := Pointed M pt) a = F.pack (x j)) :
    (vfSum t).realize (M := Pointed M pt) a = F.pack (∑ j, x j) := by
  induction n with
  | zero => rw [vfSum, Fin.sum_univ_zero, realize_zero F]
  | succ n ih =>
    rw [vfSum, Fin.sum_univ_succ]
    exact realize_add F pt a (h 0) (ih (fun j => t j.succ) (fun j => x j.succ)
      (fun j => h j.succ))

end Field

private abbrev Coeff (n : ℕ) := (Fin n × Fin n) ⊕ Fin n

private def coefficients {K : Type} {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (w : Fin n → K) :
    Coeff n → K := Sum.elim (fun p => A p.1 p.2) w

private def affineGraph {α : Type} {n : ℕ} (c : Coeff n → α) (x y : Fin n → α) : LRVpt.Formula α :=
  Formula.iInf fun i : Fin n => (Term.var (y i)).equal
    (vfAdd (vfSum fun j => vfMul (Term.var (c (Sum.inl (i, j)))) (Term.var (x j)))
      (Term.var (c (Sum.inr i))))

private lemma affineGraph_isQF {α : Type} {n : ℕ} (c : Coeff n → α) (x y : Fin n → α) :
    (affineGraph c x y).IsQF := iInf_isQF _ fun _ => (BoundedFormula.IsAtomic.equal _ _).isQF

private lemma holds_affineGraph {K Γ M α : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    [LRV.Structure M] {v : Valuation K Γ} (F : FieldInterpretation (M := M) v)
    {pt : M} (a : α → M) {n : ℕ} (c : Coeff n → α) (x y : Fin n → α)
    (A : Matrix (Fin n) (Fin n) K) (w u z : Fin n → K)
    (hc : a ∘ c = F.pack ∘ coefficients A w) (hx : a ∘ x = F.pack ∘ u)
    (hy : a ∘ y = F.pack ∘ z) :
    Holds pt (affineGraph c x y) a ↔ z = A *ᵥ u + w := by
  change (Formula.iInf _).Realize (M := Pointed M pt) a ↔ _
  rw [Formula.realize_iInf, funext_iff]
  refine forall_congr' fun i => ?_
  rw [Formula.realize_equal, Term.realize_var]
  have hr : (vfAdd (vfSum (fun j => vfMul (Term.var (c (Sum.inl (i, j)))) (Term.var (x j))))
      (Term.var (c (Sum.inr i)))).realize (M := Pointed M pt) a = F.pack ((A *ᵥ u + w) i) := by
    apply realize_add F pt a
    · apply realize_sum F pt a
      intro j
      exact realize_mul F pt a (congrFun hc (Sum.inl (i, j))) (congrFun hx j)
    · exact congrFun hc (Sum.inr i)
  change a (y i) = _ ↔ _
  have hi : a (y i) = F.pack (z i) := congrFun hy i
  rw [hi, hr]
  exact F.injective.eq_iff

section Affine

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) {pt : M} (hU : ModelsTheory pt ACVFpt)
  {n : ℕ} (A : Matrix (Fin n) (Fin n) (VF M)) (w : Fin n → VF M)
  (hdet : A.det ≠ 0)
  (AL : ∀ L : PointedLocalField, Matrix (Fin n) (Fin n) L.carrier)
  (wL : ∀ L : PointedLocalField, Fin n → L.carrier)
  (singletons : Coeff n → LRVpt.Formula (Fin 1 ⊕ Fin 0))
  (hq : ∀ j, (singletons j).IsQF)
  (hM : ∀ j (z : VF M), Holds pt (singletons j) (vfAssign ![z]) ↔ z = coefficients A w j)
  (hL : ∀ᶠ L in largeP, ∀ j, L.HoldsAt (singletons j) ![coefficients (AL L) (wL L) j] Fin.elim0)

include hc hU hdet hq hM hL in
/-- A formula pulled back by the inverse affine map, with its local evaluation at the forward image. -/
private theorem affine_preimage {α : Type} [Finite α] (p : LRVpt.Formula (Fin n ⊕ α)) (hp : p.IsQF) :
    ∃ q : LRVpt.Formula (Fin n ⊕ α), q.IsQF ∧
      (∀ x : Fin n → VF M, ∀ b : α → M,
        Holds pt q (Sum.elim (Subtype.val ∘ (A *ᵥ x + w)) b) ↔
          Holds pt p (Sum.elim (Subtype.val ∘ x) b)) ∧
      ∀ᶠ L in largeP, ∀ (x : Fin n → L.carrier) (b : α → L.K),
        Holds L.pt q (Sum.elim (Sum.inl ∘ ((AL L) *ᵥ x + wL L)) b) ↔
          Holds L.pt p (Sum.elim (Sum.inl ∘ x) b) := by
  let I := (Fin n ⊕ α) ⊕ (Coeff n ⊕ Fin n)
  let c : Coeff n → I := Sum.inr ∘ Sum.inl
  let x : Fin n → I := Sum.inr ∘ Sum.inr
  let y : Fin n → I := Sum.inl ∘ Sum.inl
  let old : Fin n ⊕ α → I := Sum.elim x (Sum.inl ∘ Sum.inr)
  let guards : LRVpt.Formula I :=
    vfSorts c ⊓ vfSorts x ⊓ vfSorts y ⊓ (singletonTuple singletons).relabel c ⊓ affineGraph c x y
  have hguards : guards.IsQF :=
    ((vfSorts_isQF c).inf (vfSorts_isQF x)).inf (vfSorts_isQF y) |>.inf
      (isQF_relabel (singletonTuple_isQF hq) c) |>.inf (affineGraph_isQF c x y)
  have guards_sem {K : Type} [LRV.Structure K] (u : K) (s : I → K) :
      Holds u guards s ↔ ((∀ i, iVF (s (c i))) ∧ (∀ i, iVF (s (x i))) ∧
        (∀ i, iVF (s (y i))) ∧ Holds u (singletonTuple singletons) (s ∘ c) ∧
          Holds u (affineGraph c x y) s) := by
    change guards.Realize (M := Pointed K u) s ↔ _
    unfold guards
    simp only [Formula.realize_inf]
    change (((Holds u (vfSorts c) s ∧ Holds u (vfSorts x) s) ∧ Holds u (vfSorts y) s) ∧
      Holds u ((singletonTuple singletons).relabel c) s) ∧ Holds u (affineGraph c x y) s ↔ _
    rw [holds_vfSorts, holds_vfSorts, holds_vfSorts, holds_relabel]
    tauto
  let χ : LRVpt.Formula (Fin n ⊕ α) := Formula.iExs (Coeff n ⊕ Fin n) (guards ⊓ p.relabel old)
  obtain ⟨q, hqq, hqeq⟩ := pointed_qe hc pt χ
  have transfer_sem (s : I → M) (hg : Holds pt guards s) :
      Holds pt q (s ∘ Sum.inl) ↔ Holds pt p (s ∘ old) := by
    have hχ : Holds pt q (s ∘ Sum.inl) ↔
        ∃ t : Coeff n ⊕ Fin n → M,
          Holds pt guards (Sum.elim (s ∘ Sum.inl) t) ∧
            Holds pt p (Sum.elim (s ∘ Sum.inl) t ∘ old) := by
      rw [hqeq]
      change χ.Realize (M := Pointed M pt) _ ↔ _
      rw [Formula.realize_iExs]
      exact exists_congr fun t => Formula.realize_inf.trans
        (and_congr Iff.rfl (holds_relabel _ _ _))
    rw [hχ]
    have hunique (t : Coeff n ⊕ Fin n → M)
        (ht : Holds pt guards (Sum.elim (s ∘ Sum.inl) t)) : Sum.elim (s ∘ Sum.inl) t = s := by
      set s' := Sum.elim (s ∘ Sum.inl) t
      obtain ⟨hsc, hsx, hsy, hsφ, hsG⟩ := (guards_sem pt s).mp hg
      obtain ⟨hsc', hsx', _, hsφ', hsG'⟩ := (guards_sem pt s').mp ht
      let F := ambientField (K := M)
      let sx (i : Fin n) : VF M := ⟨s (x i), hsx i⟩
      let sx' (i : Fin n) : VF M := ⟨s' (x i), hsx' i⟩
      let sy (i : Fin n) : VF M := ⟨s (y i), hsy i⟩
      have named {r : I → M} (hrc : ∀ i, iVF (r (c i)))
          (hrφ : Holds pt (singletonTuple singletons) (r ∘ c)) :
          r ∘ c = F.pack ∘ coefficients A w := by
        funext i
        apply congrArg Subtype.val ((hM i ⟨r (c i), hrc i⟩).mp ?_)
        convert (holds_singletonTuple singletons _).mp hrφ i using 1
        funext j
        rcases j with j | j
        · rw [Fin.eq_zero j]; rfl
        · exact j.elim0
      have he := (holds_affineGraph F s c x y A w sx sy (named hsc hsφ) rfl rfl).mp hsG
      have he' := (holds_affineGraph F s' c x y A w sx' sy (named hsc' hsφ') rfl rfl).mp hsG'
      have hinj : Function.Injective A.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdet))
      have hx : sx' = sx := hinj (add_right_cancel (he'.symm.trans he))
      funext j
      rcases j with j | (j | j)
      · rfl
      · exact congrFun ((named hsc' hsφ').trans (named hsc hsφ).symm) j
      · exact congrArg Subtype.val (congrFun hx j)
    constructor
    · rintro ⟨t, ht, ht'⟩
      rwa [hunique t ht] at ht'
    · intro hs
      let t := s ∘ Sum.inr
      have he : Sum.elim (s ∘ Sum.inl) t = s := by funext j; cases j <;> rfl
      exact ⟨t, he ▸ hg, he ▸ hs⟩
  let iffFormula : LRVpt.Formula I :=
    ((q.relabel Sum.inl).imp (p.relabel old)) ⊓ ((p.relabel old).imp (q.relabel Sum.inl))
  have iff_sem {K : Type} [LRV.Structure K] (u : K) (s : I → K) :
      Holds u iffFormula s ↔ (Holds u q (s ∘ Sum.inl) ↔ Holds u p (s ∘ old)) := by
    change iffFormula.Realize (M := Pointed K u) s ↔ _
    simp only [iffFormula, Formula.realize_inf, Formula.realize_imp]
    change (Holds u (q.relabel Sum.inl) s → Holds u (p.relabel old) s) ∧
      (Holds u (p.relabel old) s → Holds u (q.relabel Sum.inl) s) ↔ _
    rw [holds_relabel, holds_relabel]
    tauto
  have htrans := eventually_holds hU (p := guards.imp iffFormula)
    (hguards.imp (((isQF_relabel hqq Sum.inl).imp (isQF_relabel hp old)).inf
      ((isQF_relabel hp old).imp (isQF_relabel hqq Sum.inl))))
    (fun s => Formula.realize_imp.mpr fun hg => (iff_sem _ _).mpr (transfer_sem _ hg))
  have eval {K Γ U : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] [LRV.Structure U]
      {v : Valuation K Γ} (F : FieldInterpretation (M := U) v) (u : U)
      (A' : Matrix (Fin n) (Fin n) K) (w' a : Fin n → K) (b : α → U)
      (ht : Holds u (singletonTuple singletons) (F.pack ∘ coefficients A' w')) :
      ∃ s : I → U, Holds u guards s ∧
        s ∘ Sum.inl = Sum.elim (F.pack ∘ (A' *ᵥ a + w')) b ∧
        s ∘ old = Sum.elim (F.pack ∘ a) b := by
    let s : I → U := Sum.elim (Sum.elim (F.pack ∘ (A' *ᵥ a + w')) b)
      (Sum.elim (F.pack ∘ coefficients A' w') (F.pack ∘ a))
    refine ⟨s, (guards_sem u _).mpr ⟨?_, ?_, ?_, ht, ?_⟩, rfl, ?_⟩
    · exact fun i => (F.sort _).mpr ⟨_, rfl⟩
    · exact fun i => (F.sort _).mpr ⟨_, rfl⟩
    · exact fun i => (F.sort _).mpr ⟨_, rfl⟩
    · exact (holds_affineGraph F s c x y A' w' a (A' *ᵥ a + w') rfl rfl rfl).mpr rfl
    · funext i
      cases i <;> rfl
  refine ⟨q, hqq, ?_, ?_⟩
  · intro a b
    have ht : Holds pt (singletonTuple singletons) (Subtype.val ∘ coefficients A w) :=
      (holds_singletonTuple singletons _).mpr fun i => by
        convert (hM i _).mpr rfl using 1
        funext j
        rcases j with j | j
        · rw [Fin.eq_zero j]; rfl
        · exact j.elim0
    obtain ⟨s, hs, hs', hs''⟩ := eval (ambientField (K := M)) pt A w a b ht
    simpa only [hs', hs'', ambientField] using transfer_sem s hs
  · filter_upwards [htrans, hL] with L htransL hLL
    intro a b
    have ht : Holds L.pt (singletonTuple singletons) (Sum.inl ∘ coefficients (AL L) (wL L)) :=
      (holds_singletonTuple singletons _).mpr fun i => by
        have hass : Sum.elim ![(Sum.inl (coefficients (AL L) (wL L) i) : L.K)] Fin.elim0 =
            L.assign ![coefficients (AL L) (wL L) i] Fin.elim0 := by
          funext j
          rcases j with j | j
          · rw [Fin.eq_zero j]; rfl
          · exact j.elim0
        simpa only [Function.comp_apply, hass, PointedLocalField.HoldsAt] using hLL i
    obtain ⟨s, hs, hs', hs''⟩ := eval (ACVFQE.Models.ConcreteValued.fieldInterpretation (vL L.carrier))
      L.pt (AL L) (wL L) a b ht
    simpa only [hs', hs'', ACVFQE.Models.ConcreteValued.fieldInterpretation] using (iff_sem _ _).mp (Formula.realize_imp.mp (htransL s) hs)

include hc hU hdet hq hM hL in
private theorem affine_preimage_relabel {α β : Type} [Finite β] (e : α ≃ Fin n ⊕ β)
    (p : LRVpt.Formula α) (hp : p.IsQF) :
    ∃ q : LRVpt.Formula α, q.IsQF ∧
      (∀ x : Fin n → VF M, ∀ b : β → M,
        Holds pt q (Sum.elim (Subtype.val ∘ (A *ᵥ x + w)) b ∘ e) ↔
          Holds pt p (Sum.elim (Subtype.val ∘ x) b ∘ e)) ∧
      ∀ᶠ L in largeP, ∀ (x : Fin n → L.carrier) (b : β → L.K),
        Holds L.pt q (Sum.elim (Sum.inl ∘ (AL L *ᵥ x + wL L)) b ∘ e) ↔
          Holds L.pt p (Sum.elim (Sum.inl ∘ x) b ∘ e) := by
  let g : α → Fin n ⊕ β := e
  let f : Fin n ⊕ β → α := e.symm
  have hg : (p.relabel g).IsQF := isQF_relabel hp g
  obtain ⟨q, hqq, hqM, hqL⟩ := affine_preimage hc hU A w hdet AL wL singletons hq hM hL
    (α := β) (p.relabel g) hg
  have hcomp {K : Type} (s : Fin n ⊕ β → K) : (s ∘ g) ∘ f = s := by
    funext i
    exact congrArg s (e.apply_symm_apply i)
  refine ⟨q.relabel f, isQF_relabel hqq f, ?_, ?_⟩
  · intro a b
    rw [holds_relabel, hcomp]
    exact (hqM a b).trans (holds_relabel p g _)
  · filter_upwards [hqL] with L hqL
    intro a b
    rw [holds_relabel, hcomp]
    exact (hqL a b).trans (holds_relabel p g _)

end Affine

private abbrev CodeVars (n k m : ℕ) := (Fin 0 ⊕ Fin 0) ⊕ (Fin (n + k) ⊕ Fin m)

private abbrev RestVars (k m : ℕ) := (Fin 0 ⊕ Fin 0) ⊕ (Fin k ⊕ Fin m)

private def splitVars (n k m : ℕ) : CodeVars n k m ≃ Fin n ⊕ RestVars k m where
  toFun := Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim
    (Fin.addCases Sum.inl (Sum.inr ∘ Sum.inr ∘ Sum.inl)) (Sum.inr ∘ Sum.inr ∘ Sum.inr))
  invFun := Sum.elim (Sum.inr ∘ Sum.inl ∘ Fin.castAdd k)
    (Sum.elim Sum.inl (Sum.elim (Sum.inr ∘ Sum.inl ∘ Fin.natAdd n) (Sum.inr ∘ Sum.inr)))
  left_inv := by
    rintro (j | (j | j))
    · rfl
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
        simp only [Sum.elim_inr, Sum.elim_inl, Function.comp_apply,
          Fin.addCases_left, Fin.addCases_right]
    · rfl
  right_inv := by
    rintro (j | (j | (j | j))) <;>
      simp only [Sum.elim_inr, Sum.elim_inl, Function.comp_apply, Fin.addCases_left, Fin.addCases_right]

private def splitGraphVars (n k m : ℕ) :
    CodeVars n k m ⊕ Fin 1 ≃ Fin n ⊕ (RestVars k m ⊕ Fin 1) :=
  ((splitVars n k m).sumCongr (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _)

private lemma splitVars_assign {D K : Type} (pack : D → K) {n k m : ℕ}
    (a : Fin n → D) (z : Fin k → D) (t : Fin m → K) :
    Sum.elim (pack ∘ a) (Sum.elim noParams (Sum.elim (pack ∘ z) t)) ∘ splitVars n k m =
      Sum.elim noParams (Sum.elim (pack ∘ Fin.append a z) t) := by
  funext j
  rcases j with j | (j | j)
  · rfl
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
      simp [splitVars, Fin.append_left, Fin.append_right]
  · rfl

private lemma splitGraphVars_assign {D K : Type} (pack : D → K) {n k m : ℕ}
    (a : Fin n → D) (z : Fin k → D) (t : Fin m → K) (r : Fin 1 → K) :
    Sum.elim (pack ∘ a) (Sum.elim (Sum.elim noParams (Sum.elim (pack ∘ z) t)) r) ∘ splitGraphVars n k m =
      Sum.elim (Sum.elim noParams (Sum.elim (pack ∘ Fin.append a z) t)) r := by
  let b := Sum.elim noParams (Sum.elim (pack ∘ z) t)
  have h (j : CodeVars n k m) :
      (Sum.elim (pack ∘ a) (Sum.elim b r) ∘ splitGraphVars n k m) (Sum.inl j) =
        (Sum.elim (pack ∘ a) b ∘ splitVars n k m) j := by
    change (Sum.elim (pack ∘ a) (Sum.elim b r)) (Equiv.sumAssoc _ _ _ (Sum.inl (splitVars n k m j))) = _
    rw [Function.comp_apply]
    cases splitVars n k m j <;> rfl
  funext j
  rcases j with j | j
  · exact (h j).trans (congrFun (splitVars_assign pack a z t) j)
  · rfl

private lemma fibreCode_assign {n k : ℕ} (c : VFCode 0 0 (n + k)) (L : PointedLocalField)
    (a : Fin n → L.carrier) (z : Fin k → L.carrier) (t : Fin c.m → L.RV) :
    (fibreCode c).assignL L a Fin.elim0 z t ∘ fibreVars n k c.m =
      Sum.elim noParams (Sum.elim (Sum.inl ∘ Fin.append a z) (Sum.inr ∘ t)) := by
  funext j
  rcases j with (j | j) | (j | j)
  · exact j.elim0
  · exact j.elim0
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
      simp [VFCode.assignL, PointedLocalField.assign, fibreVars, Fin.append_left, Fin.append_right, mixedAssign]
  · rfl

section Code

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) {pt : M} (hU : ModelsTheory pt ACVFpt)
  (S : PaperBase M) {n k : ℕ}
  (A : Matrix (Fin n) (Fin n) (VF M)) (w : Fin n → VF M) (hdet : A.det ≠ 0)
  (AL : ∀ L : PointedLocalField, Matrix (Fin n) (Fin n) L.carrier)
  (wL : ∀ L : PointedLocalField, Fin n → L.carrier)

include hU hdet in
/-- A quantifier-free code for the transported object with the same local fibre volumes. -/
theorem affine_code
    (hA : ∀ i j, ∃ p : LRVpt.Formula (Fin 1 ⊕ Fin 0), p.IsQF ∧
      (∀ z : VF M, Holds pt p (vfAssign ![z]) ↔ z = A i j) ∧
      ∀ᶠ L in largeP, ∀ z : L.carrier, L.HoldsAt p ![z] Fin.elim0 ↔ z = AL L i j)
    (hw : ∀ i, ∃ p : LRVpt.Formula (Fin 1 ⊕ Fin 0), p.IsQF ∧
      (∀ z : VF M, Holds pt p (vfAssign ![z]) ↔ z = w i) ∧
      ∀ᶠ L in largeP, ∀ z : L.carrier, L.HoldsAt p ![z] Fin.elim0 ↔ z = wL L i)
    (τ : Bounded.Transport (M := M) (S.base : Set M) n)
    (hτ : ∀ y, A *ᵥ τ.pt y + w = y)
    (X : DiamondCategory.VFObject (S.base : Set M) (n + k))
    (c : VFCode 0 0 (n + k)) (hcq : c.IsQF)
    (hcX : c.RealizesIn hc S.toGammaGroundContext.base pt noParams
      (Corollary727.forgetMVF S.toGammaGroundContext hc X)) :
    ∃ d : VFCode 0 0 (n + k), d.IsQF ∧
      d.RealizesIn hc S.toGammaGroundContext.base pt noParams
        (Corollary727.forgetMVF S.toGammaGroundContext hc (τ.push k X)) ∧
      ∀ᶠ L in largeP, ∀ x : Fin n → L.carrier,
        (fibreCode d).volL L (AL L *ᵥ x + wL L) Fin.elim0 = (fibreCode c).volL L x Fin.elim0 := by
  have h (j : Coeff n) : ∃ p : LRVpt.Formula (Fin 1 ⊕ Fin 0), p.IsQF ∧
      (∀ z : VF M, Holds pt p (vfAssign ![z]) ↔ z = coefficients A w j) ∧
      ∀ᶠ L in largeP, L.HoldsAt p ![coefficients (AL L) (wL L) j] Fin.elim0 := by
    rcases j with ⟨i, j⟩ | i
    · obtain ⟨p, hp, hpM, hpL⟩ := hA i j
      exact ⟨p, hp, hpM, hpL.mono (fun L hL => (hL _).mpr rfl)⟩
    · obtain ⟨p, hp, hpM, hpL⟩ := hw i
      exact ⟨p, hp, hpM, hpL.mono (fun L hL => (hL _).mpr rfl)⟩
  choose φ hφ hφM hφL using h
  have hφL' := Filter.eventually_all.mpr hφL
  obtain ⟨dom, hdom, hdomM, hdomL⟩ := affine_preimage_relabel hc hU A w hdet AL wL φ hφ hφM hφL'
    (splitVars n k c.m) c.dom hcq.1
  have hgraph (j : Fin c.form.r) := affine_preimage_relabel hc hU A w hdet AL wL φ hφ hφM hφL'
    (splitGraphVars n k c.m) (c.form.pres j).graph (hcq.2 j)
  choose graph hgraph hgraphM hgraphL using hgraph
  let d : VFCode 0 0 (n + k) := ⟨c.m, dom,
    ⟨c.form.r, fun j => ⟨(c.form.pres j).n, (c.form.pres j).pos, graph j⟩⟩⟩
  refine ⟨d, ⟨hdom, hgraph⟩, ?_, ?_⟩
  · let Y := τ.push k X
    let E (y : Fin n → VF M) := τ.fibre k X y
    have e := congrArg DiamondCategory.VFObject.labels (E (fun _ => 0))
    change Y.labels = X.labels at e
    have arity : Y.labels = c.m := e.trans hcX.arity
    have hmem (y : Fin n → VF M) (z : Fin k → VF M)
        (t : Fin c.m → DiamondIntegral.Section2.RVInfinity M) :
        (Fin.append y z, fun j => t (Fin.cast arity j)) ∈ Y.carrier.carrier ↔
          (Fin.append (τ.pt y) z, fun j => t (Fin.cast hcX.arity j)) ∈ X.carrier.carrier := by
      have h := Bounded.obj_eq_carrier (E y) (z, fun j => t (Fin.cast arity j))
      change (Fin.append y z, fun j => t (Fin.cast arity j)) ∈ Y.carrier.carrier ↔
        (Fin.append (τ.pt y) z, (fun j => t (Fin.cast arity j)) ∘
          Fin.cast (congrArg DiamondCategory.VFObject.labels (E y)).symm) ∈ X.carrier.carrier at h
      have ht : (fun j => t (Fin.cast arity j)) ∘
          Fin.cast (congrArg DiamondCategory.VFObject.labels (E y)).symm =
            (fun j => t (Fin.cast hcX.arity j)) := by
        funext j
        simp only [Function.comp_apply, Fin.cast_cast]
      rwa [ht] at h
    have hform (y : Fin n → VF M) (z : Fin k → VF M)
        (t : Fin c.m → DiamondIntegral.Section2.RVInfinity M)
        (hY : (Fin.append y z, fun j => t (Fin.cast arity j)) ∈ Y.carrier.carrier)
        (hX : (Fin.append (τ.pt y) z, fun j => t (Fin.cast hcX.arity j)) ∈ X.carrier.carrier) :
        gammaMapValue Y.form ⟨_, hY⟩ = gammaMapValue X.form ⟨_, hX⟩ := by
      have ht : (fun j => t (Fin.cast arity j)) ∘
          Fin.cast (congrArg DiamondCategory.VFObject.labels (E y)).symm =
            (fun j => t (Fin.cast hcX.arity j)) := by
        funext j
        simp only [Function.comp_apply, Fin.cast_cast]
      have hX' : (z, (fun j => t (Fin.cast arity j)) ∘
          Fin.cast (congrArg DiamondCategory.VFObject.labels (E y)).symm) ∈
            (Bounded.extObj _ (Bounded.fibreObject X (τ.pt y))).carrier.carrier := by
        rw [ht]
        exact hX
      have he := Bounded.obj_eq_form (E y) (z, fun j => t (Fin.cast arity j)) hY hX'
      change gammaMapValue Y.form ⟨_, hY⟩ =
        gammaMapValue X.form ⟨(Fin.append (τ.pt y) z, _), _⟩ at he
      convert he using 2
      exact Subtype.ext (Prod.ext rfl ht.symm)
    have mem_formula (y : Fin n → VF M) (z : Fin k → VF M)
        (t : Fin c.m → DiamondIntegral.Section2.RVInfinity M) :
        Holds pt d.dom (Sum.elim noParams (Sum.elim (Subtype.val ∘ Fin.append y z) (Subtype.val ∘ t))) ↔
          Holds pt c.dom (Sum.elim noParams
            (Sum.elim (Subtype.val ∘ Fin.append (τ.pt y) z) (Subtype.val ∘ t))) := by
      have he := hdomM (τ.pt y) (Sum.elim noParams (Sum.elim (Subtype.val ∘ z) (Subtype.val ∘ t)))
      rwa [hτ, splitVars_assign, splitVars_assign] at he
    have form_formula (y : Fin n → VF M) (z : Fin k → VF M)
        (t : Fin c.m → DiamondIntegral.Section2.RVInfinity M) (r : M) (j : Fin c.form.r) :
        Holds pt (d.form.pres j).graph (Sum.elim
          (Sum.elim noParams (Sum.elim (Subtype.val ∘ Fin.append y z) (Subtype.val ∘ t))) (fun _ => r)) ↔
          Holds pt (c.form.pres j).graph (Sum.elim (Sum.elim noParams
            (Sum.elim (Subtype.val ∘ Fin.append (τ.pt y) z) (Subtype.val ∘ t))) (fun _ => r)) := by
      have he := hgraphM j (τ.pt y) (Sum.elim
        (Sum.elim noParams (Sum.elim (Subtype.val ∘ z) (Subtype.val ∘ t))) (fun _ => r))
      rwa [hτ, splitGraphVars_assign, splitGraphVars_assign] at he
    refine ⟨arity, ?_, ?_⟩
    · intro u t
      let y := u ∘ Fin.castAdd k
      let z := u ∘ Fin.natAdd n
      have eu : Fin.append y z = u := Fin.append_castAdd_natAdd
      rw [← eu]
      exact (hmem y z t).trans ((hcX.dom _ t).trans (mem_formula y z t).symm)
    · intro p
      let y := p.val.1 ∘ Fin.castAdd k
      let z := p.val.1 ∘ Fin.natAdd n
      let t : Fin c.m → DiamondIntegral.Section2.RVInfinity M := p.val.2 ∘ Fin.cast arity.symm
      have eu : Fin.append y z = p.val.1 := Fin.append_castAdd_natAdd
      have et : (fun j => t (Fin.cast arity j)) = p.val.2 := by
        funext j
        simp [t]
      have hyp : (Fin.append y z, fun j => t (Fin.cast arity j)) ∈ Y.carrier.carrier := by
        rw [eu, et]
        exact p.property
      let p' : (Corollary727.forgetMVF S.toGammaGroundContext hc X).domain :=
        ⟨(Fin.append (τ.pt y) z, fun j => t (Fin.cast hcX.arity j)), (hmem y z t).mp hyp⟩
      obtain ⟨γ, hγ, hprod⟩ := hcX.form p'
      refine ⟨γ, ?_, ?_⟩
      · intro j
        obtain ⟨r, hr, hpow⟩ := hγ j
        refine ⟨r, fun r' hr' => ?_, hpow⟩
        have eg := form_formula y z t r' j
        have hpt : (fun j => (p'.val.2 (Fin.cast hcX.arity.symm j)).val) = Subtype.val ∘ t := by
          funext j
          simp [p']
        rw [← eu]
        change Holds pt (d.form.pres j).graph (Sum.elim
          (Sum.elim noParams (Sum.elim (Subtype.val ∘ Fin.append y z) (Subtype.val ∘ t))) (fun _ => r')) ↔ _
        apply eg.trans
        have hrr := hr r' hr'
        change Holds pt (c.form.pres j).graph (Sum.elim (Sum.elim noParams
          (Sum.elim (Subtype.val ∘ Fin.append (τ.pt y) z)
            (fun l => (p'.val.2 (Fin.cast hcX.arity.symm l)).val))) (fun _ => r')) ↔ _ at hrr
        rwa [hpt] at hrr
      · have he := hform y z t hyp p'.property
        change gammaMapValue Y.form p = _
        rw [← hprod]
        change gammaMapValue Y.form p = gammaMapValue X.form p'
        convert he using 2
        exact Subtype.ext (Prod.ext eu.symm et.symm)
  · have hgraphL' := Filter.eventually_all.mpr hgraphL
    filter_upwards [hdomL, hgraphL'] with L hdomL hgraphL
    intro a
    let b := AL L *ᵥ a + wL L
    change (fibreCode d).volL L b Fin.elim0 = (fibreCode c).volL L a Fin.elim0
    have sets (t : Fin c.m → L.RV) :
        (fibreCode d).fibreL L b Fin.elim0 t = (fibreCode c).fibreL L a Fin.elim0 t := by
      ext z
      change Holds L.pt (d.dom.relabel (fibreVars n k c.m)) _ ↔
        Holds L.pt (c.dom.relabel (fibreVars n k c.m)) _
      rw [holds_relabel, holds_relabel, fibreCode_assign, fibreCode_assign]
      have h := hdomL a (Sum.elim noParams (Sum.elim (Sum.inl ∘ z) (Sum.inr ∘ t)))
      rwa [splitVars_assign, splitVars_assign] at h
    have forms (z : Fin k → L.carrier) (t : Fin c.m → L.RV) :
        (fibreCode d).formL L b Fin.elim0 z t = (fibreCode c).formL L a Fin.elim0 z t := by
      unfold VFCode.formL FormCode.valueL
      apply Finset.sum_congr rfl
      intro j _
      have iff_holds (r : RVLUnit L.carrier) :
          ((fibreCode d).form.pres j).HoldsL L ((fibreCode d).assignL L b Fin.elim0 z t) r ↔
            ((fibreCode c).form.pres j).HoldsL L ((fibreCode c).assignL L a Fin.elim0 z t) r := by
        change Holds L.pt ((graph j).relabel (Sum.map (fibreVars n k c.m) id)) _ ↔
          Holds L.pt ((c.form.pres j).graph.relabel (Sum.map (fibreVars n k c.m) id)) _
        rw [holds_relabel, holds_relabel, Sum.elim_comp_map, Sum.elim_comp_map,
          fibreCode_assign, fibreCode_assign]
        have h := hgraphL j a (Sum.elim (Sum.elim noParams (Sum.elim (Sum.inl ∘ z) (Sum.inr ∘ t)))
          (fun _ => L.rvPt r))
        rwa [splitGraphVars_assign, splitGraphVars_assign] at h
      have eq_holds := funext (fun r => propext (iff_holds r))
      unfold PresCode.valueL
      simp only [eq_holds]
      rfl
    unfold VFCode.volL
    apply tsum_congr
    intro t
    simp only [sets, forms]

end Code

end SpecializingHK.PaperIII.Section3.AffineAux
