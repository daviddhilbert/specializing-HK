import SpecializingHK.PaperII.Section3.Statements
import Section6.NativeResidueOperations

/-!
# Paper II, Theorem 3.6 (1) (family form) from the auxiliary normal form

Derives `Thm36_1` from `NormalFormVFQF`:
1. Move `ϖ` to a free variable of sort `VF`, lift `χX` into `Expanded Language.empty`, and apply
   `SpecialTransformations.Section6.HenselianRelationalSorting.eliminate` modulo
   `HenselianTheory.expanded Language.empty`.
2. Apply `NormalFormVFQF` to obtain polynomial terms `P_i` in `(ϖ, b, x)` and a well-sorted
   `IsVFQF` formula `ψ_E` in variables of sort `RV`.
3. Translate `P_i` to `MvPolynomial (Option (Fin (p + k))) ℤ` and `LRVpt`-terms, and translate
   `ψ_E` into an `LRVpt`-formula `ψ` satisfying `IsRVFormula` (eliminating any occurrences of
   `Fn.rvInv` by guarded RV quantification via its graph in `HenselianTheory.valuedField`, and
   converting any closed VF-equations into `rv(t - u) = ∞`).
4. Express the equivalence as a single `LRVpt.Sentence`, transfer it from `HEN0` to all
   `L : PointedLocalField` with `N < L.p` via `Section4.eventually_models_of_HEN0`, build the
   quantifier-free fibre formula `α`, and conclude Borel measurability (via `Section4.borel` and
   countability of `RV_∞(L)`), the union decomposition, and pairwise disjointness.
-/

set_option autoImplicit false

noncomputable section

open FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section6

namespace SpecializingHK.PaperII.Section3

open SpecializingHK.PaperI
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4

/-! ## Empty expansion of `L_RV` and models of `HEN0` -/

private abbrev EmptyLang : _root_.FirstOrder.Language.{0, 0} := FirstOrder.Language.empty

@[instance_reducible]
private def emptyExpandedStructure (K : Type) [LRV.Structure K] :
    (Expanded EmptyLang).Structure K :=
  @FirstOrder.Language.sumStructure LRV EmptyLang K _ Language.emptyStructure

private theorem models_expanded_empty {K : Type} [LRV.Structure K]
    (h : K ⊨ HenselianTheory.canonicalHen00) :
    @Theory.Model _ K (emptyExpandedStructure K) (HenselianTheory.expanded EmptyLang) := by
  let _ : EmptyLang.Structure K := Language.emptyStructure
  change K ⊨ (LHom.sumInl : LRV →ᴸ Expanded EmptyLang).onTheory HenselianTheory.canonicalHen00 ∪
    HenselianTheory.extraSortAxioms EmptyLang
  refine Theory.Model.union ((LHom.onTheory_model (LHom.sumInl : LRV →ᴸ Expanded EmptyLang)
    HenselianTheory.canonicalHen00).mpr h) ⟨?_⟩
  rintro σ ((⟨_, f, _⟩ | ⟨_, f, _⟩) | ⟨_, r, _⟩)
  · exact Empty.elim f
  · exact Empty.elim f
  · exact Empty.elim r

private theorem models_valuedField_of_canonicalHen00 {K : Type} [LRV.Structure K]
    (h : K ⊨ HenselianTheory.canonicalHen00) :
    K ⊨ HenselianTheory.valuedField :=
  h.mono fun _ hσ => Or.inl (Or.inl (Or.inl (Or.inl hσ)))

private theorem iVF_of_models_pointAxiom {K : Type} [LRV.Structure K] {ϖ : K}
    (h : Models ϖ pointAxiom) : iVF ϖ := by
  change pointAxiom.Realize (M := Section2.Pointed K ϖ) at h
  have h1 := ((Formula.realize_inf (M := Section2.Pointed K ϖ)).mp
    ((Formula.realize_inf (M := Section2.Pointed K ϖ)).mp h).1).1
  exact (Formula.realize_rel₁ (L := LRVpt) (M := Section2.Pointed K ϖ)
    (R := Sum.inl Rel.memVF) (t := tPt)).mp h1

/-! ## Algebraic properties of `HenselianTheory.valuedField` -/

private theorem rvInv_iff_of_valuedField {K : Type} [LRV.Structure K]
    (hK : K ⊨ HenselianTheory.valuedField) {a y : K} (ha : iRV a) (hy : iRV y) :
    y = iRVInvFn a ↔ (a = iRVZero ∧ y = iRVZero) ∨ (a ≠ iRVZero ∧ iRVMul y a = iRVOne) := by
  have _ : K ⊨ HenselianTheory.valuedField := hK
  obtain ⟨Γ, hΓ, v, hv⟩ := NativeValuation.exists_valuation_predV (M := K)
  let _ := hΓ
  obtain ⟨p, hp⟩ := (NativeRV.equiv v hv).surjective ⟨a, ha⟩
  obtain ⟨q, hq⟩ := (NativeRV.equiv v hv).surjective ⟨y, hy⟩
  have hpa : NativeRV.quotientValue v hv p = a := congrArg Subtype.val hp
  have hqy : NativeRV.quotientValue v hv q = y := congrArg Subtype.val hq
  rw [← hpa, ← hqy, ← NativeRV.equiv_inv v hv p, ← NativeRV.equiv_zero v hv,
    ← NativeRV.equiv_one v hv, ← NativeRV.equiv_mul v hv q p]
  have hinj : Function.Injective (NativeRV.quotientValue v hv) :=
    Subtype.val_injective.comp (NativeRV.equiv v hv).injective
  simp only [hinj.eq_iff, ne_eq]
  cases p with
  | none =>
    cases q with
    | none => simp
    | some q' => simp
  | some p' =>
    cases q with
    | none => simp [_root_.RVCalc.rvMul]
    | some q' =>
      simp [_root_.RVCalc.rvMul_some, eq_inv_iff_mul_eq_one]

private theorem termSort_realize_sort {K : Type} [LRV.Structure K]
    (hK : K ⊨ HenselianTheory.valuedField) {I : Type} (s : I → SortTag)
    (v : I → K) (hv : ∀ i, sortEval (s i) (v i))
    (t : (Expanded EmptyLang).Term I) {σ : SortTag} (ht : RVTermSupport.termSort s t = some σ) :
    sortEval σ (@Term.realize _ K (emptyExpandedStructure K) _ v t) := by
  have _ : K ⊨ HenselianTheory.valuedField := hK
  obtain ⟨Γ, hΓ, val, hval⟩ := NativeValuation.exists_valuation_predV (M := K)
  let _ := hΓ
  induction t generalizing σ with
  | var i =>
    cases ht
    exact hv i
  | func f ts ih =>
    obtain ⟨harg, hres⟩ := (RVTermSupport.termSort_func s f ts).mp ht
    subst σ
    cases f with
    | inr f => exact Empty.elim f
    | inl f =>
      cases f with
      | vfZero =>
        change iVF (@Term.realize _ K (emptyExpandedStructure K) _ v (Term.func (.inl Fn.vfZero) ts))
        have he : @Term.realize _ K (emptyExpandedStructure K) _ v
            (Term.func (.inl Fn.vfZero) ts) = Transfer.iVFZero (M := K) := by
          change Structure.funMap (L := LRV) Fn.vfZero _ = Structure.funMap (L := LRV) Fn.vfZero _
          exact congrArg _ (Subsingleton.elim _ _)
        rw [he]
        exact NativeField.vf_zero_mem hK
      | vfOne =>
        change iVF (@Term.realize _ K (emptyExpandedStructure K) _ v (Term.func (.inl Fn.vfOne) ts))
        have he : @Term.realize _ K (emptyExpandedStructure K) _ v
            (Term.func (.inl Fn.vfOne) ts) = Transfer.iVFOne (M := K) := by
          change Structure.funMap (L := LRV) Fn.vfOne _ = Structure.funMap (L := LRV) Fn.vfOne _
          exact congrArg _ (Subsingleton.elim _ _)
        rw [he]
        exact NativeField.vf_one_mem hK
      | vfAdd =>
        change iVF (@Term.realize _ K (emptyExpandedStructure K) _ v (Term.func (.inl Fn.vfAdd) ts))
        have he : @Term.realize _ K (emptyExpandedStructure K) _ v
            (Term.func (.inl Fn.vfAdd) ts) =
              iVFAdd (@Term.realize _ K (emptyExpandedStructure K) _ v (ts 0))
                (@Term.realize _ K (emptyExpandedStructure K) _ v (ts 1)) := by
          change Structure.funMap (L := LRV) Fn.vfAdd _ = Structure.funMap (L := LRV) Fn.vfAdd _
          congr 1; funext i; fin_cases i <;> rfl
        rw [he]
        exact NativeField.vf_add_mem hK (ih 0 (harg 0)) (ih 1 (harg 1))
      | vfNeg =>
        change iVF (@Term.realize _ K (emptyExpandedStructure K) _ v (Term.func (.inl Fn.vfNeg) ts))
        have he : @Term.realize _ K (emptyExpandedStructure K) _ v
            (Term.func (.inl Fn.vfNeg) ts) =
              iVFNeg (@Term.realize _ K (emptyExpandedStructure K) _ v (ts 0)) := by
          change Structure.funMap (L := LRV) Fn.vfNeg _ = Structure.funMap (L := LRV) Fn.vfNeg _
          congr 1; funext i; fin_cases i; rfl
        rw [he]
        exact NativeField.vf_neg_mem hK (ih 0 (harg 0))
      | vfMul =>
        change iVF (@Term.realize _ K (emptyExpandedStructure K) _ v (Term.func (.inl Fn.vfMul) ts))
        have he : @Term.realize _ K (emptyExpandedStructure K) _ v
            (Term.func (.inl Fn.vfMul) ts) =
              iVFMul (@Term.realize _ K (emptyExpandedStructure K) _ v (ts 0))
                (@Term.realize _ K (emptyExpandedStructure K) _ v (ts 1)) := by
          change Structure.funMap (L := LRV) Fn.vfMul _ = Structure.funMap (L := LRV) Fn.vfMul _
          congr 1; funext i; fin_cases i <;> rfl
        rw [he]
        exact NativeField.vf_mul_mem hK (ih 0 (harg 0)) (ih 1 (harg 1))
      | rvMap =>
        change iRV (@Term.realize _ K (emptyExpandedStructure K) _ v (Term.func (.inl Fn.rvMap) ts))
        have he : @Term.realize _ K (emptyExpandedStructure K) _ v
            (Term.func (.inl Fn.rvMap) ts) =
              iRv (@Term.realize _ K (emptyExpandedStructure K) _ v (ts 0)) := by
          change Structure.funMap (L := LRV) Fn.rvMap _ = Structure.funMap (L := LRV) Fn.rvMap _
          congr 1; funext i; fin_cases i; rfl
        rw [he]
        exact NativeValuation.rv_mem hK (ih 0 (harg 0))
      | rvZero =>
        change iRV (@Term.realize _ K (emptyExpandedStructure K) _ v (Term.func (.inl Fn.rvZero) ts))
        have he : @Term.realize _ K (emptyExpandedStructure K) _ v
            (Term.func (.inl Fn.rvZero) ts) = iRVZero (M := K) := by
          change Structure.funMap (L := LRV) Fn.rvZero _ = Structure.funMap (L := LRV) Fn.rvZero _
          exact congrArg _ (Subsingleton.elim _ _)
        rw [he]
        exact NativeValuation.rv_zero_mem hK
      | rvOne =>
        change iRV (@Term.realize _ K (emptyExpandedStructure K) _ v (Term.func (.inl Fn.rvOne) ts))
        have he : @Term.realize _ K (emptyExpandedStructure K) _ v
            (Term.func (.inl Fn.rvOne) ts) = iRVOne (M := K) := by
          change Structure.funMap (L := LRV) Fn.rvOne _ = Structure.funMap (L := LRV) Fn.rvOne _
          exact congrArg _ (Subsingleton.elim _ _)
        rw [he]
        exact NativeValuation.rv_one_mem hK
      | rvMul =>
        change iRV (@Term.realize _ K (emptyExpandedStructure K) _ v (Term.func (.inl Fn.rvMul) ts))
        have he : @Term.realize _ K (emptyExpandedStructure K) _ v
            (Term.func (.inl Fn.rvMul) ts) =
              iRVMul (@Term.realize _ K (emptyExpandedStructure K) _ v (ts 0))
                (@Term.realize _ K (emptyExpandedStructure K) _ v (ts 1)) := by
          change Structure.funMap (L := LRV) Fn.rvMul _ = Structure.funMap (L := LRV) Fn.rvMul _
          congr 1; funext i; fin_cases i <;> rfl
        rw [he]
        obtain ⟨p, hp⟩ := (NativeRV.equiv val hval).surjective ⟨_, ih 0 (harg 0)⟩
        obtain ⟨q, hq⟩ := (NativeRV.equiv val hval).surjective ⟨_, ih 1 (harg 1)⟩
        have hp' : NativeRV.quotientValue val hval p =
            @Term.realize _ K (emptyExpandedStructure K) _ v (ts 0) := congrArg Subtype.val hp
        have hq' : NativeRV.quotientValue val hval q =
            @Term.realize _ K (emptyExpandedStructure K) _ v (ts 1) := congrArg Subtype.val hq
        rw [← hp', ← hq', ← NativeRV.equiv_mul val hval p q]
        exact (NativeRV.equiv val hval _).property
      | rvInv =>
        change iRV (@Term.realize _ K (emptyExpandedStructure K) _ v (Term.func (.inl Fn.rvInv) ts))
        have he : @Term.realize _ K (emptyExpandedStructure K) _ v
            (Term.func (.inl Fn.rvInv) ts) =
              iRVInvFn (@Term.realize _ K (emptyExpandedStructure K) _ v (ts 0)) := by
          change Structure.funMap (L := LRV) Fn.rvInv _ = Structure.funMap (L := LRV) Fn.rvInv _
          congr 1; funext i; fin_cases i; rfl
        rw [he]
        obtain ⟨p, hp⟩ := (NativeRV.equiv val hval).surjective ⟨_, ih 0 (harg 0)⟩
        have hp' : NativeRV.quotientValue val hval p =
            @Term.realize _ K (emptyExpandedStructure K) _ v (ts 0) := congrArg Subtype.val hp
        rw [← hp', ← NativeRV.equiv_inv val hval p]
        exact (NativeRV.equiv val hval _).property
      | kAdd =>
        change iRV (@Term.realize _ K (emptyExpandedStructure K) _ v (Term.func (.inl Fn.kAdd) ts))
        have he : @Term.realize _ K (emptyExpandedStructure K) _ v
            (Term.func (.inl Fn.kAdd) ts) =
              iKAdd (@Term.realize _ K (emptyExpandedStructure K) _ v (ts 0))
                (@Term.realize _ K (emptyExpandedStructure K) _ v (ts 1)) := by
          change Structure.funMap (L := LRV) Fn.kAdd _ = Structure.funMap (L := LRV) Fn.kAdd _
          congr 1; funext i; fin_cases i <;> rfl
        rw [he]
        obtain ⟨p, hp⟩ := (NativeRV.equiv val hval).surjective ⟨_, ih 0 (harg 0)⟩
        obtain ⟨q, hq⟩ := (NativeRV.equiv val hval).surjective ⟨_, ih 1 (harg 1)⟩
        have hp' : NativeRV.quotientValue val hval p =
            @Term.realize _ K (emptyExpandedStructure K) _ v (ts 0) := congrArg Subtype.val hp
        have hq' : NativeRV.quotientValue val hval q =
            @Term.realize _ K (emptyExpandedStructure K) _ v (ts 1) := congrArg Subtype.val hq
        rw [← hp', ← hq', ← NativeRV.equiv_addResidue val hval p q]
        exact (NativeRV.equiv val hval _).property
      | kNeg =>
        change iRV (@Term.realize _ K (emptyExpandedStructure K) _ v (Term.func (.inl Fn.kNeg) ts))
        have he : @Term.realize _ K (emptyExpandedStructure K) _ v
            (Term.func (.inl Fn.kNeg) ts) =
              TrivCase.iKNeg (@Term.realize _ K (emptyExpandedStructure K) _ v (ts 0)) := by
          change Structure.funMap (L := LRV) Fn.kNeg _ = Structure.funMap (L := LRV) Fn.kNeg _
          congr 1; funext i; fin_cases i; rfl
        rw [he]
        obtain ⟨p, hp⟩ := (NativeRV.equiv val hval).surjective ⟨_, ih 0 (harg 0)⟩
        have hp' : NativeRV.quotientValue val hval p =
            @Term.realize _ K (emptyExpandedStructure K) _ v (ts 0) := congrArg Subtype.val hp
        rw [← hp', ← NativeRV.equiv_negResidue val hval p]
        exact (NativeRV.equiv val hval _).property

private theorem vf_eq_iff_rv_sub_zero {K : Type} [LRV.Structure K]
    (hK : K ⊨ HenselianTheory.valuedField) {x y : K} (hx : iVF x) (hy : iVF y) :
    x = y ↔ iRv (iVFAdd x (iVFNeg y)) = iRVZero := by
  have _ : K ⊨ HenselianTheory.valuedField := hK
  let _ : Field (NativeField.VF K) := NativeField.vfFieldOfModel
  let a : NativeField.VF K := ⟨x, hx⟩
  let b : NativeField.VF K := ⟨y, hy⟩
  have h1 : x = y ↔ a = b := (@Subtype.ext_iff _ _ a b).symm
  have h2 : a = b ↔ a + -b = 0 := (add_neg_eq_zero (a := a) (b := b)).symm
  exact h1.trans (h2.trans (NativeRV.encodedRv_zero_iff (a + -b)).symm)

/-! ## Connectives, guarded RV quantifiers, and bound-variable reindexing for `IsRVFormula` -/

private def rvAll {α : Type} {n : ℕ} (φ : LRVpt.BoundedFormula α (n + 1)) :
    LRVpt.BoundedFormula α n :=
  (((BoundedFormula.rel (Sum.inl Rel.memRV)
    ![Term.var (Sum.inr (Fin.last n))]) : LRVpt.BoundedFormula α (n + 1)).imp φ).all

private def rvEx {α : Type} {n : ℕ} (φ : LRVpt.BoundedFormula α (n + 1)) :
    LRVpt.BoundedFormula α n :=
  ∼(rvAll (∼φ))

private theorem isRVFormula_not {α : Type} {n : ℕ} {φ : LRVpt.BoundedFormula α n}
    (h : IsRVFormula φ) : IsRVFormula (∼φ) :=
  .imp h .falsum

private theorem isRVFormula_top {α : Type} {n : ℕ} :
    IsRVFormula (⊤ : LRVpt.BoundedFormula α n) :=
  .imp .falsum .falsum

private theorem isRVFormula_inf {α : Type} {n : ℕ} {φ ψ : LRVpt.BoundedFormula α n}
    (hφ : IsRVFormula φ) (hψ : IsRVFormula ψ) : IsRVFormula (φ ⊓ ψ) :=
  isRVFormula_not (.imp hφ (isRVFormula_not hψ))

private theorem isRVFormula_sup {α : Type} {n : ℕ} {φ ψ : LRVpt.BoundedFormula α n}
    (hφ : IsRVFormula φ) (hψ : IsRVFormula ψ) : IsRVFormula (φ ⊔ ψ) :=
  .imp (isRVFormula_not hφ) hψ

private theorem isRVFormula_rvAll {α : Type} {n : ℕ} {φ : LRVpt.BoundedFormula α (n + 1)}
    (h : IsRVFormula φ) : IsRVFormula (rvAll φ) :=
  .all h

private theorem isRVFormula_rvEx {α : Type} {n : ℕ} {φ : LRVpt.BoundedFormula α (n + 1)}
    (h : IsRVFormula φ) : IsRVFormula (rvEx φ) :=
  isRVFormula_not (isRVFormula_rvAll (isRVFormula_not h))

private theorem realize_rvAll {K α : Type} [LRV.Structure K] {ϖ : K} {n : ℕ}
    (φ : LRVpt.BoundedFormula α (n + 1))
    (v : α → Section2.Pointed K ϖ) (x : Fin n → Section2.Pointed K ϖ) :
    (rvAll φ).Realize v x ↔
      ∀ y : K, iRV y → φ.Realize v (Fin.snoc x (Section2.Pointed.mk ϖ y)) := by
  rw [rvAll, BoundedFormula.realize_all]
  refine forall_congr' fun y => ?_
  rw [BoundedFormula.realize_imp]
  refine imp_congr_left ?_
  change Structure.RelMap (L := LRV) Rel.memRV _ ↔ iRV y
  have he : (fun i : Fin 1 =>
      (![Term.var (Sum.inr (Fin.last n))] i : LRVpt.Term (α ⊕ Fin (n + 1))).realize
        (M := Section2.Pointed K ϖ) (Sum.elim v (Fin.snoc x y))) = ![y] := by
    funext i; fin_cases i; simp [Fin.snoc_last]
  rw [he]
  rfl

private theorem realize_rvEx {K α : Type} [LRV.Structure K] {ϖ : K} {n : ℕ}
    (φ : LRVpt.BoundedFormula α (n + 1))
    (v : α → Section2.Pointed K ϖ) (x : Fin n → Section2.Pointed K ϖ) :
    (rvEx φ).Realize v x ↔
      ∃ y : K, iRV y ∧ φ.Realize v (Fin.snoc x (Section2.Pointed.mk ϖ y)) := by
  simp only [rvEx, BoundedFormula.realize_not, realize_rvAll, not_forall, not_not, exists_prop]

private def extFin {m n : ℕ} (f : Fin m → Fin n) : Fin (m + 1) → Fin (n + 1) :=
  Fin.lastCases (Fin.last n) (Fin.castSucc ∘ f)

private def rebind {α : Type} : {m n : ℕ} → (Fin m → Fin n) →
    LRVpt.BoundedFormula α m → LRVpt.BoundedFormula α n
  | _, _, _, .falsum => .falsum
  | _, _, f, .equal t u =>
      .equal (t.relabel (Sum.map id f)) (u.relabel (Sum.map id f))
  | _, _, f, .rel R ts =>
      .rel R (fun i => (ts i).relabel (Sum.map id f))
  | _, _, f, .imp φ ψ => (rebind f φ).imp (rebind f ψ)
  | _, _, f, .all φ => (rebind (extFin f) φ).all

private theorem isPtPolyTerm_relabel {α β : Type} (g : α → β) {t : LRVpt.Term α}
    (ht : IsPtPolyTerm t) : IsPtPolyTerm (t.relabel g) := by
  induction ht with
  | pt =>
    have he : tPt.relabel g = (tPt : LRVpt.Term β) := by
      change Term.func (L := LRVpt) (l := 0) (Sum.inr ()) _ =
        Term.func (L := LRVpt) (l := 0) (Sum.inr ()) _
      exact congrArg _ (Subsingleton.elim _ _)
    rw [he]
    exact .pt
  | func f hf ts _ ih => exact .func f hf _ ih

private theorem isRVTerm_relabel {α β : Type} (g : α → β) {t : LRVpt.Term α}
    (ht : IsRVTerm t) : IsRVTerm (t.relabel g) := by
  induction ht with
  | var a => exact .var (g a)
  | rv ts h => exact .rv _ (isPtPolyTerm_relabel g h)
  | func f hf ts _ ih => exact .func f hf _ ih

private theorem isRVFormula_rebind {α : Type} {m n : ℕ} (f : Fin m → Fin n)
    {φ : LRVpt.BoundedFormula α m} (h : IsRVFormula φ) : IsRVFormula (rebind f φ) := by
  induction h generalizing n with
  | falsum => exact .falsum
  | equal t u ht hu =>
    exact .equal _ _ (isRVTerm_relabel _ ht) (isRVTerm_relabel _ hu)
  | rel R hR ts hts =>
    exact .rel R hR _ (fun i => isRVTerm_relabel _ (hts i))
  | imp _ _ ih₁ ih₂ => exact .imp (ih₁ f) (ih₂ f)
  | @all k χ _ ih =>
    have hguard : (fun i : Fin 1 =>
        ((![Term.var (Sum.inr (Fin.last k))] : Fin 1 → LRVpt.Term (α ⊕ Fin (k + 1))) i).relabel
          (Sum.map id (extFin f))) = ![Term.var (Sum.inr (Fin.last n))] := by
      funext i
      fin_cases i
      simp [extFin]
    show IsRVFormula (((BoundedFormula.rel (Sum.inl Rel.memRV) _).imp
      (rebind (extFin f) χ)).all)
    rw [hguard]
    exact .all (ih (extFin f))

private theorem realize_rebind {K α : Type} [LRV.Structure K] {ϖ : K} {m n : ℕ}
    (f : Fin m → Fin n) (φ : LRVpt.BoundedFormula α m)
    (v : α → Section2.Pointed K ϖ) (x : Fin n → Section2.Pointed K ϖ) :
    (rebind f φ).Realize v x ↔ φ.Realize v (x ∘ f) := by
  induction φ generalizing n with
  | falsum => rfl
  | equal t u =>
    change (t.relabel (Sum.map id f)).realize (Sum.elim v x) =
        (u.relabel (Sum.map id f)).realize (Sum.elim v x) ↔
      t.realize (Sum.elim v (x ∘ f)) = u.realize (Sum.elim v (x ∘ f))
    have he : Sum.elim v x ∘ Sum.map id f = Sum.elim v (x ∘ f) := by
      funext i; cases i <;> rfl
    simp only [Term.realize_relabel, he]
  | rel R ts =>
    change Structure.RelMap (L := LRVpt) R
        (fun i => ((ts i).relabel (Sum.map id f)).realize (Sum.elim v x)) ↔
      Structure.RelMap (L := LRVpt) R (fun i => (ts i).realize (Sum.elim v (x ∘ f)))
    have he : Sum.elim v x ∘ Sum.map id f = Sum.elim v (x ∘ f) := by
      funext i; cases i <;> rfl
    simp only [Term.realize_relabel, he]
  | imp φ ψ ihφ ihψ =>
    simp only [rebind, BoundedFormula.realize_imp, ihφ f x, ihψ f x]
  | all φ ih =>
    simp only [rebind, BoundedFormula.realize_all]
    refine forall_congr' fun a => (ih (extFin f) (Fin.snoc x a)).trans ?_
    have he : Fin.snoc x a ∘ extFin f = Fin.snoc (x ∘ f) a := by
      funext i
      cases i using Fin.lastCases with
      | last => simp [extFin]
      | cast j => simp [extFin]
    rw [he]

private def dropSecondLast (n : ℕ) : Fin (n + 1) → Fin (n + 2) :=
  Fin.lastCases (Fin.last (n + 1)) (Fin.castSucc ∘ Fin.castSucc)

private theorem snoc_comp_dropSecondLast {X : Type} {n : ℕ} (x : Fin n → X) (y z : X) :
    Fin.snoc (Fin.snoc x y) z ∘ dropSecondLast n = Fin.snoc x z := by
  funext i
  cases i using Fin.lastCases with
  | last => simp [dropSecondLast]
  | cast j => simp [dropSecondLast]

/-! ## Translating RV-sorted `Expanded Language.empty` formulas to `IsRVFormula` in `LRVpt` -/

private def trClosedVF {γ β : Type} : (Expanded EmptyLang).Term γ → LRVpt.Term β
  | .var _ => Term.func (.inl .vfZero) Fin.elim0
  | .func f ts =>
    match f with
    | .inr _ => Term.func (.inl .vfZero) Fin.elim0
    | .inl .vfZero => Term.func (.inl .vfZero) Fin.elim0
    | .inl .vfOne => Term.func (.inl .vfOne) Fin.elim0
    | .inl .vfAdd => Term.func (.inl .vfAdd) ![trClosedVF (ts 0), trClosedVF (ts 1)]
    | .inl .vfNeg => Term.func (.inl .vfNeg) ![trClosedVF (ts 0)]
    | .inl .vfMul => Term.func (.inl .vfMul) ![trClosedVF (ts 0), trClosedVF (ts 1)]
    | .inl _ => Term.func (.inl .vfZero) Fin.elim0

private theorem isPtPolyTerm_trClosedVF {γ β : Type} (t : (Expanded EmptyLang).Term γ) :
    IsPtPolyTerm (trClosedVF (β := β) t) := by
  induction t with
  | var _ => exact .func .vfZero trivial Fin.elim0 (fun i => i.elim0)
  | func f ts ih =>
    cases f with
    | inr f => exact Empty.elim f
    | inl f =>
      cases f with
      | vfZero => exact .func .vfZero trivial Fin.elim0 (fun i => i.elim0)
      | vfOne => exact .func .vfOne trivial Fin.elim0 (fun i => i.elim0)
      | vfAdd =>
        exact .func .vfAdd trivial _ (fun i => by fin_cases i <;> exact ih _)
      | vfNeg =>
        exact .func .vfNeg trivial _ (fun i => by fin_cases i; exact ih 0)
      | vfMul =>
        exact .func .vfMul trivial _ (fun i => by fin_cases i <;> exact ih _)
      | rvOne | rvZero | rvMul | rvInv | kAdd | kNeg | rvMap =>
        exact .func .vfZero trivial Fin.elim0 (fun i => i.elim0)

private theorem realize_trClosedVF {K γ β : Type} [LRV.Structure K] {ϖ : K}
    (t : (Expanded EmptyLang).Term γ)
    (ht : RVTermSupport.termSort (fun _ : γ => SortTag.rv) t = some .vf)
    (u : γ → K) (w : β → Section2.Pointed K ϖ) :
    (trClosedVF (β := β) t).realize w =
      Section2.Pointed.mk ϖ (@Term.realize _ K (emptyExpandedStructure K) _ u t) := by
  induction t with
  | var _ => cases ht
  | func f ts ih =>
    obtain ⟨harg, hres⟩ := (RVTermSupport.termSort_func _ f ts).mp ht
    cases f with
    | inr f => exact Empty.elim f
    | inl f =>
      cases f with
      | vfZero =>
        change Structure.funMap (L := LRV) Fn.vfZero _ = Structure.funMap (L := LRV) Fn.vfZero _
        exact congrArg _ (Subsingleton.elim _ _)
      | vfOne =>
        change Structure.funMap (L := LRV) Fn.vfOne _ = Structure.funMap (L := LRV) Fn.vfOne _
        exact congrArg _ (Subsingleton.elim _ _)
      | vfAdd =>
        change Structure.funMap (L := LRV) Fn.vfAdd _ = Structure.funMap (L := LRV) Fn.vfAdd _
        congr 1; funext i; fin_cases i
        · exact ih 0 (harg 0)
        · exact ih 1 (harg 1)
      | vfNeg =>
        change Structure.funMap (L := LRV) Fn.vfNeg _ = Structure.funMap (L := LRV) Fn.vfNeg _
        congr 1; funext i; fin_cases i
        exact ih 0 (harg 0)
      | vfMul =>
        change Structure.funMap (L := LRV) Fn.vfMul _ = Structure.funMap (L := LRV) Fn.vfMul _
        congr 1; funext i; fin_cases i
        · exact ih 0 (harg 0)
        · exact ih 1 (harg 1)
      | rvOne | rvZero | rvMul | rvInv | kAdd | kNeg | rvMap => cases hres

private def rvZeroPt {α : Type} : LRVpt.Term α := Term.func (.inl .rvZero) Fin.elim0

private def rvOnePt {α : Type} : LRVpt.Term α := Term.func (.inl .rvOne) Fin.elim0

private theorem isRVTerm_rvZeroPt {α : Type} : IsRVTerm (rvZeroPt (α := α)) :=
  .func .rvZero trivial Fin.elim0 (fun i => i.elim0)

private theorem isRVTerm_rvOnePt {α : Type} : IsRVTerm (rvOnePt (α := α)) :=
  .func .rvOne trivial Fin.elim0 (fun i => i.elim0)

private def invRel {α : Type} {n : ℕ} (tA tY : LRVpt.Term (α ⊕ Fin n)) :
    LRVpt.BoundedFormula α n :=
  (BoundedFormula.equal tA rvZeroPt ⊓ BoundedFormula.equal tY rvZeroPt) ⊔
    (∼(BoundedFormula.equal tA rvZeroPt) ⊓
      BoundedFormula.equal (Term.func (.inl .rvMul) ![tY, tA]) rvOnePt)

private theorem isRVFormula_invRel {α : Type} {n : ℕ} {tA tY : LRVpt.Term (α ⊕ Fin n)}
    (hA : IsRVTerm tA) (hY : IsRVTerm tY) : IsRVFormula (invRel tA tY) :=
  isRVFormula_sup
    (isRVFormula_inf (.equal _ _ hA isRVTerm_rvZeroPt) (.equal _ _ hY isRVTerm_rvZeroPt))
    (isRVFormula_inf (isRVFormula_not (.equal _ _ hA isRVTerm_rvZeroPt))
      (.equal _ _ (.func .rvMul trivial _ (fun i => by fin_cases i <;> assumption))
        isRVTerm_rvOnePt))

private def evalTwo {α : Type} {n : ℕ}
    (g₀ g₁ : LRVpt.BoundedFormula α (n + 1)) (body : LRVpt.BoundedFormula α (n + 2)) :
    LRVpt.BoundedFormula α n :=
  rvEx (g₀ ⊓ rvEx (rebind (dropSecondLast n) g₁ ⊓ body))

private theorem isRVFormula_evalTwo {α : Type} {n : ℕ}
    {g₀ g₁ : LRVpt.BoundedFormula α (n + 1)} {body : LRVpt.BoundedFormula α (n + 2)}
    (h₀ : IsRVFormula g₀) (h₁ : IsRVFormula g₁) (hb : IsRVFormula body) :
    IsRVFormula (evalTwo g₀ g₁ body) :=
  isRVFormula_rvEx (isRVFormula_inf h₀
    (isRVFormula_rvEx (isRVFormula_inf (isRVFormula_rebind _ h₁) hb)))

private theorem realize_evalTwo {K α : Type} [LRV.Structure K] {ϖ : K} {n : ℕ}
    {g₀ g₁ : LRVpt.BoundedFormula α (n + 1)} {body : LRVpt.BoundedFormula α (n + 2)}
    (v : α → Section2.Pointed K ϖ) (x : Fin n → Section2.Pointed K ϖ) {a₀ a₁ : K}
    (ha₀ : iRV a₀) (ha₁ : iRV a₁)
    (hg₀ : ∀ z : K, iRV z → (g₀.Realize v (Fin.snoc x (Section2.Pointed.mk ϖ z)) ↔ z = a₀))
    (hg₁ : ∀ z : K, iRV z → (g₁.Realize v (Fin.snoc x (Section2.Pointed.mk ϖ z)) ↔ z = a₁)) :
    (evalTwo g₀ g₁ body).Realize v x ↔
      body.Realize v
        (Fin.snoc (Fin.snoc x (Section2.Pointed.mk ϖ a₀)) (Section2.Pointed.mk ϖ a₁)) := by
  simp only [evalTwo, realize_rvEx, BoundedFormula.realize_inf, realize_rebind,
    snoc_comp_dropSecondLast]
  constructor
  · rintro ⟨z₀, hz₀, h0, z₁, hz₁, h1, hbody⟩
    have e₀ : z₀ = a₀ := (hg₀ z₀ hz₀).mp h0
    have e₁ : z₁ = a₁ := (hg₁ z₁ hz₁).mp h1
    subst e₀; subst e₁
    exact hbody
  · intro hbody
    exact ⟨a₀, ha₀, (hg₀ a₀ ha₀).mpr rfl, a₁, ha₁, (hg₁ a₁ ha₁).mpr rfl, hbody⟩

private def termGraph {α : Type} {n : ℕ} :
    (Expanded EmptyLang).Term (α ⊕ Fin n) → LRVpt.BoundedFormula α (n + 1)
  | .var (.inl a) => BoundedFormula.equal (Term.var (.inr (Fin.last n))) (Term.var (.inl a))
  | .var (.inr i) => BoundedFormula.equal (Term.var (.inr (Fin.last n))) (Term.var (.inr i.castSucc))
  | .func f ts =>
    match f with
    | .inr _ => BoundedFormula.equal (Term.var (.inr (Fin.last n))) rvZeroPt
    | .inl .rvZero => BoundedFormula.equal (Term.var (.inr (Fin.last n))) rvZeroPt
    | .inl .rvOne => BoundedFormula.equal (Term.var (.inr (Fin.last n))) rvOnePt
    | .inl .rvMap =>
        BoundedFormula.equal (Term.var (.inr (Fin.last n)))
          (Term.func (.inl .rvMap) ![trClosedVF (ts 0)])
    | .inl .kNeg =>
        rvEx (rebind (dropSecondLast n) (termGraph (ts 0)) ⊓
          BoundedFormula.equal (Term.var (.inr (Fin.last n).castSucc))
            (Term.func (.inl .kNeg) ![Term.var (.inr (Fin.last (n + 1)))]))
    | .inl .rvInv =>
        rvEx (rebind (dropSecondLast n) (termGraph (ts 0)) ⊓
          invRel (Term.var (.inr (Fin.last (n + 1)))) (Term.var (.inr (Fin.last n).castSucc)))
    | .inl .rvMul =>
        evalTwo (rebind (dropSecondLast n) (termGraph (ts 0)))
          (rebind (dropSecondLast n) (termGraph (ts 1)))
          (BoundedFormula.equal (Term.var (.inr (Fin.last n).castSucc.castSucc))
            (Term.func (.inl .rvMul)
              ![Term.var (.inr (Fin.last (n + 1)).castSucc), Term.var (.inr (Fin.last (n + 2)))]))
    | .inl .kAdd =>
        evalTwo (rebind (dropSecondLast n) (termGraph (ts 0)))
          (rebind (dropSecondLast n) (termGraph (ts 1)))
          (BoundedFormula.equal (Term.var (.inr (Fin.last n).castSucc.castSucc))
            (Term.func (.inl .kAdd)
              ![Term.var (.inr (Fin.last (n + 1)).castSucc), Term.var (.inr (Fin.last (n + 2)))]))
    | .inl _ => BoundedFormula.equal (Term.var (.inr (Fin.last n))) rvZeroPt

private theorem isRVFormula_termGraph {α : Type} {n : ℕ}
    (t : (Expanded EmptyLang).Term (α ⊕ Fin n)) : IsRVFormula (termGraph t) := by
  induction t with
  | var i =>
    cases i with
    | inl a => exact .equal _ _ (.var _) (.var _)
    | inr i => exact .equal _ _ (.var _) (.var _)
  | func f ts ih =>
    cases f with
    | inr f => exact Empty.elim f
    | inl f =>
      cases f with
      | rvZero => exact .equal _ _ (.var _) isRVTerm_rvZeroPt
      | rvOne => exact .equal _ _ (.var _) isRVTerm_rvOnePt
      | rvMap =>
        exact .equal _ _ (.var _) (.rv _ (isPtPolyTerm_trClosedVF (ts 0)))
      | kNeg =>
        exact isRVFormula_rvEx (isRVFormula_inf (isRVFormula_rebind _ (ih 0))
          (.equal _ _ (.var _) (.func .kNeg trivial _ (fun i => by fin_cases i; exact .var _))))
      | rvInv =>
        exact isRVFormula_rvEx (isRVFormula_inf (isRVFormula_rebind _ (ih 0))
          (isRVFormula_invRel (.var _) (.var _)))
      | rvMul =>
        exact isRVFormula_evalTwo (isRVFormula_rebind _ (ih 0)) (isRVFormula_rebind _ (ih 1))
          (.equal _ _ (.var _) (.func .rvMul trivial _ (fun i => by fin_cases i <;> exact .var _)))
      | kAdd =>
        exact isRVFormula_evalTwo (isRVFormula_rebind _ (ih 0)) (isRVFormula_rebind _ (ih 1))
          (.equal _ _ (.var _) (.func .kAdd trivial _ (fun i => by fin_cases i <;> exact .var _)))
      | vfZero | vfOne | vfAdd | vfNeg | vfMul =>
        exact .equal _ _ (.var _) isRVTerm_rvZeroPt

private theorem realize_termGraph {K α : Type} [LRV.Structure K]
    (hK : K ⊨ HenselianTheory.valuedField) {ϖ : K} {n : ℕ}
    (t : (Expanded EmptyLang).Term (α ⊕ Fin n))
    (ht : RVTermSupport.termSort (fun _ : α ⊕ Fin n => SortTag.rv) t = some .rv)
    (v : α → K) (hv : ∀ a, iRV (v a)) (x : Fin n → K) (hx : ∀ i, iRV (x i))
    (y : K) (hy : iRV y) :
    (termGraph t).Realize (M := Section2.Pointed K ϖ) (Section2.Pointed.mk ϖ ∘ v)
        (Fin.snoc (Section2.Pointed.mk ϖ ∘ x) (Section2.Pointed.mk ϖ y)) ↔
      y = @Term.realize _ K (emptyExpandedStructure K) _ (Sum.elim v x) t := by
  have hsort : ∀ i : α ⊕ Fin n, sortEval SortTag.rv (Sum.elim v x i) := fun i =>
    Sum.rec hv hx i
  induction t generalizing y with
  | var i =>
    cases i with
    | inl a =>
      change (Term.var (L := LRVpt) (Sum.inr (Fin.last n))).realize (M := Section2.Pointed K ϖ)
          (Sum.elim (Section2.Pointed.mk ϖ ∘ v)
            (Fin.snoc (Section2.Pointed.mk ϖ ∘ x) (Section2.Pointed.mk ϖ y))) =
        (Term.var (L := LRVpt) (Sum.inl a)).realize (M := Section2.Pointed K ϖ)
          (Sum.elim (Section2.Pointed.mk ϖ ∘ v)
            (Fin.snoc (Section2.Pointed.mk ϖ ∘ x) (Section2.Pointed.mk ϖ y))) ↔ y = v a
      simp [Fin.snoc_last]
      rfl
    | inr j =>
      change (Term.var (L := LRVpt) (Sum.inr (Fin.last n))).realize (M := Section2.Pointed K ϖ)
          (Sum.elim (Section2.Pointed.mk ϖ ∘ v)
            (Fin.snoc (Section2.Pointed.mk ϖ ∘ x) (Section2.Pointed.mk ϖ y))) =
        (Term.var (L := LRVpt) (Sum.inr j.castSucc)).realize (M := Section2.Pointed K ϖ)
          (Sum.elim (Section2.Pointed.mk ϖ ∘ v)
            (Fin.snoc (Section2.Pointed.mk ϖ ∘ x) (Section2.Pointed.mk ϖ y))) ↔ y = x j
      simp [Fin.snoc_last, Fin.snoc_castSucc]
      rfl
  | func f ts ih =>
    obtain ⟨harg, hres⟩ := (RVTermSupport.termSort_func _ f ts).mp ht
    cases f with
    | inr f => exact Empty.elim f
    | inl f =>
      cases f with
      | vfZero | vfOne | vfAdd | vfNeg | vfMul => cases hres
      | rvZero =>
        change (Term.var (L := LRVpt) (Sum.inr (Fin.last n))).realize (M := Section2.Pointed K ϖ)
            (Sum.elim (Section2.Pointed.mk ϖ ∘ v)
              (Fin.snoc (Section2.Pointed.mk ϖ ∘ x) (Section2.Pointed.mk ϖ y))) =
          rvZeroPt.realize (M := Section2.Pointed K ϖ)
            (Sum.elim (Section2.Pointed.mk ϖ ∘ v)
              (Fin.snoc (Section2.Pointed.mk ϖ ∘ x) (Section2.Pointed.mk ϖ y))) ↔ _
        simp only [Term.realize_var, Sum.elim_inr, Fin.snoc_last]
        change y = Structure.funMap (L := LRV) Fn.rvZero _ ↔
          y = Structure.funMap (L := LRV) Fn.rvZero _
        exact (congrArg (fun z => y = Structure.funMap (L := LRV) Fn.rvZero z)
          (Subsingleton.elim _ _)).to_iff
      | rvOne =>
        change (Term.var (L := LRVpt) (Sum.inr (Fin.last n))).realize (M := Section2.Pointed K ϖ)
            (Sum.elim (Section2.Pointed.mk ϖ ∘ v)
              (Fin.snoc (Section2.Pointed.mk ϖ ∘ x) (Section2.Pointed.mk ϖ y))) =
          rvOnePt.realize (M := Section2.Pointed K ϖ)
            (Sum.elim (Section2.Pointed.mk ϖ ∘ v)
              (Fin.snoc (Section2.Pointed.mk ϖ ∘ x) (Section2.Pointed.mk ϖ y))) ↔ _
        simp only [Term.realize_var, Sum.elim_inr, Fin.snoc_last]
        change y = Structure.funMap (L := LRV) Fn.rvOne _ ↔
          y = Structure.funMap (L := LRV) Fn.rvOne _
        exact (congrArg (fun z => y = Structure.funMap (L := LRV) Fn.rvOne z)
          (Subsingleton.elim _ _)).to_iff
      | rvMap =>
        change (Term.var (L := LRVpt) (Sum.inr (Fin.last n))).realize (M := Section2.Pointed K ϖ)
            (Sum.elim (Section2.Pointed.mk ϖ ∘ v)
              (Fin.snoc (Section2.Pointed.mk ϖ ∘ x) (Section2.Pointed.mk ϖ y))) =
          (Term.func (L := LRVpt) (Sum.inl Fn.rvMap) ![trClosedVF (ts 0)]).realize
            (M := Section2.Pointed K ϖ)
            (Sum.elim (Section2.Pointed.mk ϖ ∘ v)
              (Fin.snoc (Section2.Pointed.mk ϖ ∘ x) (Section2.Pointed.mk ϖ y))) ↔ _
        simp only [Term.realize_var, Sum.elim_inr, Fin.snoc_last]
        have h0 := realize_trClosedVF (K := K) (ϖ := ϖ) (ts 0) (harg 0) (Sum.elim v x)
          (Sum.elim (Section2.Pointed.mk ϖ ∘ v)
            (Fin.snoc (Section2.Pointed.mk ϖ ∘ x) (Section2.Pointed.mk ϖ y)))
        change y = Structure.funMap (L := LRV) Fn.rvMap _ ↔
          y = Structure.funMap (L := LRV) Fn.rvMap _
        have hargs : (fun i : Fin 1 =>
            (![trClosedVF (ts 0)] i).realize (M := Section2.Pointed K ϖ)
              (Sum.elim (Section2.Pointed.mk ϖ ∘ v)
                (Fin.snoc (Section2.Pointed.mk ϖ ∘ x) (Section2.Pointed.mk ϖ y)))) =
            fun i : Fin 1 => @Term.realize _ K (emptyExpandedStructure K) _ (Sum.elim v x) (ts i) := by
          funext i; fin_cases i; exact h0
        rw [hargs]
      | kNeg =>
        have ha₀ : iRV (@Term.realize _ K (emptyExpandedStructure K) _ (Sum.elim v x) (ts 0)) :=
          termSort_realize_sort hK (fun _ => .rv) (Sum.elim v x) hsort (ts 0) (harg 0)
        simp only [termGraph, realize_rvEx, BoundedFormula.realize_inf, realize_rebind,
          snoc_comp_dropSecondLast]
        have hfun (z : K) :
            (BoundedFormula.equal (L := LRVpt) (Term.var (Sum.inr (Fin.last n).castSucc))
              (Term.func (L := LRVpt) (Sum.inl Fn.kNeg)
                ![Term.var (Sum.inr (Fin.last (n + 1)))])).Realize
              (M := Section2.Pointed K ϖ) (Section2.Pointed.mk ϖ ∘ v)
              (Fin.snoc (Fin.snoc (Section2.Pointed.mk ϖ ∘ x) (Section2.Pointed.mk ϖ y))
                (Section2.Pointed.mk ϖ z)) ↔ y = TrivCase.iKNeg z := by
          change (Term.var (L := LRVpt) (Sum.inr (Fin.last n).castSucc)).realize
              (M := Section2.Pointed K ϖ)
              (Sum.elim (Section2.Pointed.mk ϖ ∘ v)
                (Fin.snoc (Fin.snoc (Section2.Pointed.mk ϖ ∘ x) (Section2.Pointed.mk ϖ y))
                  (Section2.Pointed.mk ϖ z))) =
            (Term.func (L := LRVpt) (Sum.inl Fn.kNeg)
              ![Term.var (Sum.inr (Fin.last (n + 1)))]).realize (M := Section2.Pointed K ϖ)
              (Sum.elim (Section2.Pointed.mk ϖ ∘ v)
                (Fin.snoc (Fin.snoc (Section2.Pointed.mk ϖ ∘ x) (Section2.Pointed.mk ϖ y))
                  (Section2.Pointed.mk ϖ z))) ↔ y = TrivCase.iKNeg z
          simp only [Term.realize_var, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last]
          have hkn : (Term.func (L := LRVpt) (Sum.inl Fn.kNeg)
              ![Term.var (Sum.inr (Fin.last (n + 1)))]).realize (M := Section2.Pointed K ϖ)
              (Sum.elim (Section2.Pointed.mk ϖ ∘ v)
                (Fin.snoc (Fin.snoc (Section2.Pointed.mk ϖ ∘ x) (Section2.Pointed.mk ϖ y))
                  (Section2.Pointed.mk ϖ z))) =
              Section2.Pointed.mk ϖ (TrivCase.iKNeg z) := by
            change Structure.funMap (L := LRV) Fn.kNeg _ = Structure.funMap (L := LRV) Fn.kNeg _
            congr 1; funext i; fin_cases i; simp [Fin.snoc_last]; rfl
          rw [hkn]
          rfl
        have hrhs : @Term.realize _ K (emptyExpandedStructure K) _ (Sum.elim v x)
            (Term.func (.inl Fn.kNeg) ts) =
            TrivCase.iKNeg (@Term.realize _ K (emptyExpandedStructure K) _ (Sum.elim v x) (ts 0)) := by
          change Structure.funMap (L := LRV) Fn.kNeg _ = Structure.funMap (L := LRV) Fn.kNeg _
          congr 1; funext i; fin_cases i; rfl
        rw [hrhs]
        constructor
        · rintro ⟨z, hz, hg, heq⟩
          have ez : z = @Term.realize _ K (emptyExpandedStructure K) _ (Sum.elim v x) (ts 0) :=
            (ih 0 (harg 0) z hz).mp hg
          exact ((hfun z).mp heq).trans (congrArg TrivCase.iKNeg ez)
        · intro heq
          exact ⟨_, ha₀, (ih 0 (harg 0) _ ha₀).mpr rfl, (hfun _).mpr heq⟩
      | rvInv =>
        have ha₀ : iRV (@Term.realize _ K (emptyExpandedStructure K) _ (Sum.elim v x) (ts 0)) :=
          termSort_realize_sort hK (fun _ => .rv) (Sum.elim v x) hsort (ts 0) (harg 0)
        simp only [termGraph, realize_rvEx, BoundedFormula.realize_inf, realize_rebind,
          snoc_comp_dropSecondLast]
        have hinv (z : K) :
            (invRel (Term.var (.inr (Fin.last (n + 1))))
              (Term.var (.inr (Fin.last n).castSucc))).Realize (M := Section2.Pointed K ϖ)
              (Section2.Pointed.mk ϖ ∘ v)
              (Fin.snoc (Fin.snoc (Section2.Pointed.mk ϖ ∘ x) (Section2.Pointed.mk ϖ y))
                (Section2.Pointed.mk ϖ z)) ↔
            (z = iRVZero ∧ y = iRVZero) ∨ (z ≠ iRVZero ∧ iRVMul y z = iRVOne) := by
          let env := Sum.elim (Section2.Pointed.mk ϖ ∘ v)
            (Fin.snoc (Fin.snoc (Section2.Pointed.mk ϖ ∘ x) (Section2.Pointed.mk ϖ y))
              (Section2.Pointed.mk ϖ z))
          have hz0 : (rvZeroPt : LRVpt.Term (α ⊕ Fin (n + 2))).realize (M := Section2.Pointed K ϖ)
              env = Section2.Pointed.mk ϖ (iRVZero (M := K)) := by
            change Structure.funMap (L := LRV) Fn.rvZero _ =
              Structure.funMap (L := LRV) Fn.rvZero _
            exact congrArg _ (Subsingleton.elim _ _)
          have hz1 : (rvOnePt : LRVpt.Term (α ⊕ Fin (n + 2))).realize (M := Section2.Pointed K ϖ)
              env = Section2.Pointed.mk ϖ (iRVOne (M := K)) := by
            change Structure.funMap (L := LRV) Fn.rvOne _ =
              Structure.funMap (L := LRV) Fn.rvOne _
            exact congrArg _ (Subsingleton.elim _ _)
          have hvZ : (Term.var (L := LRVpt) (Sum.inr (Fin.last (n + 1))) :
              LRVpt.Term (α ⊕ Fin (n + 2))).realize (M := Section2.Pointed K ϖ) env =
              Section2.Pointed.mk ϖ z := by
            simp [env, Fin.snoc_last]
          have hvY : (Term.var (L := LRVpt) (Sum.inr (Fin.last n).castSucc) :
              LRVpt.Term (α ⊕ Fin (n + 2))).realize (M := Section2.Pointed K ϖ) env =
              Section2.Pointed.mk ϖ y := by
            simp [env, Fin.snoc_castSucc, Fin.snoc_last]
          have hmul : (Term.func (L := LRVpt) (Sum.inl Fn.rvMul)
              ![Term.var (Sum.inr (Fin.last n).castSucc),
                Term.var (Sum.inr (Fin.last (n + 1)))]).realize (M := Section2.Pointed K ϖ) env =
              Section2.Pointed.mk ϖ (iRVMul y z) := by
            change Structure.funMap (L := LRV) Fn.rvMul _ = Structure.funMap (L := LRV) Fn.rvMul _
            congr 1; funext i; fin_cases i
            · exact hvY
            · exact hvZ
          simp only [invRel, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
            BoundedFormula.realize_not]
          change ((_ = _ ∧ _ = _) ∨ (¬ _ = _ ∧ _ = _)) ↔ _
          change ((Term.realize env _ = Term.realize env _ ∧
              Term.realize env _ = Term.realize env _) ∨
            (¬ Term.realize env _ = Term.realize env _ ∧
              Term.realize env _ = Term.realize env _)) ↔ _
          rw [hvZ, hvY, hz0, hz1, hmul]
          rfl
        have hrhs : @Term.realize _ K (emptyExpandedStructure K) _ (Sum.elim v x)
            (Term.func (.inl Fn.rvInv) ts) =
            iRVInvFn (@Term.realize _ K (emptyExpandedStructure K) _ (Sum.elim v x) (ts 0)) := by
          change Structure.funMap (L := LRV) Fn.rvInv _ = Structure.funMap (L := LRV) Fn.rvInv _
          congr 1; funext i; fin_cases i; rfl
        rw [hrhs]
        constructor
        · rintro ⟨z, hz, hg, hcond⟩
          have ez : z = @Term.realize _ K (emptyExpandedStructure K) _ (Sum.elim v x) (ts 0) :=
            (ih 0 (harg 0) z hz).mp hg
          rw [hinv z, ez] at hcond
          exact (rvInv_iff_of_valuedField hK ha₀ hy).mpr hcond
        · intro heq
          refine ⟨_, ha₀, (ih 0 (harg 0) _ ha₀).mpr rfl, ?_⟩
          rw [hinv]
          exact (rvInv_iff_of_valuedField hK ha₀ hy).mp heq
      | rvMul =>
        have ha₀ : iRV (@Term.realize _ K (emptyExpandedStructure K) _ (Sum.elim v x) (ts 0)) :=
          termSort_realize_sort hK (fun _ => .rv) (Sum.elim v x) hsort (ts 0) (harg 0)
        have ha₁ : iRV (@Term.realize _ K (emptyExpandedStructure K) _ (Sum.elim v x) (ts 1)) :=
          termSort_realize_sort hK (fun _ => .rv) (Sum.elim v x) hsort (ts 1) (harg 1)
        simp only [termGraph]
        rw [realize_evalTwo (Section2.Pointed.mk ϖ ∘ v)
          (Fin.snoc (Section2.Pointed.mk ϖ ∘ x) (Section2.Pointed.mk ϖ y))
          ha₀ ha₁
          (fun z hz => by
            rw [realize_rebind, snoc_comp_dropSecondLast]
            exact ih 0 (harg 0) z hz)
          (fun z hz => by
            rw [realize_rebind, snoc_comp_dropSecondLast]
            exact ih 1 (harg 1) z hz)]
        let env := Sum.elim (Section2.Pointed.mk ϖ ∘ v)
          (Fin.snoc
            (Fin.snoc (Fin.snoc (Section2.Pointed.mk ϖ ∘ x) (Section2.Pointed.mk ϖ y))
              (Section2.Pointed.mk ϖ (@Term.realize _ K (emptyExpandedStructure K) _
                (Sum.elim v x) (ts 0))))
            (Section2.Pointed.mk ϖ (@Term.realize _ K (emptyExpandedStructure K) _
              (Sum.elim v x) (ts 1))))
        change (Term.var (L := LRVpt) (Sum.inr (Fin.last n).castSucc.castSucc)).realize
            (M := Section2.Pointed K ϖ) env =
          (Term.func (L := LRVpt) (Sum.inl Fn.rvMul)
            ![Term.var (Sum.inr (Fin.last (n + 1)).castSucc),
              Term.var (Sum.inr (Fin.last (n + 2)))]).realize
            (M := Section2.Pointed K ϖ) env ↔ _
        have hvY : (Term.var (L := LRVpt) (Sum.inr (Fin.last n).castSucc.castSucc)).realize
            (M := Section2.Pointed K ϖ) env = Section2.Pointed.mk ϖ y := by
          simp [env, Fin.snoc_castSucc, Fin.snoc_last]
        rw [hvY]
        change y = Structure.funMap (L := LRV) Fn.rvMul _ ↔
          y = Structure.funMap (L := LRV) Fn.rvMul _
        have hargs : (fun i : Fin 2 =>
            (![Term.var (Sum.inr (Fin.last (n + 1)).castSucc),
               Term.var (Sum.inr (Fin.last (n + 2)))] i : LRVpt.Term (α ⊕ Fin (n + 3))).realize
              (M := Section2.Pointed K ϖ) env) =
            fun i : Fin 2 => @Term.realize _ K (emptyExpandedStructure K) _ (Sum.elim v x) (ts i) := by
          funext i; fin_cases i <;> simp [env, Fin.snoc_last, Fin.snoc_castSucc] <;> rfl
        rw [hargs]
      | kAdd =>
        have ha₀ : iRV (@Term.realize _ K (emptyExpandedStructure K) _ (Sum.elim v x) (ts 0)) :=
          termSort_realize_sort hK (fun _ => .rv) (Sum.elim v x) hsort (ts 0) (harg 0)
        have ha₁ : iRV (@Term.realize _ K (emptyExpandedStructure K) _ (Sum.elim v x) (ts 1)) :=
          termSort_realize_sort hK (fun _ => .rv) (Sum.elim v x) hsort (ts 1) (harg 1)
        simp only [termGraph]
        rw [realize_evalTwo (Section2.Pointed.mk ϖ ∘ v)
          (Fin.snoc (Section2.Pointed.mk ϖ ∘ x) (Section2.Pointed.mk ϖ y))
          ha₀ ha₁
          (fun z hz => by
            rw [realize_rebind, snoc_comp_dropSecondLast]
            exact ih 0 (harg 0) z hz)
          (fun z hz => by
            rw [realize_rebind, snoc_comp_dropSecondLast]
            exact ih 1 (harg 1) z hz)]
        let env := Sum.elim (Section2.Pointed.mk ϖ ∘ v)
          (Fin.snoc
            (Fin.snoc (Fin.snoc (Section2.Pointed.mk ϖ ∘ x) (Section2.Pointed.mk ϖ y))
              (Section2.Pointed.mk ϖ (@Term.realize _ K (emptyExpandedStructure K) _
                (Sum.elim v x) (ts 0))))
            (Section2.Pointed.mk ϖ (@Term.realize _ K (emptyExpandedStructure K) _
              (Sum.elim v x) (ts 1))))
        change (Term.var (L := LRVpt) (Sum.inr (Fin.last n).castSucc.castSucc)).realize
            (M := Section2.Pointed K ϖ) env =
          (Term.func (L := LRVpt) (Sum.inl Fn.kAdd)
            ![Term.var (Sum.inr (Fin.last (n + 1)).castSucc),
              Term.var (Sum.inr (Fin.last (n + 2)))]).realize
            (M := Section2.Pointed K ϖ) env ↔ _
        have hvY : (Term.var (L := LRVpt) (Sum.inr (Fin.last n).castSucc.castSucc)).realize
            (M := Section2.Pointed K ϖ) env = Section2.Pointed.mk ϖ y := by
          simp [env, Fin.snoc_castSucc, Fin.snoc_last]
        rw [hvY]
        change y = Structure.funMap (L := LRV) Fn.kAdd _ ↔
          y = Structure.funMap (L := LRV) Fn.kAdd _
        have hargs : (fun i : Fin 2 =>
            (![Term.var (Sum.inr (Fin.last (n + 1)).castSucc),
               Term.var (Sum.inr (Fin.last (n + 2)))] i : LRVpt.Term (α ⊕ Fin (n + 3))).realize
              (M := Section2.Pointed K ϖ) env) =
            fun i : Fin 2 => @Term.realize _ K (emptyExpandedStructure K) _ (Sum.elim v x) (ts i) := by
          funext i; fin_cases i <;> simp [env, Fin.snoc_last, Fin.snoc_castSucc] <;> rfl
        rw [hargs]

private theorem snoc_const_rv {n : ℕ} :
    Fin.snoc (α := fun _ => SortTag) (fun _ : Fin n => SortTag.rv) SortTag.rv =
      fun _ => SortTag.rv := by
  funext i
  cases i using Fin.lastCases <;> simp

private theorem elim_const_rv {α : Type} {n : ℕ} :
    Sum.elim (fun _ : α => SortTag.rv) (fun _ : Fin n => SortTag.rv) = fun _ => SortTag.rv := by
  funext i
  cases i <;> rfl

private theorem trRVFormula_bounded {α : Type} {n : ℕ}
    (φ : (Expanded EmptyLang).BoundedFormula α n)
    (hQ : ExpandedLogic.IsVFQF φ)
    (hS : ExpandedLogic.WellSorted (fun _ : α => SortTag.rv) (fun _ : Fin n => SortTag.rv) φ) :
    ∃ ψ : LRVpt.BoundedFormula α n, IsRVFormula ψ ∧
      ∀ (K : Type) [LRV.Structure K] (_hK : K ⊨ HenselianTheory.valuedField) (ϖ : K)
        (v : α → K) (x : Fin n → K), (∀ a, iRV (v a)) → (∀ i, iRV (x i)) →
        (ψ.Realize (M := Section2.Pointed K ϖ) (Section2.Pointed.mk ϖ ∘ v)
            (Section2.Pointed.mk ϖ ∘ x) ↔
          @BoundedFormula.Realize _ K (emptyExpandedStructure K) _ _ φ v x) := by
  induction hQ with
  | falsum => exact ⟨⊥, .falsum, fun _ _ _ _ _ _ _ _ => Iff.rfl⟩
  | @atomic n _ h =>
    cases h with
    | equal t u =>
      cases hS with
      | @equal _ _ s _ _ ht hu =>
        rw [elim_const_rv] at ht hu
        cases s with
        | rv =>
          refine ⟨evalTwo (termGraph t) (termGraph u)
            (BoundedFormula.equal (Term.var (.inr (Fin.last n).castSucc))
              (Term.var (.inr (Fin.last (n + 1))))),
            isRVFormula_evalTwo (isRVFormula_termGraph t) (isRVFormula_termGraph u)
              (.equal _ _ (.var _) (.var _)), ?_⟩
          intro K _ hK ϖ v x hv hx
          have hsort : ∀ i : α ⊕ Fin n, sortEval SortTag.rv (Sum.elim v x i) :=
            fun i => Sum.rec hv hx i
          have hta := termSort_realize_sort hK _ (Sum.elim v x) hsort t ht
          have hua := termSort_realize_sort hK _ (Sum.elim v x) hsort u hu
          rw [realize_evalTwo (Section2.Pointed.mk ϖ ∘ v) (Section2.Pointed.mk ϖ ∘ x) hta hua
            (fun z hz => realize_termGraph hK t ht v hv x hx z hz)
            (fun z hz => realize_termGraph hK u hu v hv x hx z hz)]
          change (Term.var (L := LRVpt) (Sum.inr (Fin.last n).castSucc)).realize
              (M := Section2.Pointed K ϖ) _ =
            (Term.var (L := LRVpt) (Sum.inr (Fin.last (n + 1)))).realize
              (M := Section2.Pointed K ϖ) _ ↔ _
          simp only [Term.realize_var, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last]
          rfl
        | vf =>
          let diff : LRVpt.Term (α ⊕ Fin n) :=
            Term.func (.inl .vfAdd) ![trClosedVF t, Term.func (.inl .vfNeg) ![trClosedVF u] ]
          have hdiff : IsPtPolyTerm diff :=
            .func .vfAdd trivial _ (fun i => by
              fin_cases i
              · exact isPtPolyTerm_trClosedVF t
              · exact .func .vfNeg trivial _ (fun j => by
                  fin_cases j; exact isPtPolyTerm_trClosedVF u))
          refine ⟨BoundedFormula.equal (Term.func (.inl .rvMap) ![diff]) rvZeroPt,
            .equal _ _ (.rv _ hdiff) isRVTerm_rvZeroPt, ?_⟩
          intro K _ hK ϖ v x hv hx
          have hsort : ∀ i : α ⊕ Fin n, sortEval SortTag.rv (Sum.elim v x i) :=
            fun i => Sum.rec hv hx i
          have hta : iVF (@Term.realize _ K (emptyExpandedStructure K) _ (Sum.elim v x) t) :=
            termSort_realize_sort hK _ (Sum.elim v x) hsort t ht
          have hua : iVF (@Term.realize _ K (emptyExpandedStructure K) _ (Sum.elim v x) u) :=
            termSort_realize_sort hK _ (Sum.elim v x) hsort u hu
          have hrv : (Term.func (L := LRVpt) (Sum.inl Fn.rvMap) ![diff]).realize
              (M := Section2.Pointed K ϖ)
              (Sum.elim (Section2.Pointed.mk ϖ ∘ v) (Section2.Pointed.mk ϖ ∘ x)) =
              Section2.Pointed.mk ϖ (iRv (iVFAdd
                (@Term.realize _ K (emptyExpandedStructure K) _ (Sum.elim v x) t)
                (iVFNeg (@Term.realize _ K (emptyExpandedStructure K) _ (Sum.elim v x) u)))) := by
            change Structure.funMap (L := LRV) Fn.rvMap _ = Structure.funMap (L := LRV) Fn.rvMap _
            congr 1; funext i; fin_cases i
            change Structure.funMap (L := LRV) Fn.vfAdd _ = Structure.funMap (L := LRV) Fn.vfAdd _
            congr 1; funext j; fin_cases j
            · exact realize_trClosedVF t ht (Sum.elim v x) _
            · change Structure.funMap (L := LRV) Fn.vfNeg _ =
                Structure.funMap (L := LRV) Fn.vfNeg _
              congr 1; funext l; fin_cases l
              exact realize_trClosedVF u hu (Sum.elim v x) _
          have hz : (rvZeroPt : LRVpt.Term (α ⊕ Fin n)).realize (M := Section2.Pointed K ϖ)
              (Sum.elim (Section2.Pointed.mk ϖ ∘ v) (Section2.Pointed.mk ϖ ∘ x)) =
              Section2.Pointed.mk ϖ (iRVZero (M := K)) := by
            change Structure.funMap (L := LRV) Fn.rvZero _ =
              Structure.funMap (L := LRV) Fn.rvZero _
            exact congrArg _ (Subsingleton.elim _ _)
          change (Term.func (L := LRVpt) (Sum.inl Fn.rvMap) ![diff]).realize
              (M := Section2.Pointed K ϖ)
              (Sum.elim (Section2.Pointed.mk ϖ ∘ v) (Section2.Pointed.mk ϖ ∘ x)) =
            (rvZeroPt : LRVpt.Term (α ⊕ Fin n)).realize (M := Section2.Pointed K ϖ)
              (Sum.elim (Section2.Pointed.mk ϖ ∘ v) (Section2.Pointed.mk ϖ ∘ x)) ↔ _
          rw [hrv, hz]
          exact (vf_eq_iff_rv_sub_zero hK hta hua).symm
    | rel r ts =>
      cases hS with
      | rel r ts hts =>
        cases r with
        | inr r => exact Empty.elim r
        | inl R =>
          cases R with
          | memVF =>
            refine ⟨⊤, isRVFormula_top, ?_⟩
            intro K _ hK ϖ v x hv hx
            have hsort : ∀ i : α ⊕ Fin n, sortEval SortTag.rv (Sum.elim v x i) :=
              fun i => Sum.rec hv hx i
            have h0 : RVTermSupport.termSort (fun _ : α ⊕ Fin n => SortTag.rv) (ts 0) =
                some .vf := by
              simpa only [elim_const_rv, ExpandedLogic.relationSort, Rel.argSort] using hts 0
            have hvf : iVF (@Term.realize _ K (emptyExpandedStructure K) _ (Sum.elim v x) (ts 0)) :=
              termSort_realize_sort hK _ (Sum.elim v x) hsort (ts 0) h0
            have hmem : @BoundedFormula.Realize _ K (emptyExpandedStructure K) _ _
                (BoundedFormula.rel (.inl Rel.memVF) ts) v x := by
              change Structure.RelMap (L := LRV) Rel.memVF _
              have he : (fun i : Fin 1 =>
                  @Term.realize _ K (emptyExpandedStructure K) _ (Sum.elim v x) (ts i)) =
                  ![@Term.realize _ K (emptyExpandedStructure K) _ (Sum.elim v x) (ts 0)] := by
                funext i; fin_cases i; rfl
              rw [he]
              exact hvf
            exact iff_of_true (by simp) hmem
          | memRV =>
            refine ⟨rvEx (termGraph (ts 0) ⊓
              BoundedFormula.rel (.inl Rel.memRV) ![Term.var (.inr (Fin.last n))]),
              isRVFormula_rvEx (isRVFormula_inf (isRVFormula_termGraph (ts 0))
                (.rel .memRV trivial _ (fun i => by fin_cases i; exact .var _))), ?_⟩
            intro K _ hK ϖ v x hv hx
            let _ : (Expanded EmptyLang).Structure K := emptyExpandedStructure K
            have hsort : ∀ i : α ⊕ Fin n, sortEval SortTag.rv (Sum.elim v x i) :=
              fun i => Sum.rec hv hx i
            have h0 : RVTermSupport.termSort (fun _ : α ⊕ Fin n => SortTag.rv) (ts 0) =
                some .rv := by
              simpa only [elim_const_rv, ExpandedLogic.relationSort, Rel.argSort] using hts 0
            have ha₀ := termSort_realize_sort hK _ (Sum.elim v x) hsort (ts 0) h0
            simp only [realize_rvEx, BoundedFormula.realize_inf]
            have hrel (z : K) :
                (BoundedFormula.rel (L := LRVpt) (.inl Rel.memRV)
                  ![Term.var (.inr (Fin.last n))]).Realize (M := Section2.Pointed K ϖ)
                  (Section2.Pointed.mk ϖ ∘ v)
                  (Fin.snoc (Section2.Pointed.mk ϖ ∘ x) (Section2.Pointed.mk ϖ z)) ↔
                iRV z := by
              change Structure.RelMap (L := LRV) Rel.memRV _ ↔ iRV z
              have he : (fun i : Fin 1 =>
                  (![Term.var (.inr (Fin.last n))] i : LRVpt.Term (α ⊕ Fin (n + 1))).realize
                    (M := Section2.Pointed K ϖ)
                    (Sum.elim (Section2.Pointed.mk ϖ ∘ v)
                      (Fin.snoc (Section2.Pointed.mk ϖ ∘ x) (Section2.Pointed.mk ϖ z)))) =
                  ![z] := by
                funext i; fin_cases i; simp [Fin.snoc_last]; rfl
              rw [he]; rfl
            have hrhs : @BoundedFormula.Realize _ K (emptyExpandedStructure K) _ _
                (BoundedFormula.rel (.inl Rel.memRV) ts) v x ↔
                iRV (@Term.realize _ K (emptyExpandedStructure K) _ (Sum.elim v x) (ts 0)) := by
              change Structure.RelMap (L := LRV) Rel.memRV _ ↔ _
              have he : (fun i : Fin 1 =>
                  @Term.realize _ K (emptyExpandedStructure K) _ (Sum.elim v x) (ts i)) =
                  ![@Term.realize _ K (emptyExpandedStructure K) _ (Sum.elim v x) (ts 0)] := by
                funext i; fin_cases i; rfl
              rw [he]; rfl
            refine Iff.trans ?_ hrhs.symm
            constructor
            · rintro ⟨z, hz, hg, hrz⟩
              have ez := (realize_termGraph hK (ts 0) h0 v hv x hx z hz).mp hg
              rw [← ez]
              exact (hrel z).mp hrz
            · intro hmem
              exact ⟨_, ha₀, (realize_termGraph hK (ts 0) h0 v hv x hx _ ha₀).mpr rfl,
                (hrel _).mpr hmem⟩
          | memUnits =>
            refine ⟨rvEx (termGraph (ts 0) ⊓
              BoundedFormula.rel (.inl Rel.memUnits) ![Term.var (.inr (Fin.last n))]),
              isRVFormula_rvEx (isRVFormula_inf (isRVFormula_termGraph (ts 0))
                (.rel .memUnits trivial _ (fun i => by fin_cases i; exact .var _))), ?_⟩
            intro K _ hK ϖ v x hv hx
            let _ : (Expanded EmptyLang).Structure K := emptyExpandedStructure K
            have hsort : ∀ i : α ⊕ Fin n, sortEval SortTag.rv (Sum.elim v x i) :=
              fun i => Sum.rec hv hx i
            have h0 : RVTermSupport.termSort (fun _ : α ⊕ Fin n => SortTag.rv) (ts 0) =
                some .rv := by
              simpa only [elim_const_rv, ExpandedLogic.relationSort, Rel.argSort] using hts 0
            have ha₀ := termSort_realize_sort hK _ (Sum.elim v x) hsort (ts 0) h0
            simp only [realize_rvEx, BoundedFormula.realize_inf]
            have hrel (z : K) :
                (BoundedFormula.rel (L := LRVpt) (.inl Rel.memUnits)
                  ![Term.var (.inr (Fin.last n))]).Realize (M := Section2.Pointed K ϖ)
                  (Section2.Pointed.mk ϖ ∘ v)
                  (Fin.snoc (Section2.Pointed.mk ϖ ∘ x) (Section2.Pointed.mk ϖ z)) ↔
                iUnits z := by
              change Structure.RelMap (L := LRV) Rel.memUnits _ ↔ iUnits z
              have he : (fun i : Fin 1 =>
                  (![Term.var (.inr (Fin.last n))] i : LRVpt.Term (α ⊕ Fin (n + 1))).realize
                    (M := Section2.Pointed K ϖ)
                    (Sum.elim (Section2.Pointed.mk ϖ ∘ v)
                      (Fin.snoc (Section2.Pointed.mk ϖ ∘ x) (Section2.Pointed.mk ϖ z)))) =
                  ![z] := by
                funext i; fin_cases i; simp [Fin.snoc_last]; rfl
              rw [he]; rfl
            have hrhs : @BoundedFormula.Realize _ K (emptyExpandedStructure K) _ _
                (BoundedFormula.rel (.inl Rel.memUnits) ts) v x ↔
                iUnits (@Term.realize _ K (emptyExpandedStructure K) _ (Sum.elim v x) (ts 0)) := by
              change Structure.RelMap (L := LRV) Rel.memUnits _ ↔ _
              have he : (fun i : Fin 1 =>
                  @Term.realize _ K (emptyExpandedStructure K) _ (Sum.elim v x) (ts i)) =
                  ![@Term.realize _ K (emptyExpandedStructure K) _ (Sum.elim v x) (ts 0)] := by
                funext i; fin_cases i; rfl
              rw [he]; rfl
            refine Iff.trans ?_ hrhs.symm
            constructor
            · rintro ⟨z, hz, hg, hrz⟩
              have ez := (realize_termGraph hK (ts 0) h0 v hv x hx z hz).mp hg
              rw [← ez]
              exact (hrel z).mp hrz
            · intro hmem
              exact ⟨_, ha₀, (realize_termGraph hK (ts 0) h0 v hv x hx _ ha₀).mpr rfl,
                (hrel _).mpr hmem⟩
          | rvLe =>
            refine ⟨evalTwo (termGraph (ts 0)) (termGraph (ts 1))
              (BoundedFormula.rel (.inl Rel.rvLe)
                ![Term.var (.inr (Fin.last n).castSucc), Term.var (.inr (Fin.last (n + 1)))]),
              isRVFormula_evalTwo (isRVFormula_termGraph (ts 0)) (isRVFormula_termGraph (ts 1))
                (.rel .rvLe trivial _ (fun i => by fin_cases i <;> exact .var _)), ?_⟩
            intro K _ hK ϖ v x hv hx
            have hsort : ∀ i : α ⊕ Fin n, sortEval SortTag.rv (Sum.elim v x i) :=
              fun i => Sum.rec hv hx i
            have h0 : RVTermSupport.termSort (fun _ : α ⊕ Fin n => SortTag.rv) (ts 0) =
                some .rv := by
              simpa only [elim_const_rv, ExpandedLogic.relationSort, Rel.argSort] using hts 0
            have h1 : RVTermSupport.termSort (fun _ : α ⊕ Fin n => SortTag.rv) (ts 1) =
                some .rv := by
              simpa only [elim_const_rv, ExpandedLogic.relationSort, Rel.argSort] using hts 1
            have ha₀ := termSort_realize_sort hK _ (Sum.elim v x) hsort (ts 0) h0
            have ha₁ := termSort_realize_sort hK _ (Sum.elim v x) hsort (ts 1) h1
            rw [realize_evalTwo (Section2.Pointed.mk ϖ ∘ v) (Section2.Pointed.mk ϖ ∘ x) ha₀ ha₁
              (fun z hz => realize_termGraph hK (ts 0) h0 v hv x hx z hz)
              (fun z hz => realize_termGraph hK (ts 1) h1 v hv x hx z hz)]
            change Structure.RelMap (L := LRV) Rel.rvLe _ ↔
              Structure.RelMap (L := LRV) Rel.rvLe _
            have hargs : (fun i : Fin 2 =>
                (![Term.var (.inr (Fin.last n).castSucc),
                   Term.var (.inr (Fin.last (n + 1)))] i : LRVpt.Term (α ⊕ Fin (n + 2))).realize
                  (M := Section2.Pointed K ϖ)
                  (Sum.elim (Section2.Pointed.mk ϖ ∘ v)
                    (Fin.snoc
                      (Fin.snoc (Section2.Pointed.mk ϖ ∘ x)
                        (Section2.Pointed.mk ϖ (@Term.realize _ K (emptyExpandedStructure K) _
                          (Sum.elim v x) (ts 0))))
                      (Section2.Pointed.mk ϖ (@Term.realize _ K (emptyExpandedStructure K) _
                        (Sum.elim v x) (ts 1)))))) =
                fun i : Fin 2 =>
                  @Term.realize _ K (emptyExpandedStructure K) _ (Sum.elim v x) (ts i) := by
              funext i; fin_cases i <;> simp [Fin.snoc_last, Fin.snoc_castSucc] <;> rfl
            rw [hargs]
            rfl
  | imp _ _ ih₁ ih₂ =>
    cases hS with
    | imp h₁ h₂ =>
      obtain ⟨ψ₁, hR₁, hE₁⟩ := ih₁ h₁
      obtain ⟨ψ₂, hR₂, hE₂⟩ := ih₂ h₂
      refine ⟨ψ₁.imp ψ₂, .imp hR₁ hR₂, ?_⟩
      intro K _ hK ϖ v x hv hx
      exact imp_congr (hE₁ K hK ϖ v x hv hx) (hE₂ K hK ϖ v x hv hx)
  | @all_rv m φ _ ih =>
    generalize heq : ExpandedLogic.allSorted .rv φ = θ at hS
    cases hS with
    | falsum | equal | rel | imp => cases heq
    | @all _ _ s χ hχ =>
      have hφχ : φ = χ := by
        unfold ExpandedLogic.allSorted at heq
        injection heq with _ hb
        exact (BoundedFormula.imp.inj hb).2
      subst χ
      have hs : s = .rv := by
        cases s with
        | rv => rfl
        | vf =>
          unfold ExpandedLogic.allSorted ExpandedLogic.guardAtom ExpandedLogic.sortRelation at heq
          cases heq
      subst s
      rw [snoc_const_rv] at hχ
      obtain ⟨ψ, hRψ, hEψ⟩ := ih hχ
      refine ⟨rvAll ψ, isRVFormula_rvAll hRψ, ?_⟩
      intro K _ hK ϖ v x hv hx
      let _ : (Expanded EmptyLang).Structure K := emptyExpandedStructure K
      rw [realize_rvAll, ExpandedLogic.allSorted_realize (M := K)]
      refine forall_congr' fun y => imp_congr_right fun hy => ?_
      have hsnoc : Fin.snoc (Section2.Pointed.mk ϖ ∘ x) (Section2.Pointed.mk ϖ y) =
          Section2.Pointed.mk ϖ ∘ Fin.snoc x y := by
        funext i; cases i using Fin.lastCases <;> simp
      rw [hsnoc]
      exact hEψ K hK ϖ v (Fin.snoc x y) hv (fun i => by
        cases i using Fin.lastCases with
        | last => simpa using hy
        | cast j => simpa using hx j)

private theorem trRVFormula {α : Type}
    (φ : (Expanded EmptyLang).Formula α)
    (hQ : ExpandedLogic.IsVFQF φ)
    (hS : ExpandedLogic.WellSorted (fun _ : α => SortTag.rv) (n := 0) Fin.elim0 φ) :
    ∃ ψ : LRVpt.Formula α, IsRVFormula ψ ∧
      ∀ (K : Type) [LRV.Structure K] (_hK : K ⊨ HenselianTheory.valuedField) (ϖ : K)
        (v : α → K), (∀ a, iRV (v a)) →
        (Holds ϖ ψ v ↔ @Formula.Realize _ K (emptyExpandedStructure K) _ φ v) := by
  have h0 : (Fin.elim0 : Fin 0 → SortTag) = fun _ => SortTag.rv := Subsingleton.elim _ _
  rw [h0] at hS
  obtain ⟨ψ, hR, hE⟩ := trRVFormula_bounded φ hQ hS
  refine ⟨ψ, hR, fun K _ hK ϖ v hv => ?_⟩
  have hdefault : (Section2.Pointed.mk ϖ ∘ (default : Fin 0 → K)) = default := Subsingleton.elim _ _
  have he := hE K hK ϖ v default hv (fun i => i.elim0)
  rw [hdefault] at he
  exact he

/-! ## Polynomial terms: `MvPolynomial` and `LRVpt.Term` translations -/

private def toMvPoly {A : Type} : (Expanded EmptyLang).Term A → MvPolynomial A ℤ
  | .var a => MvPolynomial.X a
  | .func (.inl .vfZero) _ => 0
  | .func (.inl .vfOne) _ => 1
  | .func (.inl .vfAdd) ts => toMvPoly (ts 0) + toMvPoly (ts 1)
  | .func (.inl .vfNeg) ts => -toMvPoly (ts 0)
  | .func (.inl .vfMul) ts => toMvPoly (ts 0) * toMvPoly (ts 1)
  | .func _ _ => 0

private def toLRVptTerm {m : ℕ} :
    (Expanded EmptyLang).Term (Option (Fin m)) → LRVpt.Term (Fin m)
  | .var none => tPt
  | .var (some j) => Term.var j
  | .func (.inl .vfZero) _ => Term.func (.inl .vfZero) Fin.elim0
  | .func (.inl .vfOne) _ => Term.func (.inl .vfOne) Fin.elim0
  | .func (.inl .vfAdd) ts => Term.func (.inl .vfAdd) ![toLRVptTerm (ts 0), toLRVptTerm (ts 1)]
  | .func (.inl .vfNeg) ts => Term.func (.inl .vfNeg) ![toLRVptTerm (ts 0)]
  | .func (.inl .vfMul) ts => Term.func (.inl .vfMul) ![toLRVptTerm (ts 0), toLRVptTerm (ts 1)]
  | .func _ _ => Term.func (.inl .vfZero) Fin.elim0

private theorem realize_toLRVptTerm_abstract {K : Type} [LRV.Structure K] {m : ℕ}
    (ϖ : K) (bx : Fin m → K) {t : (Expanded EmptyLang).Term (Option (Fin m))}
    (ht : IsVFPolyTerm t) :
    (toLRVptTerm t).realize (M := Section2.Pointed K ϖ) (Section2.Pointed.mk ϖ ∘ bx) =
      Section2.Pointed.mk ϖ
        (@Term.realize _ K (emptyExpandedStructure K) _ (fun o => o.elim ϖ bx) t) := by
  induction ht with
  | var o =>
    cases o with
    | none => rfl
    | some j => rfl
  | func f hf ts _ ih =>
    cases f with
    | vfZero =>
      change Structure.funMap (L := LRV) Fn.vfZero _ = Structure.funMap (L := LRV) Fn.vfZero _
      exact congrArg _ (Subsingleton.elim _ _)
    | vfOne =>
      change Structure.funMap (L := LRV) Fn.vfOne _ = Structure.funMap (L := LRV) Fn.vfOne _
      exact congrArg _ (Subsingleton.elim _ _)
    | vfAdd =>
      change Structure.funMap (L := LRV) Fn.vfAdd _ = Structure.funMap (L := LRV) Fn.vfAdd _
      congr 1; funext i; fin_cases i
      · exact ih 0
      · exact ih 1
    | vfNeg =>
      change Structure.funMap (L := LRV) Fn.vfNeg _ = Structure.funMap (L := LRV) Fn.vfNeg _
      congr 1; funext i; fin_cases i
      exact ih 0
    | vfMul =>
      change Structure.funMap (L := LRV) Fn.vfMul _ = Structure.funMap (L := LRV) Fn.vfMul _
      congr 1; funext i; fin_cases i
      · exact ih 0
      · exact ih 1
    | rvOne | rvZero | rvMul | rvInv | kAdd | kNeg | rvMap => exact False.elim hf

private theorem realize_rv_toLRVptTerm_abstract {K : Type} [LRV.Structure K] {m : ℕ}
    (ϖ : K) (bx : Fin m → K) {t : (Expanded EmptyLang).Term (Option (Fin m))}
    (ht : IsVFPolyTerm t) :
    (PtTerm.rv (toLRVptTerm t)).realize (M := Section2.Pointed K ϖ) (Section2.Pointed.mk ϖ ∘ bx) =
      Section2.Pointed.mk ϖ (@Term.realize _ K (emptyExpandedStructure K) _
        (fun o => o.elim ϖ bx) (rvTermE t)) := by
  change Structure.funMap (L := LRV) Fn.rvMap _ = Structure.funMap (L := LRV) Fn.rvMap _
  congr 1; funext i; fin_cases i
  exact realize_toLRVptTerm_abstract ϖ bx ht

private theorem realize_toLRVptTerm_concrete {F Γ : Type} [Field F]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) {m : ℕ}
    (ϖ : F) (bx : Fin m → F) {t : (Expanded EmptyLang).Term (Option (Fin m))}
    (ht : IsVFPolyTerm t) :
    (toLRVptTerm t).realize (M := Section2.Pointed (VFRV v) (Sum.inl ϖ))
        (Section2.Pointed.mk (Sum.inl ϖ) ∘ fun j => (Sum.inl (bx j) : VFRV v)) =
      Section2.Pointed.mk (Sum.inl ϖ) (Sum.inl (polyEval ϖ bx (toMvPoly t))) := by
  let polyHom : MvPolynomial (Option (Fin m)) ℤ →+* F :=
    (MvPolynomial.eval (fun o => o.elim ϖ bx)).comp (MvPolynomial.map (Int.castRingHom F))
  change _ = Section2.Pointed.mk (Sum.inl ϖ) (Sum.inl (polyHom (toMvPoly t)))
  induction ht with
  | var o =>
    cases o with
    | none =>
      simp only [toLRVptTerm, toMvPoly, polyHom, RingHom.comp_apply, MvPolynomial.map_X,
        MvPolynomial.eval_X, Option.elim_none]
      rfl
    | some j =>
      simp only [toLRVptTerm, toMvPoly, polyHom, RingHom.comp_apply, MvPolynomial.map_X,
        MvPolynomial.eval_X, Option.elim_some, Term.realize_var, Function.comp_apply]
  | func f hf ts _ ih =>
    cases f with
    | vfZero =>
      simp only [toLRVptTerm, toMvPoly, map_zero]
      exact ACVFQE.Models.ConcreteValued.function_of_sorted v .vfZero
        (fun i => (Fin.elim0 i : LRVpt.Term (Fin m)).realize
          (M := Section2.Pointed (VFRV v) (Sum.inl ϖ))
          (Section2.Pointed.mk (Sum.inl ϖ) ∘ fun j => (Sum.inl (bx j) : VFRV v)))
        (fun i => i.elim0)
    | vfOne =>
      simp only [toLRVptTerm, toMvPoly, map_one]
      exact ACVFQE.Models.ConcreteValued.function_of_sorted v .vfOne
        (fun i => (Fin.elim0 i : LRVpt.Term (Fin m)).realize
          (M := Section2.Pointed (VFRV v) (Sum.inl ϖ))
          (Section2.Pointed.mk (Sum.inl ϖ) ∘ fun j => (Sum.inl (bx j) : VFRV v)))
        (fun i => i.elim0)
    | vfAdd =>
      simp only [toLRVptTerm, toMvPoly, map_add]
      have h := Term.realize_functions_apply₂ (L := LRVpt)
        (M := Section2.Pointed (VFRV v) (Sum.inl ϖ))
        (f := Sum.inl Fn.vfAdd) (t₁ := toLRVptTerm (ts 0)) (t₂ := toLRVptTerm (ts 1))
        (v := Section2.Pointed.mk (Sum.inl ϖ) ∘ fun j => (Sum.inl (bx j) : VFRV v))
      refine h.trans ?_
      rw [ih 0, ih 1]
      exact ACVFQE.Models.ConcreteValued.vfAdd_eq v _ _
    | vfNeg =>
      simp only [toLRVptTerm, toMvPoly, map_neg]
      have h := Term.realize_functions_apply₁ (L := LRVpt)
        (M := Section2.Pointed (VFRV v) (Sum.inl ϖ))
        (f := Sum.inl Fn.vfNeg) (t := toLRVptTerm (ts 0))
        (v := Section2.Pointed.mk (Sum.inl ϖ) ∘ fun j => (Sum.inl (bx j) : VFRV v))
      refine h.trans ?_
      rw [ih 0]
      exact ACVFQE.Models.ConcreteValued.vfNeg_eq v _
    | vfMul =>
      simp only [toLRVptTerm, toMvPoly, map_mul]
      have h := Term.realize_functions_apply₂ (L := LRVpt)
        (M := Section2.Pointed (VFRV v) (Sum.inl ϖ))
        (f := Sum.inl Fn.vfMul) (t₁ := toLRVptTerm (ts 0)) (t₂ := toLRVptTerm (ts 1))
        (v := Section2.Pointed.mk (Sum.inl ϖ) ∘ fun j => (Sum.inl (bx j) : VFRV v))
      refine h.trans ?_
      rw [ih 0, ih 1]
      exact ACVFQE.Models.ConcreteValued.vfMul_eq v _ _
    | rvOne | rvZero | rvMul | rvInv | kAdd | kNeg | rvMap => exact False.elim hf

private theorem realize_rv_toLRVptTerm_concrete {F Γ : Type} [Field F]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) {m : ℕ}
    (ϖ : F) (bx : Fin m → F) {t : (Expanded EmptyLang).Term (Option (Fin m))}
    (ht : IsVFPolyTerm t) :
    (PtTerm.rv (toLRVptTerm t)).realize (M := Section2.Pointed (VFRV v) (Sum.inl ϖ))
        (Section2.Pointed.mk (Sum.inl ϖ) ∘ fun j => (Sum.inl (bx j) : VFRV v)) =
      Section2.Pointed.mk (Sum.inl ϖ) (Sum.inr (RVCalc.rv v (polyEval ϖ bx (toMvPoly t)))) := by
  have h := Term.realize_functions_apply₁ (L := LRVpt)
    (M := Section2.Pointed (VFRV v) (Sum.inl ϖ))
    (f := Sum.inl Fn.rvMap) (t := toLRVptTerm t)
    (v := Section2.Pointed.mk (Sum.inl ϖ) ∘ fun j => (Sum.inl (bx j) : VFRV v))
  refine h.trans ?_
  rw [realize_toLRVptTerm_concrete v ϖ bx ht]
  exact ACVFQE.Models.ConcreteValued.rvMap_eq v _

/-! ## Auxiliary helpers for `α` and countability of `RV_∞(L)` -/

private theorem isQF_formula_iInf {α β : Type} [Finite β] (f : β → LRVpt.Formula α)
    (hf : ∀ i, (f i).IsQF) : (Formula.iInf f).IsQF := by
  have foldQF (l : List β) : ((l.map f).foldr (· ⊓ ·) ⊤).IsQF := by
    induction l with
    | nil => exact BoundedFormula.IsQF.top
    | cons i l ih => exact (hf i).inf ih
  unfold Formula.iInf BoundedFormula.iInf
  exact foldQF _

private theorem countableRV (L : PointedLocalField) : Countable L.RV := by
  let f (u : RVLUnit L.carrier) := rvL L.carrier ⁻¹' {some u}
  have hdisj : Pairwise fun u w => Disjoint (f u) (f w) := by
    intro u w hne
    refine Set.disjoint_left.2 fun x hx hy => hne (Option.some.inj ?_)
    exact (show rvL L.carrier x = some u from hx).symm.trans hy
  have hc := Measure.countable_meas_pos_of_disjoint_iUnion (μ := haar L.carrier)
    (fun u => measurableSet_rvL_fibre L.carrier (some u)) hdisj
  have hq : (Section2.q L.carrier : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_one.trans (one_lt_q L.carrier)).ne'
  have hpos (u : RVLUnit L.carrier) : 0 < haar L.carrier (f u) := by
    change 0 < haar L.carrier (rvL L.carrier ⁻¹' {some u})
    rw [haar_rvL_fibre]
    exact ENNReal.zpow_pos hq (ENNReal.natCast_ne_top _) _
  let _ : Countable (RVLUnit L.carrier) :=
    Set.countable_univ_iff.mp ((Set.eq_univ_of_forall hpos) ▸ hc)
  exact inferInstanceAs (Countable (Option (RVLUnit L.carrier)))

private def sortGuard (p q k : ℕ) : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin 0)) :=
  (Formula.iInf fun i : Fin p => PtTerm.isVF (Term.var (Sum.inl (Sum.inl i)))) ⊓
  (Formula.iInf fun j : Fin q =>
    Relations.formula₁ (Sum.inl Rel.memRV) (Term.var (Sum.inl (Sum.inr j)))) ⊓
  (Formula.iInf fun l : Fin k => PtTerm.isVF (Term.var (Sum.inr (Sum.inl l))))

private theorem holds_sortGuard {K : Type} [LRV.Structure K] {p q k : ℕ}
    (ϖ : K) (s : (Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin 0) → K) :
    Holds ϖ (sortGuard p q k) s ↔
      ((∀ i, iVF (s (Sum.inl (Sum.inl i)))) ∧ (∀ j, iRV (s (Sum.inl (Sum.inr j))))) ∧
        ∀ l, iVF (s (Sum.inr (Sum.inl l))) := by
  change (sortGuard p q k).Realize (Section2.Pointed.mk ϖ ∘ s) ↔ _
  simp only [sortGuard, Formula.realize_inf, Formula.realize_iInf, PtTerm.isVF]
  refine and_congr (and_congr (forall_congr' fun i => ?_) (forall_congr' fun j => ?_))
    (forall_congr' fun l => ?_)
  · exact Formula.realize_rel₁ (L := LRVpt) (M := Section2.Pointed K ϖ)
      (R := Sum.inl Rel.memVF) (t := Term.var (Sum.inl (Sum.inl i)))
  · exact Formula.realize_rel₁ (L := LRVpt) (M := Section2.Pointed K ϖ)
      (R := Sum.inl Rel.memRV) (t := Term.var (Sum.inl (Sum.inr j)))
  · exact Formula.realize_rel₁ (L := LRVpt) (M := Section2.Pointed K ϖ)
      (R := Sum.inl Rel.memVF) (t := Term.var (Sum.inr (Sum.inl l)))

/-! ## Theorem 3.6 (1) from `NormalFormVFQF` -/

theorem thm36_1_of_normalForm (h : NormalFormVFQF) : Thm36_1 := by
  intro p q k B _hB χX
  -- Step 1: Move `ϖ` to a free variable of sort `VF` and lift into `Expanded Language.empty`.
  let A := Option (Fin (p + k))
  let R := Fin q
  let V := (Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin 0)
  let rearr : Unit ⊕ V → A ⊕ R :=
    Sum.elim
      (fun _ => Sum.inl none)
      (Sum.elim
        (Sum.elim (fun i => Sum.inl (some (Fin.castAdd k i))) (fun j => Sum.inr j))
        (Sum.elim (fun l => Sum.inl (some (Fin.natAdd p l))) Fin.elim0))
  let φ₀ : (Expanded EmptyLang).Formula (A ⊕ R) :=
    (LHom.sumInl : LRV →ᴸ Expanded EmptyLang).onFormula
      (Formula.relabel rearr (BoundedFormula.constantsVarsEquiv χX))
  let sAR : A ⊕ R → SortTag := Sum.elim (fun _ => SortTag.vf) (fun _ => SortTag.rv)
  have hEnv := UniformNormalizedElimination.nativeEnvelopes EmptyLang
  obtain ⟨φ₁, hVFQF₁, hWS₁, hEquiv₁⟩ :=
    HenselianRelationalSorting.eliminate
      EnvelopeUniformity.earlierPreparation hEnv
      (HenselianElimination.rvLiteralNormalForm_of_nativeEnvelopes hEnv)
      sAR (n := 0) Fin.elim0 φ₀
  -- Step 2: Apply `NormalFormVFQF` and translate `P_term` and `ψ_E` back to `LRVpt`.
  obtain ⟨r, P_term, ψ_E, hP_poly, hVFQF_ψ, hWS_ψ, hEquiv_ψ⟩ :=
    h EmptyLang φ₁ hVFQF₁ hWS₁
  obtain ⟨ψ, hψ_rv, hψ_real⟩ := trRVFormula ψ_E hVFQF_ψ hWS_ψ
  let P : Fin r → MvPolynomial (Option (Fin (p + k))) ℤ := fun i => toMvPoly (P_term i)
  -- Build the substitution formula `ψ(c, rv(P_i(ϖ, b, x)))` in the free variables `V`.
  let embedV : Fin (p + k) → V :=
    Fin.addCases (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inl)
  let ψ_sub : LRVpt.Formula V :=
    ψ.subst (Sum.elim
      (fun j : Fin q => Term.var (Sum.inl (Sum.inr j)))
      (fun i : Fin r => PtTerm.rv ((toLRVptTerm (P_term i)).relabel embedV)))
  -- Step 3: Form the `HEN0`-sentence and transfer to large `p_L`.
  let equivForm : LRVpt.Formula V := sortGuard p q k ⟹ (χX ⇔ ψ_sub)
  let σ : LRVpt.Sentence := (Formula.relabel (Sum.inr : V → Empty ⊕ V) equivForm).iAlls V
  have hσ_HEN0 : ∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ HEN0 → Models ϖ σ := by
    intro K _ ϖ hM
    obtain ⟨hcan, hpt⟩ := (modelsTheory_HEN0_iff ϖ).mp hM
    have hvf : K ⊨ HenselianTheory.valuedField := models_valuedField_of_canonicalHen00 hcan
    have hϖ : iVF ϖ := iVF_of_models_pointAxiom hpt
    have hexp : @Theory.Model _ K (emptyExpandedStructure K) (HenselianTheory.expanded EmptyLang) :=
      models_expanded_empty hcan
    let _ : EmptyLang.Structure K := Language.emptyStructure
    change (((Formula.relabel (Sum.inr : V → Empty ⊕ V) equivForm).iAlls V).Realize
      (M := Section2.Pointed K ϖ) default)
    rw [Formula.realize_iAlls]
    intro s
    have hre : (Formula.relabel (Sum.inr : V → Empty ⊕ V) equivForm).Realize
        (M := Section2.Pointed K ϖ) (Sum.elim default s) ↔ Holds ϖ equivForm s := by
      rw [Formula.realize_relabel]
      rfl
    rw [hre]
    change Formula.Realize (M := Section2.Pointed K ϖ) (sortGuard p q k ⟹ (χX ⇔ ψ_sub))
      (Section2.Pointed.mk ϖ ∘ s)
    rw [Formula.realize_imp, Formula.realize_iff]
    intro hguard
    obtain ⟨⟨hb, hc⟩, hx⟩ := (holds_sortGuard ϖ s).mp hguard
    let b : Fin p → K := fun i => s (Sum.inl (Sum.inl i))
    let c : Fin q → K := fun j => s (Sum.inl (Sum.inr j))
    let x : Fin k → K := fun l => s (Sum.inr (Sum.inl l))
    let a : A → K := fun o => o.elim ϖ (Fin.append b x)
    have ha_sort : ∀ o : A, ExpandedLogic.tagEval (E := EmptyLang) .vf (a o) := by
      intro o
      cases o with
      | none => exact hϖ
      | some j =>
        refine Fin.addCases (fun i => ?_) (fun l => ?_) j
        · simp only [a, Option.elim_some, Fin.append_left]
          exact hb i
        · simp only [a, Option.elim_some, Fin.append_right]
          exact hx l
    have hc_sort : ∀ j : R, ExpandedLogic.tagEval (E := EmptyLang) .rv (c j) := hc
    have hsAR_sort : ∀ z : A ⊕ R, ExpandedLogic.tagEval (E := EmptyLang) (sAR z)
        (Sum.elim a c z) := fun z => Sum.rec ha_sort hc_sort z
    have hcomp : Sum.elim a c ∘ rearr = Sum.elim (fun _ : Unit => ϖ) s := by
      funext z
      rcases z with ⟨⟩ | ((i | j) | (l | e))
      · rfl
      · simp only [rearr, a, Function.comp_apply, Sum.elim_inl, Sum.elim_inr, Option.elim_some,
          Fin.append_left]
        rfl
      · rfl
      · simp only [rearr, a, Function.comp_apply, Sum.elim_inl, Sum.elim_inr, Option.elim_some,
          Fin.append_right]
        rfl
      · exact e.elim0
    have hstep0 : Holds ϖ χX s ↔ φ₀.Realize (M := K) (Sum.elim a c) := by
      have h1 : Holds ϖ χX s ↔
          (BoundedFormula.constantsVarsEquiv χX).Realize (M := K)
            (Sum.elim (fun _ : Unit => ϖ) s) default := by
        exact (BoundedFormula.realize_constantsVarsEquiv (M := Section2.Pointed K ϖ) (φ := χX)).symm
      have h2 : φ₀.Realize (M := K) (Sum.elim a c) ↔
          (Formula.relabel rearr (BoundedFormula.constantsVarsEquiv χX)).Realize (M := K)
            (Sum.elim a c) :=
        (LHom.sumInl : LRV →ᴸ Expanded EmptyLang).realize_onFormula _
      rw [h1, h2, Formula.realize_relabel, hcomp]
      rfl
    have hstep1 : φ₀.Realize (M := K) (Sum.elim a c) ↔
        Formula.Realize (M := K) φ₁ (Sum.elim a c) :=
      hEquiv₁ K hexp (Sum.elim a c) default hsAR_sort (fun i => i.elim0)
    have hstep2 : Formula.Realize (M := K) φ₁ (Sum.elim a c) ↔
        ψ_E.Realize (M := K) (Sum.elim c (fun i => (rvTermE (P_term i)).realize (M := K) a)) :=
      hEquiv_ψ K hexp a c ha_sort hc_sort
    have hrv_sort : ∀ z : Fin q ⊕ Fin r,
        iRV (Sum.elim c (fun i => (rvTermE (P_term i)).realize (M := K) a) z) := by
      intro z
      cases z with
      | inl j => exact hc j
      | inr i =>
        have hP_sort_aux : ∀ {t : (Expanded EmptyLang).Term A}, IsVFPolyTerm t →
            RVTermSupport.termSort (fun _ : A => SortTag.vf) t = some .vf := by
          intro t ht
          induction ht with
          | var _ => rfl
          | func f hf ts _ ih =>
            cases f with
            | vfZero => exact (RVTermSupport.termSort_func _ _ _).mpr ⟨fun j => j.elim0, rfl⟩
            | vfOne => exact (RVTermSupport.termSort_func _ _ _).mpr ⟨fun j => j.elim0, rfl⟩
            | vfAdd | vfNeg | vfMul => exact (RVTermSupport.termSort_func _ _ _).mpr ⟨ih, rfl⟩
            | rvOne | rvZero | rvMul | rvInv | kAdd | kNeg | rvMap => exact False.elim hf
        have hrvTerm_sort : RVTermSupport.termSort (fun _ : A => SortTag.vf) (rvTermE (P_term i)) =
            some .rv :=
          (RVTermSupport.termSort_func _ (.inl Fn.rvMap) ![P_term i]).mpr
            ⟨fun j => by fin_cases j; exact hP_sort_aux (hP_poly i), rfl⟩
        exact termSort_realize_sort hvf (fun _ => .vf) a ha_sort (rvTermE (P_term i)) hrvTerm_sort
    have hstep3 :
        Holds ϖ ψ (Sum.elim c (fun i => (rvTermE (P_term i)).realize (M := K) a)) ↔
          ψ_E.Realize (M := K) (Sum.elim c (fun i => (rvTermE (P_term i)).realize (M := K) a)) :=
      hψ_real K hvf ϖ _ hrv_sort
    have hstep4 : Holds ϖ ψ_sub s ↔
        Holds ϖ ψ (Sum.elim c (fun i => (rvTermE (P_term i)).realize (M := K) a)) := by
      change (ψ.subst _).Realize (M := Section2.Pointed K ϖ) (Section2.Pointed.mk ϖ ∘ s) default ↔ _
      rw [BoundedFormula.realize_subst]
      refine (congrArg (Holds ϖ ψ) ?_).to_iff
      funext z
      cases z with
      | inl j => rfl
      | inr i =>
        have hembed : (Section2.Pointed.mk ϖ ∘ s) ∘ embedV =
            Section2.Pointed.mk ϖ ∘ Fin.append b x := by
          funext idx
          refine Fin.addCases (fun j => ?_) (fun l => ?_) idx
          · simp only [embedV, Function.comp_apply, Fin.addCases_left, Fin.append_left]
            rfl
          · simp only [embedV, Function.comp_apply, Fin.addCases_right, Fin.append_right]
            rfl
        have hrel : (PtTerm.rv ((toLRVptTerm (P_term i)).relabel embedV)).realize
            (M := Section2.Pointed K ϖ) (Section2.Pointed.mk ϖ ∘ s) =
            (PtTerm.rv (toLRVptTerm (P_term i))).realize (M := Section2.Pointed K ϖ)
              (Section2.Pointed.mk ϖ ∘ Fin.append b x) := by
          change Structure.funMap (L := LRV) Fn.rvMap _ = Structure.funMap (L := LRV) Fn.rvMap _
          congr 1; funext idx; fin_cases idx
          exact Term.realize_relabel.trans (by rw [hembed]; rfl)
        exact hrel.trans (realize_rv_toLRVptTerm_abstract ϖ (Fin.append b x) (hP_poly i))
    exact hstep0.trans (hstep1.trans (hstep2.trans (hstep3.symm.trans hstep4.symm)))
  obtain ⟨N, hN⟩ := Section4.eventually_models_of_HEN0 hσ_HEN0
  -- Step 4: Build `α`, prove its semantics, measurability, union, and pairwise disjointness.
  let embedα : Fin (p + k) → (Fin p ⊕ Fin r) ⊕ (Fin k ⊕ Fin 0) :=
    Fin.addCases (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inl)
  let α : LRVpt.Formula ((Fin p ⊕ Fin r) ⊕ (Fin k ⊕ Fin 0)) :=
    Formula.iInf fun i : Fin r =>
      Term.equal (PtTerm.rv ((toLRVptTerm (P_term i)).relabel embedα))
        (Term.var (Sum.inl (Sum.inr i)))
  have hα_qf : α.IsQF :=
    isQF_formula_iInf _ (fun _ => (BoundedFormula.IsAtomic.equal _ _).isQF)
  have hα_spec_all : ∀ {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ]
      (v : Valuation F Γ) (ϖ : F) (b : Fin p → F) (s : Fin r → RVCalc.RV v) (x : Fin k → F),
      Holds (Sum.inl ϖ : VFRV v) α (Sum.elim (mixedAssign v b s) (mixedAssign v x Fin.elim0)) ↔
        ∀ i, RVCalc.rv v (polyEval ϖ (Fin.append b x) (P i)) = s i := by
    intro F Γ _ _ v ϖ b s x
    change (Formula.iInf _).Realize (M := Section2.Pointed (VFRV v) (Sum.inl ϖ))
      (Section2.Pointed.mk (Sum.inl ϖ) ∘
        Sum.elim (mixedAssign v b s) (mixedAssign v x Fin.elim0)) ↔ _
    simp only [Formula.realize_iInf, Formula.realize_equal]
    refine forall_congr' fun i => ?_
    have hembed :
        (Section2.Pointed.mk (Sum.inl ϖ) ∘
          Sum.elim (mixedAssign v b s) (mixedAssign v x Fin.elim0)) ∘ embedα =
        Section2.Pointed.mk (Sum.inl ϖ) ∘ fun j => (Sum.inl (Fin.append b x j) : VFRV v) := by
      funext idx
      refine Fin.addCases (fun j => ?_) (fun l => ?_) idx
      · simp [embedα, mixedAssign]
      · simp [embedα, mixedAssign]
    have hrel : (PtTerm.rv ((toLRVptTerm (P_term i)).relabel embedα)).realize
        (M := Section2.Pointed (VFRV v) (Sum.inl ϖ))
        (Section2.Pointed.mk (Sum.inl ϖ) ∘
          Sum.elim (mixedAssign v b s) (mixedAssign v x Fin.elim0)) =
        (PtTerm.rv (toLRVptTerm (P_term i))).realize
          (M := Section2.Pointed (VFRV v) (Sum.inl ϖ))
          (Section2.Pointed.mk (Sum.inl ϖ) ∘ fun j => (Sum.inl (Fin.append b x j) : VFRV v)) := by
      change Structure.funMap (L := LRV) Fn.rvMap _ = Structure.funMap (L := LRV) Fn.rvMap _
      congr 1; funext idx; fin_cases idx
      exact Term.realize_relabel.trans (by rw [hembed]; rfl)
    have hcon : (PtTerm.rv (toLRVptTerm (P_term i))).realize
        (M := Section2.Pointed (VFRV v) (Sum.inl ϖ))
        (Section2.Pointed.mk (Sum.inl ϖ) ∘ fun j => (Sum.inl (Fin.append b x j) : VFRV v)) =
        Section2.Pointed.mk (Sum.inl ϖ)
          (Sum.inr (RVCalc.rv v (polyEval ϖ (Fin.append b x) (P i)))) :=
      realize_rv_toLRVptTerm_concrete v ϖ (Fin.append b x) (hP_poly i)
    rw [hrel, hcon]
    change (Sum.inr (RVCalc.rv v (polyEval ϖ (Fin.append b x) (P i))) : VFRV v) =
      Sum.inr (s i) ↔ _
    exact (Sum.inr.injEq _ _).to_iff
  have hα_spec : ∀ (L : PointedLocalField) (b : Fin p → L.carrier) (s : Fin r → L.RV)
      (x : Fin k → L.carrier),
      L.HoldsAt₂ α b s x Fin.elim0 ↔
        ∀ i, rvL L.carrier (polyEval L.point (Fin.append b x) (P i)) = s i :=
    fun L b s x => hα_spec_all (vL L.carrier) L.point b s x
  refine ⟨N, r, P, ψ, α, hψ_rv, hα_qf, @hα_spec_all, hα_spec, ?_⟩
  intro L hp b c _hB
  have hequiv : ∀ x : Fin k → L.carrier, L.HoldsAt₂ χX b c x Fin.elim0 ↔
      Holds L.pt ψ (Sum.elim (L.rvAssign c)
        (L.rvAssign (fun i => rvL L.carrier (polyEval L.point (Fin.append b x) (P i))))) := by
    intro x
    let s : V → L.K := Sum.elim (L.assign b c) (L.assign x Fin.elim0)
    have hσL := hN L hp
    change (((Formula.relabel (Sum.inr : V → Empty ⊕ V) equivForm).iAlls V).Realize
      (M := Section2.Pointed L.K L.pt) default) at hσL
    have hs_inst := (Formula.realize_iAlls (M := Section2.Pointed L.K L.pt)).mp hσL
      (Section2.Pointed.mk L.pt ∘ s)
    have hre : (Formula.relabel (Sum.inr : V → Empty ⊕ V) equivForm).Realize
        (M := Section2.Pointed L.K L.pt) (Sum.elim default (Section2.Pointed.mk L.pt ∘ s)) ↔
        Holds L.pt equivForm s := by
      rw [Formula.realize_relabel]; rfl
    have hguard : Holds L.pt (sortGuard p q k) s :=
      (holds_sortGuard L.pt s).mpr
        ⟨⟨fun i => ACVFQE.Models.ConcreteValued.vf_inl (vL L.carrier) (b i),
          fun j => ACVFQE.Models.ConcreteValued.rv_inr (vL L.carrier) (c j)⟩,
         fun l => ACVFQE.Models.ConcreteValued.vf_inl (vL L.carrier) (x l)⟩
    have hiff : Holds L.pt χX s ↔ Holds L.pt ψ_sub s :=
      (Formula.realize_iff (M := Section2.Pointed L.K L.pt)).mp
        ((Formula.realize_imp (M := Section2.Pointed L.K L.pt)).mp (hre.mp hs_inst) hguard)
    refine hiff.trans ?_
    change (ψ.subst _).Realize (M := Section2.Pointed L.K L.pt)
        (Section2.Pointed.mk L.pt ∘ s) default ↔ _
    rw [BoundedFormula.realize_subst]
    refine (congrArg (Holds L.pt ψ) ?_).to_iff
    funext z
    cases z with
    | inl j => rfl
    | inr i =>
      have hembed : (Section2.Pointed.mk L.pt ∘ s) ∘ embedV =
          Section2.Pointed.mk L.pt ∘ fun j => (Sum.inl (Fin.append b x j) : L.K) := by
        funext idx
        refine Fin.addCases (fun j => ?_) (fun l => ?_) idx
        · simp [s, embedV, PointedLocalField.assign, mixedAssign]
        · simp [s, embedV, PointedLocalField.assign, mixedAssign]
      have hrel : (PtTerm.rv ((toLRVptTerm (P_term i)).relabel embedV)).realize
          (M := Section2.Pointed L.K L.pt) (Section2.Pointed.mk L.pt ∘ s) =
          (PtTerm.rv (toLRVptTerm (P_term i))).realize (M := Section2.Pointed L.K L.pt)
            (Section2.Pointed.mk L.pt ∘ fun j => (Sum.inl (Fin.append b x j) : L.K)) := by
        change Structure.funMap (L := LRV) Fn.rvMap _ = Structure.funMap (L := LRV) Fn.rvMap _
        congr 1; funext idx; fin_cases idx
        exact Term.realize_relabel.trans (by rw [hembed]; rfl)
      exact hrel.trans
        (realize_rv_toLRVptTerm_concrete (vL L.carrier) L.point (Fin.append b x) (hP_poly i))
  have hunion : {x : Fin k → L.carrier | L.HoldsAt₂ χX b c x Fin.elim0} =
      ⋃ s ∈ {s : Fin r → L.RV | Holds L.pt ψ (Sum.elim (L.rvAssign c) (L.rvAssign s))},
        {x | L.HoldsAt₂ α b s x Fin.elim0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, hequiv x, hα_spec L b _ x]
    constructor
    · intro hψx
      exact ⟨fun i => rvL L.carrier (polyEval L.point (Fin.append b x) (P i)), hψx, fun _ => rfl⟩
    · rintro ⟨s, hψs, hs⟩
      have heq : s = fun i => rvL L.carrier (polyEval L.point (Fin.append b x) (P i)) :=
        funext fun i => (hs i).symm
      rwa [← heq]
  have hmeas : MeasurableSet {x : Fin k → L.carrier | L.HoldsAt₂ χX b c x Fin.elim0} := by
    rw [hunion]
    let _ : Countable L.RV := countableRV L
    exact MeasurableSet.biUnion (Set.to_countable _)
      (fun s _ => Section4.borel L α hα_qf b s Fin.elim0)
  have hdisj : Set.PairwiseDisjoint
      {s : Fin r → L.RV | Holds L.pt ψ (Sum.elim (L.rvAssign c) (L.rvAssign s))}
      (fun s => {x : Fin k → L.carrier | L.HoldsAt₂ α b s x Fin.elim0}) := by
    intro s₁ _ s₂ _ hne
    refine Set.disjoint_left.2 fun x hx₁ hx₂ => hne ?_
    have h1 := (hα_spec L b s₁ x).mp hx₁
    have h2 := (hα_spec L b s₂ x).mp hx₂
    exact funext fun i => (h1 i).symm.trans (h2 i)
  exact ⟨hequiv, hmeas, hunion, hdisj⟩

end SpecializingHK.PaperII.Section3
