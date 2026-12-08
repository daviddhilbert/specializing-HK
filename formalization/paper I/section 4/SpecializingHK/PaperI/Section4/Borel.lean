import SpecializingHK.PaperI.Section4.Volumes

/-!
# Paper I, Lemma 4.9: quantifier-free sets are Borel

* `qf_normalForm` (the normal form from the proof of Lemma 4.9): in a quantifier-free
  `L_RV(ϖ)`-formula `φ(x, t)` with `x` of sort `VF` and `t` of sort `RV`, the variables `x` occur
  only through `rv(P(x))` for finitely many integer-coefficient polynomials `P` in `ϖ` and `x`.
  In every valued field `(F, v)` with a point `ϖ`, the truth of `φ(x, t)` is the truth of a
  quantifier-free formula `ψ` in variables of sort `RV` at `(rv(P_1(ϖ, x)), …, rv(P_r(ϖ, x)), t)`.
* `borel` (**Lemma 4.9**): for a quantifier-free formula with parameters in `L ∈ 𝔏` and every `t`
  in `RV_∞(L)` (Lean: `Fin m → L.RV`, including `∞`), the set `{x ∈ L^n | L ⊨ φ(x, t)}` is a Borel
  subset of `L^n`.

Polynomials in `ϖ` and the `x_i` are `MvPolynomial (Option (Fin n)) ℤ`, with `none` standing for
`ϖ` (`polyEval`).
-/

set_option autoImplicit false

noncomputable section

open FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV

namespace SpecializingHK.PaperI.Section4

open SpecializingHK.PaperI.Section2

/-- `P(ϖ, x)` for `P ∈ ℤ[ϖ, x_1, …, x_n]` (`none` is `ϖ`). -/
noncomputable def polyEval {F : Type} [CommRing F] {n : ℕ} (ϖ : F) (x : Fin n → F)
    (P : MvPolynomial (Option (Fin n)) ℤ) : F :=
  MvPolynomial.eval (fun o => o.elim ϖ x) (MvPolynomial.map (Int.castRingHom F) P)

open ACVFQE.Models.ConcreteValued

private abbrev Poly (n : ℕ) := MvPolynomial (Option (Fin n)) ℤ

-- An RV variable can name the leading term of any polynomial at this stage.
private abbrev RVVars (n m : ℕ) := Poly n ⊕ Fin m

private abbrev NormalTerm (n m : ℕ) := Poly n ⊕ LRVpt.Term (RVVars n m)

private def rvTerm {n m : ℕ} : NormalTerm n m → LRVpt.Term (RVVars n m)
  | .inl _ => PtTerm.rvZero
  | .inr R => R

private def normalRVFn {n m k : ℕ} (f : Fn k) (a : Fin k → NormalTerm n m) :
    NormalTerm n m :=
  .inr (if ∀ i, (a i).isRight then .func (Sum.inl f) (rvTerm ∘ a) else PtTerm.rvZero)

private def vfBinary {n m : ℕ} (op : Poly n → Poly n → Poly n) :
    NormalTerm n m → NormalTerm n m → NormalTerm n m
  | .inl P, .inl Q => .inl (op P Q)
  | _, _ => .inl 0

private def normalFn {n m : ℕ} : {k : ℕ} → Fn k → (Fin k → NormalTerm n m) → NormalTerm n m
  | _, .vfZero, _ => .inl 0
  | _, .vfOne, _ => .inl 1
  | _, .vfAdd, a => vfBinary (· + ·) (a 0) (a 1)
  | _, .vfMul, a => vfBinary (· * ·) (a 0) (a 1)
  | _, .vfNeg, a => match a 0 with
    | .inl P => .inl (-P)
    | .inr _ => .inl 0
  | _, .rvMap, a => match a 0 with
    | .inl P => .inr (.var (.inl P))
    | .inr _ => .inr PtTerm.rvZero
  | _, .rvZero, _ => .inr PtTerm.rvZero
  | _, .rvOne, _ => .inr PtTerm.rvOne
  | _, .rvMul, a => normalRVFn .rvMul a
  | _, .rvInv, a => normalRVFn .rvInv a
  | _, .kAdd, a => normalRVFn .kAdd a
  | _, .kNeg, a => normalRVFn .kNeg a

private def normalTerm {n m : ℕ} : LRVpt.Term (Fin n ⊕ Fin m) → NormalTerm n m
  | .var (.inl i) => .inl (MvPolynomial.X (some i))
  | .var (.inr j) => .inr (.var (.inr j))
  | .func (.inl f) a => normalFn f (fun i => normalTerm (a i))
  | .func (.inr _) _ => .inl (MvPolynomial.X none)

section Normalization

variable {n m : ℕ} {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation F Γ) (ϖ : F) (x : Fin n → F) (t : Fin m → RVCalc.RV v)

private def rvAssign : RVVars n m → Pointed (VFRV v) (Sum.inl ϖ) :=
  Sum.elim (fun P => Sum.inr (RVCalc.rv v (polyEval ϖ x P))) (fun j => Sum.inr (t j))

private def Represents (a : NormalTerm n m) (z : VFRV v) : Prop :=
  match a with
  | .inl P => z = .inl (polyEval ϖ x P)
  | .inr R => z = R.realize (rvAssign v ϖ x t) ∧ hasSort v .rv z

private theorem represents_rv_iff {a : NormalTerm n m} {z : VFRV v}
    (h : Represents v ϖ x t a z) : hasSort v .rv z ↔ a.isRight := by
  cases a with
  | inl P =>
    rw [show z = .inl (polyEval ϖ x P) from h]
    simp only [hasSort, Sum.isRight, Bool.false_eq_true]
  | inr R => exact iff_of_true h.2 rfl

private theorem represents_rvTerm {a : NormalTerm n m} {z : VFRV v}
    (h : Represents v ϖ x t a z) (hr : a.isRight) :
    z = (rvTerm a).realize (rvAssign v ϖ x t) := by
  cases a with
  | inl P => cases hr
  | inr R => exact h.1

private theorem normalRVFn_spec {k : ℕ} (f : Fn k)
    (harg : ∀ i, Fn.argSort f i = .rv) (hres : Fn.resSort f = .rv)
    (a : Fin k → NormalTerm n m) (z : Fin k → VFRV v)
    (hz : ∀ i, Represents v ϖ x t (a i) (z i)) :
    Represents v ϖ x t (normalRVFn f a) (Structure.funMap (L := LRV) f z) := by
  classical
  refine ⟨?_, by simpa only [hres] using function_sorted v f z⟩
  by_cases h : ∀ i, (a i).isRight
  · simp only [ite_eq_left h]
    change Structure.funMap (L := LRV) f z = Structure.funMap (L := LRV) f _
    exact congrArg (Structure.funMap (L := LRV) f)
      (funext fun i => represents_rvTerm v ϖ x t (hz i) (h i))
  · have hbad : ¬ ∀ i, hasSort v (Fn.argSort f i) (z i) :=
      fun hs => h fun i => (represents_rv_iff v ϖ x t (hz i)).1 (harg i ▸ hs i)
    change (if ∀ i, hasSort v (Fn.argSort f i) (z i) then functionValue v f z
      else zeroOf v (Fn.resSort f)) =
        (if ∀ i, (a i).isRight then Term.func (Sum.inl f) (rvTerm ∘ a)
          else PtTerm.rvZero).realize (rvAssign v ϖ x t)
    rw [ite_eq_right hbad, ite_eq_right h, hres]
    exact (rvZero_eq v).symm

private def polyEvalHom : Poly n →+* F :=
  (MvPolynomial.eval (fun o => o.elim ϖ x)).comp (MvPolynomial.map (Int.castRingHom F))

open Classical in
private theorem concrete_funMap {k : ℕ} (f : Fn k) (z : Fin k → VFRV v) :
    Structure.funMap (L := LRV) f z =
      if ∀ i, hasSort v (Fn.argSort f i) (z i) then functionValue v f z
      else zeroOf v (Fn.resSort f) := rfl

private theorem normalFn_spec {k : ℕ} (f : Fn k)
    (a : Fin k → NormalTerm n m) (z : Fin k → VFRV v)
    (hz : ∀ i, Represents v ϖ x t (a i) (z i)) :
    Represents v ϖ x t (normalFn f a) (Structure.funMap (L := LRV) f z) := by
  classical
  cases f with
  | rvMul => exact normalRVFn_spec v ϖ x t _ (fun _ => rfl) rfl a z hz
  | rvInv => exact normalRVFn_spec v ϖ x t _ (fun _ => rfl) rfl a z hz
  | kAdd => exact normalRVFn_spec v ϖ x t _ (fun _ => rfl) rfl a z hz
  | kNeg => exact normalRVFn_spec v ϖ x t _ (fun _ => rfl) rfl a z hz
  | vfZero =>
    change Structure.funMap (L := LRV) Fn.vfZero z = Sum.inl ((polyEvalHom ϖ x) 0)
    rw [function_of_sorted v .vfZero z (fun i => i.elim0), map_zero]
    rfl
  | vfOne =>
    change Structure.funMap (L := LRV) Fn.vfOne z = Sum.inl ((polyEvalHom ϖ x) 1)
    rw [function_of_sorted v .vfOne z (fun i => i.elim0), map_one]
    rfl
  | rvZero =>
    have he : Structure.funMap (L := LRV) Fn.rvZero z = (Sum.inr none : VFRV v) :=
      function_of_sorted v .rvZero _ (fun i => i.elim0)
    exact ⟨he.trans (rvZero_eq v).symm, by rw [he]; trivial⟩
  | rvOne =>
    have he : Structure.funMap (L := LRV) Fn.rvOne z = (Sum.inr (some 1) : VFRV v) :=
      function_of_sorted v .rvOne _ (fun i => i.elim0)
    exact ⟨he.trans (rvOne_eq v).symm, by rw [he]; trivial⟩
  | vfNeg =>
    have h := hz 0
    rw [normalFn]
    cases ha : a 0 with
    | inl P =>
      rw [ha] at h
      change z 0 = Sum.inl ((polyEvalHom ϖ x) P) at h
      change (if ∀ i, hasSort v .vf (z i) then
        Sum.inl (-vfValue v (z 0)) else Sum.inl 0) =
          Sum.inl ((polyEvalHom ϖ x) (-P))
      simp only [Fin.forall_fin_one, h, hasSort, ite_true, vfValue, Sum.elim_inl, id_eq, map_neg]
    | inr R =>
      rw [ha] at h
      obtain ⟨r, hr⟩ := of_rv v (z 0) h.2
      change (if ∀ i, hasSort v .vf (z i) then
        Sum.inl (-vfValue v (z 0)) else Sum.inl 0) = Sum.inl ((polyEvalHom ϖ x) 0)
      simp only [Fin.forall_fin_one, hr, hasSort, ite_false, map_zero]
  | rvMap =>
    have h := hz 0
    rw [normalFn]
    cases ha : a 0 with
    | inl P =>
      rw [ha] at h
      change z 0 = Sum.inl (polyEval ϖ x P) at h
      have he : Structure.funMap (L := LRV) Fn.rvMap z =
          (Sum.inr (RVCalc.rv v (polyEval ϖ x P)) : VFRV v) := by
        change (if ∀ i, hasSort v .vf (z i) then
          Sum.inr (RVCalc.rv v (vfValue v (z 0))) else Sum.inr none) = _
        simp only [Fin.forall_fin_one, h, hasSort, ite_true, vfValue, Sum.elim_inl, id_eq]
      exact ⟨he, by rw [he]; trivial⟩
    | inr R =>
      rw [ha] at h
      obtain ⟨r, hr⟩ := of_rv v (z 0) h.2
      have he : Structure.funMap (L := LRV) Fn.rvMap z = (Sum.inr none : VFRV v) := by
        change (if ∀ i, hasSort v .vf (z i) then
          Sum.inr (RVCalc.rv v (vfValue v (z 0))) else Sum.inr none) = _
        simp only [Fin.forall_fin_one, hr, hasSort, ite_false]
      exact ⟨he.trans (rvZero_eq v).symm, by rw [he]; trivial⟩
  | vfAdd | vfMul =>
    have h₀ := hz 0
    have h₁ := hz 1
    simp only [normalFn]
    cases ha : a 0 <;> cases hb : a 1 <;>
      rw [ha] at h₀ <;> rw [hb] at h₁ <;>
      simp only [Represents] at h₀ h₁
    all_goals
      simp only [vfBinary, Represents, concrete_funMap, Fn.argSort, Fn.resSort,
        Fin.forall_fin_two, functionValue, zeroOf]
      first
      | rw [h₀]
      | obtain ⟨r₀, hr₀⟩ := of_rv v (z 0) h₀.2
        rw [hr₀]
      first
      | rw [h₁]
      | obtain ⟨r₁, hr₁⟩ := of_rv v (z 1) h₁.2
        rw [hr₁]
      simp only [hasSort, and_true, and_false, ite_true, ite_false, vfValue, Sum.elim_inl, id_eq,
        show ∀ P : Poly n, polyEval ϖ x P = polyEvalHom ϖ x P from fun _ => rfl,
        map_add, map_mul, map_zero]

private theorem normalTerm_spec (a : LRVpt.Term (Fin n ⊕ Fin m)) :
    Represents v ϖ x t (normalTerm a)
      (a.realize (M := Pointed (VFRV v) (Sum.inl ϖ)) (mixedAssign v x t)) := by
  induction a with
  | var i =>
    cases i with
    | inl i =>
      change Sum.inl (x i) = (Sum.inl (polyEval ϖ x (MvPolynomial.X (some i))) : VFRV v)
      simp only [polyEval, MvPolynomial.map_X, MvPolynomial.eval_X, Option.elim_some]
    | inr j => exact ⟨rfl, trivial⟩
  | @func k f a ih =>
    cases f with
    | inl f => exact normalFn_spec v ϖ x t f _ _ ih
    | inr f =>
      cases k with
      | zero =>
        change Sum.inl ϖ = (Sum.inl (polyEval ϖ x (MvPolynomial.X none)) : VFRV v)
        simp only [polyEval, MvPolynomial.map_X, MvPolynomial.eval_X, Option.elim_none]
      | succ k => exact isEmptyElim f

end Normalization

private def normalEqual {n m : ℕ} :
    NormalTerm n m → NormalTerm n m → LRVpt.Formula (RVVars n m)
  | .inl P, .inl Q => (Term.var (Sum.inl (P - Q))).equal PtTerm.rvZero
  | .inr R, .inr S => R.equal S
  | _, _ => ⊥

private theorem normalEqual_isQF {n m : ℕ} (a b : NormalTerm n m) :
    (normalEqual a b).IsQF := by
  cases a <;> cases b
  · exact (BoundedFormula.IsAtomic.equal _ _).isQF
  · exact BoundedFormula.isQF_bot
  · exact BoundedFormula.isQF_bot
  · exact (BoundedFormula.IsAtomic.equal _ _).isQF

private def normalRVRel {k n m : ℕ} (R : Rel k) (a : Fin k → NormalTerm n m) :
    LRVpt.Formula (RVVars n m) :=
  if ∀ i, (a i).isRight then Relations.formula (Sum.inl R) (rvTerm ∘ a) else ⊥

private theorem normalRVRel_isQF {k n m : ℕ} (R : Rel k) (a : Fin k → NormalTerm n m) :
    (normalRVRel R a).IsQF := by
  unfold normalRVRel
  split
  · exact (BoundedFormula.IsAtomic.rel _ _).isQF
  · exact BoundedFormula.isQF_bot

private def normalRel {k n m : ℕ} (R : Rel k) (a : Fin k → NormalTerm n m) :
    LRVpt.Formula (RVVars n m) :=
  match R with
  | .memVF => if (a 0).isRight then ⊥ else ⊤
  | .memRV => if (a 0).isRight then ⊤ else ⊥
  | .memUnits => normalRVRel .memUnits a
  | .rvLe => normalRVRel .rvLe a

private theorem normalRel_isQF {k n m : ℕ} (R : Rel k) (a : Fin k → NormalTerm n m) :
    (normalRel R a).IsQF := by
  cases R with
  | memVF | memRV =>
    simp only [normalRel]
    split <;> first | exact BoundedFormula.isQF_bot | exact BoundedFormula.IsQF.top
  | memUnits | rvLe => exact normalRVRel_isQF _ a

section AtomicNormalization

variable {n m : ℕ} {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation F Γ) (ϖ : F) (x : Fin n → F) (t : Fin m → RVCalc.RV v)

private theorem normalEqual_spec {a b : NormalTerm n m} {y z : VFRV v}
    (hy : Represents v ϖ x t a y) (hz : Represents v ϖ x t b z) :
    y = z ↔ Holds (Sum.inl ϖ : VFRV v) (normalEqual a b) (rvAssign v ϖ x t) := by
  cases a with
  | inl P =>
    change y = Sum.inl (polyEval ϖ x P) at hy
    cases b with
    | inl Q =>
      change z = Sum.inl (polyEval ϖ x Q) at hz
      rw [hy, hz]
      change Sum.inl (polyEval ϖ x P) = (Sum.inl (polyEval ϖ x Q) : VFRV v) ↔
        (Term.equal (Term.var (Sum.inl (P - Q))) PtTerm.rvZero :
          LRVpt.Formula (RVVars n m)).Realize
            (M := Pointed (VFRV v) (Sum.inl ϖ)) (rvAssign v ϖ x t)
      rw [Formula.realize_equal]
      change _ ↔ Sum.inr (RVCalc.rv v ((polyEvalHom ϖ x) (P - Q))) =
        (Sum.inr none : VFRV v)
      simp only [Sum.inl.injEq, Sum.inr.injEq, RVCalc.rv_eq_none_iff, map_sub, sub_eq_zero]
      rfl
    | inr S =>
      obtain ⟨r, hr⟩ := of_rv v z hz.2
      rw [hy, hr]
      exact iff_of_false Sum.inl_ne_inr id
  | inr R =>
    cases b with
    | inl Q =>
      obtain ⟨r, hr⟩ := of_rv v y hy.2
      rw [hr, show z = Sum.inl (polyEval ϖ x Q) from hz]
      exact iff_of_false Sum.inr_ne_inl id
    | inr S =>
      rw [hy.1, hz.1]
      change _ ↔ (R.equal S).Realize (M := Pointed (VFRV v) (Sum.inl ϖ)) (rvAssign v ϖ x t)
      exact (Formula.realize_equal (M := Pointed (VFRV v) (Sum.inl ϖ))).symm

private theorem normalRVRel_spec {k : ℕ} (R : Rel k)
    (hR : ∀ z : Fin k → VFRV v, Structure.RelMap (L := LRV) R z →
      ∀ i, hasSort v .rv (z i))
    (a : Fin k → NormalTerm n m) (z : Fin k → VFRV v)
    (hz : ∀ i, Represents v ϖ x t (a i) (z i)) :
    Structure.RelMap (L := LRV) R z ↔
      Holds (Sum.inl ϖ : VFRV v) (normalRVRel R a) (rvAssign v ϖ x t) := by
  unfold Holds
  by_cases h : ∀ i, (a i).isRight
  · rw [normalRVRel, ite_eq_left h]
    refine (Iff.of_eq (congrArg (Structure.RelMap (L := LRV) R)
      (funext fun i => represents_rvTerm v ϖ x t (hz i) (h i)))).trans ?_
    exact (Formula.realize_rel (L := LRVpt) (M := Pointed (VFRV v) (Sum.inl ϖ))
      (R := Sum.inl R) (ts := rvTerm ∘ a) (v := rvAssign v ϖ x t)).symm
  · rw [normalRVRel, ite_eq_right h]
    change Structure.RelMap (L := LRV) R z ↔ False
    exact iff_of_false
      (fun hr => h fun i => (represents_rv_iff v ϖ x t (hz i)).1 (hR z hr i)) id

private theorem normalRel_spec {k : ℕ} (R : Rel k)
    (a : Fin k → NormalTerm n m) (z : Fin k → VFRV v)
    (hz : ∀ i, Represents v ϖ x t (a i) (z i)) :
    Structure.RelMap (L := LRV) R z ↔
      Holds (Sum.inl ϖ : VFRV v) (normalRel R a) (rvAssign v ϖ x t) := by
  cases R with
  | memVF =>
    have he : hasSort v .vf (z 0) ↔ ¬ (a 0).isRight := by
      rw [← represents_rv_iff v ϖ x t (hz 0)]
      cases z 0 <;> simp only [hasSort, not_false_eq_true, not_true_eq_false]
    change hasSort v .vf (z 0) ↔ _
    rw [he, normalRel]
    split <;> rename_i h
    · simp only [Holds, Formula.realize_bot, h, not_true_eq_false]
    · simp only [Holds, Formula.realize_top, h, Bool.false_eq_true, not_false_eq_true]
  | memRV =>
    change hasSort v .rv (z 0) ↔ _
    rw [represents_rv_iff v ϖ x t (hz 0), normalRel]
    split <;> rename_i h
    · simp only [Holds, Formula.realize_top, h]
    · simp only [Holds, Formula.realize_bot, h, Bool.false_eq_true]
  | memUnits =>
    exact normalRVRel_spec v ϖ x t .memUnits (fun _ h => Fin.forall_fin_one.2 h.1) a z hz
  | rvLe =>
    exact normalRVRel_spec v ϖ x t .rvLe (fun _ h => h.1) a z hz

private theorem realize_removeFinZero {α M : Type} [LRVpt.Structure M]
    (u : LRVpt.Term (α ⊕ Fin 0)) (s : α → M) (xs : Fin 0 → M) :
    (u.relabel (Sum.elim id Fin.elim0)).realize s = u.realize (Sum.elim s xs) := by
  rw [Term.realize_relabel]
  exact congrArg (fun w => u.realize w) (funext fun i =>
    Sum.rec (fun _ => rfl) (fun j => j.elim0) i)

end AtomicNormalization

private theorem qf_polynomialVars {n m : ℕ} (φ : LRVpt.Formula (Fin n ⊕ Fin m))
    (hφ : φ.IsQF) :
    ∃ ψ : LRVpt.Formula (RVVars n m), ψ.IsQF ∧
      ∀ {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) (ϖ : F)
        (x : Fin n → F) (t : Fin m → RVCalc.RV v),
        Holds (Sum.inl ϖ : VFRV v) φ (mixedAssign v x t) ↔
          Holds (Sum.inl ϖ : VFRV v) ψ (rvAssign v ϖ x t) := by
  induction hφ with
  | falsum => exact ⟨⊥, BoundedFormula.isQF_bot, fun _ _ _ _ => Iff.rfl⟩
  | of_isAtomic h =>
    cases h with
    | equal u w =>
      let a := normalTerm (u.relabel (Sum.elim id Fin.elim0))
      let b := normalTerm (w.relabel (Sum.elim id Fin.elim0))
      refine ⟨normalEqual a b, normalEqual_isQF a b, ?_⟩
      intro F Γ _ _ v ϖ x t
      let s : Fin n ⊕ Fin m → Pointed (VFRV v) (Sum.inl ϖ) :=
        Section2.Pointed.mk (Sum.inl ϖ) ∘ mixedAssign v x t
      change u.realize (Sum.elim s default) = w.realize (Sum.elim s default) ↔ _
      rw [← realize_removeFinZero u s default, ← realize_removeFinZero w s default]
      exact normalEqual_spec v ϖ x t (normalTerm_spec v ϖ x t _) (normalTerm_spec v ϖ x t _)
    | rel R u =>
      cases R with
      | inl R =>
        let a := fun i => normalTerm ((u i).relabel (Sum.elim id Fin.elim0))
        refine ⟨normalRel R a, normalRel_isQF R a, ?_⟩
        intro F Γ _ _ v ϖ x t
        let s : Fin n ⊕ Fin m → Pointed (VFRV v) (Sum.inl ϖ) :=
          Section2.Pointed.mk (Sum.inl ϖ) ∘ mixedAssign v x t
        have he : (fun i => (u i).realize (Sum.elim s default)) =
            fun i => ((u i).relabel (Sum.elim id Fin.elim0)).realize s :=
          funext fun i => (realize_removeFinZero (u i) s default).symm
        exact (Iff.of_eq (congrArg (Structure.RelMap (L := LRV) R) he)).trans
          (normalRel_spec v ϖ x t R a _ (fun i => normalTerm_spec v ϖ x t _))
      | inr R => exact isEmptyElim R
  | imp _ _ ih₁ ih₂ =>
    obtain ⟨ψ₁, h₁, e₁⟩ := ih₁
    obtain ⟨ψ₂, h₂, e₂⟩ := ih₂
    exact ⟨ψ₁.imp ψ₂, h₁.imp h₂, fun v ϖ x t => (e₁ v ϖ x t).imp (e₂ v ϖ x t)⟩

private theorem restrictFreeVar_isQF {α β : Type} [DecidableEq α] {k : ℕ}
    {φ : LRVpt.BoundedFormula α k} (h : φ.IsQF) (f : φ.freeVarFinset → β) :
    (φ.restrictFreeVar f).IsQF := by
  induction h with
  | falsum => exact BoundedFormula.isQF_bot
  | of_isAtomic h =>
    cases h with
    | equal => exact (BoundedFormula.IsAtomic.equal _ _).isQF
    | rel => exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ ih₁ ih₂ => exact (ih₁ _).imp (ih₂ _)

/-- **Normal form** (proof of Lemma 4.9). For every quantifier-free `L_RV(ϖ)`-formula `φ(x, t)`
there are polynomials `P_1, …, P_r ∈ ℤ[ϖ, x]` and a quantifier-free formula `ψ` in `r + m`
variables of sort `RV` such that, in every valued field `(F, v)` with `ϖ` named,
`φ(x, t) ↔ ψ(rv(P_1(ϖ, x)), …, rv(P_r(ϖ, x)), t)`. -/
theorem qf_normalForm {n m : ℕ} (φ : LRVpt.Formula (Fin n ⊕ Fin m)) (hφ : φ.IsQF) :
    ∃ (r : ℕ) (P : Fin r → MvPolynomial (Option (Fin n)) ℤ)
      (ψ : LRVpt.Formula (Fin 0 ⊕ Fin (r + m))), ψ.IsQF ∧
      ∀ {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) (ϖ : F)
        (x : Fin n → F) (t : Fin m → RVCalc.RV v),
        Holds (Sum.inl ϖ : VFRV v) φ (mixedAssign v x t) ↔
          Holds (Sum.inl ϖ : VFRV v) ψ
            (mixedAssign v Fin.elim0
              (Fin.append (fun i => RVCalc.rv v (polyEval ϖ x (P i))) t)) := by
  classical
  obtain ⟨ρ, hρ, h⟩ := qf_polynomialVars φ hφ
  -- Enumerate the polynomial variables that actually occur in the formula.
  let S := ρ.freeVarFinset.toLeft
  let e := Fintype.equivFin S
  let g : ρ.freeVarFinset → Fin 0 ⊕ Fin (Fintype.card S + m) := fun a =>
    Sum.inr (match ha : a.val with
      | .inl P => Fin.castAdd m (e ⟨P, Finset.mem_toLeft.mpr (ha ▸ a.property)⟩)
      | .inr j => Fin.natAdd (Fintype.card S) j)
  refine ⟨Fintype.card S, fun i => (e.symm i).val, ρ.restrictFreeVar g,
    restrictFreeVar_isQF hρ g, ?_⟩
  intro F Γ _ _ v ϖ x t
  refine (h v ϖ x t).trans (BoundedFormula.realize_restrictFreeVar (f := g)
    (rvAssign v ϖ x t) ?_).symm
  rintro ⟨P | j, hj⟩
  · simp only [g, mixedAssign, Sum.elim_inr, Fin.append_left, Equiv.symm_apply_apply,
      rvAssign]
    rfl
  · simp only [g, mixedAssign, Sum.elim_inr, Fin.append_right, rvAssign]
    rfl

-- The nonzero RV fibres are disjoint and have positive measure for sigma-finite Haar measure.
private theorem countable_rvLUnit (L : PointedLocalField) : Countable (RVLUnit L.carrier) := by
  let f (u : RVLUnit L.carrier) := rvL L.carrier ⁻¹' {some u}
  have hdisj : Pairwise (fun u w => Disjoint (f u) (f w)) := by
    intro u w hne
    refine Set.disjoint_left.2 fun x hx hy => hne (Option.some.inj ?_)
    exact (show rvL L.carrier x = some u from hx).symm.trans hy
  have h := Measure.countable_meas_pos_of_disjoint_iUnion (μ := haar L.carrier)
    (fun u => measurableSet_rvL_fibre L.carrier (some u)) hdisj
  have hq : (Section2.q L.carrier : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_one.trans (one_lt_q L.carrier)).ne'
  have hpos (u : RVLUnit L.carrier) : 0 < haar L.carrier (f u) := by
    change 0 < haar L.carrier (rvL L.carrier ⁻¹' {some u})
    rw [haar_rvL_fibre]
    exact ENNReal.zpow_pos hq (ENNReal.natCast_ne_top _) _
  have he : {u | 0 < haar L.carrier (rvL L.carrier ⁻¹' {some u})} = Set.univ :=
    Set.eq_univ_of_forall hpos
  exact Set.countable_univ_iff.mp (he ▸ h)

private theorem secondCountable_carrier (L : PointedLocalField) :
    SecondCountableTopology L.carrier := by
  let _ : UniformSpace L.carrier := IsTopologicalAddGroup.rightUniformSpace L.carrier
  have _ : IsUniformAddGroup L.carrier := isUniformAddGroup_of_addCommGroup (G := L.carrier)
  let _ : (Valued.v (R := L.carrier) (Γ₀ := ValuativeRel.ValueGroupWithZero L.carrier)).RankOne :=
    inferInstanceAs (vL L.carrier).RankOne
  let _ : NontriviallyNormedField L.carrier :=
    Valued.toNontriviallyNormedField L.carrier (ValuativeRel.ValueGroupWithZero L.carrier)
  have _ : WeaklyLocallyCompactSpace L.carrier :=
    inferInstanceAs (@WeaklyLocallyCompactSpace L.carrier L.topology)
  have _ : ProperSpace L.carrier :=
    ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace L.carrier
  exact secondCountable_of_proper (α := L.carrier)

private theorem holds_relabel {K α β : Type} [LRV.Structure K] (pt : K)
    (φ : LRVpt.Formula α) (g : α → β) (s : β → K) :
    Holds pt (φ.relabel g) s ↔ Holds pt φ (s ∘ g) :=
  Formula.realize_relabel (M := Pointed K pt)

/-- **Lemma 4.9.** Let `φ(x, t)` be a quantifier-free `L_RV(ϖ)`-formula with parameters `(b, c)` in
`L ∈ 𝔏`, `x` a tuple of `n` variables of sort `VF` and `t` a tuple of `m` variables of sort `RV`.
Then for every `t` in `RV_∞(L)` (Lean: `Fin m → L.RV`, including `∞`) the set
`{x ∈ L^n | L ⊨ φ(b, c; x, t)}` is a Borel subset of `L^n`. -/
theorem borel {p q n m : ℕ} (L : PointedLocalField)
    (φ : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin n ⊕ Fin m))) (hφ : φ.IsQF)
    (b : Fin p → L.carrier) (c : Fin q → L.RV) (t : Fin m → L.RV) :
    MeasurableSet {x : Fin n → L.carrier | L.HoldsAt₂ φ b c x t} := by
  classical
  let g : (Fin p ⊕ Fin q) ⊕ (Fin n ⊕ Fin m) → Fin (p + n) ⊕ Fin (q + m) :=
    Sum.elim (Sum.map (Fin.castAdd n) (Fin.castAdd m))
      (Sum.map (Fin.natAdd p) (Fin.natAdd q))
  obtain ⟨r, P, ψ, _, hψ⟩ := qf_normalForm (φ.relabel g) (hφ.relabel (Sum.inl ∘ g))
  let f (x : Fin n → L.carrier) : Fin (r + (q + m)) → L.RV :=
    Fin.append (fun i => rvL L.carrier (polyEval L.point (Fin.append b x) (P i)))
      (Fin.append c t)
  have hset :
      {x : Fin n → L.carrier | L.HoldsAt₂ φ b c x t} =
        f ⁻¹' {u | L.HoldsAt ψ Fin.elim0 u} := by
    ext x
    have hassign : L.assign (Fin.append b x) (Fin.append c t) ∘ g =
        Sum.elim (L.assign b c) (L.assign x t) := by
      funext i
      rcases i with (i | i) | (i | i) <;>
        simp only [g, Function.comp_apply, Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr,
          PointedLocalField.assign, mixedAssign, Fin.append_left, Fin.append_right]
    have h := hψ (vL L.carrier) L.point (Fin.append b x) (Fin.append c t)
    change L.HoldsAt (φ.relabel g) (Fin.append b x) (Fin.append c t) ↔
      L.HoldsAt ψ Fin.elim0 (f x) at h
    simpa only [PointedLocalField.HoldsAt, PointedLocalField.HoldsAt₂, Set.mem_ofPred_eq,
      Set.mem_preimage, holds_relabel, hassign] using h
  rw [hset]
  let _ : Countable (RVLUnit L.carrier) := countable_rvLUnit L
  let _ : Countable L.RV := inferInstanceAs (Countable (Option (RVLUnit L.carrier)))
  let _ : MeasurableSpace L.RV := ⊤
  let _ : MeasurableSingletonClass L.RV := ⟨fun _ => trivial⟩
  have _ := secondCountable_carrier L
  have hf : Measurable f := by
    apply Measurable.of_eval
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp only [f, Fin.append_left]
      have hpoly : Continuous fun x : Fin n → L.carrier =>
          polyEval L.point (Fin.append b x) (P j) := by
        unfold polyEval
        refine (MvPolynomial.continuous_eval (MvPolynomial.map (Int.castRingHom L.carrier)
          (P j))).comp ?_
        apply continuous_pi
        intro o
        cases o with
        | none => exact continuous_const
        | some i =>
          refine Fin.addCases ?_ ?_ i
          · intro a
            simpa only [Option.elim_some, Fin.append_left] using
              (continuous_const : Continuous fun _ : Fin n → L.carrier => b a)
          · intro a
            simpa only [Option.elim_some, Fin.append_right] using
              (continuous_apply a : Continuous fun x : Fin n → L.carrier => x a)
      exact measurable_to_countable' fun u =>
        hpoly.measurable (measurableSet_rvL_fibre L.carrier u)
    · intro j
      simp only [f, Fin.append_right]
      exact measurable_const
  exact hf (Set.to_countable _).measurableSet

private theorem measurable_presValueL {α X : Type} [MeasurableSpace X] (τ : PresCode α)
    (L : PointedLocalField) (a : X → α → L.K)
    (h : ∀ u : RVLUnit L.carrier, MeasurableSet {x | τ.HoldsL L (a x) u}) :
    @Measurable X (WithTop ℚ) _ ⊤ (fun x => τ.valueL L (a x)) := by
  classical
  let _ : Countable (RVLUnit L.carrier) := countable_rvLUnit L
  let _ : MeasurableSpace (Option (RVLUnit L.carrier)) := ⊤
  let _ : MeasurableSpace (WithTop ℚ) := ⊤
  let _ : MeasurableSingletonClass (Option (RVLUnit L.carrier)) := ⟨fun _ => trivial⟩
  let G (u : RVLUnit L.carrier) := {x | τ.HoldsL L (a x) u}
  -- Remove the points at which another output also satisfies the graph.
  let U (u : RVLUnit L.carrier) := G u \ ⋃ w : {w // w ≠ u}, G w.val
  have hU (u : RVLUnit L.carrier) : MeasurableSet (U u) :=
    (h u).diff (MeasurableSet.iUnion fun w => h w.val)
  have memU (x : X) (u : RVLUnit L.carrier) :
      x ∈ U u ↔ τ.HoldsL L (a x) u ∧ ∀ w, τ.HoldsL L (a x) w → w = u := by
    simp only [U, G, Set.mem_sdiff, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · intro hn w hw
      by_contra hne
      exact hn ⟨w, hne⟩ hw
    · exact fun hu w hw => w.property (hu w.val hw)
  let f (x : X) : Option (RVLUnit L.carrier) :=
    if hx : ∃! u, τ.HoldsL L (a x) u then some hx.choose else none
  have f_some (x : X) (u : RVLUnit L.carrier) : f x = some u ↔ x ∈ U u := by
    rw [memU]
    by_cases hx : ∃! w, τ.HoldsL L (a x) w
    · simp only [f, dite_eq_left hx, Option.some.injEq]
      exact ⟨fun he => he ▸ hx.choose_spec, fun hu => hu.2 _ hx.choose_spec.1⟩
    · simp only [f, dite_eq_right hx]
      exact iff_of_false (Ne.symm (Option.some_ne_none u)) (fun hu => hx ⟨u, hu⟩)
  have hf : Measurable f := by
    refine measurable_to_countable' fun u => ?_
    cases u with
    | some u =>
      convert hU u using 1
      ext x
      exact f_some x u
    | none =>
      have he : f ⁻¹' {none} = (⋃ u, U u)ᶜ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
          not_exists, ← f_some]
        cases f x with
        | some u => exact iff_of_false (Option.some_ne_none u) (fun h => h u rfl)
        | none => exact ⟨fun _ u => Ne.symm (Option.some_ne_none u), fun _ => rfl⟩
      rw [he]
      exact (MeasurableSet.iUnion hU).compl
  let eval (u : Option (RVLUnit L.carrier)) : WithTop ℚ :=
    u.elim ⊤ (fun w => (((vrvZ L.carrier w : ℚ) / (τ.n : ℚ) : ℚ) : WithTop ℚ))
  have he (x : X) : τ.valueL L (a x) = eval (f x) := by
    by_cases hx : ∃! u, τ.HoldsL L (a x) u
    · simp only [PresCode.valueL, f, eval, dite_eq_left hx, Option.elim_some]
    · simp only [PresCode.valueL, f, eval, dite_eq_right hx, Option.elim_none]
  rw [show (fun x => τ.valueL L (a x)) = eval ∘ f from funext he]
  exact (measurable_of_countable eval).comp hf

/-- The form of a quantifier-free code is a Borel function of the VF coordinates: for fixed
parameters and RV coordinates, `x ↦ ω(x, t)` is measurable into the countable discrete space
`ℚ ∪ {∞}` (`WithTop ℚ` with the discrete σ-algebra `⊤`). -/
theorem measurable_formL {p q k : ℕ} (A : VFCode p q k) (hA : A.IsQF)
    (L : PointedLocalField) (b : Fin p → L.carrier) (c : Fin q → L.RV) (t : Fin A.m → L.RV) :
    @Measurable (Fin k → L.carrier) (WithTop ℚ) _ ⊤ fun x => A.formL L b c x t := by
  classical
  let _ : MeasurableSpace (WithTop ℚ) := ⊤
  let _ : MeasurableSingletonClass (WithTop ℚ) := ⟨fun _ => trivial⟩
  let g : ((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin A.m)) ⊕ Fin 1 →
      (Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin (A.m + 1)) :=
    Sum.elim (Sum.map id (Sum.map id (Fin.castAdd 1)))
      (fun j => Sum.inr (Sum.inr (Fin.natAdd A.m j)))
  have hp (j : Fin A.form.r) :
      Measurable fun x : Fin k → L.carrier =>
        (A.form.pres j).valueL L (A.assignL L b c x t) := by
    let τ := A.form.pres j
    apply measurable_presValueL
    intro u
    change MeasurableSet {x | τ.HoldsL L (A.assignL L b c x t) u}
    let t' := Fin.append t (fun _ : Fin 1 => (some u : L.RV))
    have hτ : τ.graph.IsQF := hA.2 j
    have hm := borel L (τ.graph.relabel g) (hτ.relabel (Sum.inl ∘ g)) b c t'
    convert hm using 1
    ext x
    have he : Sum.elim (L.assign b c) (L.assign x t') ∘ g =
        Sum.elim (A.assignL L b c x t) (fun _ : Fin 1 => L.rvPt u) := by
      funext i
      rcases i with (i | (i | i)) | i <;>
        simp only [g, Function.comp_apply, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr,
          id_eq, VFCode.assignL, PointedLocalField.assign, mixedAssign, t', Fin.append_left,
          Fin.append_right, PointedLocalField.rvPt]
    simp only [PresCode.HoldsL, PointedLocalField.HoldsAt₂, Set.mem_ofPred_eq, holds_relabel, he]
  have hsum : Measurable fun a : Fin A.form.r → WithTop ℚ => ∑ j, a j :=
    measurable_of_countable _
  exact hsum.comp (Measurable.of_eval hp)

/-- The form of a quantifier-free code is a Borel function of the VF coordinates: for fixed
parameters and RV coordinates, `x ↦ q_L^{-ω(x, t)}` is measurable. -/
theorem measurable_qpow_formL {p q k : ℕ} (A : VFCode p q k) (hA : A.IsQF)
    (L : PointedLocalField) (b : Fin p → L.carrier) (c : Fin q → L.RV) (t : Fin A.m → L.RV) :
    Measurable fun x : Fin k → L.carrier => qpowQ L.carrier (A.formL L b c x t) := by
  let _ : MeasurableSpace (WithTop ℚ) := ⊤
  let _ : MeasurableSingletonClass (WithTop ℚ) := ⟨fun _ => trivial⟩
  exact (measurable_of_countable (qpowQ L.carrier)).comp (measurable_formL A hA L b c t)

end SpecializingHK.PaperI.Section4
