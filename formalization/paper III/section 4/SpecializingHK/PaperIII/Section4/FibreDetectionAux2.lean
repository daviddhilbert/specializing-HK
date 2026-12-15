import SpecializingHK.PaperIII.Section4.RationalGraphs
import SpecializingHK.PaperIII.Section4.DefRing

/-!
# Formula witnesses for fibre detection

The phase of a definable set is encoded by its graph. This lets a finite collection
of formulas describe a cancellation witness, including its validity as the base
tuple varies in models of the parameter theory.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language FirstOrder.Ring
open DiamondIntegral.Section5

namespace SpecializingHK.PaperIII.Section4

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing
attribute [local instance] ParamModels.baseConstantsStructure

/-- A formula over `k` whose free variables have a designated block of base coordinates. -/
abbrev FibreFormula (k : Type) (m : ℕ) (ι : Type) :=
  (Language.ring[[k]]).Formula (Fin m ⊕ ι)

namespace FibreFormula

variable {k M : Type} {m : ℕ} {ι κ : Type}
variable [(Language.ring[[k]]).Structure M]

/-- The relation defined by a formula after fixing its base coordinates. -/
def fibre (φ : FibreFormula k m ι) (a : Fin m → M) (v : ι → M) : Prop :=
  φ.Realize (Sum.elim a v)

private def rename (f : ι → κ) (φ : FibreFormula k m ι) : FibreFormula k m κ :=
  φ.relabel (Sum.map id f)

@[simp] private theorem fibre_rename (f : ι → κ) (φ : FibreFormula k m ι)
    (a : Fin m → M) (v : κ → M) :
    (rename f φ).fibre a v ↔ φ.fibre a (v ∘ f) := by
  rw [fibre, rename, Formula.realize_relabel, fibre]
  apply iff_of_eq
  apply congrArg (fun w => φ.Realize w)
  funext i
  cases i <;> rfl

private def bindVariables (φ : FibreFormula k m (ι ⊕ κ)) :
    (Language.ring[[k]]).Formula ((Fin m ⊕ ι) ⊕ κ) :=
  φ.relabel (Equiv.sumAssoc (Fin m) ι κ).symm

private def ex [Finite κ] (φ : FibreFormula k m (ι ⊕ κ)) : FibreFormula k m ι :=
  (bindVariables φ).iExs κ

private def exUnique [Finite κ] (φ : FibreFormula k m (ι ⊕ κ)) : FibreFormula k m ι :=
  (bindVariables φ).iExsUnique κ

private theorem bindVariables_realize (φ : FibreFormula k m (ι ⊕ κ))
    (a : Fin m → M) (v : ι → M) (w : κ → M) :
    (bindVariables φ).Realize (Sum.elim (Sum.elim a v) w) ↔ φ.fibre a (Sum.elim v w) := by
  rw [bindVariables, Formula.realize_relabel, fibre]
  apply iff_of_eq
  apply congrArg (fun w => φ.Realize w)
  funext i
  rcases i with i | (i | i) <;> rfl

@[simp] private theorem fibre_ex [Finite κ] (φ : FibreFormula k m (ι ⊕ κ))
    (a : Fin m → M) (v : ι → M) :
    (ex φ).fibre a v ↔ ∃ w, φ.fibre a (Sum.elim v w) := by
  simp only [fibre, ex, Formula.realize_iExs]
  exact exists_congr (bindVariables_realize φ a v)

@[simp] private theorem fibre_exUnique [Finite κ] (φ : FibreFormula k m (ι ⊕ κ))
    (a : Fin m → M) (v : ι → M) :
    (exUnique φ).fibre a v ↔ ∃! w, φ.fibre a (Sum.elim v w) := by
  simp only [fibre, exUnique, Formula.realize_iExsUnique]
  exact existsUnique_congr (bindVariables_realize φ a v)

private def close [Finite ι] (φ : FibreFormula k m ι) :
    (Language.ring[[k]]).Formula (Fin m) :=
  φ.iAlls ι

@[simp] private theorem close_realize [Finite ι] (φ : FibreFormula k m ι)
    (a : Fin m → M) : (close φ).Realize a ↔ ∀ v, φ.fibre a v :=
  Formula.realize_iAlls

@[simp] private theorem fibre_inf (φ ψ : FibreFormula k m ι) (a : Fin m → M) (v : ι → M) :
    (φ ⊓ ψ).fibre a v ↔ φ.fibre a v ∧ ψ.fibre a v :=
  Formula.realize_inf

@[simp] private theorem fibre_sup (φ ψ : FibreFormula k m ι) (a : Fin m → M) (v : ι → M) :
    (φ ⊔ ψ).fibre a v ↔ φ.fibre a v ∨ ψ.fibre a v :=
  Formula.realize_sup

@[simp] private theorem fibre_imp (φ ψ : FibreFormula k m ι) (a : Fin m → M) (v : ι → M) :
    fibre (φ.imp ψ) a v ↔ (φ.fibre a v → ψ.fibre a v) :=
  Formula.realize_imp

@[simp] private theorem fibre_iInf [Finite κ] (φ : κ → FibreFormula k m ι)
    (a : Fin m → M) (v : ι → M) :
    fibre (Formula.iInf φ) a v ↔ ∀ i, (φ i).fibre a v :=
  Formula.realize_iInf

private def coordEq (i j : ι) : FibreFormula k m ι :=
  (Term.var (.inr i)).equal (.var (.inr j))

@[simp] private theorem fibre_coordEq (i j : ι) (a : Fin m → M) (v : ι → M) :
    (coordEq (k := k) i j).fibre a v ↔ v i = v j := by
  simp [fibre, coordEq]

variable [CommRing M] [CompatibleRing M] [(Language.ring.lhomWithConstants k).IsExpansionOn M]

private def coordZero (i : ι) : FibreFormula k m ι :=
  (Term.var (.inr i)).equal
    ((Language.ring.lhomWithConstants k).onTerm (0 : Language.ring.Term (Fin m ⊕ ι)))

private def coordOne (i : ι) : FibreFormula k m ι :=
  (Term.var (.inr i)).equal
    ((Language.ring.lhomWithConstants k).onTerm (1 : Language.ring.Term (Fin m ⊕ ι)))

@[simp] private theorem fibre_coordZero (i : ι) (a : Fin m → M) (v : ι → M) :
    (coordZero (k := k) i).fibre a v ↔ v i = 0 := by
  simp [fibre, coordZero, LHom.realize_onTerm]

@[simp] private theorem fibre_coordOne (i : ι) (a : Fin m → M) (v : ι → M) :
    (coordOne (k := k) i).fibre a v ↔ v i = 1 := by
  simp [fibre, coordOne, LHom.realize_onTerm]

/-- The fibre points that admit a phase in a graph formula. -/
def carrier {n : ℕ} (φ : FibreFormula k m (Fin (n + 1))) : FibreFormula k m (Fin n) :=
  ex (rename (Fin.lastCases (Sum.inr (0 : Fin 1)) fun i => Sum.inl i) φ)

/-- Membership in the projection of a phase graph is existence of a phase value. -/
@[simp] theorem fibre_carrier {n : ℕ} (φ : FibreFormula k m (Fin (n + 1)))
    (a : Fin m → M) (v : Fin n → M) :
    φ.carrier.fibre a v ↔ ∃ z, φ.fibre a (Fin.snoc v z) := by
  rw [carrier, fibre_ex]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w 0, ?_⟩
    have h := (fibre_rename _ _ _ _).mp hw
    convert h using 1
    funext i
    induction i using Fin.lastCases <;> simp
  · rintro ⟨z, hz⟩
    refine ⟨fun _ => z, (fibre_rename _ _ _ _).mpr ?_⟩
    convert hz using 1
    funext i
    induction i using Fin.lastCases <;> simp

/-- The tag and zero padding used to put a disjoint summand in a common ambient space. -/
def pad {n d : ℕ} (t : M) (x : Fin n → M) : Fin (d + 1) → M :=
  Fin.snoc (fun j : Fin d => if h : (j : ℕ) < n then x ⟨j, h⟩ else 0) t

/-- A point in the tagged summand is recovered by reading its first coordinates. -/
@[simp] theorem pad_read {n d : ℕ} (h : n ≤ d) (t : M) (x : Fin n → M) :
    pad (d := d) t x ∘ (fun i => (Fin.castLE h i).castSucc) = x := by
  funext i
  simp only [Function.comp_apply, pad, Fin.snoc_castSucc, Fin.val_castLE, i.isLt, dite_true, Fin.eta]

private def padPhase {n d : ℕ} (h : n ≤ d) (tag : Bool)
    (φ : FibreFormula k m (Fin (n + 1))) : FibreFormula k m (Fin (d + 1 + 1)) :=
  rename (Fin.lastCases (Fin.last (d + 1)) (fun i => (Fin.castLE h i).castSucc.castSucc)) φ ⊓
    ((if tag then coordOne (Fin.last d).castSucc else coordZero (Fin.last d).castSucc) ⊓
      Formula.iInf fun j : {j : Fin d // n ≤ (j : ℕ)} => coordZero j.val.castSucc.castSucc)

private theorem padPhase_fibre {n d : ℕ} (h : n ≤ d) (tag : Bool)
    (φ : FibreFormula k m (Fin (n + 1))) (a : Fin m → M) (v : Fin (d + 1) → M) (z : M) :
    (padPhase h tag φ).fibre a (Fin.snoc v z) ↔
      ∃ x, φ.fibre a (Fin.snoc x z) ∧ v = pad (if tag then 1 else 0) x := by
  let read : Fin n → Fin (d + 1) := fun i => (Fin.castLE h i).castSucc
  have hread : Fin.snoc v z ∘
      Fin.lastCases (Fin.last (d + 1)) (fun i : Fin n => (Fin.castLE h i).castSucc.castSucc) =
        Fin.snoc (v ∘ read) z := by
    funext i
    induction i using Fin.lastCases <;>
      simp only [Function.comp_apply, read, Fin.lastCases_last, Fin.lastCases_castSucc,
        Fin.snoc_last, Fin.snoc_castSucc]
  have htag : ((if tag then coordOne (Fin.last d).castSucc else coordZero (Fin.last d).castSucc :
      FibreFormula k m (Fin (d + 1 + 1)))).fibre a (Fin.snoc v z) ↔
        v (Fin.last d) = (if tag then 1 else 0 : M) := by
    cases tag <;> simp
  simp only [padPhase, fibre_inf, fibre_rename, hread, htag, fibre_iInf, fibre_coordZero,
    Fin.snoc_castSucc]
  constructor
  · rintro ⟨hv, ht, hp⟩
    refine ⟨v ∘ read, hv, ?_⟩
    funext i
    induction i using Fin.lastCases with
    | last => simpa [pad] using ht
    | cast j =>
      by_cases hj : (j : ℕ) < n
      · simp only [pad, read, Fin.snoc_castSucc, hj, dite_true, Function.comp_apply]
        congr 1
      · simpa [pad, hj] using hp ⟨j, Nat.le_of_not_gt hj⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨?_, by simp [pad], ?_⟩
    · simpa only [read, pad_read] using hx
    · intro j
      simp [pad, Nat.not_lt_of_ge j.property]

/-- The phase graph of the disjoint union, using tags zero and one. -/
def add {n d : ℕ} (φ : FibreFormula k m (Fin (n + 1)))
    (ψ : FibreFormula k m (Fin (d + 1))) :
    FibreFormula k m (Fin ((max n d + 1) + 1)) :=
  padPhase (le_max_left n d) false φ ⊔ padPhase (le_max_right n d) true ψ

/-- A point of a disjoint union comes from one of its two tagged summands. -/
theorem fibre_add {n d : ℕ} (φ : FibreFormula k m (Fin (n + 1)))
    (ψ : FibreFormula k m (Fin (d + 1))) (a : Fin m → M)
    (v : Fin (max n d + 1) → M) (z : M) :
    (φ.add ψ).fibre a (Fin.snoc v z) ↔
      (∃ x, φ.fibre a (Fin.snoc x z) ∧ v = pad 0 x) ∨
        (∃ y, ψ.fibre a (Fin.snoc y z) ∧ v = pad 1 y) := by
  simp [add, padPhase_fibre]

/-- The phase graph of a product with the affine line, with its coordinate added to the phase. -/
def timesLine {n : ℕ} (φ : FibreFormula k m (Fin (n + 1))) :
    FibreFormula k m (Fin (n + 1 + 1)) :=
  φ.subst (Sum.elim (fun i => .var (.inl i))
    (Fin.lastCases ((Language.ring.lhomWithConstants k).onTerm
      ((Term.var (.inr (Fin.last (n + 1))) : Language.ring.Term (Fin m ⊕ Fin (n + 1 + 1))) +
        -(Term.var (.inr (Fin.last n).castSucc))))
      (fun i => .var (.inr i.castSucc.castSucc))))

/-- In the line product the phase is the old phase plus the last coordinate. -/
theorem fibre_timesLine {n : ℕ} (φ : FibreFormula k m (Fin (n + 1))) (a : Fin m → M)
    (v : Fin (n + 1) → M) (z : M) :
    φ.timesLine.fibre a (Fin.snoc v z) ↔
      φ.fibre a (Fin.snoc (Fin.init v) (z - v (Fin.last n))) := by
  rw [timesLine, fibre, Formula.Realize, BoundedFormula.realize_subst, ← Formula.Realize, fibre]
  apply iff_of_eq
  apply congrArg (fun w => φ.Realize w)
  funext i
  cases i with
  | inl i => rfl
  | inr i =>
    induction i using Fin.lastCases <;>
      simp only [Sum.elim_inr, Fin.lastCases_last, Fin.lastCases_castSucc, Fin.snoc_last,
        Fin.snoc_castSucc, LHom.realize_onTerm, realize_add, realize_neg, Term.realize_var,
        sub_eq_add_neg, Fin.init]

private def snocRelabel {n : ℕ} (f : Fin n → ι) (j : ι)
    (φ : FibreFormula k m (Fin (n + 1))) : FibreFormula k m ι :=
  rename (Fin.lastCases j f) φ

@[simp] private theorem fibre_snocRelabel {n : ℕ} (f : Fin n → ι) (j : ι)
    (φ : FibreFormula k m (Fin (n + 1))) (a : Fin m → M) (v : ι → M) :
    (snocRelabel f j φ).fibre a v ↔ φ.fibre a (Fin.snoc (v ∘ f) (v j)) := by
  rw [snocRelabel, fibre_rename]
  apply iff_of_eq
  apply congrArg (φ.fibre a)
  funext i
  induction i using Fin.lastCases <;> simp

private theorem forall_tuple_sum (P : (ι ⊕ κ → M) → Prop) :
    (∀ v, P v) ↔ ∀ x y, P (Sum.elim x y) := by
  refine ⟨fun h _ _ => h _, fun h v => ?_⟩
  simpa only [Sum.elim_comp_inl_inr] using h (v ∘ Sum.inl) (v ∘ Sum.inr)

/-- At a base tuple, the formula gives at most one phase for each point,
and that phase is zero in the ordinary Grothendieck ring. -/
structure WellFormedAt {n : ℕ} (φ : FibreFormula k m (Fin (n + 1)))
    (e : Bool) (a : Fin m → M) : Prop where
  /-- The phase value is unique at each fibre point. -/
  unique : ∀ v z₁ z₂, φ.fibre a (Fin.snoc v z₁) → φ.fibre a (Fin.snoc v z₂) → z₁ = z₂
  /-- In the ordinary Grothendieck ring the phase vanishes. -/
  zero : e = false → ∀ v z, φ.fibre a (Fin.snoc v z) → z = 0

/-- Disjoint union preserves the phase-graph conditions. -/
theorem WellFormedAt.add [Nontrivial M] {n d : ℕ} {φ : FibreFormula k m (Fin (n + 1))}
    {ψ : FibreFormula k m (Fin (d + 1))} {e : Bool} {a : Fin m → M}
    (hφ : φ.WellFormedAt e a) (hψ : ψ.WellFormedAt e a) : (φ.add ψ).WellFormedAt e a := by
  have hinj {r : ℕ} (h : r ≤ max n d) (t : M) :
      Function.Injective (pad (n := r) (d := max n d) t) := by
    intro x y hxy
    have he := congrArg (fun w => w ∘ (fun i => (Fin.castLE h i).castSucc)) hxy
    simpa only [pad_read] using he
  have htag (x : Fin n → M) (y : Fin d → M) :
      pad (d := max n d) 0 x ≠ pad 1 y := by
    intro h
    have he := congrFun h (Fin.last (max n d))
    exact zero_ne_one (by simpa only [pad, Fin.snoc_last] using he)
  constructor
  · intro v z₁ z₂ h₁ h₂
    rcases (fibre_add φ ψ a v z₁).mp h₁ with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · rcases (fibre_add φ ψ a _ z₂).mp h₂ with ⟨x', hx', he⟩ | ⟨y, _, he⟩
      · have he' := hinj (le_max_left n d) 0 he
        subst x'
        exact hφ.unique x z₁ z₂ hx hx'
      · exact (htag x y he).elim
    · rcases (fibre_add φ ψ a _ z₂).mp h₂ with ⟨x, _, he⟩ | ⟨y', hy', he⟩
      · exact (htag x y he.symm).elim
      · have he' := hinj (le_max_right n d) 1 he
        subst y'
        exact hψ.unique y z₁ z₂ hy hy'
  · intro he v z hz
    rcases (fibre_add φ ψ a v z).mp hz with ⟨x, hx, _⟩ | ⟨y, hy, _⟩
    · exact hφ.zero he x z hx
    · exact hψ.zero he y z hy

/-- The line product of a well-formed exponential phase graph is well formed. -/
theorem WellFormedAt.timesLine {n : ℕ} {φ : FibreFormula k m (Fin (n + 1))}
    {a : Fin m → M} (hφ : φ.WellFormedAt true a) : φ.timesLine.WellFormedAt true a := by
  constructor
  · intro v z₁ z₂ h₁ h₂
    have he := hφ.unique _ _ _ ((fibre_timesLine φ a v z₁).mp h₁)
      ((fibre_timesLine φ a v z₂).mp h₂)
    exact (sub_add_cancel z₁ (v (Fin.last n))).symm.trans
      ((congrArg (fun z => z + v (Fin.last n)) he).trans (sub_add_cancel z₂ (v (Fin.last n))))
  · intro h
    cases h

private def functionFormula {n : ℕ} (φ : FibreFormula k m (Fin (n + 1))) :
    (Language.ring[[k]]).Formula (Fin m) :=
  close
    ((snocRelabel Sum.inl (Sum.inr (Sum.inl (0 : Fin 1))) φ ⊓
      snocRelabel Sum.inl (Sum.inr (Sum.inr (0 : Fin 1))) φ).imp
      (coordEq (Sum.inr (Sum.inl (0 : Fin 1))) (Sum.inr (Sum.inr (0 : Fin 1)))))

/-- The formula saying the phase graph defines a partial function, with zero phase
in the ordinary Grothendieck ring. -/
def wellFormed {n : ℕ} (φ : FibreFormula k m (Fin (n + 1))) (e : Bool) :
    (Language.ring[[k]]).Formula (Fin m) :=
  functionFormula φ ⊓
    (if e then ⊤ else
      close ((snocRelabel Sum.inl (.inr (0 : Fin 1)) φ).imp (coordZero (.inr (0 : Fin 1)))))

/-- The phase-graph validity formula expresses `WellFormedAt`. -/
theorem realize_wellFormed {n : ℕ} (φ : FibreFormula k m (Fin (n + 1))) (e : Bool)
    (a : Fin m → M) : (φ.wellFormed e).Realize a ↔ φ.WellFormedAt e a := by
  have hf : (functionFormula φ).Realize a ↔
      ∀ v z₁ z₂, φ.fibre a (Fin.snoc v z₁) → φ.fibre a (Fin.snoc v z₂) → z₁ = z₂ := by
    simp only [functionFormula, close_realize, fibre_imp, fibre_inf, fibre_snocRelabel,
      fibre_coordEq, forall_tuple_sum, Sum.elim_comp_inl, Sum.elim_inr, Sum.elim_inl, and_imp]
    refine forall_congr' fun v => ⟨fun h z₁ z₂ => h (fun _ => z₁) (fun _ => z₂),
      fun h z₁ z₂ => h (z₁ 0) (z₂ 0)⟩
  have hz : (close ((snocRelabel Sum.inl (.inr (0 : Fin 1)) φ).imp
      (coordZero (.inr (0 : Fin 1))))).Realize a ↔
      ∀ v z, φ.fibre a (Fin.snoc v z) → z = 0 := by
    simp only [close_realize, fibre_imp, fibre_snocRelabel, fibre_coordZero, forall_tuple_sum,
      Sum.elim_comp_inl, Sum.elim_inr]
    exact forall_congr' fun v => ⟨fun h z => h (fun _ => z), fun h z => h (z 0)⟩
  cases e <;> simp only [wellFormed, Formula.realize_inf, hf, Bool.false_eq_true, Bool.true_eq_false,
    ite_false, ite_true, hz, Formula.realize_top, and_true]
  · exact ⟨fun ⟨h, h'⟩ => ⟨h, fun _ => h'⟩, fun h => ⟨h.unique, h.zero rfl⟩⟩
  · exact ⟨fun h => ⟨h, fun h' => (Bool.noConfusion h')⟩, fun h => h.unique⟩

/-- The relation between two phase graphs is a phase-preserving bijection at the given base tuple. -/
structure IsIsoAt {n d : ℕ} (φ : FibreFormula k m (Fin (n + 1)))
    (ψ : FibreFormula k m (Fin (d + 1))) (R : FibreFormula k m (Fin (n + d)))
    (a : Fin m → M) : Prop where
  /-- Each point of the source has one image. -/
  left : ∀ x, (∃ z, φ.fibre a (Fin.snoc x z)) → ∃! y, R.fibre a (Fin.append x y)
  /-- Each point of the target has one preimage. -/
  right : ∀ y, (∃ z, ψ.fibre a (Fin.snoc y z)) → ∃! x, R.fibre a (Fin.append x y)
  /-- Related points belong to the two graphs and have the same phase. -/
  phase : ∀ x y, R.fibre a (Fin.append x y) →
    ∃ z, φ.fibre a (Fin.snoc x z) ∧ ψ.fibre a (Fin.snoc y z)

private def isoLeft {n d : ℕ} (φ : FibreFormula k m (Fin (n + 1)))
    (R : FibreFormula k m (Fin (n + d))) : (Language.ring[[k]]).Formula (Fin m) :=
  close (φ.carrier.imp (exUnique (rename (Fin.append Sum.inl Sum.inr) R)))

private def isoRight {n d : ℕ} (ψ : FibreFormula k m (Fin (d + 1)))
    (R : FibreFormula k m (Fin (n + d))) : (Language.ring[[k]]).Formula (Fin m) :=
  close (ψ.carrier.imp (exUnique (rename (Fin.append Sum.inr Sum.inl) R)))

private def isoPhase {n d : ℕ} (φ : FibreFormula k m (Fin (n + 1)))
    (ψ : FibreFormula k m (Fin (d + 1))) (R : FibreFormula k m (Fin (n + d))) :
    (Language.ring[[k]]).Formula (Fin m) :=
  close (R.imp (ex
    (snocRelabel (Sum.inl ∘ Fin.castAdd d) (.inr (0 : Fin 1)) φ ⊓
      snocRelabel (Sum.inl ∘ Fin.natAdd n) (.inr (0 : Fin 1)) ψ)))

/-- The first-order condition that a relation defines a phase-preserving bijection. -/
def iso {n d : ℕ} (φ : FibreFormula k m (Fin (n + 1)))
    (ψ : FibreFormula k m (Fin (d + 1))) (R : FibreFormula k m (Fin (n + d))) :
    (Language.ring[[k]]).Formula (Fin m) :=
  isoLeft φ R ⊓ (isoRight ψ R ⊓ isoPhase φ ψ R)

/-- The bijection formula expresses `IsIsoAt`. -/
theorem realize_iso {n d : ℕ} (φ : FibreFormula k m (Fin (n + 1)))
    (ψ : FibreFormula k m (Fin (d + 1))) (R : FibreFormula k m (Fin (n + d)))
    (a : Fin m → M) : (φ.iso ψ R).Realize a ↔ φ.IsIsoAt ψ R a := by
  have hl : (isoLeft φ R).Realize a ↔
      ∀ x, (∃ z, φ.fibre a (Fin.snoc x z)) → ∃! y, R.fibre a (Fin.append x y) := by
    simp only [isoLeft, close_realize, fibre_imp, fibre_carrier, fibre_exUnique, fibre_rename]
    have he (x : Fin n → M) (y : Fin d → M) :
        Sum.elim x y ∘ Fin.append Sum.inl Sum.inr = Fin.append x y := by
      funext i
      induction i using Fin.addCases <;> simp
    simp only [he]
  have hr : (isoRight ψ R).Realize a ↔
      ∀ y, (∃ z, ψ.fibre a (Fin.snoc y z)) → ∃! x, R.fibre a (Fin.append x y) := by
    simp only [isoRight, close_realize, fibre_imp, fibre_carrier, fibre_exUnique, fibre_rename]
    have he (x : Fin n → M) (y : Fin d → M) :
        Sum.elim y x ∘ Fin.append Sum.inr Sum.inl = Fin.append x y := by
      funext i
      induction i using Fin.addCases <;> simp
    simp only [he]
  have hp : (isoPhase φ ψ R).Realize a ↔
      ∀ x y, R.fibre a (Fin.append x y) →
        ∃ z, φ.fibre a (Fin.snoc x z) ∧ ψ.fibre a (Fin.snoc y z) := by
    simp only [isoPhase, close_realize, fibre_imp, fibre_ex, fibre_inf, fibre_snocRelabel,
      Function.comp_def, Sum.elim_inl, Sum.elim_inr]
    refine ⟨fun h x y hxy => ?_, fun h v hv => ?_⟩
    · obtain ⟨z, hz⟩ := h _ hxy
      exact ⟨z 0, by simpa only [Fin.append_left, Fin.append_right] using hz⟩
    · obtain ⟨z, hz⟩ := h _ _ (by rwa [Fin.append_castAdd_natAdd])
      exact ⟨fun _ => z, hz⟩
  simp only [iso, Formula.realize_inf, hl, hr, hp]
  exact ⟨fun ⟨l, r, p⟩ => ⟨l, r, p⟩, fun h => ⟨h.left, h.right, h.phase⟩⟩

end FibreFormula

/-- The ambient dimension after adding a common summand and, in the exponential
case, a product with the line. -/
def fibreWitnessDim (e : Bool) (n c s : ℕ) : ℕ :=
  if e then max n (max (s + 1) c + 1) + 1 else max n c + 1

/-- Formulas for the three auxiliary phase graphs and the graph of the bijection in
a witness of equality of two classes. -/
structure FibreWitness (k : Type) (m nA nB : ℕ) (e : Bool) where
  /-- The ambient dimension of the common summand. -/
  cDim : ℕ
  /-- The ambient dimension of the object contributing a negative exponential relation. -/
  nDim : ℕ
  /-- The ambient dimension of the object contributing a positive exponential relation. -/
  pDim : ℕ
  /-- The phase graph of the common summand. -/
  common : FibreFormula k m (Fin (cDim + 1))
  /-- The phase graph of the object contributing a negative exponential relation. -/
  negative : FibreFormula k m (Fin (nDim + 1))
  /-- The phase graph of the object contributing a positive exponential relation. -/
  positive : FibreFormula k m (Fin (pDim + 1))
  /-- The graph of the bijection between the two tagged sums. -/
  bijection : FibreFormula k m (Fin (fibreWitnessDim e nA cDim nDim +
    fibreWitnessDim e nB cDim pDim))

namespace FibreWitness

variable {k M : Type} {m nA nB : ℕ} {e : Bool}

/-- The phase graph for the left side of a cancellation witness. -/
def left (w : FibreWitness k m nA nB e) (φ : FibreFormula k m (Fin (nA + 1))) :
    FibreFormula k m (Fin (fibreWitnessDim e nA w.cDim w.nDim + 1)) := by
  cases e
  · exact φ.add w.common
  · exact φ.add (w.negative.timesLine.add w.common)

/-- The phase graph for the right side of a cancellation witness. -/
def right (w : FibreWitness k m nA nB e) (ψ : FibreFormula k m (Fin (nB + 1))) :
    FibreFormula k m (Fin (fibreWitnessDim e nB w.cDim w.pDim + 1)) := by
  cases e
  · exact ψ.add w.common
  · exact ψ.add (w.positive.timesLine.add w.common)

/-- The formula on the base tuple saying that the data define a cancellation witness. -/
def valid (w : FibreWitness k m nA nB e) (φ : FibreFormula k m (Fin (nA + 1)))
    (ψ : FibreFormula k m (Fin (nB + 1))) : (Language.ring[[k]]).Formula (Fin m) :=
  w.common.wellFormed e ⊓ (w.negative.wellFormed e ⊓ (w.positive.wellFormed e ⊓
    (w.left φ).iso (w.right ψ) w.bijection))

/-- Validity gives the three auxiliary phase conditions and the phase-preserving bijection. -/
theorem realize_valid [CommRing M] [CompatibleRing M] [(Language.ring[[k]]).Structure M]
    [(Language.ring.lhomWithConstants k).IsExpansionOn M] (w : FibreWitness k m nA nB e)
    (φ : FibreFormula k m (Fin (nA + 1))) (ψ : FibreFormula k m (Fin (nB + 1))) (a : Fin m → M) :
    (w.valid φ ψ).Realize a ↔ w.common.WellFormedAt e a ∧ w.negative.WellFormedAt e a ∧
      w.positive.WellFormedAt e a ∧ (w.left φ).IsIsoAt (w.right ψ) w.bijection a := by
  simp only [valid, Formula.realize_inf, FibreFormula.realize_wellFormed, FibreFormula.realize_iso]

end FibreWitness

section PolynomialFormulas

open AlgebraicGeometry Topology

variable {k M : Type} [Field k] [Field M] [Algebra k M] [CompatibleRing M]
  [(Language.ring[[k]]).Structure M] [(Language.ring.lhomWithConstants k).IsExpansionOn M]
  {ι : Type}

private def polynomialEq (p q : MvPolynomial ι k) : (Language.ring[[k]]).Formula ι :=
  (namedPolynomialTerm p).equal (namedPolynomialTerm q)

private theorem polynomialEq_realize (p q : MvPolynomial ι k) (v : ι → M)
    (hc : ∀ c : k, algebraMap k M c = ((Language.ring.con c : (Language.ring[[k]]).Constants) : M)) :
    (polynomialEq p q).Realize v ↔ MvPolynomial.aeval v p = MvPolynomial.aeval v q := by
  simp only [polynomialEq, Formula.realize_equal, namedPolynomialTerm_realize _ M (algebraMap k M) hc,
    MvPolynomial.aeval_def]

private def basicFormula (b : PrimeSpectrum.BasicConstructibleSetData (MvPolynomial ι k)) :
    (Language.ring[[k]]).Formula ι :=
  (polynomialEq b.f 0).not ⊓ Formula.iInf (fun i => polynomialEq (b.g i) 0)

private theorem basicFormula_realize (b : PrimeSpectrum.BasicConstructibleSetData (MvPolynomial ι k))
    (v : ι → M)
    (hc : ∀ c : k, algebraMap k M c = ((Language.ring.con c : (Language.ring[[k]]).Constants) : M)) :
    (basicFormula b).Realize v ↔ tuplePoint (k := k) v ∈ b.toSet := by
  simp only [basicFormula, Formula.realize_inf, Formula.realize_not, Formula.realize_iInf,
    polynomialEq_realize _ _ _ hc, map_zero, PrimeSpectrum.BasicConstructibleSetData.toSet,
    Set.mem_sdiff, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff, Set.range_subset_iff,
    tuplePoint, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  exact and_comm

/-- A ring formula for a constructible subset of affine space, uniform in the extension field. -/
def constructibleFormula (Z : Set (PrimeSpectrum (MvPolynomial ι k))) (hZ : IsConstructible Z) :
    (Language.ring[[k]]).Formula ι :=
  let data := Classical.choose (PrimeSpectrum.exists_constructibleSetData_iff.mpr hZ)
  Formula.iSup (fun b : data => basicFormula b.val)

/-- The formula for a constructible set tests membership of the tuple's scheme point. -/
theorem constructibleFormula_realize (Z : Set (PrimeSpectrum (MvPolynomial ι k))) (hZ : IsConstructible Z)
    (v : ι → M)
    (hc : ∀ c : k, algebraMap k M c = ((Language.ring.con c : (Language.ring[[k]]).Constants) : M)) :
    (constructibleFormula Z hZ).Realize v ↔ tuplePoint (k := k) v ∈ Z := by
  let data := Classical.choose (PrimeSpectrum.exists_constructibleSetData_iff.mpr hZ)
  have hd := Classical.choose_spec (PrimeSpectrum.exists_constructibleSetData_iff.mpr hZ)
  change _ = _ at hd
  simp only [constructibleFormula, Formula.realize_iSup, basicFormula_realize _ _ hc]
  change (∃ b : data, tuplePoint (k := k) v ∈ b.val.toSet) ↔ _
  have hmem : tuplePoint (k := k) v ∈ Z ↔ tuplePoint (k := k) v ∈ data.toSet := by
    rw [hd]
  rw [hmem]
  simp only [PrimeSpectrum.ConstructibleSetData.toSet, Set.mem_iUnion, Subtype.exists]

variable {m n : ℕ}

private def pointCoords : Fin (m + n) → Fin m ⊕ Fin (n + 1) :=
  Fin.append Sum.inl (Sum.inr ∘ Fin.castSucc)

private theorem pointCoords_append (a : Fin m → M) (v : Fin n → M) (z : M) :
    Sum.elim a (Fin.snoc v z) ∘ pointCoords = Fin.append a v := by
  funext i
  induction i using Fin.addCases <;> simp [pointCoords]

/-- The phase graph of a constructible presentation, recorded by a formula with base coordinates. -/
def FibreFormula.ofCons (Z : Set (PrimeSpectrum (MvPolynomial (Fin (m + n)) k)))
    (hZ : IsConstructible Z) (p : MvPolynomial (Fin (m + n)) k) :
    FibreFormula k m (Fin (n + 1)) :=
  (constructibleFormula Z hZ).relabel pointCoords ⊓
    polynomialEq (MvPolynomial.X (.inr (Fin.last n))) (MvPolynomial.rename pointCoords p)

/-- A phase graph from a constructible presentation tests the carrier and its polynomial phase. -/
theorem FibreFormula.fibre_ofCons (Z : Set (PrimeSpectrum (MvPolynomial (Fin (m + n)) k)))
    (hZ : IsConstructible Z) (p : MvPolynomial (Fin (m + n)) k)
    (hc : ∀ c : k, algebraMap k M c = ((Language.ring.con c : (Language.ring[[k]]).Constants) : M))
    (a : Fin m → M) (v : Fin n → M) (z : M) :
    (FibreFormula.ofCons Z hZ p).fibre a (Fin.snoc v z) ↔
      tuplePoint (k := k) (Fin.append a v) ∈ Z ∧ z = MvPolynomial.aeval (Fin.append a v) p := by
  simp only [FibreFormula.ofCons, FibreFormula.fibre, Formula.realize_inf, Formula.realize_relabel,
    polynomialEq_realize _ _ _ hc, MvPolynomial.aeval_X, Sum.elim_inr, Fin.snoc_last,
    MvPolynomial.aeval_rename, pointCoords_append, constructibleFormula_realize _ _ _ hc]

end PolynomialFormulas

section WitnessExtraction

variable {k F M : Type} [Field k] [Field F] [Field M] [Algebra k M] [Algebra F M]
  [CompatibleRing M] [(Language.ring[[k]]).Structure M]
  [(Language.ring.lhomWithConstants k).IsExpansionOn M]
  {m : ℕ} {e : Bool}

private theorem compatibleRing_structure_eq (C C' : CompatibleRing M) :
    C.toStructure = C'.toStructure := by
  apply Language.Structure.ext
  · funext n f v
    change ringFunc n at f
    cases f with
    | add => exact (C.funMap_add v).trans (C'.funMap_add v).symm
    | mul => exact (C.funMap_mul v).trans (C'.funMap_mul v).symm
    | neg => exact (C.funMap_neg v).trans (C'.funMap_neg v).symm
    | zero => exact (C.funMap_zero v).trans (C'.funMap_zero v).symm
    | one => exact (C.funMap_one v).trans (C'.funMap_one v).symm
  · funext n r
    exact Empty.elim r

private theorem exists_fibreFormula_of_rational {ι : Type} (a : Fin m → M)
    (hc : ∀ c : k, algebraMap k M c = ((Language.ring.con c : (Language.ring[[k]]).Constants) : M))
    (hrat : ∀ c : F, ∃ p q : MvPolynomial (Fin m) k, MvPolynomial.aeval a q ≠ 0 ∧
      algebraMap F M c = MvPolynomial.aeval a p / MvPolynomial.aeval a q)
    (X : Set (ι → M)) (hX : FDef F M X) :
    ∃ φ : FibreFormula k m ι, ∀ v, φ.fibre a v ↔ v ∈ X := by
  change @Set.Definable M (Set.range (algebraMap F M)) Language.ring
    (compatibleRingOfRing M).toStructure ι X at hX
  rw [compatibleRing_structure_eq (compatibleRingOfRing M) (inferInstance : CompatibleRing M)] at hX
  obtain ⟨S, hS, hSX⟩ := Set.definable_iff_finitely_definable.mp hX
  let I := ↥(S : Set M)
  obtain ⟨θ, hθ⟩ := Set.definable_iff_exists_formula_sum.mp hSX
  have hr (s : I) : ∃ p q : MvPolynomial (Fin m) k, MvPolynomial.aeval a q ≠ 0 ∧
      s.val = MvPolynomial.aeval a p / MvPolynomial.aeval a q := by
    obtain ⟨c, hcs⟩ := hS s.property
    rw [← hcs]
    exact hrat c
  choose p q hq hp using hr
  let place : I ⊕ ι → (Fin m ⊕ ι) ⊕ I := Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)
  let placeParam (s : I) : Fin m ⊕ Fin 1 → (Fin m ⊕ ι) ⊕ I :=
    Sum.elim (Sum.inl ∘ Sum.inl) (fun _ => Sum.inr s)
  let cond (s : I) := (rationalGraphFormula (p s) (q s)).relabel (placeParam s)
  let body := ((Language.ring.lhomWithConstants k).onFormula θ).relabel place
  refine ⟨((Formula.iInf cond) ⊓ body).iExs I, fun v => ?_⟩
  have hcond (z : I → M) (s : I) :
      (cond s).Realize (Sum.elim (Sum.elim a v) z) ↔ z s = s.val := by
    have hv : Sum.elim (Sum.elim a v) z ∘ placeParam s = Sum.elim a (fun _ => z s) := by
      funext i
      cases i <;> rfl
    simp only [cond]
    rw [Formula.realize_relabel, hv, rationalGraphFormula_realize _ _ M (algebraMap k M) hc]
    change (_ ≠ 0 ∧ _) ↔ _
    rw [hp s]
    exact ⟨fun h => (eq_div_iff (hq s)).mpr h.2, fun h => ⟨hq s, (eq_div_iff (hq s)).mp h⟩⟩
  have hbody (z : I → M) :
      body.Realize (Sum.elim (Sum.elim a v) z) ↔ θ.Realize (Sum.elim z v) := by
    have hv : Sum.elim (Sum.elim a v) z ∘ place = Sum.elim z v := by
      funext i
      cases i <;> rfl
    simp only [body]
    rw [Formula.realize_relabel, hv, LHom.realize_onFormula]
  simp only [FibreFormula.fibre, Formula.realize_iExs, Formula.realize_inf, Formula.realize_iInf,
    hcond, hbody, hθ, Set.mem_ofPred_eq]
  exact ⟨fun ⟨z, hz, ht⟩ => (funext hz : z = Subtype.val) ▸ ht,
    fun h => ⟨Subtype.val, fun _ => rfl, h⟩⟩

namespace FibreFormula

/-- The formula agrees with the phase graph of the specified definable object at the base tuple. -/
def MatchesAt (A : DefObj F M e) (φ : FibreFormula k m (Fin (A.n + 1)))
    (a : Fin m → M) : Prop :=
  ∀ v z, φ.fibre a (Fin.snoc v z) ↔ v ∈ A.carrier ∧ z = A.phase v

private theorem exists_matchesAt (A : DefObj F M e) (a : Fin m → M)
    (hc : ∀ c : k, algebraMap k M c = ((Language.ring.con c : (Language.ring[[k]]).Constants) : M))
    (hrat : ∀ c : F, ∃ p q : MvPolynomial (Fin m) k, MvPolynomial.aeval a q ≠ 0 ∧
      algebraMap F M c = MvPolynomial.aeval a p / MvPolynomial.aeval a q) :
    ∃ φ : FibreFormula k m (Fin (A.n + 1)), MatchesAt A φ a := by
  obtain ⟨φ, hφ⟩ := exists_fibreFormula_of_rational a hc hrat _ A.phase_definable
  refine ⟨φ, fun v z => ?_⟩
  simpa only [Set.mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last] using hφ (Fin.snoc v z)

private theorem MatchesAt.wellFormed {A : DefObj F M e} {φ : FibreFormula k m (Fin (A.n + 1))}
    {a : Fin m → M} (h : MatchesAt A φ a) : φ.WellFormedAt e a :=
  ⟨fun v z₁ z₂ h₁ h₂ => ((h v z₁).mp h₁).2.trans ((h v z₂).mp h₂).2.symm,
    fun he v z hz => ((h v z).mp hz).2.trans (A.phase_zero he v ((h v z).mp hz).1)⟩

private theorem MatchesAt.add {A B : DefObj F M e} {φ : FibreFormula k m (Fin (A.n + 1))}
    {ψ : FibreFormula k m (Fin (B.n + 1))} {a : Fin m → M}
    (hA : MatchesAt A φ a) (hB : MatchesAt B ψ a) :
    MatchesAt (A.add B) (φ.add ψ) a := by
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

private theorem MatchesAt.timesLine {A : DefObj F M true} {φ : FibreFormula k m (Fin (A.n + 1))}
    {a : Fin m → M} (hA : MatchesAt A φ a) :
    MatchesAt A.timesLine φ.timesLine a := by
  intro v z
  rw [fibre_timesLine, hA, sub_eq_iff_eq_add]
  rfl

private theorem isIsoAt_of_iso {A B : DefObj F M e}
    {φ : FibreFormula k m (Fin (A.n + 1))} {ψ : FibreFormula k m (Fin (B.n + 1))}
    {a : Fin m → M} (hA : MatchesAt A φ a) (hB : MatchesAt B ψ a)
    (f : DefObj.Iso A B) (R : FibreFormula k m (Fin (A.n + B.n)))
    (hR : ∀ v, R.fibre a v ↔ ∃ x : A.carrier, v = Fin.append x.val (f.toEquiv x).val) :
    φ.IsIsoAt ψ R a := by
  have hRel (x : Fin A.n → M) (y : Fin B.n → M) :
      R.fibre a (Fin.append x y) ↔ ∃ hx : x ∈ A.carrier, y = (f.toEquiv ⟨x, hx⟩).val := by
    rw [hR]
    constructor
    · rintro ⟨x', hx'⟩
      have hx : x = x'.val := by
        funext i
        simpa only [Fin.append_left] using congrFun hx' (Fin.castAdd B.n i)
      have hy : y = (f.toEquiv x').val := by
        funext i
        simpa only [Fin.append_right] using congrFun hx' (Fin.natAdd A.n i)
      subst x
      exact ⟨x'.property, hy⟩
    · rintro ⟨hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  constructor
  · rintro x ⟨z, hz⟩
    have hx := ((hA x z).mp hz).1
    refine ⟨(f.toEquiv ⟨x, hx⟩).val, (hRel _ _).mpr ⟨hx, rfl⟩, fun y hy => ?_⟩
    exact ((hRel _ _).mp hy).choose_spec
  · rintro y ⟨z, hz⟩
    let y' : B.carrier := ⟨y, ((hB y z).mp hz).1⟩
    let x' := f.toEquiv.symm y'
    refine ⟨x'.val, (hRel _ _).mpr ⟨x'.property, ?_⟩, fun x hx => ?_⟩
    · exact (congrArg Subtype.val (f.toEquiv.apply_symm_apply y')).symm
    · obtain ⟨hm, he⟩ := (hRel _ _).mp hx
      have hsub : f.toEquiv ⟨x, hm⟩ = y' := Subtype.ext he.symm
      exact congrArg Subtype.val (f.toEquiv.eq_symm_apply.mpr hsub)
  · intro x y hxy
    obtain ⟨hx, rfl⟩ := (hRel _ _).mp hxy
    exact ⟨A.phase x, (hA _ _).mpr ⟨hx, rfl⟩,
      (hB _ _).mpr ⟨(f.toEquiv ⟨x, hx⟩).property, (f.phase ⟨x, hx⟩).symm⟩⟩

end FibreFormula

/-- Equality of two definable classes at a tuple is witnessed by formulas over the base field,
provided every coefficient used in the fibre is a rational function of the tuple. -/
theorem FibreWitness.exists_of_cls_eq (a : Fin m → M)
    (hc : ∀ c : k, algebraMap k M c = ((Language.ring.con c : (Language.ring[[k]]).Constants) : M))
    (hrat : ∀ c : F, ∃ p q : MvPolynomial (Fin m) k, MvPolynomial.aeval a q ≠ 0 ∧
      algebraMap F M c = MvPolynomial.aeval a p / MvPolynomial.aeval a q)
    {A B : DefObj F M e} {φ : FibreFormula k m (Fin (A.n + 1))}
    {ψ : FibreFormula k m (Fin (B.n + 1))}
    (hA : FibreFormula.MatchesAt A φ a) (hB : FibreFormula.MatchesAt B ψ a)
    (h : DefRing.cls A = DefRing.cls B) :
    ∃ w : FibreWitness k m A.n B.n e, (w.valid φ ψ).Realize a := by
  obtain ⟨C, hC⟩ := (DefRing.cls_eq_cls_iff A B).mp h
  obtain ⟨γ, hγ⟩ := FibreFormula.exists_matchesAt C a hc hrat
  rcases hC with ⟨he, ⟨f⟩⟩ | ⟨he, S, S', ⟨f⟩⟩
  · subst e
    obtain ⟨R, hR⟩ := exists_fibreFormula_of_rational a hc hrat _ f.graph_definable
    let w : FibreWitness k m A.n B.n false := ⟨C.n, 0, 0, γ, ⊥, ⊥, R⟩
    have hbot : (⊥ : FibreFormula k m (Fin (0 + 1))).WellFormedAt false a := by
      constructor <;> simp [FibreFormula.fibre]
    exact ⟨w, (FibreWitness.realize_valid w φ ψ a).mpr
      ⟨hγ.wellFormed, hbot, hbot, FibreFormula.isIsoAt_of_iso
        (hA.add hγ) (hB.add hγ) f R hR⟩⟩
  · subst e
    obtain ⟨η, hη⟩ := FibreFormula.exists_matchesAt S' a hc hrat
    obtain ⟨ζ, hζ⟩ := FibreFormula.exists_matchesAt S a hc hrat
    obtain ⟨R, hR⟩ := exists_fibreFormula_of_rational a hc hrat _ f.graph_definable
    let w : FibreWitness k m A.n B.n true := ⟨C.n, S'.n, S.n, γ, η, ζ, R⟩
    exact ⟨w, (FibreWitness.realize_valid w φ ψ a).mpr
      ⟨hγ.wellFormed, hη.wellFormed, hζ.wellFormed, FibreFormula.isIsoAt_of_iso
        (hA.add (hη.timesLine.add hγ)) (hB.add (hζ.timesLine.add hγ)) f R hR⟩⟩

end WitnessExtraction

end SpecializingHK.PaperIII.Section4
