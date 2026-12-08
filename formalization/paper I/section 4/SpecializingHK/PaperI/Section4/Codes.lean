import SpecializingHK.PaperI.Section4.Syntax

/-!
# Paper I, Convention 4.2: codes and their total local semantics

Definable sets, functions and objects over `𝕊_ϖ` (or over parameters ranging in a definable set
`B ⊆ VF^p × RV_∞^q`) are given by `L_RV(ϖ)`-formulas. A *code* is such a collection of formulas;
its points in a local field `L ∈ 𝔏` are defined for every `L`, whether or not the formulas define
objects of the expected kind there ("All the quantities attached to `L` below are defined
regardless").

* `PresCode α` is a presentation `(n, τ)` (Lemma 2.2) of a function into `Γ` on tuples indexed by
  `α`: an integer `n ≥ 1` and a formula `τ(s, t)` (`t` of sort `RV`) for the graph of a function into
  `RV`. In `L`, `ω(s) = vrv(t)/n ∈ ℚ` for the unique `t ∈ RV(L)` (`RVLUnit L.carrier = RV_∞(L) \ {∞}`)
  with `L ⊨ τ(s, t)`, and `ω(s) = ∞` if there is no such `t` or more than one (`PresCode.valueL`).
* `FormCode α` is a finite family of presentations, coding the sum `ω = Σ_j ω_j` of the functions
  they present (a sum of `∞` with anything is `∞`), matching Convention 4.2. A single presentation
  is the case `r = 1`; the zero form is `r = 0`. Sums of presentations make the codes of products
  and disjoint unions quantifier-free with the evident formulas.
* `RVCode p q k`: a family over parameters `(b, c) ∈ VF^p × RV_∞^q` of objects `(U, f, ω)` of
  `μRV[k]`, `U ⊆ RV_∞^m`: formulas `dom(b, c; u)` for `U`, `graph(b, c; u; s)` for the graph of
  `f : U → RV^k`, and a form code for `ω`. In `L`, `f(u)` (`RVCode.fL`, via `graphValueL`) is the
  unique tuple `s ∈ RV(L)^k` (`Fin k → RVLUnit L.carrier`) with `L ⊨ graph(b, c; u; s)`;
  if there is none or more than one, the combined weight `RVCode.weightL` is `∞`.
* **Two local uniqueness tests.** The total local evaluators here (`PresCode.valueL`, `graphValueL`,
  `RVCode.fL`, `RVCode.weightL`) test uniqueness *among `RV(L)` / `RV(L)^k` outputs only*
  (`RVLUnit L.carrier`, excluding `∞`), ignoring whether the graph formula also holds at `∞` (or at
  a degenerate tuple in `RV_∞(L)^k` having some coordinate `∞`). By contrast, `RVCode.MapsIntoL`
  (in `Volumes.lean`, the hypothesis for the lift identity (4.3) `volL_lift`) — matching
  `RVCode.IsFamily` and `RVCode.RealizesIn` in `Realize.lean` — tests uniqueness *among all
  `RV_∞(L)^k` tuples (`Fin k → L.RV`, with `∞` allowed)* and requires the unique solution to lie in
  `RV(L)^k`. That stronger test excludes degenerate (`x_i = 0`, `rv(x_i) = ∞`) solutions from the
  lift fibre `(𝕃𝐔)_u(L)` so that `(𝕃𝐔)_u(L) = f(u)^♯(L)` holds on the nose; it implies that
  `RVCode.fL` returns that unique tuple in `RV(L)^k`, and for any quantifier-free definable family
  the two tests agree in all `L` with `p_L` sufficiently large.
* `VFCode p q k`: a family of objects `(A, ω)` of `μVF[k]`, `A ⊆ VF^k × RV_∞^m`: a formula
  `dom(b, c; x, t)` and a form code.
* `IsQF` says that all the formulas of a code are quantifier-free, as Convention 4.2 requires of
  the codes of definable sets and functions.

The codes of objects built from given ones (Convention 4.2, second paragraph) are
`RVCode.lift` (`𝕃𝐔`: `u ∈ U ∧ rv(x) = f(u)`, the latter by substituting `rv(x)` in the graph of
`f`, with form `ω(u)`), `RVCode.one` (`𝟏`) and `RVCode.posR` (`𝐑`).
-/

set_option autoImplicit false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV

namespace SpecializingHK.PaperI.Section4

open SpecializingHK.PaperI.Section2

/-! ## Presentations and forms -/

/-- A presentation `(n, τ)` of a function into `Γ` on tuples indexed by `α`. -/
structure PresCode (α : Type) where
  /-- the integer `n ≥ 1` -/
  n : ℕ
  pos : 0 < n
  /-- the graph `τ(s, t)` of the function into `RV`; `t` is the variable `Sum.inr 0` -/
  graph : LRVpt.Formula (α ⊕ Fin 1)

/-- A form: the sum of finitely many presented functions. -/
structure FormCode (α : Type) where
  r : ℕ
  pres : Fin r → PresCode α

end SpecializingHK.PaperI.Section4

namespace SpecializingHK.PaperI.Section2.PointedLocalField

variable (L : PointedLocalField)

/-- An element of `RV(L) = RV_∞(L) \ {∞}` as a point of the `L_RV`-structure `L.K`. -/
def rvPt (t : RVLUnit L.carrier) : L.K := Sum.inr (some t)

/-- A tuple in `RV_∞(L)^m` as an assignment. -/
def rvAssign {m : ℕ} (u : Fin m → L.RV) : Fin m → L.K := fun j => Sum.inr (u j)

end SpecializingHK.PaperI.Section2.PointedLocalField

namespace SpecializingHK.PaperI.Section4

open SpecializingHK.PaperI.Section2

namespace PresCode

variable {α : Type}

/-- `τ` holds at `(s, t)` in `L`, for `t ∈ RV(L) = RV_∞(L) \ {∞}`. -/
def HoldsL (τ : PresCode α) (L : PointedLocalField) (s : α → L.K) (t : RVLUnit L.carrier) :
    Prop :=
  Holds L.pt τ.graph (Sum.elim s (fun _ => L.rvPt t))

open Classical in
/-- `ω(s) = vrv(t)/n` for the unique `t ∈ RV(L)` (`RVLUnit L.carrier = RV_∞(L) \ {∞}`) with
`L ⊨ τ(s, t)`; `∞` otherwise.

Note: uniqueness is tested *among `RV(L)` elements only* (ignoring whether `τ.graph` also holds
at `t = ∞` in `RV_∞(L)`), in contrast with the all-`RV_∞(L)` uniqueness test (requiring a unique
solution in `RV_∞(L) = L.RV` that lies in `RV(L)`) used in `RVCode.IsFamily`, `RVCode.RealizesIn`,
and `RVCode.MapsIntoL` (`Volumes.lean`). -/
noncomputable def valueL (τ : PresCode α) (L : PointedLocalField) (s : α → L.K) : WithTop ℚ :=
  if h : ∃! t : RVLUnit L.carrier, τ.HoldsL L s t then
    (((vrvZ L.carrier h.choose : ℚ) / (τ.n : ℚ) : ℚ) : WithTop ℚ)
  else ⊤

/-- All the formulas of the presentation are quantifier-free. -/
def IsQF (τ : PresCode α) : Prop := τ.graph.IsQF

/-- Relabel the point variables. -/
def relabel {β : Type} (g : α → β) (τ : PresCode α) : PresCode β :=
  ⟨τ.n, τ.pos, τ.graph.relabel (Sum.map g id)⟩

end PresCode

namespace FormCode

variable {α : Type}

/-- `ω(s) = Σ_j ω_j(s)` in `L` (in `ℚ ∪ {∞}`). -/
noncomputable def valueL (ω : FormCode α) (L : PointedLocalField) (s : α → L.K) : WithTop ℚ :=
  ∑ j, (ω.pres j).valueL L s

/-- All the formulas of the form are quantifier-free. -/
def IsQF (ω : FormCode α) : Prop := ∀ j, (ω.pres j).IsQF

/-- The zero form. -/
def zero : FormCode α := ⟨0, Fin.elim0⟩

/-- Relabel the point variables. -/
def relabel {β : Type} (g : α → β) (ω : FormCode α) : FormCode β :=
  ⟨ω.r, fun j => (ω.pres j).relabel g⟩

end FormCode

/-! ## Graphs of functions into `RV^k` -/

open Classical in
/-- The value `f(s) ∈ RV(L)^k` (`Fin k → RVLUnit L.carrier`) of a function given by its
graph `φ(s, u)`, if it is uniquely determined in `RV(L)^k`.

Note: uniqueness is tested *among `RV(L)^k` tuples only* (`Fin k → RVLUnit L.carrier`, ignoring
whether `φ` also holds at any tuple in `RV_∞(L)^k` (`Fin k → L.RV`) having an `∞` coordinate).
Contrast with `RVCode.MapsIntoL` (in `Volumes.lean`, used for the lift identity `volL_lift`), which
requires a unique solution among *all* `RV_∞(L)^k` tuples (with `∞` allowed) and requires that
unique tuple to lie in `RV(L)^k`, so that no degenerate (`x_i = 0`) points enter the lift fibre. -/
noncomputable def graphValueL {α : Type} {k : ℕ} (φ : LRVpt.Formula (α ⊕ Fin k))
    (L : PointedLocalField) (s : α → L.K) : Option (Fin k → RVLUnit L.carrier) :=
  if h : ∃! u : Fin k → RVLUnit L.carrier, Holds L.pt φ (Sum.elim s (fun i => L.rvPt (u i))) then
    some h.choose
  else none

/-! ## Codes of objects of `μRV[k]` -/

/-- A family, over parameters in `VF^p × RV_∞^q`, of objects `(U, f, ω)` of `μRV[k]` with
`U ⊆ RV_∞^m`. -/
structure RVCode (p q k : ℕ) where
  /-- the number of RV coordinates of `U` -/
  m : ℕ
  /-- `U`: `dom(b, c; u)` -/
  dom : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ Fin m)
  /-- the graph of `f : U → RV^k`: `graph(b, c; u; s)` -/
  graph : LRVpt.Formula (((Fin p ⊕ Fin q) ⊕ Fin m) ⊕ Fin k)
  /-- the form `ω : U → Γ` -/
  form : FormCode ((Fin p ⊕ Fin q) ⊕ Fin m)

namespace RVCode

variable {p q k : ℕ} (U : RVCode p q k) (L : PointedLocalField)

/-- All the formulas of the code are quantifier-free. -/
def IsQF : Prop := U.dom.IsQF ∧ U.graph.IsQF ∧ U.form.IsQF

/-- The assignment of `(b, c; u)`. -/
def assignL (b : Fin p → L.carrier) (c : Fin q → L.RV) (u : Fin U.m → L.RV) :
    (Fin p ⊕ Fin q) ⊕ Fin U.m → L.K :=
  Sum.elim (L.assign b c) (L.rvAssign u)

/-- `U_b(L)`. -/
def pointsL (b : Fin p → L.carrier) (c : Fin q → L.RV) : Set (Fin U.m → L.RV) :=
  {u | Holds L.pt U.dom (U.assignL L b c u)}

/-- `f_b(u)`, if uniquely determined in `RV(L)^k` (`Fin k → RVLUnit L.carrier`, ignoring
any solutions in `RV_∞(L)^k` (`Fin k → L.RV`) with an `∞` coordinate; see `graphValueL` and
contrast with `RVCode.MapsIntoL` in `Volumes.lean`). -/
noncomputable def fL (b : Fin p → L.carrier) (c : Fin q → L.RV) (u : Fin U.m → L.RV) :
    Option (Fin k → RVLUnit L.carrier) :=
  graphValueL U.graph L (U.assignL L b c u)

/-- `ω_b(u)`. -/
noncomputable def formL (b : Fin p → L.carrier) (c : Fin q → L.RV) (u : Fin U.m → L.RV) :
    WithTop ℚ :=
  U.form.valueL L (U.assignL L b c u)

/-- The combined weight `ω_f(u) = ω(u) + Σ_i vrv(f_i(u))` (Definition 2.4), `∞` if `f(u)` or some
presentation of `ω(u)` is not uniquely determined in `RV(L)^k` / `RV(L)` (ignoring any `∞`
solutions; see `PresCode.valueL`, `graphValueL`, and contrast with `RVCode.MapsIntoL` in
`Volumes.lean`, which rules out `∞` solutions as well for the lift identity). -/
noncomputable def weightL (b : Fin p → L.carrier) (c : Fin q → L.RV) (u : Fin U.m → L.RV) :
    WithTop ℚ :=
  match U.fL L b c u with
  | none => ⊤
  | some s => U.formL L b c u + ∑ i, (((vrvZ L.carrier (s i) : ℤ) : ℚ) : WithTop ℚ)

end RVCode

/-! ## Codes of objects of `μVF[k]` -/

/-- A family, over parameters in `VF^p × RV_∞^q`, of objects `(A, ω)` of `μVF[k]` with
`A ⊆ VF^k × RV_∞^m`. -/
structure VFCode (p q k : ℕ) where
  /-- the number of RV coordinates of `A` -/
  m : ℕ
  /-- `A`: `dom(b, c; x, t)` -/
  dom : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin m))
  /-- the form `ω : A → Γ` -/
  form : FormCode ((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin m))

namespace VFCode

variable {p q k : ℕ} (A : VFCode p q k) (L : PointedLocalField)

/-- All the formulas of the code are quantifier-free. -/
def IsQF : Prop := A.dom.IsQF ∧ A.form.IsQF

/-- The assignment of `(b, c; x, t)`. -/
def assignL (b : Fin p → L.carrier) (c : Fin q → L.RV) (x : Fin k → L.carrier)
    (t : Fin A.m → L.RV) : (Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin A.m) → L.K :=
  Sum.elim (L.assign b c) (L.assign x t)

/-- The fibre `(A_b)_t(L) ⊆ L^k`. -/
def fibreL (b : Fin p → L.carrier) (c : Fin q → L.RV) (t : Fin A.m → L.RV) :
    Set (Fin k → L.carrier) :=
  {x | Holds L.pt A.dom (A.assignL L b c x t)}

/-- `ω_b(x, t)`. -/
noncomputable def formL (b : Fin p → L.carrier) (c : Fin q → L.RV) (x : Fin k → L.carrier)
    (t : Fin A.m → L.RV) : WithTop ℚ :=
  A.form.valueL L (A.assignL L b c x t)

end VFCode

/-! ## Constructed codes: `𝟏`, `𝐑` and the lift `𝕃` -/

namespace RVCode

variable {p q : ℕ}

/-- `𝟏 = ({1}, id, 0)`, an object of `μRV[1]` (no parameters are used). -/
def one : RVCode p q 1 where
  m := 1
  dom := Term.equal (Term.var (Sum.inr 0)) PtTerm.rvOne
  graph := Term.equal (Term.var (Sum.inr 0)) (Term.var (Sum.inl (Sum.inr 0)))
  form := FormCode.zero

/-- `𝐑 = (RV^{∘∘}, id, 0)` with `RV^{∘∘} = rv(𝔪 \ 0)`, an object of `μRV[1]`: `u ≠ ∞` and
`val(u) > 0`, that is `1 ≤ u` and not `u ≤ 1` in the RV preorder (which is the paper's order). -/
def posR : RVCode p q 1 where
  m := 1
  dom :=
    ∼(Term.equal (Term.var (Sum.inr 0)) PtTerm.rvZero) ⊓
      (PtTerm.le PtTerm.rvOne (Term.var (Sum.inr 0)) ⊓
        ∼(PtTerm.le (Term.var (Sum.inr 0)) PtTerm.rvOne))
  graph := Term.equal (Term.var (Sum.inr 0)) (Term.var (Sum.inl (Sum.inr 0)))
  form := FormCode.zero

variable {k : ℕ}

/-- The term `rv(x_i)` for the VF point variable `x_i` of a code of an object of `μVF[k]`. -/
def rvVar {m : ℕ} (i : Fin k) :
    LRVpt.Term ((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin m)) :=
  PtTerm.rv (Term.var (Sum.inr (Sum.inl i)))

/-- The lift `𝕃𝐔 = (⋃_{u ∈ U} f(u)^♯ × {u}, 𝕃ω)`, given by the formula `u ∈ U ∧ rv(x) = f(u)`
(the graph of `f` with `rv(x_i)` substituted for its value variables) and the form `ω(u)`. -/
def lift (U : RVCode p q k) : VFCode p q k where
  m := U.m
  dom :=
    U.dom.relabel (Sum.map id (fun j => Sum.inr j)) ⊓
      U.graph.subst (Sum.elim
        (Sum.elim (fun a => Term.var (Sum.inl a)) (fun j => Term.var (Sum.inr (Sum.inr j))))
        (fun i => rvVar (m := U.m) i))
  form := U.form.relabel (Sum.map id (fun j => Sum.inr j))

end RVCode

end SpecializingHK.PaperI.Section4
