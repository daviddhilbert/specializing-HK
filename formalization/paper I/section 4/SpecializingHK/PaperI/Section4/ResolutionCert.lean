import SpecializingHK.PaperI.Section4.FormulaKit
import SpecializingHK.PaperI.Section4.Realize
import SpecializingHK.PaperI.Section4.Volumes
import SpecializingHK.PaperI.Section4.Borel

/-!
# Paper I, Lemma 4.12: certifying the volume of a resolution

The certificate of the proof of Lemma 4.12, as a definition (paper II reuses it):

* `StepCode`, `ChainCode`: a special bijection (Definition 2.7) on sets `⊆ VF^k × RV_∞^m` in codes —
  regularizations `(y, t) ↦ (y, rv(y), t)` and centripetal transformations in the `j`-th VF
  coordinate with a locus `C` and a focus (center) `λ` given by the graph `λ(x, t) = z` — together
  with the code of the image after each step.
* `ResolutionCode`: the codes of an object `𝐀 = (A, ω)` of `μVF[k]` (`A ⊆ VF^k × RV_∞^m`,
  a form code `(n_l, τ_l)_l` for `ω`), a presentation `(n, τ)` of `ω`, and a special bijection on
  `A_0 = 𝕔(A^τ)` up to the last regularization (image `A_s ⊆ VF^k × RV_∞^l`), and of the labels
  `U = A^♭_RV ⊆ RV_∞^{k+l}` of `A^♭ = 𝕔(A_s)`. The code derives `A0`, `tauIndex` (the label
  coordinate that comes from `τ`), `keptIndex` (the label coordinates that come from the RV
  coordinates `(t, τ)` of `A^τ`), `vfCode` (`𝐀`) and `contraction` (`𝐔_T = (U°, f, ω̄)`), with
  `f(u)` the first `k` coordinates, `U°` the labels whose first `k` coordinates lie in `RV`
  (`≠ ∞`), and `ω̄` given by the presentation `(n, π)` where `π` projects onto `tauIndex`.
* `ResolutionCode.cert` (the formula `Θ` of the proof of Lemma 4.12, clauses (1)–(4)):
  (1) `presCert` (the formulas for `τ` and each `τ_l` define functions `A(K) → RV(K)`) and
  `formAgreement` (`(1/n) vrv ∘ τ = Σ_l (1/n_l) vrv ∘ τ_l`, via cleared denominators), with
  `A_0 = 𝕔(A^τ)` built directly into `A0 T` (giving `A_0(K) = {(x, rv(x), t, τ(x, t))}`);
  (2) `regClause`: each regularization step has the image `{(y, rv(y), t) | (y, t) ∈ A_{j-1}(K)}`;
  (3) `centClause`: for each centripetal step in the `i`-th VF coordinate, `focusExists` and
  `focusAgrees` together state that `λ_j` defines a function `pr_ĩ((C_j ∩ A_{j-1})(K)) → VF(K)`,
  and the remaining conjuncts state that the centripetal transformation is injective on `A_{j-1}(K)`
  with image `A_j(K)`;
  (4) `labelsCert`: `A_s(x, t) ↔ U(rv(x), t)`, i.e. `A^♭(K) = ⋃_{u ∈ U(K)} f(u)^♯(K) × {u}` (while
  `U°`, `f` and the presentation `(n, π)` of `ω̄` are built into `ResolutionCode.contraction`).
* `ResolutionCode.volume_eq` (the volume computation, for a general weight `W` of the RV
  coordinates `(t, τ(x, t))` of `A^τ`): if `L ⊨ Θ(b)` then
  `Σ_t ∫_{A_t(L)} W(t, τ(x, t)) dμ_L(x)
  = Σ_{u ∈ U(L), f(u) ∈ RV(L)^k} W(u ∘ keptIndex) q_L^{-Σ vrv f_i(u)}`.
* `ResolutionCode.volL_eq_evL`: `L ⊨ Θ(b)` implies `vol_L(𝐀_b) = ev_L((𝐔_T)_b)`.
The certification at henselian realizations is in `ResolutionExists.lean` and `VolEv.lean`.
-/

set_option autoImplicit false

noncomputable section

open FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal Pointwise
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section3

namespace SpecializingHK.PaperI.Section4

open SpecializingHK.PaperI.Section2

/-! ## Coded special bijections -/

/-- One coded step of a special bijection on sets `⊆ VF^k × RV_∞^m`, with parameter variables `P`. -/
inductive StepCode (P : Type) (k : ℕ) : ℕ → ℕ → Type
  /-- the regularization `(y, t) ↦ (y, rv(y), t)` -/
  | reg (m : ℕ) : StepCode P k m (k + m)
  /-- the centripetal transformation in the VF coordinate `j` with locus `C(x, t)` and focus
  `λ(x, t) = z` (`z` of sort VF) -/
  | cent {m : ℕ} (j : Fin k) (locus : LRVpt.Formula (P ⊕ (Fin k ⊕ Fin m)))
      (focus : LRVpt.Formula (P ⊕ ((Fin k ⊕ Fin m) ⊕ Fin 1))) : StepCode P k m m

/-- A coded chain of steps, each with the code of its image. -/
inductive ChainCode (P : Type) (k : ℕ) : ℕ → ℕ → Type
  | nil (m : ℕ) : ChainCode P k m m
  | cons {m m' l : ℕ} (step : StepCode P k m m') (image : LRVpt.Formula (P ⊕ (Fin k ⊕ Fin m')))
      (rest : ChainCode P k m' l) : ChainCode P k m l

/-! ## Coded resolutions -/

/-- The codes of an object of `μVF[k]`, a presentation of its form, and a resolution of it. -/
structure ResolutionCode (p q k : ℕ) where
  /-- the number of RV coordinates of `A` -/
  m : ℕ
  /-- `A ⊆ VF^k × RV_∞^m` -/
  dom : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin m))
  /-- the form `ω` of `𝐀` -/
  form : FormCode ((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin m))
  /-- the presentation `(n, τ)` of `ω` with respect to which `T` resolves `𝐀` -/
  pres : PresCode ((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin m))
  /-- the number of RV coordinates before the last regularization -/
  l : ℕ
  /-- the special bijection on `A_0 = 𝕔(A^τ) ⊆ VF^k × RV_∞^{k + (m + 1)}` up to the last
  regularization; the RV coordinates of `A_0` are `(rv(x), t, τ(x, t))` -/
  chain : ChainCode (Fin p ⊕ Fin q) k (k + (m + 1)) l
  /-- `U = A^♭_RV ⊆ RV_∞^{k + l}` -/
  labels : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ Fin (k + l))

namespace ResolutionCode

variable {p q k : ℕ}

private abbrev Stage (P : Type) (k m : ℕ) := P ⊕ (Fin k ⊕ Fin m)

private def stepQF {P : Type} {m m' : ℕ} : StepCode P k m m' → Prop
  | .reg _ => True
  | .cent _ C F => C.IsQF ∧ F.IsQF

private def chainQF {P : Type} {m l : ℕ} : ChainCode P k m l → Prop
  | .nil _ => True
  | .cons step image rest => stepQF step ∧ image.IsQF ∧ chainQF rest

/-- All the formulas of the coded resolution are quantifier-free. -/
def IsQF (T : ResolutionCode p q k) : Prop :=
  T.dom.IsQF ∧ T.form.IsQF ∧ T.pres.IsQF ∧ chainQF T.chain ∧ T.labels.IsQF

/-- The code of the object `𝐀 = (A, ω)`. -/
def vfCode (T : ResolutionCode p q k) : VFCode p q k := ⟨T.m, T.dom, T.form⟩

private def stepIndex {P : Type} {m m' : ℕ} : StepCode P k m m' → Fin m → Fin m'
  | .reg _ => Fin.natAdd k
  | .cent .. => id

private def chainIndex {P : Type} {m l : ℕ} : ChainCode P k m l → Fin m → Fin l
  | .nil _ => id
  | .cons step _ rest => chainIndex rest ∘ stepIndex step

/-- The label coordinates that come from the RV coordinates `(t, τ(x, t))` of `A^τ`
(`Fin T.m` for `t`, the last one for `τ`). -/
def keptIndex (T : ResolutionCode p q k) : Fin (T.m + 1) → Fin (k + T.l) :=
  fun j => Fin.natAdd k (chainIndex T.chain (Fin.natAdd k j))

/-- The label coordinate that comes from `τ`. -/
def tauIndex (T : ResolutionCode p q k) : Fin (k + T.l) :=
  T.keptIndex (Fin.last T.m)

private abbrev vfVar {P : Type} {m : ℕ} (i : Fin k) : Stage P k m :=
  Sum.inr (Sum.inl i)

private abbrev rvVar {P : Type} {m : ℕ} (i : Fin m) : Stage P k m :=
  Sum.inr (Sum.inr i)

private def eqVars {α : Type} (x y : α) : LRVpt.Formula α :=
  (Term.var x).equal (Term.var y)

private def nonzero {α : Type} (w : α) : LRVpt.Formula α :=
  ∼((Term.var w).equal PtTerm.rvZero)

/-- The contraction `𝐔_T = (U°, f, ω̄)`: `U° = {u ∈ U | u_i ≠ ∞ for i < k}`, `f(u) = (u_i)_{i < k}`,
and `ω̄` given by the presentation `(n, π)` where `π` projects onto `T.tauIndex` (so
`ω̄(u) = vrv(u_{tauIndex})/n`). -/
def contraction (T : ResolutionCode p q k) : RVCode p q k where
  m := k + T.l
  dom := T.labels ⊓ Formula.iInf fun i : Fin k => nonzero (Sum.inr (Fin.castAdd T.l i))
  graph := Formula.iInf fun i : Fin k =>
    eqVars (Sum.inr i) (Sum.inl (Sum.inr (Fin.castAdd T.l i)))
  form := ⟨1, fun _ => ⟨T.pres.n, T.pres.pos,
    eqVars (Sum.inr 0) (Sum.inl (Sum.inr T.tauIndex))⟩⟩

private def stageAt {P α : Type} {m : ℕ} (S : LRVpt.Formula (Stage P k m))
    (a : P → α) (x : Fin k → α) (t : Fin m → α) : LRVpt.Formula α :=
  S.relabel (Sum.elim a (Sum.elim x t))

private def graphAt {P α : Type} {m : ℕ} (G : LRVpt.Formula (Stage P k m ⊕ Fin 1))
    (a : P → α) (x : Fin k → α) (t : Fin m → α) (z : α) : LRVpt.Formula α :=
  G.relabel (Sum.elim (Sum.elim a (Sum.elim x t)) (fun _ => z))

private def rvEquations {P : Type} (m : ℕ) : LRVpt.Formula (Stage P k (k + m)) :=
  Formula.iInf fun i : Fin k =>
    (Term.var (rvVar (Fin.castAdd m i))).equal (PtTerm.rv (Term.var (vfVar i)))

private def A0 (T : ResolutionCode p q k) :
    LRVpt.Formula (Stage (Fin p ⊕ Fin q) k (k + (T.m + 1))) :=
  stageAt T.dom Sum.inl vfVar (fun j => rvVar (Fin.natAdd k (Fin.castSucc j))) ⊓
    rvEquations (T.m + 1) ⊓
    graphAt T.pres.graph Sum.inl vfVar (fun j => rvVar (Fin.natAdd k (Fin.castSucc j)))
      (rvVar (Fin.natAdd k (Fin.last T.m)))

private def lastStage {P : Type} {m l : ℕ} (S : LRVpt.Formula (Stage P k m))
    (chain : ChainCode P k m l) : LRVpt.Formula (Stage P k l) :=
  match chain with
  | .nil _ => S
  | .cons _ image rest => lastStage image rest

private def presCert {P : Type} {m : ℕ} (S : LRVpt.Formula (Stage P k m))
    (τ : PresCode (Stage P k m)) : LRVpt.Formula P :=
  allT (S.imp (exUniqueT (n := 0) (m := 1)
    (nonzero (rvVar 0) ⊓ τ.graph.relabel (Sum.elim Sum.inl (fun _ => rvVar 0)))))

private def commonDen (T : ResolutionCode p q k) : ℕ :=
  T.pres.n * ∏ j, (T.form.pres j).n

private def rvMulTerm {α : Type} (u v : LRVpt.Term α) : LRVpt.Term α :=
  Term.func (Sum.inl Fn.rvMul) ![u, v]

private def rvPowTerm {α : Type} (u : LRVpt.Term α) : ℕ → LRVpt.Term α
  | 0 => PtTerm.rvOne
  | n + 1 => rvMulTerm (rvPowTerm u n) u

private def rvProdTerm {α : Type} : {r : ℕ} → (Fin r → LRVpt.Term α) → LRVpt.Term α
  | 0, _ => PtTerm.rvOne
  | r + 1, f => rvMulTerm (f 0) (rvProdTerm (fun j : Fin r => f j.succ))

private def formAgreement (T : ResolutionCode p q k) : LRVpt.Formula (Fin p ⊕ Fin q) :=
  allT (T.dom.imp (allT (n := 0) (m := T.form.r + 1) (by
    let a : LRVpt.Term (Stage (Stage (Fin p ⊕ Fin q) k T.m) 0 (T.form.r + 1)) :=
      rvProdTerm fun j : Fin T.form.r =>
      rvPowTerm (Term.var (rvVar j.castSucc)) (commonDen T / (T.form.pres j).n)
    let w : Stage (Stage (Fin p ⊕ Fin q) k T.m) 0 (T.form.r + 1) :=
      rvVar (Fin.last T.form.r)
    let d := rvPowTerm (Term.var w) (commonDen T / T.pres.n)
    exact ((Formula.iInf fun j : Fin T.form.r =>
      (T.form.pres j).graph.relabel (Sum.elim Sum.inl (fun _ => rvVar j.castSucc))) ⊓
      T.pres.graph.relabel (Sum.elim Sum.inl (fun _ => w))).imp
        (PtTerm.le a d ⊓ PtTerm.le d a))))

private def regClause {P : Type} {m : ℕ}
    (S : LRVpt.Formula (Stage P k m)) (S' : LRVpt.Formula (Stage P k (k + m))) :
    LRVpt.Formula P :=
  allT (S'.iff (rvEquations m ⊓ stageAt S Sum.inl vfVar (rvVar ∘ Fin.natAdd k)))

private abbrev VFBlock (α : Type) (n : ℕ) := Stage α n 0

private def agreeOff {α : Type} (j : Fin k) (x y : Fin k → α) : LRVpt.Formula α :=
  Formula.iInf fun i : {i : Fin k // i ≠ j} => eqVars (x i) (y i)

private def focusAt {P α : Type} {m : ℕ}
    (F : LRVpt.Formula (P ⊕ ((Fin k ⊕ Fin m) ⊕ Fin 1)))
    (a : P → α) (x : Fin k → α) (t : Fin m → α) (z : α) : LRVpt.Formula α :=
  F.relabel (Sum.elim a (Sum.elim (Sum.elim x t) (fun _ => z)))

private def etaFormula {P α : Type} {m : ℕ}
    (S C : LRVpt.Formula (Stage P k m)) (F : LRVpt.Formula (P ⊕ ((Fin k ⊕ Fin m) ⊕ Fin 1)))
    (j : Fin k) (a : P → α) (x : Fin k → α) (t : Fin m → α) (z : α) (y : Fin k → α) :
    LRVpt.Formula α :=
  stageAt S a x t ⊓
    ((stageAt C a x t ⊓ focusAt F a x t z ⊓
      (Term.var (y j)).equal (PtTerm.vfSub (Term.var (x j)) (Term.var z)) ⊓ agreeOff j x y) ⊔
      (∼(stageAt C a x t) ⊓ (Formula.iInf fun i => eqVars (y i) (x i)) ⊓
        (Term.var z).equal (Term.func (Sum.inl Fn.vfZero) Fin.elim0)))

private def focusExists {P : Type} {m : ℕ} (S C : LRVpt.Formula (Stage P k m))
    (F : LRVpt.Formula (P ⊕ ((Fin k ⊕ Fin m) ⊕ Fin 1))) : LRVpt.Formula P :=
  allT ((S ⊓ C).imp (exUniqueT (n := 1) (m := 0)
    (F.relabel (Sum.elim (Sum.inl ∘ Sum.inl) (Sum.elim (Sum.inl ∘ Sum.inr) vfVar)))))

private def focusAgrees {P : Type} {m : ℕ} (S C : LRVpt.Formula (Stage P k m))
    (F : LRVpt.Formula (P ⊕ ((Fin k ⊕ Fin m) ⊕ Fin 1))) (j : Fin k) : LRVpt.Formula P :=
  allT (allT (n := 1) (m := 0) (allT (n := k + 1) (m := 0) (by
    let old : Stage P k m → VFBlock (VFBlock (Stage P k m) 1) (k + 1) := Sum.inl ∘ Sum.inl
    let a := old ∘ Sum.inl
    let x := old ∘ vfVar
    let t := old ∘ rvVar
    let z : VFBlock (VFBlock (Stage P k m) 1) (k + 1) := Sum.inl (vfVar 0)
    let x' : Fin k → VFBlock (VFBlock (Stage P k m) 1) (k + 1) := vfVar ∘ Fin.castSucc
    let z' : VFBlock (VFBlock (Stage P k m) 1) (k + 1) := vfVar (Fin.last k)
    exact (stageAt S a x t ⊓ stageAt C a x t ⊓ stageAt S a x' t ⊓ stageAt C a x' t ⊓
      agreeOff j x x' ⊓ focusAt F a x t z ⊓ focusAt F a x' t z').imp (eqVars z z'))))

private def etaBlock {P : Type} {m : ℕ} (S C : LRVpt.Formula (Stage P k m))
    (F : LRVpt.Formula (P ⊕ ((Fin k ⊕ Fin m) ⊕ Fin 1))) (j : Fin k) :
    LRVpt.Formula (VFBlock (Stage P k m) (k + 1)) :=
  etaFormula S C F j (Sum.inl ∘ Sum.inl) (vfVar ∘ Fin.castSucc) (Sum.inl ∘ rvVar)
    (vfVar (Fin.last k)) (Sum.inl ∘ vfVar)

private def etaUnique {P : Type} {m : ℕ} (S C : LRVpt.Formula (Stage P k m))
    (F : LRVpt.Formula (P ⊕ ((Fin k ⊕ Fin m) ⊕ Fin 1))) (j : Fin k) : LRVpt.Formula P :=
  allT (allT (n := k + 1) (m := 0) (allT (n := k + 1) (m := 0) (by
    let old : Stage P k m → VFBlock (VFBlock (Stage P k m) (k + 1)) (k + 1) :=
      Sum.inl ∘ Sum.inl
    exact ((etaBlock S C F j).relabel Sum.inl ⊓
      etaFormula S C F j (old ∘ Sum.inl) (vfVar ∘ Fin.castSucc) (old ∘ rvVar)
        (vfVar (Fin.last k)) (old ∘ vfVar)).imp
      (Formula.iInf fun i : Fin k =>
        eqVars (Sum.inl (vfVar i.castSucc)) (vfVar i.castSucc)))))

private def centClause {P : Type} {m : ℕ}
    (S S' C : LRVpt.Formula (Stage P k m)) (F : LRVpt.Formula (P ⊕ ((Fin k ⊕ Fin m) ⊕ Fin 1)))
    (j : Fin k) : LRVpt.Formula P :=
  focusExists S C F ⊓ focusAgrees S C F j ⊓
    allT (allT ((etaBlock S C F j).imp (S'.relabel Sum.inl))) ⊓
    allT (S'.imp (exUniqueT (etaBlock S C F j))) ⊓ etaUnique S C F j

private def chainCert {P : Type} {m l : ℕ} (S : LRVpt.Formula (Stage P k m))
    (chain : ChainCode P k m l) : LRVpt.Formula P :=
  match chain with
  | .nil _ => ⊤
  | .cons step image rest =>
    (match step with
    | .reg _ => regClause S image
    | .cent j C F => centClause S image C F j) ⊓ chainCert image rest

private def substRV {P : Type} {l : ℕ} (U : LRVpt.Formula (P ⊕ Fin (k + l))) :
    LRVpt.Formula (Stage P k l) :=
  U.subst (Sum.elim (Term.var ∘ Sum.inl) (Fin.addCases
    (fun i => PtTerm.rv (Term.var (vfVar i))) (Term.var ∘ rvVar)))

private def labelsCert (T : ResolutionCode p q k) : LRVpt.Formula (Fin p ⊕ Fin q) :=
  allT ((lastStage (A0 T) T.chain).iff (substRV T.labels))

/-- The certificate `Θ` of the proof of Lemma 4.12 (clauses (1)–(4) of the module docstring). -/
def cert (T : ResolutionCode p q k) : LRVpt.Formula (Fin p ⊕ Fin q) :=
  (Formula.iInf fun j => presCert T.dom (T.form.pres j)) ⊓ T.formAgreement ⊓
    presCert T.dom T.pres ⊓ chainCert (A0 T) T.chain ⊓ T.labelsCert

private theorem qfInf {α β : Type} [Finite β] (f : β → LRVpt.Formula α)
    (h : ∀ i, (f i).IsQF) : (Formula.iInf f).IsQF := by
  have fold (xs : List β) : ((xs.map f).foldr (· ⊓ ·) ⊤).IsQF := by
    induction xs with
    | nil => exact BoundedFormula.IsQF.top
    | cons i xs ih => exact (h i).inf ih
  exact fold _

private theorem downInf {α β : Type} [Finite β] (f : β → LRVpt.Formula α)
    (h : ∀ i, Downward (f i)) : Downward (Formula.iInf f) := by
  have fold (xs : List β) : Downward ((xs.map f).foldr (· ⊓ ·) ⊤) := by
    induction xs with
    | nil => exact downward_of_isQF BoundedFormula.IsQF.top
    | cons i xs ih => exact (h i).inf ih
  exact fold _

private theorem qfEq {α : Type} (x y : LRVpt.Term α) : (x.equal y).IsQF :=
  (BoundedFormula.IsAtomic.equal _ _).isQF

private theorem qfSubst {α β : Type} {φ : LRVpt.Formula α} (h : φ.IsQF)
    (f : α → LRVpt.Term β) : (φ.subst f).IsQF := by
  induction h with
  | falsum => exact BoundedFormula.isQF_bot
  | of_isAtomic h =>
    cases h with
    | equal => exact (BoundedFormula.IsAtomic.equal _ _).isQF
    | rel => exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ h₁ h₂ => exact h₁.imp h₂

private theorem qfIff {α : Type} {φ ψ : LRVpt.Formula α} (hφ : φ.IsQF) (hψ : ψ.IsQF) :
    (φ.iff ψ).IsQF := (hφ.imp hψ).inf (hψ.imp hφ)

private theorem A0QF (T : ResolutionCode p q k) (hT : T.IsQF) : (A0 T).IsQF :=
  ((isQF_relabel hT.1 _).inf (qfInf _ fun _ => qfEq _ _)).inf
    (isQF_relabel hT.2.2.1 _)

private theorem presCertDown {P : Type} {m : ℕ} {S : LRVpt.Formula (Stage P k m)}
    {τ : PresCode (Stage P k m)} (hS : S.IsQF) (hτ : τ.IsQF) :
    Downward (presCert S τ) := by
  unfold presCert nonzero
  apply Downward.allT (Downward.imp_of_isQF hS (downward_exUniqueT ?_))
  exact (qfEq _ _).not.inf (isQF_relabel hτ _)

private theorem formAgreementDown (T : ResolutionCode p q k) (hT : T.IsQF) :
    Downward T.formAgreement := by
  unfold formAgreement
  apply Downward.allT (Downward.imp_of_isQF hT.1 (Downward.allT (downward_of_isQF ?_)))
  exact ((qfInf _ fun j => isQF_relabel (hT.2.1 j) _).inf
    (isQF_relabel hT.2.2.1 _)).imp
    ((BoundedFormula.IsAtomic.rel _ _).isQF.inf (BoundedFormula.IsAtomic.rel _ _).isQF)

private theorem etaQF {P α : Type} {m : ℕ} {S C : LRVpt.Formula (Stage P k m)}
    {F : LRVpt.Formula (P ⊕ ((Fin k ⊕ Fin m) ⊕ Fin 1))}
    (hS : S.IsQF) (hC : C.IsQF) (hF : F.IsQF)
    (j : Fin k) (a : P → α) (x : Fin k → α) (t : Fin m → α) (z : α) (y : Fin k → α) :
    (etaFormula S C F j a x t z y).IsQF :=
  (isQF_relabel hS _).inf
    ((((isQF_relabel hC _).inf (isQF_relabel hF _)).inf (qfEq _ _)).inf
      (qfInf _ fun _ => qfEq _ _) |>.sup
      (((isQF_relabel hC _).not.inf (qfInf _ fun _ => qfEq _ _)).inf (qfEq _ _)))

private theorem centDown {P : Type} {m : ℕ} {S S' C : LRVpt.Formula (Stage P k m)}
    {F : LRVpt.Formula (P ⊕ ((Fin k ⊕ Fin m) ⊕ Fin 1))}
    (hS : S.IsQF) (hS' : S'.IsQF) (hC : C.IsQF) (hF : F.IsQF) (j : Fin k) :
    Downward (centClause S S' C F j) := by
  have hb : (etaBlock S C F j).IsQF := etaQF hS hC hF ..
  unfold centClause focusExists focusAgrees etaUnique
  refine (((Downward.inf ?_ ?_).inf ?_).inf ?_).inf ?_
  · exact (Downward.imp_of_isQF (hS.inf hC)
      (downward_exUniqueT (isQF_relabel hF _))).allT
  · apply Downward.allT (Downward.allT (Downward.allT (downward_of_isQF ?_)))
    apply BoundedFormula.IsQF.imp _ (qfEq _ _)
    refine ((((((isQF_relabel hS _).inf (isQF_relabel hC _)).inf
      (isQF_relabel hS _)).inf (isQF_relabel hC _)).inf
      (qfInf _ fun _ => qfEq _ _)).inf (isQF_relabel hF _)).inf (isQF_relabel hF _)
  · exact (downward_of_isQF (hb.imp (isQF_relabel hS' _))).allT.allT
  · exact (Downward.imp_of_isQF hS' (downward_exUniqueT hb)).allT
  · apply Downward.allT (Downward.allT (Downward.allT (downward_of_isQF ?_)))
    exact ((isQF_relabel hb _).inf (etaQF hS hC hF ..)).imp (qfInf _ fun _ => qfEq _ _)

private theorem chainDown {P : Type} {m l : ℕ} (S : LRVpt.Formula (Stage P k m))
    (r : ChainCode P k m l) (hS : S.IsQF) (hr : chainQF r) :
    Downward (chainCert S r) := by
  induction r with
  | nil => exact downward_of_isQF BoundedFormula.IsQF.top
  | cons step image rest ih =>
    obtain ⟨hstep, himage, hrest⟩ := hr
    apply Downward.inf _ (ih image himage hrest)
    cases step with
    | reg => exact (downward_of_isQF
        (qfIff himage ((qfInf _ fun _ => qfEq _ _).inf (isQF_relabel hS _)))).allT
    | cent j C F => exact centDown hS himage hstep.1 hstep.2 j

private theorem lastStageQF {P : Type} {m l : ℕ} (S : LRVpt.Formula (Stage P k m))
    (r : ChainCode P k m l) (hS : S.IsQF) (hr : chainQF r) :
    (lastStage S r).IsQF := by
  induction r with
  | nil => exact hS
  | cons _ image _ ih => exact ih image hr.2.1 hr.2.2

/-- The certificate transfers from `𝕌` to henselian substructures (it is built from
quantifier-free formulas by `⊓`, `allT`, implications with quantifier-free premises and `exUniqueT`
of quantifier-free formulas). -/
theorem downward_cert (T : ResolutionCode p q k) (hT : T.IsQF) : Downward T.cert := by
  unfold cert labelsCert
  exact (((downInf _ (fun j => presCertDown hT.1 (hT.2.1 j))).inf (formAgreementDown T hT)).inf
    (presCertDown hT.1 hT.2.2.1)).inf (chainDown _ _ (A0QF T hT) hT.2.2.2.1) |>.inf
      (downward_of_isQF
        (qfIff (lastStageQF _ _ (A0QF T hT) hT.2.2.2.1)
          (qfSubst hT.2.2.2.2 _))).allT

/-- The value `τ(x, t) ∈ RV_∞(L)` (`∞` if it is not uniquely determined in `RV(L)`). -/
def tauL (T : ResolutionCode p q k) (L : PointedLocalField) (b : Fin p → L.carrier)
    (c : Fin q → L.RV) (x : Fin k → L.carrier) (t : Fin T.m → L.RV) : L.RV := by
  classical
  exact if h : ∃! w, T.pres.HoldsL L (T.vfCode.assignL L b c x t) w then some h.choose
    else none

section LocalSemantics

open ACVFQE.Models.ConcreteValued

variable (L : PointedLocalField)

private theorem holdsInf {α : Type} (φ ψ : LRVpt.Formula α) (a : α → L.K) :
    Holds L.pt (φ ⊓ ψ) a ↔ Holds L.pt φ a ∧ Holds L.pt ψ a :=
  Formula.realize_inf

private theorem holdsSup {α : Type} (φ ψ : LRVpt.Formula α) (a : α → L.K) :
    Holds L.pt (φ ⊔ ψ) a ↔ Holds L.pt φ a ∨ Holds L.pt ψ a :=
  Formula.realize_sup

private theorem holdsNot {α : Type} (φ : LRVpt.Formula α) (a : α → L.K) :
    Holds L.pt (∼φ) a ↔ ¬ Holds L.pt φ a :=
  Formula.realize_not

private theorem holdsImp {α : Type} (φ ψ : LRVpt.Formula α) (a : α → L.K) :
    Holds L.pt (φ.imp ψ) a ↔ (Holds L.pt φ a → Holds L.pt ψ a) :=
  Formula.realize_imp

private theorem holdsIff {α : Type} (φ ψ : LRVpt.Formula α) (a : α → L.K) :
    Holds L.pt (φ.iff ψ) a ↔ (Holds L.pt φ a ↔ Holds L.pt ψ a) :=
  Formula.realize_iff

private theorem holdsBigInf {α β : Type} [Finite β] (f : β → LRVpt.Formula α)
    (a : α → L.K) : Holds L.pt (Formula.iInf f) a ↔ ∀ i, Holds L.pt (f i) a :=
  Formula.realize_iInf

private theorem holdsRelabel {α β : Type} (φ : LRVpt.Formula α) (g : α → β)
    (a : β → L.K) :
    Holds L.pt (φ.relabel g) a ↔ Holds L.pt φ (a ∘ g) :=
  Formula.realize_relabel

private theorem holdsEq {α : Type} (u v : LRVpt.Term α) (a : α → L.K) :
    Holds L.pt (u.equal v) a ↔
      u.realize (M := Pointed L.K L.pt) a = v.realize (M := Pointed L.K L.pt) a :=
  Formula.realize_equal

private theorem holdsVars {α : Type} (x y : α) (a : α → L.K) :
    Holds L.pt (eqVars x y) a ↔ a x = a y := holdsEq L _ _ a

private theorem rvTermVal {α : Type} (a : α → L.K) (u : LRVpt.Term α)
    (x : L.carrier) (h : u.realize (M := Pointed L.K L.pt) a = Sum.inl x) :
    (PtTerm.rv u).realize (M := Pointed L.K L.pt) a = Sum.inr (rvL L.carrier x) := by
  have he := Term.realize_functions_apply₁ (L := LRVpt) (M := Pointed L.K L.pt)
    (f := Sum.inl Fn.rvMap) (t := u) (v := a)
  change (PtTerm.rv u).realize (M := Pointed L.K L.pt) a =
    Section2.Pointed.mk L.pt (iRv (M := L.K) (u.realize (M := Pointed L.K L.pt) a)) at he
  exact he.trans ((congrArg (fun y : Pointed L.K L.pt =>
    Section2.Pointed.mk L.pt (iRv (M := L.K) y)) h).trans (rvMap_eq (vL L.carrier) x))

private theorem holdsNonzero {α : Type} (a : α → L.K) (i : α) (w : L.RV)
    (h : a i = Sum.inr w) : Holds L.pt (nonzero i) a ↔ w ≠ none := by
  rw [nonzero, holdsNot, holdsEq]
  change a i ≠ iRVZero ↔ _
  rw [h, rvZero_eq (vL L.carrier), ne_eq, Sum.inr.injEq]

private abbrev stageHolds {P : Type} {m : ℕ} (S : LRVpt.Formula (Stage P k m))
    (a : P → L.K) (x : Fin k → L.carrier) (t : Fin m → L.RV) : Prop :=
  Holds L.pt S (Sum.elim a (L.assign x t))

private def presGraph {α : Type} (τ : PresCode α) (a : α → L.K) (w : L.RV) : Prop :=
  Holds L.pt τ.graph (Sum.elim a (fun _ => Sum.inr w))

private theorem holdsPresCert {P : Type} {m : ℕ} (S : LRVpt.Formula (Stage P k m))
    (τ : PresCode (Stage P k m)) (a : P → L.K) (h : Holds L.pt (presCert S τ) a)
    (x : Fin k → L.carrier) (t : Fin m → L.RV) (hx : stageHolds L S a x t) :
    ∃! w, τ.HoldsL L (Sum.elim a (L.assign x t)) w := by
  simp only [presCert, PointedLocalField.holds_allT, holdsImp,
    PointedLocalField.holds_exUniqueT] at h
  let A := Sum.elim a (L.assign x t)
  have pred (xt : (Fin 0 → L.carrier) × (Fin 1 → L.RV)) :
      Holds L.pt (nonzero (rvVar 0) ⊓ τ.graph.relabel (Sum.elim Sum.inl (fun _ => rvVar 0)))
        (Sum.elim A (L.assign xt.1 xt.2)) ↔
      xt.2 0 ≠ none ∧ presGraph L τ A (xt.2 0) := by
    rw [holdsInf, holdsRelabel, presGraph]
    refine and_congr (holdsNonzero L _ _ (xt.2 0) rfl) (Iff.of_eq ?_)
    apply congrArg (Holds L.pt τ.graph)
    funext i
    cases i <;> rfl
  obtain ⟨xt, hh, hu⟩ := h x t hx
  obtain ⟨hw, hg⟩ := (pred xt).mp hh
  cases he : xt.2 0 with
  | none => exact (hw he).elim
  | some w =>
    refine ⟨w, ?_, ?_⟩
    · change presGraph L τ A (some w)
      rwa [he] at hg
    · intro w' hw'
      have hv := hu (xt.1, fun _ => some w')
        ((pred _).mpr ⟨Option.some_ne_none _, hw'⟩)
      exact Option.some.inj ((congrArg (fun y => y.2 (0 : Fin 1)) hv).trans he)

private theorem certParts (T : ResolutionCode p q k) (a : (Fin p ⊕ Fin q) → L.K)
    (h : Holds L.pt T.cert a) :
    ((((∀ j, Holds L.pt (presCert T.dom (T.form.pres j)) a) ∧
      Holds L.pt T.formAgreement a) ∧ Holds L.pt (presCert T.dom T.pres) a) ∧
      Holds L.pt (chainCert (A0 T) T.chain) a) ∧ Holds L.pt (labelsCert T) a := by
  simpa only [cert, holdsInf, holdsBigInf] using h

private theorem vrvMul (u v : L.RV) :
    vrv L.carrier (RVCalc.rvMul (vL L.carrier) u v) = vrv L.carrier u + vrv L.carrier v := by
  cases u <;> cases v <;>
    simp only [RVCalc.rvMul, vrv, WithTop.top_add, WithTop.add_top, vrvZ_mul, WithTop.coe_add]

private theorem vrvOne : vrv L.carrier (some 1) = 0 := by
  have h := vrvZ_rv (L := L.carrier) one_ne_zero (rv_one (vL L.carrier))
  simp only [ordZ_one] at h
  exact congrArg (fun n : ℤ => (n : WithTop ℤ)) h

private theorem vrvOfValEq (u v : L.RV)
    (h : RVCalc.vrv (vL L.carrier) u = RVCalc.vrv (vL L.carrier) v) :
    vrv L.carrier u = vrv L.carrier v := by
  cases u with
  | none =>
    cases v with
    | none => rfl
    | some v =>
      obtain ⟨y, hy, hrv⟩ := RVCalc.rv_surjective (vL L.carrier) v
      rw [← hrv, RVCalc.vrv_rv] at h
      exact (((vL L.carrier).ne_zero_iff.mpr hy) h.symm).elim
  | some u =>
    obtain ⟨x, hx, hux⟩ := RVCalc.rv_surjective (vL L.carrier) u
    cases v with
    | none =>
      rw [← hux, RVCalc.vrv_rv] at h
      exact (((vL L.carrier).ne_zero_iff.mpr hx) h).elim
    | some v =>
      obtain ⟨y, hy, hvy⟩ := RVCalc.rv_surjective (vL L.carrier) v
      rw [← hux, ← hvy, RVCalc.vrv_rv, RVCalc.vrv_rv] at h
      change (vrvZ L.carrier u : WithTop ℤ) = (vrvZ L.carrier v : WithTop ℤ)
      rw [vrvZ_rv hx hux, vrvZ_rv hy hvy, (vL_eq_iff hx hy).mp h]

private theorem realizeRvMul {α : Type} (a : α → L.K) (u v : LRVpt.Term α) (r s : L.RV)
    (hu : u.realize (M := Pointed L.K L.pt) a = Sum.inr r)
    (hv : v.realize (M := Pointed L.K L.pt) a = Sum.inr s) :
    (rvMulTerm u v).realize (M := Pointed L.K L.pt) a =
      Sum.inr (RVCalc.rvMul (vL L.carrier) r s) := by
  have h := Term.realize_functions_apply₂ (L := LRVpt) (M := Pointed L.K L.pt)
    (f := Sum.inl Fn.rvMul) (t₁ := u) (t₂ := v) (v := a)
  change (rvMulTerm u v).realize (M := Pointed L.K L.pt) a =
    Section2.Pointed.mk L.pt (iRVMul (M := L.K) (u.realize (M := Pointed L.K L.pt) a)
      (v.realize (M := Pointed L.K L.pt) a)) at h
  exact h.trans ((congrArg₂ (fun x y : Pointed L.K L.pt =>
    Section2.Pointed.mk L.pt (iRVMul (M := L.K) x y)) hu hv).trans (rvMul_eq (vL L.carrier) r s))

private theorem realizeRvPow {α : Type} (a : α → L.K) (u : LRVpt.Term α) (r : L.RV)
    (hu : u.realize (M := Pointed L.K L.pt) a = Sum.inr r) (n : ℕ) :
    ∃ s : L.RV, (rvPowTerm u n).realize (M := Pointed L.K L.pt) a = Sum.inr s ∧
      vrv L.carrier s = n • vrv L.carrier r := by
  induction n with
  | zero =>
    exact ⟨some 1, rvOne_eq (vL L.carrier), by rw [zero_nsmul, vrvOne]⟩
  | succ n ih =>
    obtain ⟨s, hs, hsord⟩ := ih
    exact ⟨_, realizeRvMul L a _ _ s r hs hu, by rw [vrvMul, hsord, succ_nsmul]⟩

private theorem realizeRvProd {α : Type} (a : α → L.K) {r : ℕ}
    (f : Fin r → LRVpt.Term α) (s : Fin r → L.RV)
    (hf : ∀ i, (f i).realize (M := Pointed L.K L.pt) a = Sum.inr (s i)) :
    ∃ v : L.RV, (rvProdTerm f).realize (M := Pointed L.K L.pt) a = Sum.inr v ∧
      vrv L.carrier v = ∑ i, vrv L.carrier (s i) := by
  induction r with
  | zero => exact ⟨some 1, rvOne_eq (vL L.carrier), by rw [Fin.sum_univ_zero, vrvOne]⟩
  | succ r ih =>
    obtain ⟨v, hv, hord⟩ := ih (f ∘ Fin.succ) (s ∘ Fin.succ) (fun i => hf i.succ)
    exact ⟨_, realizeRvMul L a _ _ _ v (hf 0) hv, by
      rw [vrvMul, hord, Fin.sum_univ_succ]; rfl⟩

private theorem holdsLe {α : Type} (a : α → L.K) (u v : LRVpt.Term α) (r s : L.RV)
    (hu : u.realize (M := Pointed L.K L.pt) a = Sum.inr r)
    (hv : v.realize (M := Pointed L.K L.pt) a = Sum.inr s) :
    Holds L.pt (PtTerm.le u v) a ↔
      RVCalc.vrv (vL L.carrier) s ≤ RVCalc.vrv (vL L.carrier) r := by
  have h : Holds L.pt (PtTerm.le u v) a ↔
      iLe (M := L.K) (u.realize (M := Pointed L.K L.pt) a)
        (v.realize (M := Pointed L.K L.pt) a) :=
    Formula.realize_rel₂ (L := LRVpt) (M := Pointed L.K L.pt)
      (R := Sum.inl Rel.rvLe) (t₁ := u) (t₂ := v) (v := a)
  exact h.trans ((Iff.of_eq (congrArg₂ (fun x y : Pointed L.K L.pt => iLe (M := L.K) x y)
    hu hv)).trans (le_inr (vL L.carrier) r s))

private theorem holdsAgreement (T : ResolutionCode p q k) (a : (Fin p ⊕ Fin q) → L.K)
    (h : Holds L.pt T.formAgreement a) (x : Fin k → L.carrier) (t : Fin T.m → L.RV)
    (hx : stageHolds L T.dom a x t) (v : Fin T.form.r → L.RV) (w : L.RV)
    (hv : ∀ j, presGraph L (T.form.pres j) (Sum.elim a (L.assign x t)) (v j))
    (hw : presGraph L T.pres (Sum.elim a (L.assign x t)) w) :
    (∑ j, (commonDen T / (T.form.pres j).n) • vrv L.carrier (v j)) =
      (commonDen T / T.pres.n) • vrv L.carrier w := by
  let A := Sum.elim a (L.assign x t)
  let u : Fin (T.form.r + 1) → L.RV := Fin.snoc v w
  let a' := Sum.elim A (L.assign (Fin.elim0 : Fin 0 → L.carrier) u)
  let f (j : Fin T.form.r) :
      LRVpt.Term (Stage (Stage (Fin p ⊕ Fin q) k T.m) 0 (T.form.r + 1)) :=
    rvPowTerm (Term.var (rvVar j.castSucc)) (commonDen T / (T.form.pres j).n)
  let d : LRVpt.Term (Stage (Stage (Fin p ⊕ Fin q) k T.m) 0 (T.form.r + 1)) :=
    rvPowTerm (Term.var (rvVar (Fin.last T.form.r))) (commonDen T / T.pres.n)
  have fu (j : Fin T.form.r) :
      (Term.var (rvVar j.castSucc) : LRVpt.Term _).realize (M := Pointed L.K L.pt) a' =
        Sum.inr (v j) := congrArg Sum.inr (Fin.snoc_castSucc ..)
  have fw :
      (Term.var (rvVar (Fin.last T.form.r)) : LRVpt.Term _).realize (M := Pointed L.K L.pt) a' =
        Sum.inr w := congrArg Sum.inr (Fin.snoc_last ..)
  choose s hs hord using fun j =>
    realizeRvPow L a' (Term.var (rvVar j.castSucc)) (v j) (fu j)
      (commonDen T / (T.form.pres j).n)
  obtain ⟨r, hr, hrord⟩ := realizeRvProd L a' f s hs
  obtain ⟨e, he, heord⟩ := realizeRvPow L a' (Term.var (rvVar (Fin.last T.form.r))) w fw
    (commonDen T / T.pres.n)
  simp only [formAgreement, PointedLocalField.holds_allT, holdsImp, holdsInf,
    holdsBigInf, holdsRelabel] at h
  have hv' (j : Fin T.form.r) :
      a' ∘ Sum.elim Sum.inl (fun _ : Fin 1 => rvVar j.castSucc) =
        Sum.elim A (fun _ => Sum.inr (v j)) :=
    funext fun i => Sum.casesOn i (fun _ => rfl) (fun _ => fu j)
  have hw' : a' ∘ Sum.elim Sum.inl (fun _ : Fin 1 => rvVar (Fin.last T.form.r)) =
      Sum.elim A (fun _ => Sum.inr w) :=
    funext fun i => Sum.casesOn i (fun _ => rfl) (fun _ => fw)
  obtain ⟨hle, hge⟩ := h x t hx Fin.elim0 u
    ⟨fun j => (hv' j).symm ▸ hv j, hw'.symm ▸ hw⟩
  have hval := vrvOfValEq L r e
    (le_antisymm ((holdsLe L a' d (rvProdTerm f) e r he hr).mp hge)
      ((holdsLe L a' (rvProdTerm f) d r e hr he).mp hle))
  rw [hrord, heord] at hval
  simpa only [hord] using hval

private theorem commonDenPos (T : ResolutionCode p q k) : 0 < commonDen T :=
  Nat.mul_pos T.pres.pos (Finset.prod_pos fun j _ => (T.form.pres j).pos)

private theorem presDvd (T : ResolutionCode p q k) : T.pres.n ∣ commonDen T :=
  dvd_mul_right _ _

private theorem formDvd (T : ResolutionCode p q k) (j : Fin T.form.r) :
    (T.form.pres j).n ∣ commonDen T :=
  dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _

private theorem chosenPres (T : ResolutionCode p q k) (a : (Fin p ⊕ Fin q) → L.K)
    (h : Holds L.pt T.cert a) (x : Fin k → L.carrier) (t : Fin T.m → L.RV)
    (hx : stageHolds L T.dom a x t) :
    ∃! w : RVLUnit L.carrier, T.pres.HoldsL L (Sum.elim a (L.assign x t)) w :=
  holdsPresCert L T.dom T.pres a (certParts L T a h).1.1.2 x t hx

private theorem chosenForm (T : ResolutionCode p q k) (a : (Fin p ⊕ Fin q) → L.K)
    (h : Holds L.pt T.cert a) (x : Fin k → L.carrier) (t : Fin T.m → L.RV)
    (hx : stageHolds L T.dom a x t) (j : Fin T.form.r) :
    ∃! w : RVLUnit L.carrier, (T.form.pres j).HoldsL L (Sum.elim a (L.assign x t)) w :=
  holdsPresCert L T.dom (T.form.pres j) a ((certParts L T a h).1.1.1.1 j) x t hx

private theorem presGraph_iff (T : ResolutionCode p q k) (b : Fin p → L.carrier)
    (c : Fin q → L.RV) (h : L.HoldsAt T.cert b c)
    (x : Fin k → L.carrier) (t : Fin T.m → L.RV)
    (hx : stageHolds L T.dom (L.assign b c) x t) (w : L.RV) :
    presGraph L T.pres (T.vfCode.assignL L b c x t) w ↔ w = T.tauL L b c x t := by
  classical
  have he := chosenPres L T (L.assign b c) h x t hx
  change presGraph L T.pres (Sum.elim (L.assign b c) (L.assign x t)) w ↔
    w = (if he' : ∃! w, T.pres.HoldsL L (Sum.elim (L.assign b c) (L.assign x t)) w then
      some he'.choose else none)
  rw [dite_eq_left he]
  cases w with
  | some w =>
    exact ⟨fun hw => congrArg some (he.choose_spec.2 w hw),
      fun hw => (Option.some.inj hw).symm ▸ he.choose_spec.1⟩
  | none =>
    -- The finite outputs of the form force the presentation output to have finite order.
    refine iff_of_false (fun hw => ?_) (Ne.symm (Option.some_ne_none _))
    let a := L.assign b c
    let u (j : Fin T.form.r) := (chosenForm L T a h x t hx j).choose
    have hv := holdsAgreement L T a (certParts L T a h).1.1.1.2 x t hx
      (fun j => some (u j)) none (fun j => (chosenForm L T a h x t hx j).choose_spec.1) hw
    have hpos : 0 < commonDen T / T.pres.n :=
      Nat.div_pos (Nat.le_of_dvd (commonDenPos T) (presDvd T)) T.pres.pos
    have htop (n : ℕ) (hn : 0 < n) : n • (⊤ : WithTop ℤ) = ⊤ := by
      cases n with
      | zero => exact (Nat.not_lt_zero _ hn).elim
      | succ n => rw [succ_nsmul, WithTop.add_top]
    rw [show vrv L.carrier none = ⊤ from rfl, htop _ hpos] at hv
    let f (j : Fin T.form.r) := (commonDen T / (T.form.pres j).n) • vrvZ L.carrier (u j)
    have hcast : (∑ j, (commonDen T / (T.form.pres j).n) • vrv L.carrier (some (u j))) =
        ((∑ j, f j : ℤ) : WithTop ℤ) := by
      rw [WithTop.coe_sum]
      exact Finset.sum_congr rfl fun j _ => (WithTop.coe_nsmul ..).symm
    exact WithTop.coe_ne_top (hcast.symm.trans hv)

end LocalSemantics

section StageVolumes

variable (L : PointedLocalField) (b : Fin p → L.carrier) (c : Fin q → L.RV)

private theorem countableRV : Countable L.RV := by
  let F (s : RVLUnit L.carrier) := rvL L.carrier ⁻¹' {some s}
  have hd : Pairwise (fun s t => Disjoint (F s) (F t)) := by
    intro s t h
    exact Set.disjoint_left.mpr fun x hx hy => h (Option.some.inj (hx.symm.trans hy))
  have hc := Measure.countable_meas_pos_of_disjoint_iUnion (μ := haar L.carrier)
    (fun s => measurableSet_rvL_fibre L.carrier (some s)) hd
  have hq : (Section2.q L.carrier : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_one.trans (one_lt_q L.carrier)).ne'
  have hpos (s : RVLUnit L.carrier) : 0 < haar L.carrier (F s) := by
    change 0 < haar L.carrier (rvL L.carrier ⁻¹' {some s})
    rw [haar_rvL_fibre]
    exact ENNReal.zpow_pos hq (ENNReal.natCast_ne_top _) _
  let : Countable (RVLUnit L.carrier) :=
    Set.countable_univ_iff.mp ((Set.eq_univ_of_forall hpos) ▸ hc)
  exact inferInstanceAs (Countable (Option (RVLUnit L.carrier)))

private abbrev stageFibre {m : ℕ} (S : LRVpt.Formula (Stage (Fin p ⊕ Fin q) k m))
    (t : Fin m → L.RV) : Set (Fin k → L.carrier) :=
  {x | stageHolds L S (L.assign b c) x t}

private def stageMass {m d : ℕ} (S : LRVpt.Formula (Stage (Fin p ⊕ Fin q) k m))
    (i : Fin d → Fin m) (W : (Fin d → L.RV) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' t : Fin m → L.RV, W (t ∘ i) * haarPi L.carrier k (stageFibre L b c S t)

private theorem partitionIntegral {X I : Type} [MeasurableSpace X] [Countable I]
    (μ : Measure X) (S : Set X) (F : I → Set X) (f : X → I) (w : I → ℝ≥0∞)
    (hm : ∀ i, MeasurableSet (F i)) (hF : ∀ i x, x ∈ F i ↔ x ∈ S ∧ f x = i) :
    ∫⁻ x in S, w (f x) ∂μ = ∑' i, w i * μ (F i) := by
  have hcov : S = ⋃ i, F i := by
    ext x
    exact ⟨fun hx => Set.mem_iUnion.mpr ⟨f x, (hF _ _).mpr ⟨hx, rfl⟩⟩,
      fun hx => let ⟨i, hi⟩ := Set.mem_iUnion.mp hx; ((hF i x).mp hi).1⟩
  have hd : Pairwise (fun i j => Disjoint (F i) (F j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun x hx hy =>
      hij (((hF i x).mp hx).2.symm.trans ((hF j x).mp hy).2)
  calc
    _ = ∫⁻ x in ⋃ i, F i, w (f x) ∂μ := by rw [← hcov]
    _ = ∑' i, ∫⁻ x in F i, w (f x) ∂μ := lintegral_iUnion hm hd _
    _ = _ := tsum_congr fun i => by
      rw [setLIntegral_congr_fun (hm i) (g := fun _ => w i)
        (fun x hx => congrArg w ((hF i x).mp hx).2), setLIntegral_const]

private theorem holdsRVEquations {P : Type} {m : ℕ} (a : P → L.K)
    (x : Fin k → L.carrier) (t : Fin (k + m) → L.RV) :
    stageHolds L (rvEquations m) a x t ↔ ∀ i, t (Fin.castAdd m i) = rvL L.carrier (x i) := by
  simp only [rvEquations, holdsBigInf, holdsEq]
  apply forall_congr'
  intro i
  rw [rvTermVal L _ _ (x i) rfl]
  exact ⟨Sum.inr.inj, congrArg Sum.inr⟩

private theorem holdsReg {m : ℕ} (S : LRVpt.Formula (Stage (Fin p ⊕ Fin q) k m))
    (S' : LRVpt.Formula (Stage (Fin p ⊕ Fin q) k (k + m)))
    (h : L.HoldsAt (regClause S S') b c) (x : Fin k → L.carrier)
    (s : Fin k → L.RV) (t : Fin m → L.RV) :
    x ∈ stageFibre L b c S' (Fin.append s t) ↔
      x ∈ stageFibre L b c S t ∧ (fun i => rvL L.carrier (x i)) = s := by
  let a := L.assign b c
  let h' := (PointedLocalField.holds_allT L _ a).mp h x (Fin.append s t)
  simp only [holdsIff, holdsInf, holdsRVEquations, Fin.append_left, stageAt, holdsRelabel] at h'
  have ha : Sum.elim a (L.assign x (Fin.append s t)) ∘
      Sum.elim Sum.inl (Sum.elim vfVar (rvVar ∘ Fin.natAdd k)) =
      Sum.elim a (L.assign x t) := by
    funext i
    rcases i with i | (i | i)
    · rfl
    · rfl
    · exact congrArg Sum.inr (Fin.append_right s t i)
  rw [ha] at h'
  exact h'.trans ⟨fun ⟨hs, hx⟩ => ⟨hx, (funext hs).symm⟩,
    fun ⟨hx, hs⟩ => ⟨fun i => congrFun hs.symm i, hx⟩⟩

private theorem regMass {m d : ℕ} (S : LRVpt.Formula (Stage (Fin p ⊕ Fin q) k m))
    (S' : LRVpt.Formula (Stage (Fin p ⊕ Fin q) k (k + m)))
    (h : L.HoldsAt (regClause S S') b c) (hS' : S'.IsQF)
    (i : Fin d → Fin m) (W : (Fin d → L.RV) → ℝ≥0∞) :
    stageMass L b c S i W = stageMass L b c S' (Fin.natAdd k ∘ i) W := by
  let : Countable L.RV := countableRV L
  unfold stageMass
  let e : ((Fin m → L.RV) × (Fin k → L.RV)) ≃ (Fin (k + m) → L.RV) :=
    (Equiv.prodComm _ _).trans (Fin.appendEquiv k m)
  rw [← e.tsum_eq, ENNReal.tsum_prod']
  apply tsum_congr
  intro t
  have he (s : Fin k → L.RV) : e (t, s) = Fin.append s t := rfl
  have hw (s : Fin k → L.RV) : Fin.append s t ∘ (Fin.natAdd k ∘ i) = t ∘ i :=
    funext fun j => Fin.append_right s t (i j)
  simp only [he, hw]
  rw [← setLIntegral_const]
  exact partitionIntegral (haarPi L.carrier k) (stageFibre L b c S t)
    (fun s => stageFibre L b c S' (Fin.append s t)) (fun x j => rvL L.carrier (x j))
    (fun _ => W (t ∘ i)) (fun s => borel L S' hS' b c _) (fun s x => holdsReg L b c S S' h x s t)

private theorem holdsA0 (T : ResolutionCode p q k) (h : L.HoldsAt T.cert b c)
    (x : Fin k → L.carrier) (s : Fin k → L.RV) (t : Fin T.m → L.RV) (w : L.RV) :
    x ∈ stageFibre L b c (A0 T) (Fin.append s (Fin.snoc t w)) ↔
      x ∈ T.vfCode.fibreL L b c t ∧
        ((fun i => rvL L.carrier (x i)), T.tauL L b c x t) = (s, w) := by
  let a := L.assign b c
  let A := Sum.elim a (L.assign x (Fin.append s (Fin.snoc t w)))
  have ha : A ∘ Sum.elim Sum.inl (Sum.elim vfVar
      (fun j => rvVar (Fin.natAdd k (Fin.castSucc j)))) = Sum.elim a (L.assign x t) := by
    funext i
    rcases i with i | (i | i)
    · rfl
    · rfl
    · change Sum.inr (Fin.append s (Fin.snoc t w) (Fin.natAdd k i.castSucc)) = Sum.inr (t i)
      rw [Fin.append_right, Fin.snoc_castSucc]
  have hw : A (rvVar (Fin.natAdd k (Fin.last T.m))) = Sum.inr w := by
    change Sum.inr (Fin.append s (Fin.snoc t w) (Fin.natAdd k (Fin.last T.m))) = Sum.inr w
    rw [Fin.append_right, Fin.snoc_last]
  change Holds L.pt (A0 T) A ↔ _
  rw [A0, holdsInf, holdsInf]
  have hrel (S : LRVpt.Formula (Stage (Fin p ⊕ Fin q) k T.m)) :
      Holds L.pt (stageAt S Sum.inl vfVar
        (fun j => rvVar (Fin.natAdd k (Fin.castSucc j)))) A ↔ stageHolds L S a x t := by
    rw [stageAt, holdsRelabel, ha]
  rw [hrel]
  have hp : Holds L.pt (graphAt T.pres.graph Sum.inl vfVar
      (fun j => rvVar (Fin.natAdd k (Fin.castSucc j))) (rvVar (Fin.natAdd k (Fin.last T.m)))) A ↔
      presGraph L T.pres (Sum.elim a (L.assign x t)) w := by
    rw [graphAt, holdsRelabel, presGraph]
    apply Iff.of_eq
    apply congrArg (Holds L.pt T.pres.graph)
    exact funext (fun i => Sum.casesOn i (congrFun ha) (fun _ => hw))
  rw [hp]
  change (stageHolds L T.dom a x t ∧
    stageHolds L (rvEquations (T.m + 1)) a x (Fin.append s (Fin.snoc t w))) ∧ _ ↔ _
  simp only [holdsRVEquations, Fin.append_left, and_assoc]
  refine and_congr_right fun hx => ?_
  change (_ ∧ presGraph L T.pres (T.vfCode.assignL L b c x t) w) ↔ _
  rw [presGraph_iff L T b c h x t hx, Prod.mk.injEq]
  exact and_congr ⟨fun hh => (funext hh).symm, fun hh i => congrFun hh.symm i⟩ eq_comm

private def initialIndexEquiv (m : ℕ) :
    ((Fin m → L.RV) × ((Fin k → L.RV) × L.RV)) ≃ (Fin (k + (m + 1)) → L.RV) where
  toFun a := Fin.append a.2.1 (Fin.snoc a.1 a.2.2)
  invFun u := (fun i => u (Fin.natAdd k i.castSucc),
    (fun i => u (Fin.castAdd (m + 1) i), u (Fin.natAdd k (Fin.last m))))
  left_inv a := by simp only [Fin.append_right, Fin.append_left, Fin.snoc_castSucc, Fin.snoc_last]
  right_inv u := by
    change Fin.append (fun i => u (Fin.castAdd (m + 1) i))
      (Fin.snoc (fun i => u (Fin.natAdd k i.castSucc)) (u (Fin.natAdd k (Fin.last m)))) = u
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]
    · rw [Fin.append_right]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last]
      · rw [Fin.snoc_castSucc]

private theorem initialMass (T : ResolutionCode p q k) (hT : T.IsQF) (h : L.HoldsAt T.cert b c)
    (W : (Fin (T.m + 1) → L.RV) → ℝ≥0∞) :
    (∑' t : Fin T.m → L.RV, ∫⁻ x in T.vfCode.fibreL L b c t,
      W (Fin.snoc t (T.tauL L b c x t)) ∂haarPi L.carrier k) =
      stageMass L b c (A0 T) (Fin.natAdd k) W := by
  let : Countable L.RV := countableRV L
  unfold stageMass
  rw [← (initialIndexEquiv (k := k) L T.m).tsum_eq, ENNReal.tsum_prod']
  apply tsum_congr
  intro t
  let F (s : (Fin k → L.RV) × L.RV) := stageFibre L b c (A0 T) (Fin.append s.1 (Fin.snoc t s.2))
  have hw (s : (Fin k → L.RV) × L.RV) :
      initialIndexEquiv L T.m (t, s) ∘ Fin.natAdd k = Fin.snoc t s.2 :=
    funext fun i => Fin.append_right s.1 (Fin.snoc t s.2) i
  simp only [hw]
  exact partitionIntegral (haarPi L.carrier k) (T.vfCode.fibreL L b c t) F
    (fun x => ((fun i => rvL L.carrier (x i)), T.tauL L b c x t))
    (fun s => W (Fin.snoc t s.2)) (fun s => borel L (A0 T) (A0QF T hT) b c _)
    (fun s x => holdsA0 L b c T h x s.1 t s.2)

private def focusHolds {P : Type} {m : ℕ}
    (F : LRVpt.Formula (P ⊕ ((Fin k ⊕ Fin m) ⊕ Fin 1))) (a : P → L.K)
    (x : Fin k → L.carrier) (t : Fin m → L.RV) (z : L.carrier) : Prop :=
  Holds L.pt F (Sum.elim a (Sum.elim (L.assign x t) (fun _ => Sum.inl z)))

private def Eta {P : Type} {m : ℕ} (S C : LRVpt.Formula (Stage P k m))
    (F : LRVpt.Formula (P ⊕ ((Fin k ⊕ Fin m) ⊕ Fin 1))) (j : Fin k) (a : P → L.K)
    (x : Fin k → L.carrier) (t : Fin m → L.RV) (z : L.carrier) (y : Fin k → L.carrier) : Prop :=
  stageHolds L S a x t ∧
    ((stageHolds L C a x t ∧ focusHolds L F a x t z ∧ y j = x j - z ∧
      ∀ i : Fin k, i ≠ j → x i = y i) ∨ (¬ stageHolds L C a x t ∧ y = x ∧ z = 0))

private theorem vfSubVal {α : Type} (a : α → L.K) (u v : α) (x y : L.carrier)
    (hu : a u = Sum.inl x) (hv : a v = Sum.inl y) :
    (PtTerm.vfSub (Term.var u) (Term.var v)).realize (M := Pointed L.K L.pt) a =
      Sum.inl (x - y) := by
  let neg : LRVpt.Term α := Term.func (Sum.inl Fn.vfNeg) ![Term.var v]
  have hn := Term.realize_functions_apply₁ (L := LRVpt) (M := Pointed L.K L.pt)
    (f := Sum.inl Fn.vfNeg) (t := Term.var v) (v := a)
  change neg.realize (M := Pointed L.K L.pt) a =
    Section2.Pointed.mk L.pt (iVFNeg (M := L.K) (a v)) at hn
  have hn' : neg.realize (M := Pointed L.K L.pt) a = (Sum.inl (-y) : L.K) :=
    hn.trans ((congrArg (fun r => Section2.Pointed.mk L.pt (iVFNeg (M := L.K) r)) hv).trans
      (ACVFQE.Models.ConcreteValued.vfNeg_eq (vL L.carrier) y))
  have h := Term.realize_functions_apply₂ (L := LRVpt) (M := Pointed L.K L.pt)
    (f := Sum.inl Fn.vfAdd) (t₁ := Term.var u) (t₂ := neg) (v := a)
  change (PtTerm.vfSub (Term.var u) (Term.var v)).realize (M := Pointed L.K L.pt) a =
    Section2.Pointed.mk L.pt (iVFAdd (M := L.K) (a u)
      (neg.realize (M := Pointed L.K L.pt) a)) at h
  exact h.trans ((congrArg₂ (fun r s => Section2.Pointed.mk L.pt (iVFAdd (M := L.K) r s))
    hu hn').trans (by
      rw [sub_eq_add_neg]
      exact ACVFQE.Models.ConcreteValued.vfAdd_eq (vL L.carrier) x (-y)))

private theorem holdsStageAt {P α : Type} {m : ℕ} (S : LRVpt.Formula (Stage P k m))
    (a : P → α) (x : Fin k → α) (t : Fin m → α) (u : α → L.K)
    (a' : P → L.K) (x' : Fin k → L.carrier) (t' : Fin m → L.RV)
    (ha : ∀ i, u (a i) = a' i) (hx : ∀ i, u (x i) = Sum.inl (x' i))
    (ht : ∀ i, u (t i) = Sum.inr (t' i)) :
    Holds L.pt (stageAt S a x t) u ↔ stageHolds L S a' x' t' := by
  rw [stageAt, holdsRelabel]
  apply Iff.of_eq
  apply congrArg (Holds L.pt S)
  funext i
  rcases i with i | (i | i)
  · exact ha i
  · exact hx i
  · exact ht i

private theorem holdsFocusAt {P α : Type} {m : ℕ}
    (F : LRVpt.Formula (P ⊕ ((Fin k ⊕ Fin m) ⊕ Fin 1)))
    (a : P → α) (x : Fin k → α) (t : Fin m → α) (z : α) (u : α → L.K)
    (a' : P → L.K) (x' : Fin k → L.carrier) (t' : Fin m → L.RV) (z' : L.carrier)
    (ha : ∀ i, u (a i) = a' i) (hx : ∀ i, u (x i) = Sum.inl (x' i))
    (ht : ∀ i, u (t i) = Sum.inr (t' i)) (hz : u z = Sum.inl z') :
    Holds L.pt (focusAt F a x t z) u ↔ focusHolds L F a' x' t' z' := by
  rw [focusAt, holdsRelabel, focusHolds]
  apply Iff.of_eq
  apply congrArg (Holds L.pt F)
  funext i
  rcases i with i | ((i | i) | i)
  · exact ha i
  · exact hx i
  · exact ht i
  · exact hz

private theorem holdsEta {P α : Type} {m : ℕ} (S C : LRVpt.Formula (Stage P k m))
    (F : LRVpt.Formula (P ⊕ ((Fin k ⊕ Fin m) ⊕ Fin 1))) (j : Fin k)
    (a : P → α) (x : Fin k → α) (t : Fin m → α) (z : α) (y : Fin k → α) (u : α → L.K)
    (a' : P → L.K) (x' : Fin k → L.carrier) (t' : Fin m → L.RV) (z' : L.carrier)
    (y' : Fin k → L.carrier)
    (ha : ∀ i, u (a i) = a' i) (hx : ∀ i, u (x i) = Sum.inl (x' i))
    (ht : ∀ i, u (t i) = Sum.inr (t' i)) (hz : u z = Sum.inl z')
    (hy : ∀ i, u (y i) = Sum.inl (y' i)) :
    Holds L.pt (etaFormula S C F j a x t z y) u ↔ Eta L S C F j a' x' t' z' y' := by
  have hsub : Holds L.pt ((Term.var (y j)).equal
      (PtTerm.vfSub (Term.var (x j)) (Term.var z))) u ↔ y' j = x' j - z' := by
    rw [holdsEq, vfSubVal L u _ _ _ _ (hx j) hz]
    change u (y j) = Sum.inl (x' j - z') ↔ _
    rw [hy, Sum.inl.injEq]
  have hzero : Holds L.pt ((Term.var z).equal (Term.func (Sum.inl Fn.vfZero) Fin.elim0)) u ↔
      z' = 0 := by
    rw [holdsEq]
    change u z = SpecialTransformations.Milestone0.Transfer.iVFZero ↔ _
    rw [hz, ACVFQE.Models.ConcreteValued.vfZero_eq (vL L.carrier), Sum.inl.injEq]
  simp only [etaFormula, Eta, holdsInf, holdsSup, holdsNot, holdsStageAt L S a x t u a' x' t'
    ha hx ht, holdsStageAt L C a x t u a' x' t' ha hx ht,
    holdsFocusAt L F a x t z u a' x' t' z' ha hx ht hz, agreeOff, holdsBigInf, holdsVars,
    hx, hy, Sum.inl.injEq, hsub, hzero, and_assoc]
  exact and_congr_right fun _ => or_congr
    (and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      Subtype.forall)
    (and_congr_right fun _ => and_congr ⟨funext, congrFun⟩ Iff.rfl)

private theorem holdsEtaBlock {P : Type} {m : ℕ} (S C : LRVpt.Formula (Stage P k m))
    (F : LRVpt.Formula (P ⊕ ((Fin k ⊕ Fin m) ⊕ Fin 1))) (j : Fin k) (a : P → L.K)
    (y : Fin k → L.carrier) (t : Fin m → L.RV) (v : Fin (k + 1) → L.carrier)
    (e : Fin 0 → L.RV) :
    Holds L.pt (etaBlock S C F j) (Sum.elim (Sum.elim a (L.assign y t)) (L.assign v e)) ↔
      Eta L S C F j a (v ∘ Fin.castSucc) t (v (Fin.last k)) y :=
  holdsEta L S C F j _ _ _ _ _ _ a _ t _ _
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl (fun _ => rfl)

private theorem etaBlockSnoc {P : Type} {m : ℕ} (S C : LRVpt.Formula (Stage P k m))
    (F : LRVpt.Formula (P ⊕ ((Fin k ⊕ Fin m) ⊕ Fin 1))) (j : Fin k) (a : P → L.K)
    (x y : Fin k → L.carrier) (t : Fin m → L.RV) (z : L.carrier) :
    Holds L.pt (etaBlock S C F j)
      (Sum.elim (Sum.elim a (L.assign y t)) (L.assign (Fin.snoc x z) Fin.elim0)) ↔
      Eta L S C F j a x t z y := by
  rw [holdsEtaBlock, Fin.snoc_last]
  have hx : Fin.snoc x z ∘ Fin.castSucc = x := by
    funext i
    exact Fin.snoc_castSucc (α := fun _ => L.carrier) z x i
  rw [hx]

private theorem holdsCent {P : Type} {m : ℕ} (S S' C : LRVpt.Formula (Stage P k m))
    (F : LRVpt.Formula (P ⊕ ((Fin k ⊕ Fin m) ⊕ Fin 1))) (j : Fin k) (a : P → L.K)
    (h : Holds L.pt (centClause S S' C F j) a) (t : Fin m → L.RV) :
    (∀ x, stageHolds L S a x t → stageHolds L C a x t → ∃ z, focusHolds L F a x t z) ∧
    (∀ x x' z z', stageHolds L S a x t → stageHolds L C a x t →
      stageHolds L S a x' t → stageHolds L C a x' t →
      (∀ i : Fin k, i ≠ j → x i = x' i) →
      focusHolds L F a x t z → focusHolds L F a x' t z' → z = z') ∧
    (∀ x z y, Eta L S C F j a x t z y → stageHolds L S' a y t) ∧
    (∀ y, stageHolds L S' a y t → ∃ x z, Eta L S C F j a x t z y) ∧
    (∀ x x' z z' y, Eta L S C F j a x t z y → Eta L S C F j a x' t z' y → x = x') := by
  simp only [centClause, holdsInf] at h
  obtain ⟨⟨⟨⟨hF, hA⟩, hImg⟩, hPre⟩, hInj⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx hc
    simp only [focusExists, PointedLocalField.holds_allT, holdsImp, holdsInf,
      PointedLocalField.holds_exUniqueT, holdsRelabel] at hF
    obtain ⟨v, hv, _⟩ := hF x t ⟨hx, hc⟩
    refine ⟨v.1 0, ?_⟩
    have he :
        Sum.elim (Sum.elim a (L.assign x t)) (L.assign v.1 v.2) ∘
          Sum.elim (Sum.inl ∘ Sum.inl) (Sum.elim (Sum.inl ∘ Sum.inr) vfVar) =
          Sum.elim a (Sum.elim (L.assign x t) (fun _ => Sum.inl (v.1 0))) := by
      funext i
      rcases i with i | ((i | i) | i)
      · rfl
      · rfl
      · rfl
      · rw [Fin.eq_zero i]
        rfl
    change Holds L.pt F _
    rwa [he] at hv
  · intro x x' z z' hx hc hx' hc' hOff hz hz'
    simp only [focusAgrees, PointedLocalField.holds_allT, holdsImp, holdsInf] at hA
    let v : Fin (k + 1) → L.carrier := Fin.snoc x' z'
    let u := Sum.elim (Sum.elim (Sum.elim a (L.assign x t))
      (L.assign (fun _ : Fin 1 => z) (Fin.elim0 : Fin 0 → L.RV))) (L.assign v Fin.elim0)
    have hv (i : Fin k) : u (vfVar i.castSucc) = Sum.inl (x' i) :=
      congrArg Sum.inl (Fin.snoc_castSucc (α := fun _ => L.carrier) z' x' i)
    have hl : u (vfVar (Fin.last k)) = Sum.inl z' :=
      congrArg Sum.inl (Fin.snoc_last (α := fun _ => L.carrier) z' x')
    have he := hA x t (fun _ => z) Fin.elim0 v Fin.elim0
      ⟨⟨⟨⟨⟨⟨(holdsStageAt L S _ _ _ u a x t
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)).mpr hx,
        (holdsStageAt L C _ _ _ u a x t (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)).mpr hc⟩,
        (holdsStageAt L S _ _ _ u a x' t (fun _ => rfl) hv (fun _ => rfl)).mpr hx'⟩,
        (holdsStageAt L C _ _ _ u a x' t (fun _ => rfl) hv (fun _ => rfl)).mpr hc'⟩,
        (holdsBigInf L _ u).mpr fun i => (holdsVars L _ _ u).mpr
          ((congrArg Sum.inl (hOff i i.property)).trans (hv i).symm)⟩,
        (holdsFocusAt L F _ _ _ _ u a x t z (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl).mpr
          hz⟩, (holdsFocusAt L F _ _ _ _ u a x' t z'
            (fun _ => rfl) hv (fun _ => rfl) hl).mpr hz'⟩
    exact Sum.inl.inj (((holdsVars L _ _ u).mp he).trans hl)
  · intro x z y he
    simp only [PointedLocalField.holds_allT, holdsImp, holdsRelabel] at hImg
    have hh := hImg y t (Fin.snoc x z) Fin.elim0 ((etaBlockSnoc L S C F j a x y t z).mpr he)
    exact hh
  · intro y hy
    simp only [PointedLocalField.holds_allT, holdsImp, PointedLocalField.holds_exUniqueT] at hPre
    obtain ⟨v, hv, _⟩ := hPre y t hy
    exact ⟨_, _, (holdsEtaBlock L S C F j a y t v.1 v.2).mp hv⟩
  · intro x x' z z' y hx hx'
    simp only [etaUnique, PointedLocalField.holds_allT, holdsImp, holdsInf, holdsRelabel,
      holdsBigInf, holdsVars] at hInj
    let v : Fin (k + 1) → L.carrier := Fin.snoc x z
    let v' : Fin (k + 1) → L.carrier := Fin.snoc x' z'
    let u := Sum.elim (Sum.elim (Sum.elim a (L.assign y t))
      (L.assign v (Fin.elim0 : Fin 0 → L.RV))) (L.assign v' Fin.elim0)
    have hh : Holds L.pt (etaBlock S C F j) (u ∘ Sum.inl) := by
      exact (etaBlockSnoc L S C F j a x y t z).mpr hx
    have hv (i : Fin k) : u (vfVar i.castSucc) = Sum.inl (x' i) :=
      congrArg Sum.inl (Fin.snoc_castSucc (α := fun _ => L.carrier) z' x' i)
    have hl : u (vfVar (Fin.last k)) = Sum.inl z' :=
      congrArg Sum.inl (Fin.snoc_last (α := fun _ => L.carrier) z' x')
    have he := hInj y t v Fin.elim0 v' Fin.elim0
      ⟨hh, (holdsEta L S C F j _ _ _ _ _ u a x' t z' y
        (fun _ => rfl) hv (fun _ => rfl) hl (fun _ => rfl)).mpr hx'⟩
    exact funext fun i => Sum.inl.inj
      ((congrArg Sum.inl (Fin.snoc_castSucc (α := fun _ => L.carrier) z x i).symm).trans
        ((he i).trans (hv i)))

private theorem haarPi_eq_of_sections {n : ℕ} (j : Fin (n + 1))
    (E F : Set (Fin (n + 1) → L.carrier)) (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : ∀ u : Fin n → L.carrier,
      haar L.carrier ((fun s => j.insertNth s u) ⁻¹' E) =
        haar L.carrier ((fun s => j.insertNth s u) ⁻¹' F)) :
    haarPi L.carrier (n + 1) E = haarPi L.carrier (n + 1) F := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => L.carrier) j
  have he : MeasurePreserving e.symm
      ((haar L.carrier).prod (haarPi L.carrier n)) (haarPi L.carrier (n + 1)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => haar L.carrier) j).symm e
  rw [← he.measure_preimage hE.nullMeasurableSet, ← he.measure_preimage hF.nullMeasurableSet,
    Measure.prod_apply_symm (e.symm.measurable hE), Measure.prod_apply_symm (e.symm.measurable hF)]
  exact lintegral_congr fun u => h u

private theorem centFibreMass {n : ℕ} (j : Fin (n + 1)) (S C B : Set (Fin (n + 1) → L.carrier))
    (hS : MeasurableSet S) (hC : MeasurableSet C) (hB : MeasurableSet B)
    (F : (Fin (n + 1) → L.carrier) → L.carrier → Prop)
    (G : (Fin (n + 1) → L.carrier) → L.carrier → (Fin (n + 1) → L.carrier) → Prop)
    (hG : ∀ x z y, G x z y ↔ x ∈ S ∧
      ((x ∈ C ∧ F x z ∧ y j = x j - z ∧ ∀ i, i ≠ j → x i = y i) ∨
        (x ∉ C ∧ y = x ∧ z = 0)))
    (hF : ∀ x ∈ S, x ∈ C → ∃ z, F x z)
    (hA : ∀ x x' z z', x ∈ S → x ∈ C → x' ∈ S → x' ∈ C →
      (∀ i, i ≠ j → x i = x' i) → F x z → F x' z' → z = z')
    (hImg : ∀ x z y, G x z y → y ∈ B) (hPre : ∀ y ∈ B, ∃ x z, G x z y)
    (hInj : ∀ x x' z z' y, G x z y → G x' z' y → x = x') :
    haarPi L.carrier (n + 1) S = haarPi L.carrier (n + 1) B := by
  classical
  let E := S ∩ C
  let D := S \ C
  -- Injectivity identifies the image of the locus as a measurable difference.
  let R := B \ D
  have hD : MeasurableSet D := hS.diff hC
  have hDB : D ⊆ B := fun y hy => hImg y 0 y ((hG ..).mpr ⟨hy.1, Or.inr ⟨hy.2, rfl, rfl⟩⟩)
  have hR (y : Fin (n + 1) → L.carrier) :
      y ∈ R ↔ ∃ x ∈ E, ∃ z, F x z ∧ y j = x j - z ∧ ∀ i, i ≠ j → x i = y i := by
    constructor
    · intro hy
      obtain ⟨x, z, hx⟩ := hPre y hy.1
      rcases (hG ..).mp hx with ⟨hxS, hc | hc⟩
      · exact ⟨x, ⟨hxS, hc.1⟩, z, hc.2⟩
      · exact (hy.2 (hc.2.1.symm ▸ (show x ∈ D from ⟨hxS, hc.1⟩))).elim
    · rintro ⟨x, hx, z, hFz, hj, ho⟩
      have hxG := (hG x z y).mpr ⟨hx.1, Or.inl ⟨hx.2, hFz, hj, ho⟩⟩
      refine ⟨hImg x z y hxG, fun hy => hy.2 ?_⟩
      have hyG := (hG y 0 y).mpr ⟨hy.1, Or.inr ⟨hy.2, rfl, rfl⟩⟩
      exact hInj x y z 0 y hxG hyG ▸ hx.2
  have hh : haarPi L.carrier (n + 1) E = haarPi L.carrier (n + 1) R := by
    apply haarPi_eq_of_sections L j E R (hS.inter hC) (hB.diff hD)
    intro u
    let e : L.carrier → Fin (n + 1) → L.carrier := fun s => j.insertNth s u
    have hSame (s : L.carrier) : e s j = s :=
      Fin.insertNth_apply_same (α := fun _ => L.carrier) j s u
    have hOff (s r : L.carrier) (i : Fin (n + 1)) (hi : i ≠ j) : e s i = e r i := by
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hi
      dsimp only [e]
      rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
    have hsrc (s : L.carrier) :
        e s ∈ R ↔ ∃ r, e r ∈ E ∧ ∃ z, F (e r) z ∧ s = r - z := by
      rw [hR]
      constructor
      · rintro ⟨x, hx, z, hz, hj, ho⟩
        have he : x = e (x j) := Fin.eq_insertNth_iff.mpr
          ⟨rfl, funext fun i => (ho _ (Fin.succAbove_ne j i)).trans
            (Fin.insertNth_apply_succAbove (α := fun _ => L.carrier) j s u i)⟩
        have heS : s = x j - z := (hSame s).symm.trans hj
        exact ⟨x j, he ▸ hx, z, he ▸ hz, heS⟩
      · rintro ⟨r, hr, z, hz, hs⟩
        exact ⟨e r, hr, z, hz, by rw [hSame, hSame, hs], hOff r s⟩
    change haar L.carrier (e ⁻¹' E) = haar L.carrier (e ⁻¹' R)
    by_cases h : ∃ r, e r ∈ E
    · obtain ⟨r₀, hr₀⟩ := h
      obtain ⟨z₀, hz₀⟩ := hF (e r₀) hr₀.1 hr₀.2
      have hz (r : L.carrier) (hr : e r ∈ E) (z : L.carrier) (hz' : F (e r) z) :
          z = z₀ := hA _ _ z z₀ hr.1 hr.2 hr₀.1 hr₀.2 (hOff r r₀) hz' hz₀
      have heq : e ⁻¹' R = (-z₀) +ᵥ (e ⁻¹' E) := by
        ext s
        rw [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add]
        change e s ∈ R ↔ e (z₀ + s) ∈ E
        rw [hsrc]
        constructor
        · rintro ⟨r, hr, z, hzr, rfl⟩
          rw [hz r hr z hzr, sub_eq_add_neg, ← add_assoc, add_comm z₀ r,
            add_assoc, add_neg_cancel, add_zero]
          exact hr
        · intro hs
          obtain ⟨z, hzs⟩ := hF _ hs.1 hs.2
          refine ⟨z₀ + s, hs, z, hzs, ?_⟩
          rw [hz _ hs z hzs, add_comm z₀ s, add_sub_cancel_right]
      rw [heq, haar_vadd]
    · have he : e ⁻¹' E = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun r hr => h ⟨r, hr⟩
      have hf : e ⁻¹' R = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun r hr => by
        obtain ⟨s, hs, _⟩ := (hsrc r).mp hr
        exact h ⟨s, hs⟩
      rw [he, hf]
  have hSE : S = E ∪ D := (Set.inter_union_sdiff S C).symm
  have hBR : B = R ∪ D := Set.sdiff_union_of_subset hDB |>.symm
  have hdE : Disjoint E D := Set.disjoint_left.mpr fun _ hx hy => hy.2 hx.2
  have hdR : Disjoint R D := Set.disjoint_sdiff_left
  rw [hSE, hBR, measure_union hdE hD, measure_union hdR hD, hh]

private theorem centMass {m d : ℕ}
    (S S' C : LRVpt.Formula (Stage (Fin p ⊕ Fin q) k m))
    (F : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ ((Fin k ⊕ Fin m) ⊕ Fin 1)))
    (j : Fin k) (h : L.HoldsAt (centClause S S' C F j) b c)
    (hS : S.IsQF) (hS' : S'.IsQF) (hC : C.IsQF)
    (i : Fin d → Fin m) (W : (Fin d → L.RV) → ℝ≥0∞) :
    stageMass L b c S i W = stageMass L b c S' i W := by
  cases k with
  | zero => exact Fin.elim0 j
  | succ n =>
    unfold stageMass
    apply tsum_congr
    intro t
    obtain ⟨hF, hA, hImg, hPre, hInj⟩ := holdsCent L S S' C F j (L.assign b c) h t
    apply congrArg (W (t ∘ i) * ·)
    exact centFibreMass L j (stageFibre L b c S t) (stageFibre L b c C t) (stageFibre L b c S' t)
      (borel L S hS b c t) (borel L C hC b c t) (borel L S' hS' b c t)
      (fun x z => focusHolds L F (L.assign b c) x t z)
      (fun x z y => Eta L S C F j (L.assign b c) x t z y)
      (fun _ _ _ => Iff.rfl) hF hA hImg hPre hInj

private theorem chainMass {m l d : ℕ} (S : LRVpt.Formula (Stage (Fin p ⊕ Fin q) k m))
    (r : ChainCode (Fin p ⊕ Fin q) k m l) (hS : S.IsQF) (hr : chainQF r)
    (h : L.HoldsAt (chainCert S r) b c) (i : Fin d → Fin m) (W : (Fin d → L.RV) → ℝ≥0∞) :
    stageMass L b c S i W = stageMass L b c (lastStage S r) (chainIndex r ∘ i) W := by
  induction r with
  | nil => rfl
  | cons step image rest ih =>
    obtain ⟨hStep, hImage, hRest⟩ := hr
    obtain ⟨hStepCert, hRestCert⟩ := (holdsInf L _ _ (L.assign b c)).mp h
    refine Eq.trans ?_ (ih image hImage hRest hRestCert (stepIndex step ∘ i))
    cases step with
    | reg => exact regMass L b c S image hStepCert hImage i W
    | cent j C F => exact centMass L b c S image C F j hStepCert hS hImage hStep.1 i W

private theorem holdsSubstRV {l : ℕ} (U : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ Fin (k + l)))
    (x : Fin k → L.carrier) (t : Fin l → L.RV) :
    stageHolds L (substRV U) (L.assign b c) x t ↔
      Holds L.pt U (Sum.elim (L.assign b c) (L.rvAssign (Fin.append (rvL L.carrier ∘ x) t))) := by
  let a : Stage (Fin p ⊕ Fin q) k l → L.K := Sum.elim (L.assign b c) (L.assign x t)
  let f : ((Fin p ⊕ Fin q) ⊕ Fin (k + l)) → LRVpt.Term (Stage (Fin p ⊕ Fin q) k l) :=
    Sum.elim (Term.var ∘ Sum.inl) (Fin.addCases
      (fun i => PtTerm.rv (Term.var (vfVar i))) (Term.var ∘ rvVar))
  have h : (fun i => (f i).realize (M := Pointed L.K L.pt) a) =
      Sum.elim (L.assign b c) (L.rvAssign (Fin.append (rvL L.carrier ∘ x) t)) := by
    funext i
    rcases i with i | i
    · rfl
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [f, Sum.elim_inr, Fin.addCases_left, PointedLocalField.rvAssign,
          Fin.append_left, Function.comp_apply]
        exact rvTermVal L a _ (x j) rfl
      · simp only [f, Sum.elim_inr, Fin.addCases_right, Function.comp_apply,
          PointedLocalField.rvAssign, Fin.append_right]
        rfl
  change Formula.Realize (M := Pointed L.K L.pt) (U.subst f) a ↔ _
  exact (BoundedFormula.realize_subst (xs := default)).trans (Iff.of_eq (congrArg
    (fun s : _ → Pointed L.K L.pt => Formula.Realize U s) h))

private theorem finalMass (T : ResolutionCode p q k) (hT : T.IsQF) (h : L.HoldsAt T.cert b c)
    (W : (Fin (T.m + 1) → L.RV) → ℝ≥0∞) :
    stageMass L b c (lastStage (A0 T) T.chain) (chainIndex T.chain ∘ Fin.natAdd k) W =
      ∑' u : {u : Fin (k + T.l) → L.RV //
          Holds L.pt T.labels (Sum.elim (L.assign b c) (L.rvAssign u)) ∧
            ∀ i : Fin k, u (Fin.castAdd T.l i) ≠ none},
        W (u.val ∘ T.keptIndex) *
          qpow L.carrier (∑ i : Fin k, vrv L.carrier (u.val (Fin.castAdd T.l i))) := by
  classical
  let B := lastStage (A0 T) T.chain
  let good : Set (Fin (k + T.l) → L.RV) :=
    {u | Holds L.pt T.labels (Sum.elim (L.assign b c) (L.rvAssign u)) ∧
      ∀ i : Fin k, u (Fin.castAdd T.l i) ≠ none}
  let term (u : Fin (k + T.l) → L.RV) := W (u ∘ T.keptIndex) *
    qpow L.carrier (∑ i : Fin k, vrv L.carrier (u (Fin.castAdd T.l i)))
  change stageMass L b c B _ W = ∑' u : good, term u
  rw [tsum_subtype good term]
  unfold stageMass
  let e : ((Fin T.l → L.RV) × (Fin k → L.RV)) ≃ (Fin (k + T.l) → L.RV) :=
    (Equiv.prodComm _ _).trans (Fin.appendEquiv k T.l)
  rw [← e.tsum_eq, ENNReal.tsum_prod']
  apply tsum_congr
  intro t
  rw [← setLIntegral_const]
  have hLab := (certParts L T (L.assign b c) h).2
  simp only [labelsCert, PointedLocalField.holds_allT, holdsIff, holdsSubstRV] at hLab
  let F (s : Fin k → L.RV) := stageFibre L b c B t ∩ rvFibre L.carrier s
  have hMem (s : Fin k → L.RV) (x : Fin k → L.carrier) :
      x ∈ F s ↔ x ∈ stageFibre L b c B t ∧ (rvL L.carrier ∘ x) = s :=
    and_congr_right fun _ => ⟨funext, congrFun⟩
  let : Countable L.RV := countableRV L
  have hrv (s : Fin k → L.RV) : MeasurableSet (rvFibre L.carrier s) := by
    have he : rvFibre L.carrier s = ⋂ i, (fun x : Fin k → L.carrier => x i) ⁻¹'
        (rvL L.carrier ⁻¹' {s i}) := by
      ext x
      simp only [rvFibre, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage,
        Set.mem_singleton_iff]
    rw [he]
    exact MeasurableSet.iInter fun i =>
      (measurableSet_rvL_fibre L.carrier (s i)).preimage (measurable_pi_apply i)
  refine (partitionIntegral (haarPi L.carrier k) (stageFibre L b c B t) F
    (fun x => rvL L.carrier ∘ x) (fun _ => W (t ∘ (chainIndex T.chain ∘ Fin.natAdd k)))
    (fun s => (borel L B (lastStageQF _ _ (A0QF T hT) hT.2.2.2.1) b c t).inter
      (hrv s))
    hMem).trans ?_
  apply tsum_congr
  intro s
  let u := Fin.append s t
  have he : e (t, s) = u := rfl
  have hl (x : Fin k → L.carrier) (hx : rvL L.carrier ∘ x = s) :
      x ∈ stageFibre L b c B t ↔ Holds L.pt T.labels (Sum.elim (L.assign b c) (L.rvAssign u)) :=
    (hLab x t).trans (by rw [hx])
  have hw : u ∘ T.keptIndex = t ∘ (chainIndex T.chain ∘ Fin.natAdd k) :=
    funext fun i => Fin.append_right s t _
  have hs (i : Fin k) : u (Fin.castAdd T.l i) = s i := Fin.append_left s t i
  rw [he]
  by_cases hu : Holds L.pt T.labels (Sum.elim (L.assign b c) (L.rvAssign u))
  · have hf : F s = rvFibre L.carrier s := by
      ext x
      constructor
      · exact fun hx => hx.2
      · intro hx
        exact ⟨(hl x (funext hx)).mpr hu, hx⟩
    rw [hf, haarPi_rvFibre_withTop]
    -- The fibre mass vanishes when a leading RV coordinate is infinite.
    by_cases hn : ∀ i, s i ≠ none
    · have huu : u ∈ good := ⟨hu, fun i => (hs i).symm ▸ hn i⟩
      rw [Set.indicator_of_mem huu]
      dsimp only [term]
      rw [hw]
      simp only [hs]
    · obtain ⟨i, hi⟩ := not_forall.mp hn
      have hi' : s i = none := not_not.mp hi
      have hz : (∑ j, vrv L.carrier (s j)) = ⊤ :=
        WithTop.sum_eq_top.mpr ⟨i, Finset.mem_univ _, by rw [hi']; rfl⟩
      have huu : u ∉ good := fun hh => hh.2 i ((hs i).trans hi')
      rw [Set.indicator_of_notMem huu, hz, qpow_top, mul_zero]
  · have hf : F s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx =>
      hu ((hl x (funext hx.2)).mp hx.1)
    have huu : u ∉ good := fun hh => hu hh.1
    rw [Set.indicator_of_notMem huu, hf, measure_empty, mul_zero]

end StageVolumes

/-- **The volume computation of Lemma 4.12, for a general weight.** If `L ⊨ Θ(b)` then, for every
weight `W` of the RV coordinates `(t, τ(x, t))` of `A^τ`,
`Σ_t ∫_{A_t(L)} W(t, τ(x, t)) dμ_L
= Σ_{u ∈ U(L), f(u) ∈ RV(L)^k} W(u ∘ keptIndex) q_L^{-Σ vrv f_i(u)}`. -/
theorem volume_eq (T : ResolutionCode p q k) (hT : T.IsQF) (L : PointedLocalField)
    (b : Fin p → L.carrier) (c : Fin q → L.RV) (hcert : L.HoldsAt T.cert b c)
    (W : (Fin (T.m + 1) → L.RV) → ℝ≥0∞) :
    ∑' t : Fin T.m → L.RV, ∫⁻ x in T.vfCode.fibreL L b c t,
        W (Fin.snoc t (T.tauL L b c x t)) ∂(haarPi L.carrier k) =
      ∑' u : {u : Fin (k + T.l) → L.RV //
          Holds L.pt T.labels (Sum.elim (L.assign b c) (L.rvAssign u)) ∧
            ∀ i : Fin k, u (Fin.castAdd T.l i) ≠ none},
        W (u.val ∘ T.keptIndex) *
          qpow L.carrier (∑ i : Fin k, vrv L.carrier (u.val (Fin.castAdd T.l i))) := by
  refine (initialMass L b c T hT hcert W).trans (?_ : _ = _)
  exact (chainMass L b c (A0 T) T.chain (A0QF T hT) hT.2.2.2.1
    (certParts L T (L.assign b c) hcert).1.2 (Fin.natAdd k) W).trans
    (finalMass L b c T hT hcert W)

private def dividedOrder (L : PointedLocalField) (n : ℕ) : L.RV → WithTop ℚ
  | none => ⊤
  | some w => ((vrvZ L.carrier w : ℚ) / (n : ℚ) : ℚ)

private theorem presValue_of_witness {α : Type} (τ : PresCode α) (L : PointedLocalField)
    (a : α → L.K) (w : RVLUnit L.carrier) (hw : τ.HoldsL L a w)
    (hu : ∀ v, τ.HoldsL L a v → v = w) :
    τ.valueL L a = dividedOrder L τ.n (some w) := by
  have h : ∃! v, τ.HoldsL L a v := ⟨w, hw, hu⟩
  rw [PresCode.valueL, dite_eq_left h, hu h.choose h.choose_spec.1]
  rfl

private theorem divideCleared {ι : Type} [Fintype ι]
    (N n : ℕ) (d : ι → ℕ) (hN : 0 < N) (hn : 0 < n) (hd : ∀ i, 0 < d i)
    (hnN : n ∣ N) (hdN : ∀ i, d i ∣ N) (a : ι → ℤ) (w : ℤ)
    (h : (∑ i, (N / d i) • a i) = (N / n) • w) :
    (∑ i, (a i : ℚ) / (d i : ℚ)) = (w : ℚ) / (n : ℚ) := by
  have coeff (r : ℕ) (hr : 0 < r) (hrN : r ∣ N) :
      ((N / r : ℕ) : ℚ) = (N : ℚ) / (r : ℚ) := by
    apply (eq_div_iff (show (r : ℚ) ≠ 0 by exact_mod_cast hr.ne')).mpr
    exact_mod_cast Nat.div_mul_cancel hrN
  have h' := congrArg (fun z : ℤ => (z : ℚ)) h
  simp only [Int.cast_sum, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast] at h'
  have hleft (i : ι) :
      ((N / d i : ℕ) : ℚ) * (a i : ℚ) = (N : ℚ) * ((a i : ℚ) / (d i : ℚ)) := by
    rw [coeff _ (hd i) (hdN i), div_mul_eq_mul_div, mul_div_assoc]
  rw [Finset.sum_congr rfl (fun i _ => hleft i), ← Finset.mul_sum, coeff n hn hnN,
    div_mul_eq_mul_div, mul_div_assoc] at h'
  exact mul_left_cancel₀ (show (N : ℚ) ≠ 0 by exact_mod_cast hN.ne') h'

private theorem formL_eq_dividedOrder (T : ResolutionCode p q k) (L : PointedLocalField)
    (b : Fin p → L.carrier) (c : Fin q → L.RV) (h : L.HoldsAt T.cert b c)
    (x : Fin k → L.carrier) (t : Fin T.m → L.RV) (hx : x ∈ T.vfCode.fibreL L b c t) :
    T.vfCode.formL L b c x t = dividedOrder L T.pres.n (T.tauL L b c x t) := by
  classical
  let a := L.assign b c
  let A := Sum.elim a (L.assign x t)
  have hp := chosenPres L T a h x t hx
  let w := hp.choose
  let u (j : Fin T.form.r) := (chosenForm L T a h x t hx j).choose
  have htau : T.tauL L b c x t = some w := by
    change (if h' : ∃! w, T.pres.HoldsL L A w then some h'.choose else none) = some w
    rw [dite_eq_left hp]
  rw [htau]
  have hclear := holdsAgreement L T a (certParts L T a h).1.1.1.2 x t hx
    (fun j => some (u j)) (some w) (fun j => (chosenForm L T a h x t hx j).choose_spec.1)
    hp.choose_spec.1
  let r (j : Fin T.form.r) := (commonDen T / (T.form.pres j).n) • vrvZ L.carrier (u j)
  have he : (∑ j, (commonDen T / (T.form.pres j).n) • vrv L.carrier (some (u j))) =
      ((∑ j, r j : ℤ) : WithTop ℤ) := by
    rw [WithTop.coe_sum]
    exact Finset.sum_congr rfl fun j _ => (WithTop.coe_nsmul ..).symm
  have hc : (∑ j, r j) = (commonDen T / T.pres.n) • vrvZ L.carrier w := by
    rw [he] at hclear
    exact WithTop.coe_inj.mp (hclear.trans (WithTop.coe_nsmul ..).symm)
  have hv := divideCleared (commonDen T) T.pres.n (fun j => (T.form.pres j).n)
    (commonDenPos T) T.pres.pos (fun j => (T.form.pres j).pos) (presDvd T) (formDvd T)
    (fun j => vrvZ L.carrier (u j)) (vrvZ L.carrier w) hc
  change (∑ j, (T.form.pres j).valueL L A) = _
  have hform (j : Fin T.form.r) : (T.form.pres j).valueL L A =
      dividedOrder L (T.form.pres j).n (some (u j)) :=
    let hj := (chosenForm L T a h x t hx j).choose_spec
    presValue_of_witness _ L A (u j) hj.1 hj.2
  rw [Finset.sum_congr rfl (fun j _ => hform j)]
  simp only [dividedOrder, ← WithTop.coe_sum, WithTop.coe_inj]
  exact hv

private theorem contraction_mem (T : ResolutionCode p q k) (L : PointedLocalField)
    (b : Fin p → L.carrier) (c : Fin q → L.RV) (u : Fin (k + T.l) → L.RV) :
    u ∈ T.contraction.pointsL L b c ↔
      Holds L.pt T.labels (Sum.elim (L.assign b c) (L.rvAssign u)) ∧
        ∀ i : Fin k, u (Fin.castAdd T.l i) ≠ none := by
  let a := Sum.elim (L.assign b c) (L.rvAssign u)
  change Holds L.pt
    (T.labels ⊓ Formula.iInf fun i : Fin k => nonzero (Sum.inr (Fin.castAdd T.l i))) a ↔ _
  rw [holdsInf, holdsBigInf]
  exact and_congr_right fun _ => forall_congr' fun i => holdsNonzero L a _ _ rfl

private theorem contractionForm (T : ResolutionCode p q k) (L : PointedLocalField)
    (b : Fin p → L.carrier) (c : Fin q → L.RV) (u : Fin (k + T.l) → L.RV) :
    T.contraction.formL L b c u = dividedOrder L T.pres.n (u T.tauIndex) := by
  classical
  let a := Sum.elim (L.assign b c) (L.rvAssign u)
  let τ : PresCode ((Fin p ⊕ Fin q) ⊕ Fin (k + T.l)) :=
    ⟨T.pres.n, T.pres.pos, eqVars (Sum.inr 0) (Sum.inl (Sum.inr T.tauIndex))⟩
  have he (w : RVLUnit L.carrier) : τ.HoldsL L a w ↔ some w = u T.tauIndex := by
    exact (holdsVars L _ _ _).trans ⟨Sum.inr.inj, congrArg Sum.inr⟩
  change (∑ _ : Fin 1, τ.valueL L a) = _
  rw [Fin.sum_univ_one]
  cases h : u T.tauIndex with
  | none =>
    have hnone : ¬ ∃! w, τ.HoldsL L a w := fun hh =>
      Option.some_ne_none _ (((he hh.choose).mp hh.choose_spec.1).trans h)
    rw [PresCode.valueL, dite_eq_right hnone]
    rfl
  | some w =>
    exact presValue_of_witness τ L a w ((he w).mpr h.symm)
      (fun v hv => Option.some.inj (((he v).mp hv).trans h))

private theorem qpowQ_mul (L : PointedLocalField) (x y : WithTop ℚ) :
    qpowQ L.carrier (x + y) = qpowQ L.carrier x * qpowQ L.carrier y := by
  have hq : (Section2.q L.carrier : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_one.trans (one_lt_q L.carrier)).ne'
  cases x using WithTop.recTopCoe <;> cases y using WithTop.recTopCoe <;>
    simp only [WithTop.top_add, WithTop.add_top, ← WithTop.coe_add, qpowQ, zero_mul, mul_zero]
  rw [Rat.cast_add, neg_add, ENNReal.rpow_add _ _ hq (ENNReal.natCast_ne_top _)]

private theorem contractionEval (T : ResolutionCode p q k) (L : PointedLocalField)
    (b : Fin p → L.carrier) (c : Fin q → L.RV) (u : Fin (k + T.l) → L.RV)
    (hu : ∀ i : Fin k, u (Fin.castAdd T.l i) ≠ none) :
    qpowQ L.carrier (T.contraction.weightL L b c u) =
      qpowQ L.carrier (dividedOrder L T.pres.n (u T.tauIndex)) *
        qpow L.carrier (∑ i : Fin k, vrv L.carrier (u (Fin.castAdd T.l i))) := by
  classical
  have hs (i : Fin k) : ∃ s : RVLUnit L.carrier, u (Fin.castAdd T.l i) = some s :=
    Option.ne_none_iff_exists'.mp (hu i)
  choose s hs using hs
  let a := Sum.elim (L.assign b c) (L.rvAssign u)
  let φ : LRVpt.Formula (((Fin p ⊕ Fin q) ⊕ Fin (k + T.l)) ⊕ Fin k) :=
    Formula.iInf fun i : Fin k => eqVars (Sum.inr i) (Sum.inl (Sum.inr (Fin.castAdd T.l i)))
  have hg (v : Fin k → RVLUnit L.carrier) :
      Holds L.pt φ (Sum.elim a (fun i => L.rvPt (v i))) ↔ v = s := by
    dsimp only [φ]
    rw [holdsBigInf]
    have h (i : Fin k) :
        Holds L.pt (eqVars (Sum.inr i) (Sum.inl (Sum.inr (Fin.castAdd T.l i))))
          (Sum.elim a (fun j => L.rvPt (v j))) ↔ v i = s i :=
      (holdsVars L _ _ _).trans
        ⟨fun hh => Option.some.inj ((Sum.inr.inj hh).trans (hs i)),
          fun hh => congrArg Sum.inr ((congrArg some hh).trans (hs i).symm)⟩
    exact ⟨fun h' => funext fun i => (h i).mp (h' i),
      fun h' i => (h i).mpr (congrFun h' i)⟩
  have h : ∃! v : Fin k → RVLUnit L.carrier,
      Holds L.pt φ (Sum.elim a (fun i => L.rvPt (v i))) :=
    ⟨s, (hg s).mpr rfl, fun v hv => (hg v).mp hv⟩
  have hf : T.contraction.fL L b c u = some s := by
    change (if h' : ∃! v : Fin k → RVLUnit L.carrier,
      Holds L.pt φ (Sum.elim a (fun i => L.rvPt (v i))) then some h'.choose else none) = some s
    rw [dite_eq_left h, (hg h.choose).mp h.choose_spec.1]
  unfold RVCode.weightL
  rw [hf]
  change qpowQ L.carrier (T.contraction.formL L b c u +
    ∑ i, ((vrvZ L.carrier (s i) : ℚ) : WithTop ℚ)) = _
  rw [contractionForm, qpowQ_mul, ← WithTop.coe_sum, ← Int.cast_sum, qpowQ_coe_int]
  have hsum : (∑ i, ((vrvZ L.carrier (s i) : ℤ) : WithTop ℤ)) =
      ∑ i : Fin k, vrv L.carrier (u (Fin.castAdd T.l i)) :=
    Finset.sum_congr rfl fun i _ => by rw [hs i]; rfl
  rw [← WithTop.coe_sum] at hsum
  rw [hsum]

/-- **The numerical conclusion of Lemma 4.12.** If `L ⊨ Θ(b)` then
`vol_L(𝐀_b) = ev_L((𝐔_T)_b)`. -/
theorem volL_eq_evL (T : ResolutionCode p q k) (hT : T.IsQF) (L : PointedLocalField)
    (b : Fin p → L.carrier) (c : Fin q → L.RV) (hcert : L.HoldsAt T.cert b c) :
    T.vfCode.volL L b c = T.contraction.evL L b c := by
  let W (u : Fin (T.m + 1) → L.RV) :=
    qpowQ L.carrier (dividedOrder L T.pres.n (u (Fin.last T.m)))
  unfold VFCode.volL RVCode.evL
  calc
    _ = ∑' t : Fin T.m → L.RV, ∫⁻ x in T.vfCode.fibreL L b c t,
          W (Fin.snoc t (T.tauL L b c x t)) ∂haarPi L.carrier k := by
        apply tsum_congr
        intro t
        change (Fin T.m → L.RV) at t
        apply setLIntegral_congr_fun (borel L T.dom hT.1 b c t)
        intro x hx
        change qpowQ L.carrier (T.vfCode.formL L b c x t) =
          qpowQ L.carrier (dividedOrder L T.pres.n
            ((Fin.snoc (α := fun _ => L.RV) t (T.tauL L b c x t)) (Fin.last T.m)))
        rw [Fin.snoc_last, formL_eq_dividedOrder T L b c hcert x t hx]
    _ = _ := (volume_eq T hT L b c hcert W).trans (by
      let e := Equiv.subtypeEquivRight (contraction_mem T L b c)
      refine Eq.trans ?_ (e.symm.tsum_eq (fun v : T.contraction.pointsL L b c =>
        qpowQ L.carrier (T.contraction.weightL L b c v.val)))
      apply tsum_congr
      intro u
      exact (contractionEval T L b c u.val u.property.2).symm)

end ResolutionCode

end SpecializingHK.PaperI.Section4
