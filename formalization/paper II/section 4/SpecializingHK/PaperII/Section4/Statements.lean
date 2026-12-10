import SpecializingHK.PaperII.Section3.Paper

/-!
# Paper II, Section 4: the encodings and the statements

This module fixes the vocabulary in which the results of Section 4 of paper II
(`paper/uniform-integration.tex`, "Uniform integration and rationality") are stated, and states
each result as a proposition. The paper-facing theorems in `SpecializingHK.PaperII.Section4.Paper`
prove these propositions.

Encodings (on top of those of paper I and of Section 3):

* Definable sets, functions and families over `𝕊_ϖ` are given by quantifier-free
  `L_RV(ϖ)`-formulas (Convention I.4.2), interpreted in the models of `ACVF ∪ {ϖ ∈ 𝔪 \ 0}`
  (paper I's `ACVFpt`, the paper's `𝕌`) and in the members of `𝔏` (`PointedLocalField`).
  Conditions "in `𝕌`" are stated in every model of `ACVFpt`.
* A function into `VF^n` is given by its graph `φ(s; z)`; `vfTupleL` is its value in `L` when it
  is uniquely determined (Convention I.4.2: the value may fail to exist in a given `L`), and
  `DefinesNonzeroVF` says that it defines a tuple of nonzero elements in a model.
* `abs(c)_L = q_L^{-val(c)}` (`absL`, `0` at `0`), with real exponents by `ENNReal.rpow`.
* A subset of `Γ^n` definable without parameters in `(Γ, +, <)` is given in its normal form
  (the remark after Fact I.2.14), paper I's `GammaNormalForm`: a finite union of finite systems of
  homogeneous integer linear equations and strict inequalities, evaluated in `ℚ` (`eval ℚ`).
  Every such set has this form (paper I, `fact_2_14_normalForm`).
* A linear form on `ℚ^n` with rational coefficients is its coefficient vector `Fin n → ℚ`.
* Both sides of (4.1) are in `[0, ∞]` (`ℝ≥0∞`), with `0 · ∞ = 0`; `abs(V_{i,b}(L))` is the
  cardinality `Set.encard` (in `ℕ∞ ⊆ ℝ≥0∞`).
* An object `(I, σ)` of `μΓ[m]` over `𝕊_ϖ` is a `GammaCode m`: the set `I^♯ ⊆ RV^m × RV_∞^a`,
  where the last `a` coordinates are tags that index the finitely many pieces of the disjoint
  union (Definition I.2.4 (4), with disjoint unions formed by additional coordinates in `RV`),
  and a presentation `(n, τ)` of `σ ∘ vrv` on `I^♯`.
-/

set_option autoImplicit false

noncomputable section

open FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer

namespace SpecializingHK.PaperII.Section4

open SpecializingHK.PaperI
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4

/-! ## Terms and formulas in `RV` -/

/-- The product `s · t` of two terms of the sort `RV`. -/
def rvMulT {α : Type} (s t : LRVpt.Term α) : LRVpt.Term α :=
  Term.func (Sum.inl Fn.rvMul) ![s, t]

/-- The power `t^e` of a term of the sort `RV` (`e ∈ ℕ`). -/
def rvPowT {α : Type} (t : LRVpt.Term α) : ℕ → LRVpt.Term α
  | 0 => PtTerm.rvOne
  | e + 1 => rvMulT (rvPowT t e) t

/-- The product `∏_i t_i^{e_i}` of terms of the sort `RV`. -/
def rvProdT {α : Type} {n : ℕ} (t : Fin n → LRVpt.Term α) (e : Fin n → ℕ) : LRVpt.Term α :=
  (List.finRange n).foldr (fun i acc => rvMulT (rvPowT (t i) (e i)) acc) PtTerm.rvOne

/-- `vrv(s) = vrv(t)`, by the preorder `≤` of `RV` in both directions. -/
def vrvEqF {α : Type} (s t : LRVpt.Term α) : LRVpt.Formula α :=
  PtTerm.le s t ⊓ PtTerm.le t s

/-- `val(z) = n · val(ϖ)` for the variable `z` of the sort `VF` (`n ∈ ℤ`). -/
def valEqPiPowF (n : ℤ) : LRVpt.Formula (Fin 1) :=
  match n with
  | Int.ofNat e => vrvEqF (PtTerm.rv (Term.var 0)) (rvPowT (PtTerm.rv tPt) e)
  | Int.negSucc e => vrvEqF (rvMulT (PtTerm.rv (Term.var 0)) (rvPowT (PtTerm.rv tPt) (e + 1)))
      PtTerm.rvOne

/-! ## Functions into `VF` -/

/-- In the model `K` (with `ϖ` named), at the parameters `s`, the formula `φ(s; z)` defines a
tuple `z ∈ (VF^×)^n`: there is exactly one tuple of elements of the sort `VF` that satisfies it,
and its coordinates are nonzero. -/
def DefinesNonzeroVF {K : Type} [LRV.Structure K] (ϖ : K) {α : Type} {n : ℕ}
    (φ : LRVpt.Formula (α ⊕ (Fin n ⊕ Fin 0))) (s : α → K) : Prop :=
  ∃ z : Fin n → K, (∀ i, iVF (z i) ∧ z i ≠ iVFZero) ∧
    Holds ϖ φ (Sum.elim s (Sum.elim z Fin.elim0)) ∧
    ∀ z' : Fin n → K, (∀ i, iVF (z' i)) → Holds ϖ φ (Sum.elim s (Sum.elim z' Fin.elim0)) → z' = z

open Classical in
/-- The tuple `z ∈ L^n` with `L ⊨ φ(s; z)`, if it is unique (Convention I.4.2). -/
def vfTupleL {α : Type} {n : ℕ} (φ : LRVpt.Formula (α ⊕ (Fin n ⊕ Fin 0))) (L : PointedLocalField)
    (s : α → L.K) : Option (Fin n → L.carrier) :=
  if h : ∃! z : Fin n → L.carrier, Holds L.pt φ (Sum.elim s (L.assign z Fin.elim0)) then
    some h.choose
  else none

/-- In `L`, at the parameters `s`, the formula `φ(s; z)` defines a tuple of nonzero elements of
`L`. -/
def DefinesNonzeroVFL {α : Type} {n : ℕ} (φ : LRVpt.Formula (α ⊕ (Fin n ⊕ Fin 0)))
    (L : PointedLocalField) (s : α → L.K) : Prop :=
  ∃ z : Fin n → L.carrier, (∀ i, z i ≠ 0) ∧ Holds L.pt φ (Sum.elim s (L.assign z Fin.elim0)) ∧
    ∀ z' : Fin n → L.carrier, Holds L.pt φ (Sum.elim s (L.assign z' Fin.elim0)) → z' = z

/-- `abs(c)_L = q_L^{-val(c)}`, with `abs(0)_L = 0`. -/
def absL (L : PointedLocalField) (c : L.carrier) : ℝ≥0∞ :=
  qpow L.carrier (ord L.carrier c)

/-- `abs(G(s))_L` for a function `G` into `VF` given by its graph; `0` if `G(s)` is not uniquely
determined in `L` (a junk value: where it matters the graph defines a function). -/
def absGraphL {α : Type} (φ : LRVpt.Formula (α ⊕ (Fin 1 ⊕ Fin 0))) (L : PointedLocalField)
    (s : α → L.K) : ℝ≥0∞ :=
  match vfTupleL φ L s with
  | some z => absL L (z 0)
  | none => 0

/-! ## The data of formula (4.1) -/

/-- A tuple `(V, ℓ, c, Δ, h, g)` of Theorem 4.2 (without the formula `β`), over parameters
`y ∈ VF^p`, for `l` functions `G_j`:
* `V ⊆ B × RV^m`, given by `V(y; u)`;
* `ℓ ≥ 0`;
* `c : B → (VF^×)^r`, given by its graph `c(y; z)`;
* `Δ ⊆ Γ^ℓ × Γ^r`, definable without parameters in `(Γ, +, <)`, in normal form;
* `h` a linear form on `ℚ^{ℓ + r}` and `g = (g_1, …, g_l)` a tuple of `l` such forms. -/
structure UnifTerm (p l : ℕ) where
  m : ℕ
  V : LRVpt.Formula ((Fin p ⊕ Fin 0) ⊕ (Fin 0 ⊕ Fin m))
  ℓ : ℕ
  r : ℕ
  c : LRVpt.Formula ((Fin p ⊕ Fin 0) ⊕ (Fin r ⊕ Fin 0))
  Δ : GammaNormalForm (ℓ + r)
  h : Fin (ℓ + r) → ℚ
  g : Fin l → Fin (ℓ + r) → ℚ

/-- The value `∑_i a_i x_i` of the linear form with coefficients `a` at an integer tuple. -/
def linForm {n : ℕ} (a : Fin n → ℚ) (x : Fin n → ℤ) : ℚ :=
  ∑ i, a i * (x i : ℚ)

/-- A set `V ⊆ B × RV^m` (given by `V(y; u)`, `y ∈ VF^p`) on whose fibres `vrv` is constant, in
the model `K`: every point of `V` lies over `B` and has no coordinate `∞`, and any two points of
the same fibre `V_b` have the same image under `vrv`. -/
def VrvConstFibres {K : Type} [LRV.Structure K] (ϖ : K) {p m : ℕ}
    (B : LRVpt.Formula (Fin p ⊕ Fin 0)) (V : LRVpt.Formula ((Fin p ⊕ Fin 0) ⊕ (Fin 0 ⊕ Fin m))) :
    Prop :=
  ∀ b : Fin p ⊕ Fin 0 → K, IsSorted b →
    (∀ u : Fin m → K, (∀ j, iRV (u j)) → Holds ϖ V (Sum.elim b (Sum.elim Fin.elim0 u)) →
      Holds ϖ B b ∧ ∀ j, u j ≠ iRVZero) ∧
    ∀ u u' : Fin m → K, (∀ j, iRV (u j)) → (∀ j, iRV (u' j)) →
      Holds ϖ V (Sum.elim b (Sum.elim Fin.elim0 u)) →
      Holds ϖ V (Sum.elim b (Sum.elim Fin.elim0 u')) →
      ∀ j, Holds ϖ (vrvEqF (Term.var (0 : Fin 2)) (Term.var 1)) ![u j, u' j]

/-- `V_b(L) = {u ∈ RV_∞(L)^m | L ⊨ V(b; u)}`. -/
def fibreRVL {p m : ℕ} (V : LRVpt.Formula ((Fin p ⊕ Fin 0) ⊕ (Fin 0 ⊕ Fin m)))
    (L : PointedLocalField) (b : Fin p → L.carrier) : Set (Fin m → L.RV) :=
  {u | L.HoldsAt₂ V b Fin.elim0 Fin.elim0 u}

/-- In `L`: `V_b(L) ⊆ RV(L)^m` and `vrv` is constant on `V_b(L)` (so `V_b(L)` is finite). -/
def VrvConstL {p m : ℕ} (V : LRVpt.Formula ((Fin p ⊕ Fin 0) ⊕ (Fin 0 ⊕ Fin m)))
    (L : PointedLocalField) (b : Fin p → L.carrier) : Prop :=
  (∀ u ∈ fibreRVL V L b, ∀ j, u j ≠ none) ∧
    ∀ u ∈ fibreRVL V L b, ∀ u' ∈ fibreRVL V L b, ∀ j, vrv L.carrier (u j) = vrv L.carrier (u' j)

namespace UnifTerm

variable {p l : ℕ} (D : UnifTerm p l)

/-- The conditions of Theorem 4.2 on a tuple, in `𝕌` (every model of `ACVFpt`): `V` and `c` are
quantifier-free, `V ⊆ B × RV^m` with `vrv` constant on every fibre `V_b`, and `c` defines a
function `B → (VF^×)^r`. -/
def Valid (B : LRVpt.Formula (Fin p ⊕ Fin 0)) : Prop :=
  D.V.IsQF ∧ D.c.IsQF ∧
  ∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt →
    VrvConstFibres ϖ B D.V ∧
    ∀ b : Fin p ⊕ Fin 0 → K, IsSorted b → Holds ϖ B b → DefinesNonzeroVF ϖ D.c b

/-- `e = val(c(b)) ∈ ℤ^r` in `L` (junk value `0` if `c(b)` is not uniquely determined). -/
def expL (L : PointedLocalField) (b : Fin p → L.carrier) : Fin D.r → ℤ :=
  match vfTupleL D.c L (L.assign b Fin.elim0) with
  | some z => fun i => ordZ L.carrier (z i)
  | none => 0

/-- `Δ(L, b) = {γ ∈ ℤ^ℓ | (γ, e) ∈ Δ}` with `e = val(c(b))`. -/
def deltaL (L : PointedLocalField) (b : Fin p → L.carrier) : Set (Fin D.ℓ → ℤ) :=
  {γ | (fun i => ((Fin.append γ (D.expL L b) i : ℤ) : ℚ)) ∈ D.Δ.eval ℚ}

/-- The exponent `h(γ, e) + s · g(γ, e)`. -/
def expo (L : PointedLocalField) (b : Fin p → L.carrier) (s : Fin l → ℝ) (γ : Fin D.ℓ → ℤ) : ℝ :=
  (linForm D.h (Fin.append γ (D.expL L b)) : ℝ) +
    ∑ j, s j * (linForm (D.g j) (Fin.append γ (D.expL L b)) : ℝ)

/-- The term of the right-hand side of (4.1) that belongs to this tuple:
`abs(V_b(L)) (q_L - 1)^ℓ ∑_{γ ∈ Δ(L, b)} q_L^{-h(γ, e) - s · g(γ, e)}`. -/
def valueL (L : PointedLocalField) (b : Fin p → L.carrier) (s : Fin l → ℝ) : ℝ≥0∞ :=
  ((fibreRVL D.V L b).encard : ℝ≥0∞) * ((L.q : ℝ≥0∞) - 1) ^ D.ℓ *
    ∑' γ : D.deltaL L b, (L.q : ℝ≥0∞) ^ (-(D.expo L b s γ))

end UnifTerm

/-! ## Theorem 4.2 -/

/-- The hypotheses of Theorem 4.2: `B ⊆ VF^p` is a quantifier-free definable set, `𝐀 = (A, ω)` a
quantifier-free definable family of objects of `μVF[k]` over `B` (Definition I.4.3, in `𝕌`: every
model of `ACVFpt`), and `G = (G_1, …, G_l) : A → (VF^×)^l` a definable function, each `G_j` given
by a quantifier-free graph. -/
def UnifHyp {p k l : ℕ} (B : LRVpt.Formula (Fin p ⊕ Fin 0)) (A : VFCode p 0 k)
    (G : Fin l → LRVpt.Formula (((Fin p ⊕ Fin 0) ⊕ (Fin k ⊕ Fin A.m)) ⊕ (Fin 1 ⊕ Fin 0))) :
    Prop :=
  B.IsQF ∧ A.IsQF ∧ (∀ j, (G j).IsQF) ∧
  ∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt →
    A.IsFamily B ϖ ∧
    ∀ (b : Fin p ⊕ Fin 0 → K), IsSorted b → Holds ϖ B b →
      ∀ x : Fin k ⊕ Fin A.m → K, IsSorted x → Holds ϖ A.dom (Sum.elim b x) →
        ∀ j, DefinesNonzeroVF ϖ (G j) (Sum.elim b x)

/-- The integrand `q_L^{-ω(x, t)} ∏_j abs(G_j(x, t))_L^{s_j}` at `b`. -/
def integrandL {p k l : ℕ} (A : VFCode p 0 k)
    (G : Fin l → LRVpt.Formula (((Fin p ⊕ Fin 0) ⊕ (Fin k ⊕ Fin A.m)) ⊕ (Fin 1 ⊕ Fin 0)))
    (L : PointedLocalField) (b : Fin p → L.carrier) (s : Fin l → ℝ) (x : Fin k → L.carrier)
    (t : Fin A.m → L.RV) : ℝ≥0∞ :=
  qpowQ L.carrier (A.formL L b Fin.elim0 x t) *
    ∏ j, absGraphL (G j) L (A.assignL L b Fin.elim0 x t) ^ (s j)

/-- The left-hand side of (4.1):
`∫_{A_b(L)} q_L^{-ω(x)} ∏_j abs(G_j(x))_L^{s_j} dμ_L(x)
= ∑_{t ∈ RV_∞(L)^m} ∫_{(A_b)_t(L)} … dμ_L` (Definition I.4.10). -/
def unifLHS {p k l : ℕ} (A : VFCode p 0 k)
    (G : Fin l → LRVpt.Formula (((Fin p ⊕ Fin 0) ⊕ (Fin k ⊕ Fin A.m)) ⊕ (Fin 1 ⊕ Fin 0)))
    (L : PointedLocalField) (b : Fin p → L.carrier) (s : Fin l → ℝ) : ℝ≥0∞ :=
  ∑' t : Fin A.m → L.RV,
    ∫⁻ x in A.fibreL L b Fin.elim0 t, integrandL A G L b s x t ∂(haarPi L.carrier k)

/-- The exponents of a tuple come from points of `A_b(L)` (clauses (a), (c), (d) of the certificate
in the proof of Theorem 4.2, used in the proof of Corollary 4.6 and in Remark 4.4 (2)): if
`V_b(L) ≠ ∅` then for every `γ ∈ Δ(L, b)` there are `(x, t) ∈ A_b(L)` and `n ∈ ℤ` with
`h(γ, e) = ω(x, t) + n` and `g_j(γ, e) = val(G_j(x, t))` for all `j`. -/
def ExpWitness {p k l : ℕ} (A : VFCode p 0 k)
    (G : Fin l → LRVpt.Formula (((Fin p ⊕ Fin 0) ⊕ (Fin k ⊕ Fin A.m)) ⊕ (Fin 1 ⊕ Fin 0)))
    (D : UnifTerm p l) (L : PointedLocalField) (b : Fin p → L.carrier) : Prop :=
  (fibreRVL D.V L b).Nonempty → ∀ γ ∈ D.deltaL L b,
    ∃ (t : Fin A.m → L.RV) (x : Fin k → L.carrier) (n : ℤ), x ∈ A.fibreL L b Fin.elim0 t ∧
      A.formL L b Fin.elim0 x t + ((n : ℚ) : WithTop ℚ) =
        ((linForm D.h (Fin.append γ (D.expL L b)) : ℚ) : WithTop ℚ) ∧
      ∀ j, ∃ z : L.carrier, z ≠ 0 ∧
        Holds L.pt (G j) (Sum.elim (A.assignL L b Fin.elim0 x t) (L.assign ![z] Fin.elim0)) ∧
        linForm (D.g j) (Fin.append γ (D.expL L b)) = (ordZ L.carrier z : ℚ)

open Classical in
/-- The right-hand side of (4.1), the sum over the `i` with `L ⊨ β_i(b)`. -/
def unifRHS {p l r : ℕ} (β : Fin r → LRVpt.Formula (Fin p ⊕ Fin 0)) (D : Fin r → UnifTerm p l)
    (L : PointedLocalField) (b : Fin p → L.carrier) (s : Fin l → ℝ) : ℝ≥0∞ :=
  ∑ i, if L.HoldsAt (β i) b Fin.elim0 then (D i).valueL L b s else 0

/-- **Theorem 4.2** (family form over `B ⊆ VF^p`). There are `N` and finitely many tuples
`(β_i, V_i, ℓ_i, c_i, Δ_i, h_i, g_i)` (the `β_i` quantifier-free, the other data as in
`UnifTerm.Valid`) such that for every `L ∈ 𝔏` with `p_L > N` and every `b ∈ B(L)`:
* the formulas for the `c_i` define tuples of nonzero elements of `L` at `b` (so that
  `e_i = val(c_i(b)) ∈ ℤ^{r_i}` is meaningful);
* `V_{i,b}(L) ⊆ RV(L)^{m_i}` and `vrv` is constant on it;
* the formulas for the `G_j` define functions `A_b(L) → L^×`;
* for each `i` with `L ⊨ β_i(b)`, the exponents come from points of `A_b(L)` (`ExpWitness`; a
  strong form, used for Corollary 4.6);
* (4.1) holds for every `s ∈ ℝ^l_{≥0}`. -/
def Thm42 : Prop :=
  ∀ {p k l : ℕ} (B : LRVpt.Formula (Fin p ⊕ Fin 0)) (A : VFCode p 0 k)
    (G : Fin l → LRVpt.Formula (((Fin p ⊕ Fin 0) ⊕ (Fin k ⊕ Fin A.m)) ⊕ (Fin 1 ⊕ Fin 0))),
    UnifHyp B A G →
    ∃ (N r : ℕ) (β : Fin r → LRVpt.Formula (Fin p ⊕ Fin 0)) (D : Fin r → UnifTerm p l),
      (∀ i, (β i).IsQF) ∧ (∀ i, (D i).Valid B) ∧
      ∀ L : PointedLocalField, N < L.p → ∀ b : Fin p → L.carrier, L.HoldsAt B b Fin.elim0 →
        (∀ i, DefinesNonzeroVFL (D i).c L (L.assign b Fin.elim0)) ∧
        (∀ i, VrvConstL (D i).V L b) ∧
        (∀ (t : Fin A.m → L.RV) (x : Fin k → L.carrier), x ∈ A.fibreL L b Fin.elim0 t →
          ∀ j, DefinesNonzeroVFL (G j) L (A.assignL L b Fin.elim0 x t)) ∧
        (∀ i, L.HoldsAt (β i) b Fin.elim0 → ExpWitness A G (D i) L b) ∧
        ∀ s : Fin l → ℝ, (∀ j, 0 ≤ s j) → unifLHS A G L b s = unifRHS β D L b s

/-- The property `𝒫_𝒟(L, b)` of the proof of Theorem 4.2, for a finite family `𝒟` of tuples
without the formulas `β_i`: the formulas for the `c_i` define tuples of nonzero elements of `L` at
`b`, and (4.1) holds for all `s ∈ ℝ^l_{≥0}` with the sum over all the tuples of `𝒟` (the first and
the last conjunct). The other conjuncts are certified by the same certificate (clause (a) for the
`G_j`, clauses (a), (c), (d) for `ExpWitness`, and the universal condition on the `V_i`); with them
`𝒫_𝒟` is a strong form of the paper's. -/
def PD {p k l r : ℕ} (A : VFCode p 0 k)
    (G : Fin l → LRVpt.Formula (((Fin p ⊕ Fin 0) ⊕ (Fin k ⊕ Fin A.m)) ⊕ (Fin 1 ⊕ Fin 0)))
    (D : Fin r → UnifTerm p l) : LocalProperty p 0 :=
  fun L b _ =>
    (∀ i, DefinesNonzeroVFL (D i).c L (L.assign b Fin.elim0)) ∧
    (∀ i, VrvConstL (D i).V L b) ∧
    (∀ (t : Fin A.m → L.RV) (x : Fin k → L.carrier), x ∈ A.fibreL L b Fin.elim0 t →
      ∀ j, DefinesNonzeroVFL (G j) L (A.assignL L b Fin.elim0 x t)) ∧
    (∀ i, ExpWitness A G (D i) L b) ∧
    ∀ s : Fin l → ℝ, (∀ j, 0 ≤ s j) → unifLHS A G L b s = ∑ i, (D i).valueL L b s

/-- **The Claim in the proof of Theorem 4.2.** For every `b ∈ B` (in any model of `ACVFpt`, the
paper's `𝕌`) there are a finite family `𝒟` of tuples as in the theorem and a certificate `Θ(y)` for
`𝒫_𝒟` (Definition I.4.5) such that `𝕄 ⊨ Θ(b')` for every `𝕄 ⊨ HEN₀` and every tuple `b'` in `𝕄`
that satisfies the same quantifier-free `L_RV(ϖ)`-formulas as `b`. -/
def Claim42 : Prop :=
  ∀ {p k l : ℕ} (B : LRVpt.Formula (Fin p ⊕ Fin 0)) (A : VFCode p 0 k)
    (G : Fin l → LRVpt.Formula (((Fin p ⊕ Fin 0) ⊕ (Fin k ⊕ Fin A.m)) ⊕ (Fin 1 ⊕ Fin 0))),
    UnifHyp B A G →
    ∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt →
    ∀ b : Fin p ⊕ Fin 0 → K, IsSorted b → Holds ϖ B b →
    ∃ (r : ℕ) (D : Fin r → UnifTerm p l) (Θ : LRVpt.Formula (Fin p ⊕ Fin 0)),
      (∀ i, (D i).Valid B) ∧ IsCertificate (PD A G D) Θ ∧
      ∀ (M : Type) [LRV.Structure M] (ϖM : M), ModelsTheory ϖM HEN0 →
        ∀ b' : Fin p ⊕ Fin 0 → M, IsSorted b' →
          (∀ φ : LRVpt.Formula (Fin p ⊕ Fin 0), φ.IsQF → (Holds ϖ φ b ↔ Holds ϖM φ b')) →
          Holds ϖM Θ b'

/-! ## Corollary 4.3 -/

/-- `F(b, x)` for `F ∈ ℤ[y_1, …, y_{n₀}, x_1, …, x_k]`. -/
def polyAt (L : PointedLocalField) {n₀ k : ℕ} (F : MvPolynomial (Fin (n₀ + k)) ℤ)
    (b : Fin n₀ → L.carrier) (x : Fin k → L.carrier) : L.carrier :=
  MvPolynomial.aeval (Fin.append b x) F

/-- `𝒪_L^k`. -/
def intPoints (L : PointedLocalField) (k : ℕ) : Set (Fin k → L.carrier) :=
  {x | ∀ i, vL L.carrier (x i) ≤ 1}

/-- The integral of Corollary 4.3:
`∫_{x ∈ 𝒪_L^k, F_j(b, x) ≠ 0 for all j} ∏_j abs(F_j(b, x))_L^{s_j} dμ_L(x)`. -/
def igusaIntegral (L : PointedLocalField) {n₀ k l : ℕ} (F : Fin l → MvPolynomial (Fin (n₀ + k)) ℤ)
    (b : Fin n₀ → L.carrier) (s : Fin l → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in {x | x ∈ intPoints L k ∧ ∀ j, polyAt L (F j) b x ≠ 0},
    ∏ j, absL L (polyAt L (F j) b x) ^ (s j) ∂(haarPi L.carrier k)

/-- **Corollary 4.3.** For `F_1, …, F_l ∈ ℤ[y, x]` there are `N` and tuples as in Theorem 4.2 with
`B = VF^{n₀}` such that for every `L ∈ 𝔏` with `p_L > N`, every `b ∈ L^{n₀}` and every
`s ∈ ℝ^l_{≥0}` the integral of `∏_j abs(F_j(b, x))_L^{s_j}` over
`{x ∈ 𝒪_L^k | F_j(b, x) ≠ 0 for all j}` is the right-hand side of (4.1) (with the side conditions
of Theorem 4.2 on the `c_i` and the `V_i`, and the strong form: for `i` with `L ⊨ β_i(b)` and
`V_{i,b}(L) ≠ ∅` the exponents `h_i(γ, e_i)` are integers and `g_i(γ, e_i) = val(F(b, x))` for some
`x ∈ 𝒪_L^k`, as in the proof of Corollary 4.6). -/
def Cor43 : Prop :=
  ∀ {n₀ k l : ℕ} (F : Fin l → MvPolynomial (Fin (n₀ + k)) ℤ),
    ∃ (N r : ℕ) (β : Fin r → LRVpt.Formula (Fin n₀ ⊕ Fin 0)) (D : Fin r → UnifTerm n₀ l),
      (∀ i, (β i).IsQF) ∧ (∀ i, (D i).Valid ⊤) ∧
      ∀ L : PointedLocalField, N < L.p → ∀ b : Fin n₀ → L.carrier,
        (∀ i, DefinesNonzeroVFL (D i).c L (L.assign b Fin.elim0)) ∧
        (∀ i, VrvConstL (D i).V L b) ∧
        (∀ i, L.HoldsAt (β i) b Fin.elim0 → (fibreRVL (D i).V L b).Nonempty →
          ∀ γ ∈ (D i).deltaL L b,
            (∃ n : ℤ, linForm (D i).h (Fin.append γ ((D i).expL L b)) = n) ∧
            ∃ x ∈ intPoints L k, (∀ j, polyAt L (F j) b x ≠ 0) ∧
              ∀ j, linForm ((D i).g j) (Fin.append γ ((D i).expL L b)) =
                (ordZ L.carrier (polyAt L (F j) b x) : ℚ)) ∧
        ∀ s : Fin l → ℝ, (∀ j, 0 ≤ s j) → igusaIntegral L F b s = unifRHS β D L b s

/-! ## Remark 4.4 -/

/-- A finite extension `L` of `F` with `ϖ_L = ϖ_F` (Remark 4.4 (1)): a continuous field embedding
`ι : F → L` with `ι(ϖ_F) = ϖ_L`. (A continuous embedding of local fields is finite, and it
preserves the valuation rings.) -/
structure PointedExtension (F L : PointedLocalField) where
  ι : F.carrier →+* L.carrier
  continuous : Continuous ι
  point : ι F.point = L.point

/-- **Remark 4.4 (1)**, the embedding: the inclusion of `F` in `L` is an embedding of
`L_RV(ϖ)`-structures, so every quantifier-free `L_RV(ϖ)`-formula has the same truth value at a
tuple `b` of `F` in `F` as in `L`; and there is an integer `e ≥ 1` (the ramification index) with
`val_L(ι(x)) = e · val_F(x)` for all `x ∈ F^×`. -/
def Rem44Embedding : Prop :=
  ∀ (F L : PointedLocalField) (E : PointedExtension F L),
    (∃ e : ℕ, 1 ≤ e ∧ ∀ x : F.carrier, x ≠ 0 → ordZ L.carrier (E.ι x) = e * ordZ F.carrier x) ∧
    ∀ {n : ℕ} (φ : LRVpt.Formula (Fin n ⊕ Fin 0)), φ.IsQF →
      ∀ x : Fin n → F.carrier, F.HoldsAt φ x Fin.elim0 ↔ L.HoldsAt φ (E.ι ∘ x) Fin.elim0

/-- **Remark 4.4 (1)**, the consequences for the data of Theorem 4.2. (The rest of (1), the
decomposition of `V_{i,b}` into generalized algebraic varieties over the residue field in the sense of
[HK, §1.4] and the comparison with [HK, Theorem 1.3], has no declaration: the notion of generalized
algebraic variety is not formalized, and the comparison is with the literature.) Let `ι : F → L` be a finite
extension with `ϖ_L = ϖ_F`, with ramification index `e`, and `b` a tuple in `F`. For any tuples
`(β_i, V_i, ℓ_i, c_i, Δ_i, h_i, g_i)`:
* `L ⊨ β_i(ι b)` iff `F ⊨ β_i(b)`: the same indices occur in (4.1) for all `L`;
* if the formula for `c_i` defines a tuple of nonzero elements at `b` in `F` and at `ι b` in `L`,
  then the tuple in `L` is the image of the tuple in `F`, `val_L(c_i(ι b)) = e · val_F(c_i(b))`, and
  `Δ_i(L, ι b) = {γ | (γ, e · val_F(c_i(b))) ∈ Δ_i}` depends only on `e`. -/
def Rem44Data : Prop :=
  ∀ (F L : PointedLocalField) (E : PointedExtension F L) (e : ℕ),
    (∀ x : F.carrier, x ≠ 0 → ordZ L.carrier (E.ι x) = e * ordZ F.carrier x) →
    ∀ {p l r : ℕ} (β : Fin r → LRVpt.Formula (Fin p ⊕ Fin 0)) (D : Fin r → UnifTerm p l),
      (∀ i, (β i).IsQF) → (∀ i, (D i).c.IsQF) →
      ∀ b : Fin p → F.carrier,
        (∀ i, L.HoldsAt (β i) (E.ι ∘ b) Fin.elim0 ↔ F.HoldsAt (β i) b Fin.elim0) ∧
        ∀ i, DefinesNonzeroVFL (D i).c F (F.assign b Fin.elim0) →
          DefinesNonzeroVFL (D i).c L (L.assign (E.ι ∘ b) Fin.elim0) →
          (vfTupleL (D i).c L (L.assign (E.ι ∘ b) Fin.elim0) =
              (vfTupleL (D i).c F (F.assign b Fin.elim0)).map (fun z => E.ι ∘ z)) ∧
          (D i).expL L (E.ι ∘ b) = (e : ℤ) • (D i).expL F b ∧
          (D i).deltaL L (E.ι ∘ b) =
            {γ | (fun j => ((Fin.append γ ((e : ℤ) • (D i).expL F b) j : ℤ) : ℚ)) ∈ (D i).Δ.eval ℚ}

/-- The object `(1 + 𝔪, ω)` of `μVF[1]` of Remark 4.4 (2), over a point: `A = rv⁻¹(1) = 1 + 𝔪`
and `ω = vv(ϖ)/2`, presented by `(2, τ)` with `τ = rv(ϖ)` (allowed by Lemma I.2.2). -/
def rem44Code : VFCode 0 0 1 where
  m := 0
  dom := (PtTerm.rv (Term.var (Sum.inr (Sum.inl 0)))).equal PtTerm.rvOne
  form := ⟨1, fun _ => ⟨2, by norm_num, (Term.var (Sum.inr 0)).equal (PtTerm.rv tPt)⟩⟩

/-- **Remark 4.4 (2).** `(1 + 𝔪, vv(ϖ)/2)` is a quantifier-free definable object of `μVF[1]` over
a point (in every model of `ACVFpt`), with `l = 0`; and if `ϖ_L` is a uniformizer then its integral
is `q_L^{-1/2}`, so exponents that are not integers occur in (4.1). -/
def Rem44Example : Prop :=
  rem44Code.IsQF ∧
  (∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt → rem44Code.IsFamily ⊤ ϖ) ∧
  ∀ L : PointedLocalField, ordZ L.carrier L.point = 1 →
    rem44Code.volL L Fin.elim0 Fin.elim0 = (L.q : ℝ≥0∞) ^ (-(1 / 2 : ℝ))

/-! ## Fact 4.5 -/

/-- The kind of a linear condition `a · x ⋈ c`. -/
inductive LinRel
  | eq
  | le
  | lt

/-- `a ⋈ c` for integers. -/
def LinRel.Holds : LinRel → ℤ → ℤ → Prop
  | .eq, a, c => a = c
  | .le, a, c => a ≤ c
  | .lt, a, c => a < c

/-- `P ⊆ ℤ^ℓ` is the set of the integral solutions of a finite system of linear equations and
inequalities with integer coefficients and integer constant terms. -/
def IsIntSolutionSet {ℓ : ℕ} (P : Set (Fin ℓ → ℤ)) : Prop :=
  ∃ (n : ℕ) (a : Fin n → Fin ℓ → ℤ) (rel : Fin n → LinRel) (c : Fin n → ℤ),
    P = {x | ∀ i, (rel i).Holds (∑ j, a i j * x j) (c i)}

/-- `v + ℕ w_1 + ⋯ + ℕ w_d = {v + ∑_ν k_ν w_ν | k ∈ ℕ^d}`. -/
def linSet {ℓ d : ℕ} (v : Fin ℓ → ℤ) (w : Fin d → Fin ℓ → ℤ) : Set (Fin ℓ → ℤ) :=
  {x | ∃ k : Fin d → ℕ, x = v + ∑ ν, (k ν : ℤ) • w ν}

/-- **Fact 4.5.** The set of the integral solutions of a finite system of linear equations and
inequalities with integer coefficients and constant terms is a finite disjoint union of sets
`v + ℕ w_1 + ⋯ + ℕ w_d` with `w_1, …, w_d` linearly independent (`d = 0` allowed). -/
def Fact45 : Prop :=
  ∀ {ℓ : ℕ} (P : Set (Fin ℓ → ℤ)), IsIntSolutionSet P →
    ∃ (n : ℕ) (d : Fin n → ℕ) (v : Fin n → Fin ℓ → ℤ) (w : (i : Fin n) → Fin (d i) → Fin ℓ → ℤ),
      (∀ i, LinearIndependent ℤ (w i)) ∧ P = ⋃ i, linSet (v i) (w i) ∧
      Pairwise fun i j => Disjoint (linSet (v i) (w i)) (linSet (v j) (w j))

/-! ## Corollary 4.6 -/

/-- A term (4.5) `X^{a_0} T^{β_0} ∏_{ν ≤ d} (1 - X^{-a_ν} T^{β_ν})^{-1}` with `a_0 ∈ ℤ`,
`a_1, …, a_d ∈ ℤ_{≥ 1}`, `β_0, …, β_d ∈ ℕ^l`. -/
structure DenefTerm (l : ℕ) where
  a0 : ℤ
  β0 : Fin l → ℕ
  d : ℕ
  a : Fin d → ℕ+
  β : Fin d → Fin l → ℕ

/-- `T^β = ∏_j T_j^{β_j}`. -/
def monoT {l : ℕ} (T : Fin l → ℝ) (β : Fin l → ℕ) : ℝ :=
  ∏ j, T j ^ β j

/-- The value of a term (4.5) at `(X, T) ∈ ℝ × ℝ^l`. -/
def DenefTerm.eval {l : ℕ} (τ : DenefTerm l) (X : ℝ) (T : Fin l → ℝ) : ℝ :=
  X ^ τ.a0 * monoT T τ.β0 * ∏ ν, (1 - X ^ (-((τ.a ν : ℕ) : ℤ)) * monoT T (τ.β ν))⁻¹

/-- A rational function `R ∈ ℚ(X, T_1, …, T_l)` given as a finite sum of terms (4.5), and its value
at `(X, T)`. -/
def denefEval {l : ℕ} (R : List (DenefTerm l)) (X : ℝ) (T : Fin l → ℝ) : ℝ :=
  (R.map fun τ => τ.eval X T).sum

/-- `(q_L, q_L^{-s_1}, …, q_L^{-s_l})`. -/
def qPowNeg (L : PointedLocalField) {l : ℕ} (s : Fin l → ℝ) : Fin l → ℝ :=
  fun j => (L.q : ℝ) ^ (-(s j))

/-- The integral of Corollary 4.6: `∫_{𝒪_L^k} ∏_j abs(F_j(x))_L^{s_j} dμ_L`. -/
def denefIntegral0 (L : PointedLocalField) {k l : ℕ} (F : Fin l → MvPolynomial (Fin k) ℤ)
    (s : Fin l → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in intPoints L k, ∏ j, absL L (MvPolynomial.aeval x (F j)) ^ (s j) ∂(haarPi L.carrier k)

/-- The integral of Corollary 4.6, with parameters: `∫_{𝒪_L^k} ∏_j abs(F_j(b, x))_L^{s_j} dμ_L`. -/
def denefIntegral (L : PointedLocalField) {p k l : ℕ} (F : Fin l → MvPolynomial (Fin (p + k)) ℤ)
    (b : Fin p → L.carrier) (s : Fin l → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in intPoints L k, ∏ j, absL L (polyAt L (F j) b x) ^ (s j) ∂(haarPi L.carrier k)

/-- The term of Corollary 4.6 that belongs to `(V, ℓ, R)`:
`abs(V_b(L)) (q_L - 1)^ℓ R(q_L, q_L^{-s_1}, …, q_L^{-s_l})`. -/
def denefTermL (L : PointedLocalField) {p l m : ℕ}
    (V : LRVpt.Formula ((Fin p ⊕ Fin 0) ⊕ (Fin 0 ⊕ Fin m))) (ℓ : ℕ) (R : List (DenefTerm l))
    (b : Fin p → L.carrier) (s : Fin l → ℝ) : ℝ≥0∞ :=
  ((fibreRVL V L b).encard : ℝ≥0∞) * ((L.q : ℝ≥0∞) - 1) ^ ℓ *
    ENNReal.ofReal (denefEval R L.q (qPowNeg L s))

/-- **Corollary 4.6.** For nonzero `F_1, …, F_l ∈ ℤ[x_1, …, x_k]` there are `N`, finitely many
quantifier-free sets `V_i ⊆ RV^{m_i}` over `𝕊_ϖ` on each of which `vrv` is constant (in `𝕌`),
integers `ℓ_i ≥ 0` and rational functions `R_i`, each a finite sum of terms (4.5), such that for
every `L ∈ 𝔏` with `p_L > N` and `ϖ_L` a uniformizer, `V_i(L) ⊆ RV(L)^{m_i}` with `vrv` constant on
it, and for every `s ∈ ℝ^l_{>0}`
`∫_{𝒪_L^k} ∏_j abs(F_j(x))_L^{s_j} dμ_L = ∑_i abs(V_i(L)) (q_L - 1)^{ℓ_i} R_i(q_L, q_L^{-s})`;
in particular, for each such `L` the integral is finite and is a rational function of
`q_L^{-s_1}, …, q_L^{-s_l}` with rational coefficients. -/
def Cor46 : Prop :=
  ∀ {k l : ℕ} (F : Fin l → MvPolynomial (Fin k) ℤ), (∀ j, F j ≠ 0) →
    ∃ (N r : ℕ) (m : Fin r → ℕ) (V : (i : Fin r) → LRVpt.Formula ((Fin 0 ⊕ Fin 0) ⊕ (Fin 0 ⊕ Fin (m i))))
      (ℓ : Fin r → ℕ) (R : Fin r → List (DenefTerm l)),
      (∀ i, (V i).IsQF) ∧
      (∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt → ∀ i, VrvConstFibres ϖ ⊤ (V i)) ∧
      ∀ L : PointedLocalField, N < L.p → ordZ L.carrier L.point = 1 →
        (∀ i, VrvConstL (V i) L Fin.elim0) ∧
        (∀ s : Fin l → ℝ, (∀ j, 0 < s j) →
          denefIntegral0 L F s = ∑ i, denefTermL L (V i) (ℓ i) (R i) Fin.elim0 s) ∧
        ∃ P Q : MvPolynomial (Fin l) ℚ, ∀ s : Fin l → ℝ, (∀ j, 0 < s j) →
          MvPolynomial.aeval (qPowNeg L s) Q ≠ 0 ∧ denefIntegral0 L F s ≠ ⊤ ∧
          (denefIntegral0 L F s).toReal =
            MvPolynomial.aeval (qPowNeg L s) P / MvPolynomial.aeval (qPowNeg L s) Q

/-- The hypothesis of the family form of Corollary 4.6 (for Remark 6.1 (3)): the valuation of an
element of `VF^×` defined from `b ∈ B` (by a quantifier-free formula) is `n · vv(ϖ)` for an integer
`n` that does not depend on `b` or on the model. Over `𝕊_ϖ` itself (`p = 0`) this is
`Γ(𝕊_ϖ) = ℤ vv(ϖ)`. Without such a hypothesis the `R_i` must depend on `b`. -/
def ValuesInZPi {p : ℕ} (B : LRVpt.Formula (Fin p ⊕ Fin 0)) : Prop :=
  ∀ φ : LRVpt.Formula ((Fin p ⊕ Fin 0) ⊕ (Fin 1 ⊕ Fin 0)), φ.IsQF →
    (∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt →
      ∀ b : Fin p ⊕ Fin 0 → K, IsSorted b → Holds ϖ B b → DefinesNonzeroVF ϖ φ b) →
    ∃ n : ℤ, ∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt →
      ∀ b : Fin p ⊕ Fin 0 → K, IsSorted b → Holds ϖ B b →
        ∀ z : K, iVF z → Holds ϖ φ (Sum.elim b (Sum.elim (fun _ => z) Fin.elim0)) →
          Holds ϖ (valEqPiPowF n) ![z]

/-- The parameters in `B` are integral: `val(b_i) ≥ 0` for every `b ∈ B` in every model of
`ACVFpt` (`rv(1) ≤ rv(b_i)` in the order of `RV`). Needed in the family form of Corollary 4.6 so that
the `β_0` in (4.5) are in `ℕ^l` (for `B = {1/ϖ}` and `F = y x` the integral is `q_L^{s}` times
`∫ abs(x)^s`). -/
def IntegralParams {p : ℕ} (B : LRVpt.Formula (Fin p ⊕ Fin 0)) : Prop :=
  ∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt →
    ∀ b : Fin p ⊕ Fin 0 → K, IsSorted b → Holds ϖ B b →
      ∀ i, Holds ϖ (PtTerm.le PtTerm.rvOne (PtTerm.rv (Term.var (0 : Fin 1)))) ![b (Sum.inl i)]

open Classical in
/-- **Corollary 4.6, family form** (for Remark 6.1 (3)). For `F_j ∈ ℤ[y, x]` and a quantifier-free
`B ⊆ VF^p` satisfying `ValuesInZPi` and `IntegralParams`, there are `N`, quantifier-free `β_i(y)`, quantifier-free
`V_i ⊆ B × RV^{m_i}` with `vrv` constant on the fibres, `ℓ_i` and `R_i` (finite sums of terms (4.5),
independent of `L` and `b`) such that for every `L ∈ 𝔏` with `p_L > N` and `ϖ_L` a uniformizer, every
`b ∈ B(L)` and every `s ∈ ℝ^l_{>0}`,
`∫_{𝒪_L^k} ∏_j abs(F_j(b, x))_L^{s_j} dμ_L = ∑_{i : L ⊨ β_i(b)} abs(V_{i,b}(L)) (q_L - 1)^{ℓ_i} R_i(q_L, q_L^{-s})`.
(The `F_j(b, ·)` need not be nonzero.) -/
def Cor46Family : Prop :=
  ∀ {p k l : ℕ} (B : LRVpt.Formula (Fin p ⊕ Fin 0)) (F : Fin l → MvPolynomial (Fin (p + k)) ℤ),
    B.IsQF → ValuesInZPi B → IntegralParams B →
    ∃ (N r : ℕ) (β : Fin r → LRVpt.Formula (Fin p ⊕ Fin 0)) (m : Fin r → ℕ)
      (V : (i : Fin r) → LRVpt.Formula ((Fin p ⊕ Fin 0) ⊕ (Fin 0 ⊕ Fin (m i))))
      (ℓ : Fin r → ℕ) (R : Fin r → List (DenefTerm l)),
      (∀ i, (β i).IsQF) ∧ (∀ i, (V i).IsQF) ∧
      (∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt → ∀ i, VrvConstFibres ϖ B (V i)) ∧
      ∀ L : PointedLocalField, N < L.p → ordZ L.carrier L.point = 1 →
      ∀ b : Fin p → L.carrier, L.HoldsAt B b Fin.elim0 →
        (∀ i, VrvConstL (V i) L b) ∧
        ∀ s : Fin l → ℝ, (∀ j, 0 < s j) →
          denefIntegral L F b s =
            ∑ i, if L.HoldsAt (β i) b Fin.elim0 then denefTermL L (V i) (ℓ i) (R i) b s else 0

/-! ## Remark 4.7 -/

/-- **Remark 4.7 (2).** `μ_L(𝒪_L^k) = q_L^k` (with `μ_L(𝔪_L) = 1`), so for the normalization in which
`𝒪_L` has measure `1` the integral of Corollary 4.6 is to be divided by `q_L^k`. -/
def Rem47Normalization : Prop :=
  ∀ (L : PointedLocalField) (k : ℕ), haarPi L.carrier k (intPoints L k) = (L.q : ℝ≥0∞) ^ k

/-- The candidate poles of a list of terms: the rationals `-a_ν/β_ν` with `β_ν > 0`. -/
def denefPoles (R : List (DenefTerm 1)) : Set ℝ :=
  {x | ∃ τ ∈ R, ∃ ν : Fin τ.d, 0 < τ.β ν 0 ∧ x = -((τ.a ν : ℕ) : ℝ) / (τ.β ν 0 : ℝ)}

/-- **Remark 4.7 (3)** (`l = 1`). In the setting of Corollary 4.6 (with data as there: quantifier-free
`V_i` on which `vrv` is constant, `ℓ_i`, `R_i`, and the identity of Corollary 4.6), for every `L` with
`p_L > N` and `ϖ_L` a uniformizer, the integral extends to a meromorphic function `Z` on `ℂ` that
agrees with it on `s > 0` and is analytic at every `s` whose real part is not in the finite set of the
`-a_ν/β_ν` with `β_ν > 0`, which does not depend on `L`. -/
def Rem47Poles : Prop :=
  ∀ {k : ℕ} (F : Fin 1 → MvPolynomial (Fin k) ℤ), (∀ j, F j ≠ 0) →
    ∃ (N r : ℕ) (m : Fin r → ℕ) (V : (i : Fin r) → LRVpt.Formula ((Fin 0 ⊕ Fin 0) ⊕ (Fin 0 ⊕ Fin (m i))))
      (ℓ : Fin r → ℕ) (R : Fin r → List (DenefTerm 1)),
      (⋃ i, denefPoles (R i)).Finite ∧
      (∀ i, (V i).IsQF) ∧
      (∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt → ∀ i, VrvConstFibres ϖ ⊤ (V i)) ∧
      ∀ L : PointedLocalField, N < L.p → ordZ L.carrier L.point = 1 →
        (∀ i, VrvConstL (V i) L Fin.elim0) ∧
        (∀ s : Fin 1 → ℝ, (∀ j, 0 < s j) →
          denefIntegral0 L F s = ∑ i, denefTermL L (V i) (ℓ i) (R i) Fin.elim0 s) ∧
        ∃ Z : ℂ → ℂ, MeromorphicOn Z Set.univ ∧
          (∀ s : ℝ, 0 < s → Z s = ((denefIntegral0 L F (fun _ => s)).toReal : ℂ)) ∧
          ∀ s : ℂ, s.re ∉ ⋃ i, denefPoles (R i) → AnalyticAt ℂ Z s

/-! ## Proposition 4.1 -/

/-- An object `(I, σ)` of `μΓ[m]` over `𝕊_ϖ`: `I^♯ ⊆ RV^m × RV_∞^a`, where the last `a` coordinates
are tags indexing the pieces of the disjoint union, and a presentation `(n, τ)` of `σ ∘ vrv` on
`I^♯`. The tags may be any finite set of points of `RV_∞^a` (not only distinct constants such as
`1`, `∞`), which includes the paper's finite disjoint unions `I_1 ⊔ ⋯ ⊔ I_e`. -/
structure GammaCode (m : ℕ) where
  a : ℕ
  dom : LRVpt.Formula ((Fin 0 ⊕ Fin 0) ⊕ Fin (m + a))
  pres : PresCode ((Fin 0 ⊕ Fin 0) ⊕ Fin (m + a))

namespace GammaCode

variable {m : ℕ} (I : GammaCode m)

/-- All the formulas of the code are quantifier-free. -/
def IsQF : Prop := I.dom.IsQF ∧ I.pres.IsQF

/-- The assignment of `(w, τ)` in `K`. -/
def assignK {K : Type} (w : Fin m → K) (τ : Fin I.a → K) : (Fin 0 ⊕ Fin 0) ⊕ Fin (m + I.a) → K :=
  Sum.elim (Sum.elim Fin.elim0 Fin.elim0) (Fin.append w τ)

/-- In the model `K`: `(I, σ)` is an object of `μΓ[m]`. The tags take finitely many values; every
point `(w, τ)` has `w ∈ RV^m`; each tag fibre `I^♯_τ` is a union of fibres of `vrv`; the presentation
defines a function `I^♯ → RV`; and `σ ∘ vrv` depends only on `vrv(w)` and the tag. -/
def IsObject {K : Type} [LRV.Structure K] (ϖ : K) : Prop :=
  {τ : Fin I.a → K | (∀ i, iRV (τ i)) ∧ ∃ w : Fin m → K, (∀ i, iRV (w i)) ∧
      Holds ϖ I.dom (I.assignK w τ)}.Finite ∧
  (∀ (w : Fin m → K) (τ : Fin I.a → K), (∀ i, iRV (w i)) → (∀ i, iRV (τ i)) →
    Holds ϖ I.dom (I.assignK w τ) → ∀ i, w i ≠ iRVZero) ∧
  (∀ (w w' : Fin m → K) (τ : Fin I.a → K), (∀ i, iRV (w i)) → (∀ i, iRV (w' i)) →
    (∀ i, iRV (τ i)) → (∀ i, w' i ≠ iRVZero) → Holds ϖ I.dom (I.assignK w τ) →
    (∀ i, Holds ϖ (vrvEqF (Term.var (0 : Fin 2)) (Term.var 1)) ![w i, w' i]) →
    Holds ϖ I.dom (I.assignK w' τ)) ∧
  (∀ (w : Fin m → K) (τ : Fin I.a → K), (∀ i, iRV (w i)) → (∀ i, iRV (τ i)) →
    Holds ϖ I.dom (I.assignK w τ) →
    ∃ t : K, iRV t ∧ t ≠ iRVZero ∧ Holds ϖ I.pres.graph (Sum.elim (I.assignK w τ) fun _ => t) ∧
      ∀ t' : K, iRV t' → Holds ϖ I.pres.graph (Sum.elim (I.assignK w τ) fun _ => t') → t' = t) ∧
  ∀ (w w' : Fin m → K) (τ : Fin I.a → K) (t t' : K), (∀ i, iRV (w i)) → (∀ i, iRV (w' i)) →
    (∀ i, iRV (τ i)) → iRV t → iRV t' →
    Holds ϖ I.dom (I.assignK w τ) → Holds ϖ I.dom (I.assignK w' τ) →
    (∀ i, Holds ϖ (vrvEqF (Term.var (0 : Fin 2)) (Term.var 1)) ![w i, w' i]) →
    Holds ϖ I.pres.graph (Sum.elim (I.assignK w τ) fun _ => t) →
    Holds ϖ I.pres.graph (Sum.elim (I.assignK w' τ) fun _ => t') →
    Holds ϖ (vrvEqF (Term.var (0 : Fin 2)) (Term.var 1)) ![t, t']

/-- The assignment of `(w, τ)` in `L`, `w ∈ RV(L)^m`. -/
def assignL (L : PointedLocalField) (w : Fin m → RVLUnit L.carrier) (τ : Fin I.a → L.RV) :
    (Fin 0 ⊕ Fin 0) ⊕ Fin (m + I.a) → L.K :=
  Sum.elim (L.assign Fin.elim0 Fin.elim0) (L.rvAssign (Fin.append (fun i => some (w i)) τ))

/-- `I(L) = vrv(I^♯(L))`: the pairs `(τ, γ)` of a tag `τ` and `γ ∈ ℤ^m` with `γ = vrv(w)` for some
`(w, τ) ∈ I^♯(L)`, `w ∈ RV(L)^m` (the disjoint union of the `I_j(L)`). -/
def pointsL (L : PointedLocalField) : Set ((Fin I.a → L.RV) × (Fin m → ℤ)) :=
  {x | ∃ w : Fin m → RVLUnit L.carrier, Holds L.pt I.dom (I.assignL L w x.1) ∧
    ∀ i, vrvZ L.carrier (w i) = x.2 i}

open Classical in
/-- `σ(τ, γ)`: the value of `σ ∘ vrv` at a point `(w, τ) ∈ I^♯(L)` with `vrv(w) = γ` (a chosen
one; for `p_L` large it does not depend on the choice, `GammaWellDefined`); `∞` off `I(L)`. -/
def sigmaL (L : PointedLocalField) (x : (Fin I.a → L.RV) × (Fin m → ℤ)) : WithTop ℚ :=
  if h : x ∈ I.pointsL L then I.pres.valueL L (I.assignL L h.choose x.1) else ⊤

/-- `ev^Γ_L(I, σ) = ∑_{γ ∈ I(L)} q_L^{-σ_I(γ)}`, `σ_I(γ) = σ(γ) + ∑_i γ_i`. -/
def evGammaL (L : PointedLocalField) : ℝ≥0∞ :=
  ∑' x : I.pointsL L, qpowQ L.carrier (I.sigmaL L x + (((∑ i, x.1.2 i : ℤ) : ℚ) : WithTop ℚ))

end GammaCode

/-- `𝐗 ⊗ (I, σ)` for an object `𝐗 = (X, f, ω)` of `μRV[r]` over `𝕊_ϖ` (in the paper, of `μRES[r]`):
the object `(X × I^♯, f × id, ω + σ ∘ vrv)` of `μRV[r + m]` on the right-hand side of (I.2.2), with
the tags of `I^♯` as additional coordinates. -/
def tensor {r m : ℕ} (X : RVCode 0 0 r) (I : GammaCode m) : RVCode 0 0 (r + m) where
  m := X.m + (m + I.a)
  dom := X.dom.relabel (Sum.elim Sum.inl (fun j => Sum.inr (Fin.castAdd (m + I.a) j))) ⊓
    I.dom.relabel (Sum.elim Sum.inl (fun j => Sum.inr (Fin.natAdd X.m j)))
  graph := X.graph.relabel (Sum.elim (Sum.elim (fun j => Sum.inl (Sum.inl j))
      (fun j => Sum.inl (Sum.inr (Fin.castAdd (m + I.a) j)))) (fun i => Sum.inr (Fin.castAdd m i))) ⊓
    Formula.iInf fun i : Fin m =>
      (Term.var (Sum.inr (Fin.natAdd r i) : ((Fin 0 ⊕ Fin 0) ⊕ Fin (X.m + (m + I.a))) ⊕ Fin (r + m))).equal
        (Term.var (Sum.inl (Sum.inr (Fin.natAdd X.m (Fin.castAdd I.a i)))))
  form := ⟨X.form.r + 1, Fin.lastCases
    (I.pres.relabel (Sum.elim Sum.inl (fun j => Sum.inr (Fin.natAdd X.m j))))
    (fun j => (X.form.pres j).relabel (Sum.elim Sum.inl (fun j => Sum.inr (Fin.castAdd (m + I.a) j))))⟩

/-- In the model `K`, `𝐗` is an object of `μRV[r]` over `𝕊_ϖ` (Definition I.4.3 over a point). -/
def IsRVObject {r : ℕ} (X : RVCode 0 0 r) {K : Type} [LRV.Structure K] (ϖ : K) : Prop :=
  X.IsFamily ⊤ ϖ

/-- **Proposition 4.1 (1).** `ev_L(𝐗 ⊗ (I, σ)) = ev_L(𝐗) (q_L - 1)^m ev^Γ_L(I, σ)` for `p_L` large,
for an object `𝐗` of `μRV[r]` (the paper: `μRES[r]`). -/
def Prop41_1 : Prop :=
  ∀ {r m : ℕ} (X : RVCode 0 0 r) (I : GammaCode m), X.IsQF → I.IsQF →
    (∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt →
      IsRVObject X ϖ ∧ I.IsObject ϖ) →
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p →
      (tensor X I).evL L Fin.elim0 Fin.elim0 =
        X.evL L Fin.elim0 Fin.elim0 * ((L.q : ℝ≥0∞) - 1) ^ m * I.evGammaL L

/-- **The sentence before Proposition 4.1.** For `p_L` large, `σ(γ)` does not depend on the point
`u ∈ I^♯(L)` with `vrv(u) = γ`. -/
def GammaWellDefined : Prop :=
  ∀ {m : ℕ} (I : GammaCode m), I.IsQF →
    (∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt → I.IsObject ϖ) →
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p →
      ∀ (w w' : Fin m → RVLUnit L.carrier) (τ : Fin I.a → L.RV),
        Holds L.pt I.dom (I.assignL L w τ) → Holds L.pt I.dom (I.assignL L w' τ) →
        (∀ i, vrvZ L.carrier (w i) = vrvZ L.carrier (w' i)) →
        I.pres.valueL L (I.assignL L w τ) = I.pres.valueL L (I.assignL L w' τ)

/-- A morphism `(I, σ) → (J, ρ)` of `μΓ[m]` in the model `K`, given by a formula `θ(w, τ; w', τ')`:
`θ` is the graph of a bijection `F^♯ : I^♯ → J^♯` (between points with `w, w' ∈ RV^m` and tags in
`RV_∞`), whose `vrv`-contraction `F` is a function (`vrv(w')` and `τ'` depend only on `vrv(w)` and `τ`),
and `σ_I = ρ_J ∘ F`: `(1/n_I) vrv(τ_I(w, τ)) + ∑ vrv(w) = (1/n_J) vrv(τ_J(w', τ')) + ∑ vrv(w')`,
written with cleared denominators. -/
def IsGammaIso {m : ℕ} (I J : GammaCode m) (θ : LRVpt.Formula (Fin ((m + I.a) + (m + J.a))))
    {K : Type} [LRV.Structure K] (ϖ : K) : Prop :=
  let Pt (n : ℕ) := {v : Fin n → K // ∀ i, iRV (v i)}
  let inI (w : Fin m → K) (τ : Fin I.a → K) := Holds ϖ I.dom (I.assignK w τ)
  let inJ (w : Fin m → K) (τ : Fin J.a → K) := Holds ϖ J.dom (J.assignK w τ)
  let graph (w : Fin m → K) (τ : Fin I.a → K) (w' : Fin m → K) (τ' : Fin J.a → K) :=
    Holds ϖ θ (Fin.append (Fin.append w τ) (Fin.append w' τ'))
  let sameV (w w' : Fin m → K) := ∀ i, Holds ϖ (vrvEqF (Term.var (0 : Fin 2)) (Term.var 1)) ![w i, w' i]
  (∀ (w : Pt m) (τ : Pt I.a), inI w.1 τ.1 →
    ∃ w' : Pt m, ∃ τ' : Pt J.a, inJ w'.1 τ'.1 ∧ graph w.1 τ.1 w'.1 τ'.1 ∧
      ∀ (w'' : Pt m) (τ'' : Pt J.a), graph w.1 τ.1 w''.1 τ''.1 → w''.1 = w'.1 ∧ τ''.1 = τ'.1) ∧
  (∀ (w' : Pt m) (τ' : Pt J.a), inJ w'.1 τ'.1 →
    ∃ w : Pt m, ∃ τ : Pt I.a, inI w.1 τ.1 ∧ graph w.1 τ.1 w'.1 τ'.1 ∧
      ∀ (w'' : Pt m) (τ'' : Pt I.a), inI w''.1 τ''.1 → graph w''.1 τ''.1 w'.1 τ'.1 →
        w''.1 = w.1 ∧ τ''.1 = τ.1) ∧
  (∀ (w₁ w₂ w₁' w₂' : Pt m) (τ : Pt I.a) (τ₁' τ₂' : Pt J.a), inI w₁.1 τ.1 → inI w₂.1 τ.1 →
    sameV w₁.1 w₂.1 → graph w₁.1 τ.1 w₁'.1 τ₁'.1 → graph w₂.1 τ.1 w₂'.1 τ₂'.1 →
      sameV w₁'.1 w₂'.1 ∧ τ₁'.1 = τ₂'.1) ∧
  ∀ (w w' : Pt m) (τ : Pt I.a) (τ' : Pt J.a) (t t' : K), iRV t → iRV t' →
    inI w.1 τ.1 → graph w.1 τ.1 w'.1 τ'.1 →
    Holds ϖ I.pres.graph (Sum.elim (I.assignK w.1 τ.1) fun _ => t) →
    Holds ϖ J.pres.graph (Sum.elim (J.assignK w'.1 τ'.1) fun _ => t') →
    Holds ϖ (vrvEqF
        (rvMulT (rvPowT (Term.var (0 : Fin (2 + m + m))) J.pres.n)
          (rvProdT (fun i => Term.var (Fin.castAdd m (Fin.natAdd 2 i)))
            (fun _ => I.pres.n * J.pres.n)))
        (rvMulT (rvPowT (Term.var 1) I.pres.n)
          (rvProdT (fun i => Term.var (Fin.natAdd (2 + m) i)) (fun _ => I.pres.n * J.pres.n))))
      (Fin.append (Fin.append ![t, t'] w.1) w'.1)

/-- **Proposition 4.1 (2).** If `(I, σ)` and `(J, ρ)` are isomorphic in `μΓ[m]` (by a
quantifier-free `θ` over `𝕊_ϖ`, in every model of `ACVFpt`) then `ev^Γ_L(I, σ) = ev^Γ_L(J, ρ)` for
`p_L` large. -/
def Prop41_2 : Prop :=
  ∀ {m : ℕ} (I J : GammaCode m) (θ : LRVpt.Formula (Fin ((m + I.a) + (m + J.a)))),
    I.IsQF → J.IsQF → θ.IsQF →
    (∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt →
      I.IsObject ϖ ∧ J.IsObject ϖ ∧ IsGammaIso I J θ ϖ) →
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → I.evGammaL L = J.evGammaL L

/-- In the model `K`, the formula `δS(d)` (one variable of sort `RV`) defines `δ^♯` for an element
`δ ∈ Γ`: a nonempty set of points of `RV` with the same `vrv`, closed under `vrv`-equivalence. -/
def IsGammaPoint (δS : LRVpt.Formula (Fin 1)) {K : Type} [LRV.Structure K] (ϖ : K) : Prop :=
  (∃ d : K, iRV d ∧ d ≠ iRVZero ∧ Holds ϖ δS ![d]) ∧
  (∀ d : K, iRV d → Holds ϖ δS ![d] → d ≠ iRVZero) ∧
  (∀ d d' : K, iRV d → iRV d' → Holds ϖ δS ![d] → Holds ϖ δS ![d'] →
    Holds ϖ (vrvEqF (Term.var (0 : Fin 2)) (Term.var 1)) ![d, d']) ∧
  ∀ d d' : K, iRV d → iRV d' → d' ≠ iRVZero → Holds ϖ δS ![d] →
    Holds ϖ (vrvEqF (Term.var (0 : Fin 2)) (Term.var 1)) ![d, d'] → Holds ϖ δS ![d']

/-- In the model `K`, `(J, ρ) = (I + δ e_i, σ_δ)` with `σ_δ(η) = σ(η - δ e_i) - δ`: `(w', τ) ∈ J^♯` iff
`w' = w · d e_i` (the `i`-th coordinate multiplied by `d`) for some `(w, τ) ∈ I^♯` and `d ∈ δ^♯`, the
tags agree, and then `(1/n_J) vrv(τ_J(w', τ)) = (1/n_I) vrv(τ_I(w, τ)) - vrv(d)`. -/
def IsTranslate {m : ℕ} (I J : GammaCode m) (hJ : J.a = I.a) (δS : LRVpt.Formula (Fin 1))
    (i : Fin m) {K : Type} [LRV.Structure K] (ϖ : K) : Prop :=
  let mulAt (w : Fin m → K) (d : K) : Fin m → K :=
    Function.update w i (Structure.funMap (L := LRV) Fn.rvMul ![w i, d])
  (∀ (w' : Fin m → K) (τ : Fin I.a → K), (∀ j, iRV (w' j)) → (∀ j, iRV (τ j)) →
    (Holds ϖ J.dom (J.assignK w' (τ ∘ Fin.cast hJ)) ↔
      ∃ (w : Fin m → K) (d : K), (∀ j, iRV (w j)) ∧ iRV d ∧ Holds ϖ δS ![d] ∧
        Holds ϖ I.dom (I.assignK w τ) ∧ w' = mulAt w d)) ∧
  ∀ (w : Fin m → K) (τ : Fin I.a → K) (d t t' : K), (∀ j, iRV (w j)) → (∀ j, iRV (τ j)) →
    iRV d → iRV t → iRV t' → Holds ϖ δS ![d] → Holds ϖ I.dom (I.assignK w τ) →
    Holds ϖ I.pres.graph (Sum.elim (I.assignK w τ) fun _ => t) →
    Holds ϖ J.pres.graph (Sum.elim (J.assignK (mulAt w d) (τ ∘ Fin.cast hJ)) fun _ => t') →
    Holds ϖ (vrvEqF (rvMulT (rvPowT (Term.var (0 : Fin 3)) I.pres.n)
        (rvPowT (Term.var 2) (I.pres.n * J.pres.n))) (rvPowT (Term.var 1) J.pres.n)) ![t', t, d]

/-- **Proposition 4.1 (3).** Let `δ ∈ Γ` be a definable element (`δ^♯` given by `δS`) such that there
is a definable function `c : X → δ^♯` (given by its graph), for an object `𝐗` of `μRV[r]` (the paper:
`μRES[r]`). Then for `p_L` large, either `X(L) = ∅`, or `δ^♯(L) ≠ ∅` and
`ev^Γ_L(I + δ e_i, σ_δ) = ev^Γ_L(I, σ)`, where `(I + δ e_i, σ_δ)` is given by a code `J` related to
`I` by `IsTranslate`. -/
def Prop41_3 : Prop :=
  ∀ {r m : ℕ} (X : RVCode 0 0 r) (I J : GammaCode m) (hJ : J.a = I.a) (δS : LRVpt.Formula (Fin 1))
    (i : Fin m) (c : LRVpt.Formula ((Fin 0 ⊕ Fin 0) ⊕ Fin (X.m + 1))),
    X.IsQF → I.IsQF → J.IsQF → δS.IsQF → c.IsQF →
    (∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt →
      IsRVObject X ϖ ∧ I.IsObject ϖ ∧ J.IsObject ϖ ∧ IsGammaPoint δS ϖ ∧
      IsTranslate I J hJ δS i ϖ ∧
      ∀ u : Fin X.m → K, (∀ j, iRV (u j)) → Holds ϖ X.dom (Sum.elim (Sum.elim Fin.elim0 Fin.elim0) u) →
        ∃ d : K, iRV d ∧ Holds ϖ δS ![d] ∧
          Holds ϖ c (Sum.elim (Sum.elim Fin.elim0 Fin.elim0) (Fin.append u ![d])) ∧
          ∀ d' : K, iRV d' → Holds ϖ c (Sum.elim (Sum.elim Fin.elim0 Fin.elim0) (Fin.append u ![d'])) →
            d' = d) →
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p →
      X.pointsL L Fin.elim0 Fin.elim0 = ∅ ∨
        ((∃ d : RVLUnit L.carrier, Holds L.pt δS ![L.rvPt d]) ∧ J.evGammaL L = I.evGammaL L)

/-- **The text after Proposition 4.1**: the factor `ev^Γ_L` alone is not invariant under the
translations by `δ`; if `δ` is not the valuation of an element of `L` then `(I + δ e_i)(L)` and
`I(L)` are unrelated. Example: `m = 1`, `I = {0}` (`I^♯ = vrv⁻¹(0)`) with `σ = 0`, and
`δ = vv(ϖ)/2`, so that `(I + δ, σ_δ) = ({δ}, -δ)`; when `ϖ_L` is a uniformizer,
`ev^Γ_L(I, σ) = 1` and `ev^Γ_L(I + δ, σ_δ) = 0`. -/
def Prop41NotInvariant : Prop :=
  ∃ (I J : GammaCode 1) (hJ : J.a = I.a) (δS : LRVpt.Formula (Fin 1)),
    I.IsQF ∧ J.IsQF ∧ δS.IsQF ∧
    (∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt →
      I.IsObject ϖ ∧ J.IsObject ϖ ∧ IsGammaPoint δS ϖ ∧ IsTranslate I J hJ δS 0 ϖ) ∧
    ∀ L : PointedLocalField, ordZ L.carrier L.point = 1 →
      I.evGammaL L = 1 ∧ J.evGammaL L = 0

end SpecializingHK.PaperII.Section4
