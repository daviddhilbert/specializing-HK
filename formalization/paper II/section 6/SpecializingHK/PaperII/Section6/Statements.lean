import SpecializingHK.PaperII.Section5.Paper

/-!
# Paper II, Section 6: the encodings and the statements

This module states the results of Section 6 of paper II (`paper/uniform-integration.tex`,
"Number-field bases", Remark 6.1) as propositions. The paper-facing theorems in
`SpecializingHK.PaperII.Section6.Paper` prove them.

Setting (paper I, Section 6): `E = ℚ(ϑ)` is a number field, `P ∈ ℤ[X]` the primitive multiple of the
minimal polynomial of `ϑ` with positive leading coefficient (`PrimitivePolynomial`),
`𝕊_{E,ϖ} = dcl(ϑ, ϖ)`, `HEN_{0,E} = HEN₀ ∪ {P(ϑ) = 0}`, and `𝔏_E` the class of the triples
`(L, ϖ_L, ϑ_L)` with `(L, ϖ_L) ∈ 𝔏` and `P(ϑ_L) = 0` (`RootedLocalField P`).

Encodings (on top of those of paper I and of Sections 3–5):

* **The root as a parameter.** As in paper I, Section 6, an `L_RV(ϖ, ϑ)`-formula is an
  `L_RV(ϖ)`-formula with one more free variable of sort `VF`, the first `VF` parameter, which is
  read at a root of `P`. A set definable over `𝕊_{E,ϖ}` with parameters in `VF^p × RV_∞^q` is a
  quantifier-free formula `C` in `p + 1` `VF` parameters and `q` `RV_∞` parameters, and
  `B_C = {(y, b, c) | P(y) = 0 ∧ C(y, b, c)}` is paper I's `familyBaseE P C`.
* **Conditions in `𝕌` over `𝕊_{E,ϖ}`** are stated in every model of `ACVF ∪ {ϖ ∈ 𝔪 \ 0}`
  (`ACVFpt`) at every root `y` of `P`. For `P` irreducible over `ℚ`, by paper I's Lemma 6.1 (1)
  and (2), this is the same as the condition at one root of one saturated model (paper I's
  `setup_6_BC_families`). Conditions over every `𝕄 ⊨ HEN_{0,E}` are stated over the
  henselian realizations with a root of `P` in the base (paper I's `OnRootFibres`), as in paper I,
  Theorem 6.3.
* **Uniformity in the root.** "There is `N` such that for all `(L, ϖ_L, ϑ_L) ∈ 𝔏_E` with `p_L > N`"
  is paper I's `EventuallyOnRoots`, or written out with `∃ N, ∀ T : RootedLocalField P,
  N < T.toPointedLocalField.p → …`. One `N` serves every choice of `ϖ_L` and of the root `ϑ_L`.
* **Polynomials with coefficients in `E`** (`EPoly`). A polynomial over `E` in the variables `σ` is
  written `G(ϑ, x)/d`, with `G` a polynomial over `ℤ` in one more variable and `d ≠ 0` an integer;
  its value at a member `(L, ϖ_L, ϑ_L)` of `𝔏_E` is `G(ϑ_L, x)/d` (`EPoly.evalAt`). Every
  polynomial over `E` has such a presentation, two presentations of one polynomial have the same
  values for `p_L` large, and in characteristic zero the value is that of the polynomial under the
  embedding `E → L` given by `ϑ_L` (`EPolyFacts`).
* **Objects of `μΓ[m]` over `𝕊_{E,ϖ}`** (Proposition 4.1): `GammaCodeP p m`, Section 4's
  `GammaCode m` with `p` parameters of sort `VF`; over `𝕊_{E,ϖ}` the parameter is the root
  (`p = 1`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section4
open DiamondIntegral.Section3
open DiamondIntegral.Section2 (VF vfValue)

namespace SpecializingHK.PaperII.Section6

open SpecializingHK.PaperI
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5
open SpecializingHK.PaperI.Section6
open SpecializingHK.PaperII.Section3
open SpecializingHK.PaperII.Section4 (UnifTerm DefinesNonzeroVF DefinesNonzeroVFL VrvConstL
  VrvConstFibres fibreRVL ExpWitness unifLHS unifRHS linForm intPoints absL vfTupleL
  PointedExtension DenefTerm denefTermL qPowNeg denefPoles vrvEqF rvMulT rvPowT rvProdT)

/-! ## Theorem 3.6 over `𝕊_{E,ϖ}` -/

/-- **Theorem 3.6 (1) over `𝕊_{E,ϖ}`** (Remark 6.1, main sentence and (1)), in family form over a
quantifier-free set `C ⊆ VF^p × RV_∞^q` definable over `𝕊_{E,ϖ}`. For an `L_RV(ϖ, ϑ)`-formula
`χ_X` there are:
* polynomials `P_i ∈ ℤ[ϖ][y, b][x]`, read at `y = ϑ_L`: elements of `ℤ[ϑ, ϖ][b][x]`, and of
  `ℤ[ϑ, ϖ][x]` when there are no further parameters (`p = 0`);
* a formula `ψ` in the sort `RV`, and a quantifier-free `α` that defines `{x | rv(P_i(y, b, x)) = s_i}`
  in every valued field with a point;
* an `N` such that for every `(L, ϖ_L, ϑ_L) ∈ 𝔏_E` with `p_L > N` and every `(b, c)` with
  `(ϑ_L, b, c) ∈ C(L)`, the set `X_{L,b,c}` is
  `{x | L ⊨ ψ(c, rv(P_1(ϑ_L, b, x)), …)}`, Borel, and the disjoint union of the `A_{b,s}(L)`. -/
def Thm36_1E (P : Polynomial ℤ) : Prop :=
  ∀ {p q k : ℕ} (C : LRVpt.Formula (Fin (p + 1) ⊕ Fin q)), C.IsQF →
  ∀ (χX : LRVpt.Formula ((Fin (p + 1) ⊕ Fin q) ⊕ (Fin k ⊕ Fin 0))),
  ∃ (r : ℕ) (Pol : Fin r → MvPolynomial (Option (Fin ((p + 1) + k))) ℤ)
    (ψ : LRVpt.Formula (Fin q ⊕ Fin r))
    (α : LRVpt.Formula ((Fin (p + 1) ⊕ Fin r) ⊕ (Fin k ⊕ Fin 0))),
    IsRVFormula ψ ∧ α.IsQF ∧
    (∀ {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) (ϖ : F)
        (b : Fin (p + 1) → F) (s : Fin r → RVCalc.RV v) (x : Fin k → F),
      Holds (Sum.inl ϖ : VFRV v) α (Sum.elim (mixedAssign v b s) (mixedAssign v x Fin.elim0)) ↔
        ∀ i, RVCalc.rv v (polyEval ϖ (Fin.append b x) (Pol i)) = s i) ∧
    (∀ (L : PointedLocalField) (b : Fin (p + 1) → L.carrier) (s : Fin r → L.RV)
        (x : Fin k → L.carrier),
      L.HoldsAt₂ α b s x Fin.elim0 ↔
        ∀ i, rvL L.carrier (polyEval L.point (Fin.append b x) (Pol i)) = s i) ∧
    EventuallyOnRoots P C fun L u c =>
      (∀ x : Fin k → L.carrier, L.HoldsAt₂ χX u c x Fin.elim0 ↔
        Holds L.pt ψ (Sum.elim (L.rvAssign c)
          (L.rvAssign (fun i => rvL L.carrier (polyEval L.point (Fin.append u x) (Pol i)))))) ∧
      MeasurableSet {x : Fin k → L.carrier | L.HoldsAt₂ χX u c x Fin.elim0} ∧
      {x : Fin k → L.carrier | L.HoldsAt₂ χX u c x Fin.elim0} =
        ⋃ s ∈ {s : Fin r → L.RV | Holds L.pt ψ (Sum.elim (L.rvAssign c) (L.rvAssign s))},
          {x | L.HoldsAt₂ α u s x Fin.elim0} ∧
      Set.PairwiseDisjoint
        {s : Fin r → L.RV | Holds L.pt ψ (Sum.elim (L.rvAssign c) (L.rvAssign s))}
        (fun s => {x : Fin k → L.carrier | L.HoldsAt₂ α u s x Fin.elim0})

/-- The property of the data `(ξ_i, ε_i, H_i)` in **Theorem 3.6 (2) over `𝕊_{E,ϖ}`**, with `H_i`
given by a quantifier-free graph formula `θ_i(y, b, c; x, x'; z, z')` (Section 3's `Thm36Data`, with
`B = B_C` read at the roots of `P`):
* in every model of `ACVFpt` and at every root `y` of `P` and every `(b, c)` with `C(y, b, c)`, `θ_i`
  is the graph of a bijection commuting with the projections to the last `l_i` coordinates;
* there is `N` such that for every `(L, ϖ_L, ϑ_L) ∈ 𝔏_E` with `p_L > N` and every `(b, c)` with
  `(ϑ_L, b, c) ∈ C(L)`, `θ_i` is such a graph in `L`, and for every bijection `F_L : X_L → Y_L` with
  graph `χ_F(L)` the sets `ξ_i(L)` partition `X_L`, `ε_i` defines `ε_{L,i} : X_{L,i} → RV(L)^{l_i}`, and
  `H_i(x, ε_{L,i}(x)) = (F_L(x), ε_{L,i}(x))` on `X_{L,i}`. -/
def Thm36DataE (P : Polynomial ℤ) {p q k : ℕ} (C : LRVpt.Formula (Fin (p + 1) ⊕ Fin q))
    (χX χY : LRVpt.Formula ((Fin (p + 1) ⊕ Fin q) ⊕ (Fin k ⊕ Fin 0)))
    (χF : LRVpt.Formula ((Fin (p + 1) ⊕ Fin q) ⊕ (Fin (k + k) ⊕ Fin 0)))
    (r : ℕ) (l : Fin r → ℕ) (ξ : Fin r → LRVpt.Formula ((Fin (p + 1) ⊕ Fin q) ⊕ (Fin k ⊕ Fin 0)))
    (ε : (i : Fin r) → LRVpt.Formula ((Fin (p + 1) ⊕ Fin q) ⊕ (Fin k ⊕ Fin (l i))))
    (θ : (i : Fin r) →
      LRVpt.Formula ((Fin (p + 1) ⊕ Fin q) ⊕ (Fin (k + k) ⊕ Fin (l i + l i)))) : Prop :=
  (∀ i, (θ i).IsQF) ∧
  (∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt →
    OnRootFibres ϖ P C fun s => ∀ i, IsCommutingBij ϖ s (θ i)) ∧
  EventuallyOnRoots P C fun L u c =>
    (∀ i, IsCommutingBij L.pt (L.assign u c) (θ i)) ∧
    ∀ F : (Fin k → L.carrier) → (Fin k → L.carrier), IsBijGraphL L χX χY χF u c F →
      (∀ i x, L.HoldsAt₂ (ξ i) u c x Fin.elim0 → L.HoldsAt₂ χX u c x Fin.elim0) ∧
      (∀ x, L.HoldsAt₂ χX u c x Fin.elim0 → ∃! i, L.HoldsAt₂ (ξ i) u c x Fin.elim0) ∧
      (∀ i x, L.HoldsAt₂ (ξ i) u c x Fin.elim0 →
        ∃! z : Fin (l i) → L.RV, L.HoldsAt₂ (ε i) u c x z) ∧
      (∀ i x (z : Fin (l i) → L.RV), L.HoldsAt₂ (ξ i) u c x Fin.elim0 →
        L.HoldsAt₂ (ε i) u c x z →
        (∀ j, z j ≠ rvL L.carrier 0) ∧
          L.HoldsAt₂ (θ i) u c (Fin.append x (F x)) (Fin.append z z))

/-- **Theorem 3.6 (2) over `𝕊_{E,ϖ}`** (Remark 6.1, main sentence), family form: for
`L_RV(ϖ, ϑ)`-formulas `χ_X`, `χ_Y`, `χ_F` there are finitely many triples `(ξ_i, ε_i, H_i)` with
the property `Thm36DataE`. -/
def Thm36_2E (P : Polynomial ℤ) : Prop :=
  ∀ {p q k : ℕ} (C : LRVpt.Formula (Fin (p + 1) ⊕ Fin q)), C.IsQF →
  ∀ (χX χY : LRVpt.Formula ((Fin (p + 1) ⊕ Fin q) ⊕ (Fin k ⊕ Fin 0)))
    (χF : LRVpt.Formula ((Fin (p + 1) ⊕ Fin q) ⊕ (Fin (k + k) ⊕ Fin 0))),
  ∃ (r : ℕ) (l : Fin r → ℕ)
    (ξ : Fin r → LRVpt.Formula ((Fin (p + 1) ⊕ Fin q) ⊕ (Fin k ⊕ Fin 0)))
    (ε : (i : Fin r) → LRVpt.Formula ((Fin (p + 1) ⊕ Fin q) ⊕ (Fin k ⊕ Fin (l i))))
    (θ : (i : Fin r) →
      LRVpt.Formula ((Fin (p + 1) ⊕ Fin q) ⊕ (Fin (k + k) ⊕ Fin (l i + l i)))),
    Thm36DataE P C χX χY χF r l ξ ε θ

/-- **Theorem 3.6 (3) over `𝕊_{E,ϖ}`** with the canonical presentations (Remark 6.1, main sentence),
family form, for every datum `(ξ_i, ε_i, H_i)` as in (2):
* quantifier-free presentations `vv ∘ g_i` of `(x, z) ↦ J_{H_{i,z}}(x)` exist (at every root of `P`
  in every model of `ACVFpt`);
* for every such presentation and every quantifier-free `σ` that defines a function `VF^k → Γ`
  there is `N_σ` such that for every `(L, ϖ_L, ϑ_L) ∈ 𝔏_E` with `p_L > N_σ`, every `(b, c)` with
  `(ϑ_L, b, c) ∈ C(L)` and every bijection `F_L : X_L → Y_L` with graph `χ_F(L)`: `σ` is finite on
  `L^k`, `J_L` is finite on `X_L`, and
  ```
  ∫_{Y_L} q_L^{-σ(y)} dμ_L(y) = ∫_{X_L} q_L^{-σ(F_L(x)) - J_L(x)} dμ_L(x).
  ```
The statement for arbitrary presentations, as in the paper, is `Thm36_3E`. -/
def Thm36_3GraphE (P : Polynomial ℤ) : Prop :=
  ∀ {p q k : ℕ} (C : LRVpt.Formula (Fin (p + 1) ⊕ Fin q)), C.IsQF →
  ∀ (χX χY : LRVpt.Formula ((Fin (p + 1) ⊕ Fin q) ⊕ (Fin k ⊕ Fin 0)))
    (χF : LRVpt.Formula ((Fin (p + 1) ⊕ Fin q) ⊕ (Fin (k + k) ⊕ Fin 0)))
    (r : ℕ) (l : Fin r → ℕ)
    (ξ : Fin r → LRVpt.Formula ((Fin (p + 1) ⊕ Fin q) ⊕ (Fin k ⊕ Fin 0)))
    (ε : (i : Fin r) → LRVpt.Formula ((Fin (p + 1) ⊕ Fin q) ⊕ (Fin k ⊕ Fin (l i))))
    (θ : (i : Fin r) →
      LRVpt.Formula ((Fin (p + 1) ⊕ Fin q) ⊕ (Fin (k + k) ⊕ Fin (l i + l i)))),
    Thm36DataE P C χX χY χF r l ξ ε θ →
    (∃ g : (i : Fin r) →
        LRVpt.Formula (((Fin (p + 1) ⊕ Fin q) ⊕ (Fin k ⊕ Fin (l i))) ⊕ (Fin 1 ⊕ Fin 0)),
      (∀ i, (g i).IsQF) ∧
      ∀ (K : Type) [LRV.Structure K] [K ⊨ Axioms.ACVF] (ϖ : K), ModelsTheory ϖ ACVFpt →
        OnRootFibres ϖ P C fun s => ∀ i, PresentsFibreJacobian ϖ s (θ i) (g i)) ∧
    ∀ (g : (i : Fin r) →
        LRVpt.Formula (((Fin (p + 1) ⊕ Fin q) ⊕ (Fin k ⊕ Fin (l i))) ⊕ (Fin 1 ⊕ Fin 0))),
      (∀ i, (g i).IsQF) →
      (∀ (K : Type) [LRV.Structure K] [K ⊨ Axioms.ACVF] (ϖ : K), ModelsTheory ϖ ACVFpt →
        OnRootFibres ϖ P C fun s => ∀ i, PresentsFibreJacobian ϖ s (θ i) (g i)) →
    ∀ σ : FormCode ((Fin (p + 1) ⊕ Fin q) ⊕ (Fin k ⊕ Fin 0)), σ.IsQF →
      (∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt →
        OnRootFibres ϖ P C fun s => FormCode.IsTotalIn ϖ s σ) →
    EventuallyOnRoots P C fun L u c =>
      ∀ F : (Fin k → L.carrier) → (Fin k → L.carrier), IsBijGraphL L χX χY χF u c F →
        (∀ y : Fin k → L.carrier,
          σ.valueL L (Sum.elim (L.assign u c) (L.assign y Fin.elim0)) ≠ ⊤) ∧
        (∀ x, L.HoldsAt₂ χX u c x Fin.elim0 → jacobianL L ξ ε g u c x ≠ ⊤) ∧
        ∫⁻ y in {y : Fin k → L.carrier | L.HoldsAt₂ χY u c y Fin.elim0},
            qpowQ L.carrier (σ.valueL L (Sum.elim (L.assign u c) (L.assign y Fin.elim0)))
              ∂(haarPi L.carrier k) =
          ∫⁻ x in {x : Fin k → L.carrier | L.HoldsAt₂ χX u c x Fin.elim0},
            qpowQ L.carrier (σ.valueL L (Sum.elim (L.assign u c) (L.assign (F x) Fin.elim0)) +
              jacobianL L ξ ε g u c x) ∂(haarPi L.carrier k)

/-- The presentations `τ_i` of `(x, z) ↦ J_{H_{i,z}}(x)` are valid over `𝕊_{E,ϖ}`: every `τ_i` is
quantifier-free, and in every model of `ACVFpt`, at every root of `P` and every point of the fibre
of `C`, `τ_i` presents `(x, z) ↦ J_{H_{i,z}}(x)` on the domain of `θ_i` (Lemma I.2.2). -/
def JacPresValidE (P : Polynomial ℤ) {p q k r : ℕ} (C : LRVpt.Formula (Fin (p + 1) ⊕ Fin q))
    {l : Fin r → ℕ}
    (θ : (i : Fin r) →
      LRVpt.Formula ((Fin (p + 1) ⊕ Fin q) ⊕ (Fin (k + k) ⊕ Fin (l i + l i))))
    (τ : (i : Fin r) → PresCode ((Fin (p + 1) ⊕ Fin q) ⊕ (Fin k ⊕ Fin (l i)))) : Prop :=
  (∀ i, (τ i).IsQF) ∧
  ∀ (K : Type) [LRV.Structure K] [K ⊨ Axioms.ACVF] (ϖ : K), ModelsTheory ϖ ACVFpt →
    OnRootFibres ϖ P C fun s => ∀ i, Section3.PresentsFibreJacobianVal ϖ s (θ i) (τ i)

/-- **Theorem 3.6 (3) over `𝕊_{E,ϖ}`** (Remark 6.1, main sentence), family form, for every datum
`(ξ_i, ε_i, H_i)` as in (2):
* the functions `(x, z) ↦ J_{H_{i,z}}(x)` have valid presentations (Lemma I.2.2);
* for any valid presentations, with `J_L` their value (`jacobianPresL`), and every quantifier-free
  `σ` that defines a function `VF^k → Γ` there is `N_σ` such that for every
  `(L, ϖ_L, ϑ_L) ∈ 𝔏_E` with `p_L > N_σ`, every `(b, c)` with `(ϑ_L, b, c) ∈ C(L)` and every
  bijection `F_L : X_L → Y_L` with graph `χ_F(L)`:
  (a) `σ` takes values in `ℚ` on `L^k` and `J_L` takes values in `ℚ` on `X_L`;
  (b) the change of variables formula holds:
  ```
  ∫_{Y_L} q_L^{-σ(y)} dμ_L(y) = ∫_{X_L} q_L^{-σ(F_L(x)) - J_L(x)} dμ_L(x).
  ```
The last sentence of (3) is `Thm36_3IndepE`. -/
def Thm36_3E (P : Polynomial ℤ) : Prop :=
  ∀ {p q k : ℕ} (C : LRVpt.Formula (Fin (p + 1) ⊕ Fin q)), C.IsQF →
  ∀ (χX χY : LRVpt.Formula ((Fin (p + 1) ⊕ Fin q) ⊕ (Fin k ⊕ Fin 0)))
    (χF : LRVpt.Formula ((Fin (p + 1) ⊕ Fin q) ⊕ (Fin (k + k) ⊕ Fin 0)))
    (r : ℕ) (l : Fin r → ℕ)
    (ξ : Fin r → LRVpt.Formula ((Fin (p + 1) ⊕ Fin q) ⊕ (Fin k ⊕ Fin 0)))
    (ε : (i : Fin r) → LRVpt.Formula ((Fin (p + 1) ⊕ Fin q) ⊕ (Fin k ⊕ Fin (l i))))
    (θ : (i : Fin r) →
      LRVpt.Formula ((Fin (p + 1) ⊕ Fin q) ⊕ (Fin (k + k) ⊕ Fin (l i + l i)))),
    Thm36DataE P C χX χY χF r l ξ ε θ →
    (∃ τ : (i : Fin r) → PresCode ((Fin (p + 1) ⊕ Fin q) ⊕ (Fin k ⊕ Fin (l i))),
      JacPresValidE P C θ τ) ∧
    ∀ τ : (i : Fin r) → PresCode ((Fin (p + 1) ⊕ Fin q) ⊕ (Fin k ⊕ Fin (l i))),
      JacPresValidE P C θ τ →
    ∀ σ : FormCode ((Fin (p + 1) ⊕ Fin q) ⊕ (Fin k ⊕ Fin 0)), σ.IsQF →
      (∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt →
        OnRootFibres ϖ P C fun s => FormCode.IsTotalIn ϖ s σ) →
    EventuallyOnRoots P C fun L u c =>
      ∀ F : (Fin k → L.carrier) → (Fin k → L.carrier), IsBijGraphL L χX χY χF u c F →
        ((∀ y : Fin k → L.carrier,
            σ.valueL L (Sum.elim (L.assign u c) (L.assign y Fin.elim0)) ≠ ⊤) ∧
          (∀ x, L.HoldsAt₂ χX u c x Fin.elim0 → jacobianPresL L ξ ε τ u c x ≠ ⊤)) ∧
        ∫⁻ y in {y : Fin k → L.carrier | L.HoldsAt₂ χY u c y Fin.elim0},
            qpowQ L.carrier (σ.valueL L (Sum.elim (L.assign u c) (L.assign y Fin.elim0)))
              ∂(haarPi L.carrier k) =
          ∫⁻ x in {x : Fin k → L.carrier | L.HoldsAt₂ χX u c x Fin.elim0},
            qpowQ L.carrier (σ.valueL L (Sum.elim (L.assign u c) (L.assign (F x) Fin.elim0)) +
              jacobianPresL L ξ ε τ u c x) ∂(haarPi L.carrier k)

/-- **Theorem 3.6 (3) over `𝕊_{E,ϖ}`**, last sentence: two valid presentations give the same values
on `D_i(L)`, and the same `J_L` on `X_L`, for all `(L, ϖ_L, ϑ_L) ∈ 𝔏_E` with `p_L` large. -/
def Thm36_3IndepE (P : Polynomial ℤ) : Prop :=
  ∀ {p q k : ℕ} (C : LRVpt.Formula (Fin (p + 1) ⊕ Fin q)), C.IsQF →
  ∀ (χX χY : LRVpt.Formula ((Fin (p + 1) ⊕ Fin q) ⊕ (Fin k ⊕ Fin 0)))
    (χF : LRVpt.Formula ((Fin (p + 1) ⊕ Fin q) ⊕ (Fin (k + k) ⊕ Fin 0)))
    (r : ℕ) (l : Fin r → ℕ)
    (ξ : Fin r → LRVpt.Formula ((Fin (p + 1) ⊕ Fin q) ⊕ (Fin k ⊕ Fin 0)))
    (ε : (i : Fin r) → LRVpt.Formula ((Fin (p + 1) ⊕ Fin q) ⊕ (Fin k ⊕ Fin (l i))))
    (θ : (i : Fin r) →
      LRVpt.Formula ((Fin (p + 1) ⊕ Fin q) ⊕ (Fin (k + k) ⊕ Fin (l i + l i)))),
    Thm36DataE P C χX χY χF r l ξ ε θ →
    ∀ τ₁ τ₂ : (i : Fin r) → PresCode ((Fin (p + 1) ⊕ Fin q) ⊕ (Fin k ⊕ Fin (l i))),
      JacPresValidE P C θ τ₁ → JacPresValidE P C θ τ₂ →
    EventuallyOnRoots P C fun L u c =>
      (∀ i (x y : Fin k → L.carrier) (z : Fin (l i) → L.RV),
        L.HoldsAt₂ (θ i) u c (Fin.append x y) (Fin.append z z) →
        (τ₁ i).valueL L (Sum.elim (L.assign u c) (L.assign x z)) =
          (τ₂ i).valueL L (Sum.elim (L.assign u c) (L.assign x z))) ∧
      ∀ F : (Fin k → L.carrier) → (Fin k → L.carrier), IsBijGraphL L χX χY χF u c F →
        ∀ x, L.HoldsAt₂ χX u c x Fin.elim0 →
          jacobianPresL L ξ ε τ₁ u c x = jacobianPresL L ξ ε τ₂ u c x

/-! ## Polynomials with coefficients in `E` -/

/-- A polynomial with coefficients in `E = ℚ(ϑ)` in the variables `σ`, presented as `G(ϑ, x)/d`:
`G` is a polynomial over `ℤ` in the variables `Option σ`, the variable `none` standing for `ϑ`, and
`d` is a nonzero integer. -/
structure EPoly (D : PrimitivePolynomial) (σ : Type) where
  /-- the numerator `G(y, x)` -/
  G : MvPolynomial (Option σ) ℤ
  /-- the denominator -/
  d : ℤ
  d_ne_zero : d ≠ 0

namespace EPoly

variable {D : PrimitivePolynomial} {σ : Type}

/-- The polynomial `G(ϑ, x)/d ∈ E[x]` that `F` presents (`ϑ` is the class `D.gen` of `X`). -/
def toE (F : EPoly D σ) : MvPolynomial σ D.NumberField :=
  MvPolynomial.C ((F.d : D.NumberField)⁻¹) *
    MvPolynomial.aeval (Option.elim' (MvPolynomial.C D.gen) MvPolynomial.X) F.G

/-- The value `G(θ, z)/d` of `F` in a field `K`, at `θ ∈ K` (a root of `P`) and `z ∈ K^σ`. -/
def evalAt {K : Type} [Field K] (F : EPoly D σ) (θ : K) (z : σ → K) : K :=
  MvPolynomial.aeval (Option.elim' θ z) F.G / (F.d : K)

end EPoly

/-- **Polynomials with coefficients in `E`** (the encoding of Remark 6.1 (2) and (3)):
* (a) every polynomial over `E` is presented by some `EPoly`;
* (b) two presentations of the same polynomial have the same value at `ϑ_L` in every
  `(L, ϖ_L, ϑ_L) ∈ 𝔏_E` with `p_L` large;
* (c) if `K` has characteristic zero and `θ ∈ K` is a root of `P`, the value of a presentation at
  `θ` is the value of the polynomial under the embedding `E → K` that sends `ϑ` to `θ`. -/
def EPolyFacts (D : PrimitivePolynomial) : Prop :=
  (∀ {σ : Type}, Function.Surjective (EPoly.toE : EPoly D σ → MvPolynomial σ D.NumberField)) ∧
  (∀ {σ : Type} (F F' : EPoly D σ), F.toE = F'.toE →
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ z : σ → T.toPointedLocalField.carrier, F.evalAt T.theta z = F'.evalAt T.theta z) ∧
  (∀ {σ K : Type} [Field K] [CharZero K] (F : EPoly D σ) (θ : K)
      (hθ : D.P.eval₂ (Int.castRingHom K) θ = 0) (z : σ → K),
    F.evalAt θ z =
      MvPolynomial.eval z
        (MvPolynomial.map ((D.rootsEquivAlgHom K ⟨θ, hθ⟩ : D.NumberField →ₐ[ℚ] K) :
          D.NumberField →+* K) F.toE))

/-! ## Theorem 4.2 and Corollary 4.3 over `𝕊_{E,ϖ}` -/

/-- The hypotheses of **Theorem 4.2 over `𝕊_{E,ϖ}`**: `C ⊆ VF^p` is a quantifier-free set
definable over `𝕊_{E,ϖ}`, `𝐀 = (A, ω)` a quantifier-free definable family of objects of `μVF[k]`
over `C`, and `G = (G_1, …, G_l) : A → (VF^×)^l` a definable function, each `G_j` given by a
quantifier-free graph. The conditions are those of Section 4's `UnifHyp` in `𝕌` over
`𝕊_{E,ϖ}`: in every model of `ACVFpt`, at every root `y` of `P`, `A` is a family over `C` at `y`
(paper I's `IsVFFamilyAtRoot`) and each `G_j` defines a function `A_{y,b} → VF^×` for every `b` with
`C(y, b)`. -/
def UnifHypE (P : Polynomial ℤ) {p k l : ℕ} (C : LRVpt.Formula (Fin (p + 1) ⊕ Fin 0))
    (A : VFCode (p + 1) 0 k)
    (G : Fin l → LRVpt.Formula (((Fin (p + 1) ⊕ Fin 0) ⊕ (Fin k ⊕ Fin A.m)) ⊕ (Fin 1 ⊕ Fin 0))) :
    Prop :=
  C.IsQF ∧ A.IsQF ∧ (∀ j, (G j).IsQF) ∧
  ∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt →
    ∀ y : K, IsRootAt ϖ P y →
      IsVFFamilyAtRoot A C ϖ y ∧
      ∀ s : Params p 0 → K, IsSorted s → Holds ϖ C (pack y s) →
        ∀ x : Fin k ⊕ Fin A.m → K, IsSorted x → Holds ϖ A.dom (Sum.elim (pack y s) x) →
          ∀ j, DefinesNonzeroVF ϖ (G j) (Sum.elim (pack y s) x)

/-- **Theorem 4.2 over `𝕊_{E,ϖ}`** (Remark 6.1 (2)). There are finitely many tuples
`(β_i, V_i, ℓ_i, c_i, Δ_i, h_i, g_i)`, with `β_i`, `V_i`, `c_i` definable over `𝕊_{E,ϖ}` (formulas in
the root `y` and the parameters `b`, valid over `B_C` in the sense of Section 4's `UnifTerm.Valid`),
and an `N`, such that for every `(L, ϖ_L, ϑ_L) ∈ 𝔏_E` with `p_L > N` and every `b` with
`(ϑ_L, b) ∈ C(L)`, with the data evaluated at `(ϑ_L, b)`:
* the `c_i` define tuples of nonzero elements, `V_{i,b}(L) ⊆ RV(L)^{m_i}` with `vrv` constant on it,
  and the `G_j` define functions `A_b(L) → L^×`;
* for `i` with `L ⊨ β_i(ϑ_L, b)` the exponents come from points of `A_b(L)` (Section 4's
  `ExpWitness`);
* (4.1) holds for every `s ∈ ℝ^l_{≥0}`. -/
def Thm42E (P : Polynomial ℤ) : Prop :=
  ∀ {p k l : ℕ} (C : LRVpt.Formula (Fin (p + 1) ⊕ Fin 0)) (A : VFCode (p + 1) 0 k)
    (G : Fin l → LRVpt.Formula (((Fin (p + 1) ⊕ Fin 0) ⊕ (Fin k ⊕ Fin A.m)) ⊕ (Fin 1 ⊕ Fin 0))),
    UnifHypE P C A G →
    ∃ (r : ℕ) (β : Fin r → LRVpt.Formula (Fin (p + 1) ⊕ Fin 0)) (Dt : Fin r → UnifTerm (p + 1) l),
      (∀ i, (β i).IsQF) ∧ (∀ i, (Dt i).Valid (familyBaseE P C)) ∧
      EventuallyOnRoots P C fun L u _ =>
        (∀ i, DefinesNonzeroVFL (Dt i).c L (L.assign u Fin.elim0)) ∧
        (∀ i, VrvConstL (Dt i).V L u) ∧
        (∀ (t : Fin A.m → L.RV) (x : Fin k → L.carrier), x ∈ A.fibreL L u Fin.elim0 t →
          ∀ j, DefinesNonzeroVFL (G j) L (A.assignL L u Fin.elim0 x t)) ∧
        (∀ i, L.HoldsAt (β i) u Fin.elim0 → ExpWitness A G (Dt i) L u) ∧
        ∀ s : Fin l → ℝ, (∀ j, 0 ≤ s j) → unifLHS A G L u s = unifRHS β Dt L u s

/-- The integral of **Corollary 4.3 over `𝕊_{E,ϖ}`** in `(L, ϖ_L, ϑ_L) ∈ 𝔏_E`, for polynomials
`F_j(b, x)` with coefficients in `E`, read at `ϑ_L`:
`∫_{x ∈ 𝒪_L^k, F_j(b, x) ≠ 0 for all j} ∏_j abs(F_j(b, x))_L^{s_j} dμ_L(x)`. -/
def igusaIntegralE {D : PrimitivePolynomial} (T : RootedLocalField D.P) {n₀ k l : ℕ}
    (F : Fin l → EPoly D (Fin (n₀ + k))) (b : Fin n₀ → T.toPointedLocalField.carrier)
    (s : Fin l → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in {x | x ∈ intPoints T.toPointedLocalField k ∧
      ∀ j, (F j).evalAt T.theta (Fin.append b x) ≠ 0},
    ∏ j, absL T.toPointedLocalField ((F j).evalAt T.theta (Fin.append b x)) ^ (s j)
      ∂(haarPi T.toPointedLocalField.carrier k)

/-- **Corollary 4.3 over `𝕊_{E,ϖ}`** (Remark 6.1 (2)). For `F_1, …, F_l ∈ E[y_1, …, y_{n₀},
x_1, …, x_k]` there are tuples as in Theorem 4.2, with `β_i`, `V_i`, `c_i` formulas in the root
variable and `y` (defined for every value of the root variable, `UnifTerm.Valid ⊤`), and an `N`, such that
for every `(L, ϖ_L, ϑ_L) ∈ 𝔏_E` with `p_L > N`, every `b ∈ L^{n₀}` and every `s ∈ ℝ^l_{≥0}`, with the
data evaluated at `(ϑ_L, b)`, the integral `igusaIntegralE` is the right-hand side of (4.1), with
the side conditions of Corollary 4.3 (the `c_i` define tuples of nonzero elements, `vrv` is
constant on `V_{i,b}(L)`, and for `i` with `L ⊨ β_i(ϑ_L, b)` and `V_{i,b}(L) ≠ ∅` the exponents
`h_i(γ, e_i)` are integers and `g_i(γ, e_i) = val(F(b, x))` for some `x ∈ 𝒪_L^k`). -/
def Cor43E (D : PrimitivePolynomial) : Prop :=
  ∀ {n₀ k l : ℕ} (F : Fin l → EPoly D (Fin (n₀ + k))),
    ∃ (N r : ℕ) (β : Fin r → LRVpt.Formula (Fin (n₀ + 1) ⊕ Fin 0))
      (Dt : Fin r → UnifTerm (n₀ + 1) l),
      (∀ i, (β i).IsQF) ∧ (∀ i, (Dt i).Valid ⊤) ∧
      ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ b : Fin n₀ → T.toPointedLocalField.carrier,
        (∀ i, DefinesNonzeroVFL (Dt i).c T.toPointedLocalField
          (T.toPointedLocalField.assign (Fin.cons T.theta b) Fin.elim0)) ∧
        (∀ i, VrvConstL (Dt i).V T.toPointedLocalField (Fin.cons T.theta b)) ∧
        (∀ i, T.toPointedLocalField.HoldsAt (β i) (Fin.cons T.theta b) Fin.elim0 →
          (fibreRVL (Dt i).V T.toPointedLocalField (Fin.cons T.theta b)).Nonempty →
          ∀ γ ∈ (Dt i).deltaL T.toPointedLocalField (Fin.cons T.theta b),
            (∃ n : ℤ, linForm (Dt i).h
              (Fin.append γ ((Dt i).expL T.toPointedLocalField (Fin.cons T.theta b))) = n) ∧
            ∃ x ∈ intPoints T.toPointedLocalField k,
              (∀ j, (F j).evalAt T.theta (Fin.append b x) ≠ 0) ∧
              ∀ j, linForm ((Dt i).g j)
                  (Fin.append γ ((Dt i).expL T.toPointedLocalField (Fin.cons T.theta b))) =
                (ordZ T.toPointedLocalField.carrier ((F j).evalAt T.theta (Fin.append b x)) : ℚ)) ∧
        ∀ s : Fin l → ℝ, (∀ j, 0 ≤ s j) →
          igusaIntegralE T F b s = unifRHS β Dt T.toPointedLocalField (Fin.cons T.theta b) s

/-! ## Remark 4.4 (1) over `𝕊_{E,ϖ}` -/

/-- **Remark 6.1 (5)**: in Remark 4.4 (1), for a finite extension `L` of `F` with `ϖ_L = ϖ_F`
(Section 4's `PointedExtension`), the root chosen in `L` is the image of the root chosen in `F`:
* the image `ι(ϑ_F)` of the root of `F` is a root of `P` in `L`, so `(L, ϖ_L, ι(ϑ_F)) ∈ 𝔏_E`;
* if `ϑ_L = ι(ϑ_F)`, the inclusion is an embedding of `L_RV(ϖ, ϑ)`-structures: quantifier-free
  formulas in the root and parameters `x` have the same truth value at `(ϑ_F, x)` in `F` as at
  `(ϑ_L, ι(x))` in `L`; and there is an integer `e ≥ 1` with `val_L ∘ ι = e · val_F`;
* the consequences of Remark 4.4 (1) hold for data over `𝕊_{E,ϖ}`, evaluated at `(ϑ_F, b)` in `F`
  and at `(ϑ_L, ι(b))` in `L`: the same indices `i`, the same `c_i(b)`,
  `val_L(c_i) = e · val_F(c_i)`, and `Δ_i(L, ι b)` depends only on `e`. -/
def Rem61_5 (P : Polynomial ℤ) : Prop :=
  (∀ (F : RootedLocalField P) (L : PointedLocalField)
      (ι : PointedExtension F.toPointedLocalField L),
    P.eval₂ (Int.castRingHom L.carrier) (ι.ι F.theta) = 0) ∧
  ∀ (F L : RootedLocalField P) (ι : PointedExtension F.toPointedLocalField L.toPointedLocalField),
    ι.ι F.theta = L.theta →
    (∃ e : ℕ, 1 ≤ e ∧ ∀ x : F.toPointedLocalField.carrier, x ≠ 0 →
      ordZ L.toPointedLocalField.carrier (ι.ι x) = e * ordZ F.toPointedLocalField.carrier x) ∧
    (∀ {n : ℕ} (φ : LRVpt.Formula (Fin (n + 1) ⊕ Fin 0)), φ.IsQF →
      ∀ x : Fin n → F.toPointedLocalField.carrier,
        F.toPointedLocalField.HoldsAt φ (Fin.cons F.theta x) Fin.elim0 ↔
          L.toPointedLocalField.HoldsAt φ (Fin.cons L.theta (ι.ι ∘ x)) Fin.elim0) ∧
    ∀ e : ℕ, (∀ x : F.toPointedLocalField.carrier, x ≠ 0 →
        ordZ L.toPointedLocalField.carrier (ι.ι x) = e * ordZ F.toPointedLocalField.carrier x) →
    ∀ {p l r : ℕ} (β : Fin r → LRVpt.Formula (Fin (p + 1) ⊕ Fin 0))
      (Dt : Fin r → UnifTerm (p + 1) l), (∀ i, (β i).IsQF) → (∀ i, (Dt i).c.IsQF) →
    ∀ b : Fin p → F.toPointedLocalField.carrier,
      (∀ i, L.toPointedLocalField.HoldsAt (β i) (Fin.cons L.theta (ι.ι ∘ b)) Fin.elim0 ↔
        F.toPointedLocalField.HoldsAt (β i) (Fin.cons F.theta b) Fin.elim0) ∧
      ∀ i, DefinesNonzeroVFL (Dt i).c F.toPointedLocalField
          (F.toPointedLocalField.assign (Fin.cons F.theta b) Fin.elim0) →
        DefinesNonzeroVFL (Dt i).c L.toPointedLocalField
          (L.toPointedLocalField.assign (Fin.cons L.theta (ι.ι ∘ b)) Fin.elim0) →
        (vfTupleL (Dt i).c L.toPointedLocalField
            (L.toPointedLocalField.assign (Fin.cons L.theta (ι.ι ∘ b)) Fin.elim0) =
          (vfTupleL (Dt i).c F.toPointedLocalField
            (F.toPointedLocalField.assign (Fin.cons F.theta b) Fin.elim0)).map
              (fun z => ι.ι ∘ z)) ∧
        (Dt i).expL L.toPointedLocalField (Fin.cons L.theta (ι.ι ∘ b)) =
          (e : ℤ) • (Dt i).expL F.toPointedLocalField (Fin.cons F.theta b) ∧
        (Dt i).deltaL L.toPointedLocalField (Fin.cons L.theta (ι.ι ∘ b)) =
          {γ | (fun j => ((Fin.append γ
              ((e : ℤ) • (Dt i).expL F.toPointedLocalField (Fin.cons F.theta b)) j : ℤ) : ℚ)) ∈
            (Dt i).Δ.eval ℚ}

/-! ## Corollary 4.6 and Remark 4.7 (3) over `𝕊_{E,ϖ}` -/

/-- The integral of **Corollary 4.6 over `𝕊_{E,ϖ}`** in `(L, ϖ_L, ϑ_L) ∈ 𝔏_E`:
`∫_{𝒪_L^k} ∏_j abs(F_j(x))_L^{s_j} dμ_L` for polynomials `F_j` over `E`, read at `ϑ_L`. -/
def denefIntegralE {D : PrimitivePolynomial} (T : RootedLocalField D.P) {k l : ℕ}
    (F : Fin l → EPoly D (Fin k)) (s : Fin l → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in intPoints T.toPointedLocalField k,
    ∏ j, absL T.toPointedLocalField ((F j).evalAt T.theta x) ^ (s j)
      ∂(haarPi T.toPointedLocalField.carrier k)

/-- **Corollary 4.6 over `𝕊_{E,ϖ}`** (Remark 6.1 (3)). For nonzero `F_1, …, F_l ∈ E[x_1, …, x_k]`
there are:
* finitely many quantifier-free sets `V_i ⊆ RV^{m_i}` definable over `𝕊_{E,ϖ}` (formulas in the
  root `y`, with `V_i ⊆ {P(y) = 0} × RV^{m_i}` and `vrv` constant on every fibre, in `𝕌`);
* integers `ℓ_i ≥ 0` and rational functions `R_i ∈ ℚ(X, T_1, …, T_l)`, each a finite sum of terms
  (4.5) (Section 4's `DenefTerm`), independent of `L` and of the root;
* an `N` such that for every `(L, ϖ_L, ϑ_L) ∈ 𝔏_E` with `p_L > N` in which `ϖ_L` is a uniformizer,
  `V_i(L, ϑ_L) ⊆ RV(L)^{m_i}` with `vrv` constant on it, and for every `s ∈ ℝ^l_{>0}`
  `∫_{𝒪_L^k} ∏_j abs(F_j(x))_L^{s_j} dμ_L = ∑_i abs(V_i(L, ϑ_L)) (q_L - 1)^{ℓ_i} R_i(q_L, q_L^{-s})`;
  in particular the integral is finite and a rational function of `q_L^{-s_1}, …, q_L^{-s_l}` with
  rational coefficients. -/
def Cor46E (D : PrimitivePolynomial) : Prop :=
  ∀ {k l : ℕ} (F : Fin l → EPoly D (Fin k)), (∀ j, (F j).toE ≠ 0) →
    ∃ (N r : ℕ) (m : Fin r → ℕ)
      (V : (i : Fin r) → LRVpt.Formula ((Fin 1 ⊕ Fin 0) ⊕ (Fin 0 ⊕ Fin (m i))))
      (ℓ : Fin r → ℕ) (R : Fin r → List (DenefTerm l)),
      (∀ i, (V i).IsQF) ∧
      (∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt →
        ∀ i, VrvConstFibres ϖ (familyBaseE D.P (⊤ : LRVpt.Formula (Params (0 + 1) 0))) (V i)) ∧
      ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
        ordZ T.toPointedLocalField.carrier T.toPointedLocalField.point = 1 →
        (∀ i, VrvConstL (V i) T.toPointedLocalField ![T.theta]) ∧
        (∀ s : Fin l → ℝ, (∀ j, 0 < s j) →
          denefIntegralE T F s =
            ∑ i, denefTermL T.toPointedLocalField (V i) (ℓ i) (R i) ![T.theta] s) ∧
        ∃ P Q : MvPolynomial (Fin l) ℚ, ∀ s : Fin l → ℝ, (∀ j, 0 < s j) →
          MvPolynomial.aeval (qPowNeg T.toPointedLocalField s) Q ≠ 0 ∧
          denefIntegralE T F s ≠ ⊤ ∧
          (denefIntegralE T F s).toReal =
            MvPolynomial.aeval (qPowNeg T.toPointedLocalField s) P /
              MvPolynomial.aeval (qPowNeg T.toPointedLocalField s) Q

/-- **Remark 4.7 (3) over `𝕊_{E,ϖ}`** (`l = 1`; Remark 6.1, main sentence). In the setting of
Corollary 4.6 over `𝕊_{E,ϖ}` (data as there), for every `(L, ϖ_L, ϑ_L) ∈ 𝔏_E` with `p_L > N` in
which `ϖ_L` is a uniformizer, the integral extends to a meromorphic function `Z` on `ℂ` that agrees
with it on `s > 0` and is analytic at every `s` whose real part is not in the finite set of the
`-a_ν/β_ν` with `β_ν > 0`, which depends neither on `L` nor on the root. -/
def Rem47PolesE (D : PrimitivePolynomial) : Prop :=
  ∀ {k : ℕ} (F : Fin 1 → EPoly D (Fin k)), (∀ j, (F j).toE ≠ 0) →
    ∃ (N r : ℕ) (m : Fin r → ℕ)
      (V : (i : Fin r) → LRVpt.Formula ((Fin 1 ⊕ Fin 0) ⊕ (Fin 0 ⊕ Fin (m i))))
      (ℓ : Fin r → ℕ) (R : Fin r → List (DenefTerm 1)),
      (⋃ i, denefPoles (R i)).Finite ∧
      (∀ i, (V i).IsQF) ∧
      (∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt →
        ∀ i, VrvConstFibres ϖ (familyBaseE D.P (⊤ : LRVpt.Formula (Params (0 + 1) 0))) (V i)) ∧
      ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
        ordZ T.toPointedLocalField.carrier T.toPointedLocalField.point = 1 →
        (∀ i, VrvConstL (V i) T.toPointedLocalField ![T.theta]) ∧
        (∀ s : Fin 1 → ℝ, (∀ j, 0 < s j) →
          denefIntegralE T F s =
            ∑ i, denefTermL T.toPointedLocalField (V i) (ℓ i) (R i) ![T.theta] s) ∧
        ∃ Z : ℂ → ℂ, MeromorphicOn Z Set.univ ∧
          (∀ s : ℝ, 0 < s → Z s = ((denefIntegralE T F (fun _ => s)).toReal : ℂ)) ∧
          ∀ s : ℂ, s.re ∉ ⋃ i, denefPoles (R i) → AnalyticAt ℂ Z s

/-! ## Proposition 4.1 over `𝕊_{E,ϖ}` -/

/-- An object `(I, σ)` of `μΓ[m]` given by formulas with `p` parameters of sort `VF` (Section 4's
`GammaCode m` with parameters; over `𝕊_{E,ϖ}` the parameter is the root, `p = 1`): the set
`I^♯ ⊆ RV^m × RV_∞^a`, the last `a` coordinates being tags that index the pieces of the disjoint
union, and a presentation `(n, τ)` of `σ ∘ vrv` on `I^♯`. -/
structure GammaCodeP (p m : ℕ) where
  /-- the number of tags -/
  a : ℕ
  /-- `I^♯`: `dom(y; w, τ)` -/
  dom : LRVpt.Formula ((Fin p ⊕ Fin 0) ⊕ Fin (m + a))
  /-- the presentation of `σ ∘ vrv` -/
  pres : PresCode ((Fin p ⊕ Fin 0) ⊕ Fin (m + a))

namespace GammaCodeP

variable {p m : ℕ} (I : GammaCodeP p m)

/-- All the formulas of the code are quantifier-free. -/
def IsQF : Prop := I.dom.IsQF ∧ I.pres.IsQF

/-- The assignment of the parameters `s` and of `(w, τ)` in `K`. -/
def assignK {K : Type} (s : Fin p ⊕ Fin 0 → K) (w : Fin m → K) (τ : Fin I.a → K) :
    (Fin p ⊕ Fin 0) ⊕ Fin (m + I.a) → K :=
  Sum.elim s (Fin.append w τ)

/-- In the model `K`, at the parameters `s`: `(I, σ)` is an object of `μΓ[m]` (Section 4's
`GammaCode.IsObject` at `s`). -/
def IsObject {K : Type} [LRV.Structure K] (ϖ : K) (s : Fin p ⊕ Fin 0 → K) : Prop :=
  {τ : Fin I.a → K | (∀ i, iRV (τ i)) ∧ ∃ w : Fin m → K, (∀ i, iRV (w i)) ∧
      Holds ϖ I.dom (I.assignK s w τ)}.Finite ∧
  (∀ (w : Fin m → K) (τ : Fin I.a → K), (∀ i, iRV (w i)) → (∀ i, iRV (τ i)) →
    Holds ϖ I.dom (I.assignK s w τ) → ∀ i, w i ≠ iRVZero) ∧
  (∀ (w w' : Fin m → K) (τ : Fin I.a → K), (∀ i, iRV (w i)) → (∀ i, iRV (w' i)) →
    (∀ i, iRV (τ i)) → (∀ i, w' i ≠ iRVZero) → Holds ϖ I.dom (I.assignK s w τ) →
    (∀ i, Holds ϖ (vrvEqF (Term.var (0 : Fin 2)) (Term.var 1)) ![w i, w' i]) →
    Holds ϖ I.dom (I.assignK s w' τ)) ∧
  (∀ (w : Fin m → K) (τ : Fin I.a → K), (∀ i, iRV (w i)) → (∀ i, iRV (τ i)) →
    Holds ϖ I.dom (I.assignK s w τ) →
    ∃ t : K, iRV t ∧ t ≠ iRVZero ∧
      Holds ϖ I.pres.graph (Sum.elim (I.assignK s w τ) fun _ => t) ∧
      ∀ t' : K, iRV t' → Holds ϖ I.pres.graph (Sum.elim (I.assignK s w τ) fun _ => t') →
        t' = t) ∧
  ∀ (w w' : Fin m → K) (τ : Fin I.a → K) (t t' : K), (∀ i, iRV (w i)) → (∀ i, iRV (w' i)) →
    (∀ i, iRV (τ i)) → iRV t → iRV t' →
    Holds ϖ I.dom (I.assignK s w τ) → Holds ϖ I.dom (I.assignK s w' τ) →
    (∀ i, Holds ϖ (vrvEqF (Term.var (0 : Fin 2)) (Term.var 1)) ![w i, w' i]) →
    Holds ϖ I.pres.graph (Sum.elim (I.assignK s w τ) fun _ => t) →
    Holds ϖ I.pres.graph (Sum.elim (I.assignK s w' τ) fun _ => t') →
    Holds ϖ (vrvEqF (Term.var (0 : Fin 2)) (Term.var 1)) ![t, t']

/-- The assignment of the parameters `b` and of `(w, τ)` in `L`, `w ∈ RV(L)^m`. -/
def assignL (L : PointedLocalField) (b : Fin p → L.carrier) (w : Fin m → RVLUnit L.carrier)
    (τ : Fin I.a → L.RV) : (Fin p ⊕ Fin 0) ⊕ Fin (m + I.a) → L.K :=
  Sum.elim (L.assign b Fin.elim0) (L.rvAssign (Fin.append (fun i => some (w i)) τ))

/-- `I(L) = vrv(I^♯(L))` at the parameters `b`. -/
def pointsL (L : PointedLocalField) (b : Fin p → L.carrier) :
    Set ((Fin I.a → L.RV) × (Fin m → ℤ)) :=
  {x | ∃ w : Fin m → RVLUnit L.carrier, Holds L.pt I.dom (I.assignL L b w x.1) ∧
    ∀ i, vrvZ L.carrier (w i) = x.2 i}

open Classical in
/-- `σ(τ, γ)` at the parameters `b`: the value of `σ ∘ vrv` at a chosen point of `I^♯(L)` over
`(τ, γ)`; `∞` off `I(L)`. -/
def sigmaL (L : PointedLocalField) (b : Fin p → L.carrier)
    (x : (Fin I.a → L.RV) × (Fin m → ℤ)) : WithTop ℚ :=
  if h : x ∈ I.pointsL L b then I.pres.valueL L (I.assignL L b h.choose x.1) else ⊤

/-- `ev^Γ_L(I, σ) = ∑_{γ ∈ I(L)} q_L^{-σ_I(γ)}`, `σ_I(γ) = σ(γ) + ∑_i γ_i`, at the parameters
`b`. -/
def evGammaL (L : PointedLocalField) (b : Fin p → L.carrier) : ℝ≥0∞ :=
  ∑' x : I.pointsL L b,
    qpowQ L.carrier (I.sigmaL L b x + (((∑ i, x.1.2 i : ℤ) : ℚ) : WithTop ℚ))

end GammaCodeP

/-- `𝐗 ⊗ (I, σ)` for an object `𝐗 = (X, f, ω)` of `μRV[r]` and `(I, σ)` of `μΓ[m]`, both with `p`
parameters of sort `VF`: the object `(X × I^♯, f × id, ω + σ ∘ vrv)` of `μRV[r + m]` (Section 4's
`tensor` with parameters; in the paper `𝐗` is an object of `μRES[r]`, a special case). -/
def tensorP {p r m : ℕ} (X : RVCode p 0 r) (I : GammaCodeP p m) : RVCode p 0 (r + m) where
  m := X.m + (m + I.a)
  dom := X.dom.relabel (Sum.elim Sum.inl (fun j => Sum.inr (Fin.castAdd (m + I.a) j))) ⊓
    I.dom.relabel (Sum.elim Sum.inl (fun j => Sum.inr (Fin.natAdd X.m j)))
  graph := X.graph.relabel (Sum.elim (Sum.elim (fun j => Sum.inl (Sum.inl j))
      (fun j => Sum.inl (Sum.inr (Fin.castAdd (m + I.a) j)))) (fun i => Sum.inr (Fin.castAdd m i))) ⊓
    Formula.iInf fun i : Fin m =>
      (Term.var (Sum.inr (Fin.natAdd r i) :
          ((Fin p ⊕ Fin 0) ⊕ Fin (X.m + (m + I.a))) ⊕ Fin (r + m))).equal
        (Term.var (Sum.inl (Sum.inr (Fin.natAdd X.m (Fin.castAdd I.a i)))))
  form := ⟨X.form.r + 1, Fin.lastCases
    (I.pres.relabel (Sum.elim Sum.inl (fun j => Sum.inr (Fin.natAdd X.m j))))
    (fun j => (X.form.pres j).relabel
      (Sum.elim Sum.inl (fun j => Sum.inr (Fin.castAdd (m + I.a) j))))⟩

/-- The root `y` as the assignment of the single `VF` parameter. -/
def rootAssign {K : Type} (y : K) : Fin 1 ⊕ Fin 0 → K := Sum.elim ![y] Fin.elim0

/-- **The sentence before Proposition 4.1, over `𝕊_{E,ϖ}`.** For an object `(I, σ)` of `μΓ[m]`
over `𝕊_{E,ϖ}` there is `N` such that for every `(L, ϖ_L, ϑ_L) ∈ 𝔏_E` with `p_L > N`, `σ(γ)` does
not depend on the point `u ∈ I^♯(L)` with `vrv(u) = γ`. -/
def GammaWellDefinedE (P : Polynomial ℤ) : Prop :=
  ∀ {m : ℕ} (I : GammaCodeP 1 m), I.IsQF →
    (∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt →
      ∀ y : K, IsRootAt ϖ P y → I.IsObject ϖ (rootAssign y)) →
    ∃ N : ℕ, ∀ T : RootedLocalField P, N < T.toPointedLocalField.p →
      ∀ (w w' : Fin m → RVLUnit T.toPointedLocalField.carrier) (τ : Fin I.a → T.toPointedLocalField.RV),
        Holds T.toPointedLocalField.pt I.dom (I.assignL T.toPointedLocalField ![T.theta] w τ) →
        Holds T.toPointedLocalField.pt I.dom (I.assignL T.toPointedLocalField ![T.theta] w' τ) →
        (∀ i, vrvZ T.toPointedLocalField.carrier (w i) =
          vrvZ T.toPointedLocalField.carrier (w' i)) →
        I.pres.valueL T.toPointedLocalField (I.assignL T.toPointedLocalField ![T.theta] w τ) =
          I.pres.valueL T.toPointedLocalField (I.assignL T.toPointedLocalField ![T.theta] w' τ)

/-- **Proposition 4.1 (1) over `𝕊_{E,ϖ}`.** For objects `𝐗` of `μRV[r]` (the paper: `μRES[r]`) and
`(I, σ)` of `μΓ[m]` over `𝕊_{E,ϖ}` (at every root `y` of `P` in every model of `ACVFpt`: `𝐗` is an
object over the point, paper I's `IsRVFamilyAtRoot` over `⊤`, and `(I, σ)` an object) there is `N`
such that `ev_L(𝐗 ⊗ (I, σ)) = ev_L(𝐗) (q_L - 1)^m ev^Γ_L(I, σ)` at `ϑ_L` for every
`(L, ϖ_L, ϑ_L) ∈ 𝔏_E` with `p_L > N`. -/
def Prop41_1E (P : Polynomial ℤ) : Prop :=
  ∀ {r m : ℕ} (X : RVCode 1 0 r) (I : GammaCodeP 1 m), X.IsQF → I.IsQF →
    (∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt →
      ∀ y : K, IsRootAt ϖ P y →
        IsRVFamilyAtRoot X (⊤ : LRVpt.Formula (Params (0 + 1) 0)) ϖ y ∧
          I.IsObject ϖ (rootAssign y)) →
    ∃ N : ℕ, ∀ T : RootedLocalField P, N < T.toPointedLocalField.p →
      (tensorP X I).evL T.toPointedLocalField ![T.theta] Fin.elim0 =
        X.evL T.toPointedLocalField ![T.theta] Fin.elim0 *
          ((T.toPointedLocalField.q : ℝ≥0∞) - 1) ^ m * I.evGammaL T.toPointedLocalField ![T.theta]

/-- A morphism `(I, σ) → (J, ρ)` of `μΓ[m]` in the model `K` at the parameters `s`, given by a
formula `θ(s; w, τ; w', τ')` (Section 4's `IsGammaIso` with parameters). -/
def IsGammaIsoP {p m : ℕ} (I J : GammaCodeP p m)
    (θ : LRVpt.Formula ((Fin p ⊕ Fin 0) ⊕ Fin ((m + I.a) + (m + J.a))))
    {K : Type} [LRV.Structure K] (ϖ : K) (s : Fin p ⊕ Fin 0 → K) : Prop :=
  let Pt (n : ℕ) := {v : Fin n → K // ∀ i, iRV (v i)}
  let inI (w : Fin m → K) (τ : Fin I.a → K) := Holds ϖ I.dom (I.assignK s w τ)
  let inJ (w : Fin m → K) (τ : Fin J.a → K) := Holds ϖ J.dom (J.assignK s w τ)
  let graph (w : Fin m → K) (τ : Fin I.a → K) (w' : Fin m → K) (τ' : Fin J.a → K) :=
    Holds ϖ θ (Sum.elim s (Fin.append (Fin.append w τ) (Fin.append w' τ')))
  let sameV (w w' : Fin m → K) :=
    ∀ i, Holds ϖ (vrvEqF (Term.var (0 : Fin 2)) (Term.var 1)) ![w i, w' i]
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
    Holds ϖ I.pres.graph (Sum.elim (I.assignK s w.1 τ.1) fun _ => t) →
    Holds ϖ J.pres.graph (Sum.elim (J.assignK s w'.1 τ'.1) fun _ => t') →
    Holds ϖ (vrvEqF
        (rvMulT (rvPowT (Term.var (0 : Fin (2 + m + m))) J.pres.n)
          (rvProdT (fun i => Term.var (Fin.castAdd m (Fin.natAdd 2 i)))
            (fun _ => I.pres.n * J.pres.n)))
        (rvMulT (rvPowT (Term.var 1) I.pres.n)
          (rvProdT (fun i => Term.var (Fin.natAdd (2 + m) i)) (fun _ => I.pres.n * J.pres.n))))
      (Fin.append (Fin.append ![t, t'] w.1) w'.1)

/-- **Proposition 4.1 (2) over `𝕊_{E,ϖ}`.** If `(I, σ)` and `(J, ρ)` are isomorphic in `μΓ[m]` over
`𝕊_{E,ϖ}` (by a quantifier-free `θ`, at every root of `P` in every model of `ACVFpt`), then there is
`N` such that `ev^Γ_L(I, σ) = ev^Γ_L(J, ρ)` at `ϑ_L` for every `(L, ϖ_L, ϑ_L) ∈ 𝔏_E` with
`p_L > N`. -/
def Prop41_2E (P : Polynomial ℤ) : Prop :=
  ∀ {m : ℕ} (I J : GammaCodeP 1 m)
    (θ : LRVpt.Formula ((Fin 1 ⊕ Fin 0) ⊕ Fin ((m + I.a) + (m + J.a)))),
    I.IsQF → J.IsQF → θ.IsQF →
    (∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt →
      ∀ y : K, IsRootAt ϖ P y →
        I.IsObject ϖ (rootAssign y) ∧ J.IsObject ϖ (rootAssign y) ∧
          IsGammaIsoP I J θ ϖ (rootAssign y)) →
    ∃ N : ℕ, ∀ T : RootedLocalField P, N < T.toPointedLocalField.p →
      I.evGammaL T.toPointedLocalField ![T.theta] = J.evGammaL T.toPointedLocalField ![T.theta]

/-- In the model `K` at the parameters `s`, the formula `δS(s; d)` defines `δ^♯` for an element
`δ ∈ Γ` (Section 4's `IsGammaPoint` with parameters). -/
def IsGammaPointP {p : ℕ} (δS : LRVpt.Formula ((Fin p ⊕ Fin 0) ⊕ Fin 1)) {K : Type}
    [LRV.Structure K] (ϖ : K) (s : Fin p ⊕ Fin 0 → K) : Prop :=
  (∃ d : K, iRV d ∧ d ≠ iRVZero ∧ Holds ϖ δS (Sum.elim s ![d])) ∧
  (∀ d : K, iRV d → Holds ϖ δS (Sum.elim s ![d]) → d ≠ iRVZero) ∧
  (∀ d d' : K, iRV d → iRV d' → Holds ϖ δS (Sum.elim s ![d]) → Holds ϖ δS (Sum.elim s ![d']) →
    Holds ϖ (vrvEqF (Term.var (0 : Fin 2)) (Term.var 1)) ![d, d']) ∧
  ∀ d d' : K, iRV d → iRV d' → d' ≠ iRVZero → Holds ϖ δS (Sum.elim s ![d]) →
    Holds ϖ (vrvEqF (Term.var (0 : Fin 2)) (Term.var 1)) ![d, d'] →
    Holds ϖ δS (Sum.elim s ![d'])

/-- In the model `K` at the parameters `s`, `(J, ρ) = (I + δ e_i, σ_δ)` (Section 4's `IsTranslate`
with parameters). -/
def IsTranslateP {p m : ℕ} (I J : GammaCodeP p m) (hJ : J.a = I.a)
    (δS : LRVpt.Formula ((Fin p ⊕ Fin 0) ⊕ Fin 1)) (i : Fin m) {K : Type} [LRV.Structure K]
    (ϖ : K) (s : Fin p ⊕ Fin 0 → K) : Prop :=
  let mulAt (w : Fin m → K) (d : K) : Fin m → K :=
    Function.update w i (Structure.funMap (L := LRV) Fn.rvMul ![w i, d])
  (∀ (w' : Fin m → K) (τ : Fin I.a → K), (∀ j, iRV (w' j)) → (∀ j, iRV (τ j)) →
    (Holds ϖ J.dom (J.assignK s w' (τ ∘ Fin.cast hJ)) ↔
      ∃ (w : Fin m → K) (d : K), (∀ j, iRV (w j)) ∧ iRV d ∧ Holds ϖ δS (Sum.elim s ![d]) ∧
        Holds ϖ I.dom (I.assignK s w τ) ∧ w' = mulAt w d)) ∧
  ∀ (w : Fin m → K) (τ : Fin I.a → K) (d t t' : K), (∀ j, iRV (w j)) → (∀ j, iRV (τ j)) →
    iRV d → iRV t → iRV t' → Holds ϖ δS (Sum.elim s ![d]) → Holds ϖ I.dom (I.assignK s w τ) →
    Holds ϖ I.pres.graph (Sum.elim (I.assignK s w τ) fun _ => t) →
    Holds ϖ J.pres.graph (Sum.elim (J.assignK s (mulAt w d) (τ ∘ Fin.cast hJ)) fun _ => t') →
    Holds ϖ (vrvEqF (rvMulT (rvPowT (Term.var (0 : Fin 3)) I.pres.n)
        (rvPowT (Term.var 2) (I.pres.n * J.pres.n))) (rvPowT (Term.var 1) J.pres.n)) ![t', t, d]

/-- **Proposition 4.1 (3) over `𝕊_{E,ϖ}`.** Let `δ ∈ Γ` be definable over `𝕊_{E,ϖ}` (`δ^♯` given
by `δS`) with a definable function `c : X → δ^♯`, for an object `𝐗` of `μRV[r]` over `𝕊_{E,ϖ}` (the paper:
`μRES[r]`).
Then there is `N` such that for every `(L, ϖ_L, ϑ_L) ∈ 𝔏_E` with `p_L > N`, either `X(L) = ∅`, or
`δ^♯(L) ≠ ∅` and `ev^Γ_L(I + δ e_i, σ_δ) = ev^Γ_L(I, σ)` at `ϑ_L`. -/
def Prop41_3E (P : Polynomial ℤ) : Prop :=
  ∀ {r m : ℕ} (X : RVCode 1 0 r) (I J : GammaCodeP 1 m) (hJ : J.a = I.a)
    (δS : LRVpt.Formula ((Fin 1 ⊕ Fin 0) ⊕ Fin 1))
    (i : Fin m) (c : LRVpt.Formula ((Fin 1 ⊕ Fin 0) ⊕ Fin (X.m + 1))),
    X.IsQF → I.IsQF → J.IsQF → δS.IsQF → c.IsQF →
    (∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt →
      ∀ y : K, IsRootAt ϖ P y →
        IsRVFamilyAtRoot X (⊤ : LRVpt.Formula (Params (0 + 1) 0)) ϖ y ∧
        I.IsObject ϖ (rootAssign y) ∧ J.IsObject ϖ (rootAssign y) ∧
        IsGammaPointP δS ϖ (rootAssign y) ∧ IsTranslateP I J hJ δS i ϖ (rootAssign y) ∧
        ∀ u : Fin X.m → K, (∀ j, iRV (u j)) → Holds ϖ X.dom (Sum.elim (rootAssign y) u) →
          ∃ d : K, iRV d ∧ Holds ϖ δS (Sum.elim (rootAssign y) ![d]) ∧
            Holds ϖ c (Sum.elim (rootAssign y) (Fin.append u ![d])) ∧
            ∀ d' : K, iRV d' → Holds ϖ c (Sum.elim (rootAssign y) (Fin.append u ![d'])) →
              d' = d) →
    ∃ N : ℕ, ∀ T : RootedLocalField P, N < T.toPointedLocalField.p →
      X.pointsL T.toPointedLocalField ![T.theta] Fin.elim0 = ∅ ∨
        ((∃ d : RVLUnit T.toPointedLocalField.carrier,
            Holds T.toPointedLocalField.pt δS
              (Sum.elim (T.toPointedLocalField.assign ![T.theta] Fin.elim0)
                ![T.toPointedLocalField.rvPt d])) ∧
          J.evGammaL T.toPointedLocalField ![T.theta] = I.evGammaL T.toPointedLocalField ![T.theta])

/-- **The text after Proposition 4.1, over `𝕊_{E,ϖ}`**: `ev^Γ_L` alone is not invariant under the
translations by `δ`. Example: `m = 1`, `I = {0}` with `σ = 0` and `δ = vv(ϖ)/2` (codes that do not
use the root); for every `(L, ϖ_L, ϑ_L) ∈ 𝔏_E` in which `ϖ_L` is a uniformizer,
`ev^Γ_L(I, σ) = 1` and `ev^Γ_L(I + δ, σ_δ) = 0`. -/
def Prop41NotInvariantE (P : Polynomial ℤ) : Prop :=
  ∃ (I J : GammaCodeP 1 1) (hJ : J.a = I.a) (δS : LRVpt.Formula ((Fin 1 ⊕ Fin 0) ⊕ Fin 1)),
    I.IsQF ∧ J.IsQF ∧ δS.IsQF ∧
    (∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt →
      ∀ y : K, IsRootAt ϖ P y →
        I.IsObject ϖ (rootAssign y) ∧ J.IsObject ϖ (rootAssign y) ∧
          IsGammaPointP δS ϖ (rootAssign y) ∧ IsTranslateP I J hJ δS 0 ϖ (rootAssign y)) ∧
    ∀ T : RootedLocalField P,
      ordZ T.toPointedLocalField.carrier T.toPointedLocalField.point = 1 →
      I.evGammaL T.toPointedLocalField ![T.theta] = 1 ∧
        J.evGammaL T.toPointedLocalField ![T.theta] = 0

/-! ## Theorem 5.4 over `𝕊_{E,ϖ}` -/

open SpecializingHK.PaperII.Section5 in
/-- `𝐄` is a definable family of exponential data of dimension `k` over a set `C ⊆ VF^p × RV_∞^q`
definable over `𝕊_{E,ϖ}` (Section 5's `ExpCode.IsFamily` over `𝕊_{E,ϖ}`): the formulas are
quantifier free; in `𝕌` over `𝕊_{E,ϖ}` (every model of `ACVFpt`, every root `y` of `P`) `A` is a
family over `C` at `y` and `ξ` defines a function `A_{y,b} → VF` for every `b` with `C(y, b)`; and
for every `𝕄 ⊨ HEN_{0,E}` (a henselian realization with a root `y` of `P` in its base) and every
`b` with `C(y, b)` in `𝕄`, the object that `A` defines at `(y, b)` is bounded. -/
def ExpIsFamilyE (P : Polynomial ℤ) {p q k : ℕ} (C : LRVpt.Formula (Fin (p + 1) ⊕ Fin q))
    (E : ExpCode (p + 1) q k) : Prop :=
  C.IsQF ∧ E.A.IsQF ∧ E.ξ.IsQF ∧
  (∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt →
    ∀ y : K, IsRootAt ϖ P y →
      IsVFFamilyAtRoot E.A C ϖ y ∧
      ∀ s : Params p q → K, IsSorted s → Holds ϖ C (pack y s) →
        ∀ x : Fin k ⊕ Fin E.A.m → K, IsSorted x → Holds ϖ E.A.dom (Sum.elim (pack y s) x) →
          ExpCode.DefinesVF ϖ E.ξ (Sum.elim (pack y s) x)) ∧
  ∀ R : HenRealization, OnRootFibres R.basePt P C fun s =>
    ∀ W : VFCode.Obj R k, E.A.Realizes R (Subtype.val ∘ s) W → IsBounded R.hc R.S W

open SpecializingHK.PaperII.Section5 in
/-- **Theorem 5.4 over `𝕊_{E,ϖ}`** (Remark 6.1 (4)). Let `C` be definable over `𝕊_{E,ϖ}`,
`𝐄_1, …, 𝐄_r` definable families of exponential data of dimension `k` over `C`, and
`n_1, …, n_r ∈ ℤ`. Suppose that for every `𝕄 ⊨ HEN_{0,E}` and every `b ∈ C(𝕄)` the combination
`∑_i n_i 𝐄_{i,b}` is stably negligible over `𝕄`. Then there is `N` such that for every
`(L, ϖ_L, ϑ_L) ∈ 𝔏_E` with `p_L > N`, every `b` with `(ϑ_L, b) ∈ C(L)` and every `ψ ∈ Ψ_L`, each
`(𝐄_{i,b})_L(ψ)` is well defined and `∑_i n_i (𝐄_{i,b})_L(ψ) = 0`. -/
def Thm54E (P : Polynomial ℤ) : Prop :=
  ∀ {p q k r : ℕ} (C : LRVpt.Formula (Fin (p + 1) ⊕ Fin q)) (E : Fin r → ExpCode (p + 1) q k)
    (n : Fin r → ℤ),
    (∀ i, ExpIsFamilyE P C (E i)) →
    (∀ R : HenRealization, OnRootFibres R.basePt P C fun s =>
      ∀ Dd : Fin r → ExpDatum R.hc R.S k,
        (∀ i, (E i).RealizesIn R.S R.ϖ (Subtype.val ∘ s) (Dd i)) →
          StablyNegligible R.hc R.hv R.S Dd n) →
    EventuallyOnRoots P C fun L u c =>
      (∀ i, (E i).WellDefinedL L u c) ∧
      ∀ ψ ∈ Psi L.carrier, ∑ i, (n i : ℂ) * (E i).expIntL L ψ u c = 0

open SpecializingHK.PaperII.Section5 in
/-- **The sentence before Theorem 5.4, over `𝕊_{E,ϖ}`**: for a definable family of exponential
data over `C` definable over `𝕊_{E,ϖ}`, `𝐄_L(ψ)` is well defined (`WellDefinedL`) for every
`(L, ϖ_L, ϑ_L) ∈ 𝔏_E` with `p_L` large, uniformly in the root and in `b` with `(ϑ_L, b) ∈ C(L)`. -/
def ExpWellDefinedE (P : Polynomial ℤ) : Prop :=
  ∀ {p q k : ℕ} (C : LRVpt.Formula (Fin (p + 1) ⊕ Fin q)) (E : ExpCode (p + 1) q k),
    ExpIsFamilyE P C E → EventuallyOnRoots P C fun L u c => E.WellDefinedL L u c

/-! ## Theorems 5.6 and 5.7 (Remark 6.1 (6)) -/

section Motivic

open SpecializingHK.PaperII.Section5

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M))
  [CharZero (VF M)] {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
  (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

/-- The conclusion of Theorem 5.6 over one base `𝕊` (Section 5's `Thm56` is
`∀ 𝕊, Thm56At hc hv 𝕊`). -/
def Thm56At (S : PaperBase M) : Prop :=
  ∀ {n : ℕ} (G : MvPolynomial (Fin n) (VF M)), G ≠ 0 → CoeffsIn S G →
    ∃ (P : MvPolynomial (Fin n) (VF M)) (e : (Fin n → VF M) → VF M),
      P ≠ 0 ∧ CoeffsIn S P ∧ DefinableFunOn S {a | MvPolynomial.eval a P ≠ 0} e ∧
      ∃ he : ∀ a, MvPolynomial.eval a P ≠ 0 → e a ≠ 0,
      ∀ a (ha : MvPolynomial.eval a P ≠ 0),
        (∀ u ∈ ball a (e a), MvPolynomial.eval u P ≠ 0) ∧
        ∀ a' ∈ ball a (e a), ∀ (r' : VF M) (hr' : r' ≠ 0), vfValue (e a) ≤ vfValue r' →
          ∀ D₁ D₂ : ExpDatum hc (ext hc S (Fin.append (Fin.append a a') ![r'])) n,
            IsBernD hc G a' (DiamondIntegral.Section2.finiteValue r' hr') D₁ →
            IsBernD hc G a (DiamondIntegral.Section2.finiteValue (e a) (he a ha)) D₂ →
              (∀ c t : VF M, InO t → Cond51 hc hv (le_refl _) ![D₁, D₂] ![1, -1] c t n) ∧
              StablyNegligible hc hv _ ![D₁, D₂] ![1, -1]

end Motivic

open SpecializingHK.PaperII.Section5 in
/-- **Theorem 5.7 for the members of `𝔏_E`** (Remark 6.1 (6)): for `n, d ≥ 1` there is `N` such
that for every `(L, ϖ_L, ϑ_L) ∈ 𝔏_E` with `p_L > N`, every `ψ ∈ Ψ_L` and every nonzero polynomial
`G ∈ L[y_1, …, y_n]` of degree at most `d` (for instance one with coefficients in `ℤ[ϑ_L]`),
`𝓕(abs(G)_L)` agrees with a locally constant function on `{P ≠ 0}` for a nonzero `P`. -/
def Thm57E (P : Polynomial ℤ) : Prop :=
  ∀ n d : ℕ, 1 ≤ n → 1 ≤ d → ∃ N : ℕ, ∀ T : RootedLocalField P, N < T.toPointedLocalField.p →
    ∀ [MeasurableSpace T.toPointedLocalField.carrier] [BorelSpace T.toPointedLocalField.carrier],
    ∀ ψ ∈ Psi T.toPointedLocalField.carrier,
    ∀ G : MvPolynomial (Fin n) T.toPointedLocalField.carrier, G ≠ 0 → G.totalDegree ≤ d →
      BernsteinConclusion T.toPointedLocalField.carrier ψ G

end SpecializingHK.PaperII.Section6
