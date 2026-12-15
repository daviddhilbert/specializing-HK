import SpecializingHK.PaperIII.Section4.BaseChangeK
import SpecializingHK.PaperIII.Section4.JetFormula
import SpecializingHK.PaperIII.Section4.RamifiedAux3

/-!
# Paper III, Section 4: ramified extensions (Proposition 4.13 and the claim for `K_e`)

Let `e ≥ 2`, `s ∈ 𝕌` with `s^e = t` and `K_e = k((s)) ⊇ K`, with `μ_{K_e}` normalized by `v(s) = 1`
(a setting `Le` for the same field `k` with `Le.t^e = L.t`). For an object `𝐀 = (A, ω)` of `μVF^⋄[n]`
over `K` with `A ⊆ VF^n` (no `RV`-coordinates) and `x = (x_0, …, x_{e-1}) ∈ (VF^n)^e` put
`P_x(Z) = ∑_{j < e} x_j Z^j`, and

  `R_e(A) = {x | P_x(θ) ∈ A for every root θ of Z^e = t}`,  `ω^{R_e}(x) = ∑_θ ω(P_x(θ))`

(`ramObject`; the paper's `R(𝐀)`, `ω^R` for `e = 2`). Then `R_e(𝐀)` is an object of `μVF^⋄[en]` over
`K` and

  `μ_{K_e}([𝐀]) = 𝕃^{-(e-1)n/2} μ_K([R_e(𝐀)])`

(`proposition_4_13` for `e = 2`, `ramified_e` for all `e ≥ 2`, the claim after Proposition 4.13).
Also: the examples `R(𝒪) = 𝒪 × 𝔠(0, -1/2)`, `R(𝔪) = 𝔪 × 𝔬(0, -1/2)` with the values they give, and the
remark on `RV`-coordinates: `{ξ ∈ RV | ξ² = rv(t)}` has two points over `F((s))` and none over `F((t))`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecializingHK.PaperI.Section2
open DiamondIntegral.Section6
open FourierSection2

namespace SpecializingHK.PaperIII.Section4

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] [CharZero (DiamondIntegral.Section2.VF M)]
variable {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)

namespace LaurentSetting

/-- The roots `θ` of `Z^e = t` in `VF`. -/
def tRoots (e : ℕ) : Set (DiamondIntegral.Section2.VF M) := {θ | θ ^ e = L.t}

theorem tRoots_ncard (e : ℕ) (he : 1 ≤ e) : (L.tRoots e).ncard = e :=
  RamifiedAux.rootsSet_ncard L e he

/-- `P_x(θ) = ∑_{j < e} x_j θ^j ∈ VF^n` for `x ∈ (VF^n)^e` (block `j` holds `x_j`). -/
def evalRoots (e n : ℕ) (x : Fin (e * n) → DiamondIntegral.Section2.VF M)
    (θ : DiamondIntegral.Section2.VF M) : Fin n → DiamondIntegral.Section2.VF M :=
  fun i => ∑ j : Fin e, x (finProdFinEquiv (j, i)) * θ ^ (j : ℕ)

/-- **`R_e(𝐀) = (R_e(A), ω^{R_e})`**, an object of `μVF^⋄[en]` over `K` (Proposition 4.13, first
assertion, for `e = 2`; the claim after it for `e ≥ 2`). -/
def ramObject (e : ℕ) (he : 2 ≤ e) {n : ℕ} (A : DiamondCategory.VFObject (L.S.base : Set M) n)
    (hA : A.labels = 0) : DiamondCategory.VFObject (L.S.base : Set M) (e * n) :=
  RamifiedAux.ramObjectAux L e he A hA

theorem ramObject_labels (e : ℕ) (he : 2 ≤ e) {n : ℕ}
    (A : DiamondCategory.VFObject (L.S.base : Set M) n) (hA : A.labels = 0) :
    (L.ramObject e he A hA).labels = 0 :=
  RamifiedAux.ramObjectAux_labels L e he A hA

/-- `x ∈ R_e(A)` iff `P_x(θ) ∈ A` for every root `θ` of `Z^e = t`. -/
theorem ramObject_mem (e : ℕ) (he : 2 ≤ e) {n : ℕ}
    (A : DiamondCategory.VFObject (L.S.base : Set M) n) (hA : A.labels = 0)
    (x : Fin (e * n) → DiamondIntegral.Section2.VF M) :
    (∃ s, (x, s) ∈ (L.ramObject e he A hA).carrier.carrier) ↔
      ∀ θ ∈ L.tRoots e, ∃ s, (evalRoots e n x θ, s) ∈ A.carrier.carrier :=
  RamifiedAux.ramObjectAux_mem L e he A hA x

/-- `ω^{R_e}(x) = ∑_θ ω(P_x(θ))` (a product in the multiplicative notation of `Γ`). -/
theorem ramObject_form (e : ℕ) (he : 2 ≤ e) {n : ℕ}
    (A : DiamondCategory.VFObject (L.S.base : Set M) n) (hA : A.labels = 0)
    (p : (L.ramObject e he A hA).carrier) :
    ∃ hp : ∀ θ ∈ L.tRoots e, ∃ s, (evalRoots e n p.1.1 θ, s) ∈ A.carrier.carrier,
      gammaMapValue (L.ramObject e he A hA).form p =
        ∏ᶠ (θ : DiamondIntegral.Section2.VF M) (hθ : θ ∈ L.tRoots e),
          gammaMapValue A.form ⟨(evalRoots e n p.1.1 θ, (hp θ hθ).choose), (hp θ hθ).choose_spec⟩ :=
  RamifiedAux.ramObjectAux_form L e he A hA p

/-- **Proposition 4.13** with the residue-field compatibility `L2.residueHom = L.residueHom`
ensuring that `K_2 = k((s))` extends `K = k((t))` with the same `k`-algebra structure on the
residue field. -/
theorem proposition_4_13_of_residueHom (L2 : LaurentSetting k M) (hs : L2.t ^ 2 = L.t)
    (hle : L.S.base ≤ L2.S.base) (hres : L2.residueHom = L.residueHom)
    {n : ℕ} (A : DiamondCategory.VFObject (L.S.base : Set M) n) (hA : A.labels = 0) :
    L2.muK (Bounded.baseChange L.hc (ModelValueGroup M) hle (Bounded.cls L.hc A)) =
      KL _ false (-(n : ℚ) / 2) * L.muK (Bounded.cls L.hc (L.ramObject 2 le_rfl A hA)) :=
  RamifiedAux.proposition_4_13_of_residueHom L L2 hs hle hres A hA

/-- **The claim after Proposition 4.13** for `e ≥ 2`, with the residue-field compatibility
`Le.residueHom = L.residueHom`. -/
theorem ramified_e_of_residueHom (e : ℕ) (he : 2 ≤ e) (Le : LaurentSetting k M)
    (hs : Le.t ^ e = L.t) (hle : L.S.base ≤ Le.S.base) (hres : Le.residueHom = L.residueHom)
    {n : ℕ} (A : DiamondCategory.VFObject (L.S.base : Set M) n) (hA : A.labels = 0) :
    Le.muK (Bounded.baseChange L.hc (ModelValueGroup M) hle (Bounded.cls L.hc A)) =
      KL _ false (-((e : ℚ) - 1) * n / 2) * L.muK (Bounded.cls L.hc (L.ramObject e he A hA)) :=
  RamifiedAux.ramified_e_of_residueHom L e he Le hs hle hres A hA

/-- **The claim after Proposition 4.13** for `e ≥ 2`, when `Le.ι` agrees with `L.ι` on constants
`k`. -/
theorem ramified_e_of_const (e : ℕ) (he : 2 ≤ e) (Le : LaurentSetting k M)
    (hs : Le.t ^ e = L.t) (hle : L.S.base ≤ Le.S.base)
    (hconst : ∀ c : k, Le.ι (HahnSeries.C c) = L.ι (HahnSeries.C c))
    {n : ℕ} (A : DiamondCategory.VFObject (L.S.base : Set M) n) (hA : A.labels = 0) :
    Le.muK (Bounded.baseChange L.hc (ModelValueGroup M) hle (Bounded.cls L.hc A)) =
      KL _ false (-((e : ℚ) - 1) * n / 2) * L.muK (Bounded.cls L.hc (L.ramObject e he A hA)) :=
  RamifiedAux.ramified_e_of_const L e he Le hs hle hconst A hA

/-- **The claim after Proposition 4.13** over `k = ℚ`, where `Le.residueHom = L.residueHom` holds
automatically. -/
theorem ramified_e_rat (L : LaurentSetting ℚ M) (e : ℕ) (he : 2 ≤ e) (Le : LaurentSetting ℚ M)
    (hs : Le.t ^ e = L.t) (hle : L.S.base ≤ Le.S.base)
    {n : ℕ} (A : DiamondCategory.VFObject (L.S.base : Set M) n) (hA : A.labels = 0) :
    Le.muK (Bounded.baseChange L.hc (ModelValueGroup M) hle (Bounded.cls L.hc A)) =
      KL _ false (-((e : ℚ) - 1) * n / 2) * L.muK (Bounded.cls L.hc (L.ramObject e he A hA)) :=
  RamifiedAux.ramified_e_rat L e he Le hs hle A hA

/-- **Proposition 4.13.** Let `K_2 = k((s))`, `s^2 = t`, embedded over `K` (`L2`: `K ⊆ K_2`, the same
constants `k`, `s^2 = t`), with `μ_{K_2}`
normalized by `v(s) = 1`. For an object `𝐀` of `μVF^⋄[n]` over `K` with `A ⊆ VF^n`,
`μ_{K_2}([𝐀]) = 𝕃^{-n/2} μ_K([R(𝐀)])`, where on the left `[𝐀]` is the class over `K_2`. -/
theorem proposition_4_13 (L2 : LaurentSetting k M) (hs : L2.t ^ 2 = L.t)
    (hle : L.S.base ≤ L2.S.base) (hconst : ∀ c : k, L2.ι (HahnSeries.C c) = L.ι (HahnSeries.C c))
    {n : ℕ} (A : DiamondCategory.VFObject (L.S.base : Set M) n) (hA : A.labels = 0) :
    L2.muK (Bounded.baseChange L.hc (ModelValueGroup M) hle (Bounded.cls L.hc A)) =
      KL _ false (-(n : ℚ) / 2) * L.muK (Bounded.cls L.hc (L.ramObject 2 le_rfl A hA)) := by
  have h := L.ramified_e_of_const 2 le_rfl L2 hs hle hconst A hA
  convert h using 3
  norm_num

/-- **The claim after Proposition 4.13.** For `e ≥ 2`, `K_e = k((s)) ⊇ K` (the same constants `k`),
`s^e = t`, normalized by
`v(s) = 1`: `μ_{K_e}([𝐀]) = 𝕃^{-(e-1)n/2} μ_K([R_e(𝐀)])`. -/
theorem ramified_e (e : ℕ) (he : 2 ≤ e) (Le : LaurentSetting k M) (hs : Le.t ^ e = L.t)
    (hle : L.S.base ≤ Le.S.base) (hconst : ∀ c : k, Le.ι (HahnSeries.C c) = L.ι (HahnSeries.C c))
    {n : ℕ} (A : DiamondCategory.VFObject (L.S.base : Set M) n) (hA : A.labels = 0) :
    Le.muK (Bounded.baseChange L.hc (ModelValueGroup M) hle (Bounded.cls L.hc A)) =
      KL _ false (-((e : ℚ) - 1) * n / 2) * L.muK (Bounded.cls L.hc (L.ramObject e he A hA)) :=
  L.ramified_e_of_const e he Le hs hle hconst A hA

/-- **After Proposition 4.13, the examples.** `R(𝒪) = 𝒪 × 𝔠(0, -1/2)` and `R(𝔪) = 𝔪 × 𝔬(0, -1/2)`; with
Proposition 4.6 they give `μ_{K_2}(𝐜_0) = 𝕃^{1/2}` and `μ_{K_2}(𝐨_0) = 𝕃^{-1/2}`. -/
theorem proposition_4_13_examples (L2 : LaurentSetting k M) (hs : L2.t ^ 2 = L.t)
    (hle : L.S.base ≤ L2.S.base) :
    (∀ x : Fin (2 * 1) → DiamondIntegral.Section2.VF M,
      (∀ θ ∈ L.tRoots 2, (1 : DiamondIntegral.Section2.Gamma M).val ≤
          DiamondIntegral.Section2.vfValue (evalRoots 2 1 x θ 0)) ↔
        ((1 : DiamondIntegral.Section2.Gamma M).val ≤
            DiamondIntegral.Section2.vfValue (x (finProdFinEquiv (0, 0))) ∧
          (L.ratValue (-1 / 2)).val ≤ DiamondIntegral.Section2.vfValue (x (finProdFinEquiv (1, 0))))) ∧
    (∀ x : Fin (2 * 1) → DiamondIntegral.Section2.VF M,
      (∀ θ ∈ L.tRoots 2, (1 : DiamondIntegral.Section2.Gamma M).val <
          DiamondIntegral.Section2.vfValue (evalRoots 2 1 x θ 0)) ↔
        ((1 : DiamondIntegral.Section2.Gamma M).val <
            DiamondIntegral.Section2.vfValue (x (finProdFinEquiv (0, 0))) ∧
          (L.ratValue (-1 / 2)).val < DiamondIntegral.Section2.vfValue (x (finProdFinEquiv (1, 0))))) ∧
    L2.muK (Bounded.baseChange L.hc (ModelValueGroup M) hle (L.cK 0)) = KL _ false (1 / 2) ∧
    L2.muK (Bounded.baseChange L.hc (ModelValueGroup M) hle (L.oK 0)) = KL _ false (-1 / 2) :=
  RamifiedAux.proposition_4_13_examples_aux L L2 hs hle

/-- **After Proposition 4.13, on `RV`-coordinates.** For a field `F ⊇ k`, `{ξ ∈ RV | ξ² = rv(t)}` has
no point in `E_F = F((t))` and two points in `F((s))`, `s² = t`. -/
theorem rv_sqrt_t_points (F : Type) [Field F] [CharZero F] [Algebra k F] (E : L.Ext F)
    (E2 : LaurentSetting F M) (hs : E2.t ^ 2 = E.LF.t) :
    (∀ x : DiamondIntegral.Section2.VF M, x.val ∈ E.LF.S.base →
        DiamondIntegral.Section2.rv M x ^ 2 ≠ DiamondIntegral.Section2.rv M L.t) ∧
      {ξ : DiamondIntegral.Section2.RV M | ξ.val.val ∈ E2.S.base ∧
        ξ.val ^ 2 = DiamondIntegral.Section2.rv M L.t}.ncard = 2 :=
  RamifiedAux.rv_sqrt_t_points_aux L F E E2 hs

end LaurentSetting

end SpecializingHK.PaperIII.Section4
