import SpecializingHK.PaperIII.Section6.BridgeFn61
import SpecializingHK.PaperIII.Section3.FnPrEDomain

/-!
# Paper III, Remark 6.1 (1), Corollary 3.4 (2): partial integrals on a definable domain over `𝕊_{E,ϖ}`

Remark 6.1 (1) of paper III (`\label{rem:numfield}`) extends the results of Section 3 to the number-field base
`𝕊_{E,ϖ} = dcl(ϑ, ϖ)` and the class `𝔏_E` (`RootedLocalField D.P`) with one residue-characteristic bound for all
roots `ϑ_T`. In Section 3, Corollary 3.4 (2) (`\label{sp:fn}`) states that for a definable set `A ⊆ VF^N`, a
coordinate subset `E ⊆ [N]`, and `f ∈ fn(A, KRC)`, the partial integral `pr_E(f) : a ↦ ∫_{A_a} f` of `[F, §2]` lies
in `fn(pr_E(A), KRC)` and specializes, for `p_T` large, to `a ↦ ∫_{A_a(T)} f_T dx`, where `A_a` is the fibre of `A`
over `a`; and the sentence after Corollary 3.4 states the same over `𝕊_{E,ϖ}⟨b⟩` for definable families over a set
`C` of parameters, uniformly in `b ∈ C(T)`.

This module extends Section 3's `FnPrEDomain` to `𝕊_{E,ϖ}` and `𝔏_E`, following the encoding and reduction of
`BridgeFn61` (the root `ϑ` as the extra first `VF` parameter over `pointedBaseOf`; as in Section 3 and `BridgeFn61`,
parameters are `VF`-coordinates and sets are given by quantifier-free formulas, with the projected domain `pr_E(A)`
given by a quantifier-free formula `β` via quantifier elimination, and the specialization equalities holding uniformly
for all `a ∈ T^{|E|}` — hence in particular on `𝔓_{pr_E(A), E}`, including at points `a` where `A_a(T)` is empty,
where both sides vanish):

* **Quantifier-free codes for projected domains over `𝕊_{E,ϖ}`**: `exists_qf_prPermDomain_E`,
  `exists_qf_pintDomain_E`, `exists_qf_prEDomain_E`, and the family versions `exists_qf_family_prPermDomain_E`,
  `exists_qf_family_pintDomain_E`, `exists_qf_family_prEDomain_E` (wrapping Section 3's `exists_qf_family_*Domain`);
* **Vanishing outside `A(T)`**: `repLocalE_eq_zero_off_domain`;
* **Single functions over `𝕊_{E,ϖ}`**: `corollary_3_4_2_pint_domain_E` (and `_germ_E`),
  `corollary_3_4_2_prPerm_domain_E` (and `_germ_E`), `corollary_3_4_2_prE_domain_E` (and `_germ_E`), combining
  membership `pr_E(f) ∈ fn(pr_E(A), KRC)` (via Section 3's base-generic lemmas) with the uniform fibre-integral
  specialization over `A_a(T)` for `p_T` large (with a single cutoff independent of the roots `ϑ_T` and of `a`);
* **Definable families over `𝕊_{E,ϖ}⟨b⟩`, uniformly in `b ∈ C(T)` and the roots `ϑ_T`**:
  `corollary_3_4_2_family_pint_domain_E`, `corollary_3_4_2_family_pint_domain_self_E`,
  `corollary_3_4_2_family_prPerm_domain_E`, `corollary_3_4_2_family_prPerm_domain_closed_E`, `KRCFamily.exists_prE_E`,
  `corollary_3_4_2_family_prE_domain_E`, `corollary_3_4_2_family_prE_domain_closed_E`, and the bundled
  `corollary_3_4_2_domain_E`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language MeasureTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section2 (VF)
open FourierSection2

namespace SpecializingHK.PaperIII.Section6

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5
open SpecializingHK.PaperI.Section6
open SpecializingHK.PaperIII.Section3
open SpecializingHK.PaperIII.Section4.TransportsAux

/-! ### Quantifier-free codes for projected domains over `𝕊_{E,ϖ}` -/

section QFCodesE

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ θ : M) (hθ : iVF θ)

include hc in
/-- The projection `prPermDomain σ A` of a definable set `A ⊆ VF^{n + m}` over `𝕊_{E,ϖ}` (given by a formula `α`
with the root as its first `VF` variable) is defined over `𝕊_{E,ϖ}` by a quantifier-free formula `β`. -/
theorem exists_qf_prPermDomain_E {n m : ℕ} (σ : Equiv.Perm (Fin (n + m)))
    (α : LRVpt.Formula (Fin (1 + (n + m)) ⊕ Fin 0))
    (A : Set (Fin (n + m) → VF M))
    (hA : A = {x | Holds ϖ α (vfAssign (Fin.append ![⟨θ, hθ⟩] x))}) :
    ∃ β : LRVpt.Formula (Fin (1 + n) ⊕ Fin 0), β.IsQF ∧
      prPermDomain σ A = {a : Fin n → VF M | Holds ϖ β (vfAssign (Fin.append ![⟨θ, hθ⟩] a))} := by
  obtain ⟨β, hβq, hβ⟩ := exists_qf_family_prPermDomain hc ϖ σ α
  exact ⟨β, hβq, hA.symm ▸ hβ ![⟨θ, hθ⟩]⟩

include hc in
/-- The projection `pintDomain A` of a definable set `A ⊆ VF^{n + m}` over `𝕊_{E,ϖ}` is defined over `𝕊_{E,ϖ}` by a
quantifier-free formula `β`. -/
theorem exists_qf_pintDomain_E {n m : ℕ}
    (α : LRVpt.Formula (Fin (1 + (n + m)) ⊕ Fin 0))
    (A : Set (Fin (n + m) → VF M))
    (hA : A = {x | Holds ϖ α (vfAssign (Fin.append ![⟨θ, hθ⟩] x))}) :
    ∃ β : LRVpt.Formula (Fin (1 + n) ⊕ Fin 0), β.IsQF ∧
      pintDomain A = {a : Fin n → VF M | Holds ϖ β (vfAssign (Fin.append ![⟨θ, hθ⟩] a))} :=
  exists_qf_prPermDomain_E hc ϖ θ hθ (Equiv.refl _) α A hA

include hc in
/-- The projection `prEDomain E A` of a definable set `A ⊆ VF^N` over `𝕊_{E,ϖ}` is defined over `𝕊_{E,ϖ}` by a
quantifier-free formula `β`. -/
theorem exists_qf_prEDomain_E {N : ℕ} (E : Finset (Fin N))
    (α : LRVpt.Formula (Fin (1 + N) ⊕ Fin 0))
    (A : Set (Fin N → VF M))
    (hA : A = {x | Holds ϖ α (vfAssign (Fin.append ![⟨θ, hθ⟩] x))}) :
    ∃ β : LRVpt.Formula (Fin (1 + E.card) ⊕ Fin 0), β.IsQF ∧
      prEDomain E A = {a : Fin E.card → VF M | Holds ϖ β (vfAssign (Fin.append ![⟨θ, hθ⟩] a))} := by
  obtain ⟨β, hβq, hβ⟩ := exists_qf_family_prEDomain hc ϖ E α
  exact ⟨β, hβq, hA.symm ▸ hβ ![⟨θ, hθ⟩]⟩

include hc in
/-- For a definable family `A_b = {x | α(ϑ, b, x)} ⊆ VF^{n + m}` over `𝕊_{E,ϖ}⟨b⟩`, the projected family
`prPermDomain σ A_b ⊆ VF^n` is defined by a quantifier-free formula `β(ϑ, b, a)`. -/
theorem exists_qf_family_prPermDomain_E {p n m : ℕ} (σ : Equiv.Perm (Fin (n + m)))
    (α : LRVpt.Formula (Fin ((1 + p) + (n + m)) ⊕ Fin 0)) :
    ∃ β : LRVpt.Formula (Fin ((1 + p) + n) ⊕ Fin 0), β.IsQF ∧
      ∀ b : Fin p → VF M,
        prPermDomain σ
            {x : Fin (n + m) → VF M | Holds ϖ α (vfAssign (Fin.append (Fin.append ![⟨θ, hθ⟩] b) x))} =
          {a : Fin n → VF M | Holds ϖ β (vfAssign (Fin.append (Fin.append ![⟨θ, hθ⟩] b) a))} := by
  obtain ⟨β, hβq, hβ⟩ := exists_qf_family_prPermDomain hc ϖ σ α
  exact ⟨β, hβq, fun b => hβ (Fin.append ![⟨θ, hθ⟩] b)⟩

include hc in
/-- For a definable family `A_b = {x | α(ϑ, b, x)} ⊆ VF^{n + m}` over `𝕊_{E,ϖ}⟨b⟩`, the projected family
`pintDomain A_b ⊆ VF^n` is defined by a quantifier-free formula `β(ϑ, b, a)`. -/
theorem exists_qf_family_pintDomain_E {p n m : ℕ}
    (α : LRVpt.Formula (Fin ((1 + p) + (n + m)) ⊕ Fin 0)) :
    ∃ β : LRVpt.Formula (Fin ((1 + p) + n) ⊕ Fin 0), β.IsQF ∧
      ∀ b : Fin p → VF M,
        pintDomain
            {x : Fin (n + m) → VF M | Holds ϖ α (vfAssign (Fin.append (Fin.append ![⟨θ, hθ⟩] b) x))} =
          {a : Fin n → VF M | Holds ϖ β (vfAssign (Fin.append (Fin.append ![⟨θ, hθ⟩] b) a))} :=
  exists_qf_family_prPermDomain_E hc ϖ θ hθ (Equiv.refl _) α

include hc in
/-- For a definable family `A_b = {x | α(ϑ, b, x)} ⊆ VF^N` over `𝕊_{E,ϖ}⟨b⟩` and `E ⊆ [N]`, the projected family
`prEDomain E A_b ⊆ VF^{|E|}` is defined by a quantifier-free formula `β(ϑ, b, a)`. -/
theorem exists_qf_family_prEDomain_E {p N : ℕ} (E : Finset (Fin N))
    (α : LRVpt.Formula (Fin ((1 + p) + N) ⊕ Fin 0)) :
    ∃ β : LRVpt.Formula (Fin ((1 + p) + E.card) ⊕ Fin 0), β.IsQF ∧
      ∀ b : Fin p → VF M,
        prEDomain E
            {x : Fin N → VF M | Holds ϖ α (vfAssign (Fin.append (Fin.append ![⟨θ, hθ⟩] b) x))} =
          {a : Fin E.card → VF M | Holds ϖ β (vfAssign (Fin.append (Fin.append ![⟨θ, hθ⟩] b) a))} := by
  obtain ⟨β, hβq, hβ⟩ := exists_qf_family_prEDomain hc ϖ E α
  exact ⟨β, hβq, fun b => hβ (Fin.append ![⟨θ, hθ⟩] b)⟩

end QFCodesE

/-! ### Remark 6.1 (1), Corollary 3.4 (2) over `𝕊_{E,ϖ}`: `pr_E(f)` over the fibres `A_a(T)` -/

section DomainE

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (D : PrimitivePolynomial) (ϖ θ : M)
  (hU : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ D.P θ)
  (S : PaperBase M) (hS : S.base = rootBase hc ϖ θ)

include hU hS in
/-- Any representative `R` of a function `f ∈ fn(A, KRC)` over `𝕊_{E,ϖ}` vanishes locally outside `A(T)` for `p_T`
large, with a single bound `N` independent of the roots `ϑ_T` and the point `a`. -/
theorem repLocalE_eq_zero_off_domain {n : ℕ}
    (α : LRVpt.Formula (Fin (1 + n) ⊕ Fin 0)) (hα : α.IsQF)
    (A : Set (Fin n → VF M))
    (hA : A = {a | Holds ϖ α (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] a))})
    (R : Bounded.Rep (M := M) (S.base : Set M) n)
    (hf : (Quotient.mk _ R : (fourierSetting hc S).Fun n) ∈ funOnSubring hc S A) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ a : Fin n → T.toPointedLocalField.carrier,
        ¬ T.toPointedLocalField.HoldsAt α (Fin.append ![T.theta] a) Fin.elim0 →
        repLocalE hc ϖ θ hθ.iVF S hS R T a = 0 := by
  have hgerm := repLocalE_germ_eq hc D ϖ θ hU hθ S hS α.not hα.not R Bounded.Rep.zero (by
    intro a ha
    have ha' : a ∉ A := by
      rw [hA]
      exact (Formula.realize_not (M := Pointed M ϖ)).mp ha
    have hval := Setting.Fun.InsideOn.value_eq_zero hf a ha'
    exact hval.trans (by simp [Bounded.Rep.value, Bounded.Rep.zero]))
  obtain ⟨N, hN⟩ := (eventually_largePAE_iff _).mp (Filter.Germ.coe_eq.mp hgerm)
  refine ⟨N, fun T hT a ha => ?_⟩
  have ha' : T.toPointedLocalField.HoldsAt α.not (Fin.append ![T.theta] a) Fin.elim0 :=
    (Formula.realize_not (M := Pointed T.toPointedLocalField.K T.toPointedLocalField.pt)).mpr ha
  simpa only [repLocalE_zero] using hN ⟨⟨T, a⟩, ha'⟩ hT

include hU hS in
/-- **Remark 6.1 (1), Corollary 3.4 (2) over `𝕊_{E,ϖ}`: `pr_E(f)` on a definable domain `A`, for the last `m`
coordinates.**
Assume:
(i) `A ⊆ VF^{n + m}` is defined over `𝕊_{E,ϖ}` by the quantifier-free formula `α` (with the root `ϑ` as its first
    `VF` variable);
(ii) `f ∈ fn(A, KRC)` (`funOnSubring hc S A`), with representative `R`;
(iii) `R'` is any representative of `Setting.Fun.pint _ f` (for instance, one over `pintDomain A`).

Then:
1. `pr_E(f) ∈ fn(pr_E(A), KRC)` (with `pr_E(A) = pintDomain A`, the projection to the first `n` coordinates);
2. there is a single `N : ℕ` (independent of the choice of roots `ϑ_T` and of `a`) such that for every
   `T : RootedLocalField D.P` with `p_T > N` and every `a ∈ T^n`,
   ```
   (pr_E f)_T(a) = ∫_{A_a(T)} f_T(a, y) dy,
   ```
   where the fibre of `A(T)` over `a` is
   ```
   A_a(T) = {y ∈ T^m | T ⊨ α(ϑ_T, a, y)}.
   ``` -/
theorem corollary_3_4_2_pint_domain_E {n m : ℕ}
    (α : LRVpt.Formula (Fin (1 + (n + m)) ⊕ Fin 0)) (hα : α.IsQF)
    (A : Set (Fin (n + m) → VF M))
    (hA : A = {x | Holds ϖ α (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] x))})
    (f : funOnSubring hc S A)
    (R : Bounded.Rep (M := M) (S.base : Set M) (n + m))
    (hR : (Quotient.mk _ R : (fourierSetting hc S).Fun (n + m)) = f.val)
    (R' : Bounded.Rep (M := M) (S.base : Set M) n)
    (hR' : (Quotient.mk _ R' : (fourierSetting hc S).Fun n) =
      Setting.Fun.pint (fourierSetting hc S) f.val) :
    Setting.Fun.pint (fourierSetting hc S) f.val ∈ funOnSubring hc S (pintDomain A) ∧
      ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
        ∀ a : Fin n → T.toPointedLocalField.carrier,
          repLocalE hc ϖ θ hθ.iVF S hS R' T a =
            ∫ y in {y : Fin m → T.toPointedLocalField.carrier |
                T.toPointedLocalField.HoldsAt α (Fin.append ![T.theta] (Fin.append a y)) Fin.elim0},
              repLocalE hc ϖ θ hθ.iVF S hS R T (Fin.append a y)
                ∂(dxMeasure T.toPointedLocalField.carrier m) := by
  refine ⟨pint_mem_funOnSubring hc S f.property, ?_⟩
  have hmk : (Quotient.mk _ R' : (fourierSetting hc S).Fun n) = Quotient.mk _ (Bounded.Rep.pint R) := by
    rw [hR', ← hR]; rfl
  obtain ⟨N₁, hN₁⟩ := repLocalE_eq_of_mk_eq hc D ϖ θ hU hθ S hS R' (Bounded.Rep.pint R) hmk
  obtain ⟨N₂, hN₂⟩ := corollary_3_4_2_pint_E hc D ϖ θ hU hθ S hS R
  obtain ⟨N₃, hN₃⟩ :=
    repLocalE_eq_zero_off_domain hc D ϖ θ hU hθ S hS α hα A hA R (hR.symm ▸ f.property)
  refine ⟨max N₁ (max N₂ N₃), fun T hT a => ?_⟩
  obtain ⟨hT₁, hT'⟩ := max_lt_iff.mp hT
  obtain ⟨hT₂, hT₃⟩ := max_lt_iff.mp hT'
  have hfull := setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    (t := Set.univ) (f := fun y => repLocalE hc ϖ θ hθ.iVF S hS R T (Fin.append a y))
    (μ := dxMeasure T.toPointedLocalField.carrier m) MeasurableSet.univ.nullMeasurableSet
    (Set.subset_univ {y : Fin m → T.toPointedLocalField.carrier |
      T.toPointedLocalField.HoldsAt α (Fin.append ![T.theta] (Fin.append a y)) Fin.elim0})
    (Filter.Eventually.of_forall fun y hy => hN₃ T hT₃ (Fin.append a y) hy.2)
  rw [Measure.restrict_univ] at hfull
  rw [hN₁ T hT₁ a, hN₂ T hT₂ a, ← hfull]

include hU hS in
/-- **Remark 6.1 (1), Corollary 3.4 (2) over `𝕊_{E,ϖ}`, germ form in `ℝ^{𝔓_{pr_E(A), E}}/𝔉_E` for the first `n`
coordinates.**
Assume:
(i) `α`, `A`, `f ∈ fn(A, KRC)`, and a representative `R` of `f` are as in `corollary_3_4_2_pint_domain_E`;
(ii) `β` is a quantifier-free code of `pintDomain A` over `𝕊_{E,ϖ}` (which exists by `exists_qf_pintDomain_E`);
(iii) `Φ : fn(pintDomain A, KRC) → ℝ^{𝔓_{pr_E(A), E}}/𝔉_E` is the specialization homomorphism of `corollary_3_4_1_E`.

Then `Φ(pr_E(f))` is the germ of
```
(T, a) ↦ ∫_{A_a(T)} f_T(a, y) dy
```
on `𝔓_{pr_E(A), E}`. -/
theorem corollary_3_4_2_pint_domain_germ_E {n m : ℕ}
    (α : LRVpt.Formula (Fin (1 + (n + m)) ⊕ Fin 0)) (hα : α.IsQF)
    (A : Set (Fin (n + m) → VF M))
    (hA : A = {x | Holds ϖ α (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] x))})
    (β : LRVpt.Formula (Fin (1 + n) ⊕ Fin 0))
    (Φ : funOnSubring hc S (pintDomain A) →ₙ+* Filter.Germ (largePAE D.P β) ℝ)
    (hΦ : ∀ (g : funOnSubring hc S (pintDomain A)) (R' : Bounded.Rep (M := M) (S.base : Set M) n),
      R'.Inside (pintDomain A) → Quotient.mk _ R' = (g : (fourierSetting hc S).Fun n) →
        Φ g = ↑(fun x : PtsAE D.P β => repLocalE hc ϖ θ hθ.iVF S hS R' x.1.1 x.1.2))
    (f : funOnSubring hc S A)
    (R : Bounded.Rep (M := M) (S.base : Set M) (n + m))
    (hR : (Quotient.mk _ R : (fourierSetting hc S).Fun (n + m)) = f.val) :
    Φ ⟨Setting.Fun.pint (fourierSetting hc S) f.val, pint_mem_funOnSubring hc S f.property⟩ =
      ↑(fun x : PtsAE D.P β =>
        ∫ y in {y : Fin m → x.1.1.toPointedLocalField.carrier |
            x.1.1.toPointedLocalField.HoldsAt α
              (Fin.append ![x.1.1.theta] (Fin.append x.1.2 y)) Fin.elim0},
          repLocalE hc ϖ θ hθ.iVF S hS R x.1.1 (Fin.append x.1.2 y)
            ∂(dxMeasure x.1.1.toPointedLocalField.carrier m)) := by
  let g : funOnSubring hc S (pintDomain A) :=
    ⟨Setting.Fun.pint (fourierSetting hc S) f.val, pint_mem_funOnSubring hc S f.property⟩
  obtain ⟨R', hR'in, hR'eq⟩ := g.property
  rw [hΦ g R' hR'in hR'eq]
  obtain ⟨_, N, hN⟩ :=
    corollary_3_4_2_pint_domain_E hc D ϖ θ hU hθ S hS α hα A hA f R hR R' hR'eq
  exact Filter.Germ.coe_eq.mpr ((eventually_largePAE_iff _).mpr ⟨N, fun x hx => hN x.1.1 hx x.1.2⟩)

include hU hS in
/-- **Remark 6.1 (1), Corollary 3.4 (2) over `𝕊_{E,ϖ}`: `pr_E(f)` on a definable domain `A`, for any set of
coordinates via a permutation.**
Assume:
(i) `σ` is a permutation of `Fin (n + m)`, selecting `E = σ({0, …, n - 1})`;
(ii) `A ⊆ VF^{n + m}` is defined over `𝕊_{E,ϖ}` by the quantifier-free formula `α` (with the root `ϑ` as its first
     `VF` variable);
(iii) `f ∈ fn(A, KRC)` (`funOnSubring hc S A`), with representative `R`;
(iv) `R'` is any representative of `Setting.Fun.prPerm _ σ f`.

Then:
1. `pr_E(f) ∈ fn(pr_E(A), KRC)` (with `pr_E(A) = prPermDomain σ A`, the projection onto `σ(0), …, σ(n - 1)`);
2. there is a single `N : ℕ` (independent of the choice of roots `ϑ_T` and of `a`) such that for every
   `T : RootedLocalField D.P` with `p_T > N` and every `a ∈ T^n`,
   ```
   (pr_E f)_T(a) = ∫_{A_a(T)} f_T((a, y) ∘ σ⁻¹) dy,
   ```
   where the fibre of `A(T)` over `a` is
   ```
   A_a(T) = {y ∈ T^m | T ⊨ α(ϑ_T, (a, y) ∘ σ⁻¹)}.
   ``` -/
theorem corollary_3_4_2_prPerm_domain_E {n m : ℕ} (σ : Equiv.Perm (Fin (n + m)))
    (α : LRVpt.Formula (Fin (1 + (n + m)) ⊕ Fin 0)) (hα : α.IsQF)
    (A : Set (Fin (n + m) → VF M))
    (hA : A = {x | Holds ϖ α (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] x))})
    (f : funOnSubring hc S A)
    (R : Bounded.Rep (M := M) (S.base : Set M) (n + m))
    (hR : (Quotient.mk _ R : (fourierSetting hc S).Fun (n + m)) = f.val)
    (R' : Bounded.Rep (M := M) (S.base : Set M) n)
    (hR' : (Quotient.mk _ R' : (fourierSetting hc S).Fun n) =
      Setting.Fun.prPerm (fourierSetting hc S) σ f.val) :
    Setting.Fun.prPerm (fourierSetting hc S) σ f.val ∈ funOnSubring hc S (prPermDomain σ A) ∧
      ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
        ∀ a : Fin n → T.toPointedLocalField.carrier,
          repLocalE hc ϖ θ hθ.iVF S hS R' T a =
            ∫ y in {y : Fin m → T.toPointedLocalField.carrier |
                T.toPointedLocalField.HoldsAt α
                  (Fin.append ![T.theta] ((Fin.append a y) ∘ σ.symm)) Fin.elim0},
              repLocalE hc ϖ θ hθ.iVF S hS R T ((Fin.append a y) ∘ σ.symm)
                ∂(dxMeasure T.toPointedLocalField.carrier m) := by
  refine ⟨prPerm_mem_funOnSubring hc S σ f.property, ?_⟩
  obtain ⟨N₁, hN₁⟩ := corollary_3_4_2_prPerm_E hc D ϖ θ hU hθ S hS σ R R' (by rw [hR', hR])
  obtain ⟨N₂, hN₂⟩ :=
    repLocalE_eq_zero_off_domain hc D ϖ θ hU hθ S hS α hα A hA R (hR.symm ▸ f.property)
  refine ⟨max N₁ N₂, fun T hT a => ?_⟩
  obtain ⟨hT₁, hT₂⟩ := max_lt_iff.mp hT
  have hfull := setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    (t := Set.univ) (f := fun y => repLocalE hc ϖ θ hθ.iVF S hS R T ((Fin.append a y) ∘ σ.symm))
    (μ := dxMeasure T.toPointedLocalField.carrier m) MeasurableSet.univ.nullMeasurableSet
    (Set.subset_univ {y : Fin m → T.toPointedLocalField.carrier |
      T.toPointedLocalField.HoldsAt α
        (Fin.append ![T.theta] ((Fin.append a y) ∘ σ.symm)) Fin.elim0})
    (Filter.Eventually.of_forall fun y hy => hN₂ T hT₂ ((Fin.append a y) ∘ σ.symm) hy.2)
  rw [Measure.restrict_univ] at hfull
  rw [hN₁ T hT₁ a, ← hfull]

include hU hS in
/-- **Remark 6.1 (1), Corollary 3.4 (2) over `𝕊_{E,ϖ}`, germ form in `ℝ^{𝔓_{pr_E(A), E}}/𝔉_E` (via `prPerm`).**
Assume:
(i) `σ`, `α`, `A`, `f ∈ fn(A, KRC)`, and a representative `R` of `f` are as in `corollary_3_4_2_prPerm_domain_E`;
(ii) `β` is a quantifier-free code of `prPermDomain σ A` over `𝕊_{E,ϖ}` (which exists by `exists_qf_prPermDomain_E`);
(iii) `Φ : fn(prPermDomain σ A, KRC) → ℝ^{𝔓_{pr_E(A), E}}/𝔉_E` is the specialization homomorphism of
      `corollary_3_4_1_E`.

Then `Φ(pr_E(f))` is the germ of
```
(T, a) ↦ ∫_{A_a(T)} f_T((a, y) ∘ σ⁻¹) dy
```
on `𝔓_{pr_E(A), E}`. -/
theorem corollary_3_4_2_prPerm_domain_germ_E {n m : ℕ} (σ : Equiv.Perm (Fin (n + m)))
    (α : LRVpt.Formula (Fin (1 + (n + m)) ⊕ Fin 0)) (hα : α.IsQF)
    (A : Set (Fin (n + m) → VF M))
    (hA : A = {x | Holds ϖ α (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] x))})
    (β : LRVpt.Formula (Fin (1 + n) ⊕ Fin 0))
    (Φ : funOnSubring hc S (prPermDomain σ A) →ₙ+* Filter.Germ (largePAE D.P β) ℝ)
    (hΦ : ∀ (g : funOnSubring hc S (prPermDomain σ A)) (R' : Bounded.Rep (M := M) (S.base : Set M) n),
      R'.Inside (prPermDomain σ A) → Quotient.mk _ R' = (g : (fourierSetting hc S).Fun n) →
        Φ g = ↑(fun x : PtsAE D.P β => repLocalE hc ϖ θ hθ.iVF S hS R' x.1.1 x.1.2))
    (f : funOnSubring hc S A)
    (R : Bounded.Rep (M := M) (S.base : Set M) (n + m))
    (hR : (Quotient.mk _ R : (fourierSetting hc S).Fun (n + m)) = f.val) :
    Φ ⟨Setting.Fun.prPerm (fourierSetting hc S) σ f.val, prPerm_mem_funOnSubring hc S σ f.property⟩ =
      ↑(fun x : PtsAE D.P β =>
        ∫ y in {y : Fin m → x.1.1.toPointedLocalField.carrier |
            x.1.1.toPointedLocalField.HoldsAt α
              (Fin.append ![x.1.1.theta] ((Fin.append x.1.2 y) ∘ σ.symm)) Fin.elim0},
          repLocalE hc ϖ θ hθ.iVF S hS R x.1.1 ((Fin.append x.1.2 y) ∘ σ.symm)
            ∂(dxMeasure x.1.1.toPointedLocalField.carrier m)) := by
  let g : funOnSubring hc S (prPermDomain σ A) :=
    ⟨Setting.Fun.prPerm (fourierSetting hc S) σ f.val, prPerm_mem_funOnSubring hc S σ f.property⟩
  obtain ⟨R', hR'in, hR'eq⟩ := g.property
  rw [hΦ g R' hR'in hR'eq]
  obtain ⟨_, N, hN⟩ :=
    corollary_3_4_2_prPerm_domain_E hc D ϖ θ hU hθ S hS σ α hα A hA f R hR R' hR'eq
  exact Filter.Germ.coe_eq.mpr ((eventually_largePAE_iff _).mpr ⟨N, fun x hx => hN x.1.1 hx x.1.2⟩)

include hU hS in
private theorem corollary_3_4_2_prPerm_castDim_domain_E {N n m : ℕ} (h : N = n + m)
    (σ : Equiv.Perm (Fin (n + m)))
    (α : LRVpt.Formula (Fin (1 + N) ⊕ Fin 0)) (hα : α.IsQF)
    (A : Set (Fin N → VF M))
    (hA : A = {x | Holds ϖ α (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] x))})
    (f : funOnSubring hc S A)
    (R : Bounded.Rep (M := M) (S.base : Set M) N)
    (hR : (Quotient.mk _ R : (fourierSetting hc S).Fun N) = f.val)
    (R' : Bounded.Rep (M := M) (S.base : Set M) n)
    (hR' : (Quotient.mk _ R' : (fourierSetting hc S).Fun n) =
      Setting.Fun.prPerm (fourierSetting hc S) σ (Setting.Fun.castDim (fourierSetting hc S) h f.val)) :
    ∃ N₀ : ℕ, ∀ T : RootedLocalField D.P, N₀ < T.toPointedLocalField.p →
      ∀ a : Fin n → T.toPointedLocalField.carrier,
        repLocalE hc ϖ θ hθ.iVF S hS R' T a =
          ∫ y in {y : Fin m → T.toPointedLocalField.carrier |
              T.toPointedLocalField.HoldsAt α
                (Fin.append ![T.theta] (((Fin.append a y) ∘ σ.symm) ∘ finCongr h)) Fin.elim0},
            repLocalE hc ϖ θ hθ.iVF S hS R T (((Fin.append a y) ∘ σ.symm) ∘ finCongr h)
              ∂(dxMeasure T.toPointedLocalField.carrier m) := by
  subst h
  exact (corollary_3_4_2_prPerm_domain_E hc D ϖ θ hU hθ S hS σ α hα A hA f R hR R' hR').2

include hU hS in
/-- **Remark 6.1 (1), Corollary 3.4 (2) over `𝕊_{E,ϖ}`: `pr_E(f)` on a definable domain `A`, for any `E ⊆ [N]`.**
Assume:
(i) `E : Finset (Fin N)` is a subset of coordinates;
(ii) `A ⊆ VF^N` is defined over `𝕊_{E,ϖ}` by the quantifier-free formula `α` (with the root `ϑ` as its first `VF`
     variable);
(iii) `f ∈ fn(A, KRC)` (`funOnSubring hc S A`), with representative `R`;
(iv) `R'` is any representative of `Setting.Fun.prE _ E f`.

Then:
1. `pr_E(f) ∈ fn(pr_E(A), KRC)` (with `pr_E(A) = prEDomain E A`, the projection of `A` onto `E`);
2. there is a single `N₀ : ℕ` (independent of the choice of roots `ϑ_T` and of `a`) such that for every
   `T : RootedLocalField D.P` with `p_T > N₀` and every `a ∈ T^{|E|}`,
   ```
   (pr_E f)_T(a) = ∫_{A_a(T)} f_T(prECombine E a y) dy,
   ```
   where the fibre of `A(T)` over `a` is
   ```
   A_a(T) = {y ∈ T^{N - |E|} | T ⊨ α(ϑ_T, prECombine E a y)}.
   ``` -/
theorem corollary_3_4_2_prE_domain_E {N : ℕ} (E : Finset (Fin N))
    (α : LRVpt.Formula (Fin (1 + N) ⊕ Fin 0)) (hα : α.IsQF)
    (A : Set (Fin N → VF M))
    (hA : A = {x | Holds ϖ α (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] x))})
    (f : funOnSubring hc S A)
    (R : Bounded.Rep (M := M) (S.base : Set M) N)
    (hR : (Quotient.mk _ R : (fourierSetting hc S).Fun N) = f.val)
    (R' : Bounded.Rep (M := M) (S.base : Set M) E.card)
    (hR' : (Quotient.mk _ R' : (fourierSetting hc S).Fun E.card) =
      Setting.Fun.prE (fourierSetting hc S) E f.val) :
    Setting.Fun.prE (fourierSetting hc S) E f.val ∈ funOnSubring hc S (prEDomain E A) ∧
      ∃ N₀ : ℕ, ∀ T : RootedLocalField D.P, N₀ < T.toPointedLocalField.p →
        ∀ a : Fin E.card → T.toPointedLocalField.carrier,
          repLocalE hc ϖ θ hθ.iVF S hS R' T a =
            ∫ y in {y : Fin (N - E.card) → T.toPointedLocalField.carrier |
                T.toPointedLocalField.HoldsAt α
                  (Fin.append ![T.theta] (prECombine E a y)) Fin.elim0},
              repLocalE hc ϖ θ hθ.iVF S hS R T (prECombine E a y)
                ∂(dxMeasure T.toPointedLocalField.carrier (N - E.card)) :=
  ⟨prE_mem_funOnSubring hc S E f.property,
    corollary_3_4_2_prPerm_castDim_domain_E hc D ϖ θ hU hθ S hS (Setting.dimSplit E) (prEPerm E)
      α hα A hA f R hR R' hR'⟩

include hU hS in
/-- **Remark 6.1 (1), Corollary 3.4 (2) over `𝕊_{E,ϖ}`, germ form in `ℝ^{𝔓_{pr_E(A), E}}/𝔉_E` for `E ⊆ [N]`.**
Assume:
(i) `E : Finset (Fin N)`, `α`, `A`, `f ∈ fn(A, KRC)`, and a representative `R` of `f` are as in
    `corollary_3_4_2_prE_domain_E`;
(ii) `β` is a quantifier-free code of `prEDomain E A` over `𝕊_{E,ϖ}` (which exists by `exists_qf_prEDomain_E`);
(iii) `Φ : fn(prEDomain E A, KRC) → ℝ^{𝔓_{pr_E(A), E}}/𝔉_E` is the specialization homomorphism of `corollary_3_4_1_E`.

Then `Φ(pr_E(f))` is the germ of
```
(T, a) ↦ ∫_{A_a(T)} f_T(prECombine E a y) dy
```
on `𝔓_{pr_E(A), E}`. -/
theorem corollary_3_4_2_prE_domain_germ_E {N : ℕ} (E : Finset (Fin N))
    (α : LRVpt.Formula (Fin (1 + N) ⊕ Fin 0)) (hα : α.IsQF)
    (A : Set (Fin N → VF M))
    (hA : A = {x | Holds ϖ α (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] x))})
    (β : LRVpt.Formula (Fin (1 + E.card) ⊕ Fin 0))
    (Φ : funOnSubring hc S (prEDomain E A) →ₙ+* Filter.Germ (largePAE D.P β) ℝ)
    (hΦ : ∀ (g : funOnSubring hc S (prEDomain E A)) (R' : Bounded.Rep (M := M) (S.base : Set M) E.card),
      R'.Inside (prEDomain E A) → Quotient.mk _ R' = (g : (fourierSetting hc S).Fun E.card) →
        Φ g = ↑(fun x : PtsAE D.P β => repLocalE hc ϖ θ hθ.iVF S hS R' x.1.1 x.1.2))
    (f : funOnSubring hc S A)
    (R : Bounded.Rep (M := M) (S.base : Set M) N)
    (hR : (Quotient.mk _ R : (fourierSetting hc S).Fun N) = f.val) :
    Φ ⟨Setting.Fun.prE (fourierSetting hc S) E f.val, prE_mem_funOnSubring hc S E f.property⟩ =
      ↑(fun x : PtsAE D.P β =>
        ∫ y in {y : Fin (N - E.card) → x.1.1.toPointedLocalField.carrier |
            x.1.1.toPointedLocalField.HoldsAt α
              (Fin.append ![x.1.1.theta] (prECombine E x.1.2 y)) Fin.elim0},
          repLocalE hc ϖ θ hθ.iVF S hS R x.1.1 (prECombine E x.1.2 y)
            ∂(dxMeasure x.1.1.toPointedLocalField.carrier (N - E.card))) := by
  let g : funOnSubring hc S (prEDomain E A) :=
    ⟨Setting.Fun.prE (fourierSetting hc S) E f.val, prE_mem_funOnSubring hc S E f.property⟩
  obtain ⟨R', hR'in, hR'eq⟩ := g.property
  rw [hΦ g R' hR'in hR'eq]
  obtain ⟨_, N₀, hN₀⟩ :=
    corollary_3_4_2_prE_domain_E hc D ϖ θ hU hθ S hS E α hα A hA f R hR R' hR'eq
  exact Filter.Germ.coe_eq.mpr ((eventually_largePAE_iff _).mpr ⟨N₀, fun x hx => hN₀ x.1.1 hx x.1.2⟩)

/-! ### Remark 6.1 (1), Corollary 3.4 (2) for definable families over `𝕊_{E,ϖ}⟨b⟩` -/

omit [CharZero (VF M)] in
include hS in
private theorem rootConjFun_pint {p n m : ℕ}
    (f : (b : Fin p → VF M) → (settingAtE hc S b).Fun (n + m))
    (c : Fin (1 + p) → VF M)
    (hcRoot : Holds ϖ (rootFormula D.P (Sum.inl 0)) (vfAssign c)) :
    rootConjFun hc D ϖ θ hU hθ S hS (fun b => Setting.Fun.pint (settingAtE hc S b) (f b)) c =
      Setting.Fun.pint (settingAt hc (pointedBaseOf hc ϖ hU S) c)
        (rootConjFun hc D ϖ θ hU hθ S hS f c) := by
  rw [rootConjFun_of_root hc D ϖ θ hU hθ S hS _ c hcRoot,
    rootConjFun_of_root hc D ϖ θ hU hθ S hS f c hcRoot]
  exact transportSettingFun_pint _ _ _

include hU hS in
/-- **Remark 6.1 (1), Corollary 3.4 (2) for families over `𝕊_{E,ϖ}⟨b⟩`: `pr_E(f_b)` on a definable family of domains
`A_b`, for the last `m` coordinates.**
Assume:
(i) `C = {b | γ(ϑ, b)} ⊆ VF^p` and `A_b = {x | α(ϑ, b, x)} ⊆ VF^{n + m}` are defined over `𝕊_{E,ϖ}` by
    quantifier-free formulas `γ`, `α` (with the root `ϑ` as the first `VF` variable);
(ii) for each `b ∈ C`, `f_b ∈ fn(A_b, KRC)` over `𝕊_{E,ϖ}⟨b⟩`;
(iii) `H` represents `f_b` and `G` represents `Setting.Fun.pint _ (f_b)` over `𝕊_{E,ϖ}⟨b⟩` for `b ∈ C` (for
      instance, `G = H.pint`).

Then:
1. for each `b ∈ C`, `pr_E(f_b) ∈ fn(pintDomain A_b, KRC)` over `𝕊_{E,ϖ}⟨b⟩`;
2. there is a single `N : ℕ` (independent of the roots `ϑ_T`, parameters `b ∈ C(T)`, and `a ∈ T^n`) such that for
   every `T : RootedLocalField D.P` with `p_T > N`, every `b ∈ C(T)`, and every `a ∈ T^n`,
   ```
   G.loc T (ϑ_T, b) a = ∫_{(A_b)_a(T)} H.loc T (ϑ_T, b) (a, y) dy,
   ```
   where the fibre of `A_b(T)` over `a` is
   ```
   (A_b)_a(T) = {y ∈ T^m | T ⊨ α(ϑ_T, b, a, y)}.
   ``` -/
theorem corollary_3_4_2_family_pint_domain_E {p n m : ℕ}
    (γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0)) (hγ : γ.IsQF)
    (α : LRVpt.Formula (Fin ((1 + p) + (n + m)) ⊕ Fin 0)) (hα : α.IsQF)
    (f : (b : Fin p → VF M) → (settingAtE hc S b).Fun (n + m))
    (hf : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      Setting.Fun.InsideOn (settingAtE hc S b)
        {x : Fin (n + m) → VF M |
          Holds ϖ α (vfAssign (Fin.append (Fin.append ![⟨θ, hθ.iVF⟩] b) x))} (f b))
    (H : KRCFamily (1 + p) (n + m)) (G : KRCFamily (1 + p) n)
    (hH : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      H.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (f b))
    (hG : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      G.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b)
        (Setting.Fun.pint (settingAtE hc S b) (f b))) :
    (∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      Setting.Fun.InsideOn (settingAtE hc S b)
        (pintDomain {x : Fin (n + m) → VF M |
          Holds ϖ α (vfAssign (Fin.append (Fin.append ![⟨θ, hθ.iVF⟩] b) x))})
        (Setting.Fun.pint (settingAtE hc S b) (f b))) ∧
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ b : Fin p → T.toPointedLocalField.carrier,
        T.toPointedLocalField.HoldsAt γ (Fin.append ![T.theta] b) Fin.elim0 →
        ∀ a : Fin n → T.toPointedLocalField.carrier,
          G.loc T.toPointedLocalField (Fin.append ![T.theta] b) a =
            ∫ y in {y : Fin m → T.toPointedLocalField.carrier |
                T.toPointedLocalField.HoldsAt α
                  (Fin.append (Fin.append ![T.theta] b) (Fin.append a y)) Fin.elim0},
              H.loc T.toPointedLocalField (Fin.append ![T.theta] b) (Fin.append a y)
                ∂(dxMeasure T.toPointedLocalField.carrier m) := by
  refine ⟨fun b hb => (hf b hb).pint, ?_⟩
  let S₀ := pointedBaseOf hc ϖ hU S
  obtain ⟨_, N, hN⟩ := Section3.corollary_3_4_2_family_pint_domain hc ϖ hU S₀
    (pointedBaseOf_base hc ϖ hU S) (rootGuard D.P γ) (rootGuard_isQF D.P hγ) α hα
    (rootConjFun hc D ϖ θ hU hθ S hS f)
    (fun c hcG => by
      obtain ⟨hcRoot, hcγ⟩ := (holds_rootGuard_iff ϖ D.P γ (vfAssign c)).mp hcG
      exact rootConjFun_insideOn hc D ϖ θ hU hθ S hS α f c hcRoot
        (hf _ ((rootConj_holds_iff D ϖ θ hU hθ S γ c hcRoot).mpr hcγ)))
    H G
    (fun c hcG => rootConjFun_representsAt hc D ϖ θ hU hθ S hS γ f H hH c hcG)
    (fun c hcG => by
      have hcRoot := ((holds_rootGuard_iff ϖ D.P γ (vfAssign c)).mp hcG).1
      rw [← rootConjFun_pint hc D ϖ θ hU hθ S hS f c hcRoot]
      exact rootConjFun_representsAt hc D ϖ θ hU hθ S hS γ
        (fun b => Setting.Fun.pint (settingAtE hc S b) (f b)) G hG c hcG)
  exact ⟨N, fun T hT b hb a => hN T.toPointedLocalField hT (Fin.append ![T.theta] b)
    ((holdsAt_rootGuard_rooted_iff T γ b).mpr hb) a⟩

include hU hS in
/-- **Remark 6.1 (1), Corollary 3.4 (2) for families over `𝕊_{E,ϖ}⟨b⟩`: `pr_E(f_b)` on `A_b` for the last `m`
coordinates, using `H.pint`.**
Special case of `corollary_3_4_2_family_pint_domain_E` taking `G = H.pint`, requiring no separate family of
representatives for the partial integral. -/
theorem corollary_3_4_2_family_pint_domain_self_E {p n m : ℕ}
    (γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0)) (hγ : γ.IsQF)
    (α : LRVpt.Formula (Fin ((1 + p) + (n + m)) ⊕ Fin 0)) (hα : α.IsQF)
    (f : (b : Fin p → VF M) → (settingAtE hc S b).Fun (n + m))
    (hf : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      Setting.Fun.InsideOn (settingAtE hc S b)
        {x : Fin (n + m) → VF M |
          Holds ϖ α (vfAssign (Fin.append (Fin.append ![⟨θ, hθ.iVF⟩] b) x))} (f b))
    (H : KRCFamily (1 + p) (n + m))
    (hH : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      H.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (f b)) :
    (∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      Setting.Fun.InsideOn (settingAtE hc S b)
        (pintDomain {x : Fin (n + m) → VF M |
          Holds ϖ α (vfAssign (Fin.append (Fin.append ![⟨θ, hθ.iVF⟩] b) x))})
        (Setting.Fun.pint (settingAtE hc S b) (f b))) ∧
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ b : Fin p → T.toPointedLocalField.carrier,
        T.toPointedLocalField.HoldsAt γ (Fin.append ![T.theta] b) Fin.elim0 →
        ∀ a : Fin n → T.toPointedLocalField.carrier,
          H.pint.loc T.toPointedLocalField (Fin.append ![T.theta] b) a =
            ∫ y in {y : Fin m → T.toPointedLocalField.carrier |
                T.toPointedLocalField.HoldsAt α
                  (Fin.append (Fin.append ![T.theta] b) (Fin.append a y)) Fin.elim0},
              H.loc T.toPointedLocalField (Fin.append ![T.theta] b) (Fin.append a y)
                ∂(dxMeasure T.toPointedLocalField.carrier m) := by
  refine ⟨fun b hb => (hf b hb).pint, ?_⟩
  let S₀ := pointedBaseOf hc ϖ hU S
  obtain ⟨_, N, hN⟩ := Section3.corollary_3_4_2_family_pint_domain_self hc ϖ hU S₀
    (pointedBaseOf_base hc ϖ hU S) (rootGuard D.P γ) (rootGuard_isQF D.P hγ) α hα
    (rootConjFun hc D ϖ θ hU hθ S hS f)
    (fun c hcG => by
      obtain ⟨hcRoot, hcγ⟩ := (holds_rootGuard_iff ϖ D.P γ (vfAssign c)).mp hcG
      exact rootConjFun_insideOn hc D ϖ θ hU hθ S hS α f c hcRoot
        (hf _ ((rootConj_holds_iff D ϖ θ hU hθ S γ c hcRoot).mpr hcγ)))
    H
    (fun c hcG => rootConjFun_representsAt hc D ϖ θ hU hθ S hS γ f H hH c hcG)
  exact ⟨N, fun T hT b hb a => hN T.toPointedLocalField hT (Fin.append ![T.theta] b)
    ((holdsAt_rootGuard_rooted_iff T γ b).mpr hb) a⟩

include hU hS in
/-- **Remark 6.1 (1), Corollary 3.4 (2) for families over `𝕊_{E,ϖ}⟨b⟩`: `pr_E(f_b)` on a definable family of domains
`A_b`, via a permutation.**
Assume:
(i) `C = {b | γ(ϑ, b)} ⊆ VF^p` and `A_b = {x | α(ϑ, b, x)} ⊆ VF^{n + m}` are defined over `𝕊_{E,ϖ}` by
    quantifier-free formulas `γ`, `α` (with the root `ϑ` as the first `VF` variable);
(ii) `σ` is a permutation of `Fin (n + m)`, selecting `E = σ({0, …, n - 1})`;
(iii) for each `b ∈ C`, `f_b ∈ fn(A_b, KRC)` over `𝕊_{E,ϖ}⟨b⟩`;
(iv) `H` represents `f_b` and `G` represents `Setting.Fun.prPerm _ σ (f_b)` over `𝕊_{E,ϖ}⟨b⟩` for `b ∈ C`.

Then:
1. for each `b ∈ C`, `pr_E(f_b) ∈ fn(prPermDomain σ A_b, KRC)` over `𝕊_{E,ϖ}⟨b⟩`;
2. there is a single `N : ℕ` (independent of the roots `ϑ_T`, parameters `b ∈ C(T)`, and `a ∈ T^n`) such that for
   every `T : RootedLocalField D.P` with `p_T > N`, every `b ∈ C(T)`, and every `a ∈ T^n`,
   ```
   G.loc T (ϑ_T, b) a = ∫_{(A_b)_a(T)} H.loc T (ϑ_T, b) ((a, y) ∘ σ⁻¹) dy,
   ```
   where the fibre of `A_b(T)` over `a` is
   ```
   (A_b)_a(T) = {y ∈ T^m | T ⊨ α(ϑ_T, b, (a, y) ∘ σ⁻¹)}.
   ``` -/
theorem corollary_3_4_2_family_prPerm_domain_E {p n m : ℕ}
    (γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0)) (hγ : γ.IsQF)
    (α : LRVpt.Formula (Fin ((1 + p) + (n + m)) ⊕ Fin 0)) (hα : α.IsQF)
    (σ : Equiv.Perm (Fin (n + m)))
    (f : (b : Fin p → VF M) → (settingAtE hc S b).Fun (n + m))
    (hf : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      Setting.Fun.InsideOn (settingAtE hc S b)
        {x : Fin (n + m) → VF M |
          Holds ϖ α (vfAssign (Fin.append (Fin.append ![⟨θ, hθ.iVF⟩] b) x))} (f b))
    (H : KRCFamily (1 + p) (n + m)) (G : KRCFamily (1 + p) n)
    (hH : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      H.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (f b))
    (hG : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      G.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b)
        (Setting.Fun.prPerm (settingAtE hc S b) σ (f b))) :
    (∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      Setting.Fun.InsideOn (settingAtE hc S b)
        (prPermDomain σ {x : Fin (n + m) → VF M |
          Holds ϖ α (vfAssign (Fin.append (Fin.append ![⟨θ, hθ.iVF⟩] b) x))})
        (Setting.Fun.prPerm (settingAtE hc S b) σ (f b))) ∧
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ b : Fin p → T.toPointedLocalField.carrier,
        T.toPointedLocalField.HoldsAt γ (Fin.append ![T.theta] b) Fin.elim0 →
        ∀ a : Fin n → T.toPointedLocalField.carrier,
          G.loc T.toPointedLocalField (Fin.append ![T.theta] b) a =
            ∫ y in {y : Fin m → T.toPointedLocalField.carrier |
                T.toPointedLocalField.HoldsAt α
                  (Fin.append (Fin.append ![T.theta] b) ((Fin.append a y) ∘ σ.symm)) Fin.elim0},
              H.loc T.toPointedLocalField (Fin.append ![T.theta] b) ((Fin.append a y) ∘ σ.symm)
                ∂(dxMeasure T.toPointedLocalField.carrier m) := by
  refine ⟨fun b hb => insideOn_prPerm σ (hf b hb), ?_⟩
  let S₀ := pointedBaseOf hc ϖ hU S
  obtain ⟨_, N, hN⟩ := Section3.corollary_3_4_2_family_prPerm_domain hc ϖ hU S₀
    (pointedBaseOf_base hc ϖ hU S) (rootGuard D.P γ) (rootGuard_isQF D.P hγ) α hα σ
    (rootConjFun hc D ϖ θ hU hθ S hS f)
    (fun c hcG => by
      obtain ⟨hcRoot, hcγ⟩ := (holds_rootGuard_iff ϖ D.P γ (vfAssign c)).mp hcG
      exact rootConjFun_insideOn hc D ϖ θ hU hθ S hS α f c hcRoot
        (hf _ ((rootConj_holds_iff D ϖ θ hU hθ S γ c hcRoot).mpr hcγ)))
    H G
    (fun c hcG => rootConjFun_representsAt hc D ϖ θ hU hθ S hS γ f H hH c hcG)
    (fun c hcG => by
      have hcRoot := ((holds_rootGuard_iff ϖ D.P γ (vfAssign c)).mp hcG).1
      rw [← rootConjFun_prPerm hc D ϖ θ hU hθ S hS σ f c hcRoot]
      exact rootConjFun_representsAt hc D ϖ θ hU hθ S hS γ
        (fun b => Setting.Fun.prPerm (settingAtE hc S b) σ (f b)) G hG c hcG)
  exact ⟨N, fun T hT b hb a => hN T.toPointedLocalField hT (Fin.append ![T.theta] b)
    ((holdsAt_rootGuard_rooted_iff T γ b).mpr hb) a⟩

include hU hS in
/-- **Remark 6.1 (1), Corollary 3.4 (2) for families over `𝕊_{E,ϖ}⟨b⟩`: `pr_E(f_b)` on `A_b` (via `prPerm`, closed
form).**
Assume:
(i) `C = {b | γ(ϑ, b)} ⊆ VF^p` and `A_b = {x | α(ϑ, b, x)} ⊆ VF^{n + m}` are defined over `𝕊_{E,ϖ}` by
    quantifier-free formulas `γ`, `α`;
(ii) `σ` is a permutation of `Fin (n + m)`, selecting `E = σ({0, …, n - 1})`;
(iii) for each `b ∈ C`, `f_b ∈ fn(A_b, KRC)` over `𝕊_{E,ϖ}⟨b⟩`, represented by the definable family `H`.

Then there is a definable family `G` representing `pr_E(f_b)` over `𝕊_{E,ϖ}⟨b⟩` for `b ∈ C` such that
`pr_E(f_b) ∈ fn(prPermDomain σ A_b, KRC)` and, for `p_T` large (with one bound independent of the roots `ϑ_T`,
parameters `b ∈ C(T)`, and `a ∈ T^n`),
```
G.loc T (ϑ_T, b) a = ∫_{(A_b)_a(T)} H.loc T (ϑ_T, b) ((a, y) ∘ σ⁻¹) dy.
``` -/
theorem corollary_3_4_2_family_prPerm_domain_closed_E {p n m : ℕ}
    (γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0)) (hγ : γ.IsQF)
    (α : LRVpt.Formula (Fin ((1 + p) + (n + m)) ⊕ Fin 0)) (hα : α.IsQF)
    (σ : Equiv.Perm (Fin (n + m)))
    (f : (b : Fin p → VF M) → (settingAtE hc S b).Fun (n + m))
    (hf : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      Setting.Fun.InsideOn (settingAtE hc S b)
        {x : Fin (n + m) → VF M |
          Holds ϖ α (vfAssign (Fin.append (Fin.append ![⟨θ, hθ.iVF⟩] b) x))} (f b))
    (H : KRCFamily (1 + p) (n + m))
    (hH : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      H.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (f b)) :
    ∃ G : KRCFamily (1 + p) n,
      (∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
        G.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b)
          (Setting.Fun.prPerm (settingAtE hc S b) σ (f b))) ∧
      (∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
        Setting.Fun.InsideOn (settingAtE hc S b)
          (prPermDomain σ {x : Fin (n + m) → VF M |
            Holds ϖ α (vfAssign (Fin.append (Fin.append ![⟨θ, hθ.iVF⟩] b) x))})
          (Setting.Fun.prPerm (settingAtE hc S b) σ (f b))) ∧
      ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
        ∀ b : Fin p → T.toPointedLocalField.carrier,
          T.toPointedLocalField.HoldsAt γ (Fin.append ![T.theta] b) Fin.elim0 →
          ∀ a : Fin n → T.toPointedLocalField.carrier,
            G.loc T.toPointedLocalField (Fin.append ![T.theta] b) a =
              ∫ y in {y : Fin m → T.toPointedLocalField.carrier |
                  T.toPointedLocalField.HoldsAt α
                    (Fin.append (Fin.append ![T.theta] b) ((Fin.append a y) ∘ σ.symm)) Fin.elim0},
                H.loc T.toPointedLocalField (Fin.append ![T.theta] b) ((Fin.append a y) ∘ σ.symm)
                  ∂(dxMeasure T.toPointedLocalField.carrier m) := by
  obtain ⟨G, hG⟩ := KRCFamily.exists_prPerm_E hc D ϖ θ hU hθ S hS γ σ f H hH
  obtain ⟨hin, hspec⟩ :=
    corollary_3_4_2_family_prPerm_domain_E hc D ϖ θ hU hθ S hS γ hγ α hα σ f hf H G hH hG
  exact ⟨G, hG, hin, hspec⟩

include hU hS in
private theorem exists_prPerm_castDim_E {p N n m : ℕ} (h : N = n + m)
    (γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0)) (σ : Equiv.Perm (Fin (n + m)))
    (f : (b : Fin p → VF M) → (settingAtE hc S b).Fun N) (H : KRCFamily (1 + p) N)
    (hH : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      H.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (f b)) :
    ∃ G : KRCFamily (1 + p) n, ∀ b : Fin p → VF M,
      Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      G.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b)
        (Setting.Fun.prPerm (settingAtE hc S b) σ (Setting.Fun.castDim (settingAtE hc S b) h (f b))) := by
  subst h
  exact KRCFamily.exists_prPerm_E hc D ϖ θ hU hθ S hS γ σ f H hH

include hU hS in
/-- **`pr_E` of a definable family over `𝕊_{E,ϖ}⟨b⟩` is a definable family**, for any coordinate subset
`E : Finset (Fin N)`. -/
theorem KRCFamily.exists_prE_E {p N : ℕ} (E : Finset (Fin N))
    (γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0))
    (f : (b : Fin p → VF M) → (settingAtE hc S b).Fun N) (H : KRCFamily (1 + p) N)
    (hH : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      H.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (f b)) :
    ∃ G : KRCFamily (1 + p) E.card, ∀ b : Fin p → VF M,
      Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      G.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b)
        (Setting.Fun.prE (settingAtE hc S b) E (f b)) :=
  exists_prPerm_castDim_E hc D ϖ θ hU hθ S hS (Setting.dimSplit E) γ (prEPerm E) f H hH

include hU hS in
private theorem corollary_3_4_2_family_prPerm_castDim_domain_E {p N n m : ℕ} (h : N = n + m)
    (γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0)) (hγ : γ.IsQF)
    (α : LRVpt.Formula (Fin ((1 + p) + N) ⊕ Fin 0)) (hα : α.IsQF)
    (σ : Equiv.Perm (Fin (n + m)))
    (f : (b : Fin p → VF M) → (settingAtE hc S b).Fun N)
    (hf : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      Setting.Fun.InsideOn (settingAtE hc S b)
        {x : Fin N → VF M |
          Holds ϖ α (vfAssign (Fin.append (Fin.append ![⟨θ, hθ.iVF⟩] b) x))} (f b))
    (H : KRCFamily (1 + p) N) (G : KRCFamily (1 + p) n)
    (hH : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      H.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (f b))
    (hG : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      G.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b)
        (Setting.Fun.prPerm (settingAtE hc S b) σ (Setting.Fun.castDim (settingAtE hc S b) h (f b)))) :
    ∃ N₀ : ℕ, ∀ T : RootedLocalField D.P, N₀ < T.toPointedLocalField.p →
      ∀ b : Fin p → T.toPointedLocalField.carrier,
        T.toPointedLocalField.HoldsAt γ (Fin.append ![T.theta] b) Fin.elim0 →
        ∀ a : Fin n → T.toPointedLocalField.carrier,
          G.loc T.toPointedLocalField (Fin.append ![T.theta] b) a =
            ∫ y in {y : Fin m → T.toPointedLocalField.carrier |
                T.toPointedLocalField.HoldsAt α
                  (Fin.append (Fin.append ![T.theta] b) (((Fin.append a y) ∘ σ.symm) ∘ finCongr h))
                  Fin.elim0},
              H.loc T.toPointedLocalField (Fin.append ![T.theta] b) (((Fin.append a y) ∘ σ.symm) ∘ finCongr h)
                ∂(dxMeasure T.toPointedLocalField.carrier m) := by
  subst h
  exact (corollary_3_4_2_family_prPerm_domain_E hc D ϖ θ hU hθ S hS γ hγ α hα σ f hf H G hH hG).2

include hU hS in
/-- **Remark 6.1 (1), Corollary 3.4 (2) for families over `𝕊_{E,ϖ}⟨b⟩`: `pr_E(f_b)` on `A_b`, for any `E ⊆ [N]`.**
Assume:
(i) `E : Finset (Fin N)` is a subset of coordinates;
(ii) `C = {b | γ(ϑ, b)} ⊆ VF^p` and `A_b = {x | α(ϑ, b, x)} ⊆ VF^N` are defined over `𝕊_{E,ϖ}` by quantifier-free
     formulas `γ`, `α` (with the root `ϑ` as the first `VF` variable);
(iii) for each `b ∈ C`, `f_b ∈ fn(A_b, KRC)` over `𝕊_{E,ϖ}⟨b⟩`;
(iv) `H` represents `f_b` and `G` represents `Setting.Fun.prE _ E (f_b)` over `𝕊_{E,ϖ}⟨b⟩` for `b ∈ C`.

Then:
1. for each `b ∈ C`, `pr_E(f_b) ∈ fn(prEDomain E A_b, KRC)` over `𝕊_{E,ϖ}⟨b⟩`;
2. there is a single `N₀ : ℕ` (independent of the roots `ϑ_T`, parameters `b ∈ C(T)`, and `a ∈ T^{|E|}`) such that
   for every `T : RootedLocalField D.P` with `p_T > N₀`, every `b ∈ C(T)`, and every `a ∈ T^{|E|}`,
   ```
   G.loc T (ϑ_T, b) a = ∫_{(A_b)_a(T)} H.loc T (ϑ_T, b) (prECombine E a y) dy,
   ```
   where the fibre of `A_b(T)` over `a` is
   ```
   (A_b)_a(T) = {y ∈ T^{N - |E|} | T ⊨ α(ϑ_T, b, prECombine E a y)}.
   ``` -/
theorem corollary_3_4_2_family_prE_domain_E {p N : ℕ} (E : Finset (Fin N))
    (γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0)) (hγ : γ.IsQF)
    (α : LRVpt.Formula (Fin ((1 + p) + N) ⊕ Fin 0)) (hα : α.IsQF)
    (f : (b : Fin p → VF M) → (settingAtE hc S b).Fun N)
    (hf : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      Setting.Fun.InsideOn (settingAtE hc S b)
        {x : Fin N → VF M |
          Holds ϖ α (vfAssign (Fin.append (Fin.append ![⟨θ, hθ.iVF⟩] b) x))} (f b))
    (H : KRCFamily (1 + p) N) (G : KRCFamily (1 + p) E.card)
    (hH : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      H.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (f b))
    (hG : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      G.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b)
        (Setting.Fun.prE (settingAtE hc S b) E (f b))) :
    (∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      Setting.Fun.InsideOn (settingAtE hc S b)
        (prEDomain E {x : Fin N → VF M |
          Holds ϖ α (vfAssign (Fin.append (Fin.append ![⟨θ, hθ.iVF⟩] b) x))})
        (Setting.Fun.prE (settingAtE hc S b) E (f b))) ∧
    ∃ N₀ : ℕ, ∀ T : RootedLocalField D.P, N₀ < T.toPointedLocalField.p →
      ∀ b : Fin p → T.toPointedLocalField.carrier,
        T.toPointedLocalField.HoldsAt γ (Fin.append ![T.theta] b) Fin.elim0 →
        ∀ a : Fin E.card → T.toPointedLocalField.carrier,
          G.loc T.toPointedLocalField (Fin.append ![T.theta] b) a =
            ∫ y in {y : Fin (N - E.card) → T.toPointedLocalField.carrier |
                T.toPointedLocalField.HoldsAt α
                  (Fin.append (Fin.append ![T.theta] b) (prECombine E a y)) Fin.elim0},
              H.loc T.toPointedLocalField (Fin.append ![T.theta] b) (prECombine E a y)
                ∂(dxMeasure T.toPointedLocalField.carrier (N - E.card)) :=
  ⟨fun b hb => insideOn_prE E (hf b hb),
    corollary_3_4_2_family_prPerm_castDim_domain_E hc D ϖ θ hU hθ S hS (Setting.dimSplit E)
      γ hγ α hα (prEPerm E) f hf H G hH hG⟩

include hU hS in
/-- **Remark 6.1 (1), Corollary 3.4 (2) for families over `𝕊_{E,ϖ}⟨b⟩`: `pr_E(f_b)` on `A_b`, for any `E ⊆ [N]`
(closed form).**
Assume:
(i) `E : Finset (Fin N)` is a subset of coordinates;
(ii) `C = {b | γ(ϑ, b)} ⊆ VF^p` and `A_b = {x | α(ϑ, b, x)} ⊆ VF^N` are defined over `𝕊_{E,ϖ}` by quantifier-free
     formulas `γ`, `α` (with the root `ϑ` as the first `VF` variable);
(iii) for each `b ∈ C`, `f_b ∈ fn(A_b, KRC)` over `𝕊_{E,ϖ}⟨b⟩`, represented by the definable family `H`.

Then there is a definable family `G` representing `pr_E(f_b)` over `𝕊_{E,ϖ}⟨b⟩` for `b ∈ C` such that
`pr_E(f_b) ∈ fn(prEDomain E A_b, KRC)` and, for `p_T` large (with one bound independent of the roots `ϑ_T`,
parameters `b ∈ C(T)`, and `a ∈ T^{|E|}`),
```
G.loc T (ϑ_T, b) a = ∫_{(A_b)_a(T)} H.loc T (ϑ_T, b) (prECombine E a y) dy.
``` -/
theorem corollary_3_4_2_family_prE_domain_closed_E {p N : ℕ} (E : Finset (Fin N))
    (γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0)) (hγ : γ.IsQF)
    (α : LRVpt.Formula (Fin ((1 + p) + N) ⊕ Fin 0)) (hα : α.IsQF)
    (f : (b : Fin p → VF M) → (settingAtE hc S b).Fun N)
    (hf : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      Setting.Fun.InsideOn (settingAtE hc S b)
        {x : Fin N → VF M |
          Holds ϖ α (vfAssign (Fin.append (Fin.append ![⟨θ, hθ.iVF⟩] b) x))} (f b))
    (H : KRCFamily (1 + p) N)
    (hH : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      H.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (f b)) :
    ∃ G : KRCFamily (1 + p) E.card,
      (∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
        G.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b)
          (Setting.Fun.prE (settingAtE hc S b) E (f b))) ∧
      (∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
        Setting.Fun.InsideOn (settingAtE hc S b)
          (prEDomain E {x : Fin N → VF M |
            Holds ϖ α (vfAssign (Fin.append (Fin.append ![⟨θ, hθ.iVF⟩] b) x))})
          (Setting.Fun.prE (settingAtE hc S b) E (f b))) ∧
      ∃ N₀ : ℕ, ∀ T : RootedLocalField D.P, N₀ < T.toPointedLocalField.p →
        ∀ b : Fin p → T.toPointedLocalField.carrier,
          T.toPointedLocalField.HoldsAt γ (Fin.append ![T.theta] b) Fin.elim0 →
          ∀ a : Fin E.card → T.toPointedLocalField.carrier,
            G.loc T.toPointedLocalField (Fin.append ![T.theta] b) a =
              ∫ y in {y : Fin (N - E.card) → T.toPointedLocalField.carrier |
                  T.toPointedLocalField.HoldsAt α
                    (Fin.append (Fin.append ![T.theta] b) (prECombine E a y)) Fin.elim0},
                H.loc T.toPointedLocalField (Fin.append ![T.theta] b) (prECombine E a y)
                  ∂(dxMeasure T.toPointedLocalField.carrier (N - E.card)) := by
  obtain ⟨G, hG⟩ := KRCFamily.exists_prE_E hc D ϖ θ hU hθ S hS E γ f H hH
  obtain ⟨hin, hspec⟩ :=
    corollary_3_4_2_family_prE_domain_E hc D ϖ θ hU hθ S hS E γ hγ α hα f hf H G hH hG
  exact ⟨G, hG, hin, hspec⟩

end DomainE

/-- **Remark 6.1 (1), Corollary 3.4 (2) over `𝕊_{E,ϖ}`, partial integrals over the fibres of `A` (bundled)**:
for `f ∈ fn(A, KRC)` over `𝕊_{E,ϖ}` and `E ⊆ [N]`, `pr_E(f) ∈ fn(pr_E(A), KRC)` and, for `p_T` large (with one
bound for all roots `ϑ_T`, uniformly in `a`), its specialization at `a` is `∫_{A_a(T)} f_T dx`; and the same holds
over `𝕊_{E,ϖ}⟨b⟩` for definable families, uniformly in `b ∈ C(T)`. -/
theorem corollary_3_4_2_domain_E :
    (type_of% @corollary_3_4_2_prE_domain_E) ∧ (type_of% @corollary_3_4_2_prE_domain_germ_E) ∧
      (type_of% @corollary_3_4_2_pint_domain_E) ∧ (type_of% @corollary_3_4_2_pint_domain_germ_E) ∧
      (type_of% @corollary_3_4_2_prPerm_domain_E) ∧ (type_of% @corollary_3_4_2_prPerm_domain_germ_E) ∧
      (type_of% @corollary_3_4_2_family_prE_domain_E) ∧
      (type_of% @corollary_3_4_2_family_prE_domain_closed_E) ∧
      (type_of% @corollary_3_4_2_family_prPerm_domain_E) ∧
      (type_of% @corollary_3_4_2_family_prPerm_domain_closed_E) ∧
      (type_of% @corollary_3_4_2_family_pint_domain_E) ∧
      (type_of% @corollary_3_4_2_family_pint_domain_self_E) ∧
      (type_of% @KRCFamily.exists_prE_E) :=
  ⟨@corollary_3_4_2_prE_domain_E, @corollary_3_4_2_prE_domain_germ_E,
    @corollary_3_4_2_pint_domain_E, @corollary_3_4_2_pint_domain_germ_E,
    @corollary_3_4_2_prPerm_domain_E, @corollary_3_4_2_prPerm_domain_germ_E,
    @corollary_3_4_2_family_prE_domain_E,
    @corollary_3_4_2_family_prE_domain_closed_E,
    @corollary_3_4_2_family_prPerm_domain_E,
    @corollary_3_4_2_family_prPerm_domain_closed_E,
    @corollary_3_4_2_family_pint_domain_E,
    @corollary_3_4_2_family_pint_domain_self_E,
    @KRCFamily.exists_prE_E⟩

end SpecializingHK.PaperIII.Section6
