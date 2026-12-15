import SpecializingHK.PaperIII.Section3.FamilyKCC
import SpecializingHK.PaperIII.Section3.FamilyKRC
import SpecializingHK.PaperIII.Section3.FamilyKCCLawsAux

/-!
# Paper III, Propositions 3.5 and 3.6 (1) for definable families: the remaining laws

Complements to `FamilyKCC`, for definable families of representatives over a quantifier-free set `C` of parameters:

* `KCCFamily.exists_add_mul`: sums and products (`mulIFn`) of definable families are definable families;
* `proposition_3_5_3_family`: Proposition 3.5 (3) for families `Φ_c, Ψ_c ∈ fn^b(Ω)` (families of representatives of
  functions on `VF`, `KRCFamily p 1`): the convolution formula for `(Φ_c * Ψ_c)_L` and `sp_ψ(Φ_c * Ψ_c)`;
* `proposition_3_5_4_family`: Proposition 3.5 (4) for families: on `KRC ⊆ KCC` the specialization is that of
  Proposition 3.1, and `sp(exp(a(c))) = ψ(a_L(c))`; an element of `KCC` over `𝕊_ϖ⟨c⟩` is given by a family of
  representatives of a function on `VF⁰` with that integral;
* `proposition_3_5_5_family_integral`: `sp(∫_{A_c} f_c) = ∫_{A_c(L)} f_{c,L,ψ} dx`;
* `proposition_3_6_1_family_radii`: Proposition 3.6 (1) for families with the radii: for `p_L` large and `c ∈ C(L)`,
  `f_{c,L,ψ}` vanishes outside a ball and is invariant under a ball, both independent of `ψ`.

Each law holds for `p_L` large, uniformly in `c ∈ C(L)`, `ψ` and the point.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language MeasureTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section2 (VF)
open FourierSection2 FourierSection3.Bdd

namespace SpecializingHK.PaperIII.Section3

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5
open SpecializingHK.PaperII.Section5 (Psi IsSchwartzBruhat)

section Pointed

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)

/-- **Sums and products of definable families in `fn(VFⁿ, KCC)`** are definable families. -/
theorem KCCFamily.exists_add_mul {m n : ℕ} (γ : LRVpt.Formula (Fin m ⊕ Fin 0))
    (f g : (c : Fin m → VF M) → IFn (settingAt hc S c) n) (H G : KCCFamily m n)
    (hH : ∀ c, Holds ϖ γ (vfAssign c) → H.RepresentsAt hc ϖ c (settingAt hc S c) (f c))
    (hG : ∀ c, Holds ϖ γ (vfAssign c) → G.RepresentsAt hc ϖ c (settingAt hc S c) (g c)) :
    ∃ Hs Hm : KCCFamily m n,
      (∀ c, Holds ϖ γ (vfAssign c) → Hs.RepresentsAt hc ϖ c (settingAt hc S c) (f c + g c)) ∧
      (∀ c, Holds ϖ γ (vfAssign c) →
        Hm.RepresentsAt hc ϖ c (settingAt hc S c) (FourierSection4.Bdd.mulIFn _ n (f c) (g c))) := by
  exact ⟨FamilyKCCAux.addFamily H G, FamilyKCCAux.qMulFamily H G,
    fun c hcγ => FamilyKCCAux.addFamily_representsAt hc ϖ (hH c hcγ) (hG c hcγ),
    fun c hcγ => FamilyKCCAux.qMulFamily_representsAt hc ϖ S c (f c) (g c) H G
      (hH c hcγ) (hG c hcγ)⟩

include hU hS in
/-- **Proposition 3.5 (3) for families**: for definable families `Φ_c, Ψ_c ∈ fn^b(Ω)` over `𝕊_ϖ⟨c⟩` with families of
representatives `H`, `G`, and a family `Hm` of representatives of `Φ_c * Ψ_c`, for `p_L` large and `c ∈ C(L)`,
`(Φ_c * Ψ_c)_L(a) = ∑_{x ∈ L/𝔪_L} Φ_{c,L}(x) Ψ_{c,L}(a - x)` and `sp_ψ(Φ_c * Ψ_c) = sp_ψ(Φ_c) sp_ψ(Ψ_c)`. -/
theorem proposition_3_5_3_family {p : ℕ} (γ : LRVpt.Formula (Fin p ⊕ Fin 0)) (hγ : γ.IsQF)
    (Φ Ψ : (c : Fin p → VF M) → FnOmega (settingAt hc S c)) (H G Hm : KRCFamily p 1)
    (hH : ∀ c, Holds ϖ γ (vfAssign c) → H.RepresentsAt hc ϖ c (settingAt hc S c) (Φ c).1)
    (hG : ∀ c, Holds ϖ γ (vfAssign c) → G.RepresentsAt hc ϖ c (settingAt hc S c) (Ψ c).1)
    (hHm : ∀ c, Holds ϖ γ (vfAssign c) → Hm.RepresentsAt hc ϖ c (settingAt hc S c) (Φ c * Ψ c).1) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ c : Fin p → L.carrier, L.HoldsAt γ c Fin.elim0 →
      (∀ a : L.carrier, Hm.loc L c ![a] =
        ∑ᶠ x : L.carrier ⧸ mmSub L.carrier, H.loc L c ![Quotient.out x] * G.loc L c ![a - Quotient.out x]) ∧
      ∀ ψ ∈ Psi L.carrier, spPsi (fun d => Hm.loc L c ![d]) ψ =
        spPsi (fun d => H.loc L c ![d]) ψ * spPsi (fun d => G.loc L c ![d]) ψ := by
  exact FamilyKCCLawsAux.proposition_3_5_3_family_aux hc ϖ hU S hS γ hγ Φ Ψ H G Hm hH hG hHm

include hU hS in
/-- **Proposition 3.5 (4) for families**: (a) on `KRC ⊆ KCC` the specialization is that of Proposition 3.1: if `H`
represents functions on `VF⁰` with integrals `x_c ∈ KRC` and `F` represents functions on `VF⁰` with integrals
`toKCC x_c`, then `F` and `H` have the same local values; (b) `sp(exp(a(c))) = ψ(a_L(c))` for `a(c) ∈ VF(𝕊_ϖ⟨c⟩)` given
by a quantifier-free graph `ν` (with local values `a_L(c)` defined by the same graph for `p_L` large). For `p_L` large,
uniformly in `c ∈ C(L)` and `ψ`. -/
theorem proposition_3_5_4_family {p : ℕ} (γ : LRVpt.Formula (Fin p ⊕ Fin 0)) (hγ : γ.IsQF) :
    (∀ (x : (c : Fin p → VF M) → KR (settingAt hc S c)) (g : (c : Fin p → VF M) → (settingAt hc S c).Fun 0)
      (h : (c : Fin p → VF M) → IFn (settingAt hc S c) 0) (H : KRCFamily p 0) (F : KCCFamily p 0),
      (∀ c, Holds ϖ γ (vfAssign c) → Setting.Fun.integral (settingAt hc S c) (g c) = x c) →
      (∀ c, Holds ϖ γ (vfAssign c) → integralIFn (settingAt hc S c) 0 (h c) = toKCC (settingAt hc S c) (x c)) →
      (∀ c, Holds ϖ γ (vfAssign c) → H.RepresentsAt hc ϖ c (settingAt hc S c) (g c)) →
      (∀ c, Holds ϖ γ (vfAssign c) → F.RepresentsAt hc ϖ c (settingAt hc S c) (h c)) →
      ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier, ∀ c : Fin p → L.carrier,
        L.HoldsAt γ c Fin.elim0 → F.loc L ψ c Fin.elim0 = (H.loc L c Fin.elim0 : ℂ)) ∧
    (∀ (a : (c : Fin p → VF M) → VF M) (ha : ∀ c, (a c).val ∈ ((settingAt hc S c).C.base : Set M))
      (ν : LRVpt.Formula (Fin (p + 1) ⊕ Fin 0)) (aL : ∀ L : PointedLocalField, (Fin p → L.carrier) → L.carrier)
      (h : (c : Fin p → VF M) → IFn (settingAt hc S c) 0) (F : KCCFamily p 0),
      ν.IsQF →
      (∀ c, Holds ϖ γ (vfAssign c) → ∀ z : VF M, Holds ϖ ν (vfAssign (Fin.snoc c z)) ↔ z = a c) →
      (∀ᶠ L in largeP, ∀ c : Fin p → L.carrier, L.HoldsAt γ c Fin.elim0 → ∀ z : L.carrier,
        L.HoldsAt ν (Fin.snoc c z) Fin.elim0 ↔ z = aL L c) →
      (∀ c, Holds ϖ γ (vfAssign c) →
        integralIFn (settingAt hc S c) 0 (h c) = kccExp (settingAt hc S c) (a c) (ha c)) →
      (∀ c, Holds ϖ γ (vfAssign c) → F.RepresentsAt hc ϖ c (settingAt hc S c) (h c)) →
      ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier, ∀ c : Fin p → L.carrier,
        L.HoldsAt γ c Fin.elim0 → F.loc L ψ c Fin.elim0 = ψ (aL L c)) := by
  exact ⟨fun x g h H F hg hh hH hF =>
    FamilyKCCLawsAux.proposition_3_5_4_family_a_aux hc ϖ hU S hS γ hγ x g h H F hg hh hH hF,
    fun a ha ν aL h F hν hνM haL hh hF =>
    FamilyKCCLawsAux.proposition_3_5_4_family_b_aux hc ϖ hU S hS γ hγ a ha ν aL h F hν hνM haL hh hF⟩

include hU hS in
/-- **Proposition 3.5 (5) for families, integrals**: `A_c = {a : α(c, a)}` with `α` quantifier-free,
`f_c ∈ fn(A_c, KCC)`, and `∫_{A_c} f_c ∈ KCC` over `𝕊_ϖ⟨c⟩` given by a family `G` of representatives of a function on
`VF⁰` with that integral; then `sp_ψ(∫_{A_c} f_c) = ∫_{A_c(L)} f_{c,L,ψ} dx`, for `p_L` large, uniformly in `c ∈ C(L)`
and `ψ`. -/
theorem proposition_3_5_5_family_integral {p n : ℕ} (γ : LRVpt.Formula (Fin p ⊕ Fin 0)) (hγ : γ.IsQF)
    (α : LRVpt.Formula (Fin (p + n) ⊕ Fin 0)) (hα : α.IsQF)
    (f : (c : Fin p → VF M) → IFn (settingAt hc S c) n)
    (hf : ∀ c, Holds ϖ γ (vfAssign c) →
      f c ∈ ifnAKCC (settingAt hc S c) n {a : Fin n → VF M | Holds ϖ α (vfAssign (Fin.append c a))})
    (g : (c : Fin p → VF M) → IFn (settingAt hc S c) 0)
    (hg : ∀ c, Holds ϖ γ (vfAssign c) →
      integralIFn (settingAt hc S c) 0 (g c) = integralIFn (settingAt hc S c) n (f c))
    (H : KCCFamily p n) (G : KCCFamily p 0)
    (hH : ∀ c, Holds ϖ γ (vfAssign c) → H.RepresentsAt hc ϖ c (settingAt hc S c) (f c))
    (hG : ∀ c, Holds ϖ γ (vfAssign c) → G.RepresentsAt hc ϖ c (settingAt hc S c) (g c)) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier, ∀ c : Fin p → L.carrier,
      L.HoldsAt γ c Fin.elim0 →
        G.loc L ψ c Fin.elim0 =
          ∫ a in {a : Fin n → L.carrier | L.HoldsAt α (Fin.append c a) Fin.elim0},
            H.loc L ψ c a ∂(dxMeasure L.carrier n) := by
  exact FamilyKCCLawsAux.proposition_3_5_5_family_integral_aux hc ϖ hU S hS γ hγ α hα f hf g hg H G hH hG

include hU hS in
/-- **Proposition 3.6 (1) for families, with the radii**: for `p_L` large and `c ∈ C(L)` there are radii `jα`, `jβ`
(depending on `c` and `L`, not on `ψ`) such that, for every `ψ`, `f_{c,L,ψ}` vanishes outside the ball of radius `jα`
and is invariant under translation by the ball of radius `jβ`; in particular it is a Schwartz–Bruhat function. -/
theorem proposition_3_6_1_family_radii {m n : ℕ} (γ : LRVpt.Formula (Fin m ⊕ Fin 0)) (hγ : γ.IsQF)
    (f : (c : Fin m → VF M) → IFn (settingAt hc S c) n) (H : KCCFamily m n)
    (hH : ∀ c, Holds ϖ γ (vfAssign c) → H.RepresentsAt hc ϖ c (settingAt hc S c) (f c)) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ c : Fin m → L.carrier, L.HoldsAt γ c Fin.elim0 →
      ∃ jα jβ : ℤ, ∀ ψ ∈ Psi L.carrier,
        (∀ a : Fin n → L.carrier, (∃ i, ¬ ((jα : WithTop ℤ) < ord L.carrier (a i))) → H.loc L ψ c a = 0) ∧
        (∀ a b : Fin n → L.carrier, (∀ i, (jβ : WithTop ℤ) < ord L.carrier (b i)) →
          H.loc L ψ c (a + b) = H.loc L ψ c a) ∧
        IsSchwartzBruhat L.carrier (H.loc L ψ c) := by
  obtain ⟨N_supp, hN_supp⟩ := FamilyKCCAux.kccFamilyAllSupportRadius_eventually hc ϖ hU S hS γ hγ f H hH
  obtain ⟨N_const, hN_const⟩ := FamilyKCCAux.family_loc_constancy hc ϖ hU S hS γ hγ f H hH
  refine ⟨max N_supp N_const, fun L hL c hcL => ?_⟩
  obtain ⟨u, hu_ne, _, hu⟩ := hN_supp L ((le_max_left _ _).trans_lt hL) c hcL
  obtain ⟨r, hr_ne, hr⟩ := hN_const L ((le_max_right _ _).trans_lt hL) c hcL
  let jα : ℤ := ordZ L.carrier u - 1
  let jβ : ℤ := ordZ L.carrier r
  refine ⟨jα, jβ, fun ψ _ => ?_⟩
  have h1 : ∀ a : Fin n → L.carrier,
      (∃ i, ¬ ((jα : WithTop ℤ) < ord L.carrier (a i))) → H.loc L ψ c a = 0 := by
    intro a ⟨i, hi⟩
    apply hu ψ a ⟨i, ?_⟩
    refine not_le.mp fun hle => hi ?_
    have hmem : a i ∈ SpecializingHK.PaperII.Section5.fracIdeal L.carrier (ordZ L.carrier u) :=
      (SchwartzFamiliesAux.mem_fracIdeal_ordZ_iff hu_ne (a i)).mpr hle
    refine (SpecializingHK.PaperII.Section5.lt_ord_iff_add_one_le_ord L.carrier jα (a i)).mpr ?_
    rw [show jα + 1 = ordZ L.carrier u by omega]
    exact hmem
  have h2 : ∀ a b : Fin n → L.carrier,
      (∀ i, (jβ : WithTop ℤ) < ord L.carrier (b i)) → H.loc L ψ c (a + b) = H.loc L ψ c a := by
    intro a b hb
    apply hr ψ (a + b) a
    intro i
    simp only [Pi.add_apply, add_sub_cancel_left]
    by_cases hbi : b i = 0
    · rw [hbi, map_zero]
      exact lt_of_le_of_ne zero_le (Ne.symm ((Valuation.ne_zero_iff _).mpr hr_ne))
    · have hi := hb i
      rw [ord_of_ne_zero hbi, WithTop.coe_lt_coe] at hi
      exact (vL_lt_iff hbi hr_ne).mpr hi
  exact ⟨h1, h2, SchwartzAux.isSchwartzBruhat_of_vanish_const L.carrier jα jβ h1 h2⟩

end Pointed

end SpecializingHK.PaperIII.Section3
