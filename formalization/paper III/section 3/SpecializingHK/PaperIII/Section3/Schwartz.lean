import SpecializingHK.PaperIII.Section3.KCC
import SpecializingHK.PaperIII.Section3.SchwartzAuxFourier

/-!
# Paper III, Proposition 3.6: Schwartz–Bruhat functions and the Fourier transform

In the bounded setting of Fourier-ACVF the Schwartz space `𝒮_n` is `fn(VFⁿ, KCC) = IFn Sf n`
(`schwartzSpace_eq_univ`); the Fourier transform is `fourierIFn` and the convolution `convIFn`. On `L^n`
the Fourier transform is `fourierDx` (`𝓕_ψ(h)(y) = ∫ h(x) ψ(x · y) dx`) and the convolution `convDx`, both with
`dx = q_L^{-1/2} μ_L`. For a representative `R` of a function `f` (character coordinate first),
`f_{L,ψ} = locC R L ψ` (Proposition 3.5 (5)).

* `proposition_3_6_1`: `f_{L,ψ}` vanishes outside `𝔬(0, α)(L)` and is constant on the cosets of
  `𝔬(0, β)(L)`, for radii `α = m_α v(ϖ)`, `β = m_β v(ϖ)` in `Γ(𝕊_ϖ)`; it is a Schwartz–Bruhat function on `L^n`
  (paper II's `IsSchwartzBruhat`);
* `proposition_3_6_2`: `(f̂)_{L,ψ} = 𝓕_ψ(f_{L,ψ})`;
* `proposition_3_6_3`: `(f * g)_{L,ψ} = f_{L,ψ} * g_{L,ψ}`;
* `proposition_3_6_example`: `𝟙̂_𝔐 = 𝐪⁻¹ 𝟙_𝒪` (Fourier-ACVF, Lemma 3.14) specializes to
  `𝓕_ψ(𝟙_{𝔪_L}) = q_L^{-1/2} 𝟙_{𝒪_L}`.
All hold for `p_L` larger than a bound depending on the functions, uniformly in `ψ ∈ Ψ_L`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section2 (VF vfValue)
open FourierSection2 FourierSection3.Bdd

namespace SpecializingHK.PaperIII.Section3

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5
open SpecializingHK.PaperII.Section5 (Psi IsSchwartzBruhat)

section Pointed

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
  (hhens : SpecializingHK.PaperI.Section3.IsHenselian S.base)

/-- **Proposition 3.6 (1).** For `f ∈ 𝒮_n` over `𝕊_ϖ` with a representative `F` (and a representative `R` of
`F` in `fn(VF^{1+n}, KRC)`), there are `α = m_α v(ϖ)` and `β = m_β v(ϖ)` such that for `p_L` large and every
`ψ ∈ Ψ_L`, `f_{L,ψ}` vanishes outside `𝔬(0, α)(L)` and is constant on the cosets of `𝔬(0, β)(L)`; in particular
it is a Schwartz–Bruhat function on `L^n`. -/
theorem proposition_3_6_1 {n : ℕ} (F : IRep (fourierSetting hc S) n)
    (R : Bounded.Rep (M := M) (S.base : Set M) (1 + n)) (hR : Quotient.mk _ R = F.1) :
    ∃ mα mβ : ℤ, ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier,
      (∀ a : Fin n → L.carrier, (∃ i, ¬ (((mα * eL L : ℤ) : WithTop ℤ) < ord L.carrier (a i))) →
        locC hc ϖ hU S hS R L ψ a = 0) ∧
      (∀ a b : Fin n → L.carrier, (∀ i, ((mβ * eL L : ℤ) : WithTop ℤ) < ord L.carrier (b i)) →
        locC hc ϖ hU S hS R L ψ (a + b) = locC hc ϖ hU S hS R L ψ a) ∧
      IsSchwartzBruhat L.carrier (locC hc ϖ hU S hS R L ψ) := by
  obtain ⟨mα, mβ, _, _, N, hN⟩ := SchwartzAux.repLocal_irep_radii hc ϖ hU S hS F R hR
  refine ⟨mα, mβ, N, fun L hL ψ _ => ?_⟩
  obtain ⟨hsupp, hconst, _⟩ := hN L hL
  have h1 : ∀ a : Fin n → L.carrier,
      (∃ i, ¬ (((mα * eL L : ℤ) : WithTop ℤ) < ord L.carrier (a i))) →
        locC hc ϖ hU S hS R L ψ a = 0 := fun a ha => by
    unfold locC
    have hz (d : L.carrier ⧸ mmSub L.carrier) :
        (repLocal hc ϖ hU S hS R L (Fin.append ![Quotient.out d] a) : ℂ) * ψ (Quotient.out d) = 0 := by
      rw [hsupp (Quotient.out d) a ha]
      simp
    simp_rw [hz]
    exact finsum_zero
  have h2 : ∀ a b : Fin n → L.carrier,
      (∀ i, ((mβ * eL L : ℤ) : WithTop ℤ) < ord L.carrier (b i)) →
        locC hc ϖ hU S hS R L ψ (a + b) = locC hc ϖ hU S hS R L ψ a := fun a b hb => by
    unfold locC
    exact finsum_congr fun d => by rw [hconst (Quotient.out d) a b hb]
  exact ⟨h1, h2, SchwartzAux.isSchwartzBruhat_of_vanish_const L.carrier (mα * eL L) (mβ * eL L) h1 h2⟩

/-- **Proposition 3.6 (2).** `(f̂)_{L,ψ} = 𝓕_ψ(f_{L,ψ})` for `p_L` large, all `ψ ∈ Ψ_L` and all `y`, for any
representatives `R` of `f` and `R̂` of `f̂`. -/
theorem proposition_3_6_2 {n : ℕ} (F Fhat : IRep (fourierSetting hc S) n)
    (hF : (Submodule.Quotient.mk Fhat : IFn (fourierSetting hc S) n) =
      FourierSection4.Bdd.fourierIFn (fourierSetting hc S) n (Submodule.Quotient.mk F))
    (R Rhat : Bounded.Rep (M := M) (S.base : Set M) (1 + n)) (hR : Quotient.mk _ R = F.1)
    (hRhat : Quotient.mk _ Rhat = Fhat.1) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier, ∀ y : Fin n → L.carrier,
      locC hc ϖ hU S hS Rhat L ψ y = fourierDx L.carrier ψ (locC hc ϖ hU S hS R L ψ) y :=
  SchwartzAux.proposition_3_6_2_aux hc ϖ hU S hS F Fhat hF R Rhat hR hRhat

/-- **Proposition 3.6 (3).** `(f * g)_{L,ψ} = f_{L,ψ} * g_{L,ψ}` (convolution with respect to `dx`) for `p_L`
large, all `ψ ∈ Ψ_L` and all `a`. -/
theorem proposition_3_6_3 {n : ℕ} (F G H : IRep (fourierSetting hc S) n)
    (hH : (Submodule.Quotient.mk H : IFn (fourierSetting hc S) n) =
      convIFn (fourierSetting hc S) n (Submodule.Quotient.mk F) (Submodule.Quotient.mk G))
    (R R' R'' : Bounded.Rep (M := M) (S.base : Set M) (1 + n)) (hR : Quotient.mk _ R = F.1)
    (hR' : Quotient.mk _ R' = G.1) (hR'' : Quotient.mk _ R'' = H.1) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier, ∀ a : Fin n → L.carrier,
      locC hc ϖ hU S hS R'' L ψ a =
        convDx L.carrier (locC hc ϖ hU S hS R L ψ) (locC hc ϖ hU S hS R' L ψ) a :=
  SchwartzAux.proposition_3_6_3_aux hc ϖ hU S hS F G H hH R R' R'' hR hR' hR''

/-- The setting over `𝕊_ϖ` is field-generated (Fourier-ACVF): every `Γ`-point of its base is named by its
real elements. -/
instance fieldGenerated_fourierSetting : (fourierSetting hc S).FieldGenerated where
  named := SchwartzAux.fourierSetting_fieldGenerated_named hc S

/-- **Proposition 3.6, the example.** The function `𝟙_𝔐` on `VF` (Fourier-ACVF's `charIFn` with `a = b = 0`,
the open disc (`oc = false`) of radius `0` and `c = 0`) specializes to `𝟙_{𝔪_L}`, and its Fourier transform
`𝟙̂_𝔐 = 𝐪⁻¹ 𝟙_𝒪` (Lemma 3.14 of Fourier-ACVF) to `𝓕_ψ(𝟙_{𝔪_L}) = q_L^{-1/2} 𝟙_{𝒪_L}`. -/
theorem proposition_3_6_example (F Fhat : IRep (fourierSetting hc S) 1)
    (hF : (Submodule.Quotient.mk F : IFn (fourierSetting hc S) 1) =
      FourierSection3.Bdd.Paper.charIFn (fourierSetting hc S) 0 0 (fun _ => (fourierSetting hc S).zero_mem_base)
        (fun _ => (fourierSetting hc S).zero_mem_base) (fun _ => 1) (fun _ => false) 0
        (fourierSetting hc S).zero_mem_base)
    (hFhat : (Submodule.Quotient.mk Fhat : IFn (fourierSetting hc S) 1) =
      FourierSection4.Bdd.fourierIFn (fourierSetting hc S) 1 (Submodule.Quotient.mk F))
    (R Rhat : Bounded.Rep (M := M) (S.base : Set M) (1 + 1)) (hR : Quotient.mk _ R = F.1)
    (hRhat : Quotient.mk _ Rhat = Fhat.1) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier, ∀ y : Fin 1 → L.carrier,
      locC hc ϖ hU S hS R L ψ y = {x : Fin 1 → L.carrier | x 0 ∈ maxIdeal L.carrier}.indicator 1 y ∧
      locC hc ϖ hU S hS Rhat L ψ y =
        {x : Fin 1 → L.carrier | x 0 ∈ integers L.carrier}.indicator
          (fun _ => (qInvSqrt L.carrier : ℂ)) y := by
  obtain ⟨N₁, hN₁⟩ := SchwartzAux.proposition_3_6_example_first hc ϖ hU S hS F hF R hR
  obtain ⟨N₂, hN₂⟩ := proposition_3_6_2 hc ϖ hU S hS F Fhat hFhat R Rhat hR hRhat
  refine ⟨max N₁ N₂, fun L hL ψ hψ y => ?_⟩
  have hL₁ : N₁ < L.p := lt_of_le_of_lt (le_max_left _ _) hL
  have hL₂ : N₂ < L.p := lt_of_le_of_lt (le_max_right _ _) hL
  have h1 : ∀ z : Fin 1 → L.carrier,
      locC hc ϖ hU S hS R L ψ z = {x : Fin 1 → L.carrier | x 0 ∈ maxIdeal L.carrier}.indicator 1 z :=
    hN₁ L hL₁ ψ hψ
  refine ⟨h1 y, ?_⟩
  rw [hN₂ L hL₂ ψ hψ y, show locC hc ϖ hU S hS R L ψ =
      {x : Fin 1 → L.carrier | x 0 ∈ maxIdeal L.carrier}.indicator 1 from funext h1]
  exact fourierDx_indicator_maxIdeal L.carrier ψ hψ y

end Pointed

end SpecializingHK.PaperIII.Section3
