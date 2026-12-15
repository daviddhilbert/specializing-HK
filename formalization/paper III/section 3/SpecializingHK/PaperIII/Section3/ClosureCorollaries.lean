import SpecializingHK.PaperIII.Section3.Closure
import SpecializingHK.PaperIII.Section3.AfterProp37

/-!
# Paper III, Propositions 3.6 and 3.7 with the closure of uniform families

With the closure results of `Closure` (the regular distribution of a uniform `h` and the Fourier transform of a uniform
`𝔇` are uniform; Fourier transforms and convolutions of definable families are definable families), the statements
of Propositions 3.6 (2), (3) for families and 3.7 (3) hold with no hypothesis on the outputs, as the paper states them:

* `proposition_3_7_3_uniform`: Proposition 3.7 (3);
* `proposition_3_6_2_families_closed`, `proposition_3_6_3_families_closed`: Proposition 3.6 (2), (3) for families;
* `exp_dist_uniform`: the regular distribution of the characters `exp_b` restricted to boxes and its Fourier transform
  are uniform ("the distributions built from them").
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
open SpecializingHK.PaperII.Section5 (Psi schwartzBruhat cube)

section Pointed

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
  (hhens : SpecializingHK.PaperI.Section3.IsHenselian S.base)

include hU hS hhens in
/-- **Proposition 3.7 (3)**, as stated: for a uniform `h` (resp. `𝔇`), the regular distribution of `h` (resp. the
Fourier transform of `𝔇`) is uniform, and it specializes to the regular distribution of `h_{L,ψ}` (resp. to the
Fourier transform of `𝔇_{L,ψ}`), for `p_L` large. -/
theorem proposition_3_7_3_uniform {n : ℕ} :
    (∀ (h : FourierSection5.Bdd.AlmostInt (fourierSetting hc S) n) (H : KCCFamily 1 n),
      UniformAlmostInt hc ϖ S h H →
      ∃ Hd : KCCFamily 2 n, UniformDist hc ϖ S h.dist Hd ∧
      ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier,
        ∀ (hL : (Fin n → L.carrier) → ℂ), (∀ (e : L.carrier) (x : Fin n → L.carrier), e ≠ 0 →
          InBoxL e x → hL x = H.loc L ψ ![e] x) →
        ∀ (c e : L.carrier) (a : Fin n → L.carrier), c ≠ 0 → e ≠ 0 → InBoxL e a →
          Hd.loc L ψ ![c, e] a = ∫ x in cube L.carrier a (ordZ L.carrier c), hL x ∂(dxMeasure L.carrier n)) ∧
    (∀ (D : FourierSection5.Bdd.Dist (fourierSetting hc S) n) (H : KCCFamily 2 n),
      UniformDist hc ϖ S D H →
      ∃ Hhat : KCCFamily 2 n, UniformDist hc ϖ S (FourierSection5.Bdd.fourierDist D) Hhat ∧
      ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ (ψ : AddChar L.carrier ℂ) (hψ : ψ ∈ Psi L.carrier),
        ∀ (T That : schwartzBruhat L.carrier n →ₗ[ℂ] ℂ),
          (∀ (c e : L.carrier) (a : Fin n → L.carrier), c ≠ 0 → e ≠ 0 → InBoxL e a →
            T ⟨(cube L.carrier a (ordZ L.carrier c)).indicator 1, cubeIndicator_mem L.carrier a _⟩ =
              H.loc L ψ ![c, e] a) →
          (∀ (c e : L.carrier) (a : Fin n → L.carrier), c ≠ 0 → e ≠ 0 → InBoxL e a →
            That ⟨(cube L.carrier a (ordZ L.carrier c)).indicator 1, cubeIndicator_mem L.carrier a _⟩ =
              Hhat.loc L ψ ![c, e] a) →
          ∀ φ : schwartzBruhat L.carrier n,
            That φ = T ⟨fourierDx L.carrier ψ φ, fourierDx_mem L.carrier ψ hψ φ⟩) := by
  refine ⟨fun h H hH => ?_, fun D H hH => ?_⟩
  · obtain ⟨Hd, hHd⟩ := uniformDist_dist hc ϖ hU S hS h H hH
    exact ⟨Hd, hHd, (proposition_3_7_3 hc ϖ hU S hS hhens).1 h H Hd hH hHd⟩
  · obtain ⟨Hhat, hHhat⟩ := uniformDist_fourierDist hc ϖ hU S hS D H hH
    exact ⟨Hhat, hHhat, (proposition_3_7_3 hc ϖ hU S hS hhens).2 D H Hhat hH hHhat⟩

include hU hS hhens in
/-- **Proposition 3.6 (2) for families**, as stated: the Fourier transforms of a definable family of Schwartz
functions form a definable family, which specializes to the Fourier transforms of the specializations. -/
theorem proposition_3_6_2_families_closed {m n : ℕ} (γ : LRVpt.Formula (Fin m ⊕ Fin 0)) (hγ : γ.IsQF)
    (f : (c : Fin m → VF M) → IFn ((fourierSetting hc S).extendVF c) n) (H : KCCFamily m n)
    (hH : ∀ c : Fin m → VF M, Holds ϖ γ (vfAssign c) →
      H.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c) (f c)) :
    ∃ Hhat : KCCFamily m n,
      (∀ c : Fin m → VF M, Holds ϖ γ (vfAssign c) →
        Hhat.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c) (FourierSection4.Bdd.fourierIFn _ n (f c))) ∧
      ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier, ∀ c : Fin m → L.carrier,
        L.HoldsAt γ c Fin.elim0 → ∀ y : Fin n → L.carrier,
          Hhat.loc L ψ c y = fourierDx L.carrier ψ (H.loc L ψ c) y := by
  obtain ⟨Hhat, hHhat⟩ := family_fourier_closed hc ϖ hU S hS γ hγ f H hH
  exact ⟨Hhat, hHhat, proposition_3_6_2_families hc ϖ hU S hS hhens γ hγ f H Hhat hH hHhat⟩

include hU hS hhens in
/-- **Proposition 3.6 (3) for families**, as stated: the convolutions of two definable families of Schwartz functions
form a definable family, which specializes to the convolutions of the specializations. -/
theorem proposition_3_6_3_families_closed {m n : ℕ} (γ : LRVpt.Formula (Fin m ⊕ Fin 0)) (hγ : γ.IsQF)
    (f g : (c : Fin m → VF M) → IFn ((fourierSetting hc S).extendVF c) n) (H G : KCCFamily m n)
    (hH : ∀ c : Fin m → VF M, Holds ϖ γ (vfAssign c) →
      H.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c) (f c))
    (hG : ∀ c : Fin m → VF M, Holds ϖ γ (vfAssign c) →
      G.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c) (g c)) :
    ∃ Hfg : KCCFamily m n,
      (∀ c : Fin m → VF M, Holds ϖ γ (vfAssign c) →
        Hfg.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c) (convIFn _ n (f c) (g c))) ∧
      ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier, ∀ c : Fin m → L.carrier,
        L.HoldsAt γ c Fin.elim0 → ∀ a : Fin n → L.carrier,
          Hfg.loc L ψ c a = convDx L.carrier (H.loc L ψ c) (G.loc L ψ c) a := by
  obtain ⟨Hfg, hHfg⟩ := family_conv_closed hc ϖ hU S hS γ hγ f g H G hH hG
  exact ⟨Hfg, hHfg, proposition_3_6_3_families hc ϖ hU S hS hhens γ hγ f g H G Hfg hH hG hHfg⟩

include hU hS in
/-- **The distributions built from the characters `exp_b` are uniform**: the regular distribution of `exp_b`
restricted to boxes (`expAlmostInt`) and its Fourier transform. -/
theorem exp_dist_uniform {n : ℕ} (b : Fin n → VF M) (hb : ∀ i, (b i).val ∈ (S.base : Set M)) :
    (∃ Hd : KCCFamily 2 n, UniformDist hc ϖ S (expAlmostInt (fourierSetting hc S) b hb).dist Hd) ∧
    ∃ Hhat : KCCFamily 2 n,
      UniformDist hc ϖ S (FourierSection5.Bdd.fourierDist (expAlmostInt (fourierSetting hc S) b hb).dist) Hhat := by
  obtain ⟨A, hq, -, hA⟩ := exp_uniform hc ϖ S hS b hb
  obtain ⟨Hd, hHd⟩ := uniformDist_dist hc ϖ hU S hS _ _ hA
  exact ⟨⟨Hd, hHd⟩, uniformDist_fourierDist hc ϖ hU S hS _ Hd hHd⟩

end Pointed

end SpecializingHK.PaperIII.Section3
