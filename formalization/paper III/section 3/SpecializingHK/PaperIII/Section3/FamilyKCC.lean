import SpecializingHK.PaperIII.Section3.SchwartzFamilies
import SpecializingHK.PaperIII.Section3.FamilyKCCAuxIndep
import SpecializingHK.PaperIII.Section3.FamilyKCCAuxMul
import SpecializingHK.PaperIII.Section3.FamilyKCCAuxSchwartz

/-!
# Paper III, Propositions 3.5, 3.6 (1) and 3.7 for definable families

"The same holds for definable families over a set `C` of parameters, given by definable families of representatives over
`C`, uniformly in `c ∈ C(L)`" (Proposition 3.5), and Proposition 3.6 (1) "for definable families over a base
`𝕊_ϖ⟨c⟩`". The families are code families (`KCCFamily`, `RepresentsAt`, Uniform.lean), possibly unbounded as `c` varies.

* `proposition_3_5_family_indep`: two families of representatives of the same family of functions have the same local
  values (for `p_L` large, uniformly in `c`, `ψ`, `a`); `proposition_3_7_witness_indep`: the specializations of a uniform
  `h` or `𝔇` do not depend on the uniform family;
* `proposition_3_5_family_ring`: sums and products of values;
* `proposition_3_5_family_slices`: the character sums are finite (invariance under `𝔪_L` and bounded support of the
  slices, the ball depending on `c`), and families of `𝒪`-invariant functions specialize to `0`;
* `proposition_3_6_1_family`: the specializations are Schwartz–Bruhat functions.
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
  (hhens : SpecializingHK.PaperI.Section3.IsHenselian S.base)

/-- The slice `d ↦ ∑_i ε_i q_L^{-k_i/2} vol_L(𝐗_{i,c,(d,a)})` of a family, before the character sum. -/
def KCCFamily.slice {p n : ℕ} (H : KCCFamily p n) (L : PointedLocalField) (c : Fin p → L.carrier)
    (a : Fin n → L.carrier) (d : L.carrier) : ℝ :=
  ∑ i, (H.ε i : ℝ) * qInvSqrt L.carrier ^ (H.k i) *
    ((paramFibreCode (H.code i)).volL L (Fin.append c (Fin.append ![d] a)) Fin.elim0).toReal

include hU hS hhens in
/-- **Proposition 3.5 (5) for families, independence of the representatives.** -/
theorem proposition_3_5_family_indep {m n : ℕ} (γ : LRVpt.Formula (Fin m ⊕ Fin 0)) (hγ : γ.IsQF)
    (f : (c : Fin m → VF M) → IFn ((fourierSetting hc S).extendVF c) n) (H H' : KCCFamily m n)
    (hH : ∀ c, Holds ϖ γ (vfAssign c) → H.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c) (f c))
    (hH' : ∀ c, Holds ϖ γ (vfAssign c) → H'.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c) (f c)) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier, ∀ c : Fin m → L.carrier,
      L.HoldsAt γ c Fin.elim0 → ∀ a : Fin n → L.carrier, H.loc L ψ c a = H'.loc L ψ c a := by
  exact (fun _ => FamilyKCCAux.proposition_3_5_family_indep_aux hc ϖ hU S hS γ hγ f H H' hH hH') hhens

include hU hS hhens in
/-- **Proposition 3.5 (5) for families, sums and products of values.** -/
theorem proposition_3_5_family_ring {m n : ℕ} (γ : LRVpt.Formula (Fin m ⊕ Fin 0)) (hγ : γ.IsQF)
    (f g : (c : Fin m → VF M) → IFn ((fourierSetting hc S).extendVF c) n) (H G Hs Hm : KCCFamily m n)
    (hH : ∀ c, Holds ϖ γ (vfAssign c) → H.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c) (f c))
    (hG : ∀ c, Holds ϖ γ (vfAssign c) → G.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c) (g c))
    (hHs : ∀ c, Holds ϖ γ (vfAssign c) →
      Hs.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c) (f c + g c))
    (hHm : ∀ c, Holds ϖ γ (vfAssign c) →
      Hm.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c) (FourierSection4.Bdd.mulIFn _ n (f c) (g c))) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier, ∀ c : Fin m → L.carrier,
      L.HoldsAt γ c Fin.elim0 → ∀ a : Fin n → L.carrier,
        Hs.loc L ψ c a = H.loc L ψ c a + G.loc L ψ c a ∧ Hm.loc L ψ c a = H.loc L ψ c a * G.loc L ψ c a := by
  exact (fun _ => by
    obtain ⟨N₁, hN₁⟩ := FamilyKCCAux.proposition_3_5_family_add_aux hc ϖ hU S hS γ hγ f g H G Hs hH hG hHs
    obtain ⟨N₂, hN₂⟩ := FamilyKCCAux.proposition_3_5_family_mul_aux hc ϖ hU S hS γ hγ f g H G Hm hH hG hHm
    exact ⟨max N₁ N₂, fun L hL ψ hψ c hcL a =>
      ⟨hN₁ L ((le_max_left _ _).trans_lt hL) ψ hψ c hcL a,
       hN₂ L ((le_max_right _ _).trans_lt hL) ψ hψ c hcL a⟩⟩) hhens

include hU hS hhens in
/-- **Proposition 3.5 (1), (2) for families.** For `p_L` large, uniformly in `c` and `a`, the slices of a family are
invariant under `𝔪_L` and vanish outside a ball (depending on `c` and `L`), so the character sums are finite; if the
functions `f_c` are `𝒪`-invariant in the character coordinate (they represent `0` in `fn(VFⁿ, KCC)`), the local values
vanish. -/
theorem proposition_3_5_family_slices {m n : ℕ} (γ : LRVpt.Formula (Fin m ⊕ Fin 0)) (hγ : γ.IsQF)
    (f : (c : Fin m → VF M) → IFn ((fourierSetting hc S).extendVF c) n) (H : KCCFamily m n)
    (hH : ∀ c, Holds ϖ γ (vfAssign c) → H.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c) (f c)) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ c : Fin m → L.carrier, L.HoldsAt γ c Fin.elim0 →
      (∀ (a : Fin n → L.carrier) (d e : L.carrier), e ∈ maxIdeal L.carrier →
        H.slice L c a (d + e) = H.slice L c a d) ∧
      (∃ j : ℤ, ∀ (a : Fin n → L.carrier) (d : L.carrier), ¬ ((j : WithTop ℤ) < ord L.carrier d) →
        H.slice L c a d = 0) ∧
      ((∀ c : Fin m → VF M, Holds ϖ γ (vfAssign c) → f c = 0) →
        ∀ ψ ∈ Psi L.carrier, ∀ a : Fin n → L.carrier, H.loc L ψ c a = 0) := by
  exact (fun _ => FamilyKCCAux.proposition_3_5_family_slices_aux hc ϖ hU S hS γ hγ f H hH) hhens

include hU hS hhens in
/-- **Proposition 3.6 (1) for families**: the specializations are Schwartz–Bruhat functions, for `p_L` large,
uniformly in `c` and `ψ`. -/
theorem proposition_3_6_1_family {m n : ℕ} (γ : LRVpt.Formula (Fin m ⊕ Fin 0)) (hγ : γ.IsQF)
    (f : (c : Fin m → VF M) → IFn ((fourierSetting hc S).extendVF c) n) (H : KCCFamily m n)
    (hH : ∀ c, Holds ϖ γ (vfAssign c) → H.RepresentsAt hc ϖ c ((fourierSetting hc S).extendVF c) (f c)) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier, ∀ c : Fin m → L.carrier,
      L.HoldsAt γ c Fin.elim0 → IsSchwartzBruhat L.carrier (H.loc L ψ c) := by
  exact (fun _ => FamilyKCCAux.proposition_3_6_1_family_aux hc ϖ hU S hS γ hγ f H hH) hhens

include hU hS hhens in
/-- **Proposition 3.7, independence of the uniform family**: two uniform families of the same `h` (resp. `𝔇`) give
the same specializations, for `p_L` large, uniformly in the parameters and `ψ`. -/
theorem proposition_3_7_witness_indep {n : ℕ} :
    (∀ (h : FourierSection5.Bdd.AlmostInt (fourierSetting hc S) n) (H H' : KCCFamily 1 n),
      UniformAlmostInt hc ϖ S h H → UniformAlmostInt hc ϖ S h H' →
      ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier, ∀ (e : L.carrier)
        (x : Fin n → L.carrier), e ≠ 0 → H.loc L ψ ![e] x = H'.loc L ψ ![e] x) ∧
    (∀ (D : FourierSection5.Bdd.Dist (fourierSetting hc S) n) (H H' : KCCFamily 2 n),
      UniformDist hc ϖ S D H → UniformDist hc ϖ S D H' →
      ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier, ∀ (c e : L.carrier)
        (x : Fin n → L.carrier), c ≠ 0 → e ≠ 0 → H.loc L ψ ![c, e] x = H'.loc L ψ ![c, e] x) := by
  exact (fun _ => FamilyKCCAux.proposition_3_7_witness_indep_aux hc ϖ hU S hS) hhens

end Pointed

end SpecializingHK.PaperIII.Section3
