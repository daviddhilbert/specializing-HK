import SpecializingHK.PaperIII.Section6.Uniform61Aux4

/-!
# Paper III, Remark 6.1 (1): §3.4 and Proposition 3.7 over `𝕊_{E,ϖ}` and `𝔓_E`

Extension of §3.4 (uniform almost integrable functions and uniform distributions), Proposition 3.7
(`\label{sp:dist}`), the closure of uniform families under regular distributions and Fourier
transforms, and the surrounding remarks to the number-field base `𝕊_{E,ϖ} = dcl(ϑ, ϖ)` and the
pairs `(T, ψ)` (`CharPairE D.P`, filter `largePPE D.P`) of Remark 6.1 (1):

> "The complex specialization takes values in the ring of complex-valued functions on the pairs
> `(L, ψ)` with `L ∈ 𝔏_E` and `ψ ∈ Ψ_L`, modulo agreement for `p_L` large."

* **Definitions**:
  * `UniformAlmostIntE`: a `2`-parameter definable family `H : KCCFamily 2 n` whose fibre at
    `(ϑ, e)` represents `h.piece e he` over `𝕊_{E,ϖ}⟨e⟩` for every `e ∈ VF^×`;
  * `UniformDistE`: a `3`-parameter definable family `H : KCCFamily 3 n` whose fibre at
    `(ϑ, c, e)` represents `𝔇.fam c e hc0 he` over `𝕊_{E,ϖ}⟨c, e⟩` for all `c, e ∈ VF^×`.
* **Proposition 3.7 over `𝕊_{E,ϖ}`** (each with one cutoff `N` independent of the choice of root
  `ϑ_T`, character `ψ ∈ Ψ_T`, and parameters):
  * `proposition_3_7_witness_indep_E`: independence of local specializations from the uniform
    family witness `H`;
  * `proposition_3_7_1_E`: well-defined locally constant `h_{T,ψ}` on `T^n`;
  * `proposition_3_7_2_E`: well-defined finitely additive cube function `𝔇_{T,ψ}` on `T^n`,
    defining a distribution via `extend_cube_additive`;
  * `proposition_3_7_3_E`: specialization of regular distributions `h.dist` and of distributional
    Fourier transforms `fourierDist 𝔇`;
  * `uniformDist_dist_E`, `uniformDist_fourierDist_E`, `proposition_3_7_3_uniform_E`: closure of
    uniformity under regular distributions and Fourier transforms, and Proposition 3.7 (3) with
    no uniformity hypothesis on the outputs.
* **Remarks around Proposition 3.7 over `𝕊_{E,ϖ}`** (`proposition_3_7_remarks_E`):
  * `almostInt_bounded_family_zero_E`: a single bounded function on `VF^× × VF^n` describes only
    the zero almost integrable function;
  * `almostInt_one_box_spec_E`, `dist_bounded_range_spec_E`, `almostInt_bounded_range_dist_E`:
    specialization of non-uniform almost integrable functions, distributions, and regular
    distributions on a fixed box and bounded range of radii over `𝕊_{E,ϖ}`;
  * `exp_uniform_E`, `exp_dist_uniform_E`: uniformity of the characters `exp_b` restricted to
    boxes and of the distributions built from them, for `b : Fin n → VF(𝕊_{E,ϖ})`.
* **Bundled statement**: `proposition_3_7_E`.

As in Section 3 and `KCC61`, no literature hypothesis is required: `S` is taken as a `PaperBase M`
with `S.base = rootBase hc ϖ θ`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language Filter MeasureTheory
open scoped ENNReal BigOperators
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section2 (VF)
open DiamondIntegral.Section6 DiamondIntegral.Section7
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd FourierSection5.Bdd

namespace SpecializingHK.PaperIII.Section6

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5
open SpecializingHK.PaperI.Section6
open SpecializingHK.PaperII.Section5 (Psi IsSchwartzBruhat schwartzBruhat cube)
open SpecializingHK.PaperIII.Section3

/-! ### §3.4 over `𝕊_{E,ϖ}`: uniform almost integrable functions and uniform distributions -/

section UniformDefsE

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M))
  (ϖ θ : M) (hθ : iVF θ) (S : PaperBase M)

/-- **Remark 6.1 (1), §3.4: uniform almost integrable function over `𝕊_{E,ϖ}`.**
An almost integrable function `h` over `𝕊_{E,ϖ}` is *uniform* if one definable family
`H : KCCFamily 2 n` (with the root `ϑ` as parameter `0` and the box radius `e` as parameter `1`)
represents `h.piece e he` over `𝕊_{E,ϖ}⟨e⟩` for every `e ∈ VF^×`. -/
def UniformAlmostIntE {n : ℕ} (h : AlmostInt (fourierSetting hc S) n) (H : KCCFamily 2 n) : Prop :=
  ∀ (e : VF M) (he : e ≠ 0),
    H.RepresentsAt hc ϖ ![⟨θ, hθ⟩, e] (sbox (fourierSetting hc S) e) (h.piece e he)

/-- **Remark 6.1 (1), §3.4: uniform distribution over `𝕊_{E,ϖ}`.**
A distribution `𝔇` over `𝕊_{E,ϖ}` is *uniform* if one definable family `H : KCCFamily 3 n`
(with the root `ϑ` as parameter `0`, the ball radius `c` as parameter `1`, and the box radius `e`
as parameter `2`) represents `𝔇.fam c e hc0 he` over `𝕊_{E,ϖ}⟨c, e⟩` for all `c, e ∈ VF^×`. -/
def UniformDistE {n : ℕ} (𝔇 : Dist (fourierSetting hc S) n) (H : KCCFamily 3 n) : Prop :=
  ∀ (c e : VF M) (hc0 : c ≠ 0) (he : e ≠ 0),
    H.RepresentsAt hc ϖ ![⟨θ, hθ⟩, c, e] (sce (fourierSetting hc S) c e) (𝔇.fam c e hc0 he)

end UniformDefsE

/-! ### Proposition 3.7 over `𝕊_{E,ϖ}` and closure of uniform families -/

section Proposition37E

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (D : PrimitivePolynomial) (ϖ θ : M)
  (hU : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ D.P θ)
  (S : PaperBase M) (hS : S.base = rootBase hc ϖ θ)

/-! #### Witness independence -/

include hU hS in
/-- **Remark 6.1 (1), Proposition 3.7, independence of the uniform family witness over `𝕊_{E,ϖ}`**:
two uniform families for the same almost integrable function `h` (resp. distribution `𝔇`) give the
same local specializations for `p_T > N`, with one bound `N` independent of the roots `ϑ_T`,
characters `ψ ∈ Ψ_T`, parameters, and points. -/
theorem proposition_3_7_witness_indep_E {n : ℕ} :
    (∀ (h : AlmostInt (fourierSetting hc S) n) (H H' : KCCFamily 2 n),
      UniformAlmostIntE hc ϖ θ hθ.iVF S h H → UniformAlmostIntE hc ϖ θ hθ.iVF S h H' →
      ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
        ∀ ψ ∈ Psi T.toPointedLocalField.carrier, ∀ (e : T.toPointedLocalField.carrier)
          (x : Fin n → T.toPointedLocalField.carrier), e ≠ 0 →
          H.loc T.toPointedLocalField ψ ![T.theta, e] x =
            H'.loc T.toPointedLocalField ψ ![T.theta, e] x) ∧
    (∀ (𝔇 : Dist (fourierSetting hc S) n) (H H' : KCCFamily 3 n),
      UniformDistE hc ϖ θ hθ.iVF S 𝔇 H → UniformDistE hc ϖ θ hθ.iVF S 𝔇 H' →
      ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
        ∀ ψ ∈ Psi T.toPointedLocalField.carrier, ∀ (c e : T.toPointedLocalField.carrier)
          (x : Fin n → T.toPointedLocalField.carrier), c ≠ 0 → e ≠ 0 →
          H.loc T.toPointedLocalField ψ ![T.theta, c, e] x =
            H'.loc T.toPointedLocalField ψ ![T.theta, c, e] x) := by
  refine ⟨fun h H H' hH hH' => ?_, fun 𝔇 H H' hH hH' => ?_⟩
  · let γ : LRVpt.Formula (Fin (1 + 1) ⊕ Fin 0) := nonzeroParamE (1 : Fin 2)
    have hγ : γ.IsQF := nonzeroParamE_isQF (1 : Fin 2)
    let f : (b : Fin 1 → VF M) → IFn (settingAtE hc S b) n := fun b =>
      if hb : b 0 ≠ 0 then
        ifnBc (sbox_le (base_subset_settingAtE hc S b) (coord_mem_settingAtE hc S b 0))
          (h.piece (b 0) hb)
      else 0
    have hrep (K : KCCFamily 2 n) (hK : UniformAlmostIntE hc ϖ θ hθ.iVF S h K) :
        ∀ b : Fin 1 → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
          K.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (f b) := by
      intro b hb
      have h1 : Fin.append ![⟨θ, hθ.iVF⟩] b (1 : Fin 2) = b 0 :=
        Fin.append_right ![⟨θ, hθ.iVF⟩] b (0 : Fin 1)
      have hb0 : b 0 ≠ 0 := h1 ▸ (holds_nonzeroParamE_model ϖ _ (1 : Fin 2)).mp hb
      have hsub : ((sbox (fourierSetting hc S) (b 0)).C.base : Set M) ⊆
          (settingAtE hc S b).C.base :=
        sbox_le (base_subset_settingAtE hc S b) (coord_mem_settingAtE hc S b 0)
      have happ : Fin.append ![⟨θ, hθ.iVF⟩] b = ![⟨θ, hθ.iVF⟩, b 0] := by
        funext i; fin_cases i
        · exact Fin.append_left ![⟨θ, hθ.iVF⟩] b (0 : Fin 1)
        · exact Fin.append_right ![⟨θ, hθ.iVF⟩] b (0 : Fin 1)
      rw [happ]
      dsimp only [f]
      rw [dite_eq_left hb0]
      exact representsAt_extBase hsub (hK (b 0) hb0)
    obtain ⟨N, hN⟩ := proposition_3_5_family_indep_E hc D ϖ θ hU hθ S hS γ hγ f H H'
      (hrep H hH) (hrep H' hH')
    refine ⟨N, fun T hT ψ hψ e x he => ?_⟩
    have hγT : T.toPointedLocalField.HoldsAt γ (Fin.append ![T.theta] ![e]) Fin.elim0 := by
      rw [append_one_one, holdsAt_nonzeroParamE_local]
      exact he
    simpa only [append_one_one] using hN T hT ψ hψ ![e] hγT x
  · let γ : LRVpt.Formula (Fin (1 + 2) ⊕ Fin 0) :=
      nonzeroParamE (1 : Fin 3) ⊓ nonzeroParamE (2 : Fin 3)
    have hγ : γ.IsQF := (nonzeroParamE_isQF (1 : Fin 3)).inf (nonzeroParamE_isQF (2 : Fin 3))
    let f : (b : Fin 2 → VF M) → IFn (settingAtE hc S b) n := fun b =>
      if hb : b 0 ≠ 0 ∧ b 1 ≠ 0 then
        ifnBc (sce_le (base_subset_settingAtE hc S b)
          (coord_mem_settingAtE hc S b 0) (coord_mem_settingAtE hc S b 1))
          (𝔇.fam (b 0) (b 1) hb.1 hb.2)
      else 0
    have hrep (K : KCCFamily 3 n) (hK : UniformDistE hc ϖ θ hθ.iVF S 𝔇 K) :
        ∀ b : Fin 2 → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
          K.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (f b) := by
      intro b hb
      have hb' := (holds_inf_iff _ _ _ _).mp hb
      have h1 : Fin.append ![⟨θ, hθ.iVF⟩] b (1 : Fin 3) = b 0 :=
        Fin.append_right ![⟨θ, hθ.iVF⟩] b (0 : Fin 2)
      have h2 : Fin.append ![⟨θ, hθ.iVF⟩] b (2 : Fin 3) = b 1 :=
        Fin.append_right ![⟨θ, hθ.iVF⟩] b (1 : Fin 2)
      have hb0 : b 0 ≠ 0 := h1 ▸ (holds_nonzeroParamE_model ϖ _ (1 : Fin 3)).mp hb'.1
      have hb1 : b 1 ≠ 0 := h2 ▸ (holds_nonzeroParamE_model ϖ _ (2 : Fin 3)).mp hb'.2
      have hsub : ((sce (fourierSetting hc S) (b 0) (b 1)).C.base : Set M) ⊆
          (settingAtE hc S b).C.base :=
        sce_le (base_subset_settingAtE hc S b) (coord_mem_settingAtE hc S b 0)
          (coord_mem_settingAtE hc S b 1)
      have happ : Fin.append ![⟨θ, hθ.iVF⟩] b = ![⟨θ, hθ.iVF⟩, b 0, b 1] := by
        funext i; fin_cases i
        · exact Fin.append_left ![⟨θ, hθ.iVF⟩] b (0 : Fin 1)
        · exact Fin.append_right ![⟨θ, hθ.iVF⟩] b (0 : Fin 2)
        · exact Fin.append_right ![⟨θ, hθ.iVF⟩] b (1 : Fin 2)
      rw [happ]
      dsimp only [f]
      rw [dite_eq_left ⟨hb0, hb1⟩]
      exact representsAt_extBase hsub (hK (b 0) (b 1) hb0 hb1)
    obtain ⟨N, hN⟩ := proposition_3_5_family_indep_E hc D ϖ θ hU hθ S hS γ hγ f H H'
      (hrep H hH) (hrep H' hH')
    refine ⟨N, fun T hT ψ hψ c e x hc0 he => ?_⟩
    have hγT : T.toPointedLocalField.HoldsAt γ (Fin.append ![T.theta] ![c, e]) Fin.elim0 := by
      rw [append_one_two]
      exact (holdsAt_inf_iff _ _ _ _).mpr
        ⟨(holdsAt_nonzeroParamE_local T.toPointedLocalField ![T.theta, c, e] 1).mpr hc0,
         (holdsAt_nonzeroParamE_local T.toPointedLocalField ![T.theta, c, e] 2).mpr he⟩
    simpa only [append_one_two] using hN T hT ψ hψ ![c, e] hγT x

/-! #### Proposition 3.7 (1) over `𝕊_{E,ϖ}` -/

include hU hS in
/-- **Remark 6.1 (1), Proposition 3.7 (1) over `𝕊_{E,ϖ}`**:
for a uniform almost integrable function `h` over `𝕊_{E,ϖ}` with family `H : KCCFamily 2 n`,
there is `N : ℕ` (independent of the roots `ϑ_T` and characters `ψ`) such that for every
`T : RootedLocalField D.P` with `p_T > N` and every `ψ ∈ Ψ_T`, there is a locally constant
function `hT : (Fin n → T) → ℂ` satisfying
```
  hT(x) = H_{T, ψ}(ϑ_T, e, x)   whenever e ∈ T^× and x ∈ 𝔠(0, v_T(e))(T).
``` -/
theorem proposition_3_7_1_E {n : ℕ} (h : AlmostInt (fourierSetting hc S) n)
    (H : KCCFamily 2 n) (hH : UniformAlmostIntE hc ϖ θ hθ.iVF S h H) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ ψ ∈ Psi T.toPointedLocalField.carrier,
        ∃ hT : (Fin n → T.toPointedLocalField.carrier) → ℂ, IsLocallyConstant hT ∧
          ∀ (e : T.toPointedLocalField.carrier) (x : Fin n → T.toPointedLocalField.carrier),
            e ≠ 0 → InBoxL e x → hT x = H.loc T.toPointedLocalField ψ ![T.theta, e] x := by
  obtain ⟨N₁, hCompat⟩ := compatLoc_E hc D ϖ θ hU hθ S hS h H hH
  let S₀ := pointedBaseOf hc ϖ hU S
  let γ : LRVpt.Formula (Fin (1 + 1) ⊕ Fin 0) := nonzeroParamE (1 : Fin 2)
  have hγ : γ.IsQF := nonzeroParamE_isQF (1 : Fin 2)
  let f : (b : Fin 1 → VF M) → IFn (settingAtE hc S b) n := fun b =>
    if hb : b 0 ≠ 0 then
      ifnBc (sbox_le (base_subset_settingAtE hc S b) (coord_mem_settingAtE hc S b 0))
        (h.piece (b 0) hb)
    else 0
  have hrep : ∀ b : Fin 1 → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      H.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) (f b) := by
    intro b hb
    have h1 : Fin.append ![⟨θ, hθ.iVF⟩] b (1 : Fin 2) = b 0 :=
      Fin.append_right ![⟨θ, hθ.iVF⟩] b (0 : Fin 1)
    have hb0 : b 0 ≠ 0 := h1 ▸ (holds_nonzeroParamE_model ϖ _ (1 : Fin 2)).mp hb
    have hsub : ((sbox (fourierSetting hc S) (b 0)).C.base : Set M) ⊆ (settingAtE hc S b).C.base :=
      sbox_le (base_subset_settingAtE hc S b) (coord_mem_settingAtE hc S b 0)
    have happ : Fin.append ![⟨θ, hθ.iVF⟩] b = ![⟨θ, hθ.iVF⟩, b 0] := by
      funext i; fin_cases i
      · exact Fin.append_left ![⟨θ, hθ.iVF⟩] b (0 : Fin 1)
      · exact Fin.append_right ![⟨θ, hθ.iVF⟩] b (0 : Fin 1)
    rw [happ]
    dsimp only [f]
    rw [dite_eq_left hb0]
    exact representsAt_extBase hsub (hH (b 0) hb0)
  obtain ⟨N₂, hSB⟩ := FamilyKCCAux.proposition_3_6_1_family_aux hc ϖ hU S₀
    (pointedBaseOf_base hc ϖ hU S) (rootGuard D.P γ) (rootGuard_isQF D.P hγ)
    (rootConjIFn hc D ϖ θ hU hθ S hS f) H
    (fun c hcG => rootConjIFn_representsAt hc D ϖ θ hU hθ S hS γ f H hrep c hcG)
  refine ⟨max N₁ N₂, fun T hT ψ hψ => ?_⟩
  refine glue_inBoxL_E (fun e => H.loc T.toPointedLocalField ψ ![T.theta, e])
    (hCompat T ((le_max_left _ _).trans_lt hT) ψ hψ) (fun e he => ?_)
  have hG : T.toPointedLocalField.HoldsAt (rootGuard D.P γ) (Fin.append ![T.theta] ![e]) Fin.elim0 :=
    (holdsAt_rootGuard_rooted_iff T γ ![e]).mpr (by
      rw [append_one_one, holdsAt_nonzeroParamE_local]; exact he)
  have hsb := hSB T.toPointedLocalField ((le_max_right _ _).trans_lt hT) ψ hψ
    (Fin.append ![T.theta] ![e]) hG
  rw [append_one_one] at hsb
  exact hsb.1

/-! #### Proposition 3.7 (2) over `𝕊_{E,ϖ}` -/

include hU hS in
/-- **Remark 6.1 (1), Proposition 3.7 (2) over `𝕊_{E,ϖ}`**:
for a uniform distribution `𝔇` over `𝕊_{E,ϖ}` with family `H : KCCFamily 3 n`, there is `N : ℕ`
(independent of the roots `ϑ_T` and characters `ψ`) such that for every
`T : RootedLocalField D.P` with `p_T > N` and every `ψ ∈ Ψ_T`, there is a finitely additive
function `DT` on the open cubes of `T^n` (`CubeAdditive`) satisfying
```
  DT(a, v_T(c)) = H_{T, ψ}(ϑ_T, c, e, a)
```
whenever `c, e ∈ T^×` and `a ∈ 𝔠(0, v_T(e))(T)`. Hence `DT` extends uniquely to a distribution on
`𝒮(T^n)` via `extend_cube_additive`. -/
theorem proposition_3_7_2_E {n : ℕ} (𝔇 : Dist (fourierSetting hc S) n)
    (H : KCCFamily 3 n) (hH : UniformDistE hc ϖ θ hθ.iVF S 𝔇 H) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ ψ ∈ Psi T.toPointedLocalField.carrier,
        ∃ DT : (Fin n → T.toPointedLocalField.carrier) → ℤ → ℂ,
          CubeAdditive T.toPointedLocalField.carrier DT ∧
          ∀ (c e : T.toPointedLocalField.carrier) (a : Fin n → T.toPointedLocalField.carrier),
            c ≠ 0 → e ≠ 0 → InBoxL e a →
            DT a (ordZ T.toPointedLocalField.carrier c) =
              H.loc T.toPointedLocalField ψ ![T.theta, c, e] a := by
  obtain ⟨N₁, hCompat⟩ := distCompatLoc_E hc D ϖ θ hU hθ S hS 𝔇 H hH
  obtain ⟨N₂, hInv⟩ := distInvLoc_E hc D ϖ θ hU hθ S hS 𝔇 H hH
  obtain ⟨N₃, hCoh⟩ := distCohLoc_E hc D ϖ θ hU hθ S hS 𝔇 H hH
  refine ⟨max N₁ (max N₂ N₃), fun T hT ψ hψ => ?_⟩
  let L := T.toPointedLocalField
  have hL1 : N₁ < L.p := (le_max_left _ _).trans_lt hT
  have hL2 : N₂ < L.p := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hT
  have hL3 : N₃ < L.p := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hT
  let cOf (γ : ℤ) : L.carrier := Classical.choose (ordZ_surjective (L := L.carrier) γ)
  have hcOf (γ : ℤ) : cOf γ ≠ 0 := (Classical.choose_spec (ordZ_surjective (L := L.carrier) γ)).1
  have hordOf (γ : ℤ) : ordZ L.carrier (cOf γ) = γ :=
    (Classical.choose_spec (ordZ_surjective (L := L.carrier) γ)).2
  let eOf (a : Fin n → L.carrier) : L.carrier := Classical.choose (exists_inBoxL_E (L := L) a)
  have heOf (a : Fin n → L.carrier) : eOf a ≠ 0 :=
    (Classical.choose_spec (exists_inBoxL_E (L := L) a)).1
  have hboxOf (a : Fin n → L.carrier) : InBoxL (eOf a) a :=
    (Classical.choose_spec (exists_inBoxL_E (L := L) a)).2
  let DT (a : Fin n → L.carrier) (γ : ℤ) : ℂ := H.loc L ψ ![T.theta, cOf γ, eOf a] a
  have hagree : ∀ (c e : L.carrier) (a : Fin n → L.carrier), c ≠ 0 → e ≠ 0 → InBoxL e a →
      DT a (ordZ L.carrier c) = H.loc L ψ ![T.theta, c, e] a := fun c e a hc0 he0 hae =>
    hCompat T hL1 ψ hψ (cOf (ordZ L.carrier c)) c (eOf a) e a
      (hcOf _) hc0 (heOf a) he0 (hordOf _) (hboxOf a) hae
  refine ⟨DT, ⟨?_, ?_⟩, hagree⟩
  · intro a b γ hba
    obtain ⟨e, he0, hae, hbe⟩ := UniformAux.exists_vL_bound_pair L.carrier a b
    have hae' : InBoxL e a := (inBoxL_iff_vL he0 a).mpr hae
    have hbe' : InBoxL e b := (inBoxL_iff_vL he0 b).mpr hbe
    have hba' : b ∈ cube L.carrier a (ordZ L.carrier (cOf γ)) := (hordOf γ).symm ▸ hba
    rw [← hordOf γ, hagree (cOf γ) e a (hcOf γ) he0 hae', hagree (cOf γ) e b (hcOf γ) he0 hbe']
    exact hInv T hL2 ψ hψ (cOf γ) e a b (hcOf γ) he0 hae' hbe' hba'
  · intro a γ γ' hγ s hsub hdis hcov
    let c := cOf γ
    let c' := cOf γ'
    have hc0 : c ≠ 0 := hcOf γ
    have hc'0 : c' ≠ 0 := hcOf γ'
    have hcc' : vL L.carrier c' ≤ vL L.carrier c :=
      (vL_le_iff hc'0 hc0).mpr (by rw [hordOf γ, hordOf γ']; exact hγ)
    obtain ⟨e, he0, hae, hce⟩ := UniformAux.exists_vL_bound_with_rad L.carrier a hc0
    have hae' : InBoxL e a := (inBoxL_iff_vL he0 a).mpr hae
    have hcoh_eq := hCoh T hL3 ψ hψ c c' e a hc0 hc'0 he0 hcc' hce hae'
    have hconst : ∀ b ∈ s, ∀ x ∈ cube L.carrier b γ',
        H.loc L ψ ![T.theta, c', e] x = H.loc L ψ ![T.theta, c', e] b := by
      intro b hbs x hxb
      have hba : b ∈ cube L.carrier a (ordZ L.carrier c) := hordOf γ ▸ hsub b hbs
      have hxa : x ∈ cube L.carrier a (ordZ L.carrier c) :=
        hordOf γ ▸ cube_subset_of_mem_of_le_E (hsub b hbs) hγ hxb
      have hbe' : InBoxL e b :=
        (inBoxL_iff_vL he0 b).mpr (UniformAux.vL_le_of_mem_cube L.carrier hc0 hae hce hba)
      have hxe' : InBoxL e x :=
        (inBoxL_iff_vL he0 x).mpr (UniformAux.vL_le_of_mem_cube L.carrier hc0 hae hce hxa)
      exact (hInv T hL2 ψ hψ c' e b x hc'0 he0 hbe' hxe' (hordOf γ' ▸ hxb)).symm
    have hint_eq := UniformAux.integral_cube_of_partition_const L.carrier a γ γ' hγ s
      hsub hdis hcov (fun x => H.loc L ψ ![T.theta, c', e] x) hconst
    rw [hordOf γ, hordOf γ'] at hcoh_eq
    rw [hint_eq] at hcoh_eq
    have hpos : ((dxMeasure L.carrier n (cube L.carrier 0 γ')).toReal : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (UniformAux.dxMeasure_cube_toReal_pos L.carrier 0 γ').ne'
    have hsum_eq : H.loc L ψ ![T.theta, c, e] a = ∑ b ∈ s, H.loc L ψ ![T.theta, c', e] b :=
      mul_left_cancel₀ hpos hcoh_eq
    rw [← hordOf γ, hagree c e a hc0 he0 hae', hsum_eq]
    refine Finset.sum_congr rfl fun b hbs => ?_
    have hbe' : InBoxL e b :=
      (inBoxL_iff_vL he0 b).mpr
        (UniformAux.vL_le_of_mem_cube L.carrier hc0 hae hce (hordOf γ ▸ hsub b hbs))
    exact (hordOf γ' ▸ hagree c' e b hc'0 he0 hbe').symm

/-! #### Proposition 3.7 (3) over `𝕊_{E,ϖ}` -/

include hU hS in
/-- **Remark 6.1 (1), Proposition 3.7 (3) over `𝕊_{E,ϖ}`**:
(a) the regular distribution `h.dist` of a uniform almost integrable function `h` specializes to
the regular distribution of `h_{T,ψ}` with respect to `dx`;
(b) the Fourier transform `fourierDist 𝔇` of a uniform distribution `𝔇` specializes to the
distributional Fourier transform `φ ↦ 𝔇_{T,ψ}(𝓕_ψ φ)`.
In both parts one cutoff `N` works for all roots `ϑ_T` and characters `ψ ∈ Ψ_T`. -/
theorem proposition_3_7_3_E {n : ℕ} :
    (∀ (h : AlmostInt (fourierSetting hc S) n) (H : KCCFamily 2 n) (Hd : KCCFamily 3 n),
      UniformAlmostIntE hc ϖ θ hθ.iVF S h H → UniformDistE hc ϖ θ hθ.iVF S h.dist Hd →
      ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
        ∀ ψ ∈ Psi T.toPointedLocalField.carrier,
          ∀ (hT : (Fin n → T.toPointedLocalField.carrier) → ℂ),
            (∀ (e : T.toPointedLocalField.carrier) (x : Fin n → T.toPointedLocalField.carrier),
              e ≠ 0 → InBoxL e x → hT x = H.loc T.toPointedLocalField ψ ![T.theta, e] x) →
            ∀ (c e : T.toPointedLocalField.carrier) (a : Fin n → T.toPointedLocalField.carrier),
              c ≠ 0 → e ≠ 0 → InBoxL e a →
              Hd.loc T.toPointedLocalField ψ ![T.theta, c, e] a =
                ∫ x in cube T.toPointedLocalField.carrier a (ordZ T.toPointedLocalField.carrier c),
                  hT x ∂(dxMeasure T.toPointedLocalField.carrier n)) ∧
    (∀ (𝔇 : Dist (fourierSetting hc S) n) (H Hhat : KCCFamily 3 n),
      UniformDistE hc ϖ θ hθ.iVF S 𝔇 H → UniformDistE hc ϖ θ hθ.iVF S (fourierDist 𝔇) Hhat →
      ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
        ∀ (ψ : AddChar T.toPointedLocalField.carrier ℂ)
          (hψ : ψ ∈ Psi T.toPointedLocalField.carrier),
          ∀ (Φ Φhat : schwartzBruhat T.toPointedLocalField.carrier n →ₗ[ℂ] ℂ),
            (∀ (c e : T.toPointedLocalField.carrier) (a : Fin n → T.toPointedLocalField.carrier),
              c ≠ 0 → e ≠ 0 → InBoxL e a →
              Φ ⟨(cube T.toPointedLocalField.carrier a (ordZ T.toPointedLocalField.carrier c)).indicator 1,
                cubeIndicator_mem T.toPointedLocalField.carrier a _⟩ =
                H.loc T.toPointedLocalField ψ ![T.theta, c, e] a) →
            (∀ (c e : T.toPointedLocalField.carrier) (a : Fin n → T.toPointedLocalField.carrier),
              c ≠ 0 → e ≠ 0 → InBoxL e a →
              Φhat ⟨(cube T.toPointedLocalField.carrier a (ordZ T.toPointedLocalField.carrier c)).indicator 1,
                cubeIndicator_mem T.toPointedLocalField.carrier a _⟩ =
                Hhat.loc T.toPointedLocalField ψ ![T.theta, c, e] a) →
            ∀ φ : schwartzBruhat T.toPointedLocalField.carrier n,
              Φhat φ = Φ ⟨fourierDx T.toPointedLocalField.carrier ψ φ,
                fourierDx_mem T.toPointedLocalField.carrier ψ hψ φ⟩) := by
  constructor
  · intro h H Hd hH hHd
    obtain ⟨N, hReg⟩ := regDistLoc_E hc D ϖ θ hU hθ S hS h H Hd hH hHd
    refine ⟨N, fun T hT ψ hψ hT_fn hT_eq c e a hc0 he0 hae => ?_⟩
    let L := T.toPointedLocalField
    let E : L.carrier := if vL L.carrier c ≤ vL L.carrier e then e else c
    have hE0 : E ≠ 0 := by dsimp only [E]; split_ifs <;> assumption
    have heE : vL L.carrier e ≤ vL L.carrier E := by
      dsimp only [E]; split_ifs with hle; exact le_rfl; exact (not_le.mp hle).le
    have hcE : vL L.carrier c ≤ vL L.carrier E := by
      dsimp only [E]; split_ifs with hle; exact hle; exact le_rfl
    have haE_vL : ∀ i, vL L.carrier (a i) ≤ vL L.carrier E := fun i =>
      (((inBoxL_iff_vL he0 a).mp hae) i).trans heE
    have haE : InBoxL E a := (inBoxL_iff_vL hE0 a).mpr haE_vL
    rw [hReg T hT ψ hψ c e E a hc0 he0 hE0 hae haE hcE]
    refine setIntegral_congr_fun (UniformAux.measurableSet_cube L.carrier a (ordZ L.carrier c))
      fun x hx => ?_
    have hxE : InBoxL E x :=
      (inBoxL_iff_vL hE0 x).mpr (UniformAux.vL_le_of_mem_cube L.carrier hc0 haE_vL hcE hx)
    exact (hT_eq E x hE0 hxE).symm
  · intro 𝔇 H Hhat hH hHhat
    obtain ⟨N₁, hFour⟩ := fourierDistLoc_E hc D ϖ θ hU hθ S hS 𝔇 H Hhat hH hHhat
    obtain ⟨N₂, hInv⟩ := distInvLoc_E hc D ϖ θ hU hθ S hS 𝔇 H hH
    refine ⟨max N₁ N₂, fun T hT ψ hψ Φ Φhat hΦ hΦhat => ?_⟩
    let L := T.toPointedLocalField
    have hL1 : N₁ < L.p := (le_max_left _ _).trans_lt hT
    have hL2 : N₂ < L.p := (le_max_right _ _).trans_lt hT
    let Φ_F : schwartzBruhat L.carrier n →ₗ[ℂ] ℂ :=
      { toFun := fun φ => Φ ⟨fourierDx L.carrier ψ φ, fourierDx_mem L.carrier ψ hψ φ⟩
        map_add' := fun φ₁ φ₂ => by
          rw [← map_add]
          congr 1
          apply Subtype.ext
          funext y
          exact UniformAux.fourierDx_add L.carrier ψ hψ φ₁ φ₂ y
        map_smul' := fun c φ => by
          rw [RingHom.id_apply, ← map_smul]
          congr 1
          apply Subtype.ext
          funext y
          exact UniformAux.fourierDx_smul L.carrier ψ c φ y }
    exact UniformAux.linear_eq_of_eq_on_cubeIndicators L.carrier Φhat Φ_F fun a γ hm => by
      obtain ⟨c, hc0, hcγ⟩ := ordZ_surjective (L := L.carrier) γ
      obtain ⟨e, he0, hae⟩ := exists_inBoxL_E (L := L) a
      have hae_vL : ∀ i, vL L.carrier (a i) ≤ vL L.carrier e := (inBoxL_iff_vL he0 a).mp hae
      have hcInv0 : c⁻¹ ≠ 0 := inv_ne_zero hc0
      have heInv0 : e⁻¹ ≠ 0 := inv_ne_zero he0
      let r : L.carrier := if vL L.carrier c⁻¹ ≤ vL L.carrier e⁻¹ then c⁻¹ else e⁻¹
      have hr0 : r ≠ 0 := by dsimp only [r]; split_ifs <;> assumption
      have hrcInv : vL L.carrier r ≤ vL L.carrier c⁻¹ := by
        dsimp only [r]; split_ifs with hle; exact le_rfl; exact (not_le.mp hle).le
      have hreInv : vL L.carrier r ≤ vL L.carrier e⁻¹ := by
        dsimp only [r]; split_ifs with hle; exact hle; exact le_rfl
      have hrc : vL L.carrier r * vL L.carrier c ≤ 1 := by
        calc vL L.carrier r * vL L.carrier c
            ≤ vL L.carrier c⁻¹ * vL L.carrier c := mul_le_mul_of_nonneg_right hrcInv zero_le
          _ = 1 := by rw [map_inv₀, inv_mul_cancel₀ ((vL L.carrier).ne_zero_iff.mpr hc0)]
      have hra : ∀ i, vL L.carrier r * vL L.carrier (a i) ≤ 1 := fun i => by
        calc vL L.carrier r * vL L.carrier (a i)
            ≤ vL L.carrier e⁻¹ * vL L.carrier e := mul_le_mul' hreInv (hae_vL i)
          _ = 1 := by rw [map_inv₀, inv_mul_cancel₀ ((vL L.carrier).ne_zero_iff.mpr he0)]
      subst hcγ
      have hΦhat_eq : Φhat ⟨(cube L.carrier a (ordZ L.carrier c)).indicator 1, hm⟩ =
          Hhat.loc L ψ ![T.theta, c, e] a := hΦhat c e a hc0 he0 hae
      have hFour_eq := hFour T hL1 ψ hψ c e r a hc0 he0 hr0 hae hrc hra
      have hΦF_eq := UniformAux.linear_eval_fourierDx_cubeIndicator L.carrier ψ hψ Φ a hc0 hr0
        hrc hra (fun y => H.loc L ψ ![T.theta, r, c⁻¹] y)
        (fun b hb _ => hΦ r c⁻¹ b hr0 hcInv0 ((inBoxL_iff_vL hcInv0 b).mpr hb))
        (fun b y hb hy hyb =>
          (hInv T hL2 ψ hψ r c⁻¹ b y hr0 hcInv0 ((inBoxL_iff_vL hcInv0 b).mpr hb)
            ((inBoxL_iff_vL hcInv0 y).mpr hy) hyb).symm)
        (fourierDx_mem L.carrier ψ hψ ⟨(cube L.carrier a (ordZ L.carrier c)).indicator 1, hm⟩)
      have hpos : ((dxMeasure L.carrier n (cube L.carrier 0 (ordZ L.carrier r))).toReal : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (UniformAux.dxMeasure_cube_toReal_pos L.carrier 0 _).ne'
      apply mul_left_cancel₀ hpos
      rw [hΦhat_eq, hFour_eq]
      exact hΦF_eq.symm

/-! #### Closure of uniformity and Proposition 3.7 (3) without uniformity hypothesis on outputs -/

omit [CharZero (VF M)] in
/-- **Remark 6.1 (1), §3.4: the regular distribution of a uniform almost integrable function over
`𝕊_{E,ϖ}` is uniform.** -/
theorem uniformDist_dist_E [CharZero (VF M)] {n : ℕ}
    (h : AlmostInt (fourierSetting hc S) n) (H : KCCFamily 2 n)
    (hH : UniformAlmostIntE hc ϖ θ hθ.iVF S h H) :
    ∃ Hd : KCCFamily 3 n, UniformDistE hc ϖ θ hθ.iVF S h.dist Hd :=
  ⟨pieceFamKCCFamilyE (maxPtKCCFamilyE H), fun c e hc0 he =>
    pieceFamKCCFamilyE_representsAt hc ϖ θ hθ.iVF S (maxPtKCCFamilyE H) c e hc0 he
      (h.regPiece c e hc0 he) (maxPtKCCFamilyE_representsAt hc ϖ θ hθ.iVF S h H hH c e hc0 he)⟩

omit [CharZero (VF M)] in
/-- **Remark 6.1 (1), §3.4: the Fourier transform of a uniform distribution over `𝕊_{E,ϖ}` is
uniform.** -/
theorem uniformDist_fourierDist_E [CharZero (VF M)] {n : ℕ}
    (𝔇 : Dist (fourierSetting hc S) n) (H : KCCFamily 3 n)
    (hH : UniformDistE hc ϖ θ hθ.iVF S 𝔇 H) :
    ∃ Hhat : KCCFamily 3 n, UniformDistE hc ϖ θ hθ.iVF S (fourierDist 𝔇) Hhat :=
  ⟨fourierDistKCCFamilyE H, fun c e hc0 he =>
    fourierDistKCCFamilyE_representsAt hc ϖ θ hθ.iVF S 𝔇 H hH c e hc0 he⟩

include hU hS in
/-- **Remark 6.1 (1), Proposition 3.7 (3) over `𝕊_{E,ϖ}`**, with no uniformity hypothesis on the
outputs: the regular distribution of a uniform `h` (resp. the Fourier transform of a uniform `𝔇`)
is uniform and specializes to the regular distribution of `h_{T,ψ}` (resp. to the Fourier
transform of `𝔇_{T,ψ}`), with one bound `N` for all roots `ϑ_T` and characters `ψ ∈ Ψ_T`. -/
theorem proposition_3_7_3_uniform_E {n : ℕ} :
    (∀ (h : AlmostInt (fourierSetting hc S) n) (H : KCCFamily 2 n),
      UniformAlmostIntE hc ϖ θ hθ.iVF S h H →
      ∃ Hd : KCCFamily 3 n, UniformDistE hc ϖ θ hθ.iVF S h.dist Hd ∧
      ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
        ∀ ψ ∈ Psi T.toPointedLocalField.carrier,
          ∀ (hT : (Fin n → T.toPointedLocalField.carrier) → ℂ),
            (∀ (e : T.toPointedLocalField.carrier) (x : Fin n → T.toPointedLocalField.carrier),
              e ≠ 0 → InBoxL e x → hT x = H.loc T.toPointedLocalField ψ ![T.theta, e] x) →
            ∀ (c e : T.toPointedLocalField.carrier) (a : Fin n → T.toPointedLocalField.carrier),
              c ≠ 0 → e ≠ 0 → InBoxL e a →
              Hd.loc T.toPointedLocalField ψ ![T.theta, c, e] a =
                ∫ x in cube T.toPointedLocalField.carrier a (ordZ T.toPointedLocalField.carrier c),
                  hT x ∂(dxMeasure T.toPointedLocalField.carrier n)) ∧
    (∀ (𝔇 : Dist (fourierSetting hc S) n) (H : KCCFamily 3 n),
      UniformDistE hc ϖ θ hθ.iVF S 𝔇 H →
      ∃ Hhat : KCCFamily 3 n, UniformDistE hc ϖ θ hθ.iVF S (fourierDist 𝔇) Hhat ∧
      ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
        ∀ (ψ : AddChar T.toPointedLocalField.carrier ℂ)
          (hψ : ψ ∈ Psi T.toPointedLocalField.carrier),
          ∀ (Φ Φhat : schwartzBruhat T.toPointedLocalField.carrier n →ₗ[ℂ] ℂ),
            (∀ (c e : T.toPointedLocalField.carrier) (a : Fin n → T.toPointedLocalField.carrier),
              c ≠ 0 → e ≠ 0 → InBoxL e a →
              Φ ⟨(cube T.toPointedLocalField.carrier a (ordZ T.toPointedLocalField.carrier c)).indicator 1,
                cubeIndicator_mem T.toPointedLocalField.carrier a _⟩ =
                H.loc T.toPointedLocalField ψ ![T.theta, c, e] a) →
            (∀ (c e : T.toPointedLocalField.carrier) (a : Fin n → T.toPointedLocalField.carrier),
              c ≠ 0 → e ≠ 0 → InBoxL e a →
              Φhat ⟨(cube T.toPointedLocalField.carrier a (ordZ T.toPointedLocalField.carrier c)).indicator 1,
                cubeIndicator_mem T.toPointedLocalField.carrier a _⟩ =
                Hhat.loc T.toPointedLocalField ψ ![T.theta, c, e] a) →
            ∀ φ : schwartzBruhat T.toPointedLocalField.carrier n,
              Φhat φ = Φ ⟨fourierDx T.toPointedLocalField.carrier ψ φ,
                fourierDx_mem T.toPointedLocalField.carrier ψ hψ φ⟩) := by
  refine ⟨fun h H hH => ?_, fun 𝔇 H hH => ?_⟩
  · obtain ⟨Hd, hHd⟩ := uniformDist_dist_E hc D ϖ θ hθ S h H hH
    exact ⟨Hd, hHd, (proposition_3_7_3_E hc D ϖ θ hU hθ S hS).1 h H Hd hH hHd⟩
  · obtain ⟨Hhat, hHhat⟩ := uniformDist_fourierDist_E hc D ϖ θ hθ S 𝔇 H hH
    exact ⟨Hhat, hHhat, (proposition_3_7_3_E hc D ϖ θ hU hθ S hS).2 𝔇 H Hhat hH hHhat⟩

/-! ### Remarks around Proposition 3.7 over `𝕊_{E,ϖ}` -/

omit [CharZero (VF M)] in
/-- **Remark 6.1 (1), §3.4 (zero-function remark over `𝕊_{E,ϖ}`)**:
a single function of the bounded setting on `VF^× × VF^n` over `𝕊_{E,ϖ}` vanishes for `v(e)`
small, and so only describes the zero almost integrable function. -/
theorem almostInt_bounded_family_zero_E {n : ℕ}
    (h : AlmostInt (fourierSetting hc S) n) (G : IFn (fourierSetting hc S) (1 + n))
    (hG : ∀ (U : Setting M) (hSU : ((fourierSetting hc S).C.base : Set M) ⊆ U.C.base)
      (e : VF M) (he : e ≠ 0) (heU : e.val ∈ (U.C.base : Set M))
      (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (U.C.base : Set M))
      (hex : ∀ i, ((Fin.append ![e] x) i).val ∈ (U.C.base : Set M)),
      InBox e x → valAt (ifnBc hSU G) (Fin.append ![e] x) hex = valAt (h.on U hSU e he heU) x hx) :
    ∀ (e : VF M) (he : e ≠ 0), h.piece e he = 0 :=
  almostInt_bounded_family_zero hc S h G hG

include hU hS in
/-- **Remark 6.1 (1), §3.4 (single-box specialization of any almost integrable function over
`𝕊_{E,ϖ}`)**: on one box `e₁ ∈ VF(𝕊_{E,ϖ}) \ {0}`, the restriction of any almost integrable
function `h` over `𝕊_{E,ϖ}` specializes via `locCE` to a Schwartz–Bruhat function, with one
cutoff `N` independent of the roots `ϑ_T` and characters `ψ ∈ Ψ_T`. -/
theorem almostInt_one_box_spec_E {n : ℕ} (h : AlmostInt (fourierSetting hc S) n)
    (e₁ : VF M) (he₁ : e₁ ≠ 0) (he₁S : e₁.val ∈ (S.base : Set M)) :
    ∃ (F : IRep (fourierSetting hc S) n)
      (R : Bounded.Rep (M := M) (S.base : Set M) (1 + n)),
      (Submodule.Quotient.mk F : IFn (fourierSetting hc S) n) =
        h.on (fourierSetting hc S) subset_rfl e₁ he₁ he₁S ∧
      Quotient.mk _ R = F.1 ∧
      ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
        ∀ ψ ∈ Psi T.toPointedLocalField.carrier,
          IsSchwartzBruhat T.toPointedLocalField.carrier (locCE hc ϖ θ hθ.iVF S hS R T ψ) := by
  obtain ⟨F, hF⟩ := Submodule.Quotient.mk_surjective _
    (h.on (fourierSetting hc S) subset_rfl e₁ he₁ he₁S)
  let R := Quotient.out F.1
  have hR : Quotient.mk _ R = F.1 := Quotient.out_eq _
  let S₀ := pointedBaseOf hc ϖ hU S
  obtain ⟨N, hN⟩ := FamilyKCCAux.proposition_3_6_1_family_aux hc ϖ hU S₀
    (pointedBaseOf_base hc ϖ hU S) (rootFormula D.P (Sum.inl (0 : Fin 1)))
    (rootFormula_isQF D.P _)
    (rootConjIFn_one hc D ϖ θ hU hθ S hS (Submodule.Quotient.mk F))
    (repToKCCFamily hc ϖ θ hθ.iVF S hS R)
    (fun c hcRoot => rootConjIFn_one_representsAt hc D ϖ θ hU hθ S hS _ _
      (repToKCCFamily_representsAt hc ϖ θ hθ.iVF S hS F R hR) c hcRoot)
  refine ⟨F, R, hF, hR, N, fun T hT ψ hψ => ?_⟩
  have hsb := hN T.toPointedLocalField hT ψ hψ ![T.theta]
    ((holdsAt_rootFormula_append_iff (p := 0) T.toPointedLocalField D.P ![T.theta] Fin.elim0).mpr
      T.root_eq)
  have heq : (repToKCCFamily hc ϖ θ hθ.iVF S hS R).loc T.toPointedLocalField ψ ![T.theta] =
      locCE hc ϖ θ hθ.iVF S hS R T ψ :=
    funext fun a => repToKCCFamily_loc_eq_locCE hc ϖ θ hθ.iVF S hS R T ψ a
  rwa [heq] at hsb

include hU hS in
/-- **Remark 6.1 (1), §3.4 (bounded-range specialization of any distribution over `𝕊_{E,ϖ}`)**:
on a fixed box `e` and bounded range of radii `[v(c₁), v(c₂)]` with `e, c₁, c₂ ∈ VF(𝕊_{E,ϖ}) \ {0}`,
a representative `R` of a function over `𝕊_{E,ϖ}` supplied by `𝔇.unif` specializes via `locCE`
to a finitely additive cube function (`CubeAdditiveOnRange`), with one cutoff `N` independent of
the roots `ϑ_T` and characters `ψ ∈ Ψ_T` (though `N` may depend on the range). -/
theorem dist_bounded_range_spec_E {n : ℕ} (𝔇 : Dist (fourierSetting hc S) n)
    (e c₁ c₂ : VF M) (he : e ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (heS : e.val ∈ (S.base : Set M)) (hc₁S : c₁.val ∈ (S.base : Set M))
    (hc₂S : c₂.val ∈ (S.base : Set M)) :
    ∃ (eT c₁T c₂T : ∀ T : RootedLocalField D.P, T.toPointedLocalField.carrier),
      IsSpecOfE D.P ϖ θ e eT ∧ IsSpecOfE D.P ϖ θ c₁ c₁T ∧ IsSpecOfE D.P ϖ θ c₂ c₂T ∧
      ∃ (F : IRep (fourierSetting hc S) (1 + n))
        (R : Bounded.Rep (M := M) (S.base : Set M) (1 + (1 + n))),
        (∀ (U : Setting M) (hSU : ((fourierSetting hc S).C.base : Set M) ⊆ U.C.base)
          (c : VF M) (hc0 : c ≠ 0) (hcU : c.val ∈ (U.C.base : Set M))
          (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)),
          Valued.v c₂ ≤ Valued.v c → Valued.v c ≤ Valued.v c₁ → InBox e x →
            valAt (ifnBc hSU (Submodule.Quotient.mk F)) (Fin.append (fun _ : Fin 1 => c) x)
              (append_mem_base (fun _ => hcU) hx) =
            valAt (ifnBc (sce_le hSU hcU (hSU heS)) (𝔇.fam c e hc0 he)) x hx) ∧
        Quotient.mk _ R = F.1 ∧
        ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
          eT T ≠ 0 ∧ c₁T T ≠ 0 ∧ c₂T T ≠ 0 ∧
          ∀ ψ ∈ Psi T.toPointedLocalField.carrier,
            ∃ DT : (Fin n → T.toPointedLocalField.carrier) → ℤ → ℂ,
              CubeAdditiveOnRange T.toPointedLocalField (eT T) (c₁T T) (c₂T T) DT ∧
              ∀ (c : T.toPointedLocalField.carrier), c ≠ 0 →
                vL T.toPointedLocalField.carrier (c₂T T) ≤ vL T.toPointedLocalField.carrier c →
                vL T.toPointedLocalField.carrier c ≤ vL T.toPointedLocalField.carrier (c₁T T) →
                ∀ a, InBoxL (eT T) a →
                  DT a (ordZ T.toPointedLocalField.carrier c) =
                    locCE hc ϖ θ hθ.iVF S hS R T ψ (Fin.append ![c] a) := by
  obtain ⟨eT, heSpec, Ne, hNe⟩ := exists_nonzero_spec_of_mem_E D hc hU hθ S hS e he heS
  obtain ⟨c₁T, h₁Spec, N₁, hN₁⟩ := exists_nonzero_spec_of_mem_E D hc hU hθ S hS c₁ hc₁ hc₁S
  obtain ⟨c₂T, h₂Spec, N₂, hN₂⟩ := exists_nonzero_spec_of_mem_E D hc hU hθ S hS c₂ hc₂ hc₂S
  let E := maxPt c₁ e
  have hE0 : E ≠ 0 := maxPt_ne_zero hc₁ he
  have hES : E.val ∈ (S.base : Set M) := maxPt_mem (T := fourierSetting hc S) hc₁S heS
  obtain ⟨ET, hESpec, NE, hNE⟩ := exists_nonzero_spec_of_mem_E D hc hU hθ S hS E hE0 hES
  obtain ⟨Nbox, hNbox⟩ := localVal_le_of_IsSpecOfE hU hθ heSpec hESpec (le_maxPt_right c₁ e)
  obtain ⟨Nrad, hNrad⟩ := localVal_le_of_IsSpecOfE hU hθ h₁Spec hESpec (le_maxPt_left c₁ e)
  obtain ⟨f, hf⟩ := 𝔇.unif E c₁ c₂ hE0 hc₂ hES hc₁S hc₂S
  obtain ⟨F, hF⟩ := Submodule.Quotient.mk_surjective _ f
  rw [← hF] at hf
  let R := Quotient.out F.1
  have hR : Quotient.mk _ R = F.1 := Quotient.out_eq _
  obtain ⟨Ni, hNi⟩ := dist_bounded_range_inv_E hc D ϖ θ hU hθ S hS 𝔇 E c₁ c₂ hE0 hES
    ET c₁T c₂T hESpec h₁Spec h₂Spec F hf R hR
  obtain ⟨Nc, hNc⟩ := dist_bounded_range_coh_E hc D ϖ θ hU hθ S hS 𝔇 E c₁ c₂ hE0 hES
    ET c₁T c₂T hESpec h₁Spec h₂Spec F hf R hR
  refine ⟨eT, c₁T, c₂T, heSpec, h₁Spec, h₂Spec, F, R, ?_, hR, ?_⟩
  · intro U hSU c hc0 hcU x hx hlo hhi hxbox
    have hxE : InBox E x := fun i => (hxbox i).trans (le_maxPt_right c₁ e)
    exact (hf U hSU c hc0 hcU x hx hlo hhi hxE).trans
      (𝔇.compat U hSU c c E e hc0 hc0 hE0 he hcU hcU (hSU hES) (hSU heS) rfl x hx hxE hxbox)
  · let bounds : Fin 8 → ℕ := ![Ne, N₁, N₂, NE, Nbox, Nrad, Ni, Nc]
    refine ⟨Finset.univ.sup bounds, fun T hT => ?_⟩
    have hlarge (i : Fin 8) : bounds i < T.toPointedLocalField.p :=
      (Finset.le_sup (f := bounds) (Finset.mem_univ i)).trans_lt hT
    have heL := hNe T (hlarge 0)
    have hC₁ := hN₁ T (hlarge 1)
    have hC₂ := hN₂ T (hlarge 2)
    have hEL := hNE T (hlarge 3)
    have hELbox {a : Fin n → T.toPointedLocalField.carrier} (ha : InBoxL (eT T) a) :
        InBoxL (ET T) a :=
      (inBoxL_iff_vL hEL a).mpr fun i =>
        ((inBoxL_iff_vL heL a).mp ha i).trans (hNbox T (hlarge 4))
    refine ⟨heL, hC₁, hC₂, fun ψ hψ => ?_⟩
    have hInv := hNi T (hlarge 6) ψ hψ
    obtain ⟨DT, hDT, hagree⟩ := cubeAdditiveOnRange_of_coh_E T.toPointedLocalField
      (ET T) (c₁T T) (c₂T T) hEL hC₁ hC₂ (hNrad T (hlarge 5))
      (fun c a => locCE hc ϖ θ hθ.iVF S hS R T ψ (Fin.append ![c] a))
      (fun c d hc0 hd0 hord hlo hhi a ha => by
        have hv : vL T.toPointedLocalField.carrier c = vL T.toPointedLocalField.carrier d :=
          le_antisymm ((vL_le_iff hc0 hd0).mpr hord.ge) ((vL_le_iff hd0 hc0).mpr hord.le)
        exact hInv c d a a hEL hc0 hd0 hlo hhi hv ha ha
          (by
            rw [UniformAux.cube_mem_iff_vL_lt _ a hc0 a]
            intro i
            rw [sub_self, map_zero]
            exact zero_lt_iff.mpr ((vL T.toPointedLocalField.carrier).ne_zero_iff.mpr hc0)))
      (fun c hc0 hlo hhi a b ha hb hba => hInv c c a b hEL hc0 hc0 hlo hhi rfl ha hb hba)
      (fun c c' hc0 hc'0 hlo hcc hhi hce a ha =>
        hNc T (hlarge 7) ψ hψ c c' a hc0 hc'0 hEL hlo hcc hhi hce ha)
    refine ⟨DT, ⟨?_, ?_⟩, ?_⟩
    · intro a b γ hlo hhi ha hb hba
      exact hDT.1 a b γ hlo hhi (hELbox ha) (hELbox hb) hba
    · intro a γ γ' hlo hcc hhi ha s hsub hdis hcov
      exact hDT.2 a γ γ' hlo hcc hhi (hELbox ha) s hsub hdis hcov
    · intro c hc0 hlo hhi a ha
      exact hagree c hc0 hlo hhi a (hELbox ha)

include hU hS in
/-- **Remark 6.1 (1), §3.4 (regular distribution of an almost integrable function on a bounded
range over `𝕊_{E,ϖ}`)**:
if `R₁` represents `h_{e₁}` over `𝕊_{E,ϖ}` and `R` represents a function of `(c, x)` over
`𝕊_{E,ϖ}` agreeing with `(h.dist)_{c, e₁}` for `v(c₂) ≤ v(c) ≤ v(c₁)` (where `v(c₁) ≤ v(e₁)`),
then for `p_T > N` (independent of the roots `ϑ_T` and characters `ψ`, though `N` may depend on
the range), `locCE R T ψ (c, a)` equals the integral of `locCE R₁ T ψ` over `𝔬(a, v_T(c))`. -/
theorem almostInt_bounded_range_dist_E {n : ℕ} (h : AlmostInt (fourierSetting hc S) n)
    (e₁ c₁ c₂ : VF M) (he₁ : e₁ ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (he₁S : e₁.val ∈ (S.base : Set M)) (hc₁S : c₁.val ∈ (S.base : Set M))
    (hc₂S : c₂.val ∈ (S.base : Set M))
    (hce : Valued.v c₁ ≤ Valued.v e₁)
    (F₁ : IRep (fourierSetting hc S) n) (R₁ : Bounded.Rep (M := M) (S.base : Set M) (1 + n))
    (hF₁ : (Submodule.Quotient.mk F₁ : IFn (fourierSetting hc S) n) =
      h.on (fourierSetting hc S) subset_rfl e₁ he₁ he₁S)
    (hR₁ : Quotient.mk _ R₁ = F₁.1)
    (F : IRep (fourierSetting hc S) (1 + n))
    (R : Bounded.Rep (M := M) (S.base : Set M) (1 + (1 + n)))
    (hR : Quotient.mk _ R = F.1)
    (hF : ∀ (U : Setting M) (hSU : ((fourierSetting hc S).C.base : Set M) ⊆ U.C.base)
      (c : VF M) (hc0 : c ≠ 0) (hcU : c.val ∈ (U.C.base : Set M))
      (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)),
      Valued.v c₂ ≤ Valued.v c → Valued.v c ≤ Valued.v c₁ → InBox e₁ x →
        valAt (ifnBc hSU (Submodule.Quotient.mk F)) (Fin.append (fun _ : Fin 1 => c) x)
          (append_mem_base (fun _ => hcU) hx) =
        valAt (ifnBc (sce_le hSU hcU (hSU he₁S)) (h.dist.fam c e₁ hc0 he₁)) x hx)
    (e₁T c₁T c₂T : ∀ T : RootedLocalField D.P, T.toPointedLocalField.carrier)
    (he₁T : IsSpecOfE D.P ϖ θ e₁ e₁T) (hc₁T : IsSpecOfE D.P ϖ θ c₁ c₁T)
    (hc₂T : IsSpecOfE D.P ϖ θ c₂ c₂T) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ ψ ∈ Psi T.toPointedLocalField.carrier, ∀ c : T.toPointedLocalField.carrier, c ≠ 0 →
        vL T.toPointedLocalField.carrier (c₂T T) ≤ vL T.toPointedLocalField.carrier c →
        vL T.toPointedLocalField.carrier c ≤ vL T.toPointedLocalField.carrier (c₁T T) →
        ∀ a : Fin n → T.toPointedLocalField.carrier, InBoxL (e₁T T) a →
          locCE hc ϖ θ hθ.iVF S hS R T ψ (Fin.append ![c] a) =
            ∫ x in cube T.toPointedLocalField.carrier a (ordZ T.toPointedLocalField.carrier c),
              locCE hc ϖ θ hθ.iVF S hS R₁ T ψ x
                ∂(dxMeasure T.toPointedLocalField.carrier n) := by
  have _ := hc₁; have _ := hc₂; have _ := hc₁S; have _ := hc₂S
  obtain ⟨Ne0, hNe0⟩ := nonzero_of_IsSpecOfE hU hθ he₁ he₁T
  obtain ⟨φe, hφe, hφeM, hφeL⟩ := he₁T
  obtain ⟨φ₁, hφ₁, hφ₁M, hφ₁L⟩ := hc₁T
  obtain ⟨φ₂, hφ₂, hφ₂M, hφ₂L⟩ := hc₂T
  let p := 4 + n
  let iθ : Fin (1 + p) := Fin.castAdd p (0 : Fin 1)
  let ic : Fin (1 + p) := Fin.natAdd 1 (Fin.castAdd n (0 : Fin 4))
  let ie : Fin (1 + p) := Fin.natAdd 1 (Fin.castAdd n (1 : Fin 4))
  let ic₁ : Fin (1 + p) := Fin.natAdd 1 (Fin.castAdd n (2 : Fin 4))
  let ic₂ : Fin (1 + p) := Fin.natAdd 1 (Fin.castAdd n (3 : Fin 4))
  let ia : Fin n → Fin (1 + p) := fun j => Fin.natAdd 1 (Fin.natAdd 4 j)
  let γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0) :=
    placeSpecE φe ie ⊓ placeSpecE φ₁ ic₁ ⊓ placeSpecE φ₂ ic₂ ⊓
      nonzeroParamE ic ⊓ leValParamE ic₂ ic ⊓ leValParamE ic ic₁ ⊓ inBoxParamsE ie ia
  have hγ : γ.IsQF :=
    ((((((placeSpecE_isQF hφe ie).inf (placeSpecE_isQF hφ₁ ic₁)).inf
      (placeSpecE_isQF hφ₂ ic₂)).inf (nonzeroParamE_isQF ic)).inf
      (leValParamE_isQF ic₂ ic)).inf (leValParamE_isQF ic ic₁)).inf (inBoxParamsE_isQF ie ia)
  let α : LRVpt.Formula (Fin ((1 + p) + n) ⊕ Fin 0) :=
    inBallParamsE (fun j => Fin.castAdd n (ia j)) (Fin.natAdd (1 + p)) (Fin.castAdd n ic)
  have hα : α.IsQF := inBallParamsE_isQF _ _ _
  let H₁ : KCCFamily 1 n := repToKCCFamily hc ϖ θ hθ.iVF S hS (n := n) R₁
  have hH₁_rep : H₁.RepresentsAt hc ϖ ![⟨θ, hθ.iVF⟩] (fourierSetting hc S) (Submodule.Quotient.mk F₁) :=
    repToKCCFamily_representsAt hc ϖ θ hθ.iVF S hS F₁ R₁ hR₁
  let HR : KCCFamily 1 (1 + n) := repToKCCFamily hc ϖ θ hθ.iVF S hS (n := 1 + n) R
  have hHR_rep : HR.RepresentsAt hc ϖ ![⟨θ, hθ.iVF⟩] (fourierSetting hc S) (Submodule.Quotient.mk F) :=
    repToKCCFamily_representsAt hc ϖ θ hθ.iVF S hS F R hR
  let F_int : KCCFamily (1 + p) n := (H₁.relabel ![iθ]).restrictBall ia ic
  let G_val : KCCFamily (1 + p) 0 :=
    (HR.sliceParam (n := 0)).relabel (Fin.append ![iθ] (Fin.append ![ic] ia))
  let f : (b : Fin p → VF M) → IFn (settingAtE hc S b) n := fun b =>
    if hb : b (Fin.castAdd n 0) ≠ 0 then
      mulIFn (settingAtE hc S b) n
        (indBall (settingAtE hc S b) (fun j => b (Fin.natAdd 4 j)) (b (Fin.castAdd n 0))
          hb (fun j => coord_mem_settingAtE hc S b _) (coord_mem_settingAtE hc S b _))
        (ifnBc (base_subset_settingAtE hc S b) (Submodule.Quotient.mk F₁))
    else 0
  let g : (b : Fin p → VF M) → IFn (settingAtE hc S b) 0 := fun b =>
    kccToIFn0 (settingAtE hc S b)
      (valAt (ifnBc (base_subset_settingAtE hc S b) (Submodule.Quotient.mk F))
        (Fin.append ![b (Fin.castAdd n 0)] (fun j => b (Fin.natAdd 4 j)))
        (append_mem_base (fun j => by rw [Fin.eq_zero j]; exact coord_mem_settingAtE hc S b _)
          (fun j => coord_mem_settingAtE hc S b _)))
  have hγ_model (b : Fin p → VF M) (hb : Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b))) :
      b (Fin.castAdd n 0) ≠ 0 ∧
      Valued.v c₂ ≤ Valued.v (b (Fin.castAdd n 0)) ∧
      Valued.v (b (Fin.castAdd n 0)) ≤ Valued.v c₁ ∧
      InBox e₁ (fun j => b (Fin.natAdd 4 j)) := by
    have ⟨h6, hbox⟩ := (holds_inf_iff _ _ _ _).mp hb
    have ⟨h5, hhi⟩ := (holds_inf_iff _ _ _ _).mp h6
    have ⟨h4, hlo⟩ := (holds_inf_iff _ _ _ _).mp h5
    have ⟨h3, hc0⟩ := (holds_inf_iff _ _ _ _).mp h4
    have ⟨h2, hp2⟩ := (holds_inf_iff _ _ _ _).mp h3
    have ⟨hpe, hp1⟩ := (holds_inf_iff _ _ _ _).mp h2
    have h0 : Fin.append ![⟨θ, hθ.iVF⟩] b 0 = ⟨θ, hθ.iVF⟩ :=
      Fin.append_left ![⟨θ, hθ.iVF⟩] b (0 : Fin 1)
    have heq : b (Fin.castAdd n 1) = e₁ :=
      (hφeM _).mp (by
        have h := (holds_placeSpecE_model ϖ φe ie (Fin.append ![⟨θ, hθ.iVF⟩] b)).mp hpe
        rw [h0] at h
        simpa [ie, Fin.append_right] using h)
    have hc₁eq : b (Fin.castAdd n 2) = c₁ :=
      (hφ₁M _).mp (by
        have h := (holds_placeSpecE_model ϖ φ₁ ic₁ (Fin.append ![⟨θ, hθ.iVF⟩] b)).mp hp1
        rw [h0] at h
        simpa [ic₁, Fin.append_right] using h)
    have hc₂eq : b (Fin.castAdd n 3) = c₂ :=
      (hφ₂M _).mp (by
        have h := (holds_placeSpecE_model ϖ φ₂ ic₂ (Fin.append ![⟨θ, hθ.iVF⟩] b)).mp hp2
        rw [h0] at h
        simpa [ic₂, Fin.append_right] using h)
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [ic, holds_nonzeroParamE_model, Fin.append_right] using hc0
    · simpa [ic₂, ic, hc₂eq, holds_leValParamE_model, Fin.append_right] using hlo
    · simpa [ic, ic₁, hc₁eq, holds_leValParamE_model, Fin.append_right] using hhi
    · simpa [ie, ia, heq, holds_inBoxParamsE_model, Function.comp_def, Fin.append_right] using hbox
  obtain ⟨N₀, hN₀⟩ := proposition_3_5_5_family_integral_E hc D ϖ θ hU hθ S hS γ hγ α hα f
    (fun b hb => by
      obtain ⟨hc0, _, _, _⟩ := hγ_model b hb
      dsimp only [f]
      rw [dite_eq_left hc0]
      have hset : {x : Fin n → VF M | Holds ϖ α (vfAssign (Fin.append (Fin.append ![⟨θ, hθ.iVF⟩] b) x))} =
          {x : Fin n → VF M | ∀ j, Valued.v (x j - b (Fin.natAdd 4 j)) < Valued.v (b (Fin.castAdd n 0))} := by
        ext x
        simp only [Set.mem_ofPred_eq, α, holds_inBallParamsE_model, Fin.append_left,
          Fin.append_right, ia, ic]
      rw [hset]
      exact mulIFn_indBall_mem_ifnAKCC _ _ hc0 _ _ _)
    g
    (fun b hb => by
      obtain ⟨hc0, hlo, hhi, hbox⟩ := hγ_model b hb
      dsimp only [f, g]
      rw [dite_eq_left hc0, integralIFn_kccToIFn0,
        valAt_append_singleton_eq _ _ _ (coord_mem_settingAtE hc S b _)
          (fun j => coord_mem_settingAtE hc S b _),
        hF (settingAtE hc S b) (base_subset_settingAtE hc S b)
          (b (Fin.castAdd n 0)) hc0 (coord_mem_settingAtE hc S b _)
          (fun j => b (Fin.natAdd 4 j)) (fun j => coord_mem_settingAtE hc S b _) hlo hhi hbox]
      have hon : h.on (settingAtE hc S b) (base_subset_settingAtE hc S b) e₁ he₁
          (base_subset_settingAtE hc S b he₁S) =
          ifnBc (base_subset_settingAtE hc S b) (Submodule.Quotient.mk F₁) := by
        rw [hF₁]
        unfold AlmostInt.on
        rw [FourierSection5.Bdd.ifnBc_ifnBc]
      rw [← hon]
      exact UniformAux.almostInt_val_dist_anyBox h (settingAtE hc S b) (base_subset_settingAtE hc S b)
        (fun j => b (Fin.natAdd 4 j)) (fun j => coord_mem_settingAtE hc S b _)
        (b (Fin.castAdd n 0)) e₁ e₁ hc0 he₁ he₁ (coord_mem_settingAtE hc S b _)
        (base_subset_settingAtE hc S b he₁S) (base_subset_settingAtE hc S b he₁S)
        hbox hbox (hhi.trans hce))
    F_int G_val
    (fun b hb => by
      obtain ⟨hc0, _, _, _⟩ := hγ_model b hb
      dsimp only [f, F_int]
      rw [dite_eq_left hc0]
      have h1 : (H₁.relabel ![iθ]).RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b)
          (settingAtE hc S b) (ifnBc (base_subset_settingAtE hc S b) (Submodule.Quotient.mk F₁)) := by
        apply KCCFamily.relabel_representsAt
        have hcomp : Fin.append ![⟨θ, hθ.iVF⟩] b ∘ ![iθ] = ![⟨θ, hθ.iVF⟩] := by
          funext u; rw [Fin.eq_zero u]; simp [iθ, Fin.append_left]
        rw [hcomp]
        exact representsAt_extBase (base_subset_settingAtE hc S b) hH₁_rep
      have hr := KCCFamily.restrictBall_representsAt hc ϖ _ ia ic
        (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) _
        (by simpa [ic, Fin.append_right] using hc0)
        (fun j => by simpa [ia, Fin.append_right] using coord_mem_settingAtE hc S b (Fin.natAdd 4 j))
        (by simpa [ic, Fin.append_right] using coord_mem_settingAtE hc S b (Fin.castAdd n 0)) h1
      have ha_eq : Fin.append ![⟨θ, hθ.iVF⟩] b ∘ ia = fun j => b (Fin.natAdd 4 j) := by
        funext j; simp [ia, Fin.append_right]
      have hc_eq : Fin.append ![⟨θ, hθ.iVF⟩] b ic = b (Fin.castAdd n 0) := by
        simp [ic, Fin.append_right]
      simpa only [ha_eq, hc_eq] using hr)
    (fun b _ => by
      dsimp only [g, G_val]
      apply KCCFamily.relabel_representsAt
      have hcomp : Fin.append ![⟨θ, hθ.iVF⟩] b ∘ Fin.append ![iθ] (Fin.append ![ic] ia) =
          Fin.append ![⟨θ, hθ.iVF⟩] (Fin.append ![b (Fin.castAdd n 0)] (fun j => b (Fin.natAdd 4 j))) := by
        funext u
        refine Fin.addCases (fun j => ?_) (fun j => ?_) u
        · rw [Fin.eq_zero j]; simp [iθ, Fin.append_left]
        · refine Fin.addCases (fun l => ?_) (fun l => ?_) j
          · rw [Fin.eq_zero l]; simp [ic, Fin.append_left, Fin.append_right]
          · simp [ia, Fin.append_right]
      rw [hcomp]
      exact HR.evalAt_representsAt hc ϖ ![⟨θ, hθ.iVF⟩] (base_subset_settingAtE hc S b)
        (Submodule.Quotient.mk F) hHR_rep
        (Fin.append ![b (Fin.castAdd n 0)] (fun j => b (Fin.natAdd 4 j)))
        (append_mem_base (fun j => by rw [Fin.eq_zero j]; exact coord_mem_settingAtE hc S b _)
          (fun j => coord_mem_settingAtE hc S b _)))
  obtain ⟨N₁, hN₁⟩ := (eventually_largePE_iff _).mp (hφeL.and (hφ₁L.and hφ₂L))
  refine ⟨max Ne0 (max N₀ N₁), fun T hT ψ hψ c hc0 hc₂L hc₁L a hae => ?_⟩
  have he0T : e₁T T ≠ 0 := hNe0 T ((le_max_left _ _).trans_lt hT)
  obtain ⟨heL, h₁L, h₂L⟩ := hN₁ T (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hT)
  let b : Fin p → T.toPointedLocalField.carrier := Fin.append ![c, e₁T T, c₁T T, c₂T T] a
  have h0T : Fin.append ![T.theta] b 0 = T.theta :=
    Fin.append_left ![T.theta] b (0 : Fin 1)
  have hγT : T.toPointedLocalField.HoldsAt γ (Fin.append ![T.theta] b) Fin.elim0 := by
    refine (holdsAt_inf_iff _ _ _ _).mpr ⟨(holdsAt_inf_iff _ _ _ _).mpr ⟨(holdsAt_inf_iff _ _ _ _).mpr ⟨
      (holdsAt_inf_iff _ _ _ _).mpr ⟨(holdsAt_inf_iff _ _ _ _).mpr ⟨(holdsAt_inf_iff _ _ _ _).mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩,
      ?_⟩, ?_⟩, ?_⟩
    · rw [holdsAt_placeSpecE_local, h0T]
      simpa [b, ie, Fin.append_right, Fin.append_left] using (heL (e₁T T)).mpr rfl
    · rw [holdsAt_placeSpecE_local, h0T]
      simpa [b, ic₁, Fin.append_right, Fin.append_left] using (h₁L (c₁T T)).mpr rfl
    · rw [holdsAt_placeSpecE_local, h0T]
      simpa [b, ic₂, Fin.append_right, Fin.append_left] using (h₂L (c₂T T)).mpr rfl
    · rw [holdsAt_nonzeroParamE_local]; simpa [b, ic, Fin.append_right, Fin.append_left] using hc0
    · rw [holdsAt_leValParamE_local]; simpa [b, ic₂, ic, Fin.append_right, Fin.append_left] using hc₂L
    · rw [holdsAt_leValParamE_local]; simpa [b, ic, ic₁, Fin.append_right, Fin.append_left] using hc₁L
    · rw [holdsAt_inBoxParamsE_local _ _ _ _ (by simpa [b, ie, Fin.append_right, Fin.append_left] using he0T)]
      simpa [b, ie, ia, Function.comp_def, Fin.append_right, Fin.append_left] using hae
  have hint := hN₀ T (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hT) ψ hψ b hγT
  have hLHS : G_val.loc T.toPointedLocalField ψ (Fin.append ![T.theta] b) Fin.elim0 =
      locCE hc ϖ θ hθ.iVF S hS R T ψ (Fin.append ![c] a) := by
    dsimp only [G_val]
    rw [KCCFamily.relabel_loc]
    have hcomp : Fin.append ![T.theta] b ∘ Fin.append ![iθ] (Fin.append ![ic] ia) =
        Fin.append ![T.theta] (Fin.append ![c] a) := by
      funext u
      refine Fin.addCases (fun j => ?_) (fun j => ?_) u
      · rw [Fin.eq_zero j]; simp [iθ, Fin.append_left]
      · refine Fin.addCases (fun l => ?_) (fun l => ?_) j
        · rw [Fin.eq_zero l]; simp [b, ic, Fin.append_left, Fin.append_right]
        · simp [b, ia, Fin.append_right]
    rw [hcomp, KCCFamily.sliceParam_loc, append_elim0 (Fin.append ![c] a) Fin.elim0,
      repToKCCFamily_loc_eq_locCE]
  have hset : {x : Fin n → T.toPointedLocalField.carrier |
      T.toPointedLocalField.HoldsAt α (Fin.append (Fin.append ![T.theta] b) x) Fin.elim0} =
      cube T.toPointedLocalField.carrier a (ordZ T.toPointedLocalField.carrier c) := by
    ext x
    simp only [Set.mem_ofPred_eq, α]
    rw [holdsAt_inBallParamsE_local _ _ _ _ _
      (by simpa [b, ic, Fin.append_left, Fin.append_right] using hc0)]
    have hc1 : Fin.append (Fin.append ![T.theta] b) x (Fin.castAdd n ic) = c := by
      simp [b, ic, Fin.append_left, Fin.append_right]
    have ha1 : Fin.append (Fin.append ![T.theta] b) x ∘ (fun j => Fin.castAdd n (ia j)) = a := by
      funext j; simp [b, ia, Fin.append_left, Fin.append_right]
    have hx1 : Fin.append (Fin.append ![T.theta] b) x ∘ Fin.natAdd (1 + p) = x := by
      funext j; simp [Fin.append_right]
    rw [hc1, ha1, hx1]
  rw [hLHS, hset] at hint
  rw [hint]
  refine setIntegral_congr_fun (UniformAux.measurableSet_cube _ _ _) fun x hx => ?_
  dsimp only [F_int, H₁]
  have ha1 : Fin.append ![T.theta] b ∘ ia = a := by funext j; simp [b, ia, Fin.append_right]
  have hc1 : Fin.append ![T.theta] b ic = c := by simp [b, ic, Fin.append_right, Fin.append_left]
  rw [KCCFamily.restrictBall_loc _ _ _ _ _ _ _ (by rw [hc1]; exact hc0) (by rw [ha1, hc1]; exact hx),
    KCCFamily.relabel_loc]
  have hcomp : Fin.append ![T.theta] b ∘ ![iθ] = ![T.theta] := by
    funext u; rw [Fin.eq_zero u]; simp [iθ, Fin.append_left]
  rw [hcomp, repToKCCFamily_loc_eq_locCE]

include hU hS in
omit [CharZero (VF M)] in
/-- **Remark 6.1 (1), §3.4 (`exp_b` restricted to boxes is uniform over `𝕊_{E,ϖ}`)**:
for `b : Fin n → VF(𝕊_{E,ϖ})`, the character `exp_b` restricted to boxes
(`expAlmostInt (fourierSetting hc S) b hb`) is uniform over `𝕊_{E,ϖ}`, represented by a
quantifier-free formula `A(ϑ, e; d, x)` defining `v(d - b · x) > 0 ∧ ∀ i, v(xᵢ) ≥ v(e)` with
zero differential form (`expFamilyE A hq`). -/
theorem exp_uniform_E {n : ℕ} (b : Fin n → VF M) (hb : ∀ i, (b i).val ∈ (S.base : Set M)) :
    ∃ (A : LRVpt.Formula (ExpVarsE n)) (hq : A.IsQF),
      (∀ (e d : VF M) (x : Fin n → VF M),
        Holds ϖ A (Sum.elim (vfAssign ![⟨θ, hθ.iVF⟩, e])
            (Sum.elim (fun j => (Fin.append ![d] x j).val) Fin.elim0)) ↔
          d - ∑ i, b i * x i ∈ mmSet ∧ InBox e x) ∧
      UniformAlmostIntE hc ϖ θ hθ.iVF S (expAlmostInt (fourierSetting hc S) b hb)
        (expFamilyE A hq) := by
  obtain ⟨A, hq, hA⟩ := exists_expCodeE D hc hU hθ b (fun i => hS ▸ hb i)
  refine ⟨A, hq, ?_, fun e he => expPieceE_representsAt hc ϖ θ hθ.iVF S b hb A hq hA e he⟩
  intro e d x
  simpa only [Fin.append_left, Fin.append_right, Function.comp_def, Matrix.cons_val_zero]
    using hA e (Fin.append ![d] x)

include hU hS in
/-- **Remark 6.1 (1), §3.4 (distributions built from `exp_b` are uniform over `𝕊_{E,ϖ}`)**:
for `b : Fin n → VF(𝕊_{E,ϖ})`, the regular distribution of `exp_b` restricted to boxes
(`expAlmostInt`) and its Fourier transform are both uniform over `𝕊_{E,ϖ}`. -/
theorem exp_dist_uniform_E {n : ℕ} (b : Fin n → VF M) (hb : ∀ i, (b i).val ∈ (S.base : Set M)) :
    (∃ Hd : KCCFamily 3 n,
      UniformDistE hc ϖ θ hθ.iVF S (expAlmostInt (fourierSetting hc S) b hb).dist Hd) ∧
    ∃ Hhat : KCCFamily 3 n,
      UniformDistE hc ϖ θ hθ.iVF S
        (FourierSection5.Bdd.fourierDist (expAlmostInt (fourierSetting hc S) b hb).dist) Hhat := by
  obtain ⟨A, hq, -, hA⟩ := exp_uniform_E hc D ϖ θ hU hθ S hS b hb
  obtain ⟨Hd, hHd⟩ := uniformDist_dist_E hc D ϖ θ hθ S _ _ hA
  exact ⟨⟨Hd, hHd⟩, uniformDist_fourierDist_E hc D ϖ θ hθ S _ Hd hHd⟩

end Proposition37E

/-! ### Bundled statements for Remark 6.1 (1), §3.4 and Proposition 3.7 -/

/-- **Remark 6.1 (1), remarks around Proposition 3.7 over `𝕊_{E,ϖ}`**:
one bounded function on `VF^× × VF^n` describes only the zero almost integrable function;
for a non-uniform almost integrable function or distribution, specialization applies on each
fixed box and bounded range of radii over `𝕊_{E,ϖ}` (with `N` depending on the range, but
independent of the roots `ϑ_T` and characters `ψ`); and the characters `exp_b` restricted to
boxes, together with the distributions built from them, are uniform over `𝕊_{E,ϖ}`. -/
theorem proposition_3_7_remarks_E :
    (type_of% @almostInt_bounded_family_zero_E) ∧
    (type_of% @almostInt_one_box_spec_E) ∧
    (type_of% @dist_bounded_range_spec_E) ∧
    (type_of% @almostInt_bounded_range_dist_E) ∧
    (type_of% @exp_uniform_E) ∧
    (type_of% @exp_dist_uniform_E) :=
  ⟨@almostInt_bounded_family_zero_E, @almostInt_one_box_spec_E, @dist_bounded_range_spec_E,
   @almostInt_bounded_range_dist_E, @exp_uniform_E, @exp_dist_uniform_E⟩

/-- **Remark 6.1 (1), Proposition 3.7 over `𝕊_{E,ϖ}`** (bundled):
Proposition 3.7 (1)–(3) over `𝕊_{E,ϖ}`, the extension of finitely additive functions on cubes
to distributions (`extend_cube_additive`), independence of the uniform family witness
(`proposition_3_7_witness_indep_E`), closure of uniformity under regular distributions and
Fourier transforms (`uniformDist_dist_E`, `uniformDist_fourierDist_E`), Proposition 3.7 (3)
without uniformity hypotheses on outputs (`proposition_3_7_3_uniform_E`), and the surrounding
remarks (`proposition_3_7_remarks_E`). -/
theorem proposition_3_7_E :
    (type_of% @proposition_3_7_1_E) ∧
    (type_of% @proposition_3_7_2_E) ∧
    (type_of% @proposition_3_7_3_E) ∧
    (type_of% @extend_cube_additive) ∧
    (type_of% @proposition_3_7_witness_indep_E) ∧
    (type_of% @proposition_3_7_3_uniform_E) ∧
    (type_of% @uniformDist_dist_E) ∧
    (type_of% @uniformDist_fourierDist_E) ∧
    (type_of% @proposition_3_7_remarks_E) :=
  ⟨@proposition_3_7_1_E, @proposition_3_7_2_E, @proposition_3_7_3_E, @extend_cube_additive,
   @proposition_3_7_witness_indep_E, @proposition_3_7_3_uniform_E, @uniformDist_dist_E,
   @uniformDist_fourierDist_E, @proposition_3_7_remarks_E⟩

end SpecializingHK.PaperIII.Section6
