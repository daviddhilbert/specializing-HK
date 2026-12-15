import SpecializingHK.PaperIII.Section6.Uniform61
import SpecializingHK.PaperIII.Section6.Schwartz61
import SpecializingHK.PaperIII.Section3.AfterProp37Fourier

/-!
# Paper III, Remark 6.1 (1), §3.4: the Fourier transform of a distribution on a bounded range over `𝕊_{E,ϖ}`

Remark 6.1 (1) (`\label{rem:numfield}`) extends Section 3 to the number-field base
`𝕊_{E,ϖ} = dcl(ϑ, ϖ)` and the rooted local fields `T ∈ 𝔏_E` (`RootedLocalField D.P`) with one
residue-characteristic bound `N` independent of the choice of roots `ϑ_T` and characters
`ψ ∈ Ψ_T`. This file gives the number-field-base version of the Fourier half of Proposition 3.7 (3)
and the paragraph after it:

> "For an almost integrable function or a distribution that is not uniform, the argument applies to
> the restriction to each bounded range of boxes and radii, but the bound `N` may depend on the
> range."

For a distribution `𝔇` over `𝕊_{E,ϖ}` (not necessarily uniform) and a bounded range given by
nonzero base points `e, c₁, c₂ ∈ VF(𝕊_{E,ϖ})` (the box `|x| ≤ |e|` and radii between `v(c₁)` and
`v(c₂)`, matching `dist_bounded_range_spec_E`), the Fourier transform of the indicator of any open
cube `𝔬(a, v_T(c))` of the range is supported in the dual box `|y| ≤ |c₂|⁻¹` and constant on open
cubes of radius `v_T(r₀)`, where `r₀ = fr c₁ e` has `|r₀| = min(|c₁|⁻¹, |e|⁻¹)`. Thus
`fourierDist 𝔇` on the range `(e, c₁, c₂)` specializes via `locCE` to the Fourier transform of the
specialization of `𝔇` on the dual bounded range `(c₂⁻¹, c₂⁻¹, r₀)`:

* `fourierDist_bounded_range_fourier_E`: given representatives of `fourierDist 𝔇` on `(e, c₁, c₂)`
  and of `𝔇` on `(c₂⁻¹, c₂⁻¹, fr c₁ e)`, for `p_T > N` (one bound `N` for all roots `ϑ_T` and
  characters `ψ ∈ Ψ_T`, depending on the range and representatives), `locCE Rhat T ψ (c, a)` equals
  the sum over any partition of the dual box into cubes of radius `v_T(r₀T)` of
  `𝓕_ψ(𝟙_{𝔬(a, v_T(c))})` against `locCE R T ψ (r₀T, ·)`.
* `fourierDist_bounded_range_spec_E`: the paper-facing bounded-range form (matching
  `dist_bounded_range_spec_E` and Section 3's `fourierDist_bounded_range_spec`), producing
  specializations via `IsSpecOfE`, cube-additive functions `DhatT` on `(eT, c₁T, c₂T)` and `DT` on
  the dual range `((c₂T)⁻¹, (c₂T)⁻¹, r₀T)`, and identifying `DhatT` on each cube of the range with
  the value of `DT` (via its unique linear extension on `schwartzOnRange` and on every finite
  linear combination of cubes of the dual range) on the Fourier transform of the cube's indicator.
* `fourierDist_bounded_range_linear_E`: when `|c₂| ≤ |c₁| ≤ |e|` (so the cubes of the range lie
  inside the box `|x| ≤ |e|`), the unique linear extensions `T_Dhat` on `schwartzOnRange T eT c₂T`
  and `T_D` on `schwartzOnRange T (c₂T)⁻¹ r₀T` satisfy `T_Dhat φ = T_D (𝓕_ψ φ)` for every `φ` in
  the range, with one bound `N` independent of the roots `ϑ_T` and characters `ψ ∈ Ψ_T`.

As in `Uniform61`, no literature hypothesis is required: `S` is taken as a `PaperBase M` with
`S.base = rootBase hc ϖ θ`, and the transfer steps reduce to Section 3's family theorems over
`pointedBaseOf` with the root `ϑ` as parameter `0`.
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
open SpecializingHK.PaperII.Section5 (Psi IsSchwartzBruhat schwartzBruhat cube dot)
open SpecializingHK.PaperIII.Section3

/-! ### Local-field Fourier helpers on a bounded range -/

section LocalRangeE

private theorem cube_symm_E {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {n : ℕ} {a b : Fin n → K} {γ : ℤ}
    (h : b ∈ cube K a γ) : a ∈ cube K b γ := by
  obtain ⟨c, hc0, hcγ⟩ := ordZ_surjective (L := K) γ
  subst hcγ
  rw [UniformAux.cube_mem_iff_vL_lt K a hc0] at h
  rw [UniformAux.cube_mem_iff_vL_lt K b hc0]
  intro i
  rw [← neg_sub, Valuation.map_neg]
  exact h i

private theorem fourierDx_finset_sum_E {n : ℕ} {α : Type} (L : PointedLocalField)
    (ψ : AddChar L.carrier ℂ) (hψ : ψ ∈ Psi L.carrier)
    (t : Finset α) (f : α → schwartzBruhat L.carrier n) (y : Fin n → L.carrier) :
    fourierDx L.carrier ψ (∑ b ∈ t, f b : schwartzBruhat L.carrier n).1 y =
      ∑ b ∈ t, fourierDx L.carrier ψ (f b).1 y := by
  induction t using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty, ZeroMemClass.coe_zero, fourierDx, Pi.zero_apply, zero_mul,
      integral_zero]
  | insert b t hbt ih =>
    rw [Finset.sum_insert hbt, Finset.sum_insert hbt,
      UniformAux.fourierDx_add L.carrier ψ hψ (f b) (∑ a ∈ t, f a) y, ih]

private theorem integrableOn_psi_cube_E {n : ℕ} (L : PointedLocalField)
    (ψ : AddChar L.carrier ℂ) (hψ : ψ ∈ Psi L.carrier)
    (a b : Fin n → L.carrier) (γ : ℤ) :
    IntegrableOn (fun x : Fin n → L.carrier => ψ (dot L.carrier x b))
      (cube L.carrier a γ) (dxMeasure L.carrier n) := by
  obtain ⟨e, he, hbe, _⟩ := UniformAux.exists_vL_bound_pair L.carrier b (0 : Fin n → L.carrier)
  let γ' : ℤ := max γ (ordZ L.carrier e⁻¹)
  have hle : γ ≤ γ' := le_max_left _ _
  obtain ⟨r, hr, hrγ'⟩ := ordZ_surjective (L := L.carrier) γ'
  have hrb : ∀ i, vL L.carrier r * vL L.carrier (b i) ≤ 1 := by
    intro i
    have hre : vL L.carrier r ≤ vL L.carrier e⁻¹ :=
      (vL_le_iff hr (inv_ne_zero he)).mpr (by rw [hrγ']; exact le_max_right _ _)
    calc vL L.carrier r * vL L.carrier (b i)
        ≤ vL L.carrier e⁻¹ * vL L.carrier e := mul_le_mul' hre (hbe i)
      _ = 1 := by rw [map_inv₀, inv_mul_cancel₀ ((vL L.carrier).ne_zero_iff.mpr he)]
  obtain ⟨s, hsub, _, hcov⟩ := UniformAux.exists_cube_partition L.carrier a hle
  have hunion : cube L.carrier a γ = ⋃ u ∈ s, cube L.carrier u γ' := by
    ext x
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · exact hcov x
    · rintro ⟨u, hus, hxu⟩
      exact cube_subset_of_mem_of_le_E (hsub u hus) hle hxu
  have hconst (u : Fin n → L.carrier) (x : Fin n → L.carrier) (hx : x ∈ cube L.carrier u γ') :
      ψ (dot L.carrier x b) = ψ (dot L.carrier u b) := by
    have hxu : ∀ i, vL L.carrier (x i - u i) < vL L.carrier r :=
      (UniformAux.cube_mem_iff_vL_lt L.carrier u hr x).mp (hrγ'.symm ▸ hx)
    have hdiff : dot L.carrier x b - dot L.carrier u b ∈ maxIdeal L.carrier := by
      change vL L.carrier (dot L.carrier x b - dot L.carrier u b) < 1
      have hsum : dot L.carrier x b - dot L.carrier u b = ∑ i : Fin n, (x i - u i) * b i := by
        unfold dot
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsum]
      refine Valuation.map_sum_lt (vL L.carrier) one_ne_zero fun i _ => ?_
      rw [map_mul]
      by_cases hbi : b i = 0
      · rw [hbi, map_zero, mul_zero]; exact zero_lt_one
      · have hpos : (0 : _) < vL L.carrier (b i) :=
          zero_lt_iff.mpr ((vL L.carrier).ne_zero_iff.mpr hbi)
        calc vL L.carrier (x i - u i) * vL L.carrier (b i)
            < vL L.carrier r * vL L.carrier (b i) := mul_lt_mul_of_pos_right (hxu i) hpos
          _ ≤ 1 := hrb i
    rw [show dot L.carrier x b = dot L.carrier u b + (dot L.carrier x b - dot L.carrier u b) by ring,
      AddChar.map_add_eq_mul, hψ.1 _ hdiff, mul_one]
  rw [hunion]
  refine integrableOn_finset_iUnion.mpr fun u _ => ?_
  exact (integrableOn_const (UniformAux.dxMeasure_cube_ne_top L.carrier u γ')).congr_fun
    (fun x hx => (hconst u x hx).symm) (UniformAux.measurableSet_cube L.carrier u γ')

/-- Integrating the Fourier transform of a function `h` supported in the dual box `|y| ≤ |c₂|⁻¹`
and constant on cubes of radius `v_L(r₀)` over a cube `𝔬(a, v_L(c))` of the range `(e, c₁, c₂)`
produces `dx(𝔬(0, v_L(r₀)))` times the finite sum of `𝓕_ψ(𝟙_{𝔬(a, v_L(c))})` against `h` over any
partition of the dual box into cubes of radius `v_L(r₀)`. -/
private theorem integral_cube_fourierDx_of_dual_range_E {n : ℕ} (L : PointedLocalField)
    (ψ : AddChar L.carrier ℂ) (hψ : ψ ∈ Psi L.carrier)
    {e c₁ c₂ r₀ c : L.carrier} (he : e ≠ 0) (hc₂ : c₂ ≠ 0)
    (hr₀ : r₀ ≠ 0) (hc : c ≠ 0)
    (hc₂c : vL L.carrier c₂ ≤ vL L.carrier c) (hcc₁ : vL L.carrier c ≤ vL L.carrier c₁)
    (hr₀c₁ : vL L.carrier r₀ ≤ vL L.carrier c₁⁻¹) (hr₀e : vL L.carrier r₀ ≤ vL L.carrier e⁻¹)
    {a : Fin n → L.carrier} (ha : InBoxL e a)
    (h : (Fin n → L.carrier) → ℂ)
    (hsupp : ∀ y, ¬ InBoxL c₂⁻¹ y → h y = 0)
    (hconst : ∀ b y, InBoxL c₂⁻¹ b → InBoxL c₂⁻¹ y → y ∈ cube L.carrier b (ordZ L.carrier r₀) →
      h y = h b)
    (s : Finset (Fin n → L.carrier))
    (hsub : ∀ b ∈ s, b ∈ cube L.carrier 0 (ordZ L.carrier c₂⁻¹ - 1))
    (hdis : ∀ b ∈ s, ∀ b' ∈ s, b' ∈ cube L.carrier b (ordZ L.carrier r₀) → b = b')
    (hcov : ∀ y ∈ cube L.carrier 0 (ordZ L.carrier c₂⁻¹ - 1),
      ∃ b ∈ s, y ∈ cube L.carrier b (ordZ L.carrier r₀)) :
    ∫ x in cube L.carrier a (ordZ L.carrier c), fourierDx L.carrier ψ h x ∂(dxMeasure L.carrier n) =
      ((dxMeasure L.carrier n (cube L.carrier 0 (ordZ L.carrier r₀))).toReal : ℂ) *
        ∑ b ∈ s, fourierDx L.carrier ψ ((cube L.carrier a (ordZ L.carrier c)).indicator 1) b * h b := by
  have hc₂Inv : c₂⁻¹ ≠ 0 := inv_ne_zero hc₂
  have h₁₂Inv : vL L.carrier c₁⁻¹ ≤ vL L.carrier c₂⁻¹ := by
    rw [map_inv₀, map_inv₀]
    exact inv_anti₀ (zero_lt_iff.mpr ((vL L.carrier).ne_zero_iff.mpr hc₂)) (hc₂c.trans hcc₁)
  have hr₀c₂Inv : vL L.carrier r₀ ≤ vL L.carrier c₂⁻¹ := hr₀c₁.trans h₁₂Inv
  have hord : ordZ L.carrier c₂⁻¹ - 1 ≤ ordZ L.carrier r₀ := by
    have hle : ordZ L.carrier c₂⁻¹ ≤ ordZ L.carrier r₀ := (vL_le_iff hr₀ hc₂Inv).mp hr₀c₂Inv
    omega
  have hbox_eq : cube L.carrier (0 : Fin n → L.carrier) (ordZ L.carrier c₂⁻¹ - 1) =
      {y : Fin n → L.carrier | ∀ i, vL L.carrier (y i) ≤ vL L.carrier c₂⁻¹} :=
    UniformAux.cube_zero_sub_one_eq_box L.carrier hc₂Inv
  have h_decomp : h = fun y => ∑ b ∈ s, h b * (cube L.carrier b (ordZ L.carrier r₀)).indicator 1 y := by
    funext y
    by_cases hy : InBoxL c₂⁻¹ y
    · have hy0 : y ∈ cube L.carrier 0 (ordZ L.carrier c₂⁻¹ - 1) := by
        rw [hbox_eq]; exact (inBoxL_iff_vL hc₂Inv y).mp hy
      obtain ⟨b, hbs, hyb⟩ := hcov y hy0
      have hbBox : InBoxL c₂⁻¹ b := by
        have hb0 := hsub b hbs; rw [hbox_eq] at hb0
        exact (inBoxL_iff_vL hc₂Inv b).mpr hb0
      rw [Finset.sum_eq_single b]
      · rw [Set.indicator_of_mem hyb, Pi.one_apply, mul_one]
        exact hconst b y hbBox hy hyb
      · intro b' hb' hne
        have hyb' : y ∉ cube L.carrier b' (ordZ L.carrier r₀) := by
          intro hmem
          have hbb' : b ∈ cube L.carrier b' (ordZ L.carrier r₀) :=
            cube_subset_of_mem_of_le_E hmem le_rfl (cube_symm_E hyb)
          exact hne (hdis b' hb' b hbs hbb')
        rw [Set.indicator_of_notMem hyb', mul_zero]
      · intro hn; exact (hn hbs).elim
    · rw [hsupp y hy]
      symm
      refine Finset.sum_eq_zero fun b hbs => ?_
      have hyb : y ∉ cube L.carrier b (ordZ L.carrier r₀) := by
        intro hmem
        have hy0 := cube_subset_of_mem_of_le_E (hsub b hbs) hord hmem
        rw [hbox_eq] at hy0
        exact hy ((inBoxL_iff_vL hc₂Inv y).mpr hy0)
      rw [Set.indicator_of_notMem hyb, mul_zero]
  have hf_eq : ∀ x, fourierDx L.carrier ψ h x =
      ∑ b ∈ s, h b * fourierDx L.carrier ψ ((cube L.carrier b (ordZ L.carrier r₀)).indicator 1) x := by
    intro x
    let g : schwartzBruhat L.carrier n :=
      ∑ b ∈ s, h b • ⟨(cube L.carrier b (ordZ L.carrier r₀)).indicator 1, cubeIndicator_mem L.carrier b _⟩
    have hg : g.1 = h := by
      rw [h_decomp]
      funext y
      simp only [g, Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    conv_lhs => rw [← hg]
    rw [fourierDx_finset_sum_E L ψ hψ]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact UniformAux.fourierDx_smul L.carrier ψ (h b) ⟨_, cubeIndicator_mem L.carrier b _⟩ x
  have hcr₀Inv : vL L.carrier c ≤ vL L.carrier r₀⁻¹ := by
    have hpos : (0 : _) < vL L.carrier r₀ := zero_lt_iff.mpr ((vL L.carrier).ne_zero_iff.mpr hr₀)
    have h1 : vL L.carrier c₁ ≤ vL L.carrier r₀⁻¹ := by
      rw [map_inv₀]
      have h := inv_anti₀ hpos hr₀c₁
      rwa [map_inv₀, inv_inv] at h
    exact hcc₁.trans h1
  have har₀Inv : ∀ i, vL L.carrier (a i) ≤ vL L.carrier r₀⁻¹ := fun i => by
    have hpos : (0 : _) < vL L.carrier r₀ := zero_lt_iff.mpr ((vL L.carrier).ne_zero_iff.mpr hr₀)
    have h1 : vL L.carrier e ≤ vL L.carrier r₀⁻¹ := by
      rw [map_inv₀]
      have h := inv_anti₀ hpos hr₀e
      rwa [map_inv₀, inv_inv] at h
    exact (((inBoxL_iff_vL he a).mp ha) i).trans h1
  have hterm_eq : ∀ b ∈ s, ∀ x ∈ cube L.carrier a (ordZ L.carrier c),
      h b * fourierDx L.carrier ψ ((cube L.carrier b (ordZ L.carrier r₀)).indicator 1) x =
        (h b * ((dxMeasure L.carrier n (cube L.carrier 0 (ordZ L.carrier r₀))).toReal : ℂ)) *
          ψ (dot L.carrier x b) := by
    intro b _ x hx
    have hxr₀ : ∀ i, vL L.carrier (x i) ≤ vL L.carrier r₀⁻¹ :=
      UniformAux.vL_le_of_mem_cube L.carrier hc har₀Inv hcr₀Inv hx
    rw [UniformAux.fourierDx_cubeIndicator_eq L.carrier ψ hψ b hr₀ x,
      ite_eq_left_iff.mpr (fun hn => absurd hxr₀ hn)]
    have hdot : dot L.carrier b x = dot L.carrier x b := by
      unfold dot
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hdot]
    ring
  have hint_term (b : Fin n → L.carrier) (hb : b ∈ s) :
      IntegrableOn (fun x => h b *
          fourierDx L.carrier ψ ((cube L.carrier b (ordZ L.carrier r₀)).indicator 1) x)
        (cube L.carrier a (ordZ L.carrier c)) (dxMeasure L.carrier n) :=
    IntegrableOn.congr_fun ((integrableOn_psi_cube_E L ψ hψ a b (ordZ L.carrier c)).const_mul _)
      (fun x hx => (hterm_eq b hb x hx).symm) (UniformAux.measurableSet_cube L.carrier a _)
  have hmeas := UniformAux.measurableSet_cube L.carrier a (ordZ L.carrier c)
  rw [setIntegral_congr_fun hmeas (fun x _ => hf_eq x),
    integral_finsetSum s hint_term, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [setIntegral_congr_fun hmeas (hterm_eq b hb), integral_const_mul]
  have hind : ∫ x in cube L.carrier a (ordZ L.carrier c), ψ (dot L.carrier x b) ∂(dxMeasure L.carrier n) =
      fourierDx L.carrier ψ ((cube L.carrier a (ordZ L.carrier c)).indicator 1) b := by
    rw [← integral_indicator hmeas]
    unfold fourierDx
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ cube L.carrier a (ordZ L.carrier c) <;> simp [hx]
  rw [hind]
  ring

end LocalRangeE

/-! ### Element-specialization and `locCE` transfer helpers -/

section TransferE

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (D : PrimitivePolynomial) (ϖ θ : M)
  (hU : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ D.P θ)
  (S : PaperBase M) (hS : S.base = rootBase hc ϖ θ)

include hc hU hθ hS in
omit [CharZero (VF M)] in
private theorem isSpecOfE_inv {a : VF M} (ha0 : a ≠ 0) (haS : a.val ∈ (S.base : Set M))
    {aT : ∀ T : RootedLocalField D.P, T.toPointedLocalField.carrier}
    (haT : IsSpecOfE D.P ϖ θ a aT) :
    IsSpecOfE D.P ϖ θ a⁻¹ (fun T => (aT T)⁻¹) := by
  have hinvS : (a⁻¹).val ∈ (S.base : Set M) := base_inv (S := fourierSetting hc S) haS
  obtain ⟨bT, hbT⟩ := exists_isSpecOfE D hc hU hθ a⁻¹ (hS ▸ hinvS)
  obtain ⟨φ, hφ, hφM, hφL⟩ := haT
  obtain ⟨ψ, hψ, hψM, hψL⟩ := hbT
  let χ : LRVpt.Formula (Fin (1 + 2) ⊕ Fin 0) :=
    (placeSpecE φ 1 ⊓ placeSpecE ψ 2).imp (mulEqOneParamE 1 2)
  have hχ : χ.IsQF := ((placeSpecE_isQF hφ 1).inf (placeSpecE_isQF hψ 2)).imp
    (mulEqOneParamE_isQF 1 2)
  have hM (x : Fin 2 → VF M) : Holds ϖ χ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] x)) := by
    rw [Holds, Formula.realize_imp, Formula.realize_inf]
    rintro ⟨h1, h2⟩
    have h0 : Fin.append ![⟨θ, hθ.iVF⟩] x (0 : Fin 3) = ⟨θ, hθ.iVF⟩ :=
      Fin.append_left ![⟨θ, hθ.iVF⟩] x (0 : Fin 1)
    have hx0 : Fin.append ![⟨θ, hθ.iVF⟩] x (1 : Fin 3) = x 0 :=
      Fin.append_right ![⟨θ, hθ.iVF⟩] x (0 : Fin 2)
    have hx1 : Fin.append ![⟨θ, hθ.iVF⟩] x (2 : Fin 3) = x 1 :=
      Fin.append_right ![⟨θ, hθ.iVF⟩] x (1 : Fin 2)
    have hxa : x 0 = a := (hφM (x 0)).mp (by
      have h := (holds_placeSpecE_model ϖ φ 1 (Fin.append ![⟨θ, hθ.iVF⟩] x)).mp h1
      rwa [h0, hx0] at h)
    have hxb : x 1 = a⁻¹ := (hψM (x 1)).mp (by
      have h := (holds_placeSpecE_model ϖ ψ 2 (Fin.append ![⟨θ, hθ.iVF⟩] x)).mp h2
      rwa [h0, hx1] at h)
    apply (holds_mulEqOneParamE_model ϖ (Fin.append ![⟨θ, hθ.iVF⟩] x) 1 2).mpr
    rw [hx0, hx1, hxa, hxb, mul_inv_cancel₀ ha0]
  have hEv := eventually_holds_vf_E hU hθ χ hχ hM
  refine ⟨ψ, hψ, hψM, ?_⟩
  filter_upwards [hEv, hφL, hψL] with T hχT hφT hψT y
  have h1 := hχT ![aT T, bT T]
  dsimp only [χ] at h1
  rw [PointedLocalField.HoldsAt, Holds, Formula.realize_imp, Formula.realize_inf] at h1
  have h0T : Fin.append ![T.theta] ![aT T, bT T] (0 : Fin 3) = T.theta :=
    Fin.append_left ![T.theta] ![aT T, bT T] (0 : Fin 1)
  have h1T : Fin.append ![T.theta] ![aT T, bT T] (1 : Fin 3) = aT T :=
    Fin.append_right ![T.theta] ![aT T, bT T] (0 : Fin 2)
  have h2T : Fin.append ![T.theta] ![aT T, bT T] (2 : Fin 3) = bT T :=
    Fin.append_right ![T.theta] ![aT T, bT T] (1 : Fin 2)
  have ha1 : T.toPointedLocalField.HoldsAt (placeSpecE φ 1)
      (Fin.append ![T.theta] ![aT T, bT T]) Fin.elim0 := by
    rw [holdsAt_placeSpecE_local, h0T, h1T]; exact (hφT (aT T)).mpr rfl
  have hb1 : T.toPointedLocalField.HoldsAt (placeSpecE ψ 2)
      (Fin.append ![T.theta] ![aT T, bT T]) Fin.elim0 := by
    rw [holdsAt_placeSpecE_local, h0T, h2T]; exact (hψT (bT T)).mpr rfl
  have hmul : aT T * bT T = 1 := by
    have h := (holdsAt_mulEqOneParamE_local T.toPointedLocalField
      (Fin.append ![T.theta] ![aT T, bT T]) 1 2).mp (h1 ⟨ha1, hb1⟩)
    rwa [h1T, h2T] at h
  rw [← eq_inv_of_mul_eq_one_right hmul]
  exact hψT y

include hU hθ in
omit [CharZero (VF M)] in
private theorem localVal_lt_of_IsSpecOfE {a b : VF M}
    {aT bT : ∀ T : RootedLocalField D.P, T.toPointedLocalField.carrier}
    (ha : IsSpecOfE D.P ϖ θ a aT) (hb : IsSpecOfE D.P ϖ θ b bT)
    (hab : Valued.v a < Valued.v b) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      vL T.toPointedLocalField.carrier (aT T) < vL T.toPointedLocalField.carrier (bT T) := by
  obtain ⟨φ, hφ, hφM, hφL⟩ := ha
  obtain ⟨ψ, hψ, hψM, hψL⟩ := hb
  let χ : LRVpt.Formula (Fin (1 + 2) ⊕ Fin 0) :=
    (placeSpecE φ 1 ⊓ placeSpecE ψ 2).imp (∼ (leValParamE 2 1))
  have hχ : χ.IsQF := ((placeSpecE_isQF hφ 1).inf (placeSpecE_isQF hψ 2)).imp
    (leValParamE_isQF 2 1).not
  have hM (x : Fin 2 → VF M) : Holds ϖ χ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] x)) := by
    rw [Holds, Formula.realize_imp, Formula.realize_inf]
    rintro ⟨h1, h2⟩
    have h0 : Fin.append ![⟨θ, hθ.iVF⟩] x (0 : Fin 3) = ⟨θ, hθ.iVF⟩ :=
      Fin.append_left ![⟨θ, hθ.iVF⟩] x (0 : Fin 1)
    have hx0 : Fin.append ![⟨θ, hθ.iVF⟩] x (1 : Fin 3) = x 0 :=
      Fin.append_right ![⟨θ, hθ.iVF⟩] x (0 : Fin 2)
    have hx1 : Fin.append ![⟨θ, hθ.iVF⟩] x (2 : Fin 3) = x 1 :=
      Fin.append_right ![⟨θ, hθ.iVF⟩] x (1 : Fin 2)
    have hxa : x 0 = a := (hφM (x 0)).mp (by
      have h := (holds_placeSpecE_model ϖ φ 1 (Fin.append ![⟨θ, hθ.iVF⟩] x)).mp h1
      rwa [h0, hx0] at h)
    have hxb : x 1 = b := (hψM (x 1)).mp (by
      have h := (holds_placeSpecE_model ϖ ψ 2 (Fin.append ![⟨θ, hθ.iVF⟩] x)).mp h2
      rwa [h0, hx1] at h)
    rw [Formula.realize_not]
    intro hle
    have h := (holds_leValParamE_model ϖ (Fin.append ![⟨θ, hθ.iVF⟩] x) 2 1).mp hle
    rw [hx0, hx1, hxa, hxb] at h
    exact not_le_of_gt hab h
  have hEv := eventually_holds_vf_E hU hθ χ hχ hM
  obtain ⟨N, hN⟩ := (eventually_largePE_iff _).mp (hEv.and (hφL.and hψL))
  refine ⟨N, fun T hT => ?_⟩
  obtain ⟨hχT, hφT, hψT⟩ := hN T hT
  have h1 := hχT ![aT T, bT T]
  dsimp only [χ] at h1
  rw [PointedLocalField.HoldsAt, Holds, Formula.realize_imp, Formula.realize_inf] at h1
  have h0T : Fin.append ![T.theta] ![aT T, bT T] (0 : Fin 3) = T.theta :=
    Fin.append_left ![T.theta] ![aT T, bT T] (0 : Fin 1)
  have h1T : Fin.append ![T.theta] ![aT T, bT T] (1 : Fin 3) = aT T :=
    Fin.append_right ![T.theta] ![aT T, bT T] (0 : Fin 2)
  have h2T : Fin.append ![T.theta] ![aT T, bT T] (2 : Fin 3) = bT T :=
    Fin.append_right ![T.theta] ![aT T, bT T] (1 : Fin 2)
  have ha1 : T.toPointedLocalField.HoldsAt (placeSpecE φ 1)
      (Fin.append ![T.theta] ![aT T, bT T]) Fin.elim0 := by
    rw [holdsAt_placeSpecE_local, h0T, h1T]; exact (hφT (aT T)).mpr rfl
  have hb1 : T.toPointedLocalField.HoldsAt (placeSpecE ψ 2)
      (Fin.append ![T.theta] ![aT T, bT T]) Fin.elim0 := by
    rw [holdsAt_placeSpecE_local, h0T, h2T]; exact (hψT (bT T)).mpr rfl
  have hnot := h1 ⟨ha1, hb1⟩
  rw [Formula.realize_not] at hnot
  refine lt_of_not_ge fun hle => hnot ?_
  have h := (holdsAt_leValParamE_local T.toPointedLocalField
    (Fin.append ![T.theta] ![aT T, bT T]) 2 1).mpr
  rw [h1T, h2T] at h
  exact h hle

include hU hS in
/-- If two functions `F₁, F₂` over `𝕊_{E,ϖ}` (represented by `R₁, R₂`) take equal `valAt` values at
selected coordinates `x₁, x₂` whenever `(ϑ, b)` satisfies a quantifier-free formula `γ`, then their
local specializations `locCE R₁` and `locCE R₂` agree at `(b ∘ x₁, b ∘ x₂)` whenever `γ` holds at
`(ϑ_T, b)`, for `p_T` large (uniformly in the roots `ϑ_T` and characters `ψ ∈ Ψ_T`). -/
private theorem locCE_eq_on_qf_E {p m₁ m₂ : ℕ}
    (γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0)) (hγ : γ.IsQF)
    (F₁ : IRep (fourierSetting hc S) m₁)
    (R₁ : Bounded.Rep (M := M) (S.base : Set M) (1 + m₁))
    (hR₁ : Quotient.mk _ R₁ = F₁.1)
    (F₂ : IRep (fourierSetting hc S) m₂)
    (R₂ : Bounded.Rep (M := M) (S.base : Set M) (1 + m₂))
    (hR₂ : Quotient.mk _ R₂ = F₂.1)
    (x₁ : Fin m₁ → Fin p) (x₂ : Fin m₂ → Fin p)
    (heq : ∀ b : Fin p → VF M, Holds ϖ γ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] b)) →
      valAt (ifnBc (base_subset_settingAtE hc S b) (Submodule.Quotient.mk F₁))
          (b ∘ x₁) (fun i => coord_mem_settingAtE hc S b (x₁ i)) =
        valAt (ifnBc (base_subset_settingAtE hc S b) (Submodule.Quotient.mk F₂))
          (b ∘ x₂) (fun i => coord_mem_settingAtE hc S b (x₂ i))) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ ψ ∈ Psi T.toPointedLocalField.carrier, ∀ b : Fin p → T.toPointedLocalField.carrier,
        T.toPointedLocalField.HoldsAt γ (Fin.append ![T.theta] b) Fin.elim0 →
        locCE hc ϖ θ hθ.iVF S hS R₁ T ψ (b ∘ x₁) =
          locCE hc ϖ θ hθ.iVF S hS R₂ T ψ (b ∘ x₂) := by
  let iθ : Fin (1 + p) := Fin.castAdd p (0 : Fin 1)
  let HR₁ : KCCFamily 1 m₁ := repToKCCFamily hc ϖ θ hθ.iVF S hS R₁
  let HR₂ : KCCFamily 1 m₂ := repToKCCFamily hc ϖ θ hθ.iVF S hS R₂
  have hHR₁ : HR₁.RepresentsAt hc ϖ ![⟨θ, hθ.iVF⟩] (fourierSetting hc S) (Submodule.Quotient.mk F₁) :=
    repToKCCFamily_representsAt hc ϖ θ hθ.iVF S hS F₁ R₁ hR₁
  have hHR₂ : HR₂.RepresentsAt hc ϖ ![⟨θ, hθ.iVF⟩] (fourierSetting hc S) (Submodule.Quotient.mk F₂) :=
    repToKCCFamily_representsAt hc ϖ θ hθ.iVF S hS F₂ R₂ hR₂
  let H₁ : KCCFamily (1 + p) 0 :=
    (HR₁.sliceParam (n := 0)).relabel (Fin.append ![iθ] (fun j => Fin.natAdd 1 (x₁ j)))
  let H₂ : KCCFamily (1 + p) 0 :=
    (HR₂.sliceParam (n := 0)).relabel (Fin.append ![iθ] (fun j => Fin.natAdd 1 (x₂ j)))
  let f : (b : Fin p → VF M) → IFn (settingAtE hc S b) 0 := fun b =>
    kccToIFn0 (settingAtE hc S b)
      (valAt (ifnBc (base_subset_settingAtE hc S b) (Submodule.Quotient.mk F₁))
        (b ∘ x₁) (fun i => coord_mem_settingAtE hc S b (x₁ i)))
  have hrep {m : ℕ} (F : IRep (fourierSetting hc S) m)
      (R : Bounded.Rep (M := M) (S.base : Set M) (1 + m))
      (hHR : (repToKCCFamily hc ϖ θ hθ.iVF S hS R).RepresentsAt hc ϖ ![⟨θ, hθ.iVF⟩]
        (fourierSetting hc S) (Submodule.Quotient.mk F))
      (idx : Fin m → Fin p) (b : Fin p → VF M) :
      (((repToKCCFamily hc ϖ θ hθ.iVF S hS R).sliceParam (n := 0)).relabel
          (Fin.append ![iθ] (fun j => Fin.natAdd 1 (idx j)))).RepresentsAt
        hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b)
        (kccToIFn0 (settingAtE hc S b)
          (valAt (ifnBc (base_subset_settingAtE hc S b) (Submodule.Quotient.mk F))
            (b ∘ idx) (fun i => coord_mem_settingAtE hc S b (idx i)))) := by
    apply KCCFamily.relabel_representsAt
    have hcomp : Fin.append ![⟨θ, hθ.iVF⟩] b ∘
        Fin.append ![iθ] (fun j => Fin.natAdd 1 (idx j)) =
        Fin.append ![⟨θ, hθ.iVF⟩] (b ∘ idx) := by
      funext u
      refine Fin.addCases (fun j => ?_) (fun j => ?_) u
      · rw [Fin.eq_zero j]; simp [iθ, Fin.append_left]
      · simp [Fin.append_right]
    rw [hcomp]
    exact (repToKCCFamily hc ϖ θ hθ.iVF S hS R).evalAt_representsAt hc ϖ ![⟨θ, hθ.iVF⟩]
      (base_subset_settingAtE hc S b) (Submodule.Quotient.mk F) hHR
      (b ∘ idx) (fun i => coord_mem_settingAtE hc S b (idx i))
  obtain ⟨N, hN⟩ := proposition_3_5_family_indep_E hc D ϖ θ hU hθ S hS γ hγ f H₁ H₂
    (fun b _ => hrep F₁ R₁ hHR₁ x₁ b)
    (fun b hb => by
      have hf : f b = kccToIFn0 (settingAtE hc S b)
          (valAt (ifnBc (base_subset_settingAtE hc S b) (Submodule.Quotient.mk F₂))
            (b ∘ x₂) (fun i => coord_mem_settingAtE hc S b (x₂ i))) :=
        congrArg (kccToIFn0 (settingAtE hc S b)) (heq b hb)
      rw [hf]
      exact hrep F₂ R₂ hHR₂ x₂ b)
  refine ⟨N, fun T hT ψ hψ b hb => ?_⟩
  have heqL := hN T hT ψ hψ b hb Fin.elim0
  have hloc {m : ℕ} (R : Bounded.Rep (M := M) (S.base : Set M) (1 + m)) (idx : Fin m → Fin p) :
      (((repToKCCFamily hc ϖ θ hθ.iVF S hS R).sliceParam (n := 0)).relabel
          (Fin.append ![iθ] (fun j => Fin.natAdd 1 (idx j)))).loc
        T.toPointedLocalField ψ (Fin.append ![T.theta] b) Fin.elim0 =
      locCE hc ϖ θ hθ.iVF S hS R T ψ (b ∘ idx) := by
    rw [KCCFamily.relabel_loc]
    have hcomp : Fin.append ![T.theta] b ∘ Fin.append ![iθ] (fun j => Fin.natAdd 1 (idx j)) =
        Fin.append ![T.theta] (b ∘ idx) := by
      funext u
      refine Fin.addCases (fun j => ?_) (fun j => ?_) u
      · rw [Fin.eq_zero j]; simp [iθ, Fin.append_left]
      · simp [Fin.append_right]
    rw [hcomp, KCCFamily.sliceParam_loc, append_elim0 (b ∘ idx) Fin.elim0,
      repToKCCFamily_loc_eq_locCE]
  rw [hloc R₁ x₁, hloc R₂ x₂] at heqL
  exact heqL

omit [CharZero (VF M)] in
private theorem oPow'_congr_E {U : Setting M} {n : ℕ} {a b : VF M} (hab : a = b)
    (ha : a ≠ 0) (hb : b ≠ 0) (haU : a.val ∈ (U.C.base : Set M)) (hbU : b.val ∈ (U.C.base : Set M)) :
    oPow' U n a ha haU = oPow' U n b hb hbU := by
  subst hab; rfl

include hU hS in
/-- Multiplying a Schwartz function `Fg` over `𝕊_{E,ϖ}` by `toKCC (oPow' n r)` (with
`r ∈ VF(𝕊_{E,ϖ}) \ {0}`) specializes to multiplying `locCE` by `dx(𝔬(0, v_T(rT)))`, for `p_T`
large (uniformly in the roots `ϑ_T` and characters `ψ ∈ Ψ_T`). -/
private theorem locCE_oPow_smul_E {n : ℕ} (r : VF M) (hr : r ≠ 0) (hrS : r.val ∈ (S.base : Set M))
    (rT : ∀ T : RootedLocalField D.P, T.toPointedLocalField.carrier)
    (hrT : IsSpecOfE D.P ϖ θ r rT)
    (Fg Ff : IRep (fourierSetting hc S) n)
    (Rg Rf : Bounded.Rep (M := M) (S.base : Set M) (1 + n))
    (hRg : Quotient.mk _ Rg = Fg.1) (hRf : Quotient.mk _ Rf = Ff.1)
    (hsmul : toKCC (fourierSetting hc S) (oPow' (fourierSetting hc S) n r hr hrS) •
        (Submodule.Quotient.mk Fg : IFn (fourierSetting hc S) n) =
      Submodule.Quotient.mk Ff) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      rT T ≠ 0 ∧ ∀ ψ ∈ Psi T.toPointedLocalField.carrier, ∀ x : Fin n → T.toPointedLocalField.carrier,
        ((dxMeasure T.toPointedLocalField.carrier n
            (cube T.toPointedLocalField.carrier 0 (ordZ T.toPointedLocalField.carrier (rT T)))).toReal : ℂ) *
          locCE hc ϖ θ hθ.iVF S hS Rg T ψ x =
        locCE hc ϖ θ hθ.iVF S hS Rf T ψ x := by
  obtain ⟨N₀, hN₀⟩ := nonzero_of_IsSpecOfE hU hθ hr hrT
  obtain ⟨φr, hφr, hφrM, hφrL⟩ := hrT
  let iθ : Fin (1 + 1) := Fin.castAdd 1 (0 : Fin 1)
  let ir : Fin (1 + 1) := Fin.natAdd 1 (0 : Fin 1)
  let σ₀ : Fin 1 → Fin (1 + 1) := fun _ => iθ
  let γ : LRVpt.Formula (Fin (1 + 1) ⊕ Fin 0) := placeSpecE φr ir
  have hγ : γ.IsQF := placeSpecE_isQF hφr ir
  let Hg : KCCFamily 1 n := repToKCCFamily hc ϖ θ hθ.iVF S hS Rg
  let Hf : KCCFamily 1 n := repToKCCFamily hc ϖ θ hθ.iVF S hS Rf
  have hHg : Hg.RepresentsAt hc ϖ ![⟨θ, hθ.iVF⟩] (fourierSetting hc S) (Submodule.Quotient.mk Fg) :=
    repToKCCFamily_representsAt hc ϖ θ hθ.iVF S hS Fg Rg hRg
  have hHf : Hf.RepresentsAt hc ϖ ![⟨θ, hθ.iVF⟩] (fourierSetting hc S) (Submodule.Quotient.mk Ff) :=
    repToKCCFamily_representsAt hc ϖ θ hθ.iVF S hS Ff Rf hRf
  let Hg' : KCCFamily (1 + 1) n := Hg.relabel σ₀
  let H₁ : KCCFamily (1 + 1) n := Hg'.mulOPow n ir
  let H₂ : KCCFamily (1 + 1) n := Hf.relabel σ₀
  let f : (b : Fin 1 → VF M) → IFn (settingAtE hc S b) n := fun b =>
    ifnBc (base_subset_settingAtE hc S b) (Submodule.Quotient.mk Ff)
  obtain ⟨N₁, hN₁⟩ := proposition_3_5_family_indep_E hc D ϖ θ hU hθ S hS γ hγ f H₁ H₂
    (fun b hb => by
      have h0 : Fin.append ![⟨θ, hθ.iVF⟩] b iθ = ⟨θ, hθ.iVF⟩ :=
        Fin.append_left ![⟨θ, hθ.iVF⟩] b (0 : Fin 1)
      have h1 : Fin.append ![⟨θ, hθ.iVF⟩] b ir = b 0 :=
        Fin.append_right ![⟨θ, hθ.iVF⟩] b (0 : Fin 1)
      have hbr : b 0 = r := (hφrM (b 0)).mp (by
        have h := (holds_placeSpecE_model ϖ φr ir (Fin.append ![⟨θ, hθ.iVF⟩] b)).mp hb
        rwa [show Fin.append ![⟨θ, hθ.iVF⟩] b 0 = ⟨θ, hθ.iVF⟩ from h0, h1] at h)
      have hsub : ((fourierSetting hc S).C.base : Set M) ⊆ (settingAtE hc S b).C.base :=
        base_subset_settingAtE hc S b
      have hHgRel : Hg'.RepresentsAt hc ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b)
          (settingAtE hc S b) (ifnBc hsub (Submodule.Quotient.mk Fg)) := by
        dsimp only [Hg']
        apply KCCFamily.relabel_representsAt
        have hcomp : Fin.append ![⟨θ, hθ.iVF⟩] b ∘ σ₀ = ![⟨θ, hθ.iVF⟩] := by
          funext u; rw [Fin.eq_zero u]; exact h0
        rw [hcomp]
        exact representsAt_extBase hsub hHg
      have h1val : Fin.append ![⟨θ, hθ.iVF⟩] b ir = r := h1.trans hbr
      have hm := KCCFamily.mulOPow_representsAt hc ϖ Hg' n ir
        (Fin.append ![⟨θ, hθ.iVF⟩] b) (settingAtE hc S b) rfl
        (by rw [h1val]; exact hr) (by rw [h1val]; exact hsub hrS) _ hHgRel
      have hoPow_eq : oPow' (settingAtE hc S b) n (Fin.append ![⟨θ, hθ.iVF⟩] b ir)
            (by rw [h1val]; exact hr) (by rw [h1val]; exact hsub hrS) =
          oPow' (settingAtE hc S b) n r hr (hsub hrS) :=
        oPow'_congr_E h1val _ hr _ (hsub hrS)
      have htarget : toKCC (settingAtE hc S b)
            (oPow' (settingAtE hc S b) n (Fin.append ![⟨θ, hθ.iVF⟩] b ir)
              (by rw [h1val]; exact hr) (by rw [h1val]; exact hsub hrS)) •
            ifnBc hsub (Submodule.Quotient.mk Fg) = f b := by
        rw [hoPow_eq]
        dsimp only [f]
        rw [← hsmul, ifnBc_kccSmul, kccBc_oPow']
      exact htarget ▸ hm)
    (fun b _ => by
      dsimp only [f, H₂]
      apply KCCFamily.relabel_representsAt
      have hcomp : Fin.append ![⟨θ, hθ.iVF⟩] b ∘ σ₀ = ![⟨θ, hθ.iVF⟩] := by
        funext u; rw [Fin.eq_zero u]; exact Fin.append_left ![⟨θ, hθ.iVF⟩] b (0 : Fin 1)
      rw [hcomp]
      exact representsAt_extBase (base_subset_settingAtE hc S b) hHf)
  obtain ⟨N₂, hN₂⟩ := (eventually_largePE_iff _).mp hφrL
  refine ⟨max N₀ (max N₁ N₂), fun T hT => ?_⟩
  have hT0 : N₀ < T.toPointedLocalField.p := (le_max_left _ _).trans_lt hT
  have hT1 : N₁ < T.toPointedLocalField.p := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hT
  have hT2 : N₂ < T.toPointedLocalField.p := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hT
  have hrT0 : rT T ≠ 0 := hN₀ T hT0
  refine ⟨hrT0, fun ψ hψ x => ?_⟩
  have h0T : Fin.append ![T.theta] ![rT T] iθ = T.theta :=
    Fin.append_left ![T.theta] ![rT T] (0 : Fin 1)
  have h1T : Fin.append ![T.theta] ![rT T] ir = rT T :=
    Fin.append_right ![T.theta] ![rT T] (0 : Fin 1)
  have hγT : T.toPointedLocalField.HoldsAt γ (Fin.append ![T.theta] ![rT T]) Fin.elim0 := by
    rw [holdsAt_placeSpecE_local, show Fin.append ![T.theta] ![rT T] 0 = T.theta from h0T, h1T]
    exact (hN₂ T hT2 (rT T)).mpr rfl
  have heq := hN₁ T hT1 ψ hψ ![rT T] hγT x
  have h1loc : H₁.loc T.toPointedLocalField ψ (Fin.append ![T.theta] ![rT T]) x =
      ((dxMeasure T.toPointedLocalField.carrier n
        (cube T.toPointedLocalField.carrier 0 (ordZ T.toPointedLocalField.carrier (rT T)))).toReal : ℂ) *
      locCE hc ϖ θ hθ.iVF S hS Rg T ψ x := by
    dsimp only [H₁, Hg']
    rw [KCCFamily.mulOPow_loc _ _ _ _ _ _ _ (by rw [h1T]; exact hrT0), h1T, KCCFamily.relabel_loc]
    have hcomp : Fin.append ![T.theta] ![rT T] ∘ σ₀ = ![T.theta] := by
      funext u; rw [Fin.eq_zero u]; exact h0T
    rw [hcomp, repToKCCFamily_loc_eq_locCE]
  have h2loc : H₂.loc T.toPointedLocalField ψ (Fin.append ![T.theta] ![rT T]) x =
      locCE hc ϖ θ hθ.iVF S hS Rf T ψ x := by
    dsimp only [H₂]
    rw [KCCFamily.relabel_loc]
    have hcomp : Fin.append ![T.theta] ![rT T] ∘ σ₀ = ![T.theta] := by
      funext u; rw [Fin.eq_zero u]; exact h0T
    rw [hcomp, repToKCCFamily_loc_eq_locCE]
  rwa [h1loc, h2loc] at heq

end TransferE

/-! ### The Fourier transform of a distribution on a bounded range over `𝕊_{E,ϖ}` -/

section FourierBoundedRangeE

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (D : PrimitivePolynomial) (ϖ θ : M)
  (hU : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ D.P θ)
  (S : PaperBase M) (hS : S.base = rootBase hc ϖ θ)

set_option maxHeartbeats 1200000 in
include hU hS in
/-- **Remark 6.1 (1), Proposition 3.7 (3) and the paragraph after it (Fourier transform on a
bounded range over `𝕊_{E,ϖ}`, given-representatives form).**

Let `𝔇` be a distribution over `𝕊_{E,ϖ}` (not necessarily uniform), and fix a bounded range given
by nonzero base points `e, c₁, c₂ ∈ VF(𝕊_{E,ϖ})`. Let `r₀ := fr c₁ e` (so
`|r₀| = min(|c₁|⁻¹, |e|⁻¹)`) and `e' := c₂⁻¹`. Suppose:
(i) `(Fhat, Rhat)` represents `fourierDist 𝔇` on the range `(e, c₁, c₂)`;
(ii) `(F, R)` represents `𝔇` on the dual range `(c₂⁻¹, c₂⁻¹, r₀)`;
(iii) `eT, c₁T, c₂T, r₀T` are specializations of `e, c₁, c₂, r₀` along `𝔏_E` (`IsSpecOfE`).

Then there exists `N : ℕ` (depending on the range and representatives, but independent of the
choice of roots `ϑ_T` and characters `ψ ∈ Ψ_T`) such that for every `T : RootedLocalField D.P` with
`p_T > N`, every `ψ ∈ Ψ_T`, every cube `𝔬(a, v_T(c))` of the range (`c ≠ 0`, `|c₂T| ≤ |c| ≤ |c₁T|`,
`a ∈ 𝔠(0, v_T(eT))`), and every partition `s` of the dual box `|y| ≤ |c₂T|⁻¹` into disjoint open
cubes of radius `v_T(r₀T)`,

```
𝔇̂_{T,ψ}(c, a) = ∑_{b ∈ s} 𝓕_ψ(𝟙_{𝔬(a, v_T(c))})(b) · 𝔇_{T,ψ}(r₀T, b).
```
-/
theorem fourierDist_bounded_range_fourier_E {n : ℕ} (𝔇 : Dist (fourierSetting hc S) n)
    (e c₁ c₂ : VF M) (he : e ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (heS : e.val ∈ (S.base : Set M)) (hc₁S : c₁.val ∈ (S.base : Set M))
    (hc₂S : c₂.val ∈ (S.base : Set M))
    (Fhat : IRep (fourierSetting hc S) (1 + n))
    (Rhat : Bounded.Rep (M := M) (S.base : Set M) (1 + (1 + n)))
    (hRhat : Quotient.mk _ Rhat = Fhat.1)
    (hFhat : ∀ (U : Setting M) (hSU : ((fourierSetting hc S).C.base : Set M) ⊆ U.C.base)
      (c : VF M) (hc0 : c ≠ 0) (hcU : c.val ∈ (U.C.base : Set M))
      (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)),
      Valued.v c₂ ≤ Valued.v c → Valued.v c ≤ Valued.v c₁ → InBox e x →
        valAt (ifnBc hSU (Submodule.Quotient.mk Fhat)) (Fin.append (fun _ : Fin 1 => c) x)
          (append_mem_base (fun _ => hcU) hx) =
        valAt (ifnBc (sce_le hSU hcU (hSU heS)) ((fourierDist 𝔇).fam c e hc0 he)) x hx)
    (F : IRep (fourierSetting hc S) (1 + n))
    (R : Bounded.Rep (M := M) (S.base : Set M) (1 + (1 + n)))
    (hR : Quotient.mk _ R = F.1)
    (hF : ∀ (U : Setting M) (hSU : ((fourierSetting hc S).C.base : Set M) ⊆ U.C.base)
      (r : VF M) (hr0 : r ≠ 0) (hrU : r.val ∈ (U.C.base : Set M))
      (y : Fin n → VF M) (hy : ∀ i, (y i).val ∈ (U.C.base : Set M)),
      Valued.v (fr c₁ e) ≤ Valued.v r → Valued.v r ≤ Valued.v c₂⁻¹ → InBox c₂⁻¹ y →
        valAt (ifnBc hSU (Submodule.Quotient.mk F)) (Fin.append (fun _ : Fin 1 => r) y)
          (append_mem_base (fun _ => hrU) hy) =
        valAt (ifnBc (sce_le hSU hrU (hSU (base_inv (S := fourierSetting hc S) hc₂S)))
          (𝔇.fam r c₂⁻¹ hr0 (inv_ne_zero hc₂))) y hy)
    (eT c₁T c₂T r₀T : ∀ T : RootedLocalField D.P, T.toPointedLocalField.carrier)
    (heT : IsSpecOfE D.P ϖ θ e eT) (hc₁T : IsSpecOfE D.P ϖ θ c₁ c₁T)
    (hc₂T : IsSpecOfE D.P ϖ θ c₂ c₂T) (hr₀T : IsSpecOfE D.P ϖ θ (fr c₁ e) r₀T) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      eT T ≠ 0 ∧ c₁T T ≠ 0 ∧ c₂T T ≠ 0 ∧ r₀T T ≠ 0 ∧
      ∀ (ψ : AddChar T.toPointedLocalField.carrier ℂ), ψ ∈ Psi T.toPointedLocalField.carrier →
        ∀ (c : T.toPointedLocalField.carrier) (a : Fin n → T.toPointedLocalField.carrier),
          c ≠ 0 →
          vL T.toPointedLocalField.carrier (c₂T T) ≤ vL T.toPointedLocalField.carrier c →
          vL T.toPointedLocalField.carrier c ≤ vL T.toPointedLocalField.carrier (c₁T T) →
          InBoxL (eT T) a →
          ∀ s : Finset (Fin n → T.toPointedLocalField.carrier),
            (∀ b ∈ s, b ∈ cube T.toPointedLocalField.carrier 0
              (ordZ T.toPointedLocalField.carrier (c₂T T)⁻¹ - 1)) →
            (∀ b ∈ s, ∀ b' ∈ s,
              b' ∈ cube T.toPointedLocalField.carrier b
                (ordZ T.toPointedLocalField.carrier (r₀T T)) → b = b') →
            (∀ y ∈ cube T.toPointedLocalField.carrier 0
                (ordZ T.toPointedLocalField.carrier (c₂T T)⁻¹ - 1),
              ∃ b ∈ s, y ∈ cube T.toPointedLocalField.carrier b
                (ordZ T.toPointedLocalField.carrier (r₀T T))) →
            locCE hc ϖ θ hθ.iVF S hS Rhat T ψ (Fin.append ![c] a) =
              ∑ b ∈ s,
                fourierDx T.toPointedLocalField.carrier ψ
                  ((cube T.toPointedLocalField.carrier a
                    (ordZ T.toPointedLocalField.carrier c)).indicator 1) b *
                  locCE hc ϖ θ hθ.iVF S hS R T ψ (Fin.append ![r₀T T] b) := by
  let Sf := fourierSetting hc S
  let r₀ : VF M := fr c₁ e
  have hr₀ : r₀ ≠ 0 := fr_ne_zero hc₁ he
  have hr₀S : r₀.val ∈ (S.base : Set M) := fr_mem (T := Sf) hc₁S heS
  have hc₂Inv : c₂⁻¹ ≠ 0 := inv_ne_zero hc₂
  have hc₂InvS : (c₂⁻¹).val ∈ (S.base : Set M) := base_inv (S := Sf) hc₂S
  obtain ⟨Ne0, hNe0⟩ := nonzero_of_IsSpecOfE hU hθ he heT
  obtain ⟨Nc₁0, hNc₁0⟩ := nonzero_of_IsSpecOfE hU hθ hc₁ hc₁T
  obtain ⟨Nc₂0, hNc₂0⟩ := nonzero_of_IsSpecOfE hU hθ hc₂ hc₂T
  obtain ⟨Nr₀0, hNr₀0⟩ := nonzero_of_IsSpecOfE hU hθ hr₀ hr₀T
  -- Vacuous case: `v(c₁) < v(c₂)` makes the radius interval empty for `p_T` large.
  by_cases h12 : Valued.v c₂ ≤ Valued.v c₁
  swap
  · obtain ⟨Nlt, hNlt⟩ := localVal_lt_of_IsSpecOfE D ϖ θ hU hθ hc₁T hc₂T (lt_of_not_ge h12)
    refine ⟨max (max Ne0 Nc₁0) (max Nc₂0 (max Nr₀0 Nlt)), fun T hT => ?_⟩
    have hT1 : Ne0 < T.toPointedLocalField.p := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hT
    have hT2 : Nc₁0 < T.toPointedLocalField.p := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hT
    have hT3 : Nc₂0 < T.toPointedLocalField.p := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hT
    have hT4 : Nr₀0 < T.toPointedLocalField.p :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hT
    have hT5 : Nlt < T.toPointedLocalField.p :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hT
    refine ⟨hNe0 T hT1, hNc₁0 T hT2, hNc₂0 T hT3, hNr₀0 T hT4, fun ψ _ c a _ h2c hc1 _ => ?_⟩
    exact (not_lt_of_ge (h2c.trans hc1) (hNlt T hT5)).elim
  -- Non-empty range: `|c₂| ≤ |c₁|`, so `|r₀| ≤ |c₁|⁻¹ ≤ |c₂|⁻¹`.
  have hr₀_le_c₂Inv : Valued.v r₀ ≤ Valued.v c₂⁻¹ :=
    (fr_le_c c₁ e).trans (v_inv_le_inv hc₂ h12)
  have hc₁InvT : IsSpecOfE D.P ϖ θ c₁⁻¹ (fun T => (c₁T T)⁻¹) :=
    isSpecOfE_inv hc D ϖ θ hU hθ S hS hc₁ hc₁S hc₁T
  have heInvT : IsSpecOfE D.P ϖ θ e⁻¹ (fun T => (eT T)⁻¹) :=
    isSpecOfE_inv hc D ϖ θ hU hθ S hS he heS heT
  have hc₂InvT : IsSpecOfE D.P ϖ θ c₂⁻¹ (fun T => (c₂T T)⁻¹) :=
    isSpecOfE_inv hc D ϖ θ hU hθ S hS hc₂ hc₂S hc₂T
  obtain ⟨Nr₀c₁, hNr₀c₁⟩ := localVal_le_of_IsSpecOfE hU hθ hr₀T hc₁InvT (fr_le_c c₁ e)
  obtain ⟨Nr₀e, hNr₀e⟩ := localVal_le_of_IsSpecOfE hU hθ hr₀T heInvT (fr_le_e c₁ e)
  -- Box `E = maxPt c₁ e` contains every cube of the range; its inverse has norm `|r₀|`.
  let E : VF M := maxPt c₁ e
  have hE0 : E ≠ 0 := maxPt_ne_zero hc₁ he
  have hES : E.val ∈ (S.base : Set M) := maxPt_mem (T := Sf) hc₁S heS
  obtain ⟨ET, hET, NE0, hNE0⟩ := exists_nonzero_spec_of_mem_E D hc hU hθ S hS E hE0 hES
  obtain ⟨NeE, hNeE⟩ := localVal_le_of_IsSpecOfE hU hθ heT hET (le_maxPt_right c₁ e)
  obtain ⟨Nc₁E, hNc₁E⟩ := localVal_le_of_IsSpecOfE hU hθ hc₁T hET (le_maxPt_left c₁ e)
  -- Build the single Schwartz functions `f₀`, `fourierIFn f₀`, `g₀`, and `h = AlmostInt.ofIFn g₀`.
  have hdown : ((sce Sf r₀ c₂⁻¹).C.base : Set M) ⊆ Sf.C.base :=
    ext0_le_self (pt2 r₀ c₂⁻¹) (fun j => by fin_cases j <;> assumption)
  let f₀ : IFn Sf n := ifnBc hdown (𝔇.fam r₀ c₂⁻¹ hr₀ hc₂Inv)
  let f₀hat : IFn Sf n := fourierIFn Sf n f₀
  let g₀ : IFn Sf n := toKCC Sf (cPow Sf n r₀ hr₀ hr₀S) • f₀hat
  let h : AlmostInt Sf n := AlmostInt.ofIFn g₀
  obtain ⟨F₀, hF₀⟩ := Submodule.Quotient.mk_surjective _ f₀
  let R₀ := Quotient.out F₀.1
  have hR₀ : Quotient.mk _ R₀ = F₀.1 := Quotient.out_eq _
  obtain ⟨F₀hat, hF₀hat⟩ := Submodule.Quotient.mk_surjective _ f₀hat
  let R₀hat := Quotient.out F₀hat.1
  have hR₀hat : Quotient.mk _ R₀hat = F₀hat.1 := Quotient.out_eq _
  obtain ⟨Fg₀, hFg₀⟩ := Submodule.Quotient.mk_surjective _ g₀
  let Rg₀ := Quotient.out Fg₀.1
  have hRg₀ : Quotient.mk _ Rg₀ = Fg₀.1 := Quotient.out_eq _
  obtain ⟨F₁, hF₁⟩ := Submodule.Quotient.mk_surjective _ (h.on Sf subset_rfl E hE0 hES)
  let R₁ := Quotient.out F₁.1
  have hR₁ : Quotient.mk _ R₁ = F₁.1 := Quotient.out_eq _
  obtain ⟨fE, hfE⟩ := (fourierDist 𝔇).unif E c₁ c₂ hE0 hc₂ hES hc₁S hc₂S
  obtain ⟨FhatE, hFhatE_mk⟩ := Submodule.Quotient.mk_surjective _ fE
  rw [← hFhatE_mk] at hfE
  let RhatE := Quotient.out FhatE.1
  have hRhatE : Quotient.mk _ RhatE = FhatE.1 := Quotient.out_eq _
  -- Step 1: On `(E, c₁, c₂)`, `FhatE` agrees with `h.dist`.
  have hFhatE_eq_hdist :
      ∀ (U : Setting M) (hSU : (Sf.C.base : Set M) ⊆ U.C.base)
        (c : VF M) (hc0 : c ≠ 0) (hcU : c.val ∈ (U.C.base : Set M))
        (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)),
        Valued.v c₂ ≤ Valued.v c → Valued.v c ≤ Valued.v c₁ → InBox E x →
          valAt (ifnBc hSU (Submodule.Quotient.mk FhatE)) (Fin.append (fun _ : Fin 1 => c) x)
            (append_mem_base (fun _ => hcU) hx) =
          valAt (ifnBc (sce_le hSU hcU (hSU hES)) (h.dist.fam c E hc0 hE0)) x hx := by
    intro U hSU c hc0 hcU x hx h2c hc1 hxE
    rw [hfE U hSU c hc0 hcU x hx h2c hc1 hxE]
    change (fourierDist 𝔇).val U hSU x hx c hc0 hcU E hE0 (hSU hES) =
      h.dist.val U hSU x hx c hc0 hcU E hE0 (hSU hES)
    have hr₀c : Valued.v r₀ * Valued.v c ≤ 1 :=
      (mul_le_mul_of_nonneg_right (fr_le_c c₁ e) zero_le).trans (v_inv_mul_le_one hc₁ hc1)
    have hr₀x : ∀ i, Valued.v r₀ * Valued.v (x i) ≤ 1 := fun i => by
      dsimp only [E, maxPt] at hxE
      split_ifs at hxE with hle
      · exact fr_mul_le he (hxE i)
      · exact fr_mul_le_c hc₁ (hxE i)
    rw [val_fourierDist 𝔇 U hSU x hx c hc0 hcU E hE0 (hSU hES) hxE,
      ← integral_fourier_ball 𝔇 U hSU r₀ c₂⁻¹ hr₀ hc₂Inv (hSU hr₀S) (hSU hc₂InvS)
        x hx c hc0 hcU (v_inv_le_inv hc₂ h2c) hr₀c hr₀x,
      AlmostInt.val_dist h U hSU x hx c hc0 hcU E hE0 (hSU hES) hxE]
    have hmul_g₀ : mulIFn U n (h.on U hSU (maxPt c E) (maxPt_ne_zero hc0 hE0) (maxPt_mem hcU (hSU hES)))
        (indBall U x c hc0 hx hcU) =
        mulIFn U n (ifnBc hSU g₀) (indBall U x c hc0 hx hcU) := by
      change mulIFn U n (ifnBc (sbox_le hSU (maxPt_mem hcU (hSU hES)))
          (mulIFn _ n (ifnBc (base_subset_ext0 Sf _) g₀) (cBox _ (maxPt c E) _ _))) _ = _
      rw [ifnBc_mulIFn, FourierSection5.Bdd.ifnBc_ifnBc, ifnBc_cBox, mulIFn_assoc,
        mulIFn_comm (cBox U _ _ _),
        mulIFn_indBall_cBox x c (maxPt c E) hc0 _ hx hcU _
          (fun i => (hxE i).trans (le_maxPt_right c E)) (le_maxPt_left c E)]
    rw [hmul_g₀]
    dsimp only [g₀, f₀hat, f₀]
    rw [ifnBc_kccSmul, ifnBc_fourierIFn, FourierSection5.Bdd.ifnBc_ifnBc,
      mulIFn_kccSmul_left, integralIFn_smul, kccBc_cPow]
  -- Step 2: `almostInt_bounded_range_dist_E` gives `locCE RhatE = ∫_{cube} locCE R₁`.
  obtain ⟨N_int, hN_int⟩ := almostInt_bounded_range_dist_E hc D ϖ θ hU hθ S hS h E c₁ c₂
    hE0 hc₁ hc₂ hES hc₁S hc₂S (le_maxPt_left c₁ e) F₁ R₁ hF₁ hR₁ FhatE RhatE hRhatE
    hFhatE_eq_hdist ET c₁T c₂T hET hc₁T hc₂T
  -- Unpack `IsSpecOfE` formulas for the guard-transfer steps.
  obtain ⟨φe, hφe, hφeM, hφeL⟩ := id heT
  obtain ⟨φ₁, hφ₁, hφ₁M, hφ₁L⟩ := id hc₁T
  obtain ⟨φ₂, hφ₂, hφ₂M, hφ₂L⟩ := id hc₂T
  obtain ⟨φr₀, hφr₀, hφr₀M, hφr₀L⟩ := id hr₀T
  obtain ⟨φE, hφE, hφEM, hφEL⟩ := id hET
  obtain ⟨φc₂Inv, hφc₂Inv, hφc₂InvM, hφc₂InvL⟩ := id hc₂InvT
  obtain ⟨N_spec, hN_spec⟩ := (eventually_largePE_iff _).mp
    (hφeL.and (hφ₁L.and (hφ₂L.and (hφr₀L.and (hφEL.and hφc₂InvL)))))
  -- Step 3: `locCE Rhat = locCE RhatE` on the range `(e, c₁, c₂)`.
  have hRhat_eq_RhatE :
      ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
        ∀ ψ ∈ Psi T.toPointedLocalField.carrier,
          ∀ c : T.toPointedLocalField.carrier, c ≠ 0 →
            vL T.toPointedLocalField.carrier (c₂T T) ≤ vL T.toPointedLocalField.carrier c →
            vL T.toPointedLocalField.carrier c ≤ vL T.toPointedLocalField.carrier (c₁T T) →
            ∀ a : Fin n → T.toPointedLocalField.carrier, InBoxL (eT T) a →
              locCE hc ϖ θ hθ.iVF S hS Rhat T ψ (Fin.append ![c] a) =
                locCE hc ϖ θ hθ.iVF S hS RhatE T ψ (Fin.append ![c] a) := by
    let p := 4 + n
    let ic : Fin (1 + p) := Fin.natAdd 1 (Fin.castAdd n (0 : Fin 4))
    let ie : Fin (1 + p) := Fin.natAdd 1 (Fin.castAdd n (1 : Fin 4))
    let ic₁ : Fin (1 + p) := Fin.natAdd 1 (Fin.castAdd n (2 : Fin 4))
    let ic₂ : Fin (1 + p) := Fin.natAdd 1 (Fin.castAdd n (3 : Fin 4))
    let ia : Fin n → Fin (1 + p) := fun j => Fin.natAdd 1 (Fin.natAdd 4 j)
    let xca : Fin (1 + n) → Fin p :=
      Fin.append ![Fin.castAdd n (0 : Fin 4)] (fun j => Fin.natAdd 4 j)
    let γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0) :=
      placeSpecE φe ie ⊓ placeSpecE φ₁ ic₁ ⊓ placeSpecE φ₂ ic₂ ⊓
        nonzeroParamE ic ⊓ leValParamE ic₂ ic ⊓ leValParamE ic ic₁ ⊓ inBoxParamsE ie ia
    have hγ : γ.IsQF :=
      ((((((placeSpecE_isQF hφe ie).inf (placeSpecE_isQF hφ₁ ic₁)).inf
        (placeSpecE_isQF hφ₂ ic₂)).inf (nonzeroParamE_isQF ic)).inf
        (leValParamE_isQF ic₂ ic)).inf (leValParamE_isQF ic ic₁)).inf (inBoxParamsE_isQF ie ia)
    obtain ⟨N, hN⟩ := locCE_eq_on_qf_E hc D ϖ θ hU hθ S hS γ hγ
      Fhat Rhat hRhat FhatE RhatE hRhatE xca xca
      (fun b hb => by
        have ⟨h6, hbox⟩ := (holds_inf_iff _ _ _ _).mp hb
        have ⟨h5, hhi⟩ := (holds_inf_iff _ _ _ _).mp h6
        have ⟨h4, hlo⟩ := (holds_inf_iff _ _ _ _).mp h5
        have ⟨h3, hc0⟩ := (holds_inf_iff _ _ _ _).mp h4
        have ⟨h2, hp2⟩ := (holds_inf_iff _ _ _ _).mp h3
        have ⟨hpe, hp1⟩ := (holds_inf_iff _ _ _ _).mp h2
        have h0 : Fin.append ![⟨θ, hθ.iVF⟩] b 0 = ⟨θ, hθ.iVF⟩ :=
          Fin.append_left ![⟨θ, hθ.iVF⟩] b (0 : Fin 1)
        have heq : b (Fin.castAdd n 1) = e := (hφeM _).mp (by
          have h := (holds_placeSpecE_model ϖ φe ie (Fin.append ![⟨θ, hθ.iVF⟩] b)).mp hpe
          rw [h0] at h; simpa [ie, Fin.append_right] using h)
        have hc₁eq : b (Fin.castAdd n 2) = c₁ := (hφ₁M _).mp (by
          have h := (holds_placeSpecE_model ϖ φ₁ ic₁ (Fin.append ![⟨θ, hθ.iVF⟩] b)).mp hp1
          rw [h0] at h; simpa [ic₁, Fin.append_right] using h)
        have hc₂eq : b (Fin.castAdd n 3) = c₂ := (hφ₂M _).mp (by
          have h := (holds_placeSpecE_model ϖ φ₂ ic₂ (Fin.append ![⟨θ, hθ.iVF⟩] b)).mp hp2
          rw [h0] at h; simpa [ic₂, Fin.append_right] using h)
        have hc0' : b (Fin.castAdd n 0) ≠ 0 := by
          simpa [ic, holds_nonzeroParamE_model, Fin.append_right] using hc0
        have hlo' : Valued.v c₂ ≤ Valued.v (b (Fin.castAdd n 0)) := by
          simpa [ic₂, ic, hc₂eq, holds_leValParamE_model, Fin.append_right] using hlo
        have hhi' : Valued.v (b (Fin.castAdd n 0)) ≤ Valued.v c₁ := by
          simpa [ic, ic₁, hc₁eq, holds_leValParamE_model, Fin.append_right] using hhi
        have hbox' : InBox e (fun j => b (Fin.natAdd 4 j)) := by
          simpa [ie, ia, heq, holds_inBoxParamsE_model, Function.comp_def, Fin.append_right] using hbox
        have hboxE : InBox E (fun j => b (Fin.natAdd 4 j)) :=
          fun i => (hbox' i).trans (le_maxPt_right c₁ e)
        have hca : b ∘ xca = Fin.append (fun _ : Fin 1 => b (Fin.castAdd n 0)) (fun j => b (Fin.natAdd 4 j)) := by
          funext u
          refine Fin.addCases (fun j => ?_) (fun j => ?_) u
          · rw [Fin.eq_zero j]; simp [xca, Fin.append_left]
          · simp [xca, Fin.append_right]
        have hSU := base_subset_settingAtE hc S b
        have h1 : valAt (ifnBc hSU (Submodule.Quotient.mk Fhat)) (b ∘ xca)
              (fun i => coord_mem_settingAtE hc S b (xca i)) =
            valAt (ifnBc (sce_le hSU (coord_mem_settingAtE hc S b _) (hSU heS))
              ((fourierDist 𝔇).fam (b (Fin.castAdd n 0)) e hc0' he))
              (fun j => b (Fin.natAdd 4 j)) (fun j => coord_mem_settingAtE hc S b _) := by
          refine (valAt_congr_E _ hca _
            (append_mem_base (fun _ => coord_mem_settingAtE hc S b _)
              (fun j => coord_mem_settingAtE hc S b _))).trans ?_
          exact hFhat (settingAtE hc S b) hSU (b (Fin.castAdd n 0)) hc0'
            (coord_mem_settingAtE hc S b _) (fun j => b (Fin.natAdd 4 j))
            (fun j => coord_mem_settingAtE hc S b _) hlo' hhi' hbox'
        have h2 : valAt (ifnBc hSU (Submodule.Quotient.mk FhatE)) (b ∘ xca)
              (fun i => coord_mem_settingAtE hc S b (xca i)) =
            valAt (ifnBc (sce_le hSU (coord_mem_settingAtE hc S b _) (hSU hES))
              ((fourierDist 𝔇).fam (b (Fin.castAdd n 0)) E hc0' hE0))
              (fun j => b (Fin.natAdd 4 j)) (fun j => coord_mem_settingAtE hc S b _) := by
          refine (valAt_congr_E _ hca _
            (append_mem_base (fun _ => coord_mem_settingAtE hc S b _)
              (fun j => coord_mem_settingAtE hc S b _))).trans ?_
          exact hfE (settingAtE hc S b) hSU (b (Fin.castAdd n 0)) hc0'
            (coord_mem_settingAtE hc S b _) (fun j => b (Fin.natAdd 4 j))
            (fun j => coord_mem_settingAtE hc S b _) hlo' hhi' hboxE
        rw [h1, h2]
        exact (fourierDist 𝔇).compat (settingAtE hc S b) hSU
          (b (Fin.castAdd n 0)) (b (Fin.castAdd n 0)) e E hc0' hc0' he hE0
          (coord_mem_settingAtE hc S b _) (coord_mem_settingAtE hc S b _) (hSU heS) (hSU hES) rfl
          (fun j => b (Fin.natAdd 4 j)) (fun j => coord_mem_settingAtE hc S b _) hbox' hboxE)
    refine ⟨max N (max Ne0 N_spec), fun T hT ψ hψ c hc0 h2c hc1 a ha => ?_⟩
    have hTN : N < T.toPointedLocalField.p := (le_max_left _ _).trans_lt hT
    have hTe : Ne0 < T.toPointedLocalField.p := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hT
    have hTs : N_spec < T.toPointedLocalField.p := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hT
    obtain ⟨hφe', hφ₁', hφ₂', _⟩ := hN_spec T hTs
    let b : Fin p → T.toPointedLocalField.carrier := Fin.append ![c, eT T, c₁T T, c₂T T] a
    have h0T : Fin.append ![T.theta] b 0 = T.theta := Fin.append_left ![T.theta] b (0 : Fin 1)
    have hγT : T.toPointedLocalField.HoldsAt γ (Fin.append ![T.theta] b) Fin.elim0 := by
      refine (holdsAt_inf_iff _ _ _ _).mpr ⟨(holdsAt_inf_iff _ _ _ _).mpr ⟨(holdsAt_inf_iff _ _ _ _).mpr ⟨
        (holdsAt_inf_iff _ _ _ _).mpr ⟨(holdsAt_inf_iff _ _ _ _).mpr ⟨(holdsAt_inf_iff _ _ _ _).mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩,
        ?_⟩, ?_⟩, ?_⟩
      · rw [holdsAt_placeSpecE_local, h0T]
        simpa [b, ie, Fin.append_right, Fin.append_left] using (hφe' (eT T)).mpr rfl
      · rw [holdsAt_placeSpecE_local, h0T]
        simpa [b, ic₁, Fin.append_right, Fin.append_left] using (hφ₁' (c₁T T)).mpr rfl
      · rw [holdsAt_placeSpecE_local, h0T]
        simpa [b, ic₂, Fin.append_right, Fin.append_left] using (hφ₂' (c₂T T)).mpr rfl
      · rw [holdsAt_nonzeroParamE_local]; simpa [b, ic, Fin.append_right, Fin.append_left] using hc0
      · rw [holdsAt_leValParamE_local]; simpa [b, ic₂, ic, Fin.append_right, Fin.append_left] using h2c
      · rw [holdsAt_leValParamE_local]; simpa [b, ic, ic₁, Fin.append_right, Fin.append_left] using hc1
      · rw [holdsAt_inBoxParamsE_local _ _ _ _
          (by simpa [b, ie, Fin.append_right, Fin.append_left] using hNe0 T hTe)]
        simpa [b, ie, ia, Function.comp_def, Fin.append_right, Fin.append_left] using ha
    have hca : b ∘ xca = Fin.append ![c] a := by
      funext u
      refine Fin.addCases (fun j => ?_) (fun j => ?_) u
      · rw [Fin.eq_zero j]; simp [b, xca, Fin.append_left]
      · simp [b, xca, Fin.append_right]
    simpa only [hca] using hN T hTN ψ hψ b hγT
  -- Step 4: `locCE R₁ = locCE Rg₀` on `InBoxL (ET T)`.
  have hR₁_eq_Rg₀ :
      ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
        ∀ ψ ∈ Psi T.toPointedLocalField.carrier,
          ∀ x : Fin n → T.toPointedLocalField.carrier, InBoxL (ET T) x →
            locCE hc ϖ θ hθ.iVF S hS R₁ T ψ x = locCE hc ϖ θ hθ.iVF S hS Rg₀ T ψ x := by
    let p := 1 + n
    let iE : Fin (1 + p) := Fin.natAdd 1 (Fin.castAdd n (0 : Fin 1))
    let ix : Fin n → Fin (1 + p) := fun j => Fin.natAdd 1 (Fin.natAdd 1 j)
    let xx : Fin n → Fin p := Fin.natAdd 1
    let γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0) := placeSpecE φE iE ⊓ inBoxParamsE iE ix
    have hγ : γ.IsQF := (placeSpecE_isQF hφE iE).inf (inBoxParamsE_isQF iE ix)
    obtain ⟨N, hN⟩ := locCE_eq_on_qf_E hc D ϖ θ hU hθ S hS γ hγ F₁ R₁ hR₁ Fg₀ Rg₀ hRg₀ xx xx
      (fun b hb => by
        have ⟨hpE, hbox⟩ := (holds_inf_iff _ _ _ _).mp hb
        have h0 : Fin.append ![⟨θ, hθ.iVF⟩] b 0 = ⟨θ, hθ.iVF⟩ :=
          Fin.append_left ![⟨θ, hθ.iVF⟩] b (0 : Fin 1)
        have hEeq : b (Fin.castAdd n 0) = E := (hφEM _).mp (by
          have h := (holds_placeSpecE_model ϖ φE iE (Fin.append ![⟨θ, hθ.iVF⟩] b)).mp hpE
          rw [h0] at h; simpa [iE, Fin.append_right] using h)
        have hbox' : InBox E (b ∘ xx) := by
          simpa [iE, ix, xx, hEeq, holds_inBoxParamsE_model, Function.comp_def, Fin.append_right]
            using hbox
        rw [hF₁, hFg₀]
        change valAt (ifnBc (base_subset_settingAtE hc S b)
            (ifnBc (sbox_le subset_rfl hES) (mulIFn _ n (ifnBc (base_subset_ext0 Sf _) g₀)
              (cBox _ E hE0 _)))) _ _ = _
        rw [FourierSection5.Bdd.ifnBc_ifnBc, ifnBc_mulIFn, valAt_mulIFn,
          FourierSection5.Bdd.ifnBc_ifnBc, ifnBc_cBox, valAt_cBox_mem _ _ _ _ _ hbox', mul_one])
    refine ⟨max N (max NE0 N_spec), fun T hT ψ hψ x hx => ?_⟩
    have hTN : N < T.toPointedLocalField.p := (le_max_left _ _).trans_lt hT
    have hTE : NE0 < T.toPointedLocalField.p := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hT
    have hTs : N_spec < T.toPointedLocalField.p := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hT
    obtain ⟨_, _, _, _, hφE', _⟩ := hN_spec T hTs
    let b : Fin p → T.toPointedLocalField.carrier := Fin.append ![ET T] x
    have h0T : Fin.append ![T.theta] b 0 = T.theta := Fin.append_left ![T.theta] b (0 : Fin 1)
    have hγT : T.toPointedLocalField.HoldsAt γ (Fin.append ![T.theta] b) Fin.elim0 := by
      refine (holdsAt_inf_iff _ _ _ _).mpr ⟨?_, ?_⟩
      · rw [holdsAt_placeSpecE_local, h0T]
        simpa [b, iE, Fin.append_right, Fin.append_left] using (hφE' (ET T)).mpr rfl
      · rw [holdsAt_inBoxParamsE_local _ _ _ _
          (by simpa [b, iE, Fin.append_right, Fin.append_left] using hNE0 T hTE)]
        simpa [b, iE, ix, Function.comp_def, Fin.append_right, Fin.append_left] using hx
    have hbx : b ∘ xx = x := funext (Fin.append_right _ x)
    simpa only [hbx] using hN T hTN ψ hψ b hγT
  -- Step 5: `dx(𝔬(0, v_T(r₀T))) * locCE Rg₀ = locCE R₀hat = fourierDx ψ (locCE R₀)`.
  have hsmul_g₀ : toKCC Sf (oPow' Sf n r₀ hr₀ hr₀S) •
      (Submodule.Quotient.mk Fg₀ : IFn Sf n) = Submodule.Quotient.mk F₀hat := by
    rw [hFg₀, hF₀hat]
    dsimp only [g₀]
    rw [smul_smul, ← map_mul, oPow'_mul_cPow, map_one, one_smul]
  obtain ⟨N_opow, hN_opow⟩ := locCE_oPow_smul_E hc D ϖ θ hU hθ S hS r₀ hr₀ hr₀S r₀T hr₀T
    Fg₀ F₀hat Rg₀ R₀hat hRg₀ hR₀hat hsmul_g₀
  obtain ⟨N_four, hN_four⟩ := proposition_3_6_2_E hc D ϖ θ hU hθ S hS F₀ F₀hat
    (by rw [hF₀, hF₀hat]) R₀ R₀hat hR₀ hR₀hat
  -- Step 6: `locCE R₀` vanishes off `InBoxL (c₂T T)⁻¹`.
  have hR₀_vanish :
      ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
        ∀ ψ ∈ Psi T.toPointedLocalField.carrier,
          ∀ y : Fin n → T.toPointedLocalField.carrier, ¬ InBoxL (c₂T T)⁻¹ y →
            locCE hc ϖ θ hθ.iVF S hS R₀ T ψ y = 0 := by
    let p := 1 + n
    let ie' : Fin (1 + p) := Fin.natAdd 1 (Fin.castAdd n (0 : Fin 1))
    let iy : Fin n → Fin (1 + p) := fun j => Fin.natAdd 1 (Fin.natAdd 1 j)
    let xy : Fin n → Fin p := Fin.natAdd 1
    let γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0) :=
      placeSpecE φc₂Inv ie' ⊓ ∼ (inBoxParamsE ie' iy)
    have hγ : γ.IsQF := (placeSpecE_isQF hφc₂Inv ie').inf (inBoxParamsE_isQF ie' iy).not
    let Fz : IRep Sf n := 0
    have hRz : (Quotient.mk _ (Bounded.Rep.zero : Bounded.Rep (M := M) (S.base : Set M) (1 + n)) :
        Sf.Fun (1 + n)) = Fz.1 := rfl
    obtain ⟨N, hN⟩ := locCE_eq_on_qf_E hc D ϖ θ hU hθ S hS γ hγ
      F₀ R₀ hR₀ Fz Bounded.Rep.zero hRz xy xy
      (fun b hb => by
        have ⟨hpe', hnotbox⟩ := (holds_inf_iff _ _ _ _).mp hb
        have h0 : Fin.append ![⟨θ, hθ.iVF⟩] b 0 = ⟨θ, hθ.iVF⟩ :=
          Fin.append_left ![⟨θ, hθ.iVF⟩] b (0 : Fin 1)
        have he'b : b (Fin.castAdd n 0) = c₂⁻¹ := (hφc₂InvM _).mp (by
          have h := (holds_placeSpecE_model ϖ φc₂Inv ie' (Fin.append ![⟨θ, hθ.iVF⟩] b)).mp hpe'
          rw [h0] at h; simpa [ie', Fin.append_right] using h)
        have hout : ¬ InBox c₂⁻¹ (b ∘ xy) := fun hin => by
          rw [Holds, Formula.realize_not] at hnotbox
          exact hnotbox ((holds_inBoxParamsE_model ϖ (Fin.append ![⟨θ, hθ.iVF⟩] b) ie' iy).mpr
            (by simpa [ie', iy, xy, he'b, Function.comp_def, Fin.append_right] using hin))
        have hz0 : valueKCC f₀ (b ∘ xy) = 0 := by
          dsimp only [f₀]
          rw [valueKCC_ifnBc, 𝔇.vanish r₀ c₂⁻¹ hr₀ hc₂Inv (b ∘ xy) hout, map_zero]
        rw [hF₀, valAt_ifnBc_of_zero _ hz0]
        change (0 : KCC _) = valAt (ifnBc _ (0 : IFn Sf n)) _ _
        exact (valAt_ifnBc_of_zero _ (valueKCC_zero' _) _).symm)
    refine ⟨max N (max Nc₂0 N_spec), fun T hT ψ hψ y hy => ?_⟩
    have hTN : N < T.toPointedLocalField.p := (le_max_left _ _).trans_lt hT
    have hTc₂ : Nc₂0 < T.toPointedLocalField.p := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hT
    have hTs : N_spec < T.toPointedLocalField.p := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hT
    obtain ⟨_, _, _, _, _, hφc₂'⟩ := hN_spec T hTs
    let b : Fin p → T.toPointedLocalField.carrier := Fin.append ![(c₂T T)⁻¹] y
    have h0T : Fin.append ![T.theta] b 0 = T.theta := Fin.append_left ![T.theta] b (0 : Fin 1)
    have hγT : T.toPointedLocalField.HoldsAt γ (Fin.append ![T.theta] b) Fin.elim0 := by
      refine (holdsAt_inf_iff _ _ _ _).mpr ⟨?_, ?_⟩
      · rw [holdsAt_placeSpecE_local, h0T]
        simpa [b, ie', Fin.append_right, Fin.append_left] using (hφc₂' (c₂T T)⁻¹).mpr rfl
      · change ¬ T.toPointedLocalField.HoldsAt (inBoxParamsE ie' iy) (Fin.append ![T.theta] b) Fin.elim0
        rw [holdsAt_inBoxParamsE_local _ _ _ _
          (by simpa [b, ie', Fin.append_right, Fin.append_left] using inv_ne_zero (hNc₂0 T hTc₂))]
        simpa [b, ie', iy, Function.comp_def, Fin.append_right, Fin.append_left] using hy
    have hby : b ∘ xy = y := funext (Fin.append_right _ y)
    have heq0 := hN T hTN ψ hψ b hγT
    rw [hby] at heq0
    rw [heq0]
    unfold locCE
    simp [repLocalE_zero]
  -- Step 7: `locCE R₀ y = locCE R (r₀T, y)` on `InBoxL (c₂T T)⁻¹`.
  have hR₀_eq_R :
      ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
        ∀ ψ ∈ Psi T.toPointedLocalField.carrier,
          ∀ y : Fin n → T.toPointedLocalField.carrier, InBoxL (c₂T T)⁻¹ y →
            locCE hc ϖ θ hθ.iVF S hS R₀ T ψ y =
              locCE hc ϖ θ hθ.iVF S hS R T ψ (Fin.append ![r₀T T] y) := by
    let p := 2 + n
    let ir : Fin (1 + p) := Fin.natAdd 1 (Fin.castAdd n (0 : Fin 2))
    let ie' : Fin (1 + p) := Fin.natAdd 1 (Fin.castAdd n (1 : Fin 2))
    let iy : Fin n → Fin (1 + p) := fun j => Fin.natAdd 1 (Fin.natAdd 2 j)
    let xy : Fin n → Fin p := Fin.natAdd 2
    let xry : Fin (1 + n) → Fin p :=
      Fin.append ![Fin.castAdd n (0 : Fin 2)] (fun j => Fin.natAdd 2 j)
    let γ : LRVpt.Formula (Fin (1 + p) ⊕ Fin 0) :=
      placeSpecE φr₀ ir ⊓ placeSpecE φc₂Inv ie' ⊓ inBoxParamsE ie' iy
    have hγ : γ.IsQF :=
      ((placeSpecE_isQF hφr₀ ir).inf (placeSpecE_isQF hφc₂Inv ie')).inf (inBoxParamsE_isQF ie' iy)
    obtain ⟨N, hN⟩ := locCE_eq_on_qf_E hc D ϖ θ hU hθ S hS γ hγ F₀ R₀ hR₀ F R hR xy xry
      (fun b hb => by
        have ⟨h2, hbox⟩ := (holds_inf_iff _ _ _ _).mp hb
        have ⟨hpr, hpe'⟩ := (holds_inf_iff _ _ _ _).mp h2
        have h0 : Fin.append ![⟨θ, hθ.iVF⟩] b 0 = ⟨θ, hθ.iVF⟩ :=
          Fin.append_left ![⟨θ, hθ.iVF⟩] b (0 : Fin 1)
        have hrb : b (Fin.castAdd n 0) = r₀ := (hφr₀M _).mp (by
          have h := (holds_placeSpecE_model ϖ φr₀ ir (Fin.append ![⟨θ, hθ.iVF⟩] b)).mp hpr
          rw [h0] at h; simpa [ir, Fin.append_right] using h)
        have he'b : b (Fin.castAdd n 1) = c₂⁻¹ := (hφc₂InvM _).mp (by
          have h := (holds_placeSpecE_model ϖ φc₂Inv ie' (Fin.append ![⟨θ, hθ.iVF⟩] b)).mp hpe'
          rw [h0] at h; simpa [ie', Fin.append_right] using h)
        have hbox' : InBox c₂⁻¹ (b ∘ xy) := by
          simpa [ie', iy, xy, he'b, holds_inBoxParamsE_model, Function.comp_def, Fin.append_right]
            using hbox
        have hSU := base_subset_settingAtE hc S b
        have hry : b ∘ xry = Fin.append (fun _ : Fin 1 => r₀) (b ∘ xy) := by
          funext u
          refine Fin.addCases (fun j => ?_) (fun j => ?_) u
          · rw [Fin.eq_zero j]; simp [xry, hrb, Fin.append_left]
          · simp [xry, xy, Fin.append_right]
        have hRval : valAt (ifnBc hSU (Submodule.Quotient.mk F)) (b ∘ xry)
              (fun i => coord_mem_settingAtE hc S b (xry i)) =
            valAt (ifnBc (sce_le hSU (hSU hr₀S) (hSU hc₂InvS)) (𝔇.fam r₀ c₂⁻¹ hr₀ hc₂Inv))
              (b ∘ xy) (fun i => coord_mem_settingAtE hc S b (xy i)) := by
          refine (valAt_congr_E _ hry _
            (append_mem_base (fun _ => hSU hr₀S) (fun i => coord_mem_settingAtE hc S b (xy i)))).trans ?_
          exact hF (settingAtE hc S b) hSU r₀ hr₀ (hSU hr₀S) (b ∘ xy)
            (fun i => coord_mem_settingAtE hc S b (xy i)) le_rfl hr₀_le_c₂Inv hbox'
        rw [hRval, hF₀]
        dsimp only [f₀]
        rw [FourierSection5.Bdd.ifnBc_ifnBc])
    refine ⟨max N (max Nc₂0 N_spec), fun T hT ψ hψ y hy => ?_⟩
    have hTN : N < T.toPointedLocalField.p := (le_max_left _ _).trans_lt hT
    have hTc₂ : Nc₂0 < T.toPointedLocalField.p := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hT
    have hTs : N_spec < T.toPointedLocalField.p := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hT
    obtain ⟨_, _, _, hφr₀', _, hφc₂'⟩ := hN_spec T hTs
    let b : Fin p → T.toPointedLocalField.carrier := Fin.append ![r₀T T, (c₂T T)⁻¹] y
    have h0T : Fin.append ![T.theta] b 0 = T.theta := Fin.append_left ![T.theta] b (0 : Fin 1)
    have hγT : T.toPointedLocalField.HoldsAt γ (Fin.append ![T.theta] b) Fin.elim0 := by
      refine (holdsAt_inf_iff _ _ _ _).mpr ⟨(holdsAt_inf_iff _ _ _ _).mpr ⟨?_, ?_⟩, ?_⟩
      · rw [holdsAt_placeSpecE_local, h0T]
        simpa [b, ir, Fin.append_right, Fin.append_left] using (hφr₀' (r₀T T)).mpr rfl
      · rw [holdsAt_placeSpecE_local, h0T]
        simpa [b, ie', Fin.append_right, Fin.append_left] using (hφc₂' (c₂T T)⁻¹).mpr rfl
      · rw [holdsAt_inBoxParamsE_local _ _ _ _
          (by simpa [b, ie', Fin.append_right, Fin.append_left] using inv_ne_zero (hNc₂0 T hTc₂))]
        simpa [b, ie', iy, Function.comp_def, Fin.append_right, Fin.append_left] using hy
    have hby : b ∘ xy = y := funext (Fin.append_right _ y)
    have hry : b ∘ xry = Fin.append ![r₀T T] y := by
      funext u
      refine Fin.addCases (fun j => ?_) (fun j => ?_) u
      · rw [Fin.eq_zero j]; simp [b, xry, Fin.append_left]
      · simp [b, xry, Fin.append_right]
    simpa only [hby, hry] using hN T hTN ψ hψ b hγT
  -- Step 8: Constancy of `locCE R (r₀T, ·)` on cubes of radius `v_T(r₀T)` inside `InBoxL (c₂T T)⁻¹`.
  obtain ⟨N_inv, hN_inv⟩ := dist_bounded_range_inv_E hc D ϖ θ hU hθ S hS 𝔇 c₂⁻¹ c₂⁻¹ r₀
    hc₂Inv hc₂InvS (fun T => (c₂T T)⁻¹) (fun T => (c₂T T)⁻¹) r₀T hc₂InvT hc₂InvT hr₀T F hF R hR
  -- Combine all bounds.
  obtain ⟨N_eqE, hN_eqE⟩ := hRhat_eq_RhatE
  obtain ⟨N_R1, hN_R1⟩ := hR₁_eq_Rg₀
  obtain ⟨N_van, hN_van⟩ := hR₀_vanish
  obtain ⟨N_R0, hN_R0⟩ := hR₀_eq_R
  let bounds : Fin 16 → ℕ :=
    ![Ne0, Nc₁0, Nc₂0, Nr₀0, NE0, Nr₀c₁, Nr₀e, NeE, Nc₁E,
      N_int, N_eqE, N_R1, N_opow, N_four, N_van, max N_R0 N_inv]
  refine ⟨Finset.univ.sup bounds, fun T hT => ?_⟩
  let L := T.toPointedLocalField
  have hlarge (i : Fin 16) : bounds i < L.p :=
    (Finset.le_sup (f := bounds) (Finset.mem_univ i)).trans_lt hT
  have heT0 : eT T ≠ 0 := hNe0 T (hlarge 0)
  have hc₁T0 : c₁T T ≠ 0 := hNc₁0 T (hlarge 1)
  have hc₂T0 : c₂T T ≠ 0 := hNc₂0 T (hlarge 2)
  have hr₀T0 : r₀T T ≠ 0 := hNr₀0 T (hlarge 3)
  have hET0 : ET T ≠ 0 := hNE0 T (hlarge 4)
  have hTR0 : N_R0 < L.p := (le_max_left _ _).trans_lt (hlarge 15)
  have hTinv : N_inv < L.p := (le_max_right _ _).trans_lt (hlarge 15)
  refine ⟨heT0, hc₁T0, hc₂T0, hr₀T0, fun ψ hψ c a hc0 h2c hc1 ha s hsub hdis hcov => ?_⟩
  have haE : InBoxL (ET T) a :=
    (inBoxL_iff_vL hET0 a).mpr fun i =>
      (((inBoxL_iff_vL heT0 a).mp ha) i).trans (hNeE T (hlarge 7))
  have hcE : vL L.carrier c ≤ vL L.carrier (ET T) := hc1.trans (hNc₁E T (hlarge 8))
  have hpos : ((dxMeasure L.carrier n (cube L.carrier 0 (ordZ L.carrier (r₀T T)))).toReal : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (UniformAux.dxMeasure_cube_toReal_pos L.carrier 0 _).ne'
  have hr₀c₁T : vL L.carrier (r₀T T) ≤ vL L.carrier (c₁T T)⁻¹ := hNr₀c₁ T (hlarge 5)
  have hr₀eT : vL L.carrier (r₀T T) ≤ vL L.carrier (eT T)⁻¹ := hNr₀e T (hlarge 6)
  have hr₀c₂InvT : vL L.carrier (r₀T T) ≤ vL L.carrier (c₂T T)⁻¹ := by
    refine hr₀c₁T.trans ?_
    rw [map_inv₀, map_inv₀]
    exact inv_anti₀ (zero_lt_iff.mpr ((vL L.carrier).ne_zero_iff.mpr hc₂T0)) (h2c.trans hc1)
  have hR₀_const : ∀ b y, InBoxL (c₂T T)⁻¹ b → InBoxL (c₂T T)⁻¹ y →
      y ∈ cube L.carrier b (ordZ L.carrier (r₀T T)) →
      locCE hc ϖ θ hθ.iVF S hS R₀ T ψ y = locCE hc ϖ θ hθ.iVF S hS R₀ T ψ b := by
    intro b y hb hy hyb
    rw [hN_R0 T hTR0 ψ hψ y hy, hN_R0 T hTR0 ψ hψ b hb]
    exact (hN_inv T hTinv ψ hψ (r₀T T) (r₀T T) b y (inv_ne_zero hc₂T0) hr₀T0 hr₀T0
      le_rfl hr₀c₂InvT rfl hb hy hyb).symm
  have hbox_eq : cube L.carrier (0 : Fin n → L.carrier) (ordZ L.carrier (c₂T T)⁻¹ - 1) =
      {y : Fin n → L.carrier | ∀ i, vL L.carrier (y i) ≤ vL L.carrier (c₂T T)⁻¹} :=
    UniformAux.cube_zero_sub_one_eq_box L.carrier (inv_ne_zero hc₂T0)
  have hchain :
      ((dxMeasure L.carrier n (cube L.carrier 0 (ordZ L.carrier (r₀T T)))).toReal : ℂ) *
        locCE hc ϖ θ hθ.iVF S hS Rhat T ψ (Fin.append ![c] a) =
      ((dxMeasure L.carrier n (cube L.carrier 0 (ordZ L.carrier (r₀T T)))).toReal : ℂ) *
        ∑ b ∈ s, fourierDx L.carrier ψ ((cube L.carrier a (ordZ L.carrier c)).indicator 1) b *
          locCE hc ϖ θ hθ.iVF S hS R T ψ (Fin.append ![r₀T T] b) := by
    rw [hN_eqE T (hlarge 10) ψ hψ c hc0 h2c hc1 a ha,
      hN_int T (hlarge 9) ψ hψ c hc0 h2c hc1 a haE,
      ← integral_const_mul]
    have hcongr : ∫ x in cube L.carrier a (ordZ L.carrier c),
        ((dxMeasure L.carrier n (cube L.carrier 0 (ordZ L.carrier (r₀T T)))).toReal : ℂ) *
          locCE hc ϖ θ hθ.iVF S hS R₁ T ψ x ∂(dxMeasure L.carrier n) =
        ∫ x in cube L.carrier a (ordZ L.carrier c),
          fourierDx L.carrier ψ (locCE hc ϖ θ hθ.iVF S hS R₀ T ψ) x ∂(dxMeasure L.carrier n) := by
      refine setIntegral_congr_fun (UniformAux.measurableSet_cube L.carrier a _) fun x hx => ?_
      have hxE : InBoxL (ET T) x :=
        (inBoxL_iff_vL hET0 x).mpr
          (UniformAux.vL_le_of_mem_cube L.carrier hc0 ((inBoxL_iff_vL hET0 a).mp haE) hcE hx)
      rw [hN_R1 T (hlarge 11) ψ hψ x hxE, (hN_opow T (hlarge 12)).2 ψ hψ x,
        hN_four T (hlarge 13) ψ hψ x]
    rw [hcongr, integral_cube_fourierDx_of_dual_range_E L ψ hψ heT0 hc₂T0 hr₀T0 hc0
      h2c hc1 hr₀c₁T hr₀eT ha (locCE hc ϖ θ hθ.iVF S hS R₀ T ψ)
      (hN_van T (hlarge 14) ψ hψ) hR₀_const s hsub hdis hcov]
    congr 1
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbBox : InBoxL (c₂T T)⁻¹ b := by
      have hm := hsub b hb
      rw [hbox_eq] at hm
      exact (inBoxL_iff_vL (inv_ne_zero hc₂T0) b).mpr hm
    rw [hN_R0 T hTR0 ψ hψ b hbBox]
  exact mul_left_cancel₀ hpos hchain

set_option maxHeartbeats 800000 in
include hU hS in
/-- **Remark 6.1 (1), Proposition 3.7 (3) and the paragraph after it (Fourier transform of a
non-uniform distribution on a bounded range over `𝕊_{E,ϖ}`).**

"For an almost integrable function or a distribution that is not uniform, the argument applies to the
restriction to each bounded range of boxes and radii, but the bound `N` may depend on the range."

For a distribution `𝔇` over `𝕊_{E,ϖ}` and a bounded range `(e, c₁, c₂)` (the box `|x| ≤ |e|` and
radii between `v(c₁)` and `v(c₂)`, with `e, c₁, c₂ ∈ VF(𝕊_{E,ϖ}) \ {0}`), let `r₀ := fr c₁ e` (so
`|r₀| = min(|c₁|⁻¹, |e|⁻¹)`). There exist:
(i) specializations `eT, c₁T, c₂T, r₀T` of `e, c₁, c₂, r₀` along `𝔏_E` (`IsSpecOfE`);
(ii) representatives `(Fhat, Rhat)` of `fourierDist 𝔇` on `(e, c₁, c₂)` and `(F, R)` of `𝔇` on the
dual range `(c₂⁻¹, c₂⁻¹, r₀)`;
(iii) a single bound `N : ℕ` (depending on the range, but independent of the roots `ϑ_T` and
characters `ψ ∈ Ψ_T`)

such that for every `T : RootedLocalField D.P` with `p_T > N` and every `ψ ∈ Ψ_T`, there exist
cube-additive functions `DhatT` on `(eT, c₁T, c₂T)` (agreeing with `locCE Rhat`) and `DT` on the
dual range `((c₂T)⁻¹, (c₂T)⁻¹, r₀T)` (agreeing with `locCE R`), and for every cube `𝔬(a, v_T(c))`
of the range:
1. `𝓕_ψ(𝟙_{𝔬(a, v_T(c))})` lies in `schwartzOnRange T.toPointedLocalField (c₂T T)⁻¹ (r₀T T)`;
2. for the unique `ℂ`-linear extension `Φ` of `DT` to
   `schwartzOnRange T.toPointedLocalField (c₂T T)⁻¹ (r₀T T)` (`extend_cube_additive_on_range`),

   ```
   𝔇̂_{T,ψ}(𝔬(a, v_T(c))) = Φ(𝓕_ψ(𝟙_{𝔬(a, v_T(c))}));
   ```

3. equivalently, `𝓕_ψ(𝟙_{𝔬(a, v_T(c))})` is a finite linear combination of cube indicators of the
   dual range, and for every such representation

   ```
   𝓕_ψ(𝟙_{𝔬(a, v_T(c))}) = ∑_{p ∈ I} α(p) · 𝟙_{𝔬(p.1, p.2)},
   ```

   we have

   ```
   𝔇̂_{T,ψ}(𝔬(a, v_T(c))) = ∑_{p ∈ I} α(p) · 𝔇_{T,ψ}(𝔬(p.1, p.2)).
   ```
-/
theorem fourierDist_bounded_range_spec_E {n : ℕ} (𝔇 : Dist (fourierSetting hc S) n)
    (e c₁ c₂ : VF M) (he : e ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (heS : e.val ∈ (S.base : Set M)) (hc₁S : c₁.val ∈ (S.base : Set M))
    (hc₂S : c₂.val ∈ (S.base : Set M)) :
    let r₀ := fr c₁ e
    let e' := c₂⁻¹
    ∃ (eT c₁T c₂T r₀T : ∀ T : RootedLocalField D.P, T.toPointedLocalField.carrier),
      IsSpecOfE D.P ϖ θ e eT ∧ IsSpecOfE D.P ϖ θ c₁ c₁T ∧
      IsSpecOfE D.P ϖ θ c₂ c₂T ∧ IsSpecOfE D.P ϖ θ r₀ r₀T ∧
      ∃ (Fhat : IRep (fourierSetting hc S) (1 + n))
        (Rhat : Bounded.Rep (M := M) (S.base : Set M) (1 + (1 + n)))
        (F : IRep (fourierSetting hc S) (1 + n))
        (R : Bounded.Rep (M := M) (S.base : Set M) (1 + (1 + n))),
        (∀ (U : Setting M) (hSU : ((fourierSetting hc S).C.base : Set M) ⊆ U.C.base)
          (c : VF M) (hc0 : c ≠ 0) (hcU : c.val ∈ (U.C.base : Set M))
          (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)),
          Valued.v c₂ ≤ Valued.v c → Valued.v c ≤ Valued.v c₁ → InBox e x →
            valAt (ifnBc hSU (Submodule.Quotient.mk Fhat)) (Fin.append (fun _ : Fin 1 => c) x)
              (append_mem_base (fun _ => hcU) hx) =
            valAt (ifnBc (sce_le hSU hcU (hSU heS)) ((fourierDist 𝔇).fam c e hc0 he)) x hx) ∧
        Quotient.mk _ Rhat = Fhat.1 ∧
        (∀ (U : Setting M) (hSU : ((fourierSetting hc S).C.base : Set M) ⊆ U.C.base)
          (r : VF M) (hr0 : r ≠ 0) (hrU : r.val ∈ (U.C.base : Set M))
          (y : Fin n → VF M) (hy : ∀ i, (y i).val ∈ (U.C.base : Set M)),
          Valued.v r₀ ≤ Valued.v r → Valued.v r ≤ Valued.v e' → InBox e' y →
            valAt (ifnBc hSU (Submodule.Quotient.mk F)) (Fin.append (fun _ : Fin 1 => r) y)
              (append_mem_base (fun _ => hrU) hy) =
            valAt (ifnBc (sce_le hSU hrU (hSU (base_inv (S := fourierSetting hc S) hc₂S)))
              (𝔇.fam r e' hr0 (inv_ne_zero hc₂))) y hy) ∧
        Quotient.mk _ R = F.1 ∧
        ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
          eT T ≠ 0 ∧ c₁T T ≠ 0 ∧ c₂T T ≠ 0 ∧ r₀T T ≠ 0 ∧
          ∀ (ψ : AddChar T.toPointedLocalField.carrier ℂ)
            (hψ : ψ ∈ Psi T.toPointedLocalField.carrier),
            ∃ (DhatT DT : (Fin n → T.toPointedLocalField.carrier) → ℤ → ℂ),
              CubeAdditiveOnRange T.toPointedLocalField (eT T) (c₁T T) (c₂T T) DhatT ∧
              (∀ (c : T.toPointedLocalField.carrier), c ≠ 0 →
                vL T.toPointedLocalField.carrier (c₂T T) ≤ vL T.toPointedLocalField.carrier c →
                vL T.toPointedLocalField.carrier c ≤ vL T.toPointedLocalField.carrier (c₁T T) →
                ∀ a, InBoxL (eT T) a →
                  DhatT a (ordZ T.toPointedLocalField.carrier c) =
                    locCE hc ϖ θ hθ.iVF S hS Rhat T ψ (Fin.append ![c] a)) ∧
              CubeAdditiveOnRange T.toPointedLocalField (c₂T T)⁻¹ (c₂T T)⁻¹ (r₀T T) DT ∧
              (∀ (r : T.toPointedLocalField.carrier), r ≠ 0 →
                vL T.toPointedLocalField.carrier (r₀T T) ≤ vL T.toPointedLocalField.carrier r →
                vL T.toPointedLocalField.carrier r ≤ vL T.toPointedLocalField.carrier (c₂T T)⁻¹ →
                ∀ y, InBoxL (c₂T T)⁻¹ y →
                  DT y (ordZ T.toPointedLocalField.carrier r) =
                    locCE hc ϖ θ hθ.iVF S hS R T ψ (Fin.append ![r] y)) ∧
              ∀ (c : T.toPointedLocalField.carrier) (a : Fin n → T.toPointedLocalField.carrier),
                c ≠ 0 →
                vL T.toPointedLocalField.carrier (c₂T T) ≤ vL T.toPointedLocalField.carrier c →
                vL T.toPointedLocalField.carrier c ≤ vL T.toPointedLocalField.carrier (c₁T T) →
                InBoxL (eT T) a →
                (∃ hmem : (⟨fourierDx T.toPointedLocalField.carrier ψ
                      ((cube T.toPointedLocalField.carrier a
                        (ordZ T.toPointedLocalField.carrier c)).indicator 1),
                    fourierDx_mem T.toPointedLocalField.carrier ψ hψ
                      ⟨_, cubeIndicator_mem T.toPointedLocalField.carrier a _⟩⟩ :
                      schwartzBruhat T.toPointedLocalField.carrier n) ∈
                    schwartzOnRange T.toPointedLocalField (c₂T T)⁻¹ (r₀T T),
                  ∀ Φ : schwartzOnRange T.toPointedLocalField (c₂T T)⁻¹ (r₀T T) →ₗ[ℂ] ℂ,
                    (∀ b γ, InBoxL (c₂T T)⁻¹ b →
                      ordZ T.toPointedLocalField.carrier (c₂T T)⁻¹ ≤ γ →
                      γ ≤ ordZ T.toPointedLocalField.carrier (r₀T T) → ∀ hm,
                      Φ ⟨⟨(cube T.toPointedLocalField.carrier b γ).indicator 1,
                          cubeIndicator_mem T.toPointedLocalField.carrier b γ⟩, hm⟩ = DT b γ) →
                    DhatT a (ordZ T.toPointedLocalField.carrier c) =
                      Φ ⟨⟨fourierDx T.toPointedLocalField.carrier ψ
                          ((cube T.toPointedLocalField.carrier a
                            (ordZ T.toPointedLocalField.carrier c)).indicator 1),
                        fourierDx_mem T.toPointedLocalField.carrier ψ hψ
                          ⟨_, cubeIndicator_mem T.toPointedLocalField.carrier a _⟩⟩, hmem⟩) ∧
                (∃ (I : Finset ((Fin n → T.toPointedLocalField.carrier) × ℤ))
                    (α : ((Fin n → T.toPointedLocalField.carrier) × ℤ) → ℂ),
                  (∀ p ∈ I, InBoxL (c₂T T)⁻¹ p.1 ∧
                    ordZ T.toPointedLocalField.carrier (c₂T T)⁻¹ ≤ p.2 ∧
                    p.2 ≤ ordZ T.toPointedLocalField.carrier (r₀T T)) ∧
                  (∀ y, fourierDx T.toPointedLocalField.carrier ψ
                      ((cube T.toPointedLocalField.carrier a
                        (ordZ T.toPointedLocalField.carrier c)).indicator 1) y =
                    ∑ p ∈ I, α p * (cube T.toPointedLocalField.carrier p.1 p.2).indicator 1 y)) ∧
                (∀ (I : Finset ((Fin n → T.toPointedLocalField.carrier) × ℤ))
                    (α : ((Fin n → T.toPointedLocalField.carrier) × ℤ) → ℂ),
                  (∀ p ∈ I, InBoxL (c₂T T)⁻¹ p.1 ∧
                    ordZ T.toPointedLocalField.carrier (c₂T T)⁻¹ ≤ p.2 ∧
                    p.2 ≤ ordZ T.toPointedLocalField.carrier (r₀T T)) →
                  (∀ y, fourierDx T.toPointedLocalField.carrier ψ
                      ((cube T.toPointedLocalField.carrier a
                        (ordZ T.toPointedLocalField.carrier c)).indicator 1) y =
                    ∑ p ∈ I, α p * (cube T.toPointedLocalField.carrier p.1 p.2).indicator 1 y) →
                  DhatT a (ordZ T.toPointedLocalField.carrier c) = ∑ p ∈ I, α p * DT p.1 p.2) := by
  let r₀ := fr c₁ e
  have hr₀ : r₀ ≠ 0 := fr_ne_zero hc₁ he
  have hr₀S : r₀.val ∈ (S.base : Set M) := fr_mem (T := fourierSetting hc S) hc₁S heS
  have hc₂Inv : c₂⁻¹ ≠ 0 := inv_ne_zero hc₂
  have hc₂InvS : (c₂⁻¹).val ∈ (S.base : Set M) := base_inv (S := fourierSetting hc S) hc₂S
  obtain ⟨eT, c₁T, c₂T, heSpec, hc₁Spec, hc₂Spec, Fhat, Rhat, hFhat, hRhat, N₁, hN₁⟩ :=
    dist_bounded_range_spec_E hc D ϖ θ hU hθ S hS (fourierDist 𝔇) e c₁ c₂ he hc₁ hc₂ heS hc₁S hc₂S
  obtain ⟨e'T, c'₁T, r₀T, he'Spec, hc'₁Spec, hr₀Spec, F, R, hF, hR, N₂, hN₂⟩ :=
    dist_bounded_range_spec_E hc D ϖ θ hU hθ S hS 𝔇 c₂⁻¹ c₂⁻¹ r₀ hc₂Inv hc₂Inv hr₀ hc₂InvS hc₂InvS hr₀S
  have hc₂InvSpec : IsSpecOfE D.P ϖ θ c₂⁻¹ (fun T => (c₂T T)⁻¹) :=
    isSpecOfE_inv hc D ϖ θ hU hθ S hS hc₂ hc₂S hc₂Spec
  have hc₁InvSpec : IsSpecOfE D.P ϖ θ c₁⁻¹ (fun T => (c₁T T)⁻¹) :=
    isSpecOfE_inv hc D ϖ θ hU hθ S hS hc₁ hc₁S hc₁Spec
  have heInvSpec : IsSpecOfE D.P ϖ θ e⁻¹ (fun T => (eT T)⁻¹) :=
    isSpecOfE_inv hc D ϖ θ hU hθ S hS he heS heSpec
  obtain ⟨Ne', hNe'⟩ := (eventually_largePE_iff _).mp (he'Spec.eventually_eq hU hθ hc₂InvSpec)
  obtain ⟨Nc'₁, hNc'₁⟩ := (eventually_largePE_iff _).mp (hc'₁Spec.eventually_eq hU hθ hc₂InvSpec)
  obtain ⟨Nr₀c₁, hNr₀c₁⟩ := localVal_le_of_IsSpecOfE hU hθ hr₀Spec hc₁InvSpec (fr_le_c c₁ e)
  obtain ⟨Nr₀e, hNr₀e⟩ := localVal_le_of_IsSpecOfE hU hθ hr₀Spec heInvSpec (fr_le_e c₁ e)
  obtain ⟨N₃, hN₃⟩ := fourierDist_bounded_range_fourier_E hc D ϖ θ hU hθ S hS 𝔇 e c₁ c₂ he hc₁ hc₂
    heS hc₁S hc₂S Fhat Rhat hRhat hFhat F R hR hF eT c₁T c₂T r₀T heSpec hc₁Spec hc₂Spec hr₀Spec
  refine ⟨eT, c₁T, c₂T, r₀T, heSpec, hc₁Spec, hc₂Spec, hr₀Spec,
    Fhat, Rhat, F, R, hFhat, hRhat, hF, hR, ?_⟩
  let bounds : Fin 7 → ℕ := ![N₁, N₂, N₃, Ne', Nc'₁, Nr₀c₁, Nr₀e]
  refine ⟨Finset.univ.sup bounds, fun T hT => ?_⟩
  let L := T.toPointedLocalField
  have hlarge (i : Fin 7) : bounds i < L.p :=
    (Finset.le_sup (f := bounds) (Finset.mem_univ i)).trans_lt hT
  obtain ⟨heT0, hc₁T0, hc₂T0, hDhat⟩ := hN₁ T (hlarge 0)
  obtain ⟨_, _, hr₀T0, hD⟩ := hN₂ T (hlarge 1)
  obtain ⟨_, _, _, _, hFour⟩ := hN₃ T (hlarge 2)
  have he'eq : e'T T = (c₂T T)⁻¹ := hNe' T (hlarge 3)
  have hc'₁eq : c'₁T T = (c₂T T)⁻¹ := hNc'₁ T (hlarge 4)
  have hr₀c₁T : vL L.carrier (r₀T T) ≤ vL L.carrier (c₁T T)⁻¹ := hNr₀c₁ T (hlarge 5)
  have hr₀eT : vL L.carrier (r₀T T) ≤ vL L.carrier (eT T)⁻¹ := hNr₀e T (hlarge 6)
  refine ⟨heT0, hc₁T0, hc₂T0, hr₀T0, fun ψ hψ => ?_⟩
  obtain ⟨DhatT, hDhatAdd, hDhatAgree⟩ := hDhat ψ hψ
  obtain ⟨DT, hDTAdd, hDTAgree⟩ := hD ψ hψ
  rw [he'eq, hc'₁eq] at hDTAdd hDTAgree
  refine ⟨DhatT, DT, hDhatAdd, hDhatAgree, hDTAdd, hDTAgree, fun c a hc0 h2c hc1 ha => ?_⟩
  have hc₂Inv0 : (c₂T T)⁻¹ ≠ 0 := inv_ne_zero hc₂T0
  have hr₀c₂InvT : vL L.carrier (r₀T T) ≤ vL L.carrier (c₂T T)⁻¹ := by
    refine hr₀c₁T.trans ?_
    rw [map_inv₀, map_inv₀]
    exact inv_anti₀ (zero_lt_iff.mpr ((vL L.carrier).ne_zero_iff.mpr hc₂T0)) (h2c.trans hc1)
  have hmem : (⟨fourierDx L.carrier ψ ((cube L.carrier a (ordZ L.carrier c)).indicator 1),
      fourierDx_mem L.carrier ψ hψ ⟨_, cubeIndicator_mem L.carrier a _⟩⟩ :
        schwartzBruhat L.carrier n) ∈ schwartzOnRange L (c₂T T)⁻¹ (r₀T T) :=
    fourierDx_cubeIndicator_mem_schwartzOnRange L ψ hψ heT0 hc₁T0 hc₂T0 hr₀T0 hc0
      h2c hc1 hr₀c₁T hr₀eT ha
  have hord : ordZ L.carrier (c₂T T)⁻¹ - 1 ≤ ordZ L.carrier (r₀T T) := by
    have hle : ordZ L.carrier (c₂T T)⁻¹ ≤ ordZ L.carrier (r₀T T) :=
      (vL_le_iff hr₀T0 hc₂Inv0).mp hr₀c₂InvT
    omega
  obtain ⟨s, hsub, hdis, hcov⟩ := UniformAux.exists_cube_partition L.carrier (0 : Fin n → L.carrier) hord
  have hbox_eq : cube L.carrier (0 : Fin n → L.carrier) (ordZ L.carrier (c₂T T)⁻¹ - 1) =
      {y : Fin n → L.carrier | ∀ i, vL L.carrier (y i) ≤ vL L.carrier (c₂T T)⁻¹} :=
    UniformAux.cube_zero_sub_one_eq_box L.carrier hc₂Inv0
  have hsubBox : ∀ b ∈ s, InBoxL (c₂T T)⁻¹ b := fun b hb => by
    have hm := hsub b hb
    rw [hbox_eq] at hm
    exact (inBoxL_iff_vL hc₂Inv0 b).mpr hm
  have hDhat_sum : DhatT a (ordZ L.carrier c) =
      ∑ b ∈ s, fourierDx L.carrier ψ ((cube L.carrier a (ordZ L.carrier c)).indicator 1) b *
        DT b (ordZ L.carrier (r₀T T)) := by
    rw [hDhatAgree c hc0 h2c hc1 a ha, hFour ψ hψ c a hc0 h2c hc1 ha s hsub hdis hcov]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [hDTAgree (r₀T T) hr₀T0 le_rfl hr₀c₂InvT b (hsubBox b hb)]
  have hTeval (Φ : schwartzOnRange L (c₂T T)⁻¹ (r₀T T) →ₗ[ℂ] ℂ)
      (hΦ : ∀ b γ (hb : InBoxL (c₂T T)⁻¹ b) (h₁ : ordZ L.carrier (c₂T T)⁻¹ ≤ γ)
        (h₂ : γ ≤ ordZ L.carrier (r₀T T)) (hm),
        Φ ⟨⟨(cube L.carrier b γ).indicator 1, cubeIndicator_mem L.carrier b γ⟩, hm⟩ = DT b γ) :
      DhatT a (ordZ L.carrier c) =
        Φ ⟨⟨fourierDx L.carrier ψ ((cube L.carrier a (ordZ L.carrier c)).indicator 1),
          fourierDx_mem L.carrier ψ hψ ⟨_, cubeIndicator_mem L.carrier a _⟩⟩, hmem⟩ := by
    rw [hDhat_sum]
    exact (evalOnRange_eq_partition_sum L hc₂Inv0 hc₂Inv0 hr₀T0 hr₀c₂InvT le_rfl DT Φ hΦ
      s hsub hdis hcov ⟨_, hmem⟩).symm
  refine ⟨⟨hmem, hTeval⟩, ?_, ?_⟩
  · let I : Finset ((Fin n → L.carrier) × ℤ) := s.image (fun b => (b, ordZ L.carrier (r₀T T)))
    let α : ((Fin n → L.carrier) × ℤ) → ℂ := fun p =>
      fourierDx L.carrier ψ ((cube L.carrier a (ordZ L.carrier c)).indicator 1) p.1
    refine ⟨I, α, ?_, ?_⟩
    · intro p hp
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hp
      exact ⟨hsubBox b hb, (vL_le_iff hr₀T0 hc₂Inv0).mp hr₀c₂InvT, le_rfl⟩
    · intro y
      rw [Finset.sum_image (fun b₁ _ b₂ _ heq => congrArg Prod.fst heq)]
      exact schwartzOnRange_eq_sum_partition L hc₂Inv0 hr₀T0 hr₀c₂InvT s hsub hdis hcov ⟨_, hmem⟩ y
  · intro I α hI hdecomp
    obtain ⟨Φ, hΦ, _⟩ :=
      extend_cube_additive_on_range L hc₂Inv0 hc₂Inv0 hr₀T0 hr₀c₂InvT le_rfl DT hDTAdd
    have hΦ' : ∀ b γ (hb : InBoxL (c₂T T)⁻¹ b) (h₁ : ordZ L.carrier (c₂T T)⁻¹ ≤ γ)
        (h₂ : γ ≤ ordZ L.carrier (r₀T T)) (hm),
        Φ ⟨⟨(cube L.carrier b γ).indicator 1, cubeIndicator_mem L.carrier b γ⟩, hm⟩ = DT b γ :=
      fun b γ hb h₁ h₂ _ => hΦ b γ hb h₁ h₂
    rw [hTeval Φ hΦ']
    exact evalOnRange_eq_sum_cubes L hc₂Inv0 hc₂Inv0 le_rfl DT Φ hΦ' ⟨_, hmem⟩ I α hI hdecomp

include hU hS in
/-- **Remark 6.1 (1), Proposition 3.7 (3) and the paragraph after it (linear-functional form on
one bounded range over `𝕊_{E,ϖ}`).**

When the range `(e, c₁, c₂)` over `𝕊_{E,ϖ}` satisfies:
(i) `|c₂| ≤ |c₁|`;
(ii) `|c₁| ≤ |e|` (so the cubes of the range lie inside the box `|x| ≤ |e|`, matching
`almostInt_bounded_range_dist_E`),

both the specialization `DhatT` of `fourierDist 𝔇` on `(e, c₁, c₂)` and the specialization `DT` of
`𝔇` on the dual range `(c₂⁻¹, c₂⁻¹, fr c₁ e)` extend uniquely to linear functionals `T_Dhat` on
`schwartzOnRange T.toPointedLocalField eT c₂T` and `T_D` on
`schwartzOnRange T.toPointedLocalField (c₂T)⁻¹ r₀T`, `𝓕_ψ` maps the former subspace into the
latter, and

```
T_{𝔇̂}(φ) = T_𝔇(𝓕_ψ φ)
```

for every `φ ∈ schwartzOnRange T.toPointedLocalField eT c₂T`, for `p_T > N` with one bound `N`
depending on the range (independent of the choice of roots `ϑ_T` and characters `ψ ∈ Ψ_T`). -/
theorem fourierDist_bounded_range_linear_E {n : ℕ} (𝔇 : Dist (fourierSetting hc S) n)
    (e c₁ c₂ : VF M) (he : e ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (heS : e.val ∈ (S.base : Set M)) (hc₁S : c₁.val ∈ (S.base : Set M))
    (hc₂S : c₂.val ∈ (S.base : Set M))
    (h₂₁ : Valued.v c₂ ≤ Valued.v c₁) (h₁e : Valued.v c₁ ≤ Valued.v e) :
    let r₀ := fr c₁ e
    ∃ (eT c₁T c₂T r₀T : ∀ T : RootedLocalField D.P, T.toPointedLocalField.carrier),
      IsSpecOfE D.P ϖ θ e eT ∧ IsSpecOfE D.P ϖ θ c₁ c₁T ∧
      IsSpecOfE D.P ϖ θ c₂ c₂T ∧ IsSpecOfE D.P ϖ θ r₀ r₀T ∧
      ∃ (Fhat : IRep (fourierSetting hc S) (1 + n))
        (Rhat : Bounded.Rep (M := M) (S.base : Set M) (1 + (1 + n)))
        (F : IRep (fourierSetting hc S) (1 + n))
        (R : Bounded.Rep (M := M) (S.base : Set M) (1 + (1 + n))),
        (∀ (U : Setting M) (hSU : ((fourierSetting hc S).C.base : Set M) ⊆ U.C.base)
          (c : VF M) (hc0 : c ≠ 0) (hcU : c.val ∈ (U.C.base : Set M))
          (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)),
          Valued.v c₂ ≤ Valued.v c → Valued.v c ≤ Valued.v c₁ → InBox e x →
            valAt (ifnBc hSU (Submodule.Quotient.mk Fhat)) (Fin.append (fun _ : Fin 1 => c) x)
              (append_mem_base (fun _ => hcU) hx) =
            valAt (ifnBc (sce_le hSU hcU (hSU heS)) ((fourierDist 𝔇).fam c e hc0 he)) x hx) ∧
        Quotient.mk _ Rhat = Fhat.1 ∧
        (∀ (U : Setting M) (hSU : ((fourierSetting hc S).C.base : Set M) ⊆ U.C.base)
          (r : VF M) (hr0 : r ≠ 0) (hrU : r.val ∈ (U.C.base : Set M))
          (y : Fin n → VF M) (hy : ∀ i, (y i).val ∈ (U.C.base : Set M)),
          Valued.v r₀ ≤ Valued.v r → Valued.v r ≤ Valued.v c₂⁻¹ → InBox c₂⁻¹ y →
            valAt (ifnBc hSU (Submodule.Quotient.mk F)) (Fin.append (fun _ : Fin 1 => r) y)
              (append_mem_base (fun _ => hrU) hy) =
            valAt (ifnBc (sce_le hSU hrU (hSU (base_inv (S := fourierSetting hc S) hc₂S)))
              (𝔇.fam r c₂⁻¹ hr0 (inv_ne_zero hc₂))) y hy) ∧
        Quotient.mk _ R = F.1 ∧
        ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
          eT T ≠ 0 ∧ c₁T T ≠ 0 ∧ c₂T T ≠ 0 ∧ r₀T T ≠ 0 ∧
          ∀ (ψ : AddChar T.toPointedLocalField.carrier ℂ)
            (hψ : ψ ∈ Psi T.toPointedLocalField.carrier),
            ∃ (T_Dhat : schwartzOnRange T.toPointedLocalField (eT T) (c₂T T) →ₗ[ℂ] ℂ)
              (T_D : schwartzOnRange T.toPointedLocalField (c₂T T)⁻¹ (r₀T T) →ₗ[ℂ] ℂ),
              (∀ (c : T.toPointedLocalField.carrier) (a : Fin n → T.toPointedLocalField.carrier),
                c ≠ 0 →
                vL T.toPointedLocalField.carrier (c₂T T) ≤ vL T.toPointedLocalField.carrier c →
                vL T.toPointedLocalField.carrier c ≤ vL T.toPointedLocalField.carrier (c₁T T) →
                InBoxL (eT T) a → ∀ hm,
                  T_Dhat ⟨⟨(cube T.toPointedLocalField.carrier a
                        (ordZ T.toPointedLocalField.carrier c)).indicator 1,
                      cubeIndicator_mem T.toPointedLocalField.carrier a _⟩, hm⟩ =
                    locCE hc ϖ θ hθ.iVF S hS Rhat T ψ (Fin.append ![c] a)) ∧
              (∀ (r : T.toPointedLocalField.carrier) (y : Fin n → T.toPointedLocalField.carrier),
                r ≠ 0 →
                vL T.toPointedLocalField.carrier (r₀T T) ≤ vL T.toPointedLocalField.carrier r →
                vL T.toPointedLocalField.carrier r ≤ vL T.toPointedLocalField.carrier (c₂T T)⁻¹ →
                InBoxL (c₂T T)⁻¹ y → ∀ hm,
                  T_D ⟨⟨(cube T.toPointedLocalField.carrier y
                        (ordZ T.toPointedLocalField.carrier r)).indicator 1,
                      cubeIndicator_mem T.toPointedLocalField.carrier y _⟩, hm⟩ =
                    locCE hc ϖ θ hθ.iVF S hS R T ψ (Fin.append ![r] y)) ∧
              ∀ φ : schwartzOnRange T.toPointedLocalField (eT T) (c₂T T),
                ∃ hmem : (⟨fourierDx T.toPointedLocalField.carrier ψ φ.1.1,
                      fourierDx_mem T.toPointedLocalField.carrier ψ hψ φ.1⟩ :
                    schwartzBruhat T.toPointedLocalField.carrier n) ∈
                  schwartzOnRange T.toPointedLocalField (c₂T T)⁻¹ (r₀T T),
                  T_Dhat φ = T_D ⟨⟨fourierDx T.toPointedLocalField.carrier ψ φ.1.1,
                    fourierDx_mem T.toPointedLocalField.carrier ψ hψ φ.1⟩, hmem⟩ := by
  obtain ⟨eT, c₁T, c₂T, r₀T, heSpec, hc₁Spec, hc₂Spec, hr₀Spec,
    Fhat, Rhat, F, R, hFhat, hRhat, hF, hR, N₀, hN₀⟩ :=
    fourierDist_bounded_range_spec_E hc D ϖ θ hU hθ S hS 𝔇 e c₁ c₂ he hc₁ hc₂ heS hc₁S hc₂S
  have hc₁InvSpec : IsSpecOfE D.P ϖ θ c₁⁻¹ (fun T => (c₁T T)⁻¹) :=
    isSpecOfE_inv hc D ϖ θ hU hθ S hS hc₁ hc₁S hc₁Spec
  have heInvSpec : IsSpecOfE D.P ϖ θ e⁻¹ (fun T => (eT T)⁻¹) :=
    isSpecOfE_inv hc D ϖ θ hU hθ S hS he heS heSpec
  obtain ⟨N₂₁, hN₂₁⟩ := localVal_le_of_IsSpecOfE hU hθ hc₂Spec hc₁Spec h₂₁
  obtain ⟨N₁e, hN₁e⟩ := localVal_le_of_IsSpecOfE hU hθ hc₁Spec heSpec h₁e
  obtain ⟨Nr₀c₁, hNr₀c₁⟩ := localVal_le_of_IsSpecOfE hU hθ hr₀Spec hc₁InvSpec (fr_le_c c₁ e)
  obtain ⟨Nr₀e, hNr₀e⟩ := localVal_le_of_IsSpecOfE hU hθ hr₀Spec heInvSpec (fr_le_e c₁ e)
  refine ⟨eT, c₁T, c₂T, r₀T, heSpec, hc₁Spec, hc₂Spec, hr₀Spec,
    Fhat, Rhat, F, R, hFhat, hRhat, hF, hR,
    max N₀ (max (max N₂₁ N₁e) (max Nr₀c₁ Nr₀e)), fun T hT => ?_⟩
  let L := T.toPointedLocalField
  have hT0 : N₀ < L.p := (le_max_left _ _).trans_lt hT
  have hT21 : N₂₁ < L.p :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans_lt hT
  have hT1e : N₁e < L.p :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans_lt hT
  have hTr₀c₁ : Nr₀c₁ < L.p :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hT
  have hTr₀e : Nr₀e < L.p :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hT
  obtain ⟨heT0, hc₁T0, hc₂T0, hr₀T0, hSpec⟩ := hN₀ T hT0
  have h₂₁T : vL L.carrier (c₂T T) ≤ vL L.carrier (c₁T T) := hN₂₁ T hT21
  have h₁eT : vL L.carrier (c₁T T) ≤ vL L.carrier (eT T) := hN₁e T hT1e
  have h₂eT : vL L.carrier (c₂T T) ≤ vL L.carrier (eT T) := h₂₁T.trans h₁eT
  have hr₀c₁T : vL L.carrier (r₀T T) ≤ vL L.carrier (c₁T T)⁻¹ := hNr₀c₁ T hTr₀c₁
  have hr₀eT : vL L.carrier (r₀T T) ≤ vL L.carrier (eT T)⁻¹ := hNr₀e T hTr₀e
  have hc₂Inv0 : (c₂T T)⁻¹ ≠ 0 := inv_ne_zero hc₂T0
  have hr₀c₂InvT : vL L.carrier (r₀T T) ≤ vL L.carrier (c₂T T)⁻¹ := by
    refine hr₀c₁T.trans ?_
    rw [map_inv₀, map_inv₀]
    exact inv_anti₀ (zero_lt_iff.mpr ((vL L.carrier).ne_zero_iff.mpr hc₂T0)) h₂₁T
  refine ⟨heT0, hc₁T0, hc₂T0, hr₀T0, fun ψ hψ => ?_⟩
  obtain ⟨DhatT, DT, hDhatAdd, hDhatAgree, hDTAdd, hDTAgree, hFour⟩ := hSpec ψ hψ
  obtain ⟨T_Dhat, hT_Dhat, _⟩ :=
    extend_cube_additive_on_range L heT0 hc₁T0 hc₂T0 h₂₁T h₁eT DhatT hDhatAdd
  obtain ⟨T_D, hT_D, _⟩ :=
    extend_cube_additive_on_range L hc₂Inv0 hc₂Inv0 hr₀T0 hr₀c₂InvT le_rfl DT hDTAdd
  refine ⟨T_Dhat, T_D, ?_, ?_, ?_⟩
  · intro c a hc0 h2c hc1 ha hm
    rw [← hDhatAgree c hc0 h2c hc1 a ha]
    exact hT_Dhat a (ordZ L.carrier c) ha ((vL_le_iff hc0 hc₁T0).mp hc1) ((vL_le_iff hc₂T0 hc0).mp h2c)
  · intro r y hr0 hlo hhi hy hm
    rw [← hDTAgree r hr0 hlo hhi y hy]
    exact hT_D y (ordZ L.carrier r) hy ((vL_le_iff hr0 hc₂Inv0).mp hhi) ((vL_le_iff hr₀T0 hr0).mp hlo)
  · intro φ
    have hmem : (⟨fourierDx L.carrier ψ φ.1.1, fourierDx_mem L.carrier ψ hψ φ.1⟩ :
        schwartzBruhat L.carrier n) ∈ schwartzOnRange L (c₂T T)⁻¹ (r₀T T) :=
      fourierDx_mem_schwartzOnRange L ψ hψ heT0 hc₁T0 hc₂T0 hr₀T0 h₂₁T h₁eT hr₀c₁T hr₀eT φ
    refine ⟨hmem, ?_⟩
    have hord : ordZ L.carrier (eT T) - 1 ≤ ordZ L.carrier (c₂T T) := by
      have hle : ordZ L.carrier (eT T) ≤ ordZ L.carrier (c₂T T) := (vL_le_iff hc₂T0 heT0).mp h₂eT
      omega
    obtain ⟨s, hsub, hdis, hcov⟩ := UniformAux.exists_cube_partition L.carrier (0 : Fin n → L.carrier) hord
    have hbox_eq : cube L.carrier (0 : Fin n → L.carrier) (ordZ L.carrier (eT T) - 1) =
        {x : Fin n → L.carrier | ∀ i, vL L.carrier (x i) ≤ vL L.carrier (eT T)} :=
      UniformAux.cube_zero_sub_one_eq_box L.carrier heT0
    have hsubBox : ∀ b ∈ s, InBoxL (eT T) b := fun b hb => by
      have hm := hsub b hb
      rw [hbox_eq] at hm
      exact (inBoxL_iff_vL heT0 b).mpr hm
    have hfour_eq : (⟨⟨fourierDx L.carrier ψ φ.1.1, fourierDx_mem L.carrier ψ hψ φ.1⟩, hmem⟩ :
        schwartzOnRange L (c₂T T)⁻¹ (r₀T T)) =
        ∑ b ∈ s.attach, φ.1.1 b.1 •
          (⟨⟨fourierDx L.carrier ψ ((cube L.carrier b.1 (ordZ L.carrier (c₂T T))).indicator 1),
              fourierDx_mem L.carrier ψ hψ ⟨_, cubeIndicator_mem L.carrier b.1 _⟩⟩,
            fourierDx_cubeIndicator_mem_schwartzOnRange L ψ hψ heT0 hc₁T0 hc₂T0 hr₀T0 hc₂T0
              le_rfl h₂₁T hr₀c₁T hr₀eT (hsubBox b.1 b.2)⟩ :
            schwartzOnRange L (c₂T T)⁻¹ (r₀T T)) := by
      apply Subtype.ext
      apply Subtype.ext
      funext y
      simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
      have hφ1 : φ.1 = ∑ b ∈ s.attach, φ.1.1 b.1 •
          (⟨(cube L.carrier b.1 (ordZ L.carrier (c₂T T))).indicator 1, cubeIndicator_mem L.carrier b.1 _⟩ :
            schwartzBruhat L.carrier n) := by
        apply Subtype.ext
        funext x
        simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_attach s (fun b => φ.1.1 b * (cube L.carrier b (ordZ L.carrier (c₂T T))).indicator 1 x)]
        exact schwartzOnRange_eq_sum_partition L heT0 hc₂T0 h₂eT s hsub hdis hcov φ x
      conv_lhs => rw [hφ1]
      rw [fourierDx_finset_sum_E L ψ hψ]
      refine Finset.sum_congr rfl fun b _ => ?_
      exact UniformAux.fourierDx_smul L.carrier ψ (φ.1.1 b.1) ⟨_, cubeIndicator_mem L.carrier b.1 _⟩ y
    rw [hfour_eq, map_sum, evalOnRange_eq_partition_sum L heT0 hc₁T0 hc₂T0 h₂₁T h₁eT DhatT T_Dhat
        (fun a γ ha h₁ h₂ _ => hT_Dhat a γ ha h₁ h₂) s hsub hdis hcov φ,
      ← Finset.sum_attach s (fun b => φ.1.1 b * DhatT b (ordZ L.carrier (c₂T T)))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, smul_eq_mul]
    congr 1
    obtain ⟨⟨_, hEval⟩, _, _⟩ := hFour (c₂T T) b.1 hc₂T0 le_rfl h₂₁T (hsubBox b.1 b.2)
    exact hEval T_D (fun y γ hy h₁ h₂ _ => hT_D y γ hy h₁ h₂)

end FourierBoundedRangeE

end SpecializingHK.PaperIII.Section6
