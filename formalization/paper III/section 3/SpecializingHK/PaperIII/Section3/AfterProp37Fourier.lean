import SpecializingHK.PaperIII.Section3.AfterProp37Dist

/-!
# Paper III, §3.4: the Fourier transform of a distribution on a bounded range

Proposition 3.7 (3) and the paragraph after it: "For an almost integrable function or a distribution that
is not uniform, the argument applies to the restriction to each bounded range of boxes and radii, but the
bound `N` may depend on the range."

For a distribution `𝔇` over `𝕊_ϖ` (not necessarily uniform) and a bounded range given by a box `|x| ≤ |e|`
and radii between `v(c₁)` and `v(c₂)` (`e, c₁, c₂ ∈ VF(𝕊_ϖ) \ {0}`, in the encoding of
`dist_bounded_range_spec`), the Fourier transform of the characteristic function of any open cube
`𝔬(a, v_L(c))` of the range is supported in the dual box `|y| ≤ |c₂|⁻¹` and constant on open cubes of
radius `v_L(r₀)`, where `r₀ = fr c₁ e` has `|r₀| = min(|c₁|⁻¹, |e|⁻¹)`. Thus `fourierDist 𝔇` on the range
`(e, c₁, c₂)` is determined by `𝔇` on the dual bounded range `(c₂⁻¹, c₂⁻¹, r₀)`.

* `schwartzOnRange`, `extend_cube_additive_on_range`: the subspace of `𝒮(L^n)` supported in `|x| ≤ |e|`
  and constant on cubes of radius `v_L(r)`, and the unique linear extension of a `CubeAdditiveOnRange`
  function to it;
* `fourierDist_bounded_range_fourier`: given representatives of `fourierDist 𝔇` on `(e, c₁, c₂)` and of
  `𝔇` on the dual range `(c₂⁻¹, c₂⁻¹, fr c₁ e)`, for `p_L` larger than a bound `N` depending on the range
  and representatives, the specialized value of `fourierDist 𝔇` on a cube of the range equals the sum over
  any partition of the dual box into cubes of radius `v_L(r₀)` of the Fourier transform of the cube's
  characteristic function against the specialized values of `𝔇`;
* `fourierDist_bounded_range_spec`: the paper-facing bounded-range form (matching `dist_bounded_range_spec`),
  producing the specialized cube functions `DhatL` on `(e, c₁, c₂)` and `DL` on the dual range
  `(c₂⁻¹, c₂⁻¹, fr c₁ e)` and identifying `DhatL` on each cube of the range with the value of `DL` (via
  its unique linear extension on the dual range, and on every finite linear combination of cubes of the
  dual range) on the Fourier transform of the cube's characteristic function;
* `fourierDist_bounded_range_linear`: when `|c₂| ≤ |c₁| ≤ |e|` (so the cubes of the range lie in the box
  of `e`), the linear extensions `T_Dhat` on `schwartzOnRange L e c₂` and `T_D` on
  `schwartzOnRange L c₂⁻¹ r₀` satisfy `T_Dhat φ = T_D (𝓕_ψ φ)` for every `φ` in the range.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language Filter MeasureTheory
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section2 (VF)
open DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd FourierSection5.Bdd

namespace SpecializingHK.PaperIII.Section3

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5
open SpecializingHK.PaperII.Section5 (Psi IsSchwartzBruhat schwartzBruhat cube dot)
open SpecializingHK.PaperII.Section5.CertificateCodes
open UniformAux
open ACVFQE.Models.ConcreteValued (rvMap_eq rvZero_eq rvOne_eq le_inr vfNeg_eq vfAdd_eq value_one)

open private mem_cube_self cube_symm cube_subset_of_mem_of_le
  from SpecializingHK.PaperII.Section5.Schwartz
open private holds_and holds_not holds_imp holds_iInf holds_le holds_rvEqZero holds_radius
  ptValue_rv ptValue_var ptValue_vfSub ptValue_rvOne
  from SpecializingHK.PaperI.Section4.Transfer
open private isQF_iInf from SpecializingHK.PaperI.Section4.Guards
open private vfAssign_one local_assign_one singleton_codes_agree
  from SpecializingHK.PaperIII.Section3.Fn
open private ballCosets_finite locC_eq_of_mk_eq from SpecializingHK.PaperIII.Section3.KCC
open private repLocal_smulObj from SpecializingHK.PaperIII.Section3.KCCAux
open private integrable_cubeIndicator_mul_psi from SpecializingHK.PaperIII.Section3.UniformAuxRep
open private bridge_four_families relabelParams_realizesIn spPsi_sub_eq_zero uniformInBoxL_iff
  valAt_mk_eq_irepSliceOmega irepSliceOmega irepRaw_eq_signed
  from SpecializingHK.PaperIII.Section3.Uniform
open private repTerm repSign repSign_spec signedRep_repTerm repLocal_eq_signed
  charSelect comp_charSelect selectedFibreCode selectedFibreCode_volL selectedFibreCode_realizesIn
  singletonAt holds_singletonAt
  from SpecializingHK.PaperIII.Section3.AfterProp37AuxRange
open private exists_nonzero_spec_of_mem localVal_le_of_IsSpecOf
  from SpecializingHK.PaperIII.Section3.AfterProp37
open private nonzero_of_IsSpecOf from SpecializingHK.PaperIII.Section3.AfterProp37Dist

/-! ## Local-field test functions and cube-additive functionals on a bounded range -/

section LocalRange

/-- The subspace of `𝒮(L^n)` consisting of Schwartz–Bruhat functions supported in the closed box
`|x| ≤ |e|` (`InBoxL e`) and constant on open cubes of radius `v_L(r)` (`ordZ L.carrier r`). -/
def schwartzOnRange {n : ℕ} (L : PointedLocalField) (e r : L.carrier) :
    Submodule ℂ (schwartzBruhat L.carrier n) where
  carrier := {φ | (∀ x, ¬ InBoxL e x → φ.1 x = 0) ∧
    ∀ a b, b ∈ cube L.carrier a (ordZ L.carrier r) → φ.1 b = φ.1 a}
  add_mem' := fun {φ₁ φ₂} h₁ h₂ =>
    ⟨fun x hx => by simp [h₁.1 x hx, h₂.1 x hx],
      fun a b hab => by simp [h₁.2 a b hab, h₂.2 a b hab]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  smul_mem' := fun c {φ} h =>
    ⟨fun x hx => by simp [h.1 x hx],
      fun a b hab => by simp [h.2 a b hab]⟩

/-- The indicator of a cube `𝔬(a, γ)` with `a ∈ 𝔠(0, v_L(e))` and `v_L(e) ≤ γ ≤ v_L(r)` lies in
`schwartzOnRange L e r`. -/
theorem cubeIndicator_mem_schwartzOnRange {n : ℕ} (L : PointedLocalField)
    {e r : L.carrier} (he : e ≠ 0)
    {a : Fin n → L.carrier} {γ : ℤ} (ha : InBoxL e a)
    (hge : ordZ L.carrier e ≤ γ) (hle : γ ≤ ordZ L.carrier r) :
    (⟨(cube L.carrier a γ).indicator 1, cubeIndicator_mem L.carrier a γ⟩ :
        schwartzBruhat L.carrier n) ∈ schwartzOnRange L e r := by
  obtain ⟨c, hc0, hcγ⟩ := ordZ_surjective (L := L.carrier) γ
  have hce : vL L.carrier c ≤ vL L.carrier e :=
    (vL_le_iff hc0 he).mpr (hcγ.symm ▸ hge)
  have hae : ∀ i, vL L.carrier (a i) ≤ vL L.carrier e := (uniformInBoxL_iff he a).mp ha
  refine ⟨fun x hx => ?_, fun b₁ b₂ hb => ?_⟩
  · refine Set.indicator_of_notMem (fun hmem => hx ?_) _
    exact (uniformInBoxL_iff he x).mpr (vL_le_of_mem_cube L.carrier hc0 hae hce (hcγ.symm ▸ hmem))
  · have hiff : b₂ ∈ cube L.carrier a γ ↔ b₁ ∈ cube L.carrier a γ :=
      ⟨fun h => cube_subset_of_mem_of_le L.carrier h hle (cube_symm L.carrier hb),
        fun h => cube_subset_of_mem_of_le L.carrier h hle hb⟩
    by_cases h1 : b₁ ∈ cube L.carrier a γ
    · simp [h1, hiff.mpr h1]
    · simp [h1, mt hiff.mp h1]

/-- For a cube `𝔬(a, v_L(c))` in the bounded range `(e, c₁, c₂)` (meaning `a ∈ 𝔠(0, v_L(e))` and
`|c₂| ≤ |c| ≤ |c₁|`) and a dual radius `r₀` with `|r₀| ≤ min(|c₁|⁻¹, |e|⁻¹)`, the Fourier transform
`𝓕_ψ(𝟙_{𝔬(a, v_L(c))})` lies in `schwartzOnRange L c₂⁻¹ r₀`. -/
theorem fourierDx_cubeIndicator_mem_schwartzOnRange {n : ℕ} (L : PointedLocalField)
    (ψ : AddChar L.carrier ℂ) (hψ : ψ ∈ Psi L.carrier)
    {e c₁ c₂ r₀ c : L.carrier} (he : e ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hr₀ : r₀ ≠ 0) (hc : c ≠ 0)
    (hc₂c : vL L.carrier c₂ ≤ vL L.carrier c) (hcc₁ : vL L.carrier c ≤ vL L.carrier c₁)
    (hr₀c₁ : vL L.carrier r₀ ≤ vL L.carrier c₁⁻¹) (hr₀e : vL L.carrier r₀ ≤ vL L.carrier e⁻¹)
    {a : Fin n → L.carrier} (ha : InBoxL e a) :
    (⟨fourierDx L.carrier ψ ((cube L.carrier a (ordZ L.carrier c)).indicator 1),
      fourierDx_mem L.carrier ψ hψ ⟨_, cubeIndicator_mem L.carrier a _⟩⟩ :
        schwartzBruhat L.carrier n) ∈ schwartzOnRange L c₂⁻¹ r₀ := by
  have hc₂Inv : c₂⁻¹ ≠ 0 := inv_ne_zero hc₂
  have hcInv_le : vL L.carrier c⁻¹ ≤ vL L.carrier c₂⁻¹ := by
    rw [map_inv₀, map_inv₀]
    exact inv_anti₀ (zero_lt_iff.mpr ((vL L.carrier).ne_zero_iff.mpr hc₂)) hc₂c
  have hr₀c : vL L.carrier r₀ * vL L.carrier c ≤ 1 := by
    calc vL L.carrier r₀ * vL L.carrier c
        ≤ vL L.carrier c₁⁻¹ * vL L.carrier c₁ := mul_le_mul' hr₀c₁ hcc₁
      _ = 1 := by rw [map_inv₀, inv_mul_cancel₀ ((vL L.carrier).ne_zero_iff.mpr hc₁)]
  have hr₀a : ∀ i, vL L.carrier r₀ * vL L.carrier (a i) ≤ 1 := fun i => by
    calc vL L.carrier r₀ * vL L.carrier (a i)
        ≤ vL L.carrier e⁻¹ * vL L.carrier e :=
          mul_le_mul' hr₀e (((uniformInBoxL_iff he a).mp ha) i)
      _ = 1 := by rw [map_inv₀, inv_mul_cancel₀ ((vL L.carrier).ne_zero_iff.mpr he)]
  refine ⟨fun y hy => ?_, fun b₁ b₂ hb => ?_⟩
  · change fourierDx L.carrier ψ ((cube L.carrier a (ordZ L.carrier c)).indicator 1) y = 0
    rw [fourierDx_cubeIndicator_eq L.carrier ψ hψ a hc y]
    refine ite_eq_right_iff.mpr fun hbox => ?_
    exact (hy ((uniformInBoxL_iff hc₂Inv y).mpr fun i => (hbox i).trans hcInv_le)).elim
  · exact fourierDx_cubeIndicator_const_on_cube L.carrier ψ hψ a hc hr₀ hr₀c hr₀a b₁ b₂ hb

/-- Any `φ ∈ schwartzOnRange L e r` decomposes over any partition `s` of the box `|x| ≤ |e|` into
disjoint cubes of radius `v_L(r)` as `φ = ∑ b ∈ s, φ(b) • 𝟙_{𝔬(b, v_L(r))}`. -/
theorem schwartzOnRange_eq_sum_partition {n : ℕ} (L : PointedLocalField)
    {e r : L.carrier} (he : e ≠ 0) (hr : r ≠ 0) (hre : vL L.carrier r ≤ vL L.carrier e)
    (s : Finset (Fin n → L.carrier))
    (hsub : ∀ b ∈ s, b ∈ cube L.carrier 0 (ordZ L.carrier e - 1))
    (hdis : ∀ b ∈ s, ∀ b' ∈ s, b' ∈ cube L.carrier b (ordZ L.carrier r) → b = b')
    (hcov : ∀ x ∈ cube L.carrier 0 (ordZ L.carrier e - 1),
      ∃ b ∈ s, x ∈ cube L.carrier b (ordZ L.carrier r))
    (φ : schwartzOnRange L e r) :
    ∀ x : Fin n → L.carrier,
      φ.1.1 x = ∑ b ∈ s, φ.1.1 b * (cube L.carrier b (ordZ L.carrier r)).indicator 1 x := by
  have hbox_eq : cube L.carrier (0 : Fin n → L.carrier) (ordZ L.carrier e - 1) =
      {x : Fin n → L.carrier | ∀ i, vL L.carrier (x i) ≤ vL L.carrier e} :=
    cube_zero_sub_one_eq_box L.carrier he
  have hord : ordZ L.carrier e - 1 ≤ ordZ L.carrier r := by
    have hle : ordZ L.carrier e ≤ ordZ L.carrier r := (vL_le_iff hr he).mp hre
    omega
  intro x
  by_cases hx : InBoxL e x
  · have hxcube : x ∈ cube L.carrier 0 (ordZ L.carrier e - 1) := by
      rw [hbox_eq]
      exact (uniformInBoxL_iff he x).mp hx
    obtain ⟨b, hbs, hxb⟩ := hcov x hxcube
    rw [Finset.sum_eq_single b]
    · rw [Set.indicator_of_mem hxb, Pi.one_apply, mul_one]
      exact φ.2.2 b x hxb
    · intro b' hb' hne
      have hxb' : x ∉ cube L.carrier b' (ordZ L.carrier r) := by
        intro hmem
        have hbb' : b ∈ cube L.carrier b' (ordZ L.carrier r) :=
          cube_subset_of_mem_of_le L.carrier hmem le_rfl (cube_symm L.carrier hxb)
        exact hne (hdis b' hb' b hbs hbb')
      rw [Set.indicator_of_notMem hxb', mul_zero]
    · intro h; exact (h hbs).elim
  · rw [φ.2.1 x hx]
    symm
    refine Finset.sum_eq_zero fun b hbs => ?_
    have hxb : x ∉ cube L.carrier b (ordZ L.carrier r) := by
      intro hmem
      have hx0 := cube_subset_of_mem_of_le L.carrier (hsub b hbs) hord hmem
      rw [hbox_eq] at hx0
      exact hx ((uniformInBoxL_iff he x).mpr hx0)
    rw [Set.indicator_of_notMem hxb, mul_zero]

private theorem fourierDx_finset_sum {n : ℕ} {α : Type} (L : PointedLocalField)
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
      fourierDx_add L.carrier ψ hψ (f b) (∑ a ∈ t, f a) y, ih]

/-- For a non-empty bounded range `(e, c₁, c₂)` with `|c₂| ≤ |c₁| ≤ |e|` and dual radius `r₀` with
`|r₀| ≤ min(|c₁|⁻¹, |e|⁻¹)`, the Fourier transform `𝓕_ψ` maps `schwartzOnRange L e c₂` into
`schwartzOnRange L c₂⁻¹ r₀`. -/
theorem fourierDx_mem_schwartzOnRange {n : ℕ} (L : PointedLocalField)
    (ψ : AddChar L.carrier ℂ) (hψ : ψ ∈ Psi L.carrier)
    {e c₁ c₂ r₀ : L.carrier} (he : e ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hr₀ : r₀ ≠ 0)
    (h₂₁ : vL L.carrier c₂ ≤ vL L.carrier c₁) (h₁e : vL L.carrier c₁ ≤ vL L.carrier e)
    (hr₀c₁ : vL L.carrier r₀ ≤ vL L.carrier c₁⁻¹) (hr₀e : vL L.carrier r₀ ≤ vL L.carrier e⁻¹)
    (φ : schwartzOnRange L e c₂) :
    (⟨fourierDx L.carrier ψ φ.1.1, fourierDx_mem L.carrier ψ hψ φ.1⟩ :
        schwartzBruhat L.carrier n) ∈ schwartzOnRange L c₂⁻¹ r₀ := by
  have h₂e : vL L.carrier c₂ ≤ vL L.carrier e := h₂₁.trans h₁e
  have hord : ordZ L.carrier e - 1 ≤ ordZ L.carrier c₂ := by
    have hle : ordZ L.carrier e ≤ ordZ L.carrier c₂ := (vL_le_iff hc₂ he).mp h₂e
    omega
  obtain ⟨s, hsub, hdis, hcov⟩ := exists_cube_partition L.carrier (0 : Fin n → L.carrier) hord
  have hbox_eq : cube L.carrier (0 : Fin n → L.carrier) (ordZ L.carrier e - 1) =
      {x : Fin n → L.carrier | ∀ i, vL L.carrier (x i) ≤ vL L.carrier e} :=
    cube_zero_sub_one_eq_box L.carrier he
  have hdecomp : φ.1 = ∑ b ∈ s,
      φ.1.1 b • (⟨(cube L.carrier b (ordZ L.carrier c₂)).indicator 1,
        cubeIndicator_mem L.carrier b _⟩ : schwartzBruhat L.carrier n) := by
    apply Subtype.ext
    funext x
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact schwartzOnRange_eq_sum_partition L he hc₂ h₂e s hsub hdis hcov φ x
  have hEq : (⟨fourierDx L.carrier ψ φ.1.1, fourierDx_mem L.carrier ψ hψ φ.1⟩ :
      schwartzBruhat L.carrier n) =
      ∑ b ∈ s, φ.1.1 b •
        (⟨fourierDx L.carrier ψ ((cube L.carrier b (ordZ L.carrier c₂)).indicator 1),
          fourierDx_mem L.carrier ψ hψ ⟨_, cubeIndicator_mem L.carrier b _⟩⟩ :
            schwartzBruhat L.carrier n) := by
    apply Subtype.ext
    funext y
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    conv_lhs => rw [hdecomp]
    rw [fourierDx_finset_sum L ψ hψ]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact fourierDx_smul L.carrier ψ (φ.1.1 b) ⟨_, cubeIndicator_mem L.carrier b _⟩ y
  rw [hEq]
  refine Submodule.sum_mem _ fun b hb => Submodule.smul_mem _ _ ?_
  have hbBox : InBoxL e b := by
    have hmem := hsub b hb
    rw [hbox_eq] at hmem
    exact (uniformInBoxL_iff he b).mpr hmem
  exact fourierDx_cubeIndicator_mem_schwartzOnRange L ψ hψ he hc₁ hc₂ hr₀ hc₂
    le_rfl h₂₁ hr₀c₁ hr₀e hbBox

/-- **Extension of a cube-additive function on a bounded range**: a finitely additive cube function
`DL` on the box `|x| ≤ |e|` and radii `v_L(c₁) ≤ γ ≤ v_L(c₂)` (with `|c₂| ≤ |c₁| ≤ |e|`, so the
cubes of the range lie in the box) extends uniquely to a `ℂ`-linear functional on
`schwartzOnRange L e c₂`. -/
theorem extend_cube_additive_on_range {n : ℕ} (L : PointedLocalField)
    {e c₁ c₂ : L.carrier} (he : e ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (h₂₁ : vL L.carrier c₂ ≤ vL L.carrier c₁) (h₁e : vL L.carrier c₁ ≤ vL L.carrier e)
    (DL : (Fin n → L.carrier) → ℤ → ℂ) (hDL : CubeAdditiveOnRange L e c₁ c₂ DL) :
    ∃! T : schwartzOnRange L e c₂ →ₗ[ℂ] ℂ,
      ∀ (a : Fin n → L.carrier) (γ : ℤ) (ha : InBoxL e a)
        (h₁ : ordZ L.carrier c₁ ≤ γ) (h₂ : γ ≤ ordZ L.carrier c₂),
        T ⟨⟨(cube L.carrier a γ).indicator 1, cubeIndicator_mem L.carrier a γ⟩,
          cubeIndicator_mem_schwartzOnRange L he ha
            (((vL_le_iff hc₁ he).mp h₁e).trans h₁) h₂⟩ = DL a γ := by
  have h₂e : vL L.carrier c₂ ≤ vL L.carrier e := h₂₁.trans h₁e
  have hord : ordZ L.carrier e - 1 ≤ ordZ L.carrier c₂ := by
    have hle : ordZ L.carrier e ≤ ordZ L.carrier c₂ := (vL_le_iff hc₂ he).mp h₂e
    omega
  obtain ⟨s, hsub, hdis, hcov⟩ := exists_cube_partition L.carrier (0 : Fin n → L.carrier) hord
  have hbox_eq : cube L.carrier (0 : Fin n → L.carrier) (ordZ L.carrier e - 1) =
      {x : Fin n → L.carrier | ∀ i, vL L.carrier (x i) ≤ vL L.carrier e} :=
    cube_zero_sub_one_eq_box L.carrier he
  have hsubBox : ∀ b ∈ s, InBoxL e b := fun b hb => by
    have hm := hsub b hb
    rw [hbox_eq] at hm
    exact (uniformInBoxL_iff he b).mpr hm
  let T : schwartzOnRange L e c₂ →ₗ[ℂ] ℂ :=
    { toFun := fun φ => ∑ b ∈ s, φ.1.1 b * DL b (ordZ L.carrier c₂)
      map_add' := fun φ₁ φ₂ => by
        simp only [Submodule.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c φ => by
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
          ← Finset.mul_sum] }
  have hT_cubes : ∀ (a : Fin n → L.carrier) (γ : ℤ) (ha : InBoxL e a)
      (h₁ : ordZ L.carrier c₁ ≤ γ) (h₂ : γ ≤ ordZ L.carrier c₂),
      T ⟨⟨(cube L.carrier a γ).indicator 1, cubeIndicator_mem L.carrier a γ⟩,
        cubeIndicator_mem_schwartzOnRange L he ha
          (((vL_le_iff hc₁ he).mp h₁e).trans h₁) h₂⟩ = DL a γ := by
    intro a γ ha h₁ h₂
    change ∑ b ∈ s, ((cube L.carrier a γ).indicator 1 b) * DL b (ordZ L.carrier c₂) = DL a γ
    rw [hDL.2 a γ (ordZ L.carrier c₂) h₁ h₂ le_rfl ha (s.filter (· ∈ cube L.carrier a γ))]
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases h : b ∈ cube L.carrier a γ <;> simp [h]
    · intro b hb
      exact (Finset.mem_filter.mp hb).2
    · intro b hb b' hb' hmem
      exact hdis b (Finset.mem_filter.mp hb).1 b' (Finset.mem_filter.mp hb').1 hmem
    · intro x hx
      obtain ⟨c, hc0, hcγ⟩ := ordZ_surjective (L := L.carrier) γ
      have hce : vL L.carrier c ≤ vL L.carrier e :=
        (vL_le_iff hc0 he).mpr (hcγ.symm ▸ (((vL_le_iff hc₁ he).mp h₁e).trans h₁))
      have hxBox : ∀ i, vL L.carrier (x i) ≤ vL L.carrier e :=
        vL_le_of_mem_cube L.carrier hc0 ((uniformInBoxL_iff he a).mp ha) hce (hcγ.symm ▸ hx)
      have hx0 : x ∈ cube L.carrier 0 (ordZ L.carrier e - 1) := by rwa [hbox_eq]
      obtain ⟨b, hbs, hxb⟩ := hcov x hx0
      have hba : b ∈ cube L.carrier a γ :=
        cube_subset_of_mem_of_le L.carrier hx h₂ (cube_symm L.carrier hxb)
      exact ⟨b, Finset.mem_filter.mpr ⟨hbs, hba⟩, hxb⟩
  refine ⟨T, hT_cubes, fun T' hT' => ?_⟩
  apply LinearMap.ext
  intro φ
  have h12 : ordZ L.carrier c₁ ≤ ordZ L.carrier c₂ := (vL_le_iff hc₂ hc₁).mp h₂₁
  have hφ : φ = ∑ b ∈ s.attach, φ.1.1 b.1 •
      (⟨⟨(cube L.carrier b.1 (ordZ L.carrier c₂)).indicator 1, cubeIndicator_mem L.carrier b.1 _⟩,
        cubeIndicator_mem_schwartzOnRange L he (hsubBox b.1 b.2)
          (((vL_le_iff hc₁ he).mp h₁e).trans h12) le_rfl⟩ : schwartzOnRange L e c₂) := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_attach s (fun b => φ.1.1 b * (cube L.carrier b (ordZ L.carrier c₂)).indicator 1 x)]
    exact schwartzOnRange_eq_sum_partition L he hc₂ h₂e s hsub hdis hcov φ x
  conv_lhs => rw [hφ]
  rw [map_sum, show T φ = ∑ b ∈ s.attach, φ.1.1 b.1 * DL b.1 (ordZ L.carrier c₂) from
    (Finset.sum_attach s (fun b => φ.1.1 b * DL b (ordZ L.carrier c₂))).symm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, smul_eq_mul]
  exact congrArg (φ.1.1 b.1 * ·) (hT' b.1 (ordZ L.carrier c₂) (hsubBox b.1 b.2) h12 le_rfl)

/-- Any linear functional `T` on `schwartzOnRange L e c₂` extending `DL` evaluates every `φ` by
summing over any partition of the box `|x| ≤ |e|` into disjoint cubes of radius `v_L(c₂)`. -/
theorem evalOnRange_eq_partition_sum {n : ℕ} (L : PointedLocalField)
    {e c₁ c₂ : L.carrier} (he : e ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (h₂₁ : vL L.carrier c₂ ≤ vL L.carrier c₁) (h₁e : vL L.carrier c₁ ≤ vL L.carrier e)
    (DL : (Fin n → L.carrier) → ℤ → ℂ)
    (T : schwartzOnRange L e c₂ →ₗ[ℂ] ℂ)
    (hT : ∀ (a : Fin n → L.carrier) (γ : ℤ), InBoxL e a →
      ordZ L.carrier c₁ ≤ γ → γ ≤ ordZ L.carrier c₂ → ∀ hm,
      T ⟨⟨(cube L.carrier a γ).indicator 1, cubeIndicator_mem L.carrier a γ⟩, hm⟩ = DL a γ)
    (s : Finset (Fin n → L.carrier))
    (hsub : ∀ b ∈ s, b ∈ cube L.carrier 0 (ordZ L.carrier e - 1))
    (hdis : ∀ b ∈ s, ∀ b' ∈ s, b' ∈ cube L.carrier b (ordZ L.carrier c₂) → b = b')
    (hcov : ∀ x ∈ cube L.carrier 0 (ordZ L.carrier e - 1),
      ∃ b ∈ s, x ∈ cube L.carrier b (ordZ L.carrier c₂))
    (φ : schwartzOnRange L e c₂) :
    T φ = ∑ b ∈ s, φ.1.1 b * DL b (ordZ L.carrier c₂) := by
  have h₂e : vL L.carrier c₂ ≤ vL L.carrier e := h₂₁.trans h₁e
  have h12 : ordZ L.carrier c₁ ≤ ordZ L.carrier c₂ := (vL_le_iff hc₂ hc₁).mp h₂₁
  have hbox_eq : cube L.carrier (0 : Fin n → L.carrier) (ordZ L.carrier e - 1) =
      {x : Fin n → L.carrier | ∀ i, vL L.carrier (x i) ≤ vL L.carrier e} :=
    cube_zero_sub_one_eq_box L.carrier he
  have hsubBox : ∀ b ∈ s, InBoxL e b := fun b hb => by
    have hm := hsub b hb
    rw [hbox_eq] at hm
    exact (uniformInBoxL_iff he b).mpr hm
  have hφ : φ = ∑ b ∈ s.attach, φ.1.1 b.1 •
      (⟨⟨(cube L.carrier b.1 (ordZ L.carrier c₂)).indicator 1, cubeIndicator_mem L.carrier b.1 _⟩,
        cubeIndicator_mem_schwartzOnRange L he (hsubBox b.1 b.2)
          (((vL_le_iff hc₁ he).mp h₁e).trans h12) le_rfl⟩ : schwartzOnRange L e c₂) := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_attach s (fun b => φ.1.1 b * (cube L.carrier b (ordZ L.carrier c₂)).indicator 1 x)]
    exact schwartzOnRange_eq_sum_partition L he hc₂ h₂e s hsub hdis hcov φ x
  conv_lhs => rw [hφ]
  rw [map_sum, ← Finset.sum_attach s (fun b => φ.1.1 b * DL b (ordZ L.carrier c₂))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, smul_eq_mul, hT b.1 (ordZ L.carrier c₂) (hsubBox b.1 b.2) h12 le_rfl]

/-- Any linear functional `T` on `schwartzOnRange L e c₂` extending `DL` evaluates any finite linear
combination of cube indicators from the range `(e, c₁, c₂)` to the corresponding linear combination
of values of `DL`. -/
theorem evalOnRange_eq_sum_cubes {n : ℕ} (L : PointedLocalField)
    {e c₁ c₂ : L.carrier} (he : e ≠ 0) (hc₁ : c₁ ≠ 0)
    (h₁e : vL L.carrier c₁ ≤ vL L.carrier e)
    (DL : (Fin n → L.carrier) → ℤ → ℂ)
    (T : schwartzOnRange L e c₂ →ₗ[ℂ] ℂ)
    (hT : ∀ (a : Fin n → L.carrier) (γ : ℤ), InBoxL e a →
      ordZ L.carrier c₁ ≤ γ → γ ≤ ordZ L.carrier c₂ → ∀ hm,
      T ⟨⟨(cube L.carrier a γ).indicator 1, cubeIndicator_mem L.carrier a γ⟩, hm⟩ = DL a γ)
    (φ : schwartzOnRange L e c₂)
    (S : Finset ((Fin n → L.carrier) × ℤ)) (α : ((Fin n → L.carrier) × ℤ) → ℂ)
    (hS : ∀ p ∈ S, InBoxL e p.1 ∧ ordZ L.carrier c₁ ≤ p.2 ∧ p.2 ≤ ordZ L.carrier c₂)
    (hdecomp : ∀ y, φ.1.1 y = ∑ p ∈ S, α p * (cube L.carrier p.1 p.2).indicator 1 y) :
    T φ = ∑ p ∈ S, α p * DL p.1 p.2 := by
  have hφ : φ = ∑ p ∈ S.attach, α p.1 •
      (⟨⟨(cube L.carrier p.1.1 p.1.2).indicator 1, cubeIndicator_mem L.carrier p.1.1 p.1.2⟩,
        cubeIndicator_mem_schwartzOnRange L he (hS p.1 p.2).1
          (((vL_le_iff hc₁ he).mp h₁e).trans (hS p.1 p.2).2.1) (hS p.1 p.2).2.2⟩ :
        schwartzOnRange L e c₂) := by
    apply Subtype.ext
    apply Subtype.ext
    funext y
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [hdecomp y, ← Finset.sum_attach S (fun p => α p * (cube L.carrier p.1 p.2).indicator 1 y)]
  conv_lhs => rw [hφ]
  rw [map_sum, ← Finset.sum_attach S (fun p => α p * DL p.1 p.2)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, smul_eq_mul, hT p.1.1 p.1.2 (hS p.1 p.2).1 (hS p.1 p.2).2.1 (hS p.1 p.2).2.2]

/-- Integrating the Fourier transform of a function `h` supported in the dual box `|y| ≤ |c₂|⁻¹`
and constant on cubes of radius `v_L(r₀)` over a cube `𝔬(a, v_L(c))` of the range `(e, c₁, c₂)`
produces `dx(𝔬(0, v_L(r₀)))` times the finite sum of `𝓕_ψ(𝟙_{𝔬(a, v_L(c))})` against `h` over any
partition of the dual box into cubes of radius `v_L(r₀)`. -/
private theorem integral_cube_fourierDx_of_dual_range {n : ℕ} (L : PointedLocalField)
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
  have hr₀Inv : r₀⁻¹ ≠ 0 := inv_ne_zero hr₀
  have h₁₂Inv : vL L.carrier c₁⁻¹ ≤ vL L.carrier c₂⁻¹ := by
    rw [map_inv₀, map_inv₀]
    exact inv_anti₀ (zero_lt_iff.mpr ((vL L.carrier).ne_zero_iff.mpr hc₂)) (hc₂c.trans hcc₁)
  have hr₀c₂Inv : vL L.carrier r₀ ≤ vL L.carrier c₂⁻¹ := hr₀c₁.trans h₁₂Inv
  have hord : ordZ L.carrier c₂⁻¹ - 1 ≤ ordZ L.carrier r₀ := by
    have hle : ordZ L.carrier c₂⁻¹ ≤ ordZ L.carrier r₀ := (vL_le_iff hr₀ hc₂Inv).mp hr₀c₂Inv
    omega
  have hbox_eq : cube L.carrier (0 : Fin n → L.carrier) (ordZ L.carrier c₂⁻¹ - 1) =
      {y : Fin n → L.carrier | ∀ i, vL L.carrier (y i) ≤ vL L.carrier c₂⁻¹} :=
    cube_zero_sub_one_eq_box L.carrier hc₂Inv
  have h_decomp : h = fun y => ∑ b ∈ s, h b * (cube L.carrier b (ordZ L.carrier r₀)).indicator 1 y := by
    funext y
    by_cases hy : InBoxL c₂⁻¹ y
    · have hy0 : y ∈ cube L.carrier 0 (ordZ L.carrier c₂⁻¹ - 1) := by
        rw [hbox_eq]; exact (uniformInBoxL_iff hc₂Inv y).mp hy
      obtain ⟨b, hbs, hyb⟩ := hcov y hy0
      have hbBox : InBoxL c₂⁻¹ b := by
        have hb0 := hsub b hbs; rw [hbox_eq] at hb0
        exact (uniformInBoxL_iff hc₂Inv b).mpr hb0
      rw [Finset.sum_eq_single b]
      · rw [Set.indicator_of_mem hyb, Pi.one_apply, mul_one]
        exact hconst b y hbBox hy hyb
      · intro b' hb' hne
        have hyb' : y ∉ cube L.carrier b' (ordZ L.carrier r₀) := by
          intro hmem
          have hbb' : b ∈ cube L.carrier b' (ordZ L.carrier r₀) :=
            cube_subset_of_mem_of_le L.carrier hmem le_rfl (cube_symm L.carrier hyb)
          exact hne (hdis b' hb' b hbs hbb')
        rw [Set.indicator_of_notMem hyb', mul_zero]
      · intro hn; exact (hn hbs).elim
    · rw [hsupp y hy]
      symm
      refine Finset.sum_eq_zero fun b hbs => ?_
      have hyb : y ∉ cube L.carrier b (ordZ L.carrier r₀) := by
        intro hmem
        have hy0 := cube_subset_of_mem_of_le L.carrier (hsub b hbs) hord hmem
        rw [hbox_eq] at hy0
        exact hy ((uniformInBoxL_iff hc₂Inv y).mpr hy0)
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
    rw [fourierDx_finset_sum L ψ hψ]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact fourierDx_smul L.carrier ψ (h b) ⟨_, cubeIndicator_mem L.carrier b _⟩ x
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
    exact (((uniformInBoxL_iff he a).mp ha) i).trans h1
  have hterm_eq : ∀ b ∈ s, ∀ x ∈ cube L.carrier a (ordZ L.carrier c),
      h b * fourierDx L.carrier ψ ((cube L.carrier b (ordZ L.carrier r₀)).indicator 1) x =
        (h b * ((dxMeasure L.carrier n (cube L.carrier 0 (ordZ L.carrier r₀))).toReal : ℂ)) *
          ψ (dot L.carrier x b) := by
    intro b _ x hx
    have hxr₀ : ∀ i, vL L.carrier (x i) ≤ vL L.carrier r₀⁻¹ :=
      vL_le_of_mem_cube L.carrier hc har₀Inv hcr₀Inv hx
    rw [fourierDx_cubeIndicator_eq L.carrier ψ hψ b hr₀ x,
      ite_eq_left_iff.mpr (fun hn => absurd hxr₀ hn)]
    have hdot : dot L.carrier b x = dot L.carrier x b := by
      unfold PaperII.Section5.dot
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hdot]
    ring
  have hint_psi (b : Fin n → L.carrier) :
      IntegrableOn (fun x : Fin n → L.carrier => ψ (dot L.carrier x b))
        (cube L.carrier a (ordZ L.carrier c)) (dxMeasure L.carrier n) := by
    have hi := integrable_cubeIndicator_mul_psi L.carrier ψ hψ a b (ordZ L.carrier c)
    have hfun : (fun x : Fin n → L.carrier =>
        (cube L.carrier a (ordZ L.carrier c)).indicator (1 : (Fin n → L.carrier) → ℂ) x *
          ψ (dot L.carrier x b)) =
        (cube L.carrier a (ordZ L.carrier c)).indicator (fun x => ψ (dot L.carrier x b)) := by
      funext x
      by_cases hx : x ∈ cube L.carrier a (ordZ L.carrier c) <;> simp [hx]
    rw [hfun, integrable_indicator_iff (measurableSet_cube L.carrier a _)] at hi
    exact hi
  have hint_term (b : Fin n → L.carrier) (hb : b ∈ s) :
      IntegrableOn (fun x => h b *
          fourierDx L.carrier ψ ((cube L.carrier b (ordZ L.carrier r₀)).indicator 1) x)
        (cube L.carrier a (ordZ L.carrier c)) (dxMeasure L.carrier n) :=
    IntegrableOn.congr_fun ((hint_psi b).const_mul _) (fun x hx => (hterm_eq b hb x hx).symm)
      (measurableSet_cube L.carrier a _)
  have hmeas := measurableSet_cube L.carrier a (ordZ L.carrier c)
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

end LocalRange

/-! ## Transfer helpers -/

section Pointed

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)

include hU in
omit [M ⊨ Axioms.ACVF] [CharZero (VF M)] in
private theorem isSpecOf_eq_eventually {a : VF M} {aL bL : ∀ L : PointedLocalField, L.carrier}
    (ha : IsSpecOf ϖ a aL) (hb : IsSpecOf ϖ a bL) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → aL L = bL L := by
  obtain ⟨φ, hφ, hφM, hφL⟩ := ha
  obtain ⟨ψ, hψ, hψM, hψL⟩ := hb
  have hagree := singleton_codes_agree ϖ hU hφ hψ hφM hψM
  obtain ⟨N, hN⟩ := (eventually_largeP_iff _).mp (hφL.and (hψL.and hagree))
  refine ⟨N, fun L hL => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hN L hL
  exact (h2 (aL L)).mp ((h3 (aL L)).mp ((h1 (aL L)).mpr rfl))

include hc hU hS in
omit [CharZero (VF M)] in
private theorem isSpecOf_inv {a : VF M} (ha0 : a ≠ 0) (haS : a.val ∈ (S.base : Set M))
    {aL : ∀ L : PointedLocalField, L.carrier} (haL : IsSpecOf ϖ a aL) :
    IsSpecOf ϖ a⁻¹ (fun L => (aL L)⁻¹) := by
  have hinvS : (a⁻¹).val ∈ (S.base : Set M) := base_inv (S := fourierSetting hc S) haS
  obtain ⟨bL, hbSpec, _⟩ := exists_nonzero_spec_of_mem hc ϖ hU S hS a⁻¹ (inv_ne_zero ha0) hinvS
  obtain ⟨φ, hφ, hφM, hφL⟩ := haL
  obtain ⟨ψ, hψ, hψM, hψL⟩ := hbSpec
  let B := pointedBaseVF hc ϖ
  let aB : B := ⟨a, by change a.val ∈ (pointedBase hc ϖ : Set M); rw [← hS]; exact haS⟩
  let bB : B := ⟨a⁻¹, by change (a⁻¹).val ∈ (pointedBase hc ϖ : Set M); rw [← hS]; exact hinvS⟩
  obtain ⟨ι, _, hι, _⟩ := base_spec_2 hc hU
  have hs (x : B) {θ : LRVpt.Formula (Fin 1 ⊕ Fin 0)} (hθ : θ.IsQF)
      (hθM : ∀ y : VF M, Holds ϖ θ (vfAssign ![y]) ↔ y = x.val)
      (xL : ∀ L : PointedLocalField, L.carrier)
      (hθL : ∀ᶠ L in largeP, ∀ y : L.carrier, L.HoldsAt θ ![y] Fin.elim0 ↔ y = xL L) :
      ι x = LocalGerm.mk xL := by
    obtain ⟨θ', hθ', hx', hu'⟩ := base_spec_1 hc hU x.val.val x.property x.val.property
    have hθ'M : ∀ y : VF M, Holds ϖ θ' (vfAssign ![y]) ↔ y = x.val := fun y => by
      rw [vfAssign_one]; exact (hx' y.val y.property).trans Subtype.val_inj
    have hθ'L : ∀ᶠ L in largeP, ∀ y : L.carrier, L.HoldsAt θ' ![y] Fin.elim0 ↔ y = localValue θ' L := by
      apply (eventually_largeP_iff _).mpr
      obtain ⟨N, hN⟩ := base_spec_1_local θ' hu'
      refine ⟨N, fun L hL y => ?_⟩
      have he := hN L hL
      rw [localValue, dite_eq_left he]
      exact ⟨he.choose_spec.2 y, fun e => e.symm ▸ he.choose_spec.1⟩
    rw [hι x θ' hθ' hx' hu', LocalGerm.mk_eq_mk_iff]
    apply (eventually_largeP_iff _).mp
    filter_upwards [hθ'L, hθL, singleton_codes_agree ϖ hU hθ' hθ hθ'M hθM] with L h1 h2 h3
    exact (h2 _).mp ((h3 _).mp ((h1 _).mpr rfl))
  have hιa : ι aB = LocalGerm.mk aL := hs aB hφ hφM aL hφL
  have hιb : ι bB = LocalGerm.mk bL := hs bB hψ hψM bL hψL
  have hab : aB * bB = 1 := Subtype.ext (mul_inv_cancel₀ ha0)
  have hprod : LocalGerm.mk (fun L => aL L * bL L) = LocalGerm.mk (fun _ => 1) := by
    change LocalGerm.mk aL * LocalGerm.mk bL = 1
    rw [← hιa, ← hιb, ← map_mul, hab, map_one]
  have hprod' := (eventually_largeP_iff _).mpr ((LocalGerm.mk_eq_mk_iff _ _).mp hprod)
  refine ⟨ψ, hψ, hψM, ?_⟩
  filter_upwards [hψL, hprod'] with L hL h1 y
  have hba : bL L = (aL L)⁻¹ := eq_inv_of_mul_eq_one_right h1
  rw [← hba]
  exact hL y

include hU in
omit [CharZero (VF M)] in
private theorem localVal_lt_of_IsSpecOf {a b : VF M}
    {aL bL : ∀ L : PointedLocalField, L.carrier}
    (ha : IsSpecOf ϖ a aL) (hb : IsSpecOf ϖ b bL) (hab : Valued.v a < Valued.v b) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → vL L.carrier (aL L) < vL L.carrier (bL L) := by
  obtain ⟨φ, hφ, hφM, hφL⟩ := ha
  obtain ⟨ψ, hψ, hψM, hψL⟩ := hb
  let sorted := vfSorts (Sum.inl : Fin 2 → Fin 2 ⊕ Fin 0)
  let guard := sorted ⊓ (singletonAt φ 0 ⊓ singletonAt ψ 1)
  let cmp : LRVpt.Formula (Fin 2 ⊕ Fin 0) :=
    ∼ (PtTerm.le (PtTerm.rv (Term.var (Sum.inl 0))) (PtTerm.rv (Term.var (Sum.inl 1))))
  let χ := guard.imp cmp
  have hsortQF : sorted.IsQF := isQF_iInf _ fun _ => .of_isAtomic (.rel _ _)
  have hχ : χ.IsQF := (hsortQF.inf ((hφ.relabel _).inf (hψ.relabel _))).imp
    (.not (.of_isAtomic (.rel _ _)))
  have hM (z : Fin 2 ⊕ Fin 0 → M) : Holds ϖ χ z := by
    refine (holds_imp _ _ _).mpr fun hz => ?_
    have hzsort := (holds_vfSorts _ _).mp ((holds_and _ _ _).mp hz).1
    have hzend := (holds_and _ _ _).mp ((holds_and _ _ _).mp hz).2
    let a' : VF M := ⟨z (Sum.inl 0), hzsort 0⟩
    let b' : VF M := ⟨z (Sum.inl 1), hzsort 1⟩
    have ha' : a' = a := (hφM a').mp (by rw [vfAssign_one]; exact (holds_singletonAt _ _ _).mp hzend.1)
    have hb' : b' = b := (hψM b').mp (by rw [vfAssign_one]; exact (holds_singletonAt _ _ _).mp hzend.2)
    simp only [cmp, holds_not, holds_le, ptValue_rv, ptValue_var]
    exact (v_lt_iff_not_iLe a' b').mp (ha'.symm ▸ hb'.symm ▸ hab)
  obtain ⟨N, hN⟩ := (eventually_largeP_iff _).mp
    ((AffineAux.eventually_holds hU hχ hM).and (hφL.and hψL))
  refine ⟨N, fun L hL => ?_⟩
  obtain ⟨hχL, hφL, hψL⟩ := hN L hL
  let x : Fin 2 → L.carrier := ![aL L, bL L]
  let z := L.assign x Fin.elim0
  have hz₀ : z (Sum.inl 0) = Sum.inl (aL L) := rfl
  have hz₁ : z (Sum.inl 1) = Sum.inl (bL L) := rfl
  have hsort : Holds L.pt sorted z := (holds_vfSorts _ _).mpr fun i =>
    ACVFQE.Models.ConcreteValued.vf_inl (vL L.carrier) (x i)
  have hφx : Holds L.pt (singletonAt φ 0) z := (holds_singletonAt _ _ _).mpr (by
    simpa only [hz₀, PointedLocalField.HoldsAt, local_assign_one] using (hφL (aL L)).mpr rfl)
  have hψx : Holds L.pt (singletonAt ψ 1) z := (holds_singletonAt _ _ _).mpr (by
    simpa only [hz₁, PointedLocalField.HoldsAt, local_assign_one] using (hψL (bL L)).mpr rfl)
  have hx := (holds_imp _ _ _).mp (hχL z) ((holds_and _ _ _).mpr
    ⟨hsort, (holds_and _ _ _).mpr ⟨hφx, hψx⟩⟩)
  simpa only [cmp, z, x, holds_not, holds_le, ptValue_rv, ptValue_var, PointedLocalField.assign,
    mixedAssign, Sum.elim_inl, rvMap_eq, le_inr, _root_.RVCalc.vrv_rv, not_le,
    Matrix.cons_val_zero, Matrix.cons_val_one] using hx

set_option maxHeartbeats 1600000 in
include hU hS in
/-- If two functions `F₁, F₂` on `VF^{m₁}` and `VF^{m₂}` (represented by `R₁, R₂`) take equal
`valAt` values at selected coordinates `x₁, x₂` whenever `b : Fin p → VF M` satisfies a QF formula
`β`, then their local specializations `locC R₁` and `locC R₂` agree at `(b ∘ x₁, b ∘ x₂)` whenever
`L.HoldsAt β b Fin.elim0`, for `p_L` large. -/
private theorem locC_eq_on_qf {p m₁ m₂ : ℕ}
    (β : LRVpt.Formula (Fin p ⊕ Fin 0)) (hβ : β.IsQF)
    (F₁ : IRep (fourierSetting hc S) m₁) (R₁ : Bounded.Rep (S.base : Set M) (1 + m₁))
    (hR₁ : Quotient.mk _ R₁ = F₁.1)
    (F₂ : IRep (fourierSetting hc S) m₂) (R₂ : Bounded.Rep (S.base : Set M) (1 + m₂))
    (hR₂ : Quotient.mk _ R₂ = F₂.1)
    (x₁ : Fin m₁ → Fin p) (x₂ : Fin m₂ → Fin p)
    (heq : ∀ b : Fin p → VF M, Holds ϖ β (vfAssign b) →
      valAt (ifnBc (base_subset_ext0 (fourierSetting hc S) b) (Submodule.Quotient.mk F₁))
          (b ∘ x₁) (fun i => coord_mem_ext0 (S := fourierSetting hc S) b (x₁ i)) =
        valAt (ifnBc (base_subset_ext0 (fourierSetting hc S) b) (Submodule.Quotient.mk F₂))
          (b ∘ x₂) (fun i => coord_mem_ext0 (S := fourierSetting hc S) b (x₂ i))) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier, ∀ b : Fin p → L.carrier,
      L.HoldsAt β b Fin.elim0 →
      locC hc ϖ hU S hS R₁ L ψ (b ∘ x₁) = locC hc ϖ hU S hS R₂ L ψ (b ∘ x₂) := by
  let dI : Fin (2 + p) := Fin.castAdd p 0
  let d'I : Fin (2 + p) := Fin.castAdd p 1
  let y₁ : Fin m₁ → Fin (2 + p) := Fin.natAdd 2 ∘ x₁
  let y₂ : Fin m₂ → Fin (2 + p) := Fin.natAdd 2 ∘ x₂
  let β' : LRVpt.Formula (Fin (2 + p) ⊕ Fin 0) :=
    β.relabel (Sum.map (Fin.natAdd 2) id) ⊓
      PtTerm.le PtTerm.rvOne (PtTerm.rv (PtTerm.vfSub (Term.var (Sum.inl dI)) (Term.var (Sum.inl d'I))))
  have hβ' : β'.IsQF := (hβ.relabel _).inf (.of_isAtomic (.rel _ _))
  have hβ'M (b : Fin (2 + p) → VF M) (hb : Holds ϖ β' (vfAssign b)) :
      Holds ϖ β (vfAssign (b ∘ Fin.natAdd 2)) ∧ b dI - b d'I ∈ ooSet := by
    have h := (holds_and _ _ _).mp hb
    have h1 : Holds ϖ β (vfAssign (b ∘ Fin.natAdd 2)) := by
      have hr := (AffineAux.holds_relabel (pt := ϖ) β (Sum.map (Fin.natAdd 2) id) (vfAssign b)).mp h.1
      have hcomp : vfAssign b ∘ Sum.map (Fin.natAdd 2) id = vfAssign (b ∘ Fin.natAdd 2) := by
        funext u; cases u with | inl l => rfl | inr l => exact l.elim0
      rwa [hcomp] at hr
    have h2 : b dI - b d'I ∈ ooSet := by
      have hdd := h.2
      simp only [holds_le, ptValue_rv, ptValue_rvOne, ptValue_vfSub, ptValue_var, vfAssign,
        Sum.elim_inl] at hdd
      have hsub : iVFAdd (b dI).val (iVFNeg (b d'I).val) = (b dI - b d'I).val := by
        rw [sub_eq_add_neg]; rfl
      rw [hsub, ← SpecialTransformations.Milestone0.RVCalc.rv_one
        (show M ⊨ Axioms.ACVF from inferInstance)] at hdd
      exact (mem_ooSet_iff_v _).mpr ((modelValued_compatible _ (1 : VF M)).mp hdd |>.trans_eq (Valuation.map_one _))
    exact ⟨h1, h2⟩
  let k₁ := fun j => (repTerm R₁ j).1
  let ε₁ := repSign R₁
  let X₁ := fun j => (repTerm R₁ j).2
  let k₂ := fun j => (repTerm R₂ j).1
  let ε₂ := repSign R₂
  let X₂ := fun j => (repTerm R₂ j).2
  let adj {m : ℕ} (b : Fin (2 + p) → VF M) (q : Fin (2 + p)) (y : Fin m → Fin (2 + p)) :
      Bounded.adjoinPt (S.base : Set M) (Fin.append ![b q] (b ∘ y)) ⊆
        ((ext0 (fourierSetting hc S) b).C.base : Set M) :=
    adjoinPt_sub_base (base_subset_ext0 (fourierSetting hc S) b) (Fin.append ![b q] (b ∘ y))
      (Fin.addCases (fun j => by
        rw [Subsingleton.elim j 0]
        simpa only [Fin.append_left, Matrix.cons_val_zero] using coord_mem_ext0 (S := fourierSetting hc S) b q)
        (fun j => by simpa only [Fin.append_right, Function.comp_apply] using coord_mem_ext0 (S := fourierSetting hc S) b (y j)))
  let A₁ (j : Fin (R₁.pos.length + R₁.neg.length)) := selectedFibreCode (codeOf hc ϖ hU S hS (X₁ j)) dI y₁
  let A₁' (j : Fin (R₁.pos.length + R₁.neg.length)) := selectedFibreCode (codeOf hc ϖ hU S hS (X₁ j)) d'I y₁
  let A₂ (j : Fin (R₂.pos.length + R₂.neg.length)) := selectedFibreCode (codeOf hc ϖ hU S hS (X₂ j)) dI y₂
  let A₂' (j : Fin (R₂.pos.length + R₂.neg.length)) := selectedFibreCode (codeOf hc ϖ hU S hS (X₂ j)) d'I y₂
  obtain ⟨N₀, hN₀⟩ := bridge_four_families hc ϖ hU S hS β' hβ'
    k₁ ε₁ (repSign_spec R₁) A₁ A₁'
    (fun j => relabelParams_qf (fibreCode_isQF _ (codeOf_spec hc ϖ hU S hS (X₁ j)).1) _)
    (fun j => relabelParams_qf (fibreCode_isQF _ (codeOf_spec hc ϖ hU S hS (X₁ j)).1) _)
    k₂ ε₂ (repSign_spec R₂) A₂ A₂'
    (fun j => relabelParams_qf (fibreCode_isQF _ (codeOf_spec hc ϖ hU S hS (X₂ j)).1) _)
    (fun j => relabelParams_qf (fibreCode_isQF _ (codeOf_spec hc ϖ hU S hS (X₂ j)).1) _)
    (fun b _ j => Bounded.extObj (adj b dI y₁) (Bounded.fibreObject (X₁ j) (Fin.append ![b dI] (b ∘ y₁))))
    (fun b _ j => Bounded.extObj (adj b d'I y₁) (Bounded.fibreObject (X₁ j) (Fin.append ![b d'I] (b ∘ y₁))))
    (fun b _ j => Bounded.extObj (adj b dI y₂) (Bounded.fibreObject (X₂ j) (Fin.append ![b dI] (b ∘ y₂))))
    (fun b _ j => Bounded.extObj (adj b d'I y₂) (Bounded.fibreObject (X₂ j) (Fin.append ![b d'I] (b ∘ y₂))))
    (fun b _ j C hC => selectedFibreCode_realizesIn hc ϖ hU S hS b dI y₁ (X₁ j) C hC)
    (fun b _ j C hC => selectedFibreCode_realizesIn hc ϖ hU S hS b d'I y₁ (X₁ j) C hC)
    (fun b _ j C hC => selectedFibreCode_realizesIn hc ϖ hU S hS b dI y₂ (X₂ j) C hC)
    (fun b _ j C hC => selectedFibreCode_realizesIn hc ϖ hU S hS b d'I y₂ (X₂ j) C hC)
    (fun b hb => by
      obtain ⟨hb0, hdd⟩ := hβ'M b hb
      let U := ext0 (fourierSetting hc S) b
      let U₀ := ext0 (fourierSetting hc S) (b ∘ Fin.natAdd 2)
      have hU₀U : (U₀.C.base : Set M) ⊆ U.C.base :=
        reduce_extendVF_le (fourierSetting hc S) U (b ∘ Fin.natAdd 2)
          (base_subset_ext0 _ b) (fun i => coord_mem_ext0 _ (Fin.natAdd 2 i))
      have heq0 := congrArg (FourierSection5.Bdd.kccBc hU₀U) (heq (b ∘ Fin.natAdd 2) hb0)
      rw [← valAt_ifnBc, ← valAt_ifnBc,
        FourierSection5.Bdd.ifnBc_ifnBc, FourierSection5.Bdd.ifnBc_ifnBc] at heq0
      have heqKCC :
          valAt (ifnBc (base_subset_ext0 (fourierSetting hc S) b) (Submodule.Quotient.mk F₁))
              (b ∘ y₁) (fun i => coord_mem_ext0 (S := fourierSetting hc S) b (y₁ i)) =
            valAt (ifnBc (base_subset_ext0 (fourierSetting hc S) b) (Submodule.Quotient.mk F₂))
              (b ∘ y₂) (fun i => coord_mem_ext0 (S := fourierSetting hc S) b (y₂ i)) := heq0
      rw [valAt_mk_eq_irepSliceOmega, valAt_mk_eq_irepSliceOmega] at heqKCC
      have hd_mem : ∀ i : Fin 1, (![b dI] i).val ∈ (U.C.base : Set M) :=
        fun i => by rw [Subsingleton.elim i 0]; exact coord_mem_ext0 _ dI
      have hd'_mem : ∀ i : Fin 1, (![b d'I] i).val ∈ (U.C.base : Set M) :=
        fun i => by rw [Subsingleton.elim i 0]; exact coord_mem_ext0 _ d'I
      have hvalEq := valU_eq_of_kcc_eq _ _ heqKCC ![b dI] ![b d'I] hd_mem hd'_mem hdd
      have hrep₁ : F₁.1 = Quotient.mk _ (signedRep k₁ ε₁ X₁) := by
        simp only [k₁, ε₁, X₁, signedRep_repTerm, hR₁]
      have hrep₂ : F₂.1 = Quotient.mk _ (signedRep k₂ ε₂ X₂) := by
        simp only [k₂, ε₂, X₂, signedRep_repTerm, hR₂]
      have hS₁ (q : Fin (2 + p)) (hq : ∀ i : Fin 1, (![b q] i).val ∈ (U.C.base : Set M)) :
          valU (irepSliceOmega F₁ (b ∘ y₁) (base_subset_ext0 _ b)
              (fun i => coord_mem_ext0 (S := fourierSetting hc S) b (y₁ i))) ![b q] hq =
            ∑ j, (ε₁ j : KR U) * Bounded.toKRC hc (ModelValueGroup M) _
              (Bounded.cls hc (Bounded.extObj (adj b q y₁)
                (Bounded.fibreObject (X₁ j) (Fin.append ![b q] (b ∘ y₁))))) := by
        unfold valU
        rw [irepRaw_eq_signed F₁ (b ∘ y₁) (base_subset_ext0 _ b) _ ![b q] hq
          k₁ ε₁ X₁ (repSign_spec R₁) hrep₁]
        simp only [Bounded.valueAt, Bounded.baseChangeKRC_toKRC, Bounded.baseChange_cls]
      have hS₂ (q : Fin (2 + p)) (hq : ∀ i : Fin 1, (![b q] i).val ∈ (U.C.base : Set M)) :
          valU (irepSliceOmega F₂ (b ∘ y₂) (base_subset_ext0 _ b)
              (fun i => coord_mem_ext0 (S := fourierSetting hc S) b (y₂ i))) ![b q] hq =
            ∑ j, (ε₂ j : KR U) * Bounded.toKRC hc (ModelValueGroup M) _
              (Bounded.cls hc (Bounded.extObj (adj b q y₂)
                (Bounded.fibreObject (X₂ j) (Fin.append ![b q] (b ∘ y₂))))) := by
        unfold valU
        rw [irepRaw_eq_signed F₂ (b ∘ y₂) (base_subset_ext0 _ b) _ ![b q] hq
          k₂ ε₂ X₂ (repSign_spec R₂) hrep₂]
        simp only [Bounded.valueAt, Bounded.baseChangeKRC_toKRC, Bounded.baseChange_cls]
      rw [hS₁ dI hd_mem, hS₁ d'I hd'_mem, hS₂ dI hd_mem, hS₂ d'I hd'_mem] at hvalEq
      exact hvalEq)
  obtain ⟨m₁s, N₁, hN₁⟩ := KCCAux.support_radius_spec hc ϖ hU S hS R₁
  obtain ⟨m₂s, N₂, hN₂⟩ := KCCAux.support_radius_spec hc ϖ hU S hS R₂
  refine ⟨max N₀ (max N₁ N₂), fun L hL ψ hψ b hb => ?_⟩
  have hL₀ : N₀ < L.p := (le_max_left _ _).trans_lt hL
  have hL₁ : N₁ < L.p := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hL
  have hL₂ : N₂ < L.p := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hL
  have hfin₁ : (Function.support fun q : L.carrier ⧸ mmSub L.carrier =>
      repLocal hc ϖ hU S hS R₁ L (Fin.append ![Quotient.out q] (b ∘ x₁))).Finite :=
    (ballCosets_finite (K := L.carrier) (m₁s * SpecializingHK.PaperIII.Section3.eL L)).subset fun q hq => by
      by_contra hnot
      rw [Set.mem_ofPred_eq] at hnot
      exact hq (hN₁ L hL₁ _ ⟨Fin.castAdd m₁ 0, by
        simpa only [Fin.append_left, Matrix.cons_val_zero] using hnot⟩)
  have hfin₂ : (Function.support fun q : L.carrier ⧸ mmSub L.carrier =>
      repLocal hc ϖ hU S hS R₂ L (Fin.append ![Quotient.out q] (b ∘ x₂))).Finite :=
    (ballCosets_finite (K := L.carrier) (m₂s * SpecializingHK.PaperIII.Section3.eL L)).subset fun q hq => by
      by_contra hnot
      rw [Set.mem_ofPred_eq] at hnot
      exact hq (hN₂ L hL₂ _ ⟨Fin.castAdd m₂ 0, by
        simpa only [Fin.append_left, Matrix.cons_val_zero] using hnot⟩)
  change spPsi (fun d => repLocal hc ϖ hU S hS R₁ L (Fin.append ![d] (b ∘ x₁))) ψ =
    spPsi (fun d => repLocal hc ϖ hU S hS R₂ L (Fin.append ![d] (b ∘ x₂))) ψ
  refine spPsi_sub_eq_zero hfin₁ hfin₂ (fun d v hv => ?_) hψ
  let b' : Fin (2 + p) → L.carrier := Fin.append ![d + v, d] b
  have hb'0 : b' dI = d + v := by simp [b', dI, Fin.append_left]
  have hb'1 : b' d'I = d := by simp [b', d'I, Fin.append_left]
  have hb'tail : b' ∘ Fin.natAdd 2 = b := funext (Fin.append_right _ b)
  have hb'L : L.HoldsAt β' b' Fin.elim0 := by
    change Holds L.pt β' (L.assign b' Fin.elim0)
    refine (holds_and _ _ _).mpr ⟨?_, ?_⟩
    · rw [AffineAux.holds_relabel]
      have hcomp : L.assign b' Fin.elim0 ∘ Sum.map (Fin.natAdd 2) id = L.assign b Fin.elim0 := by
        funext u
        cases u with
        | inl l =>
          change Sum.inl ((b' ∘ Fin.natAdd 2) l) = Sum.inl (b l)
          rw [congrFun hb'tail l]
        | inr l => exact l.elim0
      rw [hcomp]
      exact hb
    · simp only [holds_le, ptValue_rv, ptValue_rvOne, ptValue_vfSub, ptValue_var,
        PointedLocalField.assign, mixedAssign, Sum.elim_inl, rvMap_eq, rvOne_eq, le_inr,
        vfNeg_eq, vfAdd_eq, _root_.RVCalc.vrv_rv, value_one, ← sub_eq_add_neg, hb'0, hb'1,
        add_sub_cancel_left]
      exact hv
  have hbr := (hN₀ L hL₀ b' hb'L).2
  have hy1 : b' ∘ y₁ = b ∘ x₁ := by
    change (b' ∘ Fin.natAdd 2) ∘ x₁ = b ∘ x₁; rw [hb'tail]
  have hy2 : b' ∘ y₂ = b ∘ x₂ := by
    change (b' ∘ Fin.natAdd 2) ∘ x₂ = b ∘ x₂; rw [hb'tail]
  simp_rw [A₁, A₁', A₂, A₂', selectedFibreCode_volL, hb'0, hb'1, hy1, hy2] at hbr
  simpa only [repLocal_eq_signed hc ϖ hU S hS R₁, repLocal_eq_signed hc ϖ hU S hS R₂,
    homLocal, ← mul_assoc, k₁, ε₁, X₁, k₂, ε₂, X₂] using hbr

include hU hS in
/-- Multiplying a Schwartz function `Fg` by `toKCC (oPow' n r)` (with `r ∈ VF(𝕊_ϖ) \ {0}`)
specializes to multiplying `locC` by `dx(𝔬(0, v_L(r)))`, for `p_L` large. -/
private theorem locC_oPow_smul {n : ℕ} (r : VF M) (hr : r ≠ 0) (hrS : r.val ∈ (S.base : Set M))
    (rL : ∀ L : PointedLocalField, L.carrier) (hrL : IsSpecOf ϖ r rL)
    (Fg Ff : IRep (fourierSetting hc S) n)
    (Rg Rf : Bounded.Rep (S.base : Set M) (1 + n))
    (hRg : Quotient.mk _ Rg = Fg.1) (hRf : Quotient.mk _ Rf = Ff.1)
    (hsmul : toKCC (fourierSetting hc S) (oPow' (fourierSetting hc S) n r hr hrS) •
        (Submodule.Quotient.mk Fg : IFn (fourierSetting hc S) n) =
      Submodule.Quotient.mk Ff) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → rL L ≠ 0 ∧ ∀ ψ ∈ Psi L.carrier, ∀ x : Fin n → L.carrier,
      ((dxMeasure L.carrier n (cube L.carrier 0 (ordZ L.carrier (rL L)))).toReal : ℂ) *
        locC hc ϖ hU S hS Rg L ψ x = locC hc ϖ hU S hS Rf L ψ x := by
  let Sf := fourierSetting hc S
  let U := oPowObj Sf n r hr hrS
  let cU := codeOf hc ϖ hU S hS U
  have hcU := codeOf_spec hc ϖ hU S hS U
  obtain ⟨N₀, hN₀⟩ := nonzero_of_IsSpecOf hU hr hrL
  obtain ⟨hmk_smul, N₁, hN₁⟩ := repLocal_smulObj hc ϖ hU S hS U cU hcU.1 hcU.2 Rg
  have hmk_opow : (Quotient.mk _ (smulRep Sf U Rg) : Sf.Fun (1 + n)) =
      smulFun Sf (oPow' Sf n r hr hrS) Fg.1 := by
    rw [hmk_smul, hRg]
    exact congrArg (fun c => smulFun Sf c Fg.1) (toKRC_cls_oPowObj Sf n r hr hrS)
  have hFs_inv : FirstInv Sf mmSet (smulFun Sf (oPow' Sf n r hr hrS) Fg.1) := by
    refine (firstInv_iff_lastSlice _ _).mpr fun b => ?_
    change FourierSection3.Bdd.Inv (ext0 Sf b) mmSet
      (lastSlice Sf ((oPow' Sf n r hr hrS) • Fg.1) b)
    rw [lastSlice_smul]
    exact Inv.smul _ ((firstInv_iff_lastSlice _ _).mp Fg.2 b)
  let Fs : IRep Sf n := ⟨smulFun Sf (oPow' Sf n r hr hrS) Fg.1, hFs_inv⟩
  have hFs_eq : (Submodule.Quotient.mk Fs : IFn Sf n) = Submodule.Quotient.mk Ff := by
    rw [← hsmul]
    refine ifn_ext fun x => ?_
    rw [valueKCC_mk, kccAt, valueKCC_kccSmul, valueKCC_mk, kccAt, kccBc_toKCC]
    change Ideal.Quotient.mk (fnVOIdeal (ext0 Sf x)) ⟨lastSlice Sf (smulFun Sf _ Fg.1) x, _⟩ =
      Ideal.Quotient.mk (fnVOIdeal (ext0 Sf x))
        (algebraMap (KR (ext0 Sf x)) (FnOmega (ext0 Sf x))
          (Bounded.baseChangeKRC Sf.hc (ModelValueGroup M) (base_subset_ext0 Sf x) (oPow' Sf n r hr hrS)) *
          ⟨lastSlice Sf Fg.1 x, _⟩)
    congr 1
    apply Subtype.ext
    change lastSlice Sf (smulFun Sf (oPow' Sf n r hr hrS) Fg.1) x =
      (algebraMap (KR (ext0 Sf x)) (FnOmega (ext0 Sf x))
        (Bounded.baseChangeKRC Sf.hc (ModelValueGroup M) (base_subset_ext0 Sf x) (oPow' Sf n r hr hrS)) *
        ⟨lastSlice Sf Fg.1 x, _⟩).1
    rw [← Algebra.smul_def]
    exact lastSlice_smul (oPow' Sf n r hr hrS) Fg.1 x
  obtain ⟨N₂, hN₂⟩ := locC_eq_of_mk_eq hc ϖ hU S hS Fs Ff (smulRep Sf U Rg) Rf hmk_opow hRf hFs_eq
  obtain ⟨φ, hφ, hφM, hφL⟩ := hrL
  obtain ⟨Nφ, hNφ⟩ := (eventually_largeP_iff _).mp hφL
  let A : Fin 2 → VFCode 1 0 n :=
    ![relabelParams cU (Sum.map Fin.elim0 id), oPowCode n]
  have hAqf : ∀ i : Fin 2, (A i).IsQF := fun i => by
    fin_cases i
    · exact relabelParams_qf hcU.1 _
    · exact oPowCode_isQF n
  obtain ⟨N₃, hN₃⟩ := bridge_fixed_codes hc ϖ hU S hS φ hφ (fun _ : Fin 2 => n) ![1, -1]
    (fun i => by fin_cases i <;> simp) A hAqf
    (fun b _ => Bounded.extObj (Bounded.subset_adjoinPt (S.base : Set M) b) U)
    (fun b hb i C hC => by
      have hbr : b 0 = r := (hφM (b 0)).mp (by
        have he : ![b 0] = b := by funext j; fin_cases j; rfl
        rwa [he])
      have hb' : ![r] = b := by funext j; fin_cases j; exact hbr.symm
      fin_cases i
      · dsimp only [A, Matrix.cons_val_zero]
        apply relabelParams_realizesIn
        have hcomp : vfAssign b ∘ Sum.map (Fin.elim0 : Fin 0 → Fin 1) id = noParams := by
          funext u; rcases u with u | u <;> exact u.elim0
        rw [hcomp, Bounded.extObj_comp]
        exact ⟨hcU.2.arity, hcU.2.dom, fun w => hcU.2.form ⟨w.val, w.property⟩⟩
      · dsimp only [A, Matrix.cons_val_one]
        erw [Bounded.extObj_comp]
        have hcomp : vfAssign b = vfAssign ![r] := congrArg vfAssign hb'.symm
        rw [hcomp]
        exact oPowCode_realizesIn hc ϖ Sf n r hr hrS C ((Bounded.subset_adjoinPt _ b).trans hC))
    (fun b _ => by
      simp [Fin.sum_univ_two])
  refine ⟨max (max N₀ N₁) (max N₂ (max Nφ N₃)), fun L hL => ?_⟩
  have hL₀ : N₀ < L.p := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hL
  have hL₁ : N₁ < L.p := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hL
  have hL₂ : N₂ < L.p := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hL
  have hLφ : Nφ < L.p := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hL
  have hL₃ : N₃ < L.p := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hL
  have hrL0 : rL L ≠ 0 := hN₀ L hL₀
  have hbr := (hN₃ L hL₃ ![rL L] ((hNφ L hLφ (rL L)).mpr rfl)).2
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one,
    Int.cast_neg, one_mul, neg_mul] at hbr
  have hA0_vol : (A 0).volL L ![rL L] Fin.elim0 = cU.volL L Fin.elim0 Fin.elim0 := by
    dsimp only [A, Matrix.cons_val_zero]
    apply relabelParams_vol
    funext u; rcases u with u | u <;> exact u.elim0
  have hA1_vol : (A 1).volL L ![rL L] Fin.elim0 =
      haarPi L.carrier n (cube L.carrier 0 (ordZ L.carrier (rL L))) :=
    oPowCode_volL n L hrL0
  rw [hA0_vol, hA1_vol] at hbr
  have hvol_eq : qInvSqrt L.carrier ^ n * (cU.volL L Fin.elim0 Fin.elim0).toReal =
      (dxMeasure L.carrier n (cube L.carrier 0 (ordZ L.carrier (rL L)))).toReal := by
    have hsub0 : qInvSqrt L.carrier ^ n * (cU.volL L Fin.elim0 Fin.elim0).toReal =
        qInvSqrt L.carrier ^ n *
          (haarPi L.carrier n (cube L.carrier 0 (ordZ L.carrier (rL L)))).toReal := by
      linarith
    rw [hsub0]
    unfold dxMeasure
    simp only [Measure.smul_apply, smul_eq_mul]
    have hnn : 0 ≤ qInvSqrt L.carrier ^ n :=
      pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) n
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hnn]
  refine ⟨hrL0, fun ψ hψ x => ?_⟩
  rw [← hN₂ L hL₂ ψ hψ x]
  change ((dxMeasure L.carrier n (cube L.carrier 0 (ordZ L.carrier (rL L)))).toReal : ℂ) *
      spPsi (fun d => repLocal hc ϖ hU S hS Rg L (Fin.append ![d] x)) ψ =
    spPsi (fun d => repLocal hc ϖ hU S hS (smulRep Sf U Rg) L (Fin.append ![d] x)) ψ
  rw [spPsi_mul_left L.carrier]
  refine finsum_congr fun d => ?_
  dsimp only
  rw [hN₁ L hL₁ (Fin.append ![Quotient.out d] x), hvol_eq]

/-! ## The Fourier transform of a distribution on a bounded range -/

set_option maxHeartbeats 1200000 in
include hU hS in
/-- **Proposition 3.7 (3) and the paragraph after it (Fourier transform on a bounded range,
given-representatives form).**

Let `D` be a distribution over `𝕊_ϖ` (not necessarily uniform), and fix a bounded range given by
nonzero base points `e, c₁, c₂ ∈ VF(𝕊_ϖ)`. Let `r₀ := fr c₁ e` (so `|r₀| = min(|c₁|⁻¹, |e|⁻¹)`)
and `e' := c₂⁻¹`. Suppose:
(i) `(Fhat, Rhat)` represents `fourierDist D` on the range `(e, c₁, c₂)`;
(ii) `(F, R)` represents `D` on the dual range `(c₂⁻¹, c₂⁻¹, r₀)`;
(iii) `eL, c₁L, c₂L, r₀L` are the specializations of `e, c₁, c₂, r₀`.

Then there exists `N : ℕ` (depending on the range and representatives) such that for `p_L > N`,
every `ψ ∈ Ψ_L`, every cube `𝔬(a, v_L(c))` of the range (`c ≠ 0`, `|c₂L| ≤ |c| ≤ |c₁L|`,
`a ∈ 𝔠(0, v_L(eL))`), and every partition `s` of the dual box `|y| ≤ |c₂L|⁻¹` into disjoint open
cubes of radius `v_L(r₀L)`,

```
𝔇̂_{L,ψ}(c, a) = ∑_{b ∈ s} 𝓕_ψ(𝟙_{𝔬(a, v_L(c))})(b) · 𝔇_{L,ψ}(r₀L, b).
```
-/
theorem fourierDist_bounded_range_fourier {n : ℕ} (D : Dist (fourierSetting hc S) n)
    (e c₁ c₂ : VF M) (he : e ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (heS : e.val ∈ (S.base : Set M)) (hc₁S : c₁.val ∈ (S.base : Set M)) (hc₂S : c₂.val ∈ (S.base : Set M))
    (Fhat : IRep (fourierSetting hc S) (1 + n))
    (Rhat : Bounded.Rep (S.base : Set M) (1 + (1 + n)))
    (hRhat : Quotient.mk _ Rhat = Fhat.1)
    (hFhat : ∀ (T : Setting M) (hST : ((fourierSetting hc S).C.base : Set M) ⊆ T.C.base)
      (c : VF M) (hc0 : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M))
      (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)),
      Valued.v c₂ ≤ Valued.v c → Valued.v c ≤ Valued.v c₁ → InBox e x →
        valAt (ifnBc hST (Submodule.Quotient.mk Fhat)) (Fin.append (fun _ : Fin 1 => c) x)
          (append_mem_base (fun _ => hcT) hx) =
        valAt (ifnBc (sce_le hST hcT (hST heS)) ((fourierDist D).fam c e hc0 he)) x hx)
    (F : IRep (fourierSetting hc S) (1 + n))
    (R : Bounded.Rep (S.base : Set M) (1 + (1 + n)))
    (hR : Quotient.mk _ R = F.1)
    (hF : ∀ (T : Setting M) (hST : ((fourierSetting hc S).C.base : Set M) ⊆ T.C.base)
      (r : VF M) (hr0 : r ≠ 0) (hrT : r.val ∈ (T.C.base : Set M))
      (y : Fin n → VF M) (hy : ∀ i, (y i).val ∈ (T.C.base : Set M)),
      Valued.v (fr c₁ e) ≤ Valued.v r → Valued.v r ≤ Valued.v c₂⁻¹ → InBox c₂⁻¹ y →
        valAt (ifnBc hST (Submodule.Quotient.mk F)) (Fin.append (fun _ : Fin 1 => r) y)
          (append_mem_base (fun _ => hrT) hy) =
        valAt (ifnBc (sce_le hST hrT (hST (base_inv (S := fourierSetting hc S) hc₂S)))
          (D.fam r c₂⁻¹ hr0 (inv_ne_zero hc₂))) y hy)
    (eL c₁L c₂L r₀L : ∀ L : PointedLocalField, L.carrier)
    (heL : IsSpecOf ϖ e eL) (hc₁L : IsSpecOf ϖ c₁ c₁L)
    (hc₂L : IsSpecOf ϖ c₂ c₂L) (hr₀L : IsSpecOf ϖ (fr c₁ e) r₀L) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p →
      eL L ≠ 0 ∧ c₁L L ≠ 0 ∧ c₂L L ≠ 0 ∧ r₀L L ≠ 0 ∧
      ∀ (ψ : AddChar L.carrier ℂ), ψ ∈ Psi L.carrier →
        ∀ (c : L.carrier) (a : Fin n → L.carrier),
          c ≠ 0 → vL L.carrier (c₂L L) ≤ vL L.carrier c → vL L.carrier c ≤ vL L.carrier (c₁L L) →
          InBoxL (eL L) a →
          ∀ s : Finset (Fin n → L.carrier),
            (∀ b ∈ s, b ∈ cube L.carrier 0 (ordZ L.carrier (c₂L L)⁻¹ - 1)) →
            (∀ b ∈ s, ∀ b' ∈ s, b' ∈ cube L.carrier b (ordZ L.carrier (r₀L L)) → b = b') →
            (∀ y ∈ cube L.carrier 0 (ordZ L.carrier (c₂L L)⁻¹ - 1),
              ∃ b ∈ s, y ∈ cube L.carrier b (ordZ L.carrier (r₀L L))) →
            locC hc ϖ hU S hS Rhat L ψ (Fin.append ![c] a) =
              ∑ b ∈ s,
                fourierDx L.carrier ψ ((cube L.carrier a (ordZ L.carrier c)).indicator 1) b *
                  locC hc ϖ hU S hS R L ψ (Fin.append ![r₀L L] b) := by
  let Sf := fourierSetting hc S
  let r₀ : VF M := fr c₁ e
  have hr₀ : r₀ ≠ 0 := fr_ne_zero hc₁ he
  have hr₀S : r₀.val ∈ (S.base : Set M) := fr_mem (T := Sf) hc₁S heS
  have hc₂Inv : c₂⁻¹ ≠ 0 := inv_ne_zero hc₂
  have hc₂InvS : (c₂⁻¹).val ∈ (S.base : Set M) := base_inv (S := Sf) hc₂S
  obtain ⟨Ne0, hNe0⟩ := nonzero_of_IsSpecOf hU he heL
  obtain ⟨Nc₁0, hNc₁0⟩ := nonzero_of_IsSpecOf hU hc₁ hc₁L
  obtain ⟨Nc₂0, hNc₂0⟩ := nonzero_of_IsSpecOf hU hc₂ hc₂L
  obtain ⟨Nr₀0, hNr₀0⟩ := nonzero_of_IsSpecOf hU hr₀ hr₀L
  -- Vacuous case: `v(c₁) < v(c₂)` makes the radius interval empty for `p_L` large.
  by_cases h12 : Valued.v c₂ ≤ Valued.v c₁
  swap
  · obtain ⟨Nlt, hNlt⟩ := localVal_lt_of_IsSpecOf ϖ hU hc₁L hc₂L (lt_of_not_ge h12)
    refine ⟨max (max Ne0 Nc₁0) (max Nc₂0 (max Nr₀0 Nlt)), fun L hL => ?_⟩
    have hL1 : Ne0 < L.p := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hL
    have hL2 : Nc₁0 < L.p := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hL
    have hL3 : Nc₂0 < L.p := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hL
    have hL4 : Nr₀0 < L.p := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hL
    have hL5 : Nlt < L.p := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hL
    refine ⟨hNe0 L hL1, hNc₁0 L hL2, hNc₂0 L hL3, hNr₀0 L hL4, fun ψ _ c a _ h2c hc1 _ => ?_⟩
    exact (not_lt_of_ge (h2c.trans hc1) (hNlt L hL5)).elim
  -- Non-empty range: `|c₂| ≤ |c₁|`, so `|r₀| ≤ |c₁|⁻¹ ≤ |c₂|⁻¹`.
  have hr₀_le_c₂Inv : Valued.v r₀ ≤ Valued.v c₂⁻¹ :=
    (fr_le_c c₁ e).trans (v_inv_le_inv hc₂ h12)
  have hc₁InvL : IsSpecOf ϖ c₁⁻¹ (fun L => (c₁L L)⁻¹) := isSpecOf_inv hc ϖ hU S hS hc₁ hc₁S hc₁L
  have heInvL : IsSpecOf ϖ e⁻¹ (fun L => (eL L)⁻¹) := isSpecOf_inv hc ϖ hU S hS he heS heL
  have hc₂InvL : IsSpecOf ϖ c₂⁻¹ (fun L => (c₂L L)⁻¹) := isSpecOf_inv hc ϖ hU S hS hc₂ hc₂S hc₂L
  obtain ⟨Nr₀c₁, hNr₀c₁⟩ := localVal_le_of_IsSpecOf hU hr₀L hc₁InvL (fr_le_c c₁ e)
  obtain ⟨Nr₀e, hNr₀e⟩ := localVal_le_of_IsSpecOf hU hr₀L heInvL (fr_le_e c₁ e)
  -- Box `E = maxPt c₁ e` contains every cube of the range; its inverse has norm `|r₀|`.
  let E : VF M := maxPt c₁ e
  have hE0 : E ≠ 0 := maxPt_ne_zero hc₁ he
  have hES : E.val ∈ (S.base : Set M) := maxPt_mem (T := Sf) hc₁S heS
  obtain ⟨EL, hEL, NE0, hNE0⟩ := exists_nonzero_spec_of_mem hc ϖ hU S hS E hE0 hES
  obtain ⟨NeE, hNeE⟩ := localVal_le_of_IsSpecOf hU heL hEL (le_maxPt_right c₁ e)
  obtain ⟨Nc₁E, hNc₁E⟩ := localVal_le_of_IsSpecOf hU hc₁L hEL (le_maxPt_left c₁ e)
  -- Build the single Schwartz functions `f₀`, `fourierIFn f₀`, `g₀`, and `h = AlmostInt.ofIFn g₀`.
  have hdown : ((sce Sf r₀ c₂⁻¹).C.base : Set M) ⊆ Sf.C.base :=
    ext0_le_self (pt2 r₀ c₂⁻¹) (fun j => by fin_cases j <;> assumption)
  let f₀ : IFn Sf n := ifnBc hdown (D.fam r₀ c₂⁻¹ hr₀ hc₂Inv)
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
  obtain ⟨fE, hfE⟩ := (fourierDist D).unif E c₁ c₂ hE0 hc₂ hES hc₁S hc₂S
  obtain ⟨FhatE, hFhatE_mk⟩ := Submodule.Quotient.mk_surjective _ fE
  rw [← hFhatE_mk] at hfE
  let RhatE := Quotient.out FhatE.1
  have hRhatE : Quotient.mk _ RhatE = FhatE.1 := Quotient.out_eq _
  -- Step 1: On `(E, c₁, c₂)`, `FhatE` agrees with `h.dist`.
  have hFhatE_eq_hdist :
      ∀ (T : Setting M) (hST : (Sf.C.base : Set M) ⊆ T.C.base)
        (c : VF M) (hc0 : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M))
        (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)),
        Valued.v c₂ ≤ Valued.v c → Valued.v c ≤ Valued.v c₁ → InBox E x →
          valAt (ifnBc hST (Submodule.Quotient.mk FhatE)) (Fin.append (fun _ : Fin 1 => c) x)
            (append_mem_base (fun _ => hcT) hx) =
          valAt (ifnBc (sce_le hST hcT (hST hES)) (h.dist.fam c E hc0 hE0)) x hx := by
    intro T hST c hc0 hcT x hx h2c hc1 hxE
    rw [hfE T hST c hc0 hcT x hx h2c hc1 hxE]
    change (fourierDist D).val T hST x hx c hc0 hcT E hE0 (hST hES) =
      h.dist.val T hST x hx c hc0 hcT E hE0 (hST hES)
    have hr₀c : Valued.v r₀ * Valued.v c ≤ 1 :=
      (mul_le_mul_of_nonneg_right (fr_le_c c₁ e) zero_le).trans (v_inv_mul_le_one hc₁ hc1)
    have hr₀x : ∀ i, Valued.v r₀ * Valued.v (x i) ≤ 1 := fun i => by
      dsimp only [E, maxPt] at hxE
      split_ifs at hxE with hle
      · exact fr_mul_le he (hxE i)
      · exact fr_mul_le_c hc₁ (hxE i)
    rw [val_fourierDist D T hST x hx c hc0 hcT E hE0 (hST hES) hxE,
      ← integral_fourier_ball D T hST r₀ c₂⁻¹ hr₀ hc₂Inv (hST hr₀S) (hST hc₂InvS)
        x hx c hc0 hcT (v_inv_le_inv hc₂ h2c) hr₀c hr₀x,
      AlmostInt.val_dist h T hST x hx c hc0 hcT E hE0 (hST hES) hxE]
    have hmul_g₀ : mulIFn T n (h.on T hST (maxPt c E) (maxPt_ne_zero hc0 hE0) (maxPt_mem hcT (hST hES)))
        (indBall T x c hc0 hx hcT) =
        mulIFn T n (ifnBc hST g₀) (indBall T x c hc0 hx hcT) := by
      change mulIFn T n (ifnBc (sbox_le hST (maxPt_mem hcT (hST hES)))
          (mulIFn _ n (ifnBc (base_subset_ext0 Sf _) g₀) (cBox _ (maxPt c E) _ _))) _ = _
      rw [ifnBc_mulIFn, FourierSection5.Bdd.ifnBc_ifnBc, ifnBc_cBox, mulIFn_assoc,
        mulIFn_comm (cBox T _ _ _),
        mulIFn_indBall_cBox x c (maxPt c E) hc0 _ hx hcT _
          (fun i => (hxE i).trans (le_maxPt_right c E)) (le_maxPt_left c E)]
    rw [hmul_g₀]
    dsimp only [g₀, f₀hat, f₀]
    rw [ifnBc_kccSmul, ifnBc_fourierIFn, FourierSection5.Bdd.ifnBc_ifnBc,
      mulIFn_kccSmul_left, integralIFn_smul, kccBc_cPow]
  -- Step 2: `almostInt_bounded_range_dist` gives `locC RhatE = ∫_{cube} locC R₁`.
  obtain ⟨N_int, hN_int⟩ := almostInt_bounded_range_dist hc ϖ hU S hS h E c₁ c₂
    hE0 hc₁ hc₂ hES hc₁S hc₂S (le_maxPt_left c₁ e) F₁ R₁ hF₁ hR₁ FhatE RhatE hRhatE
    hFhatE_eq_hdist EL c₁L c₂L hEL hc₁L hc₂L
  -- Step 3: `locC Rhat = locC RhatE` on the range `(e, c₁, c₂)`.
  obtain ⟨φe, hφe, hφeM, hφeL⟩ := id heL
  obtain ⟨φ₁, hφ₁, hφ₁M, hφ₁L⟩ := id hc₁L
  obtain ⟨φ₂, hφ₂, hφ₂M, hφ₂L⟩ := id hc₂L
  obtain ⟨φr₀, hφr₀, hφr₀M, hφr₀L⟩ := id hr₀L
  obtain ⟨φE, hφE, hφEM, hφEL⟩ := id hEL
  obtain ⟨φc₂Inv, hφc₂Inv, hφc₂InvM, hφc₂InvL⟩ := id hc₂InvL
  obtain ⟨N_spec, hN_spec⟩ := (eventually_largeP_iff _).mp
    (hφeL.and (hφ₁L.and (hφ₂L.and (hφr₀L.and (hφEL.and hφc₂InvL)))))
  have hRhat_eq_RhatE :
      ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier,
        ∀ c : L.carrier, c ≠ 0 → vL L.carrier (c₂L L) ≤ vL L.carrier c →
          vL L.carrier c ≤ vL L.carrier (c₁L L) → ∀ a : Fin n → L.carrier, InBoxL (eL L) a →
            locC hc ϖ hU S hS Rhat L ψ (Fin.append ![c] a) =
              locC hc ϖ hU S hS RhatE L ψ (Fin.append ![c] a) := by
    let p := 4 + n
    let t (i : Fin p) : LRVpt.Term (Fin p ⊕ Fin 0) := Term.var (Sum.inl i)
    let cI : Fin p := Fin.castAdd n 0
    let eI : Fin p := Fin.castAdd n 1
    let c₁I : Fin p := Fin.castAdd n 2
    let c₂I : Fin p := Fin.castAdd n 3
    let aI : Fin n → Fin p := Fin.natAdd 4
    let caI : Fin (1 + n) → Fin p := charSelect cI aI
    let β : LRVpt.Formula (Fin p ⊕ Fin 0) :=
      ((∼ ((PtTerm.rv (t cI)).equal PtTerm.rvZero)) ⊓
        ((PtTerm.le (PtTerm.rv (t cI)) (PtTerm.rv (t c₂I))) ⊓
          ((PtTerm.le (PtTerm.rv (t c₁I)) (PtTerm.rv (t cI))) ⊓
            (Formula.iInf fun i : Fin n => PtTerm.le (PtTerm.rv (t eI)) (PtTerm.rv (t (aI i))))))) ⊓
        (singletonAt φe eI ⊓ (singletonAt φ₁ c₁I ⊓ singletonAt φ₂ c₂I))
    have hβ : β.IsQF :=
      ((BoundedFormula.IsAtomic.equal _ _).isQF.not.inf
        ((BoundedFormula.IsAtomic.rel _ _).isQF.inf
          ((BoundedFormula.IsAtomic.rel _ _).isQF.inf
            (isQF_iInf _ fun _ => (BoundedFormula.IsAtomic.rel _ _).isQF)))).inf
        ((hφe.relabel _).inf ((hφ₁.relabel _).inf (hφ₂.relabel _)))
    obtain ⟨N, hN⟩ := locC_eq_on_qf hc ϖ hU S hS β hβ Fhat Rhat hRhat FhatE RhatE hRhatE caI caI
      (fun b hb => by
        have h := (holds_and _ _ _).mp hb
        have hends := h.2
        simp only [holds_and, holds_singletonAt, vfAssign, Sum.elim_inl] at hends
        have heq : b eI = e := (hφeM _).mp (by simpa only [vfAssign_one] using hends.1)
        have h₁ : b c₁I = c₁ := (hφ₁M _).mp (by simpa only [vfAssign_one] using hends.2.1)
        have h₂ : b c₂I = c₂ := (hφ₂M _).mp (by simpa only [vfAssign_one] using hends.2.2)
        have hs := h.1
        simp only [t, holds_and, holds_iInf, holds_le, ptValue_rv, ptValue_var, vfAssign,
          Sum.elim_inl] at hs
        have hc0 : b cI ≠ 0 := (holds_radius (vfAssign b) (Sum.inl cI) (b cI) rfl).mp hs.1
        have hlo : Valued.v c₂ ≤ Valued.v (b cI) := h₂ ▸ (modelValued_compatible _ _).mp hs.2.1
        have hhi : Valued.v (b cI) ≤ Valued.v c₁ := h₁ ▸ (modelValued_compatible _ _).mp hs.2.2.1
        have hbox : InBox e (b ∘ aI) := heq ▸ fun i => (modelValued_compatible _ _).mp (hs.2.2.2 i)
        have hboxE : InBox E (b ∘ aI) := fun i => (hbox i).trans (le_maxPt_right c₁ e)
        have hST := base_subset_ext0 Sf b
        have hca : b ∘ caI = Fin.append (fun _ : Fin 1 => b cI) (b ∘ aI) := by
          rw [comp_charSelect]; congr 1; funext i; fin_cases i; rfl
        have h1 : valAt (ifnBc hST (Submodule.Quotient.mk Fhat)) (b ∘ caI)
            (fun i => coord_mem_ext0 (S := Sf) b (caI i)) =
            valAt (ifnBc (sce_le hST (coord_mem_ext0 _ cI) (hST heS))
              ((fourierDist D).fam (b cI) e hc0 he)) (b ∘ aI) (fun i => coord_mem_ext0 _ (aI i)) := by
          simpa only [hca] using hFhat _ hST (b cI) hc0 (coord_mem_ext0 _ cI) (b ∘ aI)
            (fun i => coord_mem_ext0 _ (aI i)) hlo hhi hbox
        have h2 : valAt (ifnBc hST (Submodule.Quotient.mk FhatE)) (b ∘ caI)
            (fun i => coord_mem_ext0 (S := Sf) b (caI i)) =
            valAt (ifnBc (sce_le hST (coord_mem_ext0 _ cI) (hST hES))
              ((fourierDist D).fam (b cI) E hc0 hE0)) (b ∘ aI) (fun i => coord_mem_ext0 _ (aI i)) := by
          simpa only [hca] using hfE _ hST (b cI) hc0 (coord_mem_ext0 _ cI) (b ∘ aI)
            (fun i => coord_mem_ext0 _ (aI i)) hlo hhi hboxE
        rw [h1, h2]
        exact (fourierDist D).compat _ hST (b cI) (b cI) e E hc0 hc0 he hE0
          (coord_mem_ext0 _ cI) (coord_mem_ext0 _ cI) (hST heS) (hST hES) rfl
          (b ∘ aI) (fun i => coord_mem_ext0 _ (aI i)) hbox hboxE)
    refine ⟨max N (max Ne0 N_spec), fun L hL ψ hψ c hc0 h2c hc1 a ha => ?_⟩
    have hLN : N < L.p := (le_max_left _ _).trans_lt hL
    have hLe : Ne0 < L.p := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hL
    have hLs : N_spec < L.p := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hL
    let b : Fin p → L.carrier := Fin.append ![c, eL L, c₁L L, c₂L L] a
    have hbc : b cI = c := by simp [b, cI, Fin.append_left]
    have hbe : b eI = eL L := by simp [b, eI, Fin.append_left]
    have hbc₁ : b c₁I = c₁L L := by simp [b, c₁I, Fin.append_left]
    have hbc₂ : b c₂I = c₂L L := by simp [b, c₂I, Fin.append_left]
    have hba : b ∘ aI = a := funext (Fin.append_right _ a)
    have hca : b ∘ caI = Fin.append ![c] a := by rw [comp_charSelect, hbc, hba]
    have hbL : L.HoldsAt β b Fin.elim0 := by
      change Holds L.pt β (L.assign b Fin.elim0)
      obtain ⟨hφe', hφ₁', hφ₂', _⟩ := hN_spec L hLs
      refine (holds_and _ _ _).mpr ⟨?_, ?_⟩
      · simp only [t, holds_and, holds_not, holds_iInf, holds_le, holds_rvEqZero, ptValue_rv,
          ptValue_var, PointedLocalField.assign, mixedAssign, Sum.elim_inl, rvMap_eq, rvZero_eq,
          le_inr, _root_.RVCalc.vrv_rv, _root_.RVCalc.rv_eq_none_iff, Sum.inr.injEq,
          hbc, hbe, hbc₁, hbc₂]
        exact ⟨hc0, h2c, hc1, fun i => by
          rw [show b (aI i) = a i from congrFun hba i]
          exact ((uniformInBoxL_iff (hNe0 L hLe) a).mp ha) i⟩
      · simp only [holds_and, holds_singletonAt, PointedLocalField.assign, mixedAssign, Sum.elim_inl,
          hbe, hbc₁, hbc₂]
        refine ⟨?_, ?_, ?_⟩
        · rw [← local_assign_one L (eL L)]; exact (hφe' _).mpr rfl
        · rw [← local_assign_one L (c₁L L)]; exact (hφ₁' _).mpr rfl
        · rw [← local_assign_one L (c₂L L)]; exact (hφ₂' _).mpr rfl
    simpa only [hca] using hN L hLN ψ hψ b hbL
  -- Step 4: `locC R₁ = locC Rg₀` on `InBox EL`.
  have hR₁_eq_Rg₀ :
      ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier,
        ∀ x : Fin n → L.carrier, InBoxL (EL L) x →
          locC hc ϖ hU S hS R₁ L ψ x = locC hc ϖ hU S hS Rg₀ L ψ x := by
    let p := 1 + n
    let EI : Fin p := Fin.castAdd n 0
    let xI : Fin n → Fin p := Fin.natAdd 1
    let β : LRVpt.Formula (Fin p ⊕ Fin 0) :=
      (Formula.iInf fun i : Fin n =>
        PtTerm.le (PtTerm.rv (Term.var (Sum.inl EI))) (PtTerm.rv (Term.var (Sum.inl (xI i))))) ⊓
        singletonAt φE EI
    have hβ : β.IsQF :=
      (isQF_iInf _ fun _ => (BoundedFormula.IsAtomic.rel _ _).isQF).inf (hφE.relabel _)
    obtain ⟨N, hN⟩ := locC_eq_on_qf hc ϖ hU S hS β hβ F₁ R₁ hR₁ Fg₀ Rg₀ hRg₀ xI xI
      (fun b hb => by
        have h := (holds_and _ _ _).mp hb
        have hEb : b EI = E := (hφEM _).mp (by
          rw [vfAssign_one]
          exact (holds_singletonAt _ _ _).mp h.2)
        have hbox : InBox E (b ∘ xI) := hEb ▸ fun i => by
          have hi := (holds_iInf _ _).mp h.1 i
          simp only [holds_le, ptValue_rv, ptValue_var, vfAssign, Sum.elim_inl] at hi
          exact (modelValued_compatible _ _).mp hi
        rw [hF₁, hFg₀]
        change valAt (ifnBc (base_subset_ext0 Sf b)
            (ifnBc (sbox_le subset_rfl hES) (mulIFn _ n (ifnBc (base_subset_ext0 Sf _) g₀)
              (cBox _ E hE0 _)))) _ _ = _
        rw [FourierSection5.Bdd.ifnBc_ifnBc, ifnBc_mulIFn, valAt_mulIFn,
          FourierSection5.Bdd.ifnBc_ifnBc, ifnBc_cBox, valAt_cBox_mem _ _ _ _ _ hbox, mul_one])
    refine ⟨max N (max NE0 N_spec), fun L hL ψ hψ x hx => ?_⟩
    have hLN : N < L.p := (le_max_left _ _).trans_lt hL
    have hLE : NE0 < L.p := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hL
    have hLs : N_spec < L.p := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hL
    let b : Fin p → L.carrier := Fin.append ![EL L] x
    have hbE : b EI = EL L := by simp [b, EI, Fin.append_left]
    have hbx : b ∘ xI = x := funext (Fin.append_right _ x)
    have hbL : L.HoldsAt β b Fin.elim0 := by
      change Holds L.pt β (L.assign b Fin.elim0)
      obtain ⟨_, _, _, _, hφE', _⟩ := hN_spec L hLs
      refine (holds_and _ _ _).mpr ⟨?_, ?_⟩
      · simp only [holds_iInf, holds_le, ptValue_rv, ptValue_var, PointedLocalField.assign,
          mixedAssign, Sum.elim_inl, rvMap_eq, le_inr, _root_.RVCalc.vrv_rv, hbE]
        intro i
        rw [show b (xI i) = x i from congrFun hbx i]
        exact ((uniformInBoxL_iff (hNE0 L hLE) x).mp hx) i
      · simp only [holds_singletonAt, PointedLocalField.assign, mixedAssign, Sum.elim_inl, hbE]
        rw [← local_assign_one L (EL L)]; exact (hφE' _).mpr rfl
    simpa only [hbx] using hN L hLN ψ hψ b hbL
  -- Step 5: `dx(𝔬(0, v_L(r₀L))) * locC Rg₀ = locC R₀hat = fourierDx ψ (locC R₀)`.
  have hsmul_g₀ : toKCC Sf (oPow' Sf n r₀ hr₀ hr₀S) •
      (Submodule.Quotient.mk Fg₀ : IFn Sf n) = Submodule.Quotient.mk F₀hat := by
    rw [hFg₀, hF₀hat]
    dsimp only [g₀]
    rw [smul_smul, ← map_mul, oPow'_mul_cPow, map_one, one_smul]
  obtain ⟨N_opow, hN_opow⟩ := locC_oPow_smul hc ϖ hU S hS r₀ hr₀ hr₀S r₀L hr₀L
    Fg₀ F₀hat Rg₀ R₀hat hRg₀ hR₀hat hsmul_g₀
  obtain ⟨N_four, hN_four⟩ := proposition_3_6_2 hc ϖ hU S hS F₀ F₀hat
    (by rw [hF₀, hF₀hat]) R₀ R₀hat hR₀ hR₀hat
  -- Step 6: `locC R₀` vanishes off `InBox (c₂L L)⁻¹`.
  have hR₀_vanish :
      ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier,
        ∀ y : Fin n → L.carrier, ¬ InBoxL (c₂L L)⁻¹ y → locC hc ϖ hU S hS R₀ L ψ y = 0 := by
    let p := 1 + n
    let e'I : Fin p := Fin.castAdd n 0
    let yI : Fin n → Fin p := Fin.natAdd 1
    let β : LRVpt.Formula (Fin p ⊕ Fin 0) :=
      (∼ (Formula.iInf fun i : Fin n =>
        PtTerm.le (PtTerm.rv (Term.var (Sum.inl e'I))) (PtTerm.rv (Term.var (Sum.inl (yI i)))))) ⊓
        singletonAt φc₂Inv e'I
    have hβ : β.IsQF :=
      (isQF_iInf _ fun _ => (BoundedFormula.IsAtomic.rel _ _).isQF).not.inf (hφc₂Inv.relabel _)
    let Fz : IRep Sf n := 0
    have hRz : (Quotient.mk _ (Bounded.Rep.zero : Bounded.Rep (S.base : Set M) (1 + n)) :
        Sf.Fun (1 + n)) = Fz.1 := rfl
    obtain ⟨N, hN⟩ := locC_eq_on_qf hc ϖ hU S hS β hβ F₀ R₀ hR₀ Fz Bounded.Rep.zero hRz yI yI
      (fun b hb => by
        have h := (holds_and _ _ _).mp hb
        have he'b : b e'I = c₂⁻¹ := (hφc₂InvM _).mp (by
          rw [vfAssign_one]
          exact (holds_singletonAt _ _ _).mp h.2)
        have hout : ¬ InBox c₂⁻¹ (b ∘ yI) := fun hin =>
          (holds_not _ _).mp h.1 ((holds_iInf _ _).mpr fun i => by
            simp only [holds_le, ptValue_rv, ptValue_var, vfAssign, Sum.elim_inl]
            exact (modelValued_compatible _ _).mpr (he'b.symm ▸ hin i))
        have hz0 : valueKCC f₀ (b ∘ yI) = 0 := by
          dsimp only [f₀]
          rw [valueKCC_ifnBc, D.vanish r₀ c₂⁻¹ hr₀ hc₂Inv (b ∘ yI) hout, map_zero]
        rw [hF₀, valAt_ifnBc_of_zero _ hz0]
        change (0 : KCC _) = valAt (ifnBc _ (0 : IFn Sf n)) _ _
        exact (valAt_ifnBc_of_zero _ (valueKCC_zero' _) _).symm)
    refine ⟨max N (max Nc₂0 N_spec), fun L hL ψ hψ y hy => ?_⟩
    have hLN : N < L.p := (le_max_left _ _).trans_lt hL
    have hLc₂ : Nc₂0 < L.p := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hL
    have hLs : N_spec < L.p := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hL
    let b : Fin p → L.carrier := Fin.append ![(c₂L L)⁻¹] y
    have hbe' : b e'I = (c₂L L)⁻¹ := by simp [b, e'I, Fin.append_left]
    have hby : b ∘ yI = y := funext (Fin.append_right _ y)
    have hbL : L.HoldsAt β b Fin.elim0 := by
      change Holds L.pt β (L.assign b Fin.elim0)
      obtain ⟨_, _, _, _, _, hφc₂'⟩ := hN_spec L hLs
      refine (holds_and _ _ _).mpr ⟨?_, ?_⟩
      · refine (holds_not _ _).mpr fun hin => hy ?_
        refine (uniformInBoxL_iff (inv_ne_zero (hNc₂0 L hLc₂)) y).mpr fun i => ?_
        have hi := (holds_iInf _ _).mp hin i
        simp only [holds_le, ptValue_rv, ptValue_var, PointedLocalField.assign, mixedAssign,
          Sum.elim_inl, rvMap_eq, le_inr, _root_.RVCalc.vrv_rv, hbe'] at hi
        rwa [show b (yI i) = y i from congrFun hby i] at hi
      · simp only [holds_singletonAt, PointedLocalField.assign, mixedAssign, Sum.elim_inl, hbe']
        rw [← local_assign_one L (c₂L L)⁻¹]; exact (hφc₂' _).mpr rfl
    have heq0 := hN L hLN ψ hψ b hbL
    rw [hby] at heq0
    rw [heq0]
    unfold locC repLocal Bounded.Rep.zero
    simp
  -- Step 7: `locC R₀ y = locC R (r₀L, y)` on `InBox (c₂L L)⁻¹`.
  have hR₀_eq_R :
      ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier,
        ∀ y : Fin n → L.carrier, InBoxL (c₂L L)⁻¹ y →
          locC hc ϖ hU S hS R₀ L ψ y = locC hc ϖ hU S hS R L ψ (Fin.append ![r₀L L] y) := by
    let p := 2 + n
    let rI : Fin p := Fin.castAdd n 0
    let e'I : Fin p := Fin.castAdd n 1
    let yI : Fin n → Fin p := Fin.natAdd 2
    let ryI : Fin (1 + n) → Fin p := charSelect rI yI
    let β : LRVpt.Formula (Fin p ⊕ Fin 0) :=
      (Formula.iInf fun i : Fin n =>
        PtTerm.le (PtTerm.rv (Term.var (Sum.inl e'I))) (PtTerm.rv (Term.var (Sum.inl (yI i))))) ⊓
        (singletonAt φr₀ rI ⊓ singletonAt φc₂Inv e'I)
    have hβ : β.IsQF :=
      (isQF_iInf _ fun _ => (BoundedFormula.IsAtomic.rel _ _).isQF).inf
        ((hφr₀.relabel _).inf (hφc₂Inv.relabel _))
    obtain ⟨N, hN⟩ := locC_eq_on_qf hc ϖ hU S hS β hβ F₀ R₀ hR₀ F R hR yI ryI
      (fun b hb => by
        have h := (holds_and _ _ _).mp hb
        have hends := (holds_and _ _ _).mp h.2
        have hrb : b rI = r₀ := (hφr₀M _).mp (by
          rw [vfAssign_one]
          exact (holds_singletonAt _ _ _).mp hends.1)
        have he'b : b e'I = c₂⁻¹ := (hφc₂InvM _).mp (by
          rw [vfAssign_one]
          exact (holds_singletonAt _ _ _).mp hends.2)
        have hbox : InBox c₂⁻¹ (b ∘ yI) := he'b ▸ fun i => by
          have hi := (holds_iInf _ _).mp h.1 i
          simp only [holds_le, ptValue_rv, ptValue_var, vfAssign, Sum.elim_inl] at hi
          exact (modelValued_compatible _ _).mp hi
        have hST := base_subset_ext0 Sf b
        have hry : b ∘ ryI = Fin.append (fun _ : Fin 1 => r₀) (b ∘ yI) := by
          rw [comp_charSelect, hrb]; congr 1; funext i; fin_cases i; rfl
        have hRval : valAt (ifnBc hST (Submodule.Quotient.mk F)) (b ∘ ryI)
            (fun i => coord_mem_ext0 (S := Sf) b (ryI i)) =
            valAt (ifnBc (sce_le hST (hST hr₀S) (hST hc₂InvS)) (D.fam r₀ c₂⁻¹ hr₀ hc₂Inv))
              (b ∘ yI) (fun i => coord_mem_ext0 _ (yI i)) := by
          simpa only [hry] using hF _ hST r₀ hr₀ (hST hr₀S) (b ∘ yI)
            (fun i => coord_mem_ext0 _ (yI i)) le_rfl hr₀_le_c₂Inv hbox
        rw [hRval, hF₀]
        dsimp only [f₀]
        rw [FourierSection5.Bdd.ifnBc_ifnBc])
    refine ⟨max N (max Nc₂0 N_spec), fun L hL ψ hψ y hy => ?_⟩
    have hLN : N < L.p := (le_max_left _ _).trans_lt hL
    have hLc₂ : Nc₂0 < L.p := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hL
    have hLs : N_spec < L.p := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hL
    let b : Fin p → L.carrier := Fin.append ![r₀L L, (c₂L L)⁻¹] y
    have hbr : b rI = r₀L L := by simp [b, rI, Fin.append_left]
    have hbe' : b e'I = (c₂L L)⁻¹ := by simp [b, e'I, Fin.append_left]
    have hby : b ∘ yI = y := funext (Fin.append_right _ y)
    have hry : b ∘ ryI = Fin.append ![r₀L L] y := by rw [comp_charSelect, hbr, hby]
    have hbL : L.HoldsAt β b Fin.elim0 := by
      change Holds L.pt β (L.assign b Fin.elim0)
      obtain ⟨_, _, _, hφr₀', _, hφc₂'⟩ := hN_spec L hLs
      refine (holds_and _ _ _).mpr ⟨?_, (holds_and _ _ _).mpr ⟨?_, ?_⟩⟩
      · simp only [holds_iInf, holds_le, ptValue_rv, ptValue_var, PointedLocalField.assign,
          mixedAssign, Sum.elim_inl, rvMap_eq, le_inr, _root_.RVCalc.vrv_rv, hbe']
        intro i
        rw [show b (yI i) = y i from congrFun hby i]
        exact ((uniformInBoxL_iff (inv_ne_zero (hNc₂0 L hLc₂)) y).mp hy) i
      · simp only [holds_singletonAt, PointedLocalField.assign, mixedAssign, Sum.elim_inl, hbr]
        rw [← local_assign_one L (r₀L L)]; exact (hφr₀' _).mpr rfl
      · simp only [holds_singletonAt, PointedLocalField.assign, mixedAssign, Sum.elim_inl, hbe']
        rw [← local_assign_one L (c₂L L)⁻¹]; exact (hφc₂' _).mpr rfl
    simpa only [hby, hry] using hN L hLN ψ hψ b hbL
  -- Step 8: Constancy of `locC R (r₀L, ·)` on cubes of radius `v_L(r₀L)` inside `InBox (c₂L L)⁻¹`.
  obtain ⟨N_inv, hN_inv⟩ := dist_bounded_range_invariance hc ϖ hU S hS D c₂⁻¹ c₂⁻¹ r₀
    hc₂Inv hc₂InvS (fun L => (c₂L L)⁻¹) (fun L => (c₂L L)⁻¹) r₀L hc₂InvL hc₂InvL hr₀L F hF R hR
  -- Combine all bounds.
  obtain ⟨N_eqE, hN_eqE⟩ := hRhat_eq_RhatE
  obtain ⟨N_R1, hN_R1⟩ := hR₁_eq_Rg₀
  obtain ⟨N_van, hN_van⟩ := hR₀_vanish
  obtain ⟨N_R0, hN_R0⟩ := hR₀_eq_R
  let bounds : Fin 16 → ℕ :=
    ![Ne0, Nc₁0, Nc₂0, Nr₀0, NE0, Nr₀c₁, Nr₀e, NeE, Nc₁E,
      N_int, N_eqE, N_R1, N_opow, N_four, N_van, max N_R0 N_inv]
  refine ⟨Finset.univ.sup bounds, fun L hL => ?_⟩
  have hlarge (i : Fin 16) : bounds i < L.p :=
    (Finset.le_sup (f := bounds) (Finset.mem_univ i)).trans_lt hL
  have heL0 : eL L ≠ 0 := hNe0 L (hlarge 0)
  have hc₁L0 : c₁L L ≠ 0 := hNc₁0 L (hlarge 1)
  have hc₂L0 : c₂L L ≠ 0 := hNc₂0 L (hlarge 2)
  have hr₀L0 : r₀L L ≠ 0 := hNr₀0 L (hlarge 3)
  have hEL0 : EL L ≠ 0 := hNE0 L (hlarge 4)
  have hLR0 : N_R0 < L.p := (le_max_left _ _).trans_lt (hlarge 15)
  have hLinv : N_inv < L.p := (le_max_right _ _).trans_lt (hlarge 15)
  refine ⟨heL0, hc₁L0, hc₂L0, hr₀L0, fun ψ hψ c a hc0 h2c hc1 ha s hsub hdis hcov => ?_⟩
  have haE : InBoxL (EL L) a :=
    (uniformInBoxL_iff hEL0 a).mpr fun i =>
      (((uniformInBoxL_iff heL0 a).mp ha) i).trans (hNeE L (hlarge 7))
  have hcE : vL L.carrier c ≤ vL L.carrier (EL L) := hc1.trans (hNc₁E L (hlarge 8))
  have hpos : ((dxMeasure L.carrier n (cube L.carrier 0 (ordZ L.carrier (r₀L L)))).toReal : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (dxMeasure_cube_toReal_pos L.carrier 0 _).ne'
  have hr₀c₁L : vL L.carrier (r₀L L) ≤ vL L.carrier (c₁L L)⁻¹ := hNr₀c₁ L (hlarge 5)
  have hr₀eL : vL L.carrier (r₀L L) ≤ vL L.carrier (eL L)⁻¹ := hNr₀e L (hlarge 6)
  have hr₀c₂InvL : vL L.carrier (r₀L L) ≤ vL L.carrier (c₂L L)⁻¹ := by
    refine hr₀c₁L.trans ?_
    rw [map_inv₀, map_inv₀]
    exact inv_anti₀ (zero_lt_iff.mpr ((vL L.carrier).ne_zero_iff.mpr hc₂L0)) (h2c.trans hc1)
  have hR₀_const : ∀ b y, InBoxL (c₂L L)⁻¹ b → InBoxL (c₂L L)⁻¹ y →
      y ∈ cube L.carrier b (ordZ L.carrier (r₀L L)) →
      locC hc ϖ hU S hS R₀ L ψ y = locC hc ϖ hU S hS R₀ L ψ b := by
    intro b y hb hy hyb
    rw [hN_R0 L hLR0 ψ hψ y hy, hN_R0 L hLR0 ψ hψ b hb]
    exact (hN_inv L hLinv ψ hψ (r₀L L) (r₀L L) b y (inv_ne_zero hc₂L0) hr₀L0 hr₀L0
      le_rfl hr₀c₂InvL rfl hb hy hyb).symm
  have hbox_eq : cube L.carrier (0 : Fin n → L.carrier) (ordZ L.carrier (c₂L L)⁻¹ - 1) =
      {y : Fin n → L.carrier | ∀ i, vL L.carrier (y i) ≤ vL L.carrier (c₂L L)⁻¹} :=
    cube_zero_sub_one_eq_box L.carrier (inv_ne_zero hc₂L0)
  have hchain :
      ((dxMeasure L.carrier n (cube L.carrier 0 (ordZ L.carrier (r₀L L)))).toReal : ℂ) *
        locC hc ϖ hU S hS Rhat L ψ (Fin.append ![c] a) =
      ((dxMeasure L.carrier n (cube L.carrier 0 (ordZ L.carrier (r₀L L)))).toReal : ℂ) *
        ∑ b ∈ s, fourierDx L.carrier ψ ((cube L.carrier a (ordZ L.carrier c)).indicator 1) b *
          locC hc ϖ hU S hS R L ψ (Fin.append ![r₀L L] b) := by
    rw [hN_eqE L (hlarge 10) ψ hψ c hc0 h2c hc1 a ha,
      hN_int L (hlarge 9) ψ hψ c hc0 h2c hc1 a haE,
      ← integral_const_mul]
    have hcongr : ∫ x in cube L.carrier a (ordZ L.carrier c),
        ((dxMeasure L.carrier n (cube L.carrier 0 (ordZ L.carrier (r₀L L)))).toReal : ℂ) *
          locC hc ϖ hU S hS R₁ L ψ x ∂(dxMeasure L.carrier n) =
        ∫ x in cube L.carrier a (ordZ L.carrier c),
          fourierDx L.carrier ψ (locC hc ϖ hU S hS R₀ L ψ) x ∂(dxMeasure L.carrier n) := by
      refine setIntegral_congr_fun (measurableSet_cube L.carrier a _) fun x hx => ?_
      have hxE : InBoxL (EL L) x :=
        (uniformInBoxL_iff hEL0 x).mpr
          (vL_le_of_mem_cube L.carrier hc0 ((uniformInBoxL_iff hEL0 a).mp haE) hcE hx)
      rw [hN_R1 L (hlarge 11) ψ hψ x hxE, (hN_opow L (hlarge 12)).2 ψ hψ x,
        hN_four L (hlarge 13) ψ hψ x]
    rw [hcongr, integral_cube_fourierDx_of_dual_range L ψ hψ heL0 hc₂L0 hr₀L0 hc0
      h2c hc1 hr₀c₁L hr₀eL ha (locC hc ϖ hU S hS R₀ L ψ)
      (hN_van L (hlarge 14) ψ hψ) hR₀_const s hsub hdis hcov]
    congr 1
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbBox : InBoxL (c₂L L)⁻¹ b := by
      have hm := hsub b hb
      rw [hbox_eq] at hm
      exact (uniformInBoxL_iff (inv_ne_zero hc₂L0) b).mpr hm
    rw [hN_R0 L hLR0 ψ hψ b hbBox]
  exact mul_left_cancel₀ hpos hchain

set_option maxHeartbeats 800000 in
include hU hS in
/-- **Proposition 3.7 (3) and the paragraph after it (Fourier transform on a bounded range).**

"For an almost integrable function or a distribution that is not uniform, the argument applies to the
restriction to each bounded range of boxes and radii, but the bound `N` may depend on the range."

For a distribution `D` over `𝕊_ϖ` and a bounded range `(e, c₁, c₂)` (the box `|x| ≤ |e|` and radii
between `v(c₁)` and `v(c₂)`, with `e, c₁, c₂ ∈ VF(𝕊_ϖ) \ {0}`), let `r₀ := fr c₁ e` (so
`|r₀| = min(|c₁|⁻¹, |e|⁻¹)`). There exist:
(i) specializations `eL, c₁L, c₂L, r₀L` of `e, c₁, c₂, r₀`;
(ii) representatives `(Fhat, Rhat)` of `fourierDist D` on `(e, c₁, c₂)` and `(F, R)` of `D` on the
dual range `(c₂⁻¹, c₂⁻¹, r₀)`;
(iii) a bound `N : ℕ` (depending on the range)

such that for `p_L > N` and every `ψ ∈ Ψ_L`, there exist cube-additive functions `DhatL` on the
range `(eL, c₁L, c₂L)` (agreeing with `locC Rhat`) and `DL` on the dual range
`((c₂L)⁻¹, (c₂L)⁻¹, r₀L)` (agreeing with `locC R`), and for every cube `𝔬(a, v_L(c))` of the range:
1. `𝓕_ψ(𝟙_{𝔬(a, v_L(c))})` lies in `schwartzOnRange L (c₂L L)⁻¹ (r₀L L)`;
2. for the unique linear extension `T : schwartzOnRange L (c₂L L)⁻¹ (r₀L L) →ₗ[ℂ] ℂ` of `DL` on the
   dual range (`extend_cube_additive_on_range`),

   ```
   𝔇̂_{L,ψ}(𝔬(a, v_L(c))) = T(𝓕_ψ(𝟙_{𝔬(a, v_L(c))}));
   ```

3. equivalently, `𝓕_ψ(𝟙_{𝔬(a, v_L(c))})` is a finite linear combination of cube indicators of the
   dual range, and for every such representation

   ```
   𝓕_ψ(𝟙_{𝔬(a, v_L(c))}) = ∑_{p ∈ S} α(p) · 𝟙_{𝔬(p.1, p.2)},
   ```

   we have

   ```
   𝔇̂_{L,ψ}(𝔬(a, v_L(c))) = ∑_{p ∈ S} α(p) · 𝔇_{L,ψ}(𝔬(p.1, p.2)).
   ```
-/
theorem fourierDist_bounded_range_spec {n : ℕ} (D : Dist (fourierSetting hc S) n)
    (e c₁ c₂ : VF M) (he : e ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (heS : e.val ∈ (S.base : Set M)) (hc₁S : c₁.val ∈ (S.base : Set M)) (hc₂S : c₂.val ∈ (S.base : Set M)) :
    let r₀ := fr c₁ e
    let e' := c₂⁻¹
    ∃ (eL c₁L c₂L r₀L : ∀ L : PointedLocalField, L.carrier),
      IsSpecOf ϖ e eL ∧ IsSpecOf ϖ c₁ c₁L ∧ IsSpecOf ϖ c₂ c₂L ∧ IsSpecOf ϖ r₀ r₀L ∧
      ∃ (Fhat : IRep (fourierSetting hc S) (1 + n))
        (Rhat : Bounded.Rep (S.base : Set M) (1 + (1 + n)))
        (F : IRep (fourierSetting hc S) (1 + n))
        (R : Bounded.Rep (S.base : Set M) (1 + (1 + n))),
        (∀ (T : Setting M) (hST : ((fourierSetting hc S).C.base : Set M) ⊆ T.C.base)
          (c : VF M) (hc0 : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M))
          (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)),
          Valued.v c₂ ≤ Valued.v c → Valued.v c ≤ Valued.v c₁ → InBox e x →
            valAt (ifnBc hST (Submodule.Quotient.mk Fhat)) (Fin.append (fun _ : Fin 1 => c) x)
              (append_mem_base (fun _ => hcT) hx) =
            valAt (ifnBc (sce_le hST hcT (hST heS)) ((fourierDist D).fam c e hc0 he)) x hx) ∧
        Quotient.mk _ Rhat = Fhat.1 ∧
        (∀ (T : Setting M) (hST : ((fourierSetting hc S).C.base : Set M) ⊆ T.C.base)
          (r : VF M) (hr0 : r ≠ 0) (hrT : r.val ∈ (T.C.base : Set M))
          (y : Fin n → VF M) (hy : ∀ i, (y i).val ∈ (T.C.base : Set M)),
          Valued.v r₀ ≤ Valued.v r → Valued.v r ≤ Valued.v e' → InBox e' y →
            valAt (ifnBc hST (Submodule.Quotient.mk F)) (Fin.append (fun _ : Fin 1 => r) y)
              (append_mem_base (fun _ => hrT) hy) =
            valAt (ifnBc (sce_le hST hrT (hST (base_inv (S := fourierSetting hc S) hc₂S)))
              (D.fam r e' hr0 (inv_ne_zero hc₂))) y hy) ∧
        Quotient.mk _ R = F.1 ∧
        ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p →
          eL L ≠ 0 ∧ c₁L L ≠ 0 ∧ c₂L L ≠ 0 ∧ r₀L L ≠ 0 ∧
          ∀ (ψ : AddChar L.carrier ℂ) (hψ : ψ ∈ Psi L.carrier),
            ∃ (DhatL DL : (Fin n → L.carrier) → ℤ → ℂ),
              CubeAdditiveOnRange L (eL L) (c₁L L) (c₂L L) DhatL ∧
              (∀ (c : L.carrier), c ≠ 0 → vL L.carrier (c₂L L) ≤ vL L.carrier c →
                vL L.carrier c ≤ vL L.carrier (c₁L L) → ∀ a, InBoxL (eL L) a →
                  DhatL a (ordZ L.carrier c) = locC hc ϖ hU S hS Rhat L ψ (Fin.append ![c] a)) ∧
              CubeAdditiveOnRange L (c₂L L)⁻¹ (c₂L L)⁻¹ (r₀L L) DL ∧
              (∀ (r : L.carrier), r ≠ 0 → vL L.carrier (r₀L L) ≤ vL L.carrier r →
                vL L.carrier r ≤ vL L.carrier (c₂L L)⁻¹ → ∀ y, InBoxL (c₂L L)⁻¹ y →
                  DL y (ordZ L.carrier r) = locC hc ϖ hU S hS R L ψ (Fin.append ![r] y)) ∧
              ∀ (c : L.carrier) (a : Fin n → L.carrier), c ≠ 0 →
                vL L.carrier (c₂L L) ≤ vL L.carrier c → vL L.carrier c ≤ vL L.carrier (c₁L L) →
                InBoxL (eL L) a →
                (∃ hmem : (⟨fourierDx L.carrier ψ ((cube L.carrier a (ordZ L.carrier c)).indicator 1),
                    fourierDx_mem L.carrier ψ hψ ⟨_, cubeIndicator_mem L.carrier a _⟩⟩ :
                      schwartzBruhat L.carrier n) ∈ schwartzOnRange L (c₂L L)⁻¹ (r₀L L),
                  ∀ T : schwartzOnRange L (c₂L L)⁻¹ (r₀L L) →ₗ[ℂ] ℂ,
                    (∀ b γ, InBoxL (c₂L L)⁻¹ b → ordZ L.carrier (c₂L L)⁻¹ ≤ γ →
                      γ ≤ ordZ L.carrier (r₀L L) → ∀ hm,
                      T ⟨⟨(cube L.carrier b γ).indicator 1, cubeIndicator_mem L.carrier b γ⟩, hm⟩ = DL b γ) →
                    DhatL a (ordZ L.carrier c) =
                      T ⟨⟨fourierDx L.carrier ψ ((cube L.carrier a (ordZ L.carrier c)).indicator 1),
                        fourierDx_mem L.carrier ψ hψ ⟨_, cubeIndicator_mem L.carrier a _⟩⟩, hmem⟩) ∧
                (∃ (S : Finset ((Fin n → L.carrier) × ℤ)) (α : ((Fin n → L.carrier) × ℤ) → ℂ),
                  (∀ p ∈ S, InBoxL (c₂L L)⁻¹ p.1 ∧
                    ordZ L.carrier (c₂L L)⁻¹ ≤ p.2 ∧ p.2 ≤ ordZ L.carrier (r₀L L)) ∧
                  (∀ y, fourierDx L.carrier ψ ((cube L.carrier a (ordZ L.carrier c)).indicator 1) y =
                    ∑ p ∈ S, α p * (cube L.carrier p.1 p.2).indicator 1 y)) ∧
                (∀ (S : Finset ((Fin n → L.carrier) × ℤ)) (α : ((Fin n → L.carrier) × ℤ) → ℂ),
                  (∀ p ∈ S, InBoxL (c₂L L)⁻¹ p.1 ∧
                    ordZ L.carrier (c₂L L)⁻¹ ≤ p.2 ∧ p.2 ≤ ordZ L.carrier (r₀L L)) →
                  (∀ y, fourierDx L.carrier ψ ((cube L.carrier a (ordZ L.carrier c)).indicator 1) y =
                    ∑ p ∈ S, α p * (cube L.carrier p.1 p.2).indicator 1 y) →
                  DhatL a (ordZ L.carrier c) = ∑ p ∈ S, α p * DL p.1 p.2) := by
  let r₀ := fr c₁ e
  have hr₀ : r₀ ≠ 0 := fr_ne_zero hc₁ he
  have hr₀S : r₀.val ∈ (S.base : Set M) := fr_mem (T := fourierSetting hc S) hc₁S heS
  have hc₂Inv : c₂⁻¹ ≠ 0 := inv_ne_zero hc₂
  have hc₂InvS : (c₂⁻¹).val ∈ (S.base : Set M) := base_inv (S := fourierSetting hc S) hc₂S
  obtain ⟨eL, c₁L, c₂L, heSpec, hc₁Spec, hc₂Spec, Fhat, Rhat, hFhat, hRhat, N₁, hN₁⟩ :=
    dist_bounded_range_spec hc ϖ hU S hS (fourierDist D) e c₁ c₂ he hc₁ hc₂ heS hc₁S hc₂S
  obtain ⟨e'L, c'₁L, r₀L, he'Spec, hc'₁Spec, hr₀Spec, F, R, hF, hR, N₂, hN₂⟩ :=
    dist_bounded_range_spec hc ϖ hU S hS D c₂⁻¹ c₂⁻¹ r₀ hc₂Inv hc₂Inv hr₀ hc₂InvS hc₂InvS hr₀S
  have hc₂InvSpec : IsSpecOf ϖ c₂⁻¹ (fun L => (c₂L L)⁻¹) := isSpecOf_inv hc ϖ hU S hS hc₂ hc₂S hc₂Spec
  have hc₁InvSpec : IsSpecOf ϖ c₁⁻¹ (fun L => (c₁L L)⁻¹) := isSpecOf_inv hc ϖ hU S hS hc₁ hc₁S hc₁Spec
  have heInvSpec : IsSpecOf ϖ e⁻¹ (fun L => (eL L)⁻¹) := isSpecOf_inv hc ϖ hU S hS he heS heSpec
  obtain ⟨Ne', hNe'⟩ := isSpecOf_eq_eventually ϖ hU he'Spec hc₂InvSpec
  obtain ⟨Nc'₁, hNc'₁⟩ := isSpecOf_eq_eventually ϖ hU hc'₁Spec hc₂InvSpec
  obtain ⟨Nr₀c₁, hNr₀c₁⟩ := localVal_le_of_IsSpecOf hU hr₀Spec hc₁InvSpec (fr_le_c c₁ e)
  obtain ⟨Nr₀e, hNr₀e⟩ := localVal_le_of_IsSpecOf hU hr₀Spec heInvSpec (fr_le_e c₁ e)
  obtain ⟨N₃, hN₃⟩ := fourierDist_bounded_range_fourier hc ϖ hU S hS D e c₁ c₂ he hc₁ hc₂
    heS hc₁S hc₂S Fhat Rhat hRhat hFhat F R hR hF eL c₁L c₂L r₀L heSpec hc₁Spec hc₂Spec hr₀Spec
  refine ⟨eL, c₁L, c₂L, r₀L, heSpec, hc₁Spec, hc₂Spec, hr₀Spec,
    Fhat, Rhat, F, R, hFhat, hRhat, hF, hR, ?_⟩
  let bounds : Fin 7 → ℕ := ![N₁, N₂, N₃, Ne', Nc'₁, Nr₀c₁, Nr₀e]
  refine ⟨Finset.univ.sup bounds, fun L hL => ?_⟩
  have hlarge (i : Fin 7) : bounds i < L.p :=
    (Finset.le_sup (f := bounds) (Finset.mem_univ i)).trans_lt hL
  obtain ⟨heL0, hc₁L0, hc₂L0, hDhat⟩ := hN₁ L (hlarge 0)
  obtain ⟨he'L0, hc'₁L0, hr₀L0, hD⟩ := hN₂ L (hlarge 1)
  obtain ⟨_, _, _, _, hFour⟩ := hN₃ L (hlarge 2)
  have he'eq : e'L L = (c₂L L)⁻¹ := hNe' L (hlarge 3)
  have hc'₁eq : c'₁L L = (c₂L L)⁻¹ := hNc'₁ L (hlarge 4)
  have hr₀c₁L : vL L.carrier (r₀L L) ≤ vL L.carrier (c₁L L)⁻¹ := hNr₀c₁ L (hlarge 5)
  have hr₀eL : vL L.carrier (r₀L L) ≤ vL L.carrier (eL L)⁻¹ := hNr₀e L (hlarge 6)
  refine ⟨heL0, hc₁L0, hc₂L0, hr₀L0, fun ψ hψ => ?_⟩
  obtain ⟨DhatL, hDhatAdd, hDhatAgree⟩ := hDhat ψ hψ
  obtain ⟨DL, hDLAdd, hDLAgree⟩ := hD ψ hψ
  rw [he'eq, hc'₁eq] at hDLAdd hDLAgree
  refine ⟨DhatL, DL, hDhatAdd, hDhatAgree, hDLAdd, hDLAgree, fun c a hc0 h2c hc1 ha => ?_⟩
  have hc₂Inv0 : (c₂L L)⁻¹ ≠ 0 := inv_ne_zero hc₂L0
  have hr₀c₂InvL : vL L.carrier (r₀L L) ≤ vL L.carrier (c₂L L)⁻¹ := by
    refine hr₀c₁L.trans ?_
    rw [map_inv₀, map_inv₀]
    exact inv_anti₀ (zero_lt_iff.mpr ((vL L.carrier).ne_zero_iff.mpr hc₂L0)) (h2c.trans hc1)
  have hmem : (⟨fourierDx L.carrier ψ ((cube L.carrier a (ordZ L.carrier c)).indicator 1),
      fourierDx_mem L.carrier ψ hψ ⟨_, cubeIndicator_mem L.carrier a _⟩⟩ :
        schwartzBruhat L.carrier n) ∈ schwartzOnRange L (c₂L L)⁻¹ (r₀L L) :=
    fourierDx_cubeIndicator_mem_schwartzOnRange L ψ hψ heL0 hc₁L0 hc₂L0 hr₀L0 hc0
      h2c hc1 hr₀c₁L hr₀eL ha
  have hord : ordZ L.carrier (c₂L L)⁻¹ - 1 ≤ ordZ L.carrier (r₀L L) := by
    have hle : ordZ L.carrier (c₂L L)⁻¹ ≤ ordZ L.carrier (r₀L L) :=
      (vL_le_iff hr₀L0 hc₂Inv0).mp hr₀c₂InvL
    omega
  obtain ⟨s, hsub, hdis, hcov⟩ := exists_cube_partition L.carrier (0 : Fin n → L.carrier) hord
  have hbox_eq : cube L.carrier (0 : Fin n → L.carrier) (ordZ L.carrier (c₂L L)⁻¹ - 1) =
      {y : Fin n → L.carrier | ∀ i, vL L.carrier (y i) ≤ vL L.carrier (c₂L L)⁻¹} :=
    cube_zero_sub_one_eq_box L.carrier hc₂Inv0
  have hsubBox : ∀ b ∈ s, InBoxL (c₂L L)⁻¹ b := fun b hb => by
    have hm := hsub b hb
    rw [hbox_eq] at hm
    exact (uniformInBoxL_iff hc₂Inv0 b).mpr hm
  have hDhat_sum : DhatL a (ordZ L.carrier c) =
      ∑ b ∈ s, fourierDx L.carrier ψ ((cube L.carrier a (ordZ L.carrier c)).indicator 1) b *
        DL b (ordZ L.carrier (r₀L L)) := by
    rw [hDhatAgree c hc0 h2c hc1 a ha, hFour ψ hψ c a hc0 h2c hc1 ha s hsub hdis hcov]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [hDLAgree (r₀L L) hr₀L0 le_rfl hr₀c₂InvL b (hsubBox b hb)]
  have hTeval (T : schwartzOnRange L (c₂L L)⁻¹ (r₀L L) →ₗ[ℂ] ℂ)
      (hT : ∀ b γ (hb : InBoxL (c₂L L)⁻¹ b) (h₁ : ordZ L.carrier (c₂L L)⁻¹ ≤ γ)
        (h₂ : γ ≤ ordZ L.carrier (r₀L L)) (hm),
        T ⟨⟨(cube L.carrier b γ).indicator 1, cubeIndicator_mem L.carrier b γ⟩, hm⟩ = DL b γ) :
      DhatL a (ordZ L.carrier c) =
        T ⟨⟨fourierDx L.carrier ψ ((cube L.carrier a (ordZ L.carrier c)).indicator 1),
          fourierDx_mem L.carrier ψ hψ ⟨_, cubeIndicator_mem L.carrier a _⟩⟩, hmem⟩ := by
    rw [hDhat_sum]
    exact (evalOnRange_eq_partition_sum L hc₂Inv0 hc₂Inv0 hr₀L0 hr₀c₂InvL le_rfl DL T hT
      s hsub hdis hcov ⟨_, hmem⟩).symm
  refine ⟨⟨hmem, hTeval⟩, ?_, ?_⟩
  · let S : Finset ((Fin n → L.carrier) × ℤ) := s.image (fun b => (b, ordZ L.carrier (r₀L L)))
    let α : ((Fin n → L.carrier) × ℤ) → ℂ := fun p =>
      fourierDx L.carrier ψ ((cube L.carrier a (ordZ L.carrier c)).indicator 1) p.1
    refine ⟨S, α, ?_, ?_⟩
    · intro p hp
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hp
      exact ⟨hsubBox b hb, (vL_le_iff hr₀L0 hc₂Inv0).mp hr₀c₂InvL, le_rfl⟩
    · intro y
      rw [Finset.sum_image (fun b₁ _ b₂ _ heq => congrArg Prod.fst heq)]
      exact schwartzOnRange_eq_sum_partition L hc₂Inv0 hr₀L0 hr₀c₂InvL s hsub hdis hcov ⟨_, hmem⟩ y
  · intro S α hS hdecomp
    obtain ⟨T, hT, _⟩ := extend_cube_additive_on_range L hc₂Inv0 hc₂Inv0 hr₀L0 hr₀c₂InvL le_rfl DL hDLAdd
    have hT' : ∀ b γ (hb : InBoxL (c₂L L)⁻¹ b) (h₁ : ordZ L.carrier (c₂L L)⁻¹ ≤ γ)
        (h₂ : γ ≤ ordZ L.carrier (r₀L L)) (hm),
        T ⟨⟨(cube L.carrier b γ).indicator 1, cubeIndicator_mem L.carrier b γ⟩, hm⟩ = DL b γ :=
      fun b γ hb h₁ h₂ _ => hT b γ hb h₁ h₂
    rw [hTeval T hT']
    exact evalOnRange_eq_sum_cubes L hc₂Inv0 hc₂Inv0 le_rfl DL T hT' ⟨_, hmem⟩ S α hS hdecomp

include hU hS in
/-- **Proposition 3.7 (3) and the paragraph after it (linear-functional form on one bounded range).**

When the range `(e, c₁, c₂)` satisfies:
(i) `|c₂| ≤ |c₁|`;
(ii) `|c₁| ≤ |e|` (so the cubes of the range lie inside the box `|x| ≤ |e|`, matching
`almostInt_bounded_range_dist`),

both the specialization `DhatL` of `fourierDist D` on `(e, c₁, c₂)` and the specialization `DL` of
`D` on the dual range `(c₂⁻¹, c₂⁻¹, fr c₁ e)` extend uniquely to linear functionals `T_Dhat` on
`schwartzOnRange L eL c₂L` and `T_D` on `schwartzOnRange L (c₂L)⁻¹ r₀L`, `𝓕_ψ` maps the former
subspace into the latter, and

```
T_{𝔇̂}(φ) = T_𝔇(𝓕_ψ φ)
```

for every `φ ∈ schwartzOnRange L eL c₂L`, for `p_L` larger than a bound `N` depending on the range.
-/
theorem fourierDist_bounded_range_linear {n : ℕ} (D : Dist (fourierSetting hc S) n)
    (e c₁ c₂ : VF M) (he : e ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (heS : e.val ∈ (S.base : Set M)) (hc₁S : c₁.val ∈ (S.base : Set M)) (hc₂S : c₂.val ∈ (S.base : Set M))
    (h₂₁ : Valued.v c₂ ≤ Valued.v c₁) (h₁e : Valued.v c₁ ≤ Valued.v e) :
    let r₀ := fr c₁ e
    ∃ (eL c₁L c₂L r₀L : ∀ L : PointedLocalField, L.carrier),
      IsSpecOf ϖ e eL ∧ IsSpecOf ϖ c₁ c₁L ∧ IsSpecOf ϖ c₂ c₂L ∧ IsSpecOf ϖ r₀ r₀L ∧
      ∃ (Fhat : IRep (fourierSetting hc S) (1 + n))
        (Rhat : Bounded.Rep (S.base : Set M) (1 + (1 + n)))
        (F : IRep (fourierSetting hc S) (1 + n))
        (R : Bounded.Rep (S.base : Set M) (1 + (1 + n))),
        (∀ (T : Setting M) (hST : ((fourierSetting hc S).C.base : Set M) ⊆ T.C.base)
          (c : VF M) (hc0 : c ≠ 0) (hcT : c.val ∈ (T.C.base : Set M))
          (x : Fin n → VF M) (hx : ∀ i, (x i).val ∈ (T.C.base : Set M)),
          Valued.v c₂ ≤ Valued.v c → Valued.v c ≤ Valued.v c₁ → InBox e x →
            valAt (ifnBc hST (Submodule.Quotient.mk Fhat)) (Fin.append (fun _ : Fin 1 => c) x)
              (append_mem_base (fun _ => hcT) hx) =
            valAt (ifnBc (sce_le hST hcT (hST heS)) ((fourierDist D).fam c e hc0 he)) x hx) ∧
        Quotient.mk _ Rhat = Fhat.1 ∧
        (∀ (T : Setting M) (hST : ((fourierSetting hc S).C.base : Set M) ⊆ T.C.base)
          (r : VF M) (hr0 : r ≠ 0) (hrT : r.val ∈ (T.C.base : Set M))
          (y : Fin n → VF M) (hy : ∀ i, (y i).val ∈ (T.C.base : Set M)),
          Valued.v r₀ ≤ Valued.v r → Valued.v r ≤ Valued.v c₂⁻¹ → InBox c₂⁻¹ y →
            valAt (ifnBc hST (Submodule.Quotient.mk F)) (Fin.append (fun _ : Fin 1 => r) y)
              (append_mem_base (fun _ => hrT) hy) =
            valAt (ifnBc (sce_le hST hrT (hST (base_inv (S := fourierSetting hc S) hc₂S)))
              (D.fam r c₂⁻¹ hr0 (inv_ne_zero hc₂))) y hy) ∧
        Quotient.mk _ R = F.1 ∧
        ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p →
          eL L ≠ 0 ∧ c₁L L ≠ 0 ∧ c₂L L ≠ 0 ∧ r₀L L ≠ 0 ∧
          ∀ (ψ : AddChar L.carrier ℂ) (hψ : ψ ∈ Psi L.carrier),
            ∃ (T_Dhat : schwartzOnRange L (eL L) (c₂L L) →ₗ[ℂ] ℂ)
              (T_D : schwartzOnRange L (c₂L L)⁻¹ (r₀L L) →ₗ[ℂ] ℂ),
              (∀ (c : L.carrier) (a : Fin n → L.carrier), c ≠ 0 →
                vL L.carrier (c₂L L) ≤ vL L.carrier c → vL L.carrier c ≤ vL L.carrier (c₁L L) →
                InBoxL (eL L) a → ∀ hm,
                  T_Dhat ⟨⟨(cube L.carrier a (ordZ L.carrier c)).indicator 1,
                      cubeIndicator_mem L.carrier a _⟩, hm⟩ =
                    locC hc ϖ hU S hS Rhat L ψ (Fin.append ![c] a)) ∧
              (∀ (r : L.carrier) (y : Fin n → L.carrier), r ≠ 0 →
                vL L.carrier (r₀L L) ≤ vL L.carrier r → vL L.carrier r ≤ vL L.carrier (c₂L L)⁻¹ →
                InBoxL (c₂L L)⁻¹ y → ∀ hm,
                  T_D ⟨⟨(cube L.carrier y (ordZ L.carrier r)).indicator 1,
                      cubeIndicator_mem L.carrier y _⟩, hm⟩ =
                    locC hc ϖ hU S hS R L ψ (Fin.append ![r] y)) ∧
              ∀ φ : schwartzOnRange L (eL L) (c₂L L),
                ∃ hmem : (⟨fourierDx L.carrier ψ φ.1.1, fourierDx_mem L.carrier ψ hψ φ.1⟩ :
                    schwartzBruhat L.carrier n) ∈ schwartzOnRange L (c₂L L)⁻¹ (r₀L L),
                  T_Dhat φ = T_D ⟨⟨fourierDx L.carrier ψ φ.1.1, fourierDx_mem L.carrier ψ hψ φ.1⟩, hmem⟩ := by
  obtain ⟨eL, c₁L, c₂L, r₀L, heSpec, hc₁Spec, hc₂Spec, hr₀Spec,
    Fhat, Rhat, F, R, hFhat, hRhat, hF, hR, N₀, hN₀⟩ :=
    fourierDist_bounded_range_spec hc ϖ hU S hS D e c₁ c₂ he hc₁ hc₂ heS hc₁S hc₂S
  have hc₁InvSpec : IsSpecOf ϖ c₁⁻¹ (fun L => (c₁L L)⁻¹) := isSpecOf_inv hc ϖ hU S hS hc₁ hc₁S hc₁Spec
  have heInvSpec : IsSpecOf ϖ e⁻¹ (fun L => (eL L)⁻¹) := isSpecOf_inv hc ϖ hU S hS he heS heSpec
  obtain ⟨N₂₁, hN₂₁⟩ := localVal_le_of_IsSpecOf hU hc₂Spec hc₁Spec h₂₁
  obtain ⟨N₁e, hN₁e⟩ := localVal_le_of_IsSpecOf hU hc₁Spec heSpec h₁e
  obtain ⟨Nr₀c₁, hNr₀c₁⟩ := localVal_le_of_IsSpecOf hU hr₀Spec hc₁InvSpec (fr_le_c c₁ e)
  obtain ⟨Nr₀e, hNr₀e⟩ := localVal_le_of_IsSpecOf hU hr₀Spec heInvSpec (fr_le_e c₁ e)
  refine ⟨eL, c₁L, c₂L, r₀L, heSpec, hc₁Spec, hc₂Spec, hr₀Spec,
    Fhat, Rhat, F, R, hFhat, hRhat, hF, hR,
    max N₀ (max (max N₂₁ N₁e) (max Nr₀c₁ Nr₀e)), fun L hL => ?_⟩
  have hL0 : N₀ < L.p := (le_max_left _ _).trans_lt hL
  have hL21 : N₂₁ < L.p := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans_lt hL
  have hL1e : N₁e < L.p := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans_lt hL
  have hLr₀c₁ : Nr₀c₁ < L.p := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hL
  have hLr₀e : Nr₀e < L.p := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hL
  obtain ⟨heL0, hc₁L0, hc₂L0, hr₀L0, hSpec⟩ := hN₀ L hL0
  have h₂₁L : vL L.carrier (c₂L L) ≤ vL L.carrier (c₁L L) := hN₂₁ L hL21
  have h₁eL : vL L.carrier (c₁L L) ≤ vL L.carrier (eL L) := hN₁e L hL1e
  have h₂eL : vL L.carrier (c₂L L) ≤ vL L.carrier (eL L) := h₂₁L.trans h₁eL
  have hr₀c₁L : vL L.carrier (r₀L L) ≤ vL L.carrier (c₁L L)⁻¹ := hNr₀c₁ L hLr₀c₁
  have hr₀eL : vL L.carrier (r₀L L) ≤ vL L.carrier (eL L)⁻¹ := hNr₀e L hLr₀e
  have hc₂Inv0 : (c₂L L)⁻¹ ≠ 0 := inv_ne_zero hc₂L0
  have hr₀c₂InvL : vL L.carrier (r₀L L) ≤ vL L.carrier (c₂L L)⁻¹ := by
    refine hr₀c₁L.trans ?_
    rw [map_inv₀, map_inv₀]
    exact inv_anti₀ (zero_lt_iff.mpr ((vL L.carrier).ne_zero_iff.mpr hc₂L0)) h₂₁L
  refine ⟨heL0, hc₁L0, hc₂L0, hr₀L0, fun ψ hψ => ?_⟩
  obtain ⟨DhatL, DL, hDhatAdd, hDhatAgree, hDLAdd, hDLAgree, hFour⟩ := hSpec ψ hψ
  obtain ⟨T_Dhat, hT_Dhat, _⟩ :=
    extend_cube_additive_on_range L heL0 hc₁L0 hc₂L0 h₂₁L h₁eL DhatL hDhatAdd
  obtain ⟨T_D, hT_D, _⟩ :=
    extend_cube_additive_on_range L hc₂Inv0 hc₂Inv0 hr₀L0 hr₀c₂InvL le_rfl DL hDLAdd
  refine ⟨T_Dhat, T_D, ?_, ?_, ?_⟩
  · intro c a hc0 h2c hc1 ha hm
    rw [← hDhatAgree c hc0 h2c hc1 a ha]
    exact hT_Dhat a (ordZ L.carrier c) ha ((vL_le_iff hc0 hc₁L0).mp hc1) ((vL_le_iff hc₂L0 hc0).mp h2c)
  · intro r y hr0 hlo hhi hy hm
    rw [← hDLAgree r hr0 hlo hhi y hy]
    exact hT_D y (ordZ L.carrier r) hy ((vL_le_iff hr0 hc₂Inv0).mp hhi) ((vL_le_iff hr₀L0 hr0).mp hlo)
  · intro φ
    have hmem : (⟨fourierDx L.carrier ψ φ.1.1, fourierDx_mem L.carrier ψ hψ φ.1⟩ :
        schwartzBruhat L.carrier n) ∈ schwartzOnRange L (c₂L L)⁻¹ (r₀L L) :=
      fourierDx_mem_schwartzOnRange L ψ hψ heL0 hc₁L0 hc₂L0 hr₀L0 h₂₁L h₁eL hr₀c₁L hr₀eL φ
    refine ⟨hmem, ?_⟩
    have hord : ordZ L.carrier (eL L) - 1 ≤ ordZ L.carrier (c₂L L) := by
      have hle : ordZ L.carrier (eL L) ≤ ordZ L.carrier (c₂L L) := (vL_le_iff hc₂L0 heL0).mp h₂eL
      omega
    obtain ⟨s, hsub, hdis, hcov⟩ := exists_cube_partition L.carrier (0 : Fin n → L.carrier) hord
    have hbox_eq : cube L.carrier (0 : Fin n → L.carrier) (ordZ L.carrier (eL L) - 1) =
        {x : Fin n → L.carrier | ∀ i, vL L.carrier (x i) ≤ vL L.carrier (eL L)} :=
      cube_zero_sub_one_eq_box L.carrier heL0
    have hsubBox : ∀ b ∈ s, InBoxL (eL L) b := fun b hb => by
      have hm := hsub b hb
      rw [hbox_eq] at hm
      exact (uniformInBoxL_iff heL0 b).mpr hm
    have hfour_eq : (⟨⟨fourierDx L.carrier ψ φ.1.1, fourierDx_mem L.carrier ψ hψ φ.1⟩, hmem⟩ :
        schwartzOnRange L (c₂L L)⁻¹ (r₀L L)) =
        ∑ b ∈ s.attach, φ.1.1 b.1 •
          (⟨⟨fourierDx L.carrier ψ ((cube L.carrier b.1 (ordZ L.carrier (c₂L L))).indicator 1),
              fourierDx_mem L.carrier ψ hψ ⟨_, cubeIndicator_mem L.carrier b.1 _⟩⟩,
            fourierDx_cubeIndicator_mem_schwartzOnRange L ψ hψ heL0 hc₁L0 hc₂L0 hr₀L0 hc₂L0
              le_rfl h₂₁L hr₀c₁L hr₀eL (hsubBox b.1 b.2)⟩ :
            schwartzOnRange L (c₂L L)⁻¹ (r₀L L)) := by
      apply Subtype.ext
      apply Subtype.ext
      funext y
      simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
      have hφ1 : φ.1 = ∑ b ∈ s.attach, φ.1.1 b.1 •
          (⟨(cube L.carrier b.1 (ordZ L.carrier (c₂L L))).indicator 1, cubeIndicator_mem L.carrier b.1 _⟩ :
            schwartzBruhat L.carrier n) := by
        apply Subtype.ext
        funext x
        simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_attach s (fun b => φ.1.1 b * (cube L.carrier b (ordZ L.carrier (c₂L L))).indicator 1 x)]
        exact schwartzOnRange_eq_sum_partition L heL0 hc₂L0 h₂eL s hsub hdis hcov φ x
      conv_lhs => rw [hφ1]
      rw [fourierDx_finset_sum L ψ hψ]
      refine Finset.sum_congr rfl fun b _ => ?_
      exact fourierDx_smul L.carrier ψ (φ.1.1 b.1) ⟨_, cubeIndicator_mem L.carrier b.1 _⟩ y
    rw [hfour_eq, map_sum, evalOnRange_eq_partition_sum L heL0 hc₁L0 hc₂L0 h₂₁L h₁eL DhatL T_Dhat
        (fun a γ ha h₁ h₂ _ => hT_Dhat a γ ha h₁ h₂) s hsub hdis hcov φ,
      ← Finset.sum_attach s (fun b => φ.1.1 b * DhatL b (ordZ L.carrier (c₂L L)))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, smul_eq_mul]
    congr 1
    obtain ⟨⟨_, hEval⟩, _, _⟩ := hFour (c₂L L) b.1 hc₂L0 le_rfl h₂₁L (hsubBox b.1 b.2)
    exact hEval T_D (fun y γ hy h₁ h₂ _ => hT_D y γ hy h₁ h₂)

end Pointed

end SpecializingHK.PaperIII.Section3
