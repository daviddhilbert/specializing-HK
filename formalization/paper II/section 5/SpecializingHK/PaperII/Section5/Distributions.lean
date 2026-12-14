import SpecializingHK.PaperII.Section5.Schwartz

/-!
# Paper II, §5.2: distributions on `𝒮(L^n)` and the Fourier transform

For an arbitrary nonarchimedean local field `K`, we construct the `ℂ`-linear maps on the space
`schwartzBruhat K n` of Schwartz–Bruhat functions:
* `fourierLM`: the Fourier transform `schwartzBruhat K n →ₗ[ℂ] schwartzBruhat K n` for `ψ ∈ Psi K`;
* `absDistrLM`: the distribution `φ ↦ ∫ φ abs(G)_K dμ_K` as a `ℂ`-linear functional
  `schwartzBruhat K n →ₗ[ℂ] ℂ`;
* `fourierAbsLM`: its Fourier transform `φ ↦ ∫ φ̂ abs(G)_K dμ_K` as a `ℂ`-linear functional
  `schwartzBruhat K n →ₗ[ℂ] ℂ`, equal to `(absDistrLM K G).comp (fourierLM K ψ hψ)`;

and prove `distr52 : Distr52 K`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ValuativeRel
open scoped ENNReal Pointwise Topology

namespace SpecializingHK.PaperII.Section5

open SpecializingHK.PaperI.Section2

section Local

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K]

omit [MeasurableSpace K] [BorelSpace K] in
private theorem secondCountableTopology_localField : SecondCountableTopology K := by
  let _ : UniformSpace K := IsTopologicalAddGroup.rightUniformSpace K
  have _ : IsUniformAddGroup K := isUniformAddGroup_of_addCommGroup (G := K)
  let _ : (Valued.v (R := K) (Γ₀ := ValuativeRel.ValueGroupWithZero K)).RankOne :=
    { hom' := ValuativeRel.IsRankLeOne.nonempty.some.emb (R := K).comp
        MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := ValuativeRel.IsRankLeOne.nonempty.some.strictMono.comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  let _ : NontriviallyNormedField K :=
    Valued.toNontriviallyNormedField K (ValuativeRel.ValueGroupWithZero K)
  have _ : ProperSpace K :=
    ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K
  exact secondCountable_of_proper (α := K)

private theorem isFiniteMeasureOnCompacts_haarPi (n : ℕ) :
    IsFiniteMeasureOnCompacts (haarPi K n) := by
  refine ⟨fun C hC => ?_⟩
  have hsub : C ⊆ Set.univ.pi (fun i : Fin n => (fun x : Fin n → K => x i) '' C) := by
    intro x hx i _
    exact ⟨x, hx, rfl⟩
  refine (measure_mono hsub).trans_lt ?_
  rw [haarPi_pi K]
  exact ENNReal.prod_lt_top fun i _ =>
    (hC.image (continuous_apply i)).measure_lt_top

omit [MeasurableSpace K] [BorelSpace K] in
private theorem isLocallyConstant_of_psi {ψ : AddChar K ℂ} (hψ : ψ ∈ Psi K) :
    IsLocallyConstant ψ := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  refine Filter.mem_of_superset
    (((isOpen_maxIdeal K).vadd x).mem_nhds ⟨0, by simp [maxIdeal], by simp⟩) ?_
  rintro y ⟨t, ht, rfl⟩
  simp [vadd_eq_add, AddChar.map_add_eq_mul, hψ.1 t ht]

private theorem integrable_schwartz_mul_psi {ψ : AddChar K ℂ} (hψ : ψ ∈ Psi K) {n : ℕ}
    {φ : (Fin n → K) → ℂ} (hφ : IsSchwartzBruhat K φ) (y : Fin n → K) :
    Integrable (fun x : Fin n → K => φ x * ψ (dot K x y)) (haarPi K n) := by
  have _ : SecondCountableTopology K := secondCountableTopology_localField K
  have _ : IsFiniteMeasureOnCompacts (haarPi K n) := isFiniteMeasureOnCompacts_haarPi K n
  have hdot_cont : Continuous (fun x : Fin n → K => dot K x y) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
  have hcont : Continuous (fun x : Fin n → K => φ x * ψ (dot K x y)) :=
    hφ.1.continuous.mul ((isLocallyConstant_of_psi K hψ).continuous.comp hdot_cont)
  exact hcont.integrable_of_hasCompactSupport hφ.2.mul_right

/-- The Fourier transform `φ ↦ φ̂` as a `ℂ`-linear endomorphism of `𝒮(K^n)` for `ψ ∈ Ψ_K`. -/
def fourierLM (ψ : AddChar K ℂ) (hψ : ψ ∈ Psi K) {n : ℕ} :
    schwartzBruhat K n →ₗ[ℂ] schwartzBruhat K n where
  toFun φ := ⟨fourier K ψ φ.1, fourierMem K ψ hψ φ.1 φ.2⟩
  map_add' φ₁ φ₂ := by
    apply Subtype.ext
    funext y
    change fourier K ψ (φ₁.1 + φ₂.1) y = fourier K ψ φ₁.1 y + fourier K ψ φ₂.1 y
    unfold fourier
    have hfun :
        (fun x : Fin n → K => (φ₁.1 x + φ₂.1 x) * ψ (dot K x y)) =
          (fun x : Fin n → K => φ₁.1 x * ψ (dot K x y) + φ₂.1 x * ψ (dot K x y)) := by
      ext x
      ring
    simpa only [Pi.add_apply, hfun] using
      integral_add (integrable_schwartz_mul_psi K hψ φ₁.2 y)
        (integrable_schwartz_mul_psi K hψ φ₂.2 y)
  map_smul' c φ := by
    apply Subtype.ext
    funext y
    change fourier K ψ (c • φ.1) y = c * fourier K ψ φ.1 y
    unfold fourier
    have hfun :
        (fun x : Fin n → K => (c * φ.1 x) * ψ (dot K x y)) =
          (fun x : Fin n → K => c * (φ.1 x * ψ (dot K x y))) := by
      ext x
      ring
    simpa only [Pi.smul_apply, smul_eq_mul, hfun] using
      integral_const_mul c (fun x : Fin n → K => φ.1 x * ψ (dot K x y))

/-- The distribution `abs(G)_K` as a `ℂ`-linear functional `φ ↦ ∫ φ abs(G)_K dμ_K` on `𝒮(K^n)`. -/
def absDistrLM {n : ℕ} (G : MvPolynomial (Fin n) K) :
    schwartzBruhat K n →ₗ[ℂ] ℂ where
  toFun φ := absDistr K G φ.1
  map_add' φ₁ φ₂ := by
    change absDistr K G (φ₁.1 + φ₂.1) = absDistr K G φ₁.1 + absDistr K G φ₂.1
    unfold absDistr
    have hfun :
        (fun y : Fin n → K => (φ₁.1 y + φ₂.1 y) * (polyAbs K G y : ℂ)) =
          (fun y : Fin n → K => φ₁.1 y * (polyAbs K G y : ℂ) + φ₂.1 y * (polyAbs K G y : ℂ)) := by
      ext y
      ring
    simpa only [Pi.add_apply, hfun] using
      integral_add ((absLocallyBounded K G).2 φ₁.1 φ₁.2) ((absLocallyBounded K G).2 φ₂.1 φ₂.2)
  map_smul' c φ := by
    change absDistr K G (c • φ.1) = c * absDistr K G φ.1
    unfold absDistr
    have hfun :
        (fun y : Fin n → K => (c * φ.1 y) * (polyAbs K G y : ℂ)) =
          (fun y : Fin n → K => c * (φ.1 y * (polyAbs K G y : ℂ))) := by
      ext y
      ring
    simpa only [Pi.smul_apply, smul_eq_mul, hfun] using
      integral_const_mul c (fun y : Fin n → K => φ.1 y * (polyAbs K G y : ℂ))

/-- The Fourier transform `𝓕(abs(G)_K)` as a `ℂ`-linear functional `φ ↦ ∫ φ̂ abs(G)_K dμ_K` on
`𝒮(K^n)`. -/
def fourierAbsLM (ψ : AddChar K ℂ) (hψ : ψ ∈ Psi K) {n : ℕ} (G : MvPolynomial (Fin n) K) :
    schwartzBruhat K n →ₗ[ℂ] ℂ :=
  (absDistrLM K G).comp (fourierLM K ψ hψ)

theorem fourierLM_apply (ψ : AddChar K ℂ) (hψ : ψ ∈ Psi K) {n : ℕ} (φ : schwartzBruhat K n) :
    (fourierLM K ψ hψ φ : (Fin n → K) → ℂ) = fourier K ψ φ.1 :=
  rfl

theorem absDistrLM_apply {n : ℕ} (G : MvPolynomial (Fin n) K) (φ : schwartzBruhat K n) :
    absDistrLM K G φ = absDistr K G φ.1 :=
  rfl

theorem fourierAbsLM_apply (ψ : AddChar K ℂ) (hψ : ψ ∈ Psi K) {n : ℕ}
    (G : MvPolynomial (Fin n) K) (φ : schwartzBruhat K n) :
    fourierAbsLM K ψ hψ G φ = fourierAbs K ψ G φ.1 :=
  rfl

theorem fourierAbsLM_eq_comp (ψ : AddChar K ℂ) (hψ : ψ ∈ Psi K) {n : ℕ}
    (G : MvPolynomial (Fin n) K) :
    fourierAbsLM K ψ hψ G = (absDistrLM K G).comp (fourierLM K ψ hψ) :=
  rfl

/-- **§5.2**: "`abs(G)_L` is locally bounded and defines a distribution, and so does its Fourier
transform `𝓕(abs(G)_L)(φ) = ∫ φ̂ abs(G)_L dμ_L`." Local boundedness is `AbsLocallyBounded`; this
statement is the distribution part.

Let:
* `K` be a nonarchimedean local field;
* `ψ ∈ Psi K`, `n : ℕ`, and `G : MvPolynomial (Fin n) K`.

Then there exist `ℂ`-linear maps
* `F : schwartzBruhat K n →ₗ[ℂ] schwartzBruhat K n`,
* `T : schwartzBruhat K n →ₗ[ℂ] ℂ`,
* `FT : schwartzBruhat K n →ₗ[ℂ] ℂ`,

such that for every `φ : schwartzBruhat K n`,
```
(F φ : (Fin n → K) → ℂ) = fourier K ψ φ.1,
T φ = absDistr K G φ.1,
FT φ = fourierAbs K ψ G φ.1,
```
and `FT = T.comp F`. -/
def Distr52 : Prop :=
  ∀ ψ ∈ Psi K, ∀ {n : ℕ} (G : MvPolynomial (Fin n) K),
    ∃ (F : schwartzBruhat K n →ₗ[ℂ] schwartzBruhat K n)
      (T : schwartzBruhat K n →ₗ[ℂ] ℂ)
      (FT : schwartzBruhat K n →ₗ[ℂ] ℂ),
      (∀ φ : schwartzBruhat K n, (F φ : (Fin n → K) → ℂ) = fourier K ψ φ.1) ∧
      (∀ φ : schwartzBruhat K n, T φ = absDistr K G φ.1) ∧
      (∀ φ : schwartzBruhat K n, FT φ = fourierAbs K ψ G φ.1) ∧
      FT = T.comp F

theorem distr52 : Distr52 K := by
  intro ψ hψ n G
  exact ⟨fourierLM K ψ hψ, absDistrLM K G, fourierAbsLM K ψ hψ G,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩

end Local

end SpecializingHK.PaperII.Section5
