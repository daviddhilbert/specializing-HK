import SpecializingHK.PaperIII.Section3.Schwartz
import SpecializingHK.PaperIII.Section3.BridgeCodes
import SpecializingHK.PaperII.Section5.Schwartz
import SpecializingHK.PaperI.Section4.Guards
import SpecializingHK.PaperI.Section4.Jacobian
import SpecializingHK.PaperII.Section5.Thm54CertConstructions
import SpecializingHK.PaperIII.Section3.UniformAuxRep
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Paper III, §3.4: uniform almost integrable functions and distributions; Proposition 3.7

Fourier-ACVF's almost integrable functions (`FourierSection5.Bdd.AlmostInt Sf n`: pieces `h_e ∈ 𝒮_n` over
`𝕊_ϖ⟨e⟩`, `e ∈ VF^×`) and distributions (`FourierSection5.Bdd.Dist Sf n`: pieces `𝔇_{c,e} ∈ 𝒮_n` over
`𝕊_ϖ⟨c, e⟩`) are not required to be definable as a whole.

**Uniformity** (the definition of the paper): `h` is *uniform* if there is one definable family over
`e ∈ VF^×` of representatives of the `h_e`: quantifier-free codes `H_i` with the parameter `e`, whose fibre at `e`
is an object `X_{i,e}` of `μVF^⋄[(1 + n) + k_i]` over `𝕊_ϖ⟨e⟩`, such that `∑_i ε_i X_{i,e}` represents `h_e`
(`UniformAlmostInt`); similarly for `𝔇`, with the parameters `(c, e)` (`UniformDist`). The family as a whole
is not an object (it is not bounded as `e` varies).

`KCCFamily p n` is such a family of codes over `VF^p`; `KCCFamily.loc` is
`H_{L,ψ}(z, x) = ∑_{d ∈ L/𝔪_L} ∑_i ε_i q_L^{-k_i/2} vol_L(𝐗_{i,z,(d,x)}) ψ(d)`.

* `proposition_3_7_1`: `h_{L,ψ}(x) = H_{L,ψ}(e, x)` for `x ∈ 𝔠(0, v(e))(L)` is well defined and locally constant;
* `proposition_3_7_2`: `𝔇_{L,ψ}(𝔬(a, v_L(c))) = D_{L,ψ}(c, e, a)` is a well-defined finitely additive function on
  the open cubes of `L^n`, and hence a distribution (a unique linear functional on `𝒮(L^n)`,
  `extend_cube_additive`);
* `proposition_3_7_3`: the regular distribution of `h` specializes to the regular distribution of `h_{L,ψ}` (with
  respect to `dx`), and the Fourier transform of `𝔇` to the Fourier transform of `𝔇_{L,ψ}`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section2 (VF vfValue)
open DiamondIntegral.Section6 DiamondIntegral.Section7
open FourierSection2 FourierSection3.Bdd

namespace SpecializingHK.PaperIII.Section3

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5
open SpecializingHK.PaperII.Section5 (Psi IsSchwartzBruhat schwartzBruhat cube)

/-! ### Finitely additive functions on cubes -/

section Cubes

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **A finitely additive function on the compact open cubes of `L^n`**: the value on a cube is the sum of the
values on the subcubes of any smaller radius (`cube a γ` is `𝔬(a, γ)`; its subcubes of radius `γ' ≥ γ` are the
`cube b γ'` with `b` running over representatives of the cosets in `cube a γ`). -/
def CubeAdditive {n : ℕ} (D : (Fin n → K) → ℤ → ℂ) : Prop :=
  (∀ a b γ, b ∈ cube K a γ → D a γ = D b γ) ∧
    ∀ (a : Fin n → K) (γ γ' : ℤ), γ ≤ γ' → ∀ s : Finset (Fin n → K),
      (∀ b ∈ s, b ∈ cube K a γ) → (∀ b ∈ s, ∀ b' ∈ s, b' ∈ cube K b γ' → b = b') →
      (∀ x ∈ cube K a γ, ∃ b ∈ s, x ∈ cube K b γ') → D a γ = ∑ b ∈ s, D b γ'

open private isOpen_cube isClosed_cube isCompact_cube isLocallyConstant_indicator_clopen
  from SpecializingHK.PaperII.Section5.Schwartz
open private mem_cube_self cube_symm cube_subset_of_mem_of_le exists_disjoint_cubes_same_union
  schwartz_eq_sum_cube_indicators from SpecializingHK.PaperII.Section5.Schwartz

/-- The characteristic function of a cube is a Schwartz–Bruhat function. -/
theorem cubeIndicator_mem {n : ℕ} (a : Fin n → K) (γ : ℤ) :
    (cube K a γ).indicator 1 ∈ schwartzBruhat K n := by
  refine ⟨isLocallyConstant_indicator_clopen (isOpen_cube K a γ) (isClosed_cube K a γ)
    (IsLocallyConstant.const 1), ?_⟩
  exact HasCompactSupport.of_support_subset_isCompact (isCompact_cube K a γ)
    Set.support_indicator_subset

variable [MeasurableSpace K] [BorelSpace K] in
/-- The Fourier transform `𝓕_ψ` (with `dx`) maps `𝒮(L^n)` to itself, for `ψ ∈ Ψ_L`. -/
theorem fourierDx_mem (ψ : AddChar K ℂ) (hψ : ψ ∈ Psi K) {n : ℕ} (φ : schwartzBruhat K n) :
    fourierDx K ψ φ ∈ schwartzBruhat K n := by
  have hFourier : PaperII.Section5.fourier K ψ φ.1 ∈ schwartzBruhat K n :=
    PaperII.Section5.fourierMem K ψ hψ (n := n) φ.1
      ((PaperII.Section5.mem_schwartzBruhat K φ.1).1 φ.property)
  have hEq : fourierDx K ψ φ =
      ((qInvSqrt K ^ n : ℝ) : ℂ) • PaperII.Section5.fourier K ψ φ.1 := by
    funext y
    exact fourierDx_eq K ψ φ.1 y
  rw [hEq]
  exact (schwartzBruhat K n).smul_mem _ hFourier

private theorem cubeCommonRefinement {n : ℕ} (S : Finset ((Fin n → K) × ℤ)) :
    ∃ (γ : ℤ) (s : Finset (Fin n → K)),
      (∀ i ∈ S, i.2 ≤ γ) ∧
      (∀ b ∈ s, ∀ b' ∈ s, b' ∈ cube K b γ → b = b') ∧
      (∀ i ∈ S, ∀ x ∈ cube K i.1 i.2, ∃ b ∈ s, x ∈ cube K b γ) := by
  let γ : ℤ := ∑ i ∈ S, max i.2 0
  let U := ⋃ i ∈ S, cube K i.1 i.2
  have hγ : ∀ i ∈ S, i.2 ≤ γ := fun i hi =>
    (le_max_left _ _).trans (Finset.single_le_sum (fun j _ => le_max_right j.2 0) hi)
  have hU : IsCompact U := S.isCompact_biUnion fun i _ => isCompact_cube K i.1 i.2
  have hcover : U ⊆ ⋃ a ∈ U, cube K a γ :=
    fun a ha => Set.mem_biUnion ha (mem_cube_self K a γ)
  obtain ⟨s₀, _, hs₀, hcov⟩ := hU.elim_finite_subcover_image (fun a _ => isOpen_cube K a γ) hcover
  obtain ⟨s, hs, hdis⟩ := exists_disjoint_cubes_same_union K γ hs₀.toFinset
  refine ⟨γ, s, hγ, ?_, ?_⟩
  · intro b hb b' hb' hm
    by_contra hne
    exact Set.disjoint_left.mp (hdis b hb b' hb' hne) hm (mem_cube_self K b' γ)
  · intro i hi x hx
    have hx₀ : x ∈ ⋃ a ∈ hs₀.toFinset, cube K a γ := by
      simpa only [Set.Finite.mem_toFinset] using hcov (Set.mem_biUnion hi hx : x ∈ U)
    rw [← hs] at hx₀
    obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.mp hx₀
    exact ⟨b, hb, hxb⟩

private theorem cubeAdditive_refinement_sum {n : ℕ} (D : (Fin n → K) → ℤ → ℂ)
    (hD : CubeAdditive K D) {a : Fin n → K} {γ γ' : ℤ} (hγ : γ ≤ γ')
    (s : Finset (Fin n → K))
    (hdis : ∀ b ∈ s, ∀ b' ∈ s, b' ∈ cube K b γ' → b = b')
    (hcov : ∀ x ∈ cube K a γ, ∃ b ∈ s, x ∈ cube K b γ') :
    D a γ = ∑ b ∈ s, ((cube K a γ).indicator 1 b) * D b γ' := by
  classical
  rw [hD.2 a γ γ' hγ (s.filter (· ∈ cube K a γ))]
  · rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b hb
    by_cases h : b ∈ cube K a γ <;> simp [h]
  · intro b hb
    exact (Finset.mem_filter.mp hb).2
  · intro b hb b' hb' hmem
    exact hdis b (Finset.mem_filter.mp hb).1 b' (Finset.mem_filter.mp hb').1 hmem
  · intro x hx
    obtain ⟨b, hb, hxb⟩ := hcov x hx
    have hba : b ∈ cube K a γ :=
      cube_subset_of_mem_of_le K hx hγ (cube_symm K hxb)
    exact ⟨b, Finset.mem_filter.mpr ⟨hb, hba⟩, hxb⟩

/-- **Extension to a distribution** (elementary; the last sentence of the proof of Proposition 3.7): a finitely
additive function on the compact open cubes of `L^n` extends uniquely to a linear functional on `𝒮(L^n)`. -/
theorem extend_cube_additive {n : ℕ} (D : (Fin n → K) → ℤ → ℂ) (hD : CubeAdditive K D) :
    ∃! T : schwartzBruhat K n →ₗ[ℂ] ℂ, ∀ (a : Fin n → K) (γ : ℤ),
      T ⟨(cube K a γ).indicator 1, cubeIndicator_mem K a γ⟩ = D a γ := by
  classical
  let I := (Fin n → K) × ℤ
  let u (i : I) : schwartzBruhat K n :=
    ⟨(cube K i.1 i.2).indicator 1, cubeIndicator_mem K i.1 i.2⟩
  let F := Finsupp.linearCombination ℂ u
  let G := Finsupp.linearCombination ℂ (fun (i : I) => D i.1 i.2)
  have hsurj : Function.Surjective F := by
    intro φ
    obtain ⟨γ, s, hs⟩ := schwartz_eq_sum_cube_indicators K φ.property
    refine ⟨∑ a ∈ s, Finsupp.single (a, γ) (φ.val a), ?_⟩
    apply Subtype.ext
    funext x
    rw [map_sum]
    simpa [F, u, Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
      smul_eq_mul] using (congrFun hs x).symm
  have hker : LinearMap.ker F ≤ LinearMap.ker G := by
    intro l hl
    obtain ⟨γ, s, hγ, hdis, hcov⟩ := cubeCommonRefinement K l.support
    have hval (i : I) (hi : i ∈ l.support) : D i.1 i.2 =
        ∑ b ∈ s, (u i).val b * D b γ :=
      cubeAdditive_refinement_sum K D hD (hγ i hi) s hdis (hcov i hi)
    have hzero (b : Fin n → K) : ∑ i ∈ l.support, l i * (u i).val b = 0 := by
      have hb := congrArg (fun (φ : schwartzBruhat K n) => φ.val b) (LinearMap.mem_ker.mp hl)
      simpa [F, Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum,
        Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] using hb
    rw [LinearMap.mem_ker]
    change Finsupp.linearCombination ℂ (fun (i : I) => D i.1 i.2) l = 0
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    simp only [smul_eq_mul]
    calc
      _ = ∑ i ∈ l.support, ∑ b ∈ s, (l i * (u i).val b) * D b γ := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hval i hi, Finset.mul_sum]
        simp only [mul_assoc]
      _ = ∑ b ∈ s, (∑ i ∈ l.support, l i * (u i).val b) * D b γ := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
      _ = 0 := by simp [hzero]
  let T := (F.liftOfSurjective hsurj) ⟨G, hker⟩
  have hT (i : I) : T (u i) = D i.1 i.2 := by
    have ht := LinearMap.equivOfSurjective_apply hsurj hker (m := Finsupp.single i 1)
    simpa [T, F, G] using ht
  refine ⟨T, fun a γ => hT (a, γ), ?_⟩
  intro T' hT'
  apply LinearMap.ext
  intro φ
  obtain ⟨l, rfl⟩ := hsurj φ
  rw [show T (F l) = G l from LinearMap.equivOfSurjective_apply hsurj hker]
  change T' (Finsupp.linearCombination ℂ u l) = G l
  simp only [G, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
  simp only [u, hT']

end Cubes

/-! ### Definable families of representatives -/

/-- A definable family over `VF^p` of representatives of functions on `VFⁿ` with values in `KCC`: quantifier-free
codes `code i` with the parameters `z ∈ VF^p` and the point `(d, x) ∈ VF^{1+n}` (character coordinate first), of
the objects `X_{i,z}` of `μVF^⋄[(1 + n) + k_i]`, with signs `ε_i`. -/
structure KCCFamily (p n : ℕ) where
  r : ℕ
  k : Fin r → ℕ
  ε : Fin r → ℤ
  hε : ∀ i, ε i = 1 ∨ ε i = -1
  code : (i : Fin r) → VFCode p 0 ((1 + n) + k i)
  qf : ∀ i, (code i).IsQF

/-- The parameters `(z, y)` of a fibre code. -/
def paramFibreVars (p m k l : ℕ) :
    (Fin p ⊕ Fin 0) ⊕ (Fin (m + k) ⊕ Fin l) → (Fin (p + m) ⊕ Fin 0) ⊕ (Fin k ⊕ Fin l) :=
  Sum.elim (Sum.elim (fun j => Sum.inl (Sum.inl (Fin.castAdd m j))) Fin.elim0)
    (Sum.elim (Fin.addCases (fun j => Sum.inl (Sum.inl (Fin.natAdd p j))) (fun j => Sum.inr (Sum.inl j)))
      (fun j => Sum.inr (Sum.inr j)))

/-- The code of the fibres `X_{z,y}` of a code of a family `X_z ⊆ VF^{m+k}` with parameters `z ∈ VF^p`. -/
def paramFibreCode {p m k : ℕ} (c : VFCode p 0 (m + k)) : VFCode (p + m) 0 k where
  m := c.m
  dom := c.dom.relabel (paramFibreVars p m k c.m)
  form := c.form.relabel (paramFibreVars p m k c.m)

/-- `H_{L,ψ}(z, x) = ∑_{d ∈ L/𝔪_L} ∑_i ε_i q_L^{-k_i/2} vol_L(𝐗_{i,z,(d,x)}) ψ(d)`. -/
def KCCFamily.loc {p n : ℕ} (H : KCCFamily p n) (L : PointedLocalField) (ψ : AddChar L.carrier ℂ)
    (z : Fin p → L.carrier) (x : Fin n → L.carrier) : ℂ :=
  ∑ᶠ d : L.carrier ⧸ mmSub L.carrier,
    ((∑ i, (H.ε i : ℝ) * qInvSqrt L.carrier ^ (H.k i) *
      ((paramFibreCode (H.code i)).volL L (Fin.append z (Fin.append ![Quotient.out d] x))
        Fin.elim0).toReal : ℝ) : ℂ) * ψ (Quotient.out d)

/-- The representative `∑_i ε_i X_i` (the objects with `ε_i = 1` positive, the others negative). -/
def signedRep {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {T : Set M} {n r : ℕ} (k : Fin r → ℕ)
    (ε : Fin r → ℤ) (X : (i : Fin r) → DiamondCategory.VFObject T (n + k i)) : Bounded.Rep (M := M) T n :=
  ⟨(List.finRange r).filterMap fun i => if ε i = 1 then some ⟨k i, X i⟩ else none,
    (List.finRange r).filterMap fun i => if ε i = 1 then none else some ⟨k i, X i⟩⟩

section Pointed

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
  (hhens : SpecializingHK.PaperI.Section3.IsHenselian S.base)

/-- The family `H` represents, at the parameter `z`, the function `f ∈ 𝒮_n` over the setting `T` (whose base
contains `𝕊_ϖ` and `z`): the codes at `z` define objects `X_i` over `T` (for every ground containing the base of
`T`), and `∑_i ε_i X_i` represents `f`. -/
def KCCFamily.RepresentsAt {p n : ℕ} (H : KCCFamily p n) (z : Fin p → VF M) (T : Setting M)
    (f : IFn T n) : Prop :=
  ∃ (X : (i : Fin H.r) → DiamondCategory.VFObject (T.C.base : Set M) ((1 + n) + H.k i))
    (F : IRep T n),
    Submodule.Quotient.mk F = f ∧
    F.1 = Quotient.mk _ (signedRep H.k H.ε X) ∧
    ∀ (i : Fin H.r) (C : DiamondIntegral.Section3.GammaGroundContext M)
      (hC : (T.C.base : Set M) ⊆ (C.real : Set M)),
      (H.code i).RealizesIn hc C.base ϖ (vfAssign z)
        (Corollary727.forgetMVF C hc (Bounded.extObj hC (X i)))

/-- **Uniform almost integrable function**: one definable family `H` over `e ∈ VF^×` of representatives of the
restrictions `h_e`. -/
def UniformAlmostInt {n : ℕ} (h : FourierSection5.Bdd.AlmostInt (fourierSetting hc S) n)
    (H : KCCFamily 1 n) : Prop :=
  ∀ (e : VF M) (he : e ≠ 0),
    H.RepresentsAt hc ϖ ![e] (FourierSection5.Bdd.sbox (fourierSetting hc S) e) (h.piece e he)

/-- **Uniform distribution**: one definable family `D` over `(c, e) ∈ (VF^×)²` of representatives of the
`𝔇_{c,e}`. -/
def UniformDist {n : ℕ} (D : FourierSection5.Bdd.Dist (fourierSetting hc S) n) (H : KCCFamily 2 n) : Prop :=
  ∀ (c e : VF M) (hc0 : c ≠ 0) (he : e ≠ 0),
    H.RepresentsAt hc ϖ ![c, e] (FourierSection5.Bdd.sce (fourierSetting hc S) c e) (D.fam c e hc0 he)

/-- `x ∈ 𝔠(0, v_L(e))(L)`: `v_L(x_i) ≥ v_L(e)` for all `i`. -/
def InBoxL {L : PointedLocalField} {n : ℕ} (e : L.carrier) (x : Fin n → L.carrier) : Prop :=
  ∀ i, ord L.carrier e ≤ ord L.carrier (x i)

end Pointed

section UniformCompatibility

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5
open SpecializingHK.PaperII.Section5.CertificateCodes

private theorem paramFibreCode_isQF {p n k : ℕ} (c : VFCode p 0 (n + k)) (hc : c.IsQF) :
    (paramFibreCode c).IsQF :=
  ⟨hc.1.relabel (Sum.inl ∘ paramFibreVars p n k c.m),
    fun j => (hc.2 j).relabel (Sum.inl ∘ Sum.map (paramFibreVars p n k c.m) id)⟩

private theorem paramFibreVars_assign {M : Type} [LRV.Structure M] {p n k l : ℕ}
    (a : Fin p → VF M) (b : Fin n → VF M) (x : Fin k → VF M) (y : Fin l → M) :
    Sum.elim (vfAssign (Fin.append a b)) (Sum.elim (fun i => (x i).val) y) ∘
        paramFibreVars p n k l =
      Sum.elim (vfAssign a) (Sum.elim (fun i => (Fin.append b x i).val) y) := by
  funext u
  rcases u with (i | i) | (i | j)
  · simp [paramFibreVars, vfAssign]
  · exact i.elim0
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp [paramFibreVars, vfAssign]
  · rfl

/-- Taking a fibre of a code agrees with taking the fibre of the object it realizes. -/
private theorem paramFibreCode_realizesIn {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M) {T : Set M}
    {p n k : ℕ} (a : Fin p → VF M) (b : Fin n → VF M)
    (X : DiamondCategory.VFObject T (n + k))
    (c : VFCode p 0 (n + k))
    (C : DiamondIntegral.Section3.GammaGroundContext M)
    (hC : Bounded.adjoinPt T b ⊆ (C.real : Set M))
    (hcX : c.RealizesIn hc C.base ϖ (vfAssign a)
      (Corollary727.forgetMVF C hc (Bounded.extObj ((Bounded.subset_adjoinPt T b).trans hC) X))) :
    (paramFibreCode c).RealizesIn hc C.base ϖ (vfAssign (Fin.append a b))
      (Corollary727.forgetMVF C hc (Bounded.extObj hC (Bounded.fibreObject X b))) := by
  refine ⟨hcX.arity, ?_, ?_⟩
  · intro x t
    refine (hcX.dom (Fin.append b x) t).trans ?_
    refine (congrArg (Holds ϖ c.dom)
      (paramFibreVars_assign a b x (fun j => (t j).val)).symm).to_iff.trans ?_
    exact (Formula.realize_relabel (M := Pointed M ϖ) (g := paramFibreVars p n k c.m) (φ := c.dom)).symm
  · intro w
    let wX : (Corollary727.forgetMVF C hc (Bounded.extObj ((Bounded.subset_adjoinPt T b).trans hC) X)).domain :=
      ⟨(Fin.append b w.val.1, w.val.2), w.property⟩
    obtain ⟨γ, hγ, hform⟩ := hcX.form wX
    refine ⟨γ, fun j => ?_, hform⟩
    obtain ⟨t, ht, hγj⟩ := hγ j
    refine ⟨t, fun t' ht' => ?_, hγj⟩
    have hass :
        Sum.elim
            (Sum.elim (vfAssign (Fin.append a b))
              (Sum.elim (fun i => (w.val.1 i).val)
                (fun j => (w.val.2 (Fin.cast hcX.arity.symm j)).val)))
            (fun _ : Fin 1 => t') ∘
          Sum.map (paramFibreVars p n k c.m) id =
        Sum.elim
          (Sum.elim (vfAssign a)
            (Sum.elim (fun i => (wX.val.1 i).val)
              (fun j => (wX.val.2 (Fin.cast hcX.arity.symm j)).val)))
          (fun _ : Fin 1 => t') := by
      funext u
      rcases u with u | u
      · exact congrFun (paramFibreVars_assign a b w.val.1
          (fun j => (w.val.2 (Fin.cast hcX.arity.symm j)).val)) u
      · rfl
    exact (Formula.realize_relabel (M := Pointed M ϖ)
      (g := Sum.map (paramFibreVars p n k c.m) id) (φ := (c.form.pres j).graph)).trans
      ((congrArg (Holds ϖ (c.form.pres j).graph) hass).to_iff.trans (ht t' ht'))

private theorem relabelParams_realizesIn {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M)
    (C : DiamondIntegral.Section3.GammaGroundContext M)
    {p q p' q' k : ℕ} {c : VFCode p q k} (f : (Fin p ⊕ Fin q) → (Fin p' ⊕ Fin q'))
    {s : Fin p' ⊕ Fin q' → M}
    {W : DiamondIntegral.Section3.GammaGroundMeasuredVFData hc C.base k}
    (h : c.RealizesIn hc C.base ϖ (s ∘ f) W) :
    (relabelParams c f).RealizesIn hc C.base ϖ s W := by
  refine ⟨h.arity, ?_, ?_⟩
  · intro x t
    simpa only [relabelParams, AffineAux.holds_relabel, Sum.elim_comp_map, Function.comp_id] using h.dom x t
  · intro w
    obtain ⟨γ, hγ, hw⟩ := h.form w
    refine ⟨γ, fun j => ?_, hw⟩
    obtain ⟨u, hu, hγj⟩ := hγ j
    refine ⟨u, fun z hz => ?_, hγj⟩
    simpa only [relabelParams, FormCode.relabel, PresCode.relabel, AffineAux.holds_relabel,
      Sum.elim_comp_map, Function.comp_id] using hu z hz


open FourierSection4.Bdd FourierSection5.Bdd

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
local notation "G" => ModelValueGroup M

private def irepSliceOmega {T U : Setting M} {n : ℕ} (F : IRep T n) (x : Fin n → VF M)
    (hTU : (T.C.base : Set M) ⊆ U.C.base) (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)) : FnOmega U :=
  omegaBc (reduce_extendVF_le T U x hTU hx)
    ⟨lastSlice T F.1 x, (firstInv_iff_lastSlice mmSet F.1).mp F.2 x⟩

private theorem valAt_mk_eq_irepSliceOmega {T U : Setting M} {n : ℕ} (F : IRep T n)
    (x : Fin n → VF M) (hTU : (T.C.base : Set M) ⊆ U.C.base)
    (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)) :
    valAt (ifnBc hTU (Submodule.Quotient.mk F)) x hx =
      Ideal.Quotient.mk (fnVOIdeal U) (irepSliceOmega F x hTU hx) := by
  rw [valAt, valueKCC_ifnBc, valueKCC_mk, kccBc_comp]
  rfl

private theorem irepSliceOmega_value {T U : Setting M} {n : ℕ} (F : IRep T n)
    (x : Fin n → VF M) (hTU : (T.C.base : Set M) ⊆ U.C.base)
    (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)) (d : Fin 1 → VF M) :
    Setting.Fun.value U (irepSliceOmega F x hTU hx).1 d =
      Bounded.baseChangeKRC T.hc G
        ((adjoinPt_append_dx x d).trans (adjoinPt_mono (reduce_extendVF_le T U x hTU hx) d))
        (Setting.Fun.value T F.1 (Fin.append d x)) := by
  change Setting.Fun.value U
      (funBc _ _ (reduce_extendVF_le T U x hTU hx) (lastSlice T F.1 x)) d = _
  rw [funBc_value]
  exact (lastSlice_value F.1 x d).bc_eq (adjoinPt_mono (reduce_extendVF_le T U x hTU hx) d)
    ((adjoinPt_append_dx x d).trans (adjoinPt_mono (reduce_extendVF_le T U x hTU hx) d))

private theorem signed_list_sum {ι A : Type} [Ring A] (l : List ι) (ε : ι → ℤ) (f : ι → A)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    (l.filterMap fun i => if ε i = 1 then some (f i) else none).sum -
      (l.filterMap fun i => if ε i = 1 then none else some (f i)).sum =
      (l.map fun i => (ε i : A) * f i).sum := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    rcases hε j with hj | hj <;> simp [hj] <;> abel

/-- Interpreting the positive and negative lists of `signedRep` gives the associated signed sum. -/
private theorem signedRep_sum {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {T : Set M}
    {n r : ℕ} (k : Fin r → ℕ) (ε : Fin r → ℤ)
    (X : ∀ j, DiamondCategory.VFObject T (n + k j)) (hε : ∀ j, ε j = 1 ∨ ε j = -1)
    {A : Type} [Ring A] (f : Bounded.HomRep (M := M) T n → A) :
    ((signedRep k ε X).pos.map f).sum - ((signedRep k ε X).neg.map f).sum =
      ∑ j, (ε j : A) * f ⟨k j, X j⟩ := by
  simp only [signedRep, List.map_filterMap]
  have hpos (j : Fin r) :
      (if ε j = 1 then some (⟨k j, X j⟩ : Bounded.HomRep (M := M) T n) else none).map f =
        if ε j = 1 then some (f ⟨k j, X j⟩) else none := by
    split <;> rfl
  have hneg (j : Fin r) :
      (if ε j = 1 then none else some (⟨k j, X j⟩ : Bounded.HomRep (M := M) T n)).map f =
        if ε j = 1 then none else some (f ⟨k j, X j⟩) := by
    split <;> rfl
  simp_rw [hpos, hneg]
  rw [signed_list_sum _ _ _ hε, ← List.sum_toFinset _ (List.nodup_finRange r), List.toFinset_finRange]

private theorem value_signedRep {T : Setting M} {n r : ℕ} (F : IRep T n) (k : Fin r → ℕ)
    (ε : Fin r → ℤ) (X : ∀ j, DiamondCategory.VFObject (T.C.base : Set M) ((1 + n) + k j))
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hF : F.1 = Quotient.mk _ (signedRep k ε X))
    (a : Fin (1 + n) → VF M) :
    Setting.Fun.value T F.1 a =
      ∑ j, (ε j : Bounded.KRCD T.hc G (Bounded.adjoinPt (T.C.base : Set M) a)) *
        Bounded.valueAt T.hc G (X j) a := by
  rw [hF]
  exact signedRep_sum k ε X hε (fun Y => Bounded.valueAt T.hc G Y.2 a)

private theorem invariant_of_valAt_eq {T T' U : Setting M} {n : ℕ}
    (F : IRep T n) (F' : IRep T' n) (x x' : Fin n → VF M)
    (hTU : (T.C.base : Set M) ⊆ U.C.base) (hT'U : (T'.C.base : Set M) ⊆ U.C.base)
    (hx : ∀ i, (x i).val ∈ (U.C.base : Set M))
    (hx' : ∀ i, (x' i).val ∈ (U.C.base : Set M))
    (heq : valAt (ifnBc hTU (Submodule.Quotient.mk F)) x hx =
      valAt (ifnBc hT'U (Submodule.Quotient.mk F')) x' hx') :
    Inv U ooSet ((irepSliceOmega F x hTU hx).1 - (irepSliceOmega F' x' hT'U hx').1) := by
  rw [valAt_mk_eq_irepSliceOmega, valAt_mk_eq_irepSliceOmega, Ideal.Quotient.eq] at heq
  exact (mem_fnVOIdeal _).mp heq

private theorem irepRaw_eq_signed {T U : Setting M} {n r : ℕ} (F : IRep T n)
    (x : Fin n → VF M) (hTU : (T.C.base : Set M) ⊆ U.C.base)
    (hx : ∀ i, (x i).val ∈ (U.C.base : Set M)) (d : Fin 1 → VF M)
    (hd : ∀ i, (d i).val ∈ (U.C.base : Set M))
    (k : Fin r → ℕ) (ε : Fin r → ℤ)
    (X : ∀ j, DiamondCategory.VFObject (T.C.base : Set M) ((1 + n) + k j))
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hF : F.1 = Quotient.mk _ (signedRep k ε X)) :
    Bounded.baseChangeKRC U.hc G (adjoinPt_sub_base (S := U) subset_rfl d hd)
      (Setting.Fun.value U (irepSliceOmega F x hTU hx).1 d) =
      ∑ j, (ε j : KR U) * Bounded.baseChangeKRC U.hc G
        (adjoinPt_sub_base (S := T) hTU (Fin.append d x)
          (Fin.addCases (by simpa only [Fin.append_left] using hd)
            (by simpa only [Fin.append_right] using hx)))
        (Bounded.valueAt U.hc G (X j) (Fin.append d x)) := by
  rw [irepSliceOmega_value, Bounded.baseChangeKRC_comp, value_signedRep F _ _ X hε hF]
  simp only [map_sum, map_mul, map_intCast]

private theorem signed_compatibility {T T' U : Setting M} {n r r' : ℕ}
    (F : IRep T n) (F' : IRep T' n) (x x' : Fin n → VF M)
    (hTU : (T.C.base : Set M) ⊆ U.C.base) (hT'U : (T'.C.base : Set M) ⊆ U.C.base)
    (hx : ∀ i, (x i).val ∈ (U.C.base : Set M))
    (hx' : ∀ i, (x' i).val ∈ (U.C.base : Set M))
    (heq : valAt (ifnBc hTU (Submodule.Quotient.mk F)) x hx =
      valAt (ifnBc hT'U (Submodule.Quotient.mk F')) x' hx')
    (d d' : Fin 1 → VF M)
    (hd : ∀ i, (d i).val ∈ (U.C.base : Set M))
    (hd' : ∀ i, (d' i).val ∈ (U.C.base : Set M)) (hdd' : d 0 - d' 0 ∈ ooSet)
    (k : Fin r → ℕ) (ε : Fin r → ℤ)
    (X : ∀ j, DiamondCategory.VFObject (T.C.base : Set M) ((1 + n) + k j))
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hF : F.1 = Quotient.mk _ (signedRep k ε X))
    (k' : Fin r' → ℕ) (ε' : Fin r' → ℤ)
    (X' : ∀ j, DiamondCategory.VFObject (T'.C.base : Set M) ((1 + n) + k' j))
    (hε' : ∀ i, ε' i = 1 ∨ ε' i = -1) (hF' : F'.1 = Quotient.mk _ (signedRep k' ε' X')) :
    let lhs (y : Fin 1 → VF M) (hy : ∀ i, (y i).val ∈ (U.C.base : Set M)) :=
      ∑ j, (ε j : KR U) * Bounded.baseChangeKRC U.hc G
        (adjoinPt_sub_base (S := T) hTU (Fin.append y x)
          (Fin.addCases (by simpa only [Fin.append_left] using hy)
            (by simpa only [Fin.append_right] using hx)))
        (Bounded.valueAt U.hc G (X j) (Fin.append y x))
    let rhs (y : Fin 1 → VF M) (hy : ∀ i, (y i).val ∈ (U.C.base : Set M)) :=
      ∑ j, (ε' j : KR U) * Bounded.baseChangeKRC U.hc G
        (adjoinPt_sub_base (S := T') hT'U (Fin.append y x')
          (Fin.addCases (by simpa only [Fin.append_left] using hy)
            (by simpa only [Fin.append_right] using hx')))
        (Bounded.valueAt U.hc G (X' j) (Fin.append y x'))
    lhs d hd - rhs d hd = lhs d' hd' - rhs d' hd' := by
  obtain hinv := invariant_of_valAt_eq F F' x x' hTU hT'U hx hx' heq d d' hdd'
  simp only [value_sub_fun] at hinv
  have hh := hinv.bc_eq (adjoinPt_sub_base (S := U) subset_rfl d hd)
    (adjoinPt_sub_base (S := U) subset_rfl d' hd')
  simpa only [map_sub,
    irepRaw_eq_signed F x hTU hx d hd k ε X hε hF,
    irepRaw_eq_signed F' x' hT'U hx' d hd k' ε' X' hε' hF',
    irepRaw_eq_signed F x hTU hx d' hd' k ε X hε hF,
    irepRaw_eq_signed F' x' hT'U hx' d' hd' k' ε' X' hε' hF'] using hh


open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5

open private isHenselian_range_of_hen00 from SpecializingHK.PaperIII.Section3.Bridge
open private holds_qf_embedding from SpecializingHK.PaperIII.Section3.Bridge

section Fixed

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)

include hU hS in
private theorem bridge_fixed_base_codes {p r : ℕ} (β : LRVpt.Formula (Fin p ⊕ Fin 0)) (hβ : β.IsQF)
    (k : Fin r → ℕ) (ε : Fin r → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (A : (i : Fin r) → VFCode p 0 (k i)) (hA : ∀ i, (A i).IsQF)
    (T : (Fin p → VF M) → Set M)
    (hT : ∀ (V : PaperBase M) (b : Fin p → VF M), S.base ≤ V.base →
      (∀ j, (b j).val ∈ V.base) → T b ⊆ (V.base : Set M))
    (D : (b : Fin p → VF M) → Holds ϖ β (vfAssign b) →
      (i : Fin r) → DiamondCategory.VFObject (T b) (k i))
    (hD : ∀ b : Fin p → VF M, (hb : Holds ϖ β (vfAssign b)) → ∀ (i : Fin r)
      (C : DiamondIntegral.Section3.GammaGroundContext M)
      (hC : T b ⊆ (C.real : Set M)),
      (A i).RealizesIn hc C.base ϖ (vfAssign b) (Corollary727.forgetMVF C hc (Bounded.extObj hC (D b hb i))))
    (hrel : ∀ b : Fin p → VF M, (hb : Holds ϖ β (vfAssign b)) →
      ∑ i, (ε i : KRC hc (T b)) *
        Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc (D b hb i)) = 0) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ b : Fin p → L.carrier,
      L.HoldsAt β b Fin.elim0 → BridgeIdentity k ε A L b Fin.elim0 := by
  obtain ⟨N, hN⟩ := certified_eventually (BridgeIdentity k ε A) β
    (fun K _ ϖK hK _ s hs hβs => by
      obtain ⟨K₀, _, ϖ₀, eK, s₀, hcnt, hK₀, _, heKs, heKform⟩ :=
        exists_countable_elementary ϖK hK s
      have : Countable K₀ := hcnt
      have hβ₀ : Holds ϖ₀ β s₀ := (heKform β s₀).mpr (heKs.symm ▸ hβs)
      have hs₀ : IsSorted s₀ := by
        refine ⟨fun i => ?_, fun j => j.elim0⟩
        have h1 : Holds ϖ₀ (PtTerm.isVF (Term.var ())) (fun _ : Unit => s₀ (Sum.inl i)) ↔
            iVF (s₀ (Sum.inl i)) :=
          Formula.realize_rel₁ (L := LRVpt) (M := Pointed K₀ ϖ₀)
            (R := Sum.inl Rel.memVF) (t := Term.var ()) (v := fun _ : Unit => s₀ (Sum.inl i))
        have h2 : Holds ϖK (PtTerm.isVF (Term.var ())) (eK ∘ fun _ : Unit => s₀ (Sum.inl i)) ↔
            iVF (eK (s₀ (Sum.inl i))) :=
          Formula.realize_rel₁ (L := LRVpt) (M := Pointed K ϖK)
            (R := Sum.inl Rel.memVF) (t := Term.var ())
            (v := eK ∘ fun _ : Unit => s₀ (Sum.inl i))
        have hi : iVF (eK (s₀ (Sum.inl i))) := by
          simpa only [← heKs, Function.comp_apply] using hs.1 i
        exact h1.mp ((heKform (PtTerm.isVF (Term.var ())) _).mpr (h2.mpr hi))
      obtain ⟨f, hfϖ⟩ := exists_embedding_ambient ϖ hU S.uncountable S.saturated ϖ₀ hK₀
      let N₀ : LRV.Substructure M := f.toHom.range
      have hhensN₀ : SpecializingHK.PaperI.Section3.IsHenselian N₀ :=
        isHenselian_range_of_hen00 ((modelsTheory_HEN0_iff ϖ₀).mp hK₀).1 f
      have hsmallN₀ : Cardinal.mk N₀ < S.κ := by
        have hcard : Cardinal.mk N₀ = Cardinal.mk K₀ :=
          Cardinal.mk_congr f.equivRange.toEquiv.symm
        rw [hcard]
        exact (Cardinal.mk_le_aleph0_iff.mpr hcnt).trans_lt S.uncountable
      let S₀ : PaperBase M :=
        SpecializingHK.PaperI.Section3.PaperBase.ofHenselian hc S.model00 S.κ S.uncountable
          S.saturated S.homogeneous N₀ hsmallN₀ hhensN₀
      let R₀ : HenRealization :=
        { M := M
          hc := hc
          S := S₀
          hens := hhensN₀
          ϖ := ϖ
          mem := ⟨ϖ₀, hfϖ⟩
          point := ((modelsTheory_ACVFpt_iff ϖ).mp hU).2.2
          charZero := inferInstance
          «G» := ModelValueGroup M
          hv := modelValued_compatible }
      let e₀ : K₀ ≃[LRV] R₀.base := f.equivRange
      have he₀ϖ : e₀ ϖ₀ = R₀.basePt :=
        Subtype.ext ((Embedding.equivRange_apply f ϖ₀).trans hfϖ)
      let sN₀ : Fin p ⊕ Fin 0 → R₀.base := e₀ ∘ s₀
      have hsN₀ : IsSorted sN₀ :=
        ⟨fun i => (map_iVF e₀.toEmbedding _).mpr (hs₀.1 i), fun j => j.elim0⟩
      let b : Fin p → VF M := fun j => ⟨f (s₀ (Sum.inl j)), (map_iVF f _).mpr (hs₀.1 j)⟩
      have hvf : Subtype.val ∘ sN₀ = vfAssign b := by
        funext u
        rcases u with j | j
        · rfl
        · exact j.elim0
      have hfvf : f ∘ s₀ = vfAssign b := by
        funext u
        rcases u with j | j
        · rfl
        · exact j.elim0
      have hβb : Holds ϖ β (vfAssign b) := by
        rw [← hfvf]
        exact (holds_qf_embedding f hfϖ hβ s₀).mpr hβ₀
      have hbase : S.base ≤ R₀.S.base := hS.symm ▸ R₀.dcl_point_le
      have hbmem (j : Fin p) : (b j).val ∈ R₀.S.base := ⟨s₀ (Sum.inl j), rfl⟩
      have hsub : T b ⊆ (R₀.S.base : Set M) := hT R₀.S b hbase hbmem
      let D₀ : (i : Fin r) → DiamondCategory.VFObject (R₀.S.base : Set R₀.M) (k i) :=
        fun i => Bounded.extObj hsub (D b hβb i)
      have hreal : ∀ i, (A i).Realizes R₀ (Subtype.val ∘ sN₀)
          (Corollary727.forgetMVF R₀.S.toGammaGroundContext R₀.hc (D₀ i)) := by
        intro i
        rw [hvf]
        exact hD b hβb i R₀.S.toGammaGroundContext hsub
      have hsum : ∑ i, (ε i : Bounded.KRCD R₀.hc R₀.G (R₀.S.base : Set R₀.M)) *
          Bounded.toKRC R₀.hc R₀.G _ (Bounded.cls R₀.hc (D₀ i)) = 0 := by
        have hmap := congrArg (Bounded.baseChangeKRC hc (ModelValueGroup M) hsub) (hrel b hβb)
        simpa only [map_sum, map_mul, map_intCast, map_zero,
          Bounded.baseChangeKRC_toKRC, Bounded.baseChange_cls] using hmap
      have hcertN₀ := bridgeCore R₀ sN₀ hsN₀ k ε hε A hA D₀ hreal hsum
      obtain ⟨Θ, hcertΘ, hΘN₀⟩ := hcertN₀
      have hΘ₀ : Holds ϖ₀ Θ s₀ :=
        (holds_equiv e₀ Θ s₀).mp (he₀ϖ.symm ▸ hΘN₀)
      have hΘK : Holds ϖK Θ s := by
        rw [← heKs]
        exact (heKform Θ s₀).mp hΘ₀
      exact ⟨Θ, hcertΘ, hΘK⟩)
  exact ⟨N, fun L hL b hβL => hN L hL b Fin.elim0 hβL⟩

end Fixed

private def compatBoxIndex (j : Fin 4) : Fin 4 := ![0, 1, 0, 1] j

private def compatCharIndex (j : Fin 4) : Fin 4 := ![2, 2, 3, 3] j

private def compatSign (j : Fin 4) : ℤ := ![1, -1, -1, 1] j

private def compatSelect {n : ℕ} (j : Fin 4) : Fin (1 + (1 + n)) → Fin (4 + n) :=
  Fin.addCases (fun _ => Fin.castAdd n (compatBoxIndex j))
    (Fin.addCases (fun _ => Fin.castAdd n (compatCharIndex j)) (Fin.natAdd 4))

private theorem compatSelect_eq {K : Type} {n : ℕ} (b : Fin (4 + n) → K) (j : Fin 4) :
    b ∘ compatSelect j =
      Fin.append ![b (Fin.castAdd n (compatBoxIndex j))]
        (Fin.append ![b (Fin.castAdd n (compatCharIndex j))] (b ∘ Fin.natAdd 4)) := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · fin_cases k
    simp [compatSelect]
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) k
    · fin_cases l
      simp [compatSelect]
    · simp [compatSelect]

private theorem compatSign_eq (i : Fin 4) : compatSign i = 1 ∨ compatSign i = -1 := by
  fin_cases i <;> simp [compatSign]

private def compatCode {n : ℕ} (H : KCCFamily 1 n) (j : Fin 4 × Fin H.r) :
    VFCode (4 + n) 0 (H.k j.2) :=
  relabelParams (paramFibreCode (H.code j.2)) (Sum.map (compatSelect j.1) id)

private theorem compatCode_volL {n : ℕ} (H : KCCFamily 1 n) (L : PointedLocalField)
    (b : Fin (4 + n) → L.carrier) (j : Fin 4 × Fin H.r) :
    (compatCode H j).volL L b Fin.elim0 =
      (paramFibreCode (H.code j.2)).volL L
        (Fin.append ![b (Fin.castAdd n (compatBoxIndex j.1))]
          (Fin.append ![b (Fin.castAdd n (compatCharIndex j.1))] (b ∘ Fin.natAdd 4))) Fin.elim0 := by
  unfold compatCode
  apply relabelParams_vol
  rw [← compatSelect_eq]
  funext i
  rcases i with i | i
  · rfl
  · exact i.elim0

private theorem compatCode_isQF {n : ℕ} (H : KCCFamily 1 n) (j : Fin 4 × Fin H.r) :
    (compatCode H j).IsQF :=
  relabelParams_qf (paramFibreCode_isQF _ (H.qf j.2)) _

private theorem sum_signed_four {A : Type} [Ring A] {r : ℕ} (ε : Fin r → ℤ)
    (V : Fin 4 × Fin r → A) :
    (∑ i : Fin (4 * r), ((compatSign ((finProdFinEquiv.symm i).1) *
      ε ((finProdFinEquiv.symm i).2) : ℤ) : A) * V (finProdFinEquiv.symm i)) =
      (∑ i, (ε i : A) * V (0, i)) - (∑ i, (ε i : A) * V (1, i)) -
      ((∑ i, (ε i : A) * V (2, i)) - (∑ i, (ε i : A) * V (3, i))) := by
  rw [← (finProdFinEquiv (m := 4) (n := r)).sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  generalize h : (fun i : Fin 4 => ∑ j : Fin r, ((compatSign i * ε j : ℤ) : A) * V (i, j)) = f
  rw [show (∑ i : Fin 4, f i) = f 0 + f 1 + f 2 + f 3 by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    abel]
  rw [← h]
  simp [compatSign, Finset.sum_neg_distrib, sub_eq_add_neg]
  abel

private def compatBox {K : Type} {n : ℕ} (b : Fin (4 + n) → K) (i : Fin 4) : K :=
  b (Fin.castAdd n (compatBoxIndex i))

private def compatChar {K : Type} {n : ℕ} (b : Fin (4 + n) → K) (i : Fin 4) : Fin 1 → K :=
  ![b (Fin.castAdd n (compatCharIndex i))]

private def compatPoint {K : Type} {n : ℕ} (b : Fin (4 + n) → K) : Fin n → K :=
  b ∘ Fin.natAdd 4

private def locCoeff {n : ℕ} (H : KCCFamily 1 n) (L : PointedLocalField)
    (e d : L.carrier) (x : Fin n → L.carrier) : ℝ :=
  ∑ i, (H.ε i : ℝ) * qInvSqrt L.carrier ^ H.k i *
    ((paramFibreCode (H.code i)).volL L (Fin.append ![e] (Fin.append ![d] x)) Fin.elim0).toReal

section Overlap

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)

set_option maxHeartbeats 1200000 in
include hU hS in
private theorem compatCoeff_eventually {n : ℕ}
    (h : AlmostInt (fourierSetting hc S) n) (H : KCCFamily 1 n)
    (hH : UniformAlmostInt hc ϖ S h H)
    (β : LRVpt.Formula (Fin (4 + n) ⊕ Fin 0)) (hβ : β.IsQF)
    (hβM : ∀ (b : Fin (4 + n) → VF M), Holds ϖ β (vfAssign b) →
      (∀ j : Fin 4, compatBox b j ≠ 0) ∧ (∀ j : Fin 4, InBox (compatBox b j) (compatPoint b)) ∧
      (compatChar b 0 0 - compatChar b 2 0 ∈ ooSet)) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p →
      ∀ (b : Fin (4 + n) → L.carrier), L.HoldsAt β b Fin.elim0 →
        locCoeff H L (compatBox b 0) (compatChar b 0 0) (compatPoint b) -
          locCoeff H L (compatBox b 1) (compatChar b 1 0) (compatPoint b) =
        locCoeff H L (compatBox b 2) (compatChar b 2 0) (compatPoint b) -
          locCoeff H L (compatBox b 3) (compatChar b 3 0) (compatPoint b) := by
  unfold UniformAlmostInt KCCFamily.RepresentsAt at hH
  choose X F hF hrep hreal using hH
  let U (b : Fin (4 + n) → VF M) := ext0 (fourierSetting hc S) b
  have he (b : Fin (4 + n) → VF M) (hb : Holds ϖ β (vfAssign b)) :=
    (hβM b hb).1
  have hboxmem (b : Fin (4 + n) → VF M) (j : Fin 4) :
      (compatBox b j).val ∈ ((U b).C.base : Set M) :=
    coord_mem_ext0 (S := fourierSetting hc S) b (Fin.castAdd n (compatBoxIndex j))
  have hcharmem (b : Fin (4 + n) → VF M) (j : Fin 4) (i : Fin 1) :
      (compatChar b j i).val ∈ ((U b).C.base : Set M) := by
    fin_cases i
    exact coord_mem_ext0 (S := fourierSetting hc S) b (Fin.castAdd n (compatCharIndex j))
  have hpointmem (b : Fin (4 + n) → VF M) (i : Fin n) :
      (compatPoint b i).val ∈ ((U b).C.base : Set M) :=
    coord_mem_ext0 (S := fourierSetting hc S) b (Fin.natAdd 4 i)
  let hbase (b : Fin (4 + n) → VF M) :
      ((fourierSetting hc S).C.base : Set M) ⊆ ((U b).C.base : Set M) :=
    base_subset_ext0 (fourierSetting hc S) b
  let hbox (b : Fin (4 + n) → VF M) (j : Fin 4) :
      ((sbox (fourierSetting hc S) (compatBox b j)).C.base : Set M) ⊆ ((U b).C.base : Set M) :=
    sbox_le (hbase b) (hboxmem b j)
  let hsub (b : Fin (4 + n) → VF M) (j : Fin 4) :=
    adjoinPt_sub_base (hbox b j) (Fin.append (compatChar b j) (compatPoint b))
      (Fin.addCases (fun i => by simpa only [Fin.append_left] using hcharmem b j i)
        (fun i => by simpa only [Fin.append_right] using hpointmem b i))
  let D (b : Fin (4 + n) → VF M) (hb : Holds ϖ β (vfAssign b))
      (j : Fin 4 × Fin H.r) : DiamondCategory.VFObject ((U b).C.base : Set M) (H.k j.2) :=
    Bounded.extObj (hsub b j.1)
      (Bounded.fibreObject (X (compatBox b j.1) (he b hb j.1) j.2)
        (Fin.append (compatChar b j.1) (compatPoint b)))
  have hD (b : Fin (4 + n) → VF M) (hb : Holds ϖ β (vfAssign b)) (j : Fin 4 × Fin H.r)
      (C : DiamondIntegral.Section3.GammaGroundContext M)
      (hC : ((U b).C.base : Set M) ⊆ (C.real : Set M)) :
      (compatCode H j).RealizesIn hc C.base ϖ (vfAssign b)
        (Corollary727.forgetMVF C hc (Bounded.extObj hC (D b hb j))) := by
    unfold compatCode
    apply relabelParams_realizesIn
    have hsel : vfAssign b ∘ Sum.map (compatSelect j.1) id =
        vfAssign (Fin.append ![compatBox b j.1] (Fin.append (compatChar b j.1) (compatPoint b))) := by
      unfold compatBox compatChar compatPoint
      rw [← compatSelect_eq b j.1]
      funext i
      rcases i with i | i
      · rfl
      · exact i.elim0
    rw [hsel]
    dsimp only [D]
    rw [Bounded.extObj_comp]
    apply paramFibreCode_realizesIn
    exact hreal (compatBox b j.1) (he b hb j.1) j.2 C ((hbox b j.1).trans hC)
  let equiv : Fin 4 × Fin H.r ≃ Fin (4 * H.r) := finProdFinEquiv
  have hsign (i : Fin (4 * H.r)) :
      compatSign (equiv.symm i).1 * H.ε (equiv.symm i).2 = 1 ∨
        compatSign (equiv.symm i).1 * H.ε (equiv.symm i).2 = -1 := by
    rcases compatSign_eq (equiv.symm i).1 with h₁ | h₁ <;>
      rcases H.hε (equiv.symm i).2 with h₂ | h₂ <;> simp [h₁, h₂]
  have hrel (b : Fin (4 + n) → VF M) (hb : Holds ϖ β (vfAssign b)) :
      (∑ i : Fin (4 * H.r), ((compatSign (equiv.symm i).1 * H.ε (equiv.symm i).2 : ℤ) : KR (U b)) *
        Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc (D b hb (equiv.symm i)))) = 0 := by
    have hcompat := h.compat (U b) (hbase b) (compatBox b 0) (compatBox b 1)
      (he b hb 0) (he b hb 1) (hboxmem b 0) (hboxmem b 1) (compatPoint b)
      (hpointmem b) ((hβM b hb).2.1 0) ((hβM b hb).2.1 1)
    rw [← hF (compatBox b 0) (he b hb 0), ← hF (compatBox b 1) (he b hb 1)] at hcompat
    have hinv := signed_compatibility (F (compatBox b 0) (he b hb 0)) (F (compatBox b 1) (he b hb 1))
      (compatPoint b) (compatPoint b) (hbox b 0) (hbox b 1) (hpointmem b) (hpointmem b) hcompat
      (compatChar b 0) (compatChar b 2) (hcharmem b 0) (hcharmem b 2) (hβM b hb).2.2
      H.k H.ε (X (compatBox b 0) (he b hb 0)) H.hε (hrep (compatBox b 0) (he b hb 0))
      H.k H.ε (X (compatBox b 1) (he b hb 1)) H.hε (hrep (compatBox b 1) (he b hb 1))
    rw [sum_signed_four H.ε (fun j => Bounded.toKRC hc (ModelValueGroup M) _
      (Bounded.cls hc (D b hb j)))]
    apply sub_eq_zero.mpr
    simp only [Bounded.valueAt, Bounded.baseChangeKRC_toKRC, Bounded.baseChange_cls] at hinv
    dsimp only [D]
    exact hinv
  obtain ⟨N, hN⟩ := bridge_fixed_base_codes hc ϖ hU S hS β hβ
    (fun i => H.k (equiv.symm i).2) (fun i => compatSign (equiv.symm i).1 * H.ε (equiv.symm i).2)
    hsign (fun i => compatCode H (equiv.symm i)) (fun i => compatCode_isQF H (equiv.symm i))
    (fun b => ((U b).C.base : Set M))
    (fun V b hSV hb => reduce_extendVF_le (fourierSetting hc S) (fourierSetting hc V) b hSV hb)
    (fun b hb i => D b hb (equiv.symm i)) (fun b hb i C hC => hD b hb (equiv.symm i) C hC) hrel
  refine ⟨N, fun L hL b hb => ?_⟩
  have heq : (∑ i : Fin (4 * H.r), ((compatSign (equiv.symm i).1 * H.ε (equiv.symm i).2 : ℤ) : ℝ) *
    (qInvSqrt L.carrier ^ H.k (equiv.symm i).2 * ((compatCode H (equiv.symm i)).volL L b Fin.elim0).toReal)) = 0 := by
    simpa only [BridgeIdentity, mul_assoc] using (hN L hL b hb).2
  rw [sum_signed_four H.ε (fun j => qInvSqrt L.carrier ^ H.k j.2 *
    ((compatCode H j).volL L b Fin.elim0).toReal)] at heq
  apply sub_eq_zero.mp
  simpa only [locCoeff, compatCode_volL, compatBox, compatChar, compatPoint, Matrix.cons_val_zero, mul_assoc] using heq

end Overlap


open SpecializingHK.PaperII.Section5 (Psi)
open private holds_and holds_not holds_iInf holds_le holds_rvEqZero holds_radius
  ptValue_rv ptValue_var ptValue_vfSub ptValue_rvOne
  from SpecializingHK.PaperI.Section4.Transfer
open private isQF_iInf from SpecializingHK.PaperI.Section4.Guards

private def uniformCompatGuard (n : ℕ) : LRVpt.Formula (Fin (4 + n) ⊕ Fin 0) :=
  let t (i : Fin (4 + n)) : LRVpt.Term (Fin (4 + n) ⊕ Fin 0) := Term.var (Sum.inl i)
  let e := t (Fin.castAdd n 0)
  let e' := t (Fin.castAdd n 1)
  let d := t (Fin.castAdd n 2)
  let d' := t (Fin.castAdd n 3)
  (∼ ((PtTerm.rv e).equal PtTerm.rvZero)) ⊓
    ((∼ ((PtTerm.rv e').equal PtTerm.rvZero)) ⊓
      ((Formula.iInf fun i : Fin n =>
        PtTerm.le (PtTerm.rv e) (PtTerm.rv (t (Fin.natAdd 4 i)))) ⊓
        ((Formula.iInf fun i : Fin n =>
          PtTerm.le (PtTerm.rv e') (PtTerm.rv (t (Fin.natAdd 4 i)))) ⊓
          PtTerm.le PtTerm.rvOne (PtTerm.rv (PtTerm.vfSub d d')))))

private theorem uniformCompatGuard_isQF (n : ℕ) : (uniformCompatGuard n).IsQF := by
  unfold uniformCompatGuard
  refine .inf (.not (.of_isAtomic (.equal _ _))) (.inf (.not (.of_isAtomic (.equal _ _)))
    (.inf ?_ (.inf ?_ ?_)))
  · apply isQF_iInf
    intro i
    exact (BoundedFormula.IsAtomic.rel _ _).isQF
  · apply isQF_iInf
    intro i
    exact (BoundedFormula.IsAtomic.rel _ _).isQF
  · exact (BoundedFormula.IsAtomic.rel _ _).isQF

private theorem uniformCompatGuard_ambient {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {pt : M} {n : ℕ} (b : Fin (4 + n) → VF M) :
    Holds pt (uniformCompatGuard n) (vfAssign b) ↔
      b (Fin.castAdd n 0) ≠ 0 ∧ b (Fin.castAdd n 1) ≠ 0 ∧
        InBox (b (Fin.castAdd n 0)) (fun i => b (Fin.natAdd 4 i)) ∧
        InBox (b (Fin.castAdd n 1)) (fun i => b (Fin.natAdd 4 i)) ∧
        Valued.v (b (Fin.castAdd n 2) - b (Fin.castAdd n 3)) ≤ 1 := by
  simp only [uniformCompatGuard, holds_and, holds_iInf, holds_le, ptValue_rv, ptValue_var,
    ptValue_rvOne, ptValue_vfSub, vfAssign, Sum.elim_inl, InBox]
  have hs (x y : VF M) : iVFAdd x.val (iVFNeg y.val) = (x - y).val := by
    rw [sub_eq_add_neg]
    rfl
  rw [hs, ← SpecialTransformations.Milestone0.RVCalc.rv_one (show M ⊨ Axioms.ACVF from inferInstance)]
  refine and_congr (holds_radius _ _ _ rfl) (and_congr (holds_radius _ _ _ rfl) ?_)
  exact and_congr (forall_congr' fun _ => modelValued_compatible _ _)
    (and_congr (forall_congr' fun _ => modelValued_compatible _ _)
      ((modelValued_compatible _ (1 : VF M)).trans (by rw [map_one])))

open ACVFQE.Models.ConcreteValued (rvMap_eq rvZero_eq rvOne_eq le_inr vfNeg_eq vfAdd_eq value_one)

private theorem uniformCompatGuard_local {n : ℕ} (L : PointedLocalField)
    (b : Fin (4 + n) → L.carrier) :
    L.HoldsAt (uniformCompatGuard n) b Fin.elim0 ↔
      b (Fin.castAdd n 0) ≠ 0 ∧ b (Fin.castAdd n 1) ≠ 0 ∧
        (∀ i : Fin n, vL L.carrier (b (Fin.natAdd 4 i)) ≤ vL L.carrier (b (Fin.castAdd n 0))) ∧
        (∀ i : Fin n, vL L.carrier (b (Fin.natAdd 4 i)) ≤ vL L.carrier (b (Fin.castAdd n 1))) ∧
        vL L.carrier (b (Fin.castAdd n 2) - b (Fin.castAdd n 3)) ≤ 1 := by
  change Holds L.pt (uniformCompatGuard n) (L.assign b Fin.elim0) ↔ _
  simp only [uniformCompatGuard, holds_and, holds_iInf, holds_le, holds_not, holds_rvEqZero,
    ptValue_rv, ptValue_var, ptValue_rvOne, ptValue_vfSub, PointedLocalField.assign,
    mixedAssign, Sum.elim_inl, rvMap_eq, rvZero_eq, rvOne_eq, le_inr, vfNeg_eq, vfAdd_eq,
    _root_.RVCalc.vrv_rv, _root_.RVCalc.rv_eq_none_iff, Sum.inr.injEq, value_one, sub_eq_add_neg]

private theorem uniformInBoxL_iff {L : PointedLocalField} {n : ℕ} {e : L.carrier} (he : e ≠ 0)
    (x : Fin n → L.carrier) :
    InBoxL e x ↔ ∀ i, vL L.carrier (x i) ≤ vL L.carrier e := by
  refine forall_congr' fun i => ?_
  by_cases hi : x i = 0
  · simp [hi, zero_le]
  · rw [ord_of_ne_zero he, ord_of_ne_zero hi, WithTop.coe_le_coe, vL_le_iff hi he]

private theorem uniformCompatGuard_local_iff {n : ℕ} (L : PointedLocalField)
    (b : Fin (4 + n) → L.carrier) :
    L.HoldsAt (uniformCompatGuard n) b Fin.elim0 ↔
      b (Fin.castAdd n 0) ≠ 0 ∧ b (Fin.castAdd n 1) ≠ 0 ∧
        InBoxL (b (Fin.castAdd n 0)) (fun i => b (Fin.natAdd 4 i)) ∧
        InBoxL (b (Fin.castAdd n 1)) (fun i => b (Fin.natAdd 4 i)) ∧
        vL L.carrier (b (Fin.castAdd n 2) - b (Fin.castAdd n 3)) ≤ 1 := by
  rw [uniformCompatGuard_local]
  refine and_congr_right fun he => and_congr_right fun he' => ?_
  rw [uniformInBoxL_iff he, uniformInBoxL_iff he']


section Character
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

private theorem spPsi_sub_eq_zero {f g : K → ℝ}
    (hf : (Function.support fun x : K ⧸ mmSub K => f (Quotient.out x)).Finite)
    (hg : (Function.support fun x : K ⧸ mmSub K => g (Quotient.out x)).Finite)
    (hinv : ∀ x t, t ∈ integers K → f (x + t) - g (x + t) = f x - g x)
    {ψ : AddChar K ℂ} (hψ : ψ ∈ Psi K) : spPsi f ψ = spPsi g ψ := by
  let w : K → ℝ := fun x => f x - g x
  have hsum (r : K → ℝ)
      (hr : (Function.support fun x : K ⧸ mmSub K => r (Quotient.out x)).Finite) :
      (Function.support fun x : K ⧸ mmSub K => (r (Quotient.out x) : ℂ) * ψ (Quotient.out x)).Finite :=
    hr.subset fun x hx he => hx (by simp [he])
  have hsub : spPsi w ψ = spPsi f ψ - spPsi g ψ := by
    unfold spPsi
    simpa only [w, Complex.ofReal_sub, sub_mul] using finsum_sub_distrib (hsum f hf) (hsum g hg)
  obtain ⟨t, ht, htψ⟩ := hψ.2
  let Q := K ⧸ mmSub K
  let term : Q → ℂ := fun x => (w (Quotient.out x) : ℂ) * ψ (Quotient.out x)
  let shift : Q ≃ Q := Equiv.addRight (t : Q)
  have hterm (x : Q) : term (shift x) = term x * ψ t := by
    have hq : (↑(Quotient.out x + t) : Q) = shift x := by
      change (↑(Quotient.out x + t) : Q) = x + (t : Q)
      rw [QuotientAddGroup.mk_add]
      exact congrArg (· + (t : Q)) (Quotient.out_eq x)
    have hdiff : Quotient.out (shift x) - (Quotient.out x + t) ∈ maxIdeal K :=
      QuotientAddGroup.eq_iff_sub_mem.mp ((Quotient.out_eq (shift x)).trans hq.symm)
    have hdiffO : Quotient.out (shift x) - (Quotient.out x + t) ∈ integers K :=
      le_of_lt (show vL K (Quotient.out (shift x) - (Quotient.out x + t)) < 1 from hdiff)
    have hw : w (Quotient.out (shift x)) = w (Quotient.out x + t) := by
      simpa only [w, add_sub_cancel] using hinv (Quotient.out x + t) _ hdiffO
    have hc : ψ (Quotient.out (shift x)) = ψ (Quotient.out x + t) := by
      simpa only [add_sub_cancel, hψ.1 _ hdiff, mul_one] using
        ψ.map_add_eq_mul (Quotient.out x + t) (Quotient.out (shift x) - (Quotient.out x + t))
    change (w (Quotient.out (shift x)) : ℂ) * ψ (Quotient.out (shift x)) =
      ((w (Quotient.out x) : ℂ) * ψ (Quotient.out x)) * ψ t
    have hw' : w (Quotient.out x + t) = w (Quotient.out x) := hinv _ _ ht
    rw [hw, hw', hc, ψ.map_add_eq_mul, mul_assoc]
  have hshift : spPsi w ψ * ψ t = spPsi w ψ := by
    change (∑ᶠ x, term x) * ψ t = ∑ᶠ x, term x
    calc
      _ = (∑ᶠ x, term x * ψ t) := finsum_mul term (ψ t)
      _ = (∑ᶠ x, term (shift x)) := finsum_congr fun x => (hterm x).symm
      _ = _ := finsum_comp_equiv shift
  have hprod : spPsi w ψ * (ψ t - 1) = 0 := by rw [mul_sub, mul_one, hshift, sub_self]
  exact sub_eq_zero.mp (hsub ▸ (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr htψ))

end Character
section LocalOverlap

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)

include hU hS in
private theorem compatLoc_eventually {n : ℕ} (h : AlmostInt (fourierSetting hc S) n)
    (H : KCCFamily 1 n) (hH : UniformAlmostInt hc ϖ S h H)
    (hfin : ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ e : L.carrier, e ≠ 0 →
      ∀ x : Fin n → L.carrier,
      (Function.support fun d : L.carrier ⧸ mmSub L.carrier =>
        locCoeff H L e (Quotient.out d) x).Finite) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier,
      ∀ (e e' : L.carrier) (x : Fin n → L.carrier), e ≠ 0 → e' ≠ 0 →
        InBoxL e x → InBoxL e' x → H.loc L ψ ![e] x = H.loc L ψ ![e'] x := by
  obtain ⟨N₀, hN₀⟩ := compatCoeff_eventually hc ϖ hU S hS h H hH
    (uniformCompatGuard n) (uniformCompatGuard_isQF n) (by
      intro b hb
      obtain ⟨he, he', hx, hx', hd⟩ := (uniformCompatGuard_ambient b).mp hb
      refine ⟨fun j => ?_, fun j => ?_, ?_⟩
      · fin_cases j <;> first | exact he | exact he'
      · fin_cases j <;> first | exact hx | exact hx'
      · exact (mem_ooSet_iff_v _).mpr hd)
  obtain ⟨N₁, hN₁⟩ := hfin
  refine ⟨max N₀ N₁, fun L hL ψ hψ e e' x he he' hx hx' => ?_⟩
  change spPsi (fun d => locCoeff H L e d x) ψ = spPsi (fun d => locCoeff H L e' d x) ψ
  apply spPsi_sub_eq_zero (hN₁ L ((le_max_right _ _).trans_lt hL) e he x)
    (hN₁ L ((le_max_right _ _).trans_lt hL) e' he' x) _ hψ
  intro d t ht
  let b : Fin (4 + n) → L.carrier := Fin.append ![e, e', d + t, d] x
  have hb : L.HoldsAt (uniformCompatGuard n) b Fin.elim0 := by
    apply (uniformCompatGuard_local_iff L b).mpr
    have hpt : (fun i => b (Fin.natAdd 4 i)) = x := funext (Fin.append_right _ x)
    rw [hpt]
    refine ⟨he, he', hx, hx', ?_⟩
    change vL L.carrier (d + t - d) ≤ 1
    rw [add_sub_cancel_left]
    exact ht
  have hpt : compatPoint b = x := funext (Fin.append_right _ x)
  have hb₀ : compatBox b 0 = e := rfl
  have hb₁ : compatBox b 1 = e' := rfl
  have hb₂ : compatBox b 2 = e := rfl
  have hb₃ : compatBox b 3 = e' := rfl
  have hd₀ : compatChar b 0 0 = d + t := rfl
  have hd₁ : compatChar b 1 0 = d + t := rfl
  have hd₂ : compatChar b 2 0 = d := rfl
  have hd₃ : compatChar b 3 0 = d := rfl
  simpa only [hpt, hb₀, hb₁, hb₂, hb₃, hd₀, hd₁, hd₂, hd₃] using
    hN₀ L ((le_max_left _ _).trans_lt hL) b hb

end LocalOverlap


end UniformCompatibility

section UniformSupport

open scoped Pointwise

section Local

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

private abbrev LocalQuotient (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] := K ⧸ mmSub K

private theorem cast_out (x : LocalQuotient K) : (↑(Quotient.out x) : LocalQuotient K) = x :=
  Quotient.out_eq x

private def localCoset (x : LocalQuotient K) : Set K := Quotient.out x +ᵥ maxIdeal K

private theorem mem_localCoset (x : LocalQuotient K) (y : K) :
    y ∈ localCoset x ↔ (y : LocalQuotient K) = x := by
  change y ∈ Quotient.out x +ᵥ maxIdeal K ↔ (y : LocalQuotient K) = x
  have he : (y : LocalQuotient K) = x ↔ y - Quotient.out x ∈ maxIdeal K :=
    (congrArg ((y : LocalQuotient K) = ·) (cast_out x).symm).to_iff.trans
      QuotientAddGroup.eq_iff_sub_mem
  rw [he]
  constructor
  · rintro ⟨t, ht, rfl⟩
    change (Quotient.out x + t) - Quotient.out x ∈ maxIdeal K
    rwa [add_sub_cancel_left]
  · intro hy
    exact ⟨y - Quotient.out x, hy, add_sub_cancel _ _⟩

/-- A function vanishing outside a compact set has finite support on the local quotient. -/
private theorem localQuotient_support_finite {f : K → ℝ} {A : Set K}
    (hA : IsCompact A) (hf : Function.support f ⊆ A) :
    (Function.support fun x : K ⧸ mmSub K => f (Quotient.out x)).Finite := by
  have hcover : A ⊆ ⋃ x, localCoset x := fun y _ =>
    Set.mem_iUnion.mpr ⟨(y : LocalQuotient K), (mem_localCoset _ _).mpr rfl⟩
  obtain ⟨s, hs⟩ := hA.elim_finite_subcover localCoset
    (fun x => (isOpen_maxIdeal K).vadd (Quotient.out x)) hcover
  apply s.finite_toSet.subset
  intro x hx
  obtain ⟨u, hu⟩ := Set.mem_iUnion.mp (hs (hf hx))
  obtain ⟨hus, hu⟩ := Set.mem_iUnion.mp hu
  have hxu : x = u := (cast_out x).symm.trans ((mem_localCoset _ _).mp hu)
  exact hxu.symm ▸ (show u ∈ (s : Set _) from hus)

end Local

section Bounds

open scoped Matrix
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section2 (VF)
open DiamondIntegral.Section6 DiamondIntegral.Section7
open FourierSection2
open SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5

private def vfBaseAssign {M : Type} [LRV.Structure M] (B : LRV.Substructure M) {p : ℕ}
    (a : Fin p → VF M) (ha : ∀ j, (a j).val ∈ B) : Fin p ⊕ Fin 0 → B :=
  Sum.elim (fun j => ⟨(a j).val, ha j⟩) Fin.elim0

open scoped Matrix
open DiamondIntegral.Section2 (Gamma vfValue finiteValue)
open SpecialTransformations.Section3 SpecialTransformations.Section4
open DiamondIntegral.Section3
open private holds_qf_embedding from SpecializingHK.PaperIII.Section3.Bridge
open private holds_le ptValue_rv ptValue_var from SpecializingHK.PaperI.Section4.Transfer
open ACVFQE.Models.ConcreteValued (rvMap_eq le_inr)

private theorem exists_vf_lowerBound (R : HenRealization) {n : ℕ}
    (X : DiamondCategory.VFObject (R.S.base : Set R.M) n) :
    ∃ u : VF R.M, u.val ∈ R.S.base ∧
      ∀ w ∈ X.carrier.carrier, ∀ j, vfValue u ≤ vfValue (w.1 j) := by
  let S := fourierSetting R.hc R.S
  obtain ⟨γ, hγ, hX⟩ :=
    Bounded.exists_named_lower_bound R.hc R.S.model00 X (Bounded.gammaNamed_one R.hc _)
  have hγd : γ ∈ GammaDcl (S.C.base : Set R.M) :=
    ⟨raw_definableOver_sorted R.hc _ _ _ hγ (fun z hz i => by
      fin_cases i
      exact hz.choose), fun _ hz => hz.choose⟩
  have hγinv : Bounded.GammaNamed (S.C.base : Set R.M) γ⁻¹ :=
    (gammaDcl_inv hγd).1.raw_definable
  obtain ⟨u, hu, huS, _, huγ⟩ := S.exists_point_above γ⁻¹ hγinv
  refine ⟨u⁻¹, S.base_inv_mem u huS, fun w hw j => le_trans ?_ (hX w hw j)⟩
  change (γ⁻¹).val < (finiteValue u hu).val at huγ
  have h := inv_le_inv' (show γ⁻¹ ≤ finiteValue u hu from huγ.le)
  rw [inv_inv] at h
  rw [DiamondIntegral.Section2.vfValue_inv_finite _ hu]
  exact h

open private map_iRV map_iRv map_iLe from SpecializingHK.PaperIII.Section3.Bridge
open private isSorted_assign from SpecializingHK.PaperI.Section4.Compactness

private def familySupportVars (p n k m : ℕ) :
    (Fin p ⊕ Fin 0) ⊕ (Fin ((1 + n) + k) ⊕ Fin m) →
      ((Fin p ⊕ Fin 0) ⊕ Unit) ⊕ (Fin ((1 + n) + k) ⊕ Fin m) :=
  fun v => match v with
    | Sum.inl x => Sum.inl (Sum.inl x)
    | Sum.inr x => Sum.inr x

private def familySupportBody {p n k : ℕ} (c : VFCode p 0 ((1 + n) + k)) :
    LRVpt.Formula (((Fin p ⊕ Fin 0) ⊕ Unit) ⊕ (Fin ((1 + n) + k) ⊕ Fin c.m)) :=
  ((sortedFormula ((1 + n) + k) c.m).relabel Sum.inr ⊓
    c.dom.relabel (familySupportVars p n k c.m)).imp
    (PtTerm.le (PtTerm.rv (Term.var (Sum.inl (Sum.inr ()))))
      (PtTerm.rv (Term.var (Sum.inr (Sum.inl 0)))))

private def familySupportFormula {p n k : ℕ} (c : VFCode p 0 ((1 + n) + k)) :
    LRVpt.Formula (Fin p ⊕ Fin 0) :=
  ((PtTerm.isVF (Term.var (Sum.inr ()))) ⊓ (familySupportBody c).iAlls (Fin ((1 + n) + k) ⊕ Fin c.m)).iExs Unit

private theorem familySupportFormula_holds {K : Type} [LRV.Structure K] {pt : K} {p n k : ℕ}
    (c : VFCode p 0 ((1 + n) + k)) (s : Fin p ⊕ Fin 0 → K) :
    Holds pt (familySupportFormula c) s ↔ ∃ u : K, iVF u ∧ ∀ v : Fin ((1 + n) + k) ⊕ Fin c.m → K,
      IsSorted v → Holds pt c.dom (Sum.elim s v) → iLe (iRv u) (iRv (v (Sum.inl 0))) := by
  have hbody (u : Unit → K) (v : Fin ((1 + n) + k) ⊕ Fin c.m → K) :
      Holds pt (familySupportBody c) (Sum.elim (Sum.elim s u) v) ↔
        (IsSorted v → Holds pt c.dom (Sum.elim s v) → iLe (iRv (u ())) (iRv (v (Sum.inl 0)))) := by
    have he : Sum.elim (Sum.elim s u) v ∘ familySupportVars p n k c.m = Sum.elim s v :=
      funext fun z => by cases z <;> rfl
    change ((familySupportBody c).Realize (M := Pointed K pt) _) ↔ _
    rw [familySupportBody, Formula.realize_imp, Formula.realize_inf, Formula.realize_relabel,
      Formula.realize_relabel, he, Sum.elim_comp_inr]
    change (Holds pt (sortedFormula ((1 + n) + k) c.m) v ∧ Holds pt c.dom (Sum.elim s v) →
      Holds pt _ (Sum.elim (Sum.elim s u) v)) ↔ _
    rw [holds_sortedFormula, holds_le, ptValue_rv, ptValue_rv, ptValue_var, ptValue_var]
    exact and_imp
  change ((familySupportFormula c).Realize (M := Pointed K pt) s) ↔ _
  have hVF (u : Unit → K) :
      Holds pt (PtTerm.isVF (Term.var (Sum.inr ()))) (Sum.elim s u) ↔ iVF (u ()) :=
    Formula.realize_rel₁ (L := LRVpt) (M := Pointed K pt)
      (R := Sum.inl Rel.memVF) (t := Term.var (Sum.inr ()))
  rw [familySupportFormula, Formula.realize_iExs]
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨hvf, hall⟩ := Formula.realize_inf.mp hu
    exact ⟨u (), (hVF u).mp hvf, fun v => (hbody u v).mp (Formula.realize_iAlls.mp hall v)⟩
  · rintro ⟨u, hvf, hall⟩
    exact ⟨fun _ => u, Formula.realize_inf.mpr
      ⟨(hVF _).mpr hvf, Formula.realize_iAlls.mpr fun v => (hbody _ v).mpr (hall v)⟩⟩

/-- A code realized by a bounded object has fibre volumes of finite support modulo the maximal
ideal, as certified by the first-order existence of a bound on its first coordinate. -/
private theorem certifiedAt_familyFibreSupport (R : HenRealization) {p n k : ℕ}
    (a : Fin p → VF R.M) (ha : ∀ j, (a j).val ∈ R.S.base)
    (X : DiamondCategory.VFObject (R.S.base : Set R.M) ((1 + n) + k)) (c : VFCode p 0 ((1 + n) + k))
    (hcq : c.IsQF) (hcX : c.Realizes R (vfAssign a)
      (Corollary727.forgetMVF R.S.toGammaGroundContext R.hc X)) :
    CertifiedAt (fun L m (_ : Fin 0 → L.RV) => ∀ b : Fin n → L.carrier,
      (Function.support fun x : L.carrier ⧸ mmSub L.carrier =>
        ((paramFibreCode c).volL L (Fin.append m (Fin.append ![Quotient.out x] b)) Fin.elim0).toReal).Finite)
      R.basePt (vfBaseAssign R.S.base a ha) := by
  refine ⟨familySupportFormula c, ?_, ?_⟩
  · intro L m z hz b
    obtain ⟨u, hsort, hu⟩ := (familySupportFormula_holds c (L.assign m z)).mp hz
    obtain ⟨u, rfl⟩ := ACVFQE.Models.ConcreteValued.of_vf (vL L.carrier) _ hsort
    refine localQuotient_support_finite
      (f := fun d => ((paramFibreCode c).volL L (Fin.append m (Fin.append ![d] b)) Fin.elim0).toReal)
      (IsNonarchimedeanLocalField.isCompact_closedBall L.carrier (vL L.carrier u)) ?_
    intro d hd
    change vL L.carrier d ≤ vL L.carrier u
    by_contra hdb
    apply hd
    have hvol : (paramFibreCode c).volL L (Fin.append m (Fin.append ![d] b)) Fin.elim0 = 0 := by
      rw [VFCode.volL]
      trans ∑' _ : Fin c.m → L.RV, (0 : ℝ≥0∞)
      · apply tsum_congr
        intro t
        have hset : (paramFibreCode c).fibreL L (Fin.append m (Fin.append ![d] b)) Fin.elim0 t = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro x hx
          let v := L.assign (Fin.append (Fin.append ![d] b) x) t
          have hv : IsSorted v := isSorted_assign L _ _
          have hx' : Holds L.pt c.dom (Sum.elim (L.assign m z) v) := by
            change Holds L.pt (c.dom.relabel (paramFibreVars p (1 + n) k c.m)) _ at hx
            rw [AffineAux.holds_relabel] at hx
            have he :
                (paramFibreCode c).assignL L (Fin.append m (Fin.append ![d] b)) Fin.elim0 x t ∘
                  paramFibreVars p (1 + n) k c.m = Sum.elim (L.assign m z) v := by
              funext i
              rcases i with (i | i) | (i | i)
              · simp [paramFibreVars, VFCode.assignL, PointedLocalField.assign, mixedAssign]
              · exact i.elim0
              · refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
                  simp [paramFibreVars, VFCode.assignL, PointedLocalField.assign, mixedAssign, v]
              · rfl
            rwa [he] at hx
          have hb := hu v hv hx'
          have hv₀ : v (Sum.inl 0) = Sum.inl d := by
            change Sum.inl ((Fin.append (Fin.append ![d] b) x) 0) = Sum.inl d
            rw [show (0 : Fin ((1 + n) + k)) = Fin.castAdd k (Fin.castAdd n (0 : Fin 1)) from rfl,
              Fin.append_left, Fin.append_left]
            rfl
          rw [hv₀] at hb
          change iLe (iRv (Sum.inl u)) (iRv (Sum.inl d)) at hb
          rw [rvMap_eq, rvMap_eq, le_inr, RVCalc.vrv_rv, RVCalc.vrv_rv] at hb
          exact hdb hb
        rw [hset, MeasureTheory.setLIntegral_empty]
      · simp
    change ((paramFibreCode c).volL L (Fin.append m (Fin.append ![d] b)) Fin.elim0).toReal = 0
    rw [hvol, ENNReal.toReal_zero]
  · obtain ⟨u, hu, huX⟩ := exists_vf_lowerBound R X
    refine (familySupportFormula_holds c _).mpr ⟨⟨u.val, hu⟩,
      (map_iVF R.S.base.subtype _).mp u.property, fun v hv hd => ?_⟩
    let x : Fin ((1 + n) + k) → VF R.M := fun i =>
      ⟨(v (Sum.inl i)).val, (map_iVF R.S.base.subtype _).mpr (hv.1 i)⟩
    let t : Fin c.m → DiamondIntegral.Section2.RVInfinity R.M := fun j =>
      ⟨(v (Sum.inr j)).val, (map_iRV R.S.base.subtype _).mpr (hv.2 j)⟩
    have hd' := (holds_qf_embedding R.S.base.subtype
      (show R.S.base.subtype R.basePt = R.ϖ from rfl) hcq.1 _).mpr hd
    have he : R.S.base.subtype ∘ Sum.elim (vfBaseAssign R.S.base a ha) v =
        Sum.elim (vfAssign a) (Sum.elim (fun i => (x i).val) (fun i => (t i).val)) := by
      funext j
      rcases j with (j | j) | (j | j)
      · rfl
      · exact j.elim0
      · rfl
      · rfl
    rw [he] at hd'
    have hx := (hcX.dom x t).mpr hd'
    have hval := (Bounded.VExpr.le_iff_iLe _ _).mp (huX _ hx 0)
    apply (map_iLe R.S.base.subtype _ _).mp
    rw [map_iRv, map_iRv]
    exact hval

open private isHenselian_range_of_hen00 from SpecializingHK.PaperIII.Section3.Bridge

private theorem familyFibreSupport_eventually {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
    (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
    {p n k : ℕ} (β : LRVpt.Formula (Fin p ⊕ Fin 0)) (hβ : β.IsQF)
    (c : VFCode p 0 ((1 + n) + k)) (hcq : c.IsQF)
    (hX : ∀ (b : Fin p → VF M), Holds ϖ β (vfAssign b) →
      ∀ (V : PaperBase M), S.base ≤ V.base → (∀ j, (b j).val ∈ V.base) →
      ∃ X : DiamondCategory.VFObject (V.base : Set M) ((1 + n) + k),
        c.RealizesIn hc V.toGammaGroundContext.base ϖ (vfAssign b)
          (Corollary727.forgetMVF V.toGammaGroundContext hc X)) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ a : Fin p → L.carrier,
      L.HoldsAt β a Fin.elim0 → ∀ b : Fin n → L.carrier,
      (Function.support fun x : L.carrier ⧸ mmSub L.carrier =>
        ((paramFibreCode c).volL L (Fin.append a (Fin.append ![Quotient.out x] b)) Fin.elim0).toReal).Finite := by
  have h := certified_eventually (fun L a (_ : Fin 0 → L.RV) => ∀ b : Fin n → L.carrier,
    (Function.support fun x : L.carrier ⧸ mmSub L.carrier =>
      ((paramFibreCode c).volL L (Fin.append a (Fin.append ![Quotient.out x] b)) Fin.elim0).toReal).Finite)
    β (fun K _ ϖK hK _ s hs hβs => by
      obtain ⟨K₀, _, ϖ₀, eK, s₀, hcnt, hK₀, _, heKs, heKform⟩ :=
        exists_countable_elementary ϖK hK s
      have : Countable K₀ := hcnt
      have hβ₀ : Holds ϖ₀ β s₀ := (heKform β s₀).mpr (heKs.symm ▸ hβs)
      have hs₀ : IsSorted s₀ := by
        refine ⟨fun i => ?_, fun j => j.elim0⟩
        have h1 : Holds ϖ₀ (PtTerm.isVF (Term.var ())) (fun _ : Unit => s₀ (Sum.inl i)) ↔
            iVF (s₀ (Sum.inl i)) :=
          Formula.realize_rel₁ (L := LRVpt) (M := Pointed K₀ ϖ₀)
            (R := Sum.inl Rel.memVF) (t := Term.var ()) (v := fun _ : Unit => s₀ (Sum.inl i))
        have h2 : Holds ϖK (PtTerm.isVF (Term.var ())) (eK ∘ fun _ : Unit => s₀ (Sum.inl i)) ↔
            iVF (eK (s₀ (Sum.inl i))) :=
          Formula.realize_rel₁ (L := LRVpt) (M := Pointed K ϖK)
            (R := Sum.inl Rel.memVF) (t := Term.var ())
            (v := eK ∘ fun _ : Unit => s₀ (Sum.inl i))
        have hi : iVF (eK (s₀ (Sum.inl i))) := by
          simpa only [← heKs, Function.comp_apply] using hs.1 i
        exact h1.mp ((heKform (PtTerm.isVF (Term.var ())) _).mpr (h2.mpr hi))
      obtain ⟨f, hfϖ⟩ := exists_embedding_ambient ϖ hU S.uncountable S.saturated ϖ₀ hK₀
      let N₀ : LRV.Substructure M := f.toHom.range
      have hhensN₀ : SpecializingHK.PaperI.Section3.IsHenselian N₀ :=
        isHenselian_range_of_hen00 ((modelsTheory_HEN0_iff ϖ₀).mp hK₀).1 f
      have hsmallN₀ : Cardinal.mk N₀ < S.κ := by
        have hcard : Cardinal.mk N₀ = Cardinal.mk K₀ :=
          Cardinal.mk_congr f.equivRange.toEquiv.symm
        rw [hcard]
        exact (Cardinal.mk_le_aleph0_iff.mpr hcnt).trans_lt S.uncountable
      let S₀ : PaperBase M :=
        SpecializingHK.PaperI.Section3.PaperBase.ofHenselian hc S.model00 S.κ S.uncountable
          S.saturated S.homogeneous N₀ hsmallN₀ hhensN₀
      let R₀ : HenRealization :=
        { M := M
          hc := hc
          S := S₀
          hens := hhensN₀
          ϖ := ϖ
          mem := ⟨ϖ₀, hfϖ⟩
          point := ((modelsTheory_ACVFpt_iff ϖ).mp hU).2.2
          charZero := inferInstance
          G := ModelValueGroup M
          hv := modelValued_compatible }
      let e₀ : K₀ ≃[LRV] R₀.base := f.equivRange
      have he₀ϖ : e₀ ϖ₀ = R₀.basePt :=
        Subtype.ext ((Embedding.equivRange_apply f ϖ₀).trans hfϖ)
      let sN₀ : Fin p ⊕ Fin 0 → R₀.base := e₀ ∘ s₀
      have hsN₀ : IsSorted sN₀ :=
        ⟨fun i => (map_iVF e₀.toEmbedding _).mpr (hs₀.1 i), fun j => j.elim0⟩
      let b : Fin p → VF M := fun j => ⟨f (s₀ (Sum.inl j)), (map_iVF f _).mpr (hs₀.1 j)⟩
      have hvf : Subtype.val ∘ sN₀ = vfAssign b := by
        funext u
        rcases u with j | j
        · rfl
        · exact j.elim0
      have hfvf : f ∘ s₀ = vfAssign b := by
        funext u
        rcases u with j | j
        · rfl
        · exact j.elim0
      have hβb : Holds ϖ β (vfAssign b) := by
        rw [← hfvf]
        exact (holds_qf_embedding f hfϖ hβ s₀).mpr hβ₀
      have hsub : Bounded.adjoinPt (S.base : Set M) b ⊆ (R₀.S.base : Set M) := by
        refine Set.union_subset ?_ ?_
        · have hdcl : pointedBase hc ϖ ≤ R₀.S.base := R₀.dcl_point_le
          rw [hS]
          exact hdcl
        · rintro _ ⟨j, rfl⟩
          exact ⟨s₀ (Sum.inl j), rfl⟩
      have hB : S.base ≤ R₀.S.base := fun _ h => hsub (Or.inl h)
      have hb (j : Fin p) : (b j).val ∈ R₀.S.base := hsub (Or.inr ⟨j, rfl⟩)
      obtain ⟨X, hcX⟩ := hX b hβb R₀.S hB hb
      have hsN₀' : vfBaseAssign R₀.S.base b hb = sN₀ := by
        funext j
        rcases j with j | j
        · rfl
        · exact j.elim0
      obtain ⟨Θ, hcertΘ, hΘN₀⟩ := hsN₀' ▸ certifiedAt_familyFibreSupport R₀ b hb X c hcq hcX
      have hΘ₀ : Holds ϖ₀ Θ s₀ := (holds_equiv e₀ Θ s₀).mp (he₀ϖ.symm ▸ hΘN₀)
      have hΘK : Holds ϖK Θ s := by
        rw [← heKs]
        exact (heKform Θ s₀).mp hΘ₀
      exact ⟨Θ, hcertΘ, hΘK⟩)
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun L hL b hβL => hN L hL b Fin.elim0 hβL⟩

end Bounds

section AlmostSupport

open private holds_rvEqZero ptValue_var from SpecializingHK.PaperI.Section4.Transfer

private def nonzeroUniformParam {p : ℕ} (i : Fin p) : LRVpt.Formula (Fin p ⊕ Fin 0) :=
  ∼ ((PtTerm.rv (Term.var (Sum.inl i))).equal PtTerm.rvZero)

private theorem nonzeroUniformParam_qf {p : ℕ} (i : Fin p) : (nonzeroUniformParam i).IsQF :=
  (BoundedFormula.IsAtomic.equal _ _).isQF.not

private theorem nonzeroUniformParam_model {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (ϖ : M) {p : ℕ} (b : Fin p → VF M) (i : Fin p) :
    Holds ϖ (nonzeroUniformParam i) (vfAssign b) ↔ b i ≠ 0 := by
  change ¬ Holds ϖ ((PtTerm.rv (Term.var (Sum.inl i))).equal PtTerm.rvZero) (vfAssign b) ↔ b i ≠ 0
  rw [holds_rvEqZero, ptValue_var]
  exact not_congr (CanonicalRV.encodedRv_zero_iff (b i))

private theorem nonzeroUniformParam_local (L : PointedLocalField) {p : ℕ} (b : Fin p → L.carrier)
    (i : Fin p) : L.HoldsAt (nonzeroUniformParam i) b Fin.elim0 ↔ b i ≠ 0 := by
  change ¬ Holds L.pt ((PtTerm.rv (Term.var (Sum.inl i))).equal PtTerm.rvZero)
    (L.assign b Fin.elim0) ↔ b i ≠ 0
  rw [holds_rvEqZero, ptValue_var]
  change (iRv (Sum.inl (b i) : L.K) ≠ iRVZero) ↔ b i ≠ 0
  rw [ACVFQE.Models.ConcreteValued.rvMap_eq, ACVFQE.Models.ConcreteValued.rvZero_eq]
  by_cases hb : b i = 0 <;> simp [RVCalc.rv, hb]

private def familyLocalCoeff {p n : ℕ} (H : KCCFamily p n) (L : PointedLocalField)
    (z : Fin p → L.carrier) (x : Fin n → L.carrier) (d : L.carrier) : ℝ :=
  ∑ i, (H.ε i : ℝ) * qInvSqrt L.carrier ^ (H.k i) *
    ((paramFibreCode (H.code i)).volL L (Fin.append z (Fin.append ![d] x)) Fin.elim0).toReal

private theorem almostFamilySupport_eventually {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
    (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
    {n : ℕ} (h : FourierSection5.Bdd.AlmostInt (fourierSetting hc S) n)
    (H : KCCFamily 1 n) (hH : UniformAlmostInt hc ϖ S h H) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ e : L.carrier, e ≠ 0 →
      ∀ x : Fin n → L.carrier,
      (Function.support fun d : L.carrier ⧸ mmSub L.carrier =>
        familyLocalCoeff H L ![e] x (Quotient.out d)).Finite := by
  have hcert (i : Fin H.r) := familyFibreSupport_eventually hc ϖ hU S hS
    (nonzeroUniformParam (0 : Fin 1)) (nonzeroUniformParam_qf _) (H.code i) (H.qf i) (by
      intro b hb V hV hbV
      have hne : b 0 ≠ 0 := (nonzeroUniformParam_model ϖ b 0).mp hb
      obtain ⟨X, _, _, _, hcode⟩ := hH (b 0) hne
      have hST : ((fourierSetting hc S).C.base : Set M) ⊆ (fourierSetting hc V).C.base := by
        rw [fourierSetting_base, fourierSetting_base]
        exact hV
      have hb0 : (b 0).val ∈ ((fourierSetting hc V).C.base : Set M) := by
        rw [fourierSetting_base]
        exact hbV 0
      have hsub := FourierSection5.Bdd.sbox_le hST hb0
      have hsub' : ((FourierSection5.Bdd.sbox (fourierSetting hc S) (b 0)).C.base : Set M) ⊆
          (V.toGammaGroundContext.real : Set M) := by
        rwa [fourierSetting_base] at hsub
      have hb' : ![b 0] = b := by funext j; rw [Fin.eq_zero j]; rfl
      refine ⟨Bounded.extObj hsub' (X i), ?_⟩
      rw [← congrArg vfAssign hb']
      exact hcode i V.toGammaGroundContext hsub')
  choose N hN using hcert
  refine ⟨Finset.univ.sup N, fun L hL e he x => ?_⟩
  let v (i : Fin H.r) (d : L.carrier ⧸ mmSub L.carrier) : ℝ :=
    ((paramFibreCode (H.code i)).volL L (Fin.append ![e] (Fin.append ![Quotient.out d] x))
      Fin.elim0).toReal
  have hfinite (i : Fin H.r) : (Function.support (v i)).Finite :=
    hN i L ((Finset.le_sup (f := N) (Finset.mem_univ i)).trans_lt hL) ![e]
      ((nonzeroUniformParam_local L ![e] 0).mpr he) x
  refine (Set.finite_iUnion hfinite).subset ?_
  intro d hd
  by_contra! hnot
  have hz (i : Fin H.r) : v i d = 0 := by
    by_contra hi
    exact hnot (Set.mem_iUnion.mpr ⟨i, hi⟩)
  apply hd
  change ∑ i, (H.ε i : ℝ) * qInvSqrt L.carrier ^ H.k i * v i d = 0
  simp [hz]

end AlmostSupport

end UniformSupport

section UniformCodeConstancy

open private weightSpec weightSpec_downward weightSpec_model weightSpec_local ambientForm realize_rv nonzeroRV FormWitness holds_inf isQF_iInf
  from SpecializingHK.PaperI.Section4.Jacobian
open private holds_le ptValue ptValue_rv ptValue_rvOne ptValue_var ptValue_vfSub holds_not holds_imp holds_relabel from SpecializingHK.PaperI.Section4.Transfer

private abbrev VFParam := Fin 1 ⊕ Fin 0

private abbrev RadiusParams := VFParam ⊕ VFParam
private abbrev ConstVars (k m : ℕ) := (RadiusParams ⊕ (Fin k ⊕ Fin m)) ⊕ (Fin k ⊕ Fin 0)

private def leftConstVars {k m : ℕ} : VFParam ⊕ (Fin k ⊕ Fin m) → ConstVars k m :=
  Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr)

private def rightConstVars {k m : ℕ} : VFParam ⊕ (Fin k ⊕ Fin m) → ConstVars k m :=
  Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl)
    (Sum.elim (Sum.inr ∘ Sum.inl) (Sum.inl ∘ Sum.inr ∘ Sum.inr))

private def nonzeroFormula {α : Type} (i : α) : LRVpt.Formula α :=
  ∼ ((PtTerm.rv (Term.var i)).equal PtTerm.rvZero)

private def closeFormula (k m : ℕ) : LRVpt.Formula (ConstVars k m) :=
  Formula.iInf fun i : Fin k =>
    ∼ (PtTerm.le
      (PtTerm.rv (PtTerm.vfSub (Term.var (.inl (.inr (.inl i)))) (Term.var (.inr (.inl i)))))
      (PtTerm.rv (Term.var (.inl (.inl (.inr (.inl 0)))))))

private def constBody {k : ℕ} (c : VFCode 1 0 k) : LRVpt.Formula (ConstVars k c.m) :=
  let l := c.dom.relabel leftConstVars
  let r := c.dom.relabel rightConstVars
  (closeFormula k c.m).imp
    ((l.imp r) ⊓ ((r.imp l) ⊓
      l.imp (weightSpec c.form c.form leftConstVars rightConstVars PtTerm.rvOne)))

private def atRadius {k : ℕ} (c : VFCode 1 0 k) : LRVpt.Formula RadiusParams :=
  allT (allT (constBody c))

private def hasRadius {k : ℕ} (c : VFCode 1 0 k) : LRVpt.Formula VFParam :=
  exT (nonzeroFormula (.inr (.inl 0)) ⊓ atRadius c)

private theorem closeFormula_isQF (k m : ℕ) : (closeFormula k m).IsQF :=
  isQF_iInf _ fun _ => (BoundedFormula.IsAtomic.rel _ _).isQF.not

private theorem atRadius_downward {k : ℕ} (c : VFCode 1 0 k) (hc : c.IsQF) :
    Downward (atRadius c) := by
  unfold atRadius constBody
  let hl := isQF_relabel hc.1 (@leftConstVars k c.m)
  let hr := isQF_relabel hc.1 (@rightConstVars k c.m)
  exact ((Downward.imp_of_isQF (closeFormula_isQF k c.m)
    ((downward_of_isQF (hl.imp hr)).inf ((downward_of_isQF (hr.imp hl)).inf
      (Downward.imp_of_isQF hl (weightSpec_downward hc.2 hc.2 _ _ _))))).allT).allT

private theorem constBody_semantics {K : Type} [LRV.Structure K] {pt : K} {k : ℕ}
    (c : VFCode 1 0 k) (s : RadiusParams → K)
    (x x' : Fin k → K) (t : Fin c.m → K) :
    let v := Sum.elim (Sum.elim s (Sum.elim x t)) (Sum.elim x' Fin.elim0)
    Holds pt (constBody c) v ↔
      (Holds pt (closeFormula k c.m) v →
        (Holds pt c.dom (Sum.elim (s ∘ Sum.inl) (Sum.elim x t)) ↔
          Holds pt c.dom (Sum.elim (s ∘ Sum.inl) (Sum.elim x' t))) ∧
        (Holds pt c.dom (Sum.elim (s ∘ Sum.inl) (Sum.elim x t)) →
          Holds pt (weightSpec c.form c.form leftConstVars rightConstVars PtTerm.rvOne) v)) := by
  dsimp only
  let v := Sum.elim (Sum.elim s (Sum.elim x t)) (Sum.elim x' Fin.elim0)
  have hl : v ∘ leftConstVars = Sum.elim (s ∘ Sum.inl) (Sum.elim x t) := by
    funext i
    cases i <;> rfl
  have hr : v ∘ rightConstVars = Sum.elim (s ∘ Sum.inl) (Sum.elim x' t) := by
    funext i
    rcases i with i | (i | i) <;> rfl
  change Holds pt (constBody c) v ↔ _
  simp only [constBody, holds_imp, holds_inf, holds_relabel, hl, hr]
  tauto


private theorem holds_closeFormula {K : Type} [LRV.Structure K] {pt : K} {k m : ℕ}
    (s : RadiusParams → K) (x x' : Fin k → K) (t : Fin m → K) :
    Holds pt (closeFormula k m) (Sum.elim (Sum.elim s (Sum.elim x t)) (Sum.elim x' Fin.elim0)) ↔
      ∀ i, ¬iLe (iRv (iVFAdd (x i) (iVFNeg (x' i)))) (iRv (s (.inr (.inl 0)))) := by
  unfold closeFormula
  refine (Formula.realize_iInf (M := Pointed K pt)).trans ?_
  refine forall_congr' fun i => ?_
  change Holds pt (∼ _) _ ↔ _
  simp only [holds_not, holds_le, ptValue_rv, ptValue_vfSub, ptValue_var, Sum.elim_inl, Sum.elim_inr]

open ACVFQE.Models.ConcreteValued
open private holds_nonzeroRV from SpecializingHK.PaperI.Section4.Jacobian

private theorem local_nonzeroFormula (L : PointedLocalField) {α : Type} (a : α → L.K)
    (i : α) (x : L.carrier) (hx : a i = Sum.inl x) :
    Holds L.pt (nonzeroFormula i) a ↔ x ≠ 0 := by
  change Holds L.pt (nonzeroRV (PtTerm.rv (Term.var i))) a ↔ _
  rw [holds_nonzeroRV, realize_rv, Term.realize_var]
  change (iRv (a i) ≠ iRVZero) ↔ _
  rw [hx, rvMap_eq, rvZero_eq]
  by_cases hx0 : x = 0 <;> simp [RVCalc.rv, hx0]

private theorem local_atRadius {k : ℕ} (c : VFCode 1 0 k)
    (L : PointedLocalField) (e r : L.carrier)
    (h : Holds L.pt (atRadius c) (Sum.elim (L.assign ![e] Fin.elim0) (L.assign ![r] Fin.elim0)))
    (x x' : Fin k → L.carrier) (hx : ∀ i, vL L.carrier (x i - x' i) < vL L.carrier r)
    (t : Fin c.m → L.RV) :
    (x ∈ c.fibreL L ![e] Fin.elim0 t ↔ x' ∈ c.fibreL L ![e] Fin.elim0 t) ∧
    (x ∈ c.fibreL L ![e] Fin.elim0 t →
      c.formL L ![e] Fin.elim0 x t = c.formL L ![e] Fin.elim0 x' t) := by
  let s := Sum.elim (L.assign ![e] Fin.elim0) (L.assign ![r] Fin.elim0)
  let a := Sum.elim (Sum.elim s (L.assign x t)) (L.assign x' Fin.elim0)
  have ha : a =
      Sum.elim (Sum.elim s (Sum.elim (Sum.inl ∘ x) (Sum.inr ∘ t)))
        (Sum.elim (Sum.inl ∘ x') Fin.elim0) := by
    funext u
    rcases u with _ | j | j
    · rfl
    · rfl
    · exact j.elim0
  have hbody : Holds L.pt (constBody c) a := (SpecializingHK.PaperI.Section4.PointedLocalField.holds_allT L _ _).mp ((SpecializingHK.PaperI.Section4.PointedLocalField.holds_allT L _ _).mp h x t) x' Fin.elim0
  have hclose : Holds L.pt (closeFormula k c.m) a := by
    rw [ha]
    apply (holds_closeFormula (pt := L.pt) s (Sum.inl ∘ x) (Sum.inl ∘ x') (Sum.inr ∘ t)).mpr
    intro i
    change ¬ iLe (iRv (iVFAdd (Sum.inl (x i)) (iVFNeg (Sum.inl (x' i))))) (iRv (Sum.inl r))
    rw [vfNeg_eq, vfAdd_eq, rvMap_eq, rvMap_eq, le_inr, RVCalc.vrv_rv, RVCalc.vrv_rv, ← sub_eq_add_neg]
    exact not_le.mpr (hx i)
  have hc := (constBody_semantics (pt := L.pt) c s (Sum.inl ∘ x) (Sum.inl ∘ x') (Sum.inr ∘ t)).mp
    (ha ▸ hbody) (ha ▸ hclose)
  refine ⟨hc.1, fun hxmem => ?_⟩
  have hw := hc.2 hxmem
  have hj : PtTerm.rvOne.realize (M := Pointed L.K L.pt) a = Sum.inr (rvL L.carrier (1 : L.carrier)) := by
    change ptValue L.pt a PtTerm.rvOne = _
    rw [ptValue_rvOne, rvOne_eq]
    have hrv : rvL L.carrier (1 : L.carrier) = some 1 :=
      ACVFQE.Models.ConcreteValued.rv_one (vL L.carrier)
    exact congrArg (Sum.inr : L.RV → L.K) hrv.symm
  have he := (weightSpec_local L c.form c.form leftConstVars rightConstVars PtTerm.rvOne
    a 1 one_ne_zero hj (ha.symm ▸ hw)).2
  have hl : a ∘ leftConstVars = c.assignL L ![e] Fin.elim0 x t := by
    funext i
    rcases i with i | (i | i) <;> rfl
  have hr : a ∘ rightConstVars = c.assignL L ![e] Fin.elim0 x' t := by
    funext i
    rcases i with i | (i | i) <;> rfl
  rw [hl, hr, ordZ_one, Int.cast_zero, WithTop.coe_zero, add_zero] at he
  exact he

open private valueL_relabel from SpecializingHK.PaperIII.Section3.Fn

private theorem paramFibreCode_volL_congr {n k : ℕ} (c : VFCode 1 0 (n + k)) (hc : c.IsQF)
    (L : PointedLocalField) (e r : L.carrier)
    (h : Holds L.pt (atRadius c) (Sum.elim (L.assign ![e] Fin.elim0) (L.assign ![r] Fin.elim0)))
    (x x' : Fin n → L.carrier) (hx : ∀ i, vL L.carrier (x i - x' i) < vL L.carrier r)
    (hr : r ≠ 0) :
    (paramFibreCode c).volL L (Fin.append ![e] x) Fin.elim0 =
      (paramFibreCode c).volL L (Fin.append ![e] x') Fin.elim0 := by
  unfold VFCode.volL
  apply tsum_congr
  intro t
  have assignFibre (u : Fin n → L.carrier) (y : Fin k → L.carrier) :
      (paramFibreCode c).assignL L (Fin.append ![e] u) Fin.elim0 y t ∘
        paramFibreVars 1 n k c.m = c.assignL L ![e] Fin.elim0 (Fin.append u y) t := by
    funext v
    rcases v with (i | i) | (i | i)
    · simp [VFCode.assignL, paramFibreVars, PointedLocalField.assign, mixedAssign]
    · exact i.elim0
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
        simp [VFCode.assignL, paramFibreVars, PointedLocalField.assign, mixedAssign]
    · rfl
  have hb (y : Fin k → L.carrier) :=
    local_atRadius c L e r h (Fin.append x y) (Fin.append x' y) (fun i => by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [Fin.append_left] using hx j
      · simp only [Fin.append_right, sub_self, map_zero]
        exact lt_of_le_of_ne zero_le (Ne.symm ((Valuation.ne_zero_iff _).mpr hr))) t
  have hm (u : Fin n → L.carrier) (y : Fin k → L.carrier) :
      y ∈ (paramFibreCode c).fibreL L (Fin.append ![e] u) Fin.elim0 t ↔
        Fin.append u y ∈ c.fibreL L ![e] Fin.elim0 t := by
    change (c.dom.relabel (paramFibreVars 1 n k c.m)).Realize (M := Pointed L.K L.pt)
        ((paramFibreCode c).assignL L (Fin.append ![e] u) Fin.elim0 y t) ↔ _
    rw [Formula.realize_relabel, assignFibre]
    rfl
  have hset : (paramFibreCode c).fibreL L (Fin.append ![e] x) Fin.elim0 t =
      (paramFibreCode c).fibreL L (Fin.append ![e] x') Fin.elim0 t :=
    Set.ext fun y => (hm x y).trans ((hb y).1.trans (hm x' y).symm)
  rw [hset]
  apply setLIntegral_congr_fun
  · exact borel L (paramFibreCode c).dom
      (hc.1.relabel (Sum.inl ∘ paramFibreVars 1 n k c.m)) _ _ _
  · intro y hy
    have hform (u : Fin n → L.carrier) :
        (paramFibreCode c).formL L (Fin.append ![e] u) Fin.elim0 y t =
          c.formL L ![e] Fin.elim0 (Fin.append u y) t := by
      change ∑ i, ((c.form.pres i).relabel (paramFibreVars 1 n k c.m)).valueL L
        ((paramFibreCode c).assignL L (Fin.append ![e] u) Fin.elim0 y t) =
          ∑ i, (c.form.pres i).valueL L (c.assignL L ![e] Fin.elim0 (Fin.append u y) t)
      simp_rw [valueL_relabel, assignFibre]
    dsimp only
    rw [hform, hform, (hb y).2 ((hm x y).mp (hset.symm ▸ hy))]


open DiamondIntegral.Section3
open SpecialTransformations.Section3 SpecialTransformations.Section4
open private modelTuple realize_rvOne modelRV from SpecializingHK.PaperI.Section4.Jacobian

private theorem model_nonzeroFormula {M α : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (pt : M) (a : α → M) (i : α) (x : VF M) (hx : a i = x.val) :
    Holds pt (nonzeroFormula i) a ↔ x ≠ 0 := by
  change Holds pt (nonzeroRV (PtTerm.rv (Term.var i))) a ↔ _
  rw [holds_nonzeroRV, realize_rv, Term.realize_var]
  change (iRv (a i) ≠ iRVZero) ↔ _
  rw [hx]
  exact not_congr (CanonicalRV.encodedRv_zero_iff x)

private theorem ambient_atRadius {k : ℕ} (c : VFCode 1 0 k) (R : HenRealization)
    (e : VF R.M) (X : DiamondCategory.VFObject (R.S.base : Set R.M) k)
    (hX : c.Realizes R (vfAssign ![e])
      (Corollary727.forgetMVF R.S.toGammaGroundContext R.hc X)) :
    ∃ r : VF R.M, r ≠ 0 ∧ r.val ∈ R.S.base ∧
      Holds R.ϖ (atRadius c) (Sum.elim (vfAssign ![e]) (vfAssign ![r])) := by
  let S := fourierSetting R.hc R.S
  obtain ⟨δ, hδ, -, hclose⟩ := obj_uniform_radius (S := S) X
  obtain ⟨r, hr, hrS, _, hrv⟩ := S.exists_point_above δ hδ
  refine ⟨r, hr, hrS, ?_⟩
  let s := Sum.elim (vfAssign ![e]) (vfAssign ![r])
  refine (holds_allT R.ϖ _ s).mpr (fun u hu => (holds_allT R.ϖ _ _).mpr (fun u' hu' => ?_))
  let x := (modelTuple R.M k c.m).symm ⟨u, hu⟩
  let x' := (modelTuple R.M k 0).symm ⟨u', hu'⟩
  have hxu : mixedValues x = u := congrArg Subtype.val
    ((modelTuple R.M k c.m).apply_symm_apply ⟨u, hu⟩)
  have hxu' : mixedValues x' = u' := congrArg Subtype.val
    ((modelTuple R.M k 0).apply_symm_apply ⟨u', hu'⟩)
  rw [← hxu, ← hxu']
  let a := Sum.elim (Sum.elim s (mixedValues x)) (mixedValues x')
  change Holds R.ϖ (constBody c) a
  have h00 : a = Sum.elim (Sum.elim s (Sum.elim (fun i => (x.1 i).val) (fun i => (x.2 i).val)))
      (Sum.elim (fun i => (x'.1 i).val) Fin.elim0) := by
    funext i
    rcases i with i | (i | i)
    · rfl
    · rfl
    · exact i.elim0
  rw [h00]
  refine (constBody_semantics c s _ _ _).mpr (fun hx => ?_)
  have hrad : Congruent (fun _ => δ) x.1 x'.1 := fun i => by
    have hi := (holds_closeFormula (pt := R.ϖ) s (fun i => (x.1 i).val)
      (fun i => (x'.1 i).val) (fun i => (x.2 i).val)).mp hx i
    change ¬ iLe (iRv ((x.1 i - x'.1 i).val)) (iRv r.val) at hi
    exact hrv.trans ((vlt_iff r _).mpr ((FourierSection4.Bdd.v_lt_iff_not_iLe _ _).mpr hi))
  let t := fun i => x.2 (Fin.cast hX.arity i)
  have hforms := hclose x.1 x'.1 hrad t
  let v := Sum.elim (Sum.elim s (Sum.elim (fun i => (x.1 i).val) (fun i => (x.2 i).val)))
      (Sum.elim (fun i => (x'.1 i).val) Fin.elim0)
  have hs : s ∘ Sum.inl = vfAssign ![e] := rfl
  have hl : v ∘ leftConstVars = Sum.elim (vfAssign ![e]) (mixedValues x) := by
    funext i
    rcases i with i | (i | i) <;> rfl
  have hright : v ∘ rightConstVars =
      Sum.elim (vfAssign ![e]) (mixedValues (x'.1, x.2)) := by
    funext i
    rcases i with i | (i | i) <;> rfl
  have hleftDOM (x₀ : Fin k → VF R.M) :
      Holds R.ϖ c.dom (Sum.elim (vfAssign ![e]) (mixedValues (x₀, x.2))) ↔
        (x₀, t) ∈ X.carrier.carrier := (hX.dom x₀ x.2).symm
  refine ⟨(hleftDOM x.1).trans (hforms.1.trans (hleftDOM x'.1).symm), fun hdom => ?_⟩
  let hxL := (hleftDOM x.1).mp hdom
  let hxR := hforms.1.mp hxL
  let W := Corollary727.forgetMVF R.S.toGammaGroundContext R.hc X
  obtain ⟨u1, g1, hf1, hp1, he1⟩ := ambientForm R _ W hX ⟨(x.1, t), hxL⟩
  obtain ⟨u2, g2, hf2, hp2, he2⟩ := ambientForm R _ W hX ⟨(x'.1, t), hxR⟩
  have ht (i : Fin c.m) : t (Fin.cast hX.arity.symm i) = x.2 i := by
    dsimp [t]
  have hω : gammaGroundFormValue W.form ⟨(x.1, t), hxL⟩ =
      gammaGroundFormValue W.form ⟨(x'.1, t), hxR⟩ := hforms.2 hxL hxR
  have hj : PtTerm.rvOne.realize (M := Pointed R.M R.ϖ) v = (CanonicalRV.encodedRv (1 : VF R.M)).val := by
    exact (realize_rvOne (modelRV R.M) R.ϖ v).trans (by
      change (1 : CanonicalRV.RVSort R.M).val = _
      rw [RVOperations.rv_one])
  refine weightSpec_model R.ϖ c.form c.form leftConstVars rightConstVars PtTerm.rvOne v 1 hj u1 u2
    ?_ ?_ g1 g2 hp1 hp2 ?_
  · rw [hl]
    change FormWitness R.ϖ c.form
      (Sum.elim (vfAssign ![e]) (Sum.elim (fun i => (x.1 i).val) (fun i => (x.2 i).val))) Subtype.val u1
    simpa only [ht] using hf1
  · rw [hright]
    change FormWitness R.ϖ c.form
      (Sum.elim (vfAssign ![e]) (Sum.elim (fun i => (x'.1 i).val) (fun i => (x.2 i).val))) Subtype.val u2
    simpa only [ht] using hf2
  · rw [map_one, mul_one, ← he1, ← he2, hω]

open private holds_qf_embedding isHenselian_range_of_hen00
  from SpecializingHK.PaperIII.Section3.Bridge

private theorem nonzeroFormula_isQF {α : Type} (i : α) : (nonzeroFormula i).IsQF :=
  (BoundedFormula.IsAtomic.equal _ _).isQF.not

private theorem eventually_code_radius {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
    (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
    {k : ℕ} (c : VFCode 1 0 k) (hcq : c.IsQF)
    (hX : ∀ (e : VF M) (_he : e ≠ 0) (B : GammaGroundContext M),
      ((FourierSection5.Bdd.sbox (fourierSetting hc S) e).C.base : Set M) ⊆ (B.real : Set M) →
      ∃ X : DiamondCategory.VFObject (B.real : Set M) k,
        c.RealizesIn hc B.base ϖ (vfAssign ![e]) (Corollary727.forgetMVF B hc X)) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ e : L.carrier, e ≠ 0 →
      ∃ r : L.carrier, r ≠ 0 ∧ Holds L.pt (atRadius c)
        (Sum.elim (L.assign ![e] Fin.elim0) (L.assign ![r] Fin.elim0)) := by
  let β : LRVpt.Formula VFParam := nonzeroFormula (.inl 0)
  let P : LocalProperty 1 0 := fun L u v =>
    ∃ r : L.carrier, r ≠ 0 ∧ Holds L.pt (atRadius c)
      (Sum.elim (L.assign u v) (L.assign ![r] Fin.elim0))
  obtain ⟨N, hN⟩ := certified_eventually P β (by
    intro K _ ϖK hK _ s hs hβs
    obtain ⟨K₀, _, ϖ₀, eK, s₀, hcount, hK₀, _, heKs, heKform⟩ :=
      exists_countable_elementary ϖK hK s
    have : Countable K₀ := hcount
    have hβ₀ : Holds ϖ₀ β s₀ := (heKform β s₀).mpr (heKs.symm ▸ hβs)
    have hVF (b : K₀) : Holds ϖ₀ (PtTerm.isVF (.var ())) (fun _ : Unit => b) ↔ iVF b :=
      Formula.realize_rel₁ (L := LRVpt) (M := Pointed K₀ ϖ₀)
        (R := Sum.inl Rel.memVF) (t := Term.var ())
    have hVFK (b : K) : Holds ϖK (PtTerm.isVF (.var ())) (fun _ : Unit => b) ↔ iVF b :=
      Formula.realize_rel₁ (L := LRVpt) (M := Pointed K ϖK)
        (R := Sum.inl Rel.memVF) (t := Term.var ())
    have hvf : iVF (s₀ (.inl 0)) := (hVF _).mp ((heKform _ _).mpr
      ((hVFK _).mpr (show iVF (eK (s₀ (.inl 0))) from by change iVF ((eK ∘ s₀) (.inl 0)); rw [heKs]; exact hs.1 0)))
    obtain ⟨f, hfϖ⟩ := exists_embedding_ambient ϖ hU S.uncountable S.saturated ϖ₀ hK₀
    let B : LRV.Substructure M := f.toHom.range
    have hB := isHenselian_range_of_hen00 ((modelsTheory_HEN0_iff ϖ₀).mp hK₀).1 f
    have hsmall : Cardinal.mk B < S.κ := by
      have hcard : Cardinal.mk B = Cardinal.mk K₀ := Cardinal.mk_congr f.equivRange.toEquiv.symm
      rw [hcard]
      exact (Cardinal.mk_le_aleph0_iff.mpr hcount).trans_lt S.uncountable
    let S₀ : PaperBase M := SpecializingHK.PaperI.Section3.PaperBase.ofHenselian hc S.model00
      S.κ S.uncountable S.saturated S.homogeneous B hsmall hB
    let R : HenRealization :=
      { M := M, hc := hc, S := S₀, hens := hB, ϖ := ϖ, mem := ⟨ϖ₀, hfϖ⟩
        point := ((modelsTheory_ACVFpt_iff ϖ).mp hU).2.2
        charZero := inferInstance, G := ModelValueGroup M, hv := modelValued_compatible }
    let e₀ : K₀ ≃[LRV] R.base := f.equivRange
    let e : VF M := ⟨f (s₀ (.inl 0)), (map_iVF f _).mpr hvf⟩
    have hs₀ : f ∘ s₀ = vfAssign ![e] := by
      funext i
      rcases i with i | i
      · rw [Subsingleton.elim i 0]; rfl
      · exact i.elim0
    have he : e ≠ 0 := by
      have hb : Holds ϖ β (f ∘ s₀) :=
        (holds_qf_embedding f hfϖ (nonzeroFormula_isQF (α := VFParam) (.inl 0)) s₀).mpr hβ₀
      rw [hs₀] at hb
      exact (model_nonzeroFormula ϖ (vfAssign ![e]) (.inl 0) e rfl).mp hb
    have hsub : (S.base : Set M) ⊆ R.S.base := by
      rw [hS]
      exact R.dcl_point_le
    have heB : e.val ∈ (R.S.base : Set M) := ⟨s₀ (.inl 0), rfl⟩
    have hb := FourierSection5.Bdd.sbox_le (S := fourierSetting hc S) (T := fourierSetting R.hc R.S) hsub heB
    obtain ⟨X, hreal⟩ := hX e he R.S.toGammaGroundContext hb
    obtain ⟨r, hr, hrB, hrad⟩ := ambient_atRadius c R e X hreal
    let a := e₀ ∘ s₀
    let u : VFParam → R.base := Sum.elim (fun _ => ⟨r.val, hrB⟩) Fin.elim0
    have had : Subtype.val ∘ a = vfAssign ![e] := hs₀
    have hud : Subtype.val ∘ u = vfAssign ![r] := by
      funext i
      rcases i with i | i
      · rw [Subsingleton.elim i 0]; rfl
      · exact i.elim0
    have hassign : Subtype.val ∘ Sum.elim a u = Sum.elim (vfAssign ![e]) (vfAssign ![r]) := by
      funext i
      rcases i with i | i
      · exact congrFun had i
      · exact congrFun hud i
    have hsoru : IsSorted u :=
      ⟨fun _ => (map_iVF R.S.base.subtype _).mp r.property, fun i => i.elim0⟩
    have hbody : Holds R.basePt (hasRadius c) a := by
      refine (holds_exT R.basePt _ a).mpr ⟨u, hsoru, holds_inf.mpr ⟨?_, ?_⟩⟩
      · apply R.holds_base_of_downward (downward_of_isQF (nonzeroFormula_isQF _))
        rw [hassign]
        exact (model_nonzeroFormula R.ϖ (Sum.elim (vfAssign ![e]) (vfAssign ![r]))
          (.inr (.inl 0)) r rfl).mpr hr
      · apply R.holds_base_of_downward (atRadius_downward c hcq)
        rw [hassign]
        exact hrad
    have he₀ϖ : e₀ ϖ₀ = R.basePt := Subtype.ext ((Embedding.equivRange_apply f ϖ₀).trans hfϖ)
    have hΘ : Holds ϖ₀ (hasRadius c) s₀ := (holds_equiv e₀ _ s₀).mp (he₀ϖ.symm ▸ hbody)
    refine ⟨hasRadius c, ?_, heKs ▸ (heKform _ _).mp hΘ⟩
    intro L b d h
    obtain ⟨r, z, hr⟩ := (SpecializingHK.PaperI.Section4.PointedLocalField.holds_exT L _ _).mp h
    obtain ⟨h0, hc⟩ := holds_inf.mp hr
    have hr' : r 0 ≠ 0 := (local_nonzeroFormula L (Sum.elim (L.assign b d) (L.assign r z))
      (.inr (.inl 0)) (r 0) rfl).mp h0
    have hv : r = ![r 0] := funext fun i => by rw [Subsingleton.elim i 0]; rfl
    have hz : z = Fin.elim0 := funext fun i => i.elim0
    exact ⟨r 0, hr', hv ▸ hz ▸ hc⟩)
  refine ⟨N, fun L hL e he => hN L hL ![e] Fin.elim0 ?_⟩
  exact (local_nonzeroFormula L (L.assign ![e] Fin.elim0) (.inl 0) e rfl).mpr he


private theorem uniform_loc_constancy {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
    (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
    {n : ℕ} (h : FourierSection5.Bdd.AlmostInt (fourierSetting hc S) n)
    (H : KCCFamily 1 n) (hH : UniformAlmostInt hc ϖ S h H) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ (e : L.carrier), e ≠ 0 →
      ∃ r : L.carrier, r ≠ 0 ∧ ∀ (ψ : AddChar L.carrier ℂ) (x x' : Fin n → L.carrier),
        (∀ i, vL L.carrier (x i - x' i) < vL L.carrier r) →
        H.loc L ψ ![e] x = H.loc L ψ ![e] x' := by
  have hN (i : Fin H.r) := eventually_code_radius hc ϖ hU S hS (H.code i) (H.qf i) (by
    intro e he B hB
    obtain ⟨X, F, _, _, hX⟩ := hH e he
    exact ⟨Bounded.extObj hB (X i), hX i B hB⟩)
  choose N hN using hN
  refine ⟨Finset.univ.sup N, fun L hL e he => ?_⟩
  have hi (i : Fin H.r) := hN i L
    ((Finset.le_sup (f := N) (Finset.mem_univ i)).trans_lt hL) e he
  choose r hr using hi
  let R : Option (Fin H.r) → L.carrier := fun i => i.elim 1 r
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ
    (fun j => vL L.carrier (R j)) ⟨none, Finset.mem_univ _⟩
  have hR : R j ≠ 0 := by cases j with
    | none => exact one_ne_zero
    | some i => exact (hr i).1
  refine ⟨R j, hR, fun ψ x x' hx => ?_⟩
  unfold KCCFamily.loc
  congr 1
  funext d
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  have hrj : vL L.carrier (R j) ≤ vL L.carrier (r i) := hj (some i) (Finset.mem_univ _)
  have hab (j : Fin (1 + n)) :
      vL L.carrier (Fin.append ![Quotient.out d] x j - Fin.append ![Quotient.out d] x' j) <
        vL L.carrier (r i) := by
    refine Fin.addCases (fun d => ?_) (fun a => ?_) j
    · simp only [Fin.append_left, sub_self, map_zero]
      exact lt_of_le_of_ne zero_le (Ne.symm ((Valuation.ne_zero_iff _).mpr (hr i).1))
    · simpa only [Fin.append_right] using (hx a).trans_le hrj
  rw [paramFibreCode_volL_congr _ (H.qf i) L e (r i) (hr i).2 _ _ hab (hr i).1]

end UniformCodeConstancy

section UniformGluing

open scoped Topology
open SpecializingHK.PaperII.Section5 (fracIdeal isOpen_fracIdeal)
open private isOpen_cube mem_cube_self from SpecializingHK.PaperII.Section5.Schwartz

private theorem exists_inBoxL {L : PointedLocalField} {n : ℕ} (x : Fin n → L.carrier) :
    ∃ e : L.carrier, e ≠ 0 ∧ InBoxL e x := by
  let γ : ℤ := -(∑ i : Fin n, max (-(ordZ L.carrier (x i))) 0)
  obtain ⟨e, he, heγ⟩ := ordZ_surjective (L := L.carrier) γ
  refine ⟨e, he, fun i => ?_⟩
  rw [ord_of_ne_zero he, heγ]
  by_cases hi : x i = 0
  · simp [hi]
  · rw [ord_of_ne_zero hi, WithTop.coe_le_coe]
    have hsum : max (-(ordZ L.carrier (x i))) 0 ≤
        ∑ j : Fin n, max (-(ordZ L.carrier (x j))) 0 :=
      Finset.single_le_sum (fun j _ => le_max_right (-(ordZ L.carrier (x j))) 0) (Finset.mem_univ i)
    have hmax := le_max_left (-(ordZ L.carrier (x i))) 0
    dsimp [γ]
    omega

private theorem isOpen_inBoxL {L : PointedLocalField} {n : ℕ} {e : L.carrier} (he : e ≠ 0) :
    IsOpen {x : Fin n → L.carrier | InBoxL e x} := by
  have hset : {x : Fin n → L.carrier | InBoxL e x} =
      Set.pi Set.univ (fun _ : Fin n => fracIdeal L.carrier (ordZ L.carrier e)) := by
    ext x
    simp [Set.mem_pi, InBoxL, fracIdeal, ord_of_ne_zero he]
  rw [hset]
  exact isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_fracIdeal L.carrier _)

private theorem glue_inBoxL {L : PointedLocalField} {n : ℕ} (f : L.carrier → (Fin n → L.carrier) → ℂ)
    (hcompat : ∀ (e e' : L.carrier) (x : Fin n → L.carrier),
      e ≠ 0 → e' ≠ 0 → InBoxL e x → InBoxL e' x → f e x = f e' x)
    (hloc : ∀ (e : L.carrier), e ≠ 0 → ∃ r : L.carrier, r ≠ 0 ∧
      ∀ (x y : Fin n → L.carrier), InBoxL e x → InBoxL e y →
        (∀ i, vL L.carrier (x i - y i) < vL L.carrier r) → f e x = f e y) :
    ∃ hL : (Fin n → L.carrier) → ℂ, IsLocallyConstant hL ∧
      ∀ (e : L.carrier) (x : Fin n → L.carrier), e ≠ 0 → InBoxL e x → hL x = f e x := by
  choose e he hbox using fun x : Fin n → L.carrier => exists_inBoxL x
  let hL (x : Fin n → L.carrier) : ℂ := f (e x) x
  have hagree (e' : L.carrier) (x : Fin n → L.carrier) (hne : e' ≠ 0) (hx : InBoxL e' x) :
      hL x = f e' x := hcompat (e x) e' x (he x) hne (hbox x) hx
  refine ⟨hL, ?_, hagree⟩
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hb : ∀ᶠ y in 𝓝 x, InBoxL (e x) y :=
    (isOpen_inBoxL (he x)).mem_nhds (hbox x)
  obtain ⟨r, hr, hrad⟩ := hloc (e x) (he x)
  have hc : ∀ᶠ y in 𝓝 x, y ∈ cube L.carrier x (ordZ L.carrier r) :=
    (isOpen_cube L.carrier _ _).mem_nhds (mem_cube_self L.carrier _ _)
  filter_upwards [hb, hc] with y hy hy'
  refine (hagree (e x) y (he x) hy).trans (hrad y x hy (hbox x) (fun i => ?_))
  by_cases hzero : y i - x i = 0
  · rw [hzero, map_zero]
    exact zero_lt_iff.mpr ((vL L.carrier).ne_zero_iff.mpr hr)
  · apply (vL_lt_iff hzero hr).mpr
    have hi := hy' i
    rw [ord_of_ne_zero hzero, WithTop.coe_lt_coe] at hi
    exact hi


end UniformGluing

section UniformDistAndOps

open SpecializingHK.PaperIII.Section3.UniformAux
open SpecializingHK.PaperII.Section5 (dot)
open SpecializingHK.PaperII.Section5.CertificateCodes
open FourierSection4.Bdd FourierSection5.Bdd
open ACVFQE.Models.ConcreteValued (rvMap_eq rvZero_eq rvOne_eq le_inr vfNeg_eq vfAdd_eq value_one)
open private holds_and holds_not holds_iInf holds_le holds_eq holds_rvEqZero holds_radius
  ptValue ptValue_rv ptValue_var ptValue_vfSub ptValue_rvOne
  from SpecializingHK.PaperI.Section4.Transfer
open private isQF_iInf from SpecializingHK.PaperI.Section4.Guards
open private isHenselian_range_of_hen00 holds_qf_embedding map_iRV map_iRv map_iLe
  from SpecializingHK.PaperIII.Section3.Bridge
open private isSorted_assign from SpecializingHK.PaperI.Section4.Compactness
open private cube_subset_of_mem_of_le from SpecializingHK.PaperII.Section5.Schwartz

private theorem auxParamFibreCode_eq {p m k : ℕ} (c : VFCode p 0 (m + k)) :
    auxParamFibreCode c = paramFibreCode c := rfl

section SupportAndFiniteness

private theorem certifiedAt_familyFibreSupport_bound (R : HenRealization) {p n k : ℕ}
    (a : Fin p → VF R.M) (ha : ∀ j, (a j).val ∈ R.S.base)
    (X : DiamondCategory.VFObject (R.S.base : Set R.M) ((1 + n) + k)) (c : VFCode p 0 ((1 + n) + k))
    (hcq : c.IsQF) (hcX : c.Realizes R (vfAssign a)
      (Corollary727.forgetMVF R.S.toGammaGroundContext R.hc X)) :
    CertifiedAt (fun L m (_ : Fin 0 → L.RV) =>
      ∃ u : L.carrier, ∀ (b : Fin n → L.carrier) (d : L.carrier),
        ¬ vL L.carrier d ≤ vL L.carrier u →
          ((paramFibreCode c).volL L (Fin.append m (Fin.append ![d] b)) Fin.elim0).toReal = 0)
      R.basePt (vfBaseAssign R.S.base a ha) := by
  refine ⟨familySupportFormula c, ?_, ?_⟩
  · intro L m z hz
    obtain ⟨u, hsort, hu⟩ := (familySupportFormula_holds c (L.assign m z)).mp hz
    obtain ⟨u, rfl⟩ := ACVFQE.Models.ConcreteValued.of_vf (vL L.carrier) _ hsort
    refine ⟨u, fun b d hdb => ?_⟩
    have hvol : (paramFibreCode c).volL L (Fin.append m (Fin.append ![d] b)) Fin.elim0 = 0 := by
      rw [VFCode.volL]
      trans ∑' _ : Fin c.m → L.RV, (0 : ℝ≥0∞)
      · apply tsum_congr
        intro t
        have hset : (paramFibreCode c).fibreL L (Fin.append m (Fin.append ![d] b)) Fin.elim0 t = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro x hx
          let v := L.assign (Fin.append (Fin.append ![d] b) x) t
          have hv : IsSorted v := isSorted_assign L _ _
          have hx' : Holds L.pt c.dom (Sum.elim (L.assign m z) v) := by
            change Holds L.pt (c.dom.relabel (paramFibreVars p (1 + n) k c.m)) _ at hx
            rw [AffineAux.holds_relabel] at hx
            have he :
                (paramFibreCode c).assignL L (Fin.append m (Fin.append ![d] b)) Fin.elim0 x t ∘
                  paramFibreVars p (1 + n) k c.m = Sum.elim (L.assign m z) v := by
              funext i
              rcases i with (i | i) | (i | i)
              · simp [paramFibreVars, VFCode.assignL, PointedLocalField.assign, mixedAssign]
              · exact i.elim0
              · refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
                  simp [paramFibreVars, VFCode.assignL, PointedLocalField.assign, mixedAssign, v]
              · rfl
            rwa [he] at hx
          have hb := hu v hv hx'
          have hv₀ : v (Sum.inl 0) = Sum.inl d := by
            change Sum.inl ((Fin.append (Fin.append ![d] b) x) 0) = Sum.inl d
            rw [show (0 : Fin ((1 + n) + k)) = Fin.castAdd k (Fin.castAdd n (0 : Fin 1)) from rfl,
              Fin.append_left, Fin.append_left]
            rfl
          rw [hv₀] at hb
          change iLe (iRv (Sum.inl u)) (iRv (Sum.inl d)) at hb
          rw [rvMap_eq, rvMap_eq, le_inr, RVCalc.vrv_rv, RVCalc.vrv_rv] at hb
          exact hdb hb
        rw [hset, MeasureTheory.setLIntegral_empty]
      · simp
    rw [hvol, ENNReal.toReal_zero]
  · obtain ⟨u, hu, huX⟩ := exists_vf_lowerBound R X
    refine (familySupportFormula_holds c _).mpr ⟨⟨u.val, hu⟩,
      (map_iVF R.S.base.subtype _).mp u.property, fun v hv hd => ?_⟩
    let x : Fin ((1 + n) + k) → VF R.M := fun i =>
      ⟨(v (Sum.inl i)).val, (map_iVF R.S.base.subtype _).mpr (hv.1 i)⟩
    let t : Fin c.m → DiamondIntegral.Section2.RVInfinity R.M := fun j =>
      ⟨(v (Sum.inr j)).val, (map_iRV R.S.base.subtype _).mpr (hv.2 j)⟩
    have hd' := (holds_qf_embedding R.S.base.subtype
      (show R.S.base.subtype R.basePt = R.ϖ from rfl) hcq.1 _).mpr hd
    have he : R.S.base.subtype ∘ Sum.elim (vfBaseAssign R.S.base a ha) v =
        Sum.elim (vfAssign a) (Sum.elim (fun i => (x i).val) (fun i => (t i).val)) := by
      funext j
      rcases j with (j | j) | (j | j)
      · rfl
      · exact j.elim0
      · rfl
      · rfl
    rw [he] at hd'
    have hx := (hcX.dom x t).mpr hd'
    have hval := (Bounded.VExpr.le_iff_iLe _ _).mp (huX _ hx 0)
    apply (map_iLe R.S.base.subtype _ _).mp
    rw [map_iRv, map_iRv]
    exact hval

private theorem familyFibreSupport_bound_eventually {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
    (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
    {p n k : ℕ} (β : LRVpt.Formula (Fin p ⊕ Fin 0)) (hβ : β.IsQF)
    (c : VFCode p 0 ((1 + n) + k)) (hcq : c.IsQF)
    (hX : ∀ (b : Fin p → VF M), Holds ϖ β (vfAssign b) →
      ∀ (V : PaperBase M), S.base ≤ V.base → (∀ j, (b j).val ∈ V.base) →
      ∃ X : DiamondCategory.VFObject (V.base : Set M) ((1 + n) + k),
        c.RealizesIn hc V.toGammaGroundContext.base ϖ (vfAssign b)
          (Corollary727.forgetMVF V.toGammaGroundContext hc X)) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ a : Fin p → L.carrier,
      L.HoldsAt β a Fin.elim0 →
      ∃ u : L.carrier, ∀ (b : Fin n → L.carrier) (d : L.carrier),
        ¬ vL L.carrier d ≤ vL L.carrier u →
          ((paramFibreCode c).volL L (Fin.append a (Fin.append ![d] b)) Fin.elim0).toReal = 0 := by
  have h := certified_eventually (fun L a (_ : Fin 0 → L.RV) =>
    ∃ u : L.carrier, ∀ (b : Fin n → L.carrier) (d : L.carrier),
      ¬ vL L.carrier d ≤ vL L.carrier u →
        ((paramFibreCode c).volL L (Fin.append a (Fin.append ![d] b)) Fin.elim0).toReal = 0)
    β (fun K _ ϖK hK _ s hs hβs => by
      obtain ⟨K₀, _, ϖ₀, eK, s₀, hcnt, hK₀, _, heKs, heKform⟩ :=
        exists_countable_elementary ϖK hK s
      have : Countable K₀ := hcnt
      have hβ₀ : Holds ϖ₀ β s₀ := (heKform β s₀).mpr (heKs.symm ▸ hβs)
      have hs₀ : IsSorted s₀ := by
        refine ⟨fun i => ?_, fun j => j.elim0⟩
        have h1 : Holds ϖ₀ (PtTerm.isVF (Term.var ())) (fun _ : Unit => s₀ (Sum.inl i)) ↔
            iVF (s₀ (Sum.inl i)) :=
          Formula.realize_rel₁ (L := LRVpt) (M := Pointed K₀ ϖ₀)
            (R := Sum.inl Rel.memVF) (t := Term.var ()) (v := fun _ : Unit => s₀ (Sum.inl i))
        have h2 : Holds ϖK (PtTerm.isVF (Term.var ())) (eK ∘ fun _ : Unit => s₀ (Sum.inl i)) ↔
            iVF (eK (s₀ (Sum.inl i))) :=
          Formula.realize_rel₁ (L := LRVpt) (M := Pointed K ϖK)
            (R := Sum.inl Rel.memVF) (t := Term.var ())
            (v := eK ∘ fun _ : Unit => s₀ (Sum.inl i))
        have hi : iVF (eK (s₀ (Sum.inl i))) := by
          simpa only [← heKs, Function.comp_apply] using hs.1 i
        exact h1.mp ((heKform (PtTerm.isVF (Term.var ())) _).mpr (h2.mpr hi))
      obtain ⟨f, hfϖ⟩ := exists_embedding_ambient ϖ hU S.uncountable S.saturated ϖ₀ hK₀
      let N₀ : LRV.Substructure M := f.toHom.range
      have hhensN₀ : SpecializingHK.PaperI.Section3.IsHenselian N₀ :=
        isHenselian_range_of_hen00 ((modelsTheory_HEN0_iff ϖ₀).mp hK₀).1 f
      have hsmallN₀ : Cardinal.mk N₀ < S.κ := by
        have hcard : Cardinal.mk N₀ = Cardinal.mk K₀ :=
          Cardinal.mk_congr f.equivRange.toEquiv.symm
        rw [hcard]
        exact (Cardinal.mk_le_aleph0_iff.mpr hcnt).trans_lt S.uncountable
      let S₀ : PaperBase M :=
        SpecializingHK.PaperI.Section3.PaperBase.ofHenselian hc S.model00 S.κ S.uncountable
          S.saturated S.homogeneous N₀ hsmallN₀ hhensN₀
      let R₀ : HenRealization :=
        { M := M, hc := hc, S := S₀, hens := hhensN₀, ϖ := ϖ, mem := ⟨ϖ₀, hfϖ⟩,
          point := ((modelsTheory_ACVFpt_iff ϖ).mp hU).2.2, charZero := inferInstance,
          G := ModelValueGroup M, hv := modelValued_compatible }
      let e₀ : K₀ ≃[LRV] R₀.base := f.equivRange
      have he₀ϖ : e₀ ϖ₀ = R₀.basePt :=
        Subtype.ext ((Embedding.equivRange_apply f ϖ₀).trans hfϖ)
      let sN₀ : Fin p ⊕ Fin 0 → R₀.base := e₀ ∘ s₀
      let b : Fin p → VF M := fun j => ⟨f (s₀ (Sum.inl j)), (map_iVF f _).mpr (hs₀.1 j)⟩
      have hfvf : f ∘ s₀ = vfAssign b := by
        funext u; cases u with | inl j => rfl | inr j => exact j.elim0
      have hβb : Holds ϖ β (vfAssign b) := by
        rw [← hfvf]; exact (holds_qf_embedding f hfϖ hβ s₀).mpr hβ₀
      have hB : S.base ≤ R₀.S.base := by rw [hS]; exact R₀.dcl_point_le
      have hb (j : Fin p) : (b j).val ∈ R₀.S.base := ⟨s₀ (Sum.inl j), rfl⟩
      obtain ⟨X, hcX⟩ := hX b hβb R₀.S hB hb
      have hsN₀' : vfBaseAssign R₀.S.base b hb = sN₀ := by
        funext j; cases j with | inl j => rfl | inr j => exact j.elim0
      obtain ⟨Θ, hcertΘ, hΘN₀⟩ := hsN₀' ▸ certifiedAt_familyFibreSupport_bound R₀ b hb X c hcq hcX
      have hΘ₀ : Holds ϖ₀ Θ s₀ := (holds_equiv e₀ Θ s₀).mp (he₀ϖ.symm ▸ hΘN₀)
      have hΘK : Holds ϖK Θ s := by rw [← heKs]; exact (heKform Θ s₀).mp hΘ₀
      exact ⟨Θ, hcertΘ, hΘK⟩)
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun L hL b hβL => hN L hL b Fin.elim0 hβL⟩

private theorem almostFamilySupport_bound_eventually {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
    (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
    {n : ℕ} (h : AlmostInt (fourierSetting hc S) n)
    (H : KCCFamily 1 n) (hH : UniformAlmostInt hc ϖ S h H) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ e : L.carrier, e ≠ 0 →
      ∃ u : L.carrier, ∀ (x : Fin n → L.carrier) (d : L.carrier),
        ¬ vL L.carrier d ≤ vL L.carrier u → familyLocalCoeff H L ![e] x d = 0 := by
  have hcert (i : Fin H.r) := familyFibreSupport_bound_eventually hc ϖ hU S hS
    (nonzeroUniformParam (0 : Fin 1)) (nonzeroUniformParam_qf _) (H.code i) (H.qf i) (by
      intro b hb V hV hbV
      have hne : b 0 ≠ 0 := (nonzeroUniformParam_model ϖ b 0).mp hb
      obtain ⟨X, _, _, _, hcode⟩ := hH (b 0) hne
      have hST : ((fourierSetting hc S).C.base : Set M) ⊆ (fourierSetting hc V).C.base := by
        rw [fourierSetting_base, fourierSetting_base]; exact hV
      have hb0 : (b 0).val ∈ ((fourierSetting hc V).C.base : Set M) := by
        rw [fourierSetting_base]; exact hbV 0
      have hsub := sbox_le hST hb0
      have hsub' : ((sbox (fourierSetting hc S) (b 0)).C.base : Set M) ⊆
          (V.toGammaGroundContext.real : Set M) := by
        rwa [fourierSetting_base] at hsub
      have hb' : ![b 0] = b := by funext j; rw [Fin.eq_zero j]; rfl
      refine ⟨Bounded.extObj hsub' (X i), ?_⟩
      rw [← congrArg vfAssign hb']
      exact hcode i V.toGammaGroundContext hsub')
  choose N hN using hcert
  refine ⟨Finset.univ.sup N, fun L hL e he => ?_⟩
  have hui (i : Fin H.r) := hN i L ((Finset.le_sup (f := N) (Finset.mem_univ i)).trans_lt hL) ![e]
    ((nonzeroUniformParam_local L ![e] 0).mpr he)
  choose ui hui using hui
  let U : Option (Fin H.r) → L.carrier := fun o => o.elim 1 ui
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun o => vL L.carrier (U o))
    ⟨none, Finset.mem_univ _⟩
  refine ⟨U j, fun x d hd => ?_⟩
  unfold familyLocalCoeff
  refine Finset.sum_eq_zero fun i _ => ?_
  have hdi : ¬ vL L.carrier d ≤ vL L.carrier (ui i) := fun hle =>
    hd (hle.trans (hj (some i) (Finset.mem_univ _)))
  rw [hui i x d hdi, mul_zero]

private theorem distFamilySupport_bound_eventually {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
    (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
    {n : ℕ} (D : Dist (fourierSetting hc S) n)
    (H : KCCFamily 2 n) (hH : UniformDist hc ϖ S D H) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ c e : L.carrier, c ≠ 0 → e ≠ 0 →
      ∃ u : L.carrier, ∀ (x : Fin n → L.carrier) (d : L.carrier),
        ¬ vL L.carrier d ≤ vL L.carrier u → familyLocalCoeff H L ![c, e] x d = 0 := by
  let β : LRVpt.Formula (Fin 2 ⊕ Fin 0) :=
    nonzeroUniformParam (0 : Fin 2) ⊓ nonzeroUniformParam (1 : Fin 2)
  have hβ : β.IsQF := (nonzeroUniformParam_qf _).inf (nonzeroUniformParam_qf _)
  have hcert (i : Fin H.r) := familyFibreSupport_bound_eventually hc ϖ hU S hS β hβ
    (H.code i) (H.qf i) (by
      intro b hb V hV hbV
      obtain ⟨hb0, hb1⟩ := (holds_and _ _ _).mp hb
      have hc0 : b 0 ≠ 0 := (nonzeroUniformParam_model ϖ b 0).mp hb0
      have he0 : b 1 ≠ 0 := (nonzeroUniformParam_model ϖ b 1).mp hb1
      obtain ⟨X, _, _, _, hcode⟩ := hH (b 0) (b 1) hc0 he0
      have hST : ((fourierSetting hc S).C.base : Set M) ⊆ (fourierSetting hc V).C.base := by
        rw [fourierSetting_base, fourierSetting_base]; exact hV
      have hbc : (b 0).val ∈ ((fourierSetting hc V).C.base : Set M) := by
        rw [fourierSetting_base]; exact hbV 0
      have hbe : (b 1).val ∈ ((fourierSetting hc V).C.base : Set M) := by
        rw [fourierSetting_base]; exact hbV 1
      have hsub := sce_le hST hbc hbe
      have hsub' : ((sce (fourierSetting hc S) (b 0) (b 1)).C.base : Set M) ⊆
          (V.toGammaGroundContext.real : Set M) := by
        rwa [fourierSetting_base] at hsub
      have hb' : ![b 0, b 1] = b := by funext j; fin_cases j <;> rfl
      refine ⟨Bounded.extObj hsub' (X i), ?_⟩
      rw [← congrArg vfAssign hb']
      exact hcode i V.toGammaGroundContext hsub')
  choose N hN using hcert
  refine ⟨Finset.univ.sup N, fun L hL c e hc0 he0 => ?_⟩
  have hβL : L.HoldsAt β ![c, e] Fin.elim0 :=
    (holds_and _ _ _).mpr ⟨(nonzeroUniformParam_local L ![c, e] 0).mpr hc0,
      (nonzeroUniformParam_local L ![c, e] 1).mpr he0⟩
  have hui (i : Fin H.r) := hN i L ((Finset.le_sup (f := N) (Finset.mem_univ i)).trans_lt hL) ![c, e] hβL
  choose ui hui using hui
  let U : Option (Fin H.r) → L.carrier := fun o => o.elim 1 ui
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun o => vL L.carrier (U o))
    ⟨none, Finset.mem_univ _⟩
  refine ⟨U j, fun x d hd => ?_⟩
  unfold familyLocalCoeff
  refine Finset.sum_eq_zero fun i _ => ?_
  have hdi : ¬ vL L.carrier d ≤ vL L.carrier (ui i) := fun hle =>
    hd (hle.trans (hj (some i) (Finset.mem_univ _)))
  rw [hui i x d hdi, mul_zero]

private theorem familyFibreVol_finite_eventually {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
    (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
    {p n k : ℕ} (β : LRVpt.Formula (Fin p ⊕ Fin 0)) (hβ : β.IsQF)
    (c : VFCode p 0 ((1 + n) + k)) (hcq : c.IsQF)
    (hX : ∀ (b : Fin p → VF M), Holds ϖ β (vfAssign b) →
      ∃ (X : DiamondCategory.VFObject ((ext0 (fourierSetting hc S) b).C.base : Set M) ((1 + n) + k)),
        ∀ (C : DiamondIntegral.Section3.GammaGroundContext M)
          (hC : ((ext0 (fourierSetting hc S) b).C.base : Set M) ⊆ (C.real : Set M)),
          c.RealizesIn hc C.base ϖ (vfAssign b) (Corollary727.forgetMVF C hc (Bounded.extObj hC X))) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ z : Fin p → L.carrier,
      L.HoldsAt β z Fin.elim0 → ∀ (d : L.carrier) (x : Fin n → L.carrier),
        (paramFibreCode c).volL L (Fin.append z (Fin.append ![d] x)) Fin.elim0 < ⊤ := by
  let β' : LRVpt.Formula (Fin (p + (1 + n)) ⊕ Fin 0) :=
    β.relabel (Sum.map (Fin.castAdd (1 + n)) id)
  have hβ' : β'.IsQF := hβ.relabel (Sum.inl ∘ Sum.map (Fin.castAdd (1 + n)) id)
  let U (b : Fin (p + (1 + n)) → VF M) := ext0 (fourierSetting hc S) b
  choose X hX using hX
  have hβ_cast (b : Fin (p + (1 + n)) → VF M) (hb : Holds ϖ β' (vfAssign b)) :
      Holds ϖ β (vfAssign (b ∘ Fin.castAdd (1 + n))) := by
    have heq : vfAssign b ∘ Sum.map (Fin.castAdd (1 + n)) id =
        vfAssign (b ∘ Fin.castAdd (1 + n)) := by
      funext u; cases u with | inl j => rfl | inr j => exact j.elim0
    rw [← heq]
    exact (AffineAux.holds_relabel (pt := ϖ) (f := Sum.map (Fin.castAdd (1 + n)) id)
      (p := β) (a := vfAssign b)).mp hb
  have hsubU (b : Fin (p + (1 + n)) → VF M) :
      ((ext0 (fourierSetting hc S) (b ∘ Fin.castAdd (1 + n))).C.base : Set M) ⊆
        ((U b).C.base : Set M) :=
    reduce_extendVF_le (fourierSetting hc S) (U b) _ (base_subset_ext0 _ b)
      (fun j => coord_mem_ext0 (S := fourierSetting hc S) b (Fin.castAdd (1 + n) j))
  have hadj (b : Fin (p + (1 + n)) → VF M) :
      Bounded.adjoinPt ((ext0 (fourierSetting hc S) (b ∘ Fin.castAdd (1 + n))).C.base : Set M)
        (b ∘ Fin.natAdd p) ⊆ ((U b).C.base : Set M) :=
    adjoinPt_sub_base (hsubU b) (b ∘ Fin.natAdd p)
      (fun j => coord_mem_ext0 (S := fourierSetting hc S) b (Fin.natAdd p j))
  let D (b : Fin (p + (1 + n)) → VF M) (hb : Holds ϖ β' (vfAssign b)) (_ : Fin 2) :
      DiamondCategory.VFObject ((U b).C.base : Set M) k :=
    Bounded.extObj (hadj b) (Bounded.fibreObject (X (b ∘ Fin.castAdd (1 + n)) (hβ_cast b hb))
      (b ∘ Fin.natAdd p))
  obtain ⟨N, hN⟩ := bridge_fixed_base_codes hc ϖ hU S hS β' hβ'
    (fun _ : Fin 2 => k) ![1, -1] (fun i => by fin_cases i <;> simp)
    (fun _ : Fin 2 => paramFibreCode c) (fun _ => paramFibreCode_isQF c hcq)
    (fun b => ((U b).C.base : Set M))
    (fun V b hSV hb => reduce_extendVF_le (fourierSetting hc S) (fourierSetting hc V) b hSV hb)
    D (fun b hb i C hC => by
      dsimp only [D]
      rw [Bounded.extObj_comp]
      have hba : Fin.append (b ∘ Fin.castAdd (1 + n)) (b ∘ Fin.natAdd p) = b := by
        funext j; exact Fin.addCases (fun l => by simp) (fun l => by simp) j
      have hreal := paramFibreCode_realizesIn hc ϖ (b ∘ Fin.castAdd (1 + n)) (b ∘ Fin.natAdd p)
        (X _ (hβ_cast b hb)) c C ((hadj b).trans hC)
        (hX _ (hβ_cast b hb) C ((Bounded.subset_adjoinPt _ _).trans ((hadj b).trans hC)))
      simpa only [hba] using hreal)
    (fun b hb => by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Int.cast_one, Int.cast_neg, one_mul, neg_mul]
      dsimp only [D]
      exact add_neg_cancel _)
  refine ⟨N, fun L hL z hz d x => ?_⟩
  let b := Fin.append z (Fin.append ![d] x)
  have hbL : L.HoldsAt β' b Fin.elim0 := by
    change Holds L.pt (β.relabel (Sum.map (Fin.castAdd (1 + n)) id)) (L.assign b Fin.elim0)
    rw [AffineAux.holds_relabel]
    have heq : L.assign b Fin.elim0 ∘ Sum.map (Fin.castAdd (1 + n)) id = L.assign z Fin.elim0 := by
      funext u
      rcases u with j | j
      · simp [PointedLocalField.assign, mixedAssign, b, Fin.append_left]
      · exact j.elim0
    rw [heq]
    exact hz
  exact (hN L hL b hbL).1 0

private theorem almostFamilyVol_finite_eventually {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
    (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
    {n : ℕ} (h : AlmostInt (fourierSetting hc S) n)
    (H : KCCFamily 1 n) (hH : UniformAlmostInt hc ϖ S h H) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ e : L.carrier, e ≠ 0 →
      ∀ (i : Fin H.r) (d : L.carrier) (x : Fin n → L.carrier),
        (paramFibreCode (H.code i)).volL L (Fin.append ![e] (Fin.append ![d] x)) Fin.elim0 < ⊤ := by
  have hi (i : Fin H.r) := familyFibreVol_finite_eventually hc ϖ hU S hS
    (nonzeroUniformParam (0 : Fin 1)) (nonzeroUniformParam_qf _) (H.code i) (H.qf i) (by
      intro b hb
      have hne : b 0 ≠ 0 := (nonzeroUniformParam_model ϖ b 0).mp hb
      obtain ⟨X, _, _, _, hcode⟩ := hH (b 0) hne
      have hb' : ![b 0] = b := by funext j; rw [Fin.eq_zero j]; rfl
      have hsub : ((sbox (fourierSetting hc S) (b 0)).C.base : Set M) ⊆
          ((ext0 (fourierSetting hc S) b).C.base : Set M) :=
        sbox_le (base_subset_ext0 _ b) (coord_mem_ext0 _ 0)
      refine ⟨Bounded.extObj hsub (X i), fun C hC => ?_⟩
      rw [Bounded.extObj_comp, ← congrArg vfAssign hb']
      exact hcode i C (hsub.trans hC))
  choose N hN using hi
  exact ⟨Finset.univ.sup N, fun L hL e he i d x =>
    hN i L ((Finset.le_sup (f := N) (Finset.mem_univ i)).trans_lt hL) ![e]
      ((nonzeroUniformParam_local L ![e] 0).mpr he) d x⟩

private theorem distFamilyVol_finite_eventually {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
    (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
    {n : ℕ} (D : Dist (fourierSetting hc S) n)
    (H : KCCFamily 2 n) (hH : UniformDist hc ϖ S D H) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ c e : L.carrier, c ≠ 0 → e ≠ 0 →
      ∀ (i : Fin H.r) (d : L.carrier) (x : Fin n → L.carrier),
        (paramFibreCode (H.code i)).volL L (Fin.append ![c, e] (Fin.append ![d] x)) Fin.elim0 < ⊤ := by
  let β : LRVpt.Formula (Fin 2 ⊕ Fin 0) :=
    nonzeroUniformParam (0 : Fin 2) ⊓ nonzeroUniformParam (1 : Fin 2)
  have hβ : β.IsQF := (nonzeroUniformParam_qf _).inf (nonzeroUniformParam_qf _)
  have hi (i : Fin H.r) := familyFibreVol_finite_eventually hc ϖ hU S hS β hβ
    (H.code i) (H.qf i) (by
      intro b hb
      obtain ⟨hb0, hb1⟩ := (holds_and _ _ _).mp hb
      have hc0 : b 0 ≠ 0 := (nonzeroUniformParam_model ϖ b 0).mp hb0
      have he0 : b 1 ≠ 0 := (nonzeroUniformParam_model ϖ b 1).mp hb1
      obtain ⟨X, _, _, _, hcode⟩ := hH (b 0) (b 1) hc0 he0
      have hb' : ![b 0, b 1] = b := by funext j; fin_cases j <;> rfl
      have hsub : ((sce (fourierSetting hc S) (b 0) (b 1)).C.base : Set M) ⊆
          ((ext0 (fourierSetting hc S) b).C.base : Set M) :=
        sce_le (base_subset_ext0 _ b) (coord_mem_ext0 _ 0) (coord_mem_ext0 _ 1)
      refine ⟨Bounded.extObj hsub (X i), fun C hC => ?_⟩
      rw [Bounded.extObj_comp, ← congrArg vfAssign hb']
      exact hcode i C (hsub.trans hC))
  choose N hN using hi
  exact ⟨Finset.univ.sup N, fun L hL c e hc0 he0 i d x =>
    hN i L ((Finset.le_sup (f := N) (Finset.mem_univ i)).trans_lt hL) ![c, e]
      ((holds_and _ _ _).mpr ⟨(nonzeroUniformParam_local L ![c, e] 0).mpr hc0,
        (nonzeroUniformParam_local L ![c, e] 1).mpr he0⟩) d x⟩

end SupportAndFiniteness

section BridgeFour

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)

include hU hS in
private theorem bridge_four_families {p r₁ r₂ : ℕ}
    (β : LRVpt.Formula (Fin p ⊕ Fin 0)) (hβ : β.IsQF)
    (k₁ : Fin r₁ → ℕ) (ε₁ : Fin r₁ → ℤ) (hε₁ : ∀ j, ε₁ j = 1 ∨ ε₁ j = -1)
    (A₁ A₁' : (j : Fin r₁) → VFCode p 0 (k₁ j))
    (hA₁ : ∀ j, (A₁ j).IsQF) (hA₁' : ∀ j, (A₁' j).IsQF)
    (k₂ : Fin r₂ → ℕ) (ε₂ : Fin r₂ → ℤ) (hε₂ : ∀ j, ε₂ j = 1 ∨ ε₂ j = -1)
    (A₂ A₂' : (j : Fin r₂) → VFCode p 0 (k₂ j))
    (hA₂ : ∀ j, (A₂ j).IsQF) (hA₂' : ∀ j, (A₂' j).IsQF)
    (D₁ D₁' : (b : Fin p → VF M) → Holds ϖ β (vfAssign b) →
      (j : Fin r₁) → DiamondCategory.VFObject ((ext0 (fourierSetting hc S) b).C.base : Set M) (k₁ j))
    (D₂ D₂' : (b : Fin p → VF M) → Holds ϖ β (vfAssign b) →
      (j : Fin r₂) → DiamondCategory.VFObject ((ext0 (fourierSetting hc S) b).C.base : Set M) (k₂ j))
    (hD₁ : ∀ b hb j (C : DiamondIntegral.Section3.GammaGroundContext M)
      (hC : ((ext0 (fourierSetting hc S) b).C.base : Set M) ⊆ (C.real : Set M)),
      (A₁ j).RealizesIn hc C.base ϖ (vfAssign b) (Corollary727.forgetMVF C hc (Bounded.extObj hC (D₁ b hb j))))
    (hD₁' : ∀ b hb j (C : DiamondIntegral.Section3.GammaGroundContext M)
      (hC : ((ext0 (fourierSetting hc S) b).C.base : Set M) ⊆ (C.real : Set M)),
      (A₁' j).RealizesIn hc C.base ϖ (vfAssign b) (Corollary727.forgetMVF C hc (Bounded.extObj hC (D₁' b hb j))))
    (hD₂ : ∀ b hb j (C : DiamondIntegral.Section3.GammaGroundContext M)
      (hC : ((ext0 (fourierSetting hc S) b).C.base : Set M) ⊆ (C.real : Set M)),
      (A₂ j).RealizesIn hc C.base ϖ (vfAssign b) (Corollary727.forgetMVF C hc (Bounded.extObj hC (D₂ b hb j))))
    (hD₂' : ∀ b hb j (C : DiamondIntegral.Section3.GammaGroundContext M)
      (hC : ((ext0 (fourierSetting hc S) b).C.base : Set M) ⊆ (C.real : Set M)),
      (A₂' j).RealizesIn hc C.base ϖ (vfAssign b) (Corollary727.forgetMVF C hc (Bounded.extObj hC (D₂' b hb j))))
    (hrel : ∀ b hb,
      (∑ j, (ε₁ j : KR (ext0 (fourierSetting hc S) b)) *
        Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc (D₁ b hb j))) -
      (∑ j, (ε₂ j : KR (ext0 (fourierSetting hc S) b)) *
        Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc (D₂ b hb j))) =
      (∑ j, (ε₁ j : KR (ext0 (fourierSetting hc S) b)) *
        Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc (D₁' b hb j))) -
      (∑ j, (ε₂ j : KR (ext0 (fourierSetting hc S) b)) *
        Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc (D₂' b hb j)))) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ b : Fin p → L.carrier,
      L.HoldsAt β b Fin.elim0 →
        ((∀ j, (A₁ j).volL L b Fin.elim0 < ⊤) ∧
         (∀ j, (A₂ j).volL L b Fin.elim0 < ⊤) ∧
         (∀ j, (A₁' j).volL L b Fin.elim0 < ⊤) ∧
         (∀ j, (A₂' j).volL L b Fin.elim0 < ⊤)) ∧
        (∑ j, (ε₁ j : ℝ) * qInvSqrt L.carrier ^ k₁ j * ((A₁ j).volL L b Fin.elim0).toReal) -
        (∑ j, (ε₂ j : ℝ) * qInvSqrt L.carrier ^ k₂ j * ((A₂ j).volL L b Fin.elim0).toReal) =
        (∑ j, (ε₁ j : ℝ) * qInvSqrt L.carrier ^ k₁ j * ((A₁' j).volL L b Fin.elim0).toReal) -
        (∑ j, (ε₂ j : ℝ) * qInvSqrt L.carrier ^ k₂ j * ((A₂' j).volL L b Fin.elim0).toReal) := by
  let e := fourEquiv r₁ r₂
  let kS : ((Fin r₁ ⊕ Fin r₂) ⊕ (Fin r₁ ⊕ Fin r₂)) → ℕ
    | Sum.inl (Sum.inl j) => k₁ j
    | Sum.inl (Sum.inr j) => k₂ j
    | Sum.inr (Sum.inl j) => k₁ j
    | Sum.inr (Sum.inr j) => k₂ j
  let AS : (u : (Fin r₁ ⊕ Fin r₂) ⊕ (Fin r₁ ⊕ Fin r₂)) → VFCode p 0 (kS u)
    | Sum.inl (Sum.inl j) => A₁ j
    | Sum.inl (Sum.inr j) => A₂ j
    | Sum.inr (Sum.inl j) => A₁' j
    | Sum.inr (Sum.inr j) => A₂' j
  let DS (b : Fin p → VF M) (hb : Holds ϖ β (vfAssign b)) :
      (u : (Fin r₁ ⊕ Fin r₂) ⊕ (Fin r₁ ⊕ Fin r₂)) →
        DiamondCategory.VFObject ((ext0 (fourierSetting hc S) b).C.base : Set M) (kS u)
    | Sum.inl (Sum.inl j) => D₁ b hb j
    | Sum.inl (Sum.inr j) => D₂ b hb j
    | Sum.inr (Sum.inl j) => D₁' b hb j
    | Sum.inr (Sum.inr j) => D₂' b hb j
  let k (i : Fin ((r₁ + r₂) + (r₁ + r₂))) : ℕ := kS (e.symm i)
  let A (i : Fin ((r₁ + r₂) + (r₁ + r₂))) : VFCode p 0 (k i) := AS (e.symm i)
  have hAS (u : (Fin r₁ ⊕ Fin r₂) ⊕ (Fin r₁ ⊕ Fin r₂)) : (AS u).IsQF := by
    rcases u with (j | j) | (j | j)
    · exact hA₁ j
    · exact hA₂ j
    · exact hA₁' j
    · exact hA₂' j
  have hA (i : Fin ((r₁ + r₂) + (r₁ + r₂))) : (A i).IsQF := hAS (e.symm i)
  let D (b : Fin p → VF M) (hb : Holds ϖ β (vfAssign b))
      (i : Fin ((r₁ + r₂) + (r₁ + r₂))) :
      DiamondCategory.VFObject ((ext0 (fourierSetting hc S) b).C.base : Set M) (k i) :=
    DS b hb (e.symm i)
  have hDS (b : Fin p → VF M) (hb : Holds ϖ β (vfAssign b))
      (u : (Fin r₁ ⊕ Fin r₂) ⊕ (Fin r₁ ⊕ Fin r₂))
      (C : DiamondIntegral.Section3.GammaGroundContext M)
      (hC : ((ext0 (fourierSetting hc S) b).C.base : Set M) ⊆ (C.real : Set M)) :
      (AS u).RealizesIn hc C.base ϖ (vfAssign b)
        (Corollary727.forgetMVF C hc (Bounded.extObj hC (DS b hb u))) := by
    rcases u with (j | j) | (j | j)
    · exact hD₁ b hb j C hC
    · exact hD₂ b hb j C hC
    · exact hD₁' b hb j C hC
    · exact hD₂' b hb j C hC
  have hD (b : Fin p → VF M) (hb : Holds ϖ β (vfAssign b))
      (i : Fin ((r₁ + r₂) + (r₁ + r₂))) (C : DiamondIntegral.Section3.GammaGroundContext M)
      (hC : ((ext0 (fourierSetting hc S) b).C.base : Set M) ⊆ (C.real : Set M)) :
      (A i).RealizesIn hc C.base ϖ (vfAssign b)
        (Corollary727.forgetMVF C hc (Bounded.extObj hC (D b hb i))) :=
    hDS b hb (e.symm i) C hC
  have hrel' (b : Fin p → VF M) (hb : Holds ϖ β (vfAssign b)) :
      ∑ i, (fourSign ε₁ ε₂ i : KR (ext0 (fourierSetting hc S) b)) *
        Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc (D b hb i)) = 0 := by
    have hV : ∀ u : (Fin r₁ ⊕ Fin r₂) ⊕ (Fin r₁ ⊕ Fin r₂),
        Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc (DS b hb u)) =
        match u with
        | Sum.inl (Sum.inl j) => Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc (D₁ b hb j))
        | Sum.inl (Sum.inr j) => Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc (D₂ b hb j))
        | Sum.inr (Sum.inl j) => Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc (D₁' b hb j))
        | Sum.inr (Sum.inr j) => Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc (D₂' b hb j)) := by
      rintro ((j | j) | (j | j)) <;> rfl
    have hV' (i : Fin ((r₁ + r₂) + (r₁ + r₂))) :
        Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc (D b hb i)) = _ := hV (e.symm i)
    simp_rw [hV']
    dsimp only [e]
    exact (sum_four_families ε₁ ε₂
      (fun j => Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc (D₁ b hb j)))
      (fun j => Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc (D₁' b hb j)))
      (fun j => Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc (D₂ b hb j)))
      (fun j => Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc (D₂' b hb j)))).trans
      (sub_eq_zero.mpr (hrel b hb))
  obtain ⟨N, hN⟩ := bridge_fixed_base_codes hc ϖ hU S hS β hβ k (fourSign ε₁ ε₂)
    (fourSign_eq hε₁ hε₂) A hA (fun b => ((ext0 (fourierSetting hc S) b).C.base : Set M))
    (fun V b hSV hb => reduce_extendVF_le (fourierSetting hc S) (fourierSetting hc V) b hSV hb)
    D hD hrel'
  refine ⟨N, fun L hL b hb => ?_⟩
  obtain ⟨hfin, hsum⟩ := hN L hL b hb
  have hfinS (u : (Fin r₁ ⊕ Fin r₂) ⊕ (Fin r₁ ⊕ Fin r₂)) : (AS u).volL L b Fin.elim0 < ⊤ := by
    have h := hfin (e u)
    have aux : ∀ v₁ v₂, v₁ = v₂ → (AS v₁).volL L b Fin.elim0 < ⊤ → (AS v₂).volL L b Fin.elim0 < ⊤ := by
      rintro v _ rfl h'; exact h'
    exact aux (e.symm (e u)) u (e.symm_apply_apply u) h
  refine ⟨⟨fun j => hfinS (Sum.inl (Sum.inl j)), fun j => hfinS (Sum.inl (Sum.inr j)),
    fun j => hfinS (Sum.inr (Sum.inl j)), fun j => hfinS (Sum.inr (Sum.inr j))⟩, ?_⟩
  have hVS : ∀ u : (Fin r₁ ⊕ Fin r₂) ⊕ (Fin r₁ ⊕ Fin r₂),
      qInvSqrt L.carrier ^ kS u * ((AS u).volL L b Fin.elim0).toReal =
      match u with
      | Sum.inl (Sum.inl j) => qInvSqrt L.carrier ^ k₁ j * ((A₁ j).volL L b Fin.elim0).toReal
      | Sum.inl (Sum.inr j) => qInvSqrt L.carrier ^ k₂ j * ((A₂ j).volL L b Fin.elim0).toReal
      | Sum.inr (Sum.inl j) => qInvSqrt L.carrier ^ k₁ j * ((A₁' j).volL L b Fin.elim0).toReal
      | Sum.inr (Sum.inr j) => qInvSqrt L.carrier ^ k₂ j * ((A₂' j).volL L b Fin.elim0).toReal := by
    rintro ((j | j) | (j | j)) <;> rfl
  have hV' (i : Fin ((r₁ + r₂) + (r₁ + r₂))) :
      qInvSqrt L.carrier ^ k i * ((A i).volL L b Fin.elim0).toReal = _ := hVS (e.symm i)
  have heq : (∑ i, (fourSign ε₁ ε₂ i : ℝ) * (qInvSqrt L.carrier ^ k i * ((A i).volL L b Fin.elim0).toReal)) = 0 := by
    simpa only [mul_assoc] using hsum
  simp_rw [hV'] at heq
  dsimp only [e] at heq
  have heq' := (sum_four_families ε₁ ε₂
    (fun j => qInvSqrt L.carrier ^ k₁ j * ((A₁ j).volL L b Fin.elim0).toReal)
    (fun j => qInvSqrt L.carrier ^ k₁ j * ((A₁' j).volL L b Fin.elim0).toReal)
    (fun j => qInvSqrt L.carrier ^ k₂ j * ((A₂ j).volL L b Fin.elim0).toReal)
    (fun j => qInvSqrt L.carrier ^ k₂ j * ((A₂' j).volL L b Fin.elim0).toReal)).symm.trans heq
  have hres := sub_eq_zero.mp heq'
  simpa only [mul_assoc] using hres

end BridgeFour

section DistSpecializations

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)

/-- Helper selector for a 2-parameter distribution fibre `(c, e, d, x)` inside `b : Fin p → K`. -/
private def distFibreSelect {p n : ℕ} (cIdx eIdx dIdx : Fin p) (xIdx : Fin n → Fin p) :
    Fin (2 + (1 + n)) → Fin p :=
  Fin.addCases (Fin.cases cIdx (fun _ => eIdx))
    (Fin.addCases (fun _ => dIdx) xIdx)

private theorem distFibreSelect_eq {K : Type} {p n : ℕ} (b : Fin p → K)
    (cIdx eIdx dIdx : Fin p) (xIdx : Fin n → Fin p) :
    b ∘ distFibreSelect cIdx eIdx dIdx xIdx =
      Fin.append ![b cIdx, b eIdx] (Fin.append ![b dIdx] (fun i => b (xIdx i))) := by
  funext u
  refine Fin.addCases (fun j => ?_) (fun j => ?_) u
  · fin_cases j <;> rfl
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · fin_cases l; rfl
    · simp [distFibreSelect]

private def distFibreCode {p n k : ℕ} (c : VFCode 2 0 ((1 + n) + k))
    (cIdx eIdx dIdx : Fin p) (xIdx : Fin n → Fin p) : VFCode p 0 k :=
  relabelParams (paramFibreCode c) (Sum.map (distFibreSelect cIdx eIdx dIdx xIdx) id)

private theorem distFibreCode_isQF {p n k : ℕ} {c : VFCode 2 0 ((1 + n) + k)} (hcq : c.IsQF)
    (cIdx eIdx dIdx : Fin p) (xIdx : Fin n → Fin p) :
    (distFibreCode c cIdx eIdx dIdx xIdx).IsQF :=
  relabelParams_qf (paramFibreCode_isQF c hcq) _

private theorem distFibreCode_volL {p n k : ℕ} (c : VFCode 2 0 ((1 + n) + k))
    (L : PointedLocalField) (b : Fin p → L.carrier)
    (cIdx eIdx dIdx : Fin p) (xIdx : Fin n → Fin p) :
    (distFibreCode c cIdx eIdx dIdx xIdx).volL L b Fin.elim0 =
      (paramFibreCode c).volL L
        (Fin.append ![b cIdx, b eIdx] (Fin.append ![b dIdx] (fun i => b (xIdx i)))) Fin.elim0 := by
  unfold distFibreCode
  apply relabelParams_vol
  rw [← distFibreSelect_eq]
  funext u; cases u with | inl j => rfl | inr j => exact j.elim0

private theorem distFibreCode_realizesIn {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M) (S : PaperBase M)
    {p n k : ℕ} (b : Fin p → VF M) (cIdx eIdx dIdx : Fin p) (xIdx : Fin n → Fin p)
    (X : DiamondCategory.VFObject
      ((sce (fourierSetting hc S) (b cIdx) (b eIdx)).C.base : Set M) ((1 + n) + k))
    (c : VFCode 2 0 ((1 + n) + k))
    (C : DiamondIntegral.Section3.GammaGroundContext M)
    (hC : ((ext0 (fourierSetting hc S) b).C.base : Set M) ⊆ (C.real : Set M))
    (hcX : ∀ (C' : DiamondIntegral.Section3.GammaGroundContext M)
      (hC' : ((sce (fourierSetting hc S) (b cIdx) (b eIdx)).C.base : Set M) ⊆ (C'.real : Set M)),
      c.RealizesIn hc C'.base ϖ (vfAssign ![b cIdx, b eIdx])
        (Corollary727.forgetMVF C' hc (Bounded.extObj hC' X))) :
    let hce : ((sce (fourierSetting hc S) (b cIdx) (b eIdx)).C.base : Set M) ⊆
        ((ext0 (fourierSetting hc S) b).C.base : Set M) :=
      sce_le (base_subset_ext0 _ b) (coord_mem_ext0 _ cIdx) (coord_mem_ext0 _ eIdx)
    let hadj := adjoinPt_sub_base hce (Fin.append ![b dIdx] (fun i => b (xIdx i)))
      (Fin.addCases (fun i => by rw [Subsingleton.elim i 0]; simpa [Fin.append_left] using coord_mem_ext0 (S := fourierSetting hc S) b dIdx)
        (fun i => by simpa [Fin.append_right] using coord_mem_ext0 (S := fourierSetting hc S) b (xIdx i)))
    (distFibreCode c cIdx eIdx dIdx xIdx).RealizesIn hc C.base ϖ (vfAssign b)
      (Corollary727.forgetMVF C hc (Bounded.extObj hC (Bounded.extObj hadj
        (Bounded.fibreObject X (Fin.append ![b dIdx] (fun i => b (xIdx i))))))) := by
  intro hce hadj
  unfold distFibreCode
  apply relabelParams_realizesIn
  have hsel : vfAssign b ∘ Sum.map (distFibreSelect cIdx eIdx dIdx xIdx) id =
      vfAssign (Fin.append ![b cIdx, b eIdx] (Fin.append ![b dIdx] (fun i => b (xIdx i)))) := by
    rw [← distFibreSelect_eq b cIdx eIdx dIdx xIdx]
    funext u; cases u with | inl j => rfl | inr j => exact j.elim0
  rw [hsel, Bounded.extObj_comp]
  exact paramFibreCode_realizesIn hc ϖ ![b cIdx, b eIdx] (Fin.append ![b dIdx] (fun i => b (xIdx i)))
    X c C (hadj.trans hC) (hcX C (hce.trans hC))

set_option maxHeartbeats 1200000 in
include hU hS in
/-- `𝔪_L`-invariance in the character coordinate `d` of `familyLocalCoeff H L ![c, e] x d`. -/
private theorem distMmInv_eventually {n : ℕ}
    (D : Dist (fourierSetting hc S) n) (H : KCCFamily 2 n) (hH : UniformDist hc ϖ S D H) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p →
      ∀ (c e : L.carrier) (x : Fin n → L.carrier) (d t : L.carrier),
        c ≠ 0 → e ≠ 0 → t ∈ maxIdeal L.carrier →
        familyLocalCoeff H L ![c, e] x (d + t) = familyLocalCoeff H L ![c, e] x d := by
  let t (i : Fin (4 + n)) : LRVpt.Term (Fin (4 + n) ⊕ Fin 0) := Term.var (Sum.inl i)
  let cI : Fin (4 + n) := Fin.castAdd n 0
  let eI : Fin (4 + n) := Fin.castAdd n 1
  let dI : Fin (4 + n) := Fin.castAdd n 2
  let d'I : Fin (4 + n) := Fin.castAdd n 3
  let xI : Fin n → Fin (4 + n) := Fin.natAdd 4
  let β : LRVpt.Formula (Fin (4 + n) ⊕ Fin 0) :=
    (∼ ((PtTerm.rv (t cI)).equal PtTerm.rvZero)) ⊓
      ((∼ ((PtTerm.rv (t eI)).equal PtTerm.rvZero)) ⊓
        (∼ (PtTerm.le (PtTerm.rv (PtTerm.vfSub (t dI) (t d'I))) PtTerm.rvOne)))
  have hβ : β.IsQF := by
    dsimp only [β]
    refine .inf (.not (.of_isAtomic (.equal _ _)))
      (.inf (.not (.of_isAtomic (.equal _ _))) (.not (.of_isAtomic (.rel _ _))))
  have hβM (b : Fin (4 + n) → VF M) (hb : Holds ϖ β (vfAssign b)) :
      b cI ≠ 0 ∧ b eI ≠ 0 ∧ b dI - b d'I ∈ mmSet := by
    simp only [β, t, holds_and] at hb
    refine ⟨(holds_radius (vfAssign b) (Sum.inl cI) (b cI) rfl).mp hb.1,
      (holds_radius (vfAssign b) (Sum.inl eI) (b eI) rfl).mp hb.2.1, ?_⟩
    have h' := hb.2.2
    simp only [holds_not, holds_le, ptValue_rv, ptValue_var, ptValue_rvOne, ptValue_vfSub,
      vfAssign, Sum.elim_inl] at h'
    have hsub : iVFAdd (b dI).val (iVFNeg (b d'I).val) = (b dI - b d'I).val := by
      rw [sub_eq_add_neg]; rfl
    rw [hsub, ← SpecialTransformations.Milestone0.RVCalc.rv_one
      (show M ⊨ Axioms.ACVF from inferInstance)] at h'
    have hlt : Valued.v (b dI - b d'I) < Valued.v (1 : VF M) := (v_lt_iff_not_iLe _ _).mpr h'
    exact (mem_mmSet_iff_v _).mpr (hlt.trans_eq (Valuation.map_one _))
  have hH' := hH
  unfold UniformDist KCCFamily.RepresentsAt at hH'
  choose X F hF hrep hreal using hH'
  let U (b : Fin (4 + n) → VF M) := ext0 (fourierSetting hc S) b
  let hce (b : Fin (4 + n) → VF M) :
      ((sce (fourierSetting hc S) (b cI) (b eI)).C.base : Set M) ⊆ ((U b).C.base : Set M) :=
    sce_le (base_subset_ext0 _ b) (coord_mem_ext0 _ cI) (coord_mem_ext0 _ eI)
  let hadj (b : Fin (4 + n) → VF M) (q : Fin (4 + n)) :=
    adjoinPt_sub_base (hce b) (Fin.append ![b q] (fun i => b (xI i)))
      (Fin.addCases (fun i => by rw [Subsingleton.elim i 0]; simpa [Fin.append_left] using coord_mem_ext0 (S := fourierSetting hc S) b q)
        (fun i => by simpa [Fin.append_right] using coord_mem_ext0 (S := fourierSetting hc S) b (xI i)))
  let A₀ (j : Fin H.r) := distFibreCode (H.code j) cI eI dI xI
  let A₁ (j : Fin H.r) := distFibreCode (H.code j) cI eI d'I xI
  let e2 := finSumFinEquiv (m := H.r) (n := H.r)
  let kS : Fin H.r ⊕ Fin H.r → ℕ
    | Sum.inl j => H.k j
    | Sum.inr j => H.k j
  let εS : Fin H.r ⊕ Fin H.r → ℤ
    | Sum.inl j => H.ε j
    | Sum.inr j => -H.ε j
  let AS : (u : Fin H.r ⊕ Fin H.r) → VFCode (4 + n) 0 (kS u)
    | Sum.inl j => A₀ j
    | Sum.inr j => A₁ j
  let DS (b : Fin (4 + n) → VF M) (hb : Holds ϖ β (vfAssign b)) :
      (u : Fin H.r ⊕ Fin H.r) → DiamondCategory.VFObject ((U b).C.base : Set M) (kS u)
    | Sum.inl j => Bounded.extObj (hadj b dI) (Bounded.fibreObject
        (X (b cI) (b eI) (hβM b hb).1 (hβM b hb).2.1 j) (Fin.append ![b dI] (fun l => b (xI l))))
    | Sum.inr j => Bounded.extObj (hadj b d'I) (Bounded.fibreObject
        (X (b cI) (b eI) (hβM b hb).1 (hβM b hb).2.1 j) (Fin.append ![b d'I] (fun l => b (xI l))))
  let k (i : Fin (H.r + H.r)) : ℕ := kS (e2.symm i)
  let ε (i : Fin (H.r + H.r)) : ℤ := εS (e2.symm i)
  have hε (i : Fin (H.r + H.r)) : ε i = 1 ∨ ε i = -1 := by
    dsimp only [ε]; cases e2.symm i with
    | inl j => exact H.hε j
    | inr j => rcases H.hε j with h | h <;> simp [εS, h]
  let A (i : Fin (H.r + H.r)) : VFCode (4 + n) 0 (k i) := AS (e2.symm i)
  have hAS (u : Fin H.r ⊕ Fin H.r) : (AS u).IsQF := by
    rcases u with j | j
    · exact distFibreCode_isQF (H.qf j) cI eI dI xI
    · exact distFibreCode_isQF (H.qf j) cI eI d'I xI
  have hA (i : Fin (H.r + H.r)) : (A i).IsQF := hAS (e2.symm i)
  let Dobj (b : Fin (4 + n) → VF M) (hb : Holds ϖ β (vfAssign b)) (i : Fin (H.r + H.r)) :
      DiamondCategory.VFObject ((U b).C.base : Set M) (k i) := DS b hb (e2.symm i)
  have hDS (b : Fin (4 + n) → VF M) (hb : Holds ϖ β (vfAssign b)) (u : Fin H.r ⊕ Fin H.r)
      (C : DiamondIntegral.Section3.GammaGroundContext M)
      (hC : ((U b).C.base : Set M) ⊆ (C.real : Set M)) :
      (AS u).RealizesIn hc C.base ϖ (vfAssign b)
        (Corollary727.forgetMVF C hc (Bounded.extObj hC (DS b hb u))) := by
    rcases u with j | j
    · exact distFibreCode_realizesIn hc ϖ S b cI eI dI xI _ (H.code j) C hC
        (hreal (b cI) (b eI) (hβM b hb).1 (hβM b hb).2.1 j)
    · exact distFibreCode_realizesIn hc ϖ S b cI eI d'I xI _ (H.code j) C hC
        (hreal (b cI) (b eI) (hβM b hb).1 (hβM b hb).2.1 j)
  obtain ⟨N, hN⟩ := bridge_fixed_base_codes hc ϖ hU S hS β hβ k ε hε A hA
    (fun b => ((U b).C.base : Set M))
    (fun V b hSV hb => reduce_extendVF_le (fourierSetting hc S) (fourierSetting hc V) b hSV hb)
    Dobj (fun b hb i C hC => hDS b hb (e2.symm i) C hC)
    (fun b hb => by
      have hagr := (F (b cI) (b eI) (hβM b hb).1 (hβM b hb).2.1).2 ![b dI] ![b d'I]
        (fun l => b (xI l)) (hβM b hb).2.2
      have hbc := hagr.bc_eq (hadj b dI) (hadj b d'I)
      rw [value_signedRep (F _ _ _ _) H.k H.ε (X _ _ _ _) H.hε (hrep _ _ _ _),
        value_signedRep (F _ _ _ _) H.k H.ε (X _ _ _ _) H.hε (hrep _ _ _ _)] at hbc
      simp only [map_sum, map_mul, map_intCast, Bounded.valueAt,
        Bounded.baseChangeKRC_toKRC, Bounded.baseChange_cls] at hbc
      rw [← e2.sum_comp]
      let valDS (u : Fin H.r ⊕ Fin H.r) : KR (U b) :=
        Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc (DS b hb u))
      have hterm_eq (u : Fin H.r ⊕ Fin H.r) :
          (ε (e2 u) : KR (U b)) *
            Bounded.toKRC hc (ModelValueGroup M) _ (Bounded.cls hc (Dobj b hb (e2 u))) =
          (εS u : KR (U b)) * valDS u := by
        change (εS (e2.symm (e2 u)) : KR (U b)) * valDS (e2.symm (e2 u)) = _
        rw [e2.symm_apply_apply u]
      simp_rw [hterm_eq]
      simp only [Fintype.sum_sum_type, εS, valDS, DS, Int.cast_neg, neg_mul,
        Finset.sum_neg_distrib, ← sub_eq_add_neg]
      exact sub_eq_zero.mpr hbc)
  refine ⟨N, fun L hL c e x d u hc0 he0 hu => ?_⟩
  let b : Fin (4 + n) → L.carrier := Fin.append ![c, e, d + u, d] x
  have hbc : b cI = c := by simp [b, cI, Fin.append_left]
  have hbe : b eI = e := by simp [b, eI, Fin.append_left]
  have hbd : b dI = d + u := by simp [b, dI, Fin.append_left]
  have hbd' : b d'I = d := by simp [b, d'I, Fin.append_left]
  have hpt : (fun i => b (xI i)) = x := funext (Fin.append_right _ x)
  have hbL : L.HoldsAt β b Fin.elim0 := by
    change Holds L.pt β (L.assign b Fin.elim0)
    simp only [β, t, holds_and, holds_not, holds_le, holds_rvEqZero, ptValue_rv, ptValue_var,
      ptValue_rvOne, ptValue_vfSub, PointedLocalField.assign, mixedAssign, Sum.elim_inl,
      rvMap_eq, rvZero_eq, rvOne_eq, le_inr, vfNeg_eq, vfAdd_eq, _root_.RVCalc.vrv_rv,
      _root_.RVCalc.rv_eq_none_iff, Sum.inr.injEq, value_one, ← sub_eq_add_neg, not_le,
      hbc, hbe, hbd, hbd']
    refine ⟨hc0, he0, ?_⟩
    rw [add_sub_cancel_left]
    exact hu
  have hsum := (hN L hL b hbL).2
  rw [← e2.sum_comp] at hsum
  let volAS (v : Fin H.r ⊕ Fin H.r) : ℝ :=
    (εS v : ℝ) * qInvSqrt L.carrier ^ kS v * ((AS v).volL L b Fin.elim0).toReal
  have hvol_eq (v : Fin H.r ⊕ Fin H.r) :
      (ε (e2 v) : ℝ) * qInvSqrt L.carrier ^ k (e2 v) * ((A (e2 v)).volL L b Fin.elim0).toReal =
        volAS v := by
    change volAS (e2.symm (e2 v)) = volAS v
    rw [e2.symm_apply_apply v]
  simp_rw [hvol_eq] at hsum
  simp only [Fintype.sum_sum_type, volAS, εS, kS, AS, Int.cast_neg, neg_mul,
    Finset.sum_neg_distrib, ← sub_eq_add_neg] at hsum
  have heq := sub_eq_zero.mp hsum
  simpa only [familyLocalCoeff, A₀, A₁, distFibreCode_volL, hbc, hbe, hbd, hbd', hpt] using heq

set_option maxHeartbeats 1600000 in
include hU hS in
/-- Specialization of `Dist.compat`: `H.loc L ψ ![c, e] a = H.loc L ψ ![c', e'] a` when
`ordZ c = ordZ c'` and `a ∈ InBoxL e ∩ InBoxL e'`. -/
private theorem distCompatLoc_eventually {n : ℕ}
    (D : Dist (fourierSetting hc S) n) (H : KCCFamily 2 n) (hH : UniformDist hc ϖ S D H) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier,
      ∀ (c c' e e' : L.carrier) (a : Fin n → L.carrier),
        c ≠ 0 → c' ≠ 0 → e ≠ 0 → e' ≠ 0 →
        ordZ L.carrier c = ordZ L.carrier c' → InBoxL e a → InBoxL e' a →
        H.loc L ψ ![c, e] a = H.loc L ψ ![c', e'] a := by
  let t (i : Fin (6 + n)) : LRVpt.Term (Fin (6 + n) ⊕ Fin 0) := Term.var (Sum.inl i)
  let cI : Fin (6 + n) := Fin.castAdd n 0
  let c'I : Fin (6 + n) := Fin.castAdd n 1
  let eI : Fin (6 + n) := Fin.castAdd n 2
  let e'I : Fin (6 + n) := Fin.castAdd n 3
  let dI : Fin (6 + n) := Fin.castAdd n 4
  let d'I : Fin (6 + n) := Fin.castAdd n 5
  let aI : Fin n → Fin (6 + n) := Fin.natAdd 6
  let β : LRVpt.Formula (Fin (6 + n) ⊕ Fin 0) :=
    (∼ ((PtTerm.rv (t cI)).equal PtTerm.rvZero)) ⊓
      ((∼ ((PtTerm.rv (t c'I)).equal PtTerm.rvZero)) ⊓
        ((∼ ((PtTerm.rv (t eI)).equal PtTerm.rvZero)) ⊓
          ((∼ ((PtTerm.rv (t e'I)).equal PtTerm.rvZero)) ⊓
            ((PtTerm.le (PtTerm.rv (t cI)) (PtTerm.rv (t c'I))) ⊓
              ((PtTerm.le (PtTerm.rv (t c'I)) (PtTerm.rv (t cI))) ⊓
                ((Formula.iInf fun i : Fin n => PtTerm.le (PtTerm.rv (t eI)) (PtTerm.rv (t (aI i)))) ⊓
                  ((Formula.iInf fun i : Fin n => PtTerm.le (PtTerm.rv (t e'I)) (PtTerm.rv (t (aI i)))) ⊓
                    PtTerm.le PtTerm.rvOne (PtTerm.rv (PtTerm.vfSub (t dI) (t d'I))))))))))
  have hβ : β.IsQF := by
    dsimp only [β]
    refine .inf (.not (.of_isAtomic (.equal _ _))) (.inf (.not (.of_isAtomic (.equal _ _)))
      (.inf (.not (.of_isAtomic (.equal _ _))) (.inf (.not (.of_isAtomic (.equal _ _)))
        (.inf (.of_isAtomic (.rel _ _)) (.inf (.of_isAtomic (.rel _ _))
          (.inf (isQF_iInf _ fun _ => (.of_isAtomic (.rel _ _)))
            (.inf (isQF_iInf _ fun _ => (.of_isAtomic (.rel _ _)))
              (.of_isAtomic (.rel _ _)))))))))
  have hβM (b : Fin (6 + n) → VF M) (hb : Holds ϖ β (vfAssign b)) :
      b cI ≠ 0 ∧ b c'I ≠ 0 ∧ b eI ≠ 0 ∧ b e'I ≠ 0 ∧ Valued.v (b cI) = Valued.v (b c'I) ∧
      InBox (b eI) (fun i => b (aI i)) ∧ InBox (b e'I) (fun i => b (aI i)) ∧
      b dI - b d'I ∈ ooSet := by
    simp only [β, t, holds_and, holds_iInf, holds_le, ptValue_rv, ptValue_var, ptValue_rvOne,
      ptValue_vfSub, vfAssign, Sum.elim_inl] at hb
    have hs : iVFAdd (b dI).val (iVFNeg (b d'I).val) = (b dI - b d'I).val := by
      rw [sub_eq_add_neg]; rfl
    refine ⟨(holds_radius (vfAssign b) (Sum.inl cI) (b cI) rfl).mp hb.1,
      (holds_radius (vfAssign b) (Sum.inl c'I) (b c'I) rfl).mp hb.2.1,
      (holds_radius (vfAssign b) (Sum.inl eI) (b eI) rfl).mp hb.2.2.1,
      (holds_radius (vfAssign b) (Sum.inl e'I) (b e'I) rfl).mp hb.2.2.2.1,
      le_antisymm ((modelValued_compatible (b cI) (b c'I)).mp hb.2.2.2.2.2.1)
        ((modelValued_compatible (b c'I) (b cI)).mp hb.2.2.2.2.1),
      fun i => (modelValued_compatible _ _).mp (hb.2.2.2.2.2.2.1 i),
      fun i => (modelValued_compatible _ _).mp (hb.2.2.2.2.2.2.2.1 i), ?_⟩
    have hdd := hb.2.2.2.2.2.2.2.2
    rw [hs, ← SpecialTransformations.Milestone0.RVCalc.rv_one
      (show M ⊨ Axioms.ACVF from inferInstance)] at hdd
    exact (mem_ooSet_iff_v _).mpr ((modelValued_compatible _ (1 : VF M)).mp hdd |>.trans_eq (Valuation.map_one _))
  have hH' := hH
  unfold UniformDist KCCFamily.RepresentsAt at hH'
  choose X F hF hrep hreal using hH'
  let U (b : Fin (6 + n) → VF M) := ext0 (fourierSetting hc S) b
  let hce₁ (b : Fin (6 + n) → VF M) :=
    sce_le (base_subset_ext0 (fourierSetting hc S) b) (coord_mem_ext0 _ cI) (coord_mem_ext0 _ eI)
  let hce₂ (b : Fin (6 + n) → VF M) :=
    sce_le (base_subset_ext0 (fourierSetting hc S) b) (coord_mem_ext0 _ c'I) (coord_mem_ext0 _ e'I)
  let hadj₁ (b : Fin (6 + n) → VF M) (q : Fin (6 + n)) :=
    adjoinPt_sub_base (hce₁ b) (Fin.append ![b q] (fun i => b (aI i)))
      (Fin.addCases (fun i => by rw [Subsingleton.elim i 0]; simpa [Fin.append_left] using coord_mem_ext0 (S := fourierSetting hc S) b q)
        (fun i => by simpa [Fin.append_right] using coord_mem_ext0 (S := fourierSetting hc S) b (aI i)))
  let hadj₂ (b : Fin (6 + n) → VF M) (q : Fin (6 + n)) :=
    adjoinPt_sub_base (hce₂ b) (Fin.append ![b q] (fun i => b (aI i)))
      (Fin.addCases (fun i => by rw [Subsingleton.elim i 0]; simpa [Fin.append_left] using coord_mem_ext0 (S := fourierSetting hc S) b q)
        (fun i => by simpa [Fin.append_right] using coord_mem_ext0 (S := fourierSetting hc S) b (aI i)))
  obtain ⟨N₀, hN₀⟩ := bridge_four_families hc ϖ hU S hS β hβ
    H.k H.ε H.hε
    (fun j => distFibreCode (H.code j) cI eI dI aI)
    (fun j => distFibreCode (H.code j) cI eI d'I aI)
    (fun j => distFibreCode_isQF (H.qf j) _ _ _ _)
    (fun j => distFibreCode_isQF (H.qf j) _ _ _ _)
    H.k H.ε H.hε
    (fun j => distFibreCode (H.code j) c'I e'I dI aI)
    (fun j => distFibreCode (H.code j) c'I e'I d'I aI)
    (fun j => distFibreCode_isQF (H.qf j) _ _ _ _)
    (fun j => distFibreCode_isQF (H.qf j) _ _ _ _)
    (fun b hb j => Bounded.extObj (hadj₁ b dI) (Bounded.fibreObject
      (X (b cI) (b eI) (hβM b hb).1 (hβM b hb).2.2.1 j) (Fin.append ![b dI] (fun i => b (aI i)))))
    (fun b hb j => Bounded.extObj (hadj₁ b d'I) (Bounded.fibreObject
      (X (b cI) (b eI) (hβM b hb).1 (hβM b hb).2.2.1 j) (Fin.append ![b d'I] (fun i => b (aI i)))))
    (fun b hb j => Bounded.extObj (hadj₂ b dI) (Bounded.fibreObject
      (X (b c'I) (b e'I) (hβM b hb).2.1 (hβM b hb).2.2.2.1 j) (Fin.append ![b dI] (fun i => b (aI i)))))
    (fun b hb j => Bounded.extObj (hadj₂ b d'I) (Bounded.fibreObject
      (X (b c'I) (b e'I) (hβM b hb).2.1 (hβM b hb).2.2.2.1 j) (Fin.append ![b d'I] (fun i => b (aI i)))))
    (fun b hb j C hC => distFibreCode_realizesIn hc ϖ S b cI eI dI aI _ (H.code j) C hC
      (hreal _ _ (hβM b hb).1 (hβM b hb).2.2.1 j))
    (fun b hb j C hC => distFibreCode_realizesIn hc ϖ S b cI eI d'I aI _ (H.code j) C hC
      (hreal _ _ (hβM b hb).1 (hβM b hb).2.2.1 j))
    (fun b hb j C hC => distFibreCode_realizesIn hc ϖ S b c'I e'I dI aI _ (H.code j) C hC
      (hreal _ _ (hβM b hb).2.1 (hβM b hb).2.2.2.1 j))
    (fun b hb j C hC => distFibreCode_realizesIn hc ϖ S b c'I e'I d'I aI _ (H.code j) C hC
      (hreal _ _ (hβM b hb).2.1 (hβM b hb).2.2.2.1 j))
    (fun b hb => by
      have hm := hβM b hb
      have hcmp := D.compat (U b) (base_subset_ext0 _ b) (b cI) (b c'I) (b eI) (b e'I)
        hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1 (coord_mem_ext0 _ cI) (coord_mem_ext0 _ c'I)
        (coord_mem_ext0 _ eI) (coord_mem_ext0 _ e'I) hm.2.2.2.2.1 (fun i => b (aI i))
        (fun i => coord_mem_ext0 _ (aI i)) hm.2.2.2.2.2.1 hm.2.2.2.2.2.2.1
      rw [← hF (b cI) (b eI) hm.1 hm.2.2.1, ← hF (b c'I) (b e'I) hm.2.1 hm.2.2.2.1] at hcmp
      have hinv := signed_compatibility (F (b cI) (b eI) hm.1 hm.2.2.1)
        (F (b c'I) (b e'I) hm.2.1 hm.2.2.2.1) (fun i => b (aI i)) (fun i => b (aI i))
        (hce₁ b) (hce₂ b) (fun i => coord_mem_ext0 _ (aI i)) (fun i => coord_mem_ext0 _ (aI i))
        hcmp ![b dI] ![b d'I]
        (fun i => by rw [Subsingleton.elim i 0]; exact coord_mem_ext0 (S := fourierSetting hc S) b dI)
        (fun i => by rw [Subsingleton.elim i 0]; exact coord_mem_ext0 (S := fourierSetting hc S) b d'I)
        hm.2.2.2.2.2.2.2 H.k H.ε (X _ _ hm.1 hm.2.2.1) H.hε (hrep _ _ hm.1 hm.2.2.1)
        H.k H.ε (X _ _ hm.2.1 hm.2.2.2.1) H.hε (hrep _ _ hm.2.1 hm.2.2.2.1)
      simpa only [Bounded.valueAt, Bounded.baseChangeKRC_toKRC, Bounded.baseChange_cls] using hinv)
  obtain ⟨N₁, hN₁⟩ := distFamilySupport_bound_eventually hc ϖ hU S hS D H hH
  refine ⟨max N₀ N₁, fun L hL ψ hψ c c' e e' a hc0 hc'0 he0 he'0 hord hae hae' => ?_⟩
  obtain ⟨u₁, hu₁⟩ := hN₁ L ((le_max_right _ _).trans_lt hL) c e hc0 he0
  obtain ⟨u₂, hu₂⟩ := hN₁ L ((le_max_right _ _).trans_lt hL) c' e' hc'0 he'0
  have hfin₁ : (Function.support fun q : L.carrier ⧸ mmSub L.carrier =>
      familyLocalCoeff H L ![c, e] a (Quotient.out q)).Finite :=
    (closedBall_cosets_finite u₁).subset fun q hq => by
      by_contra hnot; exact hq (hu₁ a (Quotient.out q) hnot)
  have hfin₂ : (Function.support fun q : L.carrier ⧸ mmSub L.carrier =>
      familyLocalCoeff H L ![c', e'] a (Quotient.out q)).Finite :=
    (closedBall_cosets_finite u₂).subset fun q hq => by
      by_contra hnot; exact hq (hu₂ a (Quotient.out q) hnot)
  change spPsi (fun d => familyLocalCoeff H L ![c, e] a d) ψ =
    spPsi (fun d => familyLocalCoeff H L ![c', e'] a d) ψ
  refine spPsi_sub_eq_zero hfin₁ hfin₂ (fun d u hu => ?_) hψ
  let b : Fin (6 + n) → L.carrier := Fin.append ![c, c', e, e', d + u, d] a
  have hbc : b cI = c := by simp [b, cI, Fin.append_left]
  have hbc' : b c'I = c' := by simp [b, c'I, Fin.append_left]
  have hbe : b eI = e := by simp [b, eI, Fin.append_left]
  have hbe' : b e'I = e' := by simp [b, e'I, Fin.append_left]
  have hbd : b dI = d + u := by simp [b, dI, Fin.append_left]
  have hbd' : b d'I = d := by simp [b, d'I, Fin.append_left]
  have hpt : (fun i => b (aI i)) = a := funext (Fin.append_right _ a)
  have hbL : L.HoldsAt β b Fin.elim0 := by
    change Holds L.pt β (L.assign b Fin.elim0)
    simp only [β, t, holds_and, holds_not, holds_iInf, holds_le, holds_rvEqZero, ptValue_rv,
      ptValue_var, ptValue_rvOne, ptValue_vfSub, PointedLocalField.assign, mixedAssign,
      Sum.elim_inl, rvMap_eq, rvZero_eq, rvOne_eq, le_inr, vfNeg_eq, vfAdd_eq,
      _root_.RVCalc.vrv_rv, _root_.RVCalc.rv_eq_none_iff, Sum.inr.injEq, value_one,
      ← sub_eq_add_neg, hbc, hbc', hbe, hbe', hbd, hbd']
    have hvc : vL L.carrier c = vL L.carrier c' :=
      le_antisymm ((vL_le_iff hc0 hc'0).mpr hord.ge) ((vL_le_iff hc'0 hc0).mpr hord.le)
    refine ⟨hc0, hc'0, he0, he'0, hvc.ge, hvc.le,
      fun i => by rw [congrFun hpt i]; exact ((uniformInBoxL_iff he0 a).mp hae) i,
      fun i => by rw [congrFun hpt i]; exact ((uniformInBoxL_iff he'0 a).mp hae') i, ?_⟩
    rw [add_sub_cancel_left]
    exact hu
  have heq := (hN₀ L ((le_max_left _ _).trans_lt hL) b hbL).2
  simpa only [familyLocalCoeff, distFibreCode_volL, hbc, hbc', hbe, hbe', hbd, hbd', hpt] using heq

set_option maxHeartbeats 1600000 in
include hU hS in
/-- Specialization of `Dist.inv`: `H.loc L ψ ![c, e] a = H.loc L ψ ![c, e] a'` when
`a' ∈ cube L.carrier a (ordZ L.carrier c)` and `a, a' ∈ InBoxL e`. -/
private theorem distInvLoc_eventually {n : ℕ}
    (D : Dist (fourierSetting hc S) n) (H : KCCFamily 2 n) (hH : UniformDist hc ϖ S D H) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier,
      ∀ (c e : L.carrier) (a a' : Fin n → L.carrier),
        c ≠ 0 → e ≠ 0 → InBoxL e a → InBoxL e a' → a' ∈ cube L.carrier a (ordZ L.carrier c) →
        H.loc L ψ ![c, e] a = H.loc L ψ ![c, e] a' := by
  let t (i : Fin ((4 + n) + n)) : LRVpt.Term (Fin ((4 + n) + n) ⊕ Fin 0) := Term.var (Sum.inl i)
  let cI : Fin ((4 + n) + n) := Fin.castAdd n (Fin.castAdd n 0)
  let eI : Fin ((4 + n) + n) := Fin.castAdd n (Fin.castAdd n 1)
  let dI : Fin ((4 + n) + n) := Fin.castAdd n (Fin.castAdd n 2)
  let d'I : Fin ((4 + n) + n) := Fin.castAdd n (Fin.castAdd n 3)
  let aI : Fin n → Fin ((4 + n) + n) := fun i => Fin.castAdd n (Fin.natAdd 4 i)
  let a'I : Fin n → Fin ((4 + n) + n) := Fin.natAdd (4 + n)
  let β : LRVpt.Formula (Fin ((4 + n) + n) ⊕ Fin 0) :=
    (∼ ((PtTerm.rv (t cI)).equal PtTerm.rvZero)) ⊓
      ((∼ ((PtTerm.rv (t eI)).equal PtTerm.rvZero)) ⊓
        ((Formula.iInf fun i : Fin n => PtTerm.le (PtTerm.rv (t eI)) (PtTerm.rv (t (aI i)))) ⊓
          ((Formula.iInf fun i : Fin n => PtTerm.le (PtTerm.rv (t eI)) (PtTerm.rv (t (a'I i)))) ⊓
            ((Formula.iInf fun i : Fin n =>
              ∼ (PtTerm.le (PtTerm.rv (PtTerm.vfSub (t (aI i)) (t (a'I i)))) (PtTerm.rv (t cI)))) ⊓
              PtTerm.le PtTerm.rvOne (PtTerm.rv (PtTerm.vfSub (t dI) (t d'I)))))))
  have hβ : β.IsQF := by
    dsimp only [β]
    refine .inf (.not (.of_isAtomic (.equal _ _))) (.inf (.not (.of_isAtomic (.equal _ _)))
      (.inf (isQF_iInf _ fun _ => (.of_isAtomic (.rel _ _)))
        (.inf (isQF_iInf _ fun _ => (.of_isAtomic (.rel _ _)))
          (.inf (isQF_iInf _ fun _ => (.not (.of_isAtomic (.rel _ _))))
            (.of_isAtomic (.rel _ _))))))
  have hβM (b : Fin ((4 + n) + n) → VF M) (hb : Holds ϖ β (vfAssign b)) :
      b cI ≠ 0 ∧ b eI ≠ 0 ∧ InBox (b eI) (fun i => b (aI i)) ∧ InBox (b eI) (fun i => b (a'I i)) ∧
      (∀ i, Valued.v (b (aI i) - b (a'I i)) < Valued.v (b cI)) ∧ b dI - b d'I ∈ ooSet := by
    simp only [β, t, holds_and, holds_iInf, holds_le, ptValue_rv, ptValue_var,
      ptValue_rvOne, ptValue_vfSub, vfAssign, Sum.elim_inl] at hb
    have hsub (x y : VF M) : iVFAdd x.val (iVFNeg y.val) = (x - y).val := by
      rw [sub_eq_add_neg]; rfl
    refine ⟨(holds_radius (vfAssign b) (Sum.inl cI) (b cI) rfl).mp hb.1,
      (holds_radius (vfAssign b) (Sum.inl eI) (b eI) rfl).mp hb.2.1,
      fun i => (modelValued_compatible _ _).mp (hb.2.2.1 i),
      fun i => (modelValued_compatible _ _).mp (hb.2.2.2.1 i),
      fun i => (v_lt_iff_not_iLe _ _).mpr (by
        have hi := hb.2.2.2.2.1 i
        simp only [holds_not, holds_le, ptValue_rv, ptValue_var, ptValue_vfSub,
          Sum.elim_inl, hsub] at hi
        exact hi), ?_⟩
    have hdd := hb.2.2.2.2.2
    rw [hsub, ← SpecialTransformations.Milestone0.RVCalc.rv_one
      (show M ⊨ Axioms.ACVF from inferInstance)] at hdd
    exact (mem_ooSet_iff_v _).mpr ((modelValued_compatible _ (1 : VF M)).mp hdd |>.trans_eq (Valuation.map_one _))
  have hH' := hH
  unfold UniformDist KCCFamily.RepresentsAt at hH'
  choose X F hF hrep hreal using hH'
  let U (b : Fin ((4 + n) + n) → VF M) := ext0 (fourierSetting hc S) b
  let hce (b : Fin ((4 + n) + n) → VF M) :=
    sce_le (base_subset_ext0 (fourierSetting hc S) b) (coord_mem_ext0 _ cI) (coord_mem_ext0 _ eI)
  let hadj (b : Fin ((4 + n) + n) → VF M) (q : Fin ((4 + n) + n)) (pI : Fin n → Fin ((4 + n) + n)) :=
    adjoinPt_sub_base (hce b) (Fin.append ![b q] (fun i => b (pI i)))
      (Fin.addCases (fun i => by rw [Subsingleton.elim i 0]; simpa [Fin.append_left] using coord_mem_ext0 (S := fourierSetting hc S) b q)
        (fun i => by simpa [Fin.append_right] using coord_mem_ext0 (S := fourierSetting hc S) b (pI i)))
  obtain ⟨N₀, hN₀⟩ := bridge_four_families hc ϖ hU S hS β hβ
    H.k H.ε H.hε
    (fun j => distFibreCode (H.code j) cI eI dI aI)
    (fun j => distFibreCode (H.code j) cI eI d'I aI)
    (fun j => distFibreCode_isQF (H.qf j) _ _ _ _)
    (fun j => distFibreCode_isQF (H.qf j) _ _ _ _)
    H.k H.ε H.hε
    (fun j => distFibreCode (H.code j) cI eI dI a'I)
    (fun j => distFibreCode (H.code j) cI eI d'I a'I)
    (fun j => distFibreCode_isQF (H.qf j) _ _ _ _)
    (fun j => distFibreCode_isQF (H.qf j) _ _ _ _)
    (fun b hb j => Bounded.extObj (hadj b dI aI) (Bounded.fibreObject
      (X (b cI) (b eI) (hβM b hb).1 (hβM b hb).2.1 j) (Fin.append ![b dI] (fun i => b (aI i)))))
    (fun b hb j => Bounded.extObj (hadj b d'I aI) (Bounded.fibreObject
      (X (b cI) (b eI) (hβM b hb).1 (hβM b hb).2.1 j) (Fin.append ![b d'I] (fun i => b (aI i)))))
    (fun b hb j => Bounded.extObj (hadj b dI a'I) (Bounded.fibreObject
      (X (b cI) (b eI) (hβM b hb).1 (hβM b hb).2.1 j) (Fin.append ![b dI] (fun i => b (a'I i)))))
    (fun b hb j => Bounded.extObj (hadj b d'I a'I) (Bounded.fibreObject
      (X (b cI) (b eI) (hβM b hb).1 (hβM b hb).2.1 j) (Fin.append ![b d'I] (fun i => b (a'I i)))))
    (fun b hb j C hC => distFibreCode_realizesIn hc ϖ S b cI eI dI aI _ (H.code j) C hC
      (hreal _ _ (hβM b hb).1 (hβM b hb).2.1 j))
    (fun b hb j C hC => distFibreCode_realizesIn hc ϖ S b cI eI d'I aI _ (H.code j) C hC
      (hreal _ _ (hβM b hb).1 (hβM b hb).2.1 j))
    (fun b hb j C hC => distFibreCode_realizesIn hc ϖ S b cI eI dI a'I _ (H.code j) C hC
      (hreal _ _ (hβM b hb).1 (hβM b hb).2.1 j))
    (fun b hb j C hC => distFibreCode_realizesIn hc ϖ S b cI eI d'I a'I _ (H.code j) C hC
      (hreal _ _ (hβM b hb).1 (hβM b hb).2.1 j))
    (fun b hb => by
      have hm := hβM b hb
      have hinvD := D.inv (U b) (base_subset_ext0 _ b) (b cI) (b eI) hm.1 hm.2.1
        (coord_mem_ext0 _ cI) (coord_mem_ext0 _ eI) (fun i => b (aI i)) (fun i => b (a'I i))
        (fun i => coord_mem_ext0 _ (aI i)) (fun i => coord_mem_ext0 _ (a'I i))
        hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2.1
      rw [← hF (b cI) (b eI) hm.1 hm.2.1] at hinvD
      have hinv := signed_compatibility (F (b cI) (b eI) hm.1 hm.2.1)
        (F (b cI) (b eI) hm.1 hm.2.1) (fun i => b (aI i)) (fun i => b (a'I i))
        (hce b) (hce b) (fun i => coord_mem_ext0 _ (aI i)) (fun i => coord_mem_ext0 _ (a'I i))
        hinvD ![b dI] ![b d'I]
        (fun i => by rw [Subsingleton.elim i 0]; exact coord_mem_ext0 (S := fourierSetting hc S) b dI)
        (fun i => by rw [Subsingleton.elim i 0]; exact coord_mem_ext0 (S := fourierSetting hc S) b d'I)
        hm.2.2.2.2.2 H.k H.ε (X _ _ hm.1 hm.2.1) H.hε (hrep _ _ hm.1 hm.2.1)
        H.k H.ε (X _ _ hm.1 hm.2.1) H.hε (hrep _ _ hm.1 hm.2.1)
      simpa only [Bounded.valueAt, Bounded.baseChangeKRC_toKRC, Bounded.baseChange_cls] using hinv)
  obtain ⟨N₁, hN₁⟩ := distFamilySupport_bound_eventually hc ϖ hU S hS D H hH
  refine ⟨max N₀ N₁, fun L hL ψ hψ c e a a' hc0 he0 hae ha'e haa' => ?_⟩
  obtain ⟨u, hu⟩ := hN₁ L ((le_max_right _ _).trans_lt hL) c e hc0 he0
  have hfin₁ : (Function.support fun q : L.carrier ⧸ mmSub L.carrier =>
      familyLocalCoeff H L ![c, e] a (Quotient.out q)).Finite :=
    (closedBall_cosets_finite u).subset fun q hq => by
      by_contra hnot; exact hq (hu a (Quotient.out q) hnot)
  have hfin₂ : (Function.support fun q : L.carrier ⧸ mmSub L.carrier =>
      familyLocalCoeff H L ![c, e] a' (Quotient.out q)).Finite :=
    (closedBall_cosets_finite u).subset fun q hq => by
      by_contra hnot; exact hq (hu a' (Quotient.out q) hnot)
  change spPsi (fun d => familyLocalCoeff H L ![c, e] a d) ψ =
    spPsi (fun d => familyLocalCoeff H L ![c, e] a' d) ψ
  refine spPsi_sub_eq_zero hfin₁ hfin₂ (fun d v hv => ?_) hψ
  let b : Fin ((4 + n) + n) → L.carrier := Fin.append (Fin.append ![c, e, d + v, d] a) a'
  have hba : (fun i => b (aI i)) = a := funext fun i => by
    simp [b, aI, Fin.append_left, Fin.append_right]
  have hba' : (fun i => b (a'I i)) = a' := funext fun i => by
    simp [b, a'I, Fin.append_right]
  have hbc : b cI = c := by simp [b, cI, Fin.append_left]
  have hbe : b eI = e := by simp [b, eI, Fin.append_left]
  have hbd : b dI = d + v := by simp [b, dI, Fin.append_left]
  have hbd' : b d'I = d := by simp [b, d'I, Fin.append_left]
  have hbL : L.HoldsAt β b Fin.elim0 := by
    change Holds L.pt β (L.assign b Fin.elim0)
    simp only [β, t, holds_and, holds_not, holds_iInf, holds_le, holds_rvEqZero, ptValue_rv,
      ptValue_var, ptValue_rvOne, ptValue_vfSub, PointedLocalField.assign, mixedAssign,
      Sum.elim_inl, rvMap_eq, rvZero_eq, rvOne_eq, le_inr, vfNeg_eq, vfAdd_eq,
      _root_.RVCalc.vrv_rv, _root_.RVCalc.rv_eq_none_iff, Sum.inr.injEq, value_one,
      ← sub_eq_add_neg, not_le]
    refine ⟨hbc.symm ▸ hc0, hbe.symm ▸ he0,
      fun i => by rw [hbe, congrFun hba i]; exact ((uniformInBoxL_iff he0 a).mp hae) i,
      fun i => by rw [hbe, congrFun hba' i]; exact ((uniformInBoxL_iff he0 a').mp ha'e) i,
      fun i => ?_, ?_⟩
    · rw [hbc, congrFun hba i, congrFun hba' i]
      have hlt := (cube_mem_iff_vL_lt L.carrier a hc0 a').mp haa' i
      rwa [show a i - a' i = -(a' i - a i) by ring, Valuation.map_neg]
    · rw [hbd, hbd', add_sub_cancel_left]; exact hv
  have heq := (hN₀ L ((le_max_left _ _).trans_lt hL) b hbL).2
  simpa only [familyLocalCoeff, distFibreCode_volL, hbc, hbe, hbd, hbd', hba, hba'] using heq

/-- Parameter selector for `ballPintCode` on a 2-parameter distribution `(c', e, c, d, a)` inside
`Fin (5 + n)`. -/
private def cohBallSelect (n : ℕ) (dIdx : Fin (5 + n)) :
    Fin ((2 + 2) + n) → Fin (5 + n) :=
  Fin.addCases
    (Fin.addCases
      (Fin.cases (Fin.castAdd n 1) (fun _ => Fin.castAdd n 2))
      (Fin.cases (Fin.castAdd n 0) (fun _ => dIdx)))
    (Fin.natAdd 5)

private theorem cohBallSelect_eq {K : Type} {n : ℕ} (b : Fin (5 + n) → K) (dIdx : Fin (5 + n)) :
    b ∘ cohBallSelect n dIdx =
      Fin.append (Fin.append ![b (Fin.castAdd n 1), b (Fin.castAdd n 2)]
        ![b (Fin.castAdd n 0), b dIdx]) (b ∘ Fin.natAdd 5) := by
  funext u
  refine Fin.addCases (fun j => ?_) (fun j => ?_) u
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) j <;> (fin_cases l <;> rfl)
  · simp [cohBallSelect]

set_option maxHeartbeats 1800000 in
include hU hS in
/-- Specialization of `Dist.coh`:
`((dxMeasure n (cube 0 (ordZ c'))).toReal : ℂ) * H.loc L ψ ![c, e] a = ∫ x in cube a (ordZ c), H.loc L ψ ![c', e] x ∂dx`. -/
private theorem distCohLoc_eventually {n : ℕ}
    (D : Dist (fourierSetting hc S) n) (H : KCCFamily 2 n) (hH : UniformDist hc ϖ S D H) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier,
      ∀ (c c' e : L.carrier) (a : Fin n → L.carrier),
        c ≠ 0 → c' ≠ 0 → e ≠ 0 →
        vL L.carrier c' ≤ vL L.carrier c → vL L.carrier c ≤ vL L.carrier e → InBoxL e a →
        ((dxMeasure L.carrier n (cube L.carrier 0 (ordZ L.carrier c'))).toReal : ℂ) *
          H.loc L ψ ![c, e] a =
        ∫ x in cube L.carrier a (ordZ L.carrier c), H.loc L ψ ![c', e] x ∂(dxMeasure L.carrier n) := by
  let t (i : Fin (5 + n)) : LRVpt.Term (Fin (5 + n) ⊕ Fin 0) := Term.var (Sum.inl i)
  let cI : Fin (5 + n) := Fin.castAdd n 0
  let c'I : Fin (5 + n) := Fin.castAdd n 1
  let eI : Fin (5 + n) := Fin.castAdd n 2
  let dI : Fin (5 + n) := Fin.castAdd n 3
  let d'I : Fin (5 + n) := Fin.castAdd n 4
  let aI : Fin n → Fin (5 + n) := Fin.natAdd 5
  let β : LRVpt.Formula (Fin (5 + n) ⊕ Fin 0) :=
    (∼ ((PtTerm.rv (t cI)).equal PtTerm.rvZero)) ⊓
      ((∼ ((PtTerm.rv (t c'I)).equal PtTerm.rvZero)) ⊓
        ((∼ ((PtTerm.rv (t eI)).equal PtTerm.rvZero)) ⊓
          ((PtTerm.le (PtTerm.rv (t cI)) (PtTerm.rv (t c'I))) ⊓
            ((PtTerm.le (PtTerm.rv (t eI)) (PtTerm.rv (t cI))) ⊓
              ((Formula.iInf fun i : Fin n => PtTerm.le (PtTerm.rv (t eI)) (PtTerm.rv (t (aI i)))) ⊓
                PtTerm.le PtTerm.rvOne (PtTerm.rv (PtTerm.vfSub (t dI) (t d'I))))))))
  have hβ : β.IsQF := by
    dsimp only [β]
    refine .inf (.not (.of_isAtomic (.equal _ _))) (.inf (.not (.of_isAtomic (.equal _ _)))
      (.inf (.not (.of_isAtomic (.equal _ _))) (.inf (.of_isAtomic (.rel _ _))
        (.inf (.of_isAtomic (.rel _ _)) (.inf (isQF_iInf _ fun _ => (.of_isAtomic (.rel _ _)))
          (.of_isAtomic (.rel _ _)))))))
  have hβM (b : Fin (5 + n) → VF M) (hb : Holds ϖ β (vfAssign b)) :
      b cI ≠ 0 ∧ b c'I ≠ 0 ∧ b eI ≠ 0 ∧ Valued.v (b c'I) ≤ Valued.v (b cI) ∧
      Valued.v (b cI) ≤ Valued.v (b eI) ∧ InBox (b eI) (fun i => b (aI i)) ∧
      b dI - b d'I ∈ ooSet := by
    simp only [β, t, holds_and, holds_iInf, holds_le, ptValue_rv, ptValue_var, ptValue_rvOne,
      ptValue_vfSub, vfAssign, Sum.elim_inl] at hb
    have hs : iVFAdd (b dI).val (iVFNeg (b d'I).val) = (b dI - b d'I).val := by
      rw [sub_eq_add_neg]; rfl
    refine ⟨(holds_radius (vfAssign b) (Sum.inl cI) (b cI) rfl).mp hb.1,
      (holds_radius (vfAssign b) (Sum.inl c'I) (b c'I) rfl).mp hb.2.1,
      (holds_radius (vfAssign b) (Sum.inl eI) (b eI) rfl).mp hb.2.2.1,
      (modelValued_compatible (b c'I) (b cI)).mp hb.2.2.2.1,
      (modelValued_compatible (b cI) (b eI)).mp hb.2.2.2.2.1,
      fun i => (modelValued_compatible _ _).mp (hb.2.2.2.2.2.1 i), ?_⟩
    have hdd := hb.2.2.2.2.2.2
    rw [hs, ← SpecialTransformations.Milestone0.RVCalc.rv_one
      (show M ⊨ Axioms.ACVF from inferInstance)] at hdd
    exact (mem_ooSet_iff_v _).mpr ((modelValued_compatible _ (1 : VF M)).mp hdd |>.trans_eq (Valuation.map_one _))
  have hH' := hH
  unfold UniformDist KCCFamily.RepresentsAt at hH'
  choose X F hF hrep hreal using hH'
  let U (b : Fin (5 + n) → VF M) := ext0 (fourierSetting hc S) b
  let hce₁ (b : Fin (5 + n) → VF M) :=
    sce_le (base_subset_ext0 (fourierSetting hc S) b) (coord_mem_ext0 _ cI) (coord_mem_ext0 _ eI)
  let hce₂ (b : Fin (5 + n) → VF M) :=
    sce_le (base_subset_ext0 (fourierSetting hc S) b) (coord_mem_ext0 _ c'I) (coord_mem_ext0 _ eI)
  let hadj₁ (b : Fin (5 + n) → VF M) (q : Fin (5 + n)) :=
    adjoinPt_sub_base (hce₁ b) (Fin.append ![b q] (fun i => b (aI i)))
      (Fin.addCases (fun i => by rw [Subsingleton.elim i 0]; simpa [Fin.append_left] using coord_mem_ext0 (S := fourierSetting hc S) b q)
        (fun i => by simpa [Fin.append_right] using coord_mem_ext0 (S := fourierSetting hc S) b (aI i)))
  let hadjD (b : Fin (5 + n) → VF M) (q : Fin (5 + n)) :=
    adjoinPt_sub_base (S := U b) subset_rfl ![b q]
      (fun i => by rw [Subsingleton.elim i 0]; exact coord_mem_ext0 (S := fourierSetting hc S) b q)
  let A₁ (j : Fin H.r) := mulOPowCode n c'I (distFibreCode (H.code j) cI eI dI aI)
  let A₁' (j : Fin H.r) := mulOPowCode n c'I (distFibreCode (H.code j) cI eI d'I aI)
  let A₂ (j : Fin H.r) := relabelParams (ballPintCode (H.code j)) (Sum.map (cohBallSelect n dI) id)
  let A₂' (j : Fin H.r) := relabelParams (ballPintCode (H.code j)) (Sum.map (cohBallSelect n d'I) id)
  obtain ⟨N₀, hN₀⟩ := bridge_four_families hc ϖ hU S hS β hβ
    (fun j => n + H.k j) H.ε H.hε A₁ A₁'
    (fun j => mulOPowCode_isQF n c'I (distFibreCode_isQF (H.qf j) _ _ _ _))
    (fun j => mulOPowCode_isQF n c'I (distFibreCode_isQF (H.qf j) _ _ _ _))
    (fun j => n + H.k j) H.ε H.hε A₂ A₂'
    (fun j => relabelParams_qf (ballPintCode_isQF (H.qf j)) _)
    (fun j => relabelParams_qf (ballPintCode_isQF (H.qf j)) _)
    (fun b hb j => DiamondProduct.VFObject.product hc
      (oPowObj (U b) n (b c'I) (hβM b hb).2.1 (coord_mem_ext0 _ c'I))
      (Bounded.extObj (hadj₁ b dI) (Bounded.fibreObject
        (X (b cI) (b eI) (hβM b hb).1 (hβM b hb).2.2.1 j) (Fin.append ![b dI] (fun i => b (aI i))))))
    (fun b hb j => DiamondProduct.VFObject.product hc
      (oPowObj (U b) n (b c'I) (hβM b hb).2.1 (coord_mem_ext0 _ c'I))
      (Bounded.extObj (hadj₁ b d'I) (Bounded.fibreObject
        (X (b cI) (b eI) (hβM b hb).1 (hβM b hb).2.2.1 j) (Fin.append ![b d'I] (fun i => b (aI i))))))
    (fun b hb j => Bounded.extObj (hadjD b dI) (Bounded.fibreObject
      (Bounded.permObj (finCongr (Nat.add_assoc 1 n (H.k j)))
        (restrictBallObj (U b) (fun i => b (aI i)) (b cI) (hβM b hb).1
          (fun i => coord_mem_ext0 _ (aI i)) (coord_mem_ext0 _ cI)
          (Bounded.extObj (hce₂ b) (X (b c'I) (b eI) (hβM b hb).2.1 (hβM b hb).2.2.1 j))))
      ![b dI]))
    (fun b hb j => Bounded.extObj (hadjD b d'I) (Bounded.fibreObject
      (Bounded.permObj (finCongr (Nat.add_assoc 1 n (H.k j)))
        (restrictBallObj (U b) (fun i => b (aI i)) (b cI) (hβM b hb).1
          (fun i => coord_mem_ext0 _ (aI i)) (coord_mem_ext0 _ cI)
          (Bounded.extObj (hce₂ b) (X (b c'I) (b eI) (hβM b hb).2.1 (hβM b hb).2.2.1 j))))
      ![b d'I]))
    (fun b hb j C hC => mulOPowCode_realizesIn hc ϖ (U b) n c'I b (hβM b hb).2.1
      (coord_mem_ext0 _ c'I) _ _ C hC
      (distFibreCode_realizesIn hc ϖ S b cI eI dI aI _ (H.code j) C hC
        (hreal _ _ (hβM b hb).1 (hβM b hb).2.2.1 j)))
    (fun b hb j C hC => mulOPowCode_realizesIn hc ϖ (U b) n c'I b (hβM b hb).2.1
      (coord_mem_ext0 _ c'I) _ _ C hC
      (distFibreCode_realizesIn hc ϖ S b cI eI d'I aI _ (H.code j) C hC
        (hreal _ _ (hβM b hb).1 (hβM b hb).2.2.1 j)))
    (fun b hb j C hC => by
      apply relabelParams_realizesIn
      have hsel : vfAssign b ∘ Sum.map (cohBallSelect n dI) id =
          vfAssign (Fin.append (Fin.append ![b c'I, b eI] ![b cI, b dI]) (fun i => b (aI i))) := by
        change vfAssign b ∘ Sum.map (cohBallSelect n dI) id =
          vfAssign (Fin.append (Fin.append ![b (Fin.castAdd n 1), b (Fin.castAdd n 2)]
            ![b (Fin.castAdd n 0), b dI]) (b ∘ Fin.natAdd 5))
        rw [← cohBallSelect_eq b dI]
        funext u; cases u with | inl l => rfl | inr l => exact l.elim0
      rw [hsel, Bounded.extObj_comp]
      exact ballPintCode_realizesIn hc ϖ (T := U b) ![b c'I, b eI] (b cI) (b dI) (fun i => b (aI i))
        (hβM b hb).1 (fun i => coord_mem_ext0 _ (aI i)) (coord_mem_ext0 _ cI) _ (H.code j) C
        ((hadjD b dI).trans hC) (by
          rw [Bounded.extObj_comp]
          exact hreal (b c'I) (b eI) (hβM b hb).2.1 (hβM b hb).2.2.1 j C
            ((hce₂ b).trans ((Bounded.subset_adjoinPt _ _).trans ((hadjD b dI).trans hC)))))
    (fun b hb j C hC => by
      apply relabelParams_realizesIn
      have hsel : vfAssign b ∘ Sum.map (cohBallSelect n d'I) id =
          vfAssign (Fin.append (Fin.append ![b c'I, b eI] ![b cI, b d'I]) (fun i => b (aI i))) := by
        change vfAssign b ∘ Sum.map (cohBallSelect n d'I) id =
          vfAssign (Fin.append (Fin.append ![b (Fin.castAdd n 1), b (Fin.castAdd n 2)]
            ![b (Fin.castAdd n 0), b d'I]) (b ∘ Fin.natAdd 5))
        rw [← cohBallSelect_eq b d'I]
        funext u; cases u with | inl l => rfl | inr l => exact l.elim0
      rw [hsel, Bounded.extObj_comp]
      exact ballPintCode_realizesIn hc ϖ (T := U b) ![b c'I, b eI] (b cI) (b d'I) (fun i => b (aI i))
        (hβM b hb).1 (fun i => coord_mem_ext0 _ (aI i)) (coord_mem_ext0 _ cI) _ (H.code j) C
        ((hadjD b d'I).trans hC) (by
          rw [Bounded.extObj_comp]
          exact hreal (b c'I) (b eI) (hβM b hb).2.1 (hβM b hb).2.2.1 j C
            ((hce₂ b).trans ((Bounded.subset_adjoinPt _ _).trans ((hadjD b d'I).trans hC)))))
    (fun b hb => by
      have hm := hβM b hb
      have hcoh := D.coh (U b) (base_subset_ext0 _ b) (b cI) (b c'I) (b eI)
        hm.1 hm.2.1 hm.2.2.1 (coord_mem_ext0 _ cI) (coord_mem_ext0 _ c'I) (coord_mem_ext0 _ eI)
        (fun i => b (aI i)) (fun i => coord_mem_ext0 _ (aI i)) hm.2.2.2.1 hm.2.2.2.2.2.1
        hm.2.2.2.2.1
      rw [← hF (b cI) (b eI) hm.1 hm.2.2.1, ← hF (b c'I) (b eI) hm.2.1 hm.2.2.1] at hcoh
      obtain ⟨Grep, hG1, hG2⟩ := irep_restrictBall (hce₂ b) (F (b c'I) (b eI) hm.2.1 hm.2.2.1)
        H.k H.ε (X _ _ hm.2.1 hm.2.2.1) H.hε (hrep _ _ hm.2.1 hm.2.2.1)
        (fun i => b (aI i)) (b cI) hm.1 (fun i => coord_mem_ext0 _ (aI i)) (coord_mem_ext0 _ cI)
      rw [valAt_mk_eq_irepSliceOmega, ← hG2, integralIFn_mk] at hcoh
      have hmk : Ideal.Quotient.mk (fnVOIdeal (U b))
          (algebraMap (KR (U b)) (FnOmega (U b)) (oPow' (U b) n (b c'I) hm.2.1 (coord_mem_ext0 _ c'I)) *
            irepSliceOmega (F (b cI) (b eI) hm.1 hm.2.2.1) (fun i => b (aI i)) (hce₁ b)
              (fun i => coord_mem_ext0 _ (aI i))) =
          Ideal.Quotient.mk (fnVOIdeal (U b)) ⟨leb Grep.1, leb_inv Grep.2⟩ := by
        simpa only [toKCC, RingHom.comp_apply, map_mul] using hcoh
      have hd_mem : ∀ i : Fin 1, (![b dI] i).val ∈ ((U b).C.base : Set M) :=
        fun i => by rw [Subsingleton.elim i 0]; exact coord_mem_ext0 _ dI
      have hd'_mem : ∀ i : Fin 1, (![b d'I] i).val ∈ ((U b).C.base : Set M) :=
        fun i => by rw [Subsingleton.elim i 0]; exact coord_mem_ext0 _ d'I
      have hvalEq := valU_eq_of_kcc_eq _ _ hmk ![b dI] ![b d'I] hd_mem hd'_mem hm.2.2.2.2.2.2
      have hL (q : Fin (5 + n)) (hq : ∀ i : Fin 1, (![b q] i).val ∈ ((U b).C.base : Set M)) :
          valU (irepSliceOmega (F (b cI) (b eI) hm.1 hm.2.2.1) (fun i => b (aI i)) (hce₁ b)
            (fun i => coord_mem_ext0 _ (aI i))) ![b q] hq =
          ∑ j, (H.ε j : KR (U b)) * Bounded.toKRC hc (ModelValueGroup M) _
            (Bounded.cls hc (Bounded.extObj (hadj₁ b q)
              (Bounded.fibreObject (X (b cI) (b eI) hm.1 hm.2.2.1 j)
                (Fin.append ![b q] (fun i => b (aI i)))))) := by
        unfold valU
        rw [irepRaw_eq_signed (F _ _ hm.1 hm.2.2.1) (fun i => b (aI i)) (hce₁ b)
          (fun i => coord_mem_ext0 _ (aI i)) ![b q] hq H.k H.ε (X _ _ hm.1 hm.2.2.1) H.hε
          (hrep _ _ hm.1 hm.2.2.1)]
        simp only [Bounded.valueAt, Bounded.baseChangeKRC_toKRC, Bounded.baseChange_cls]
      rw [valU_smul_oPow _ (b c'I) hm.2.1 (coord_mem_ext0 _ c'I) ![b dI] hd_mem _ _ _ (hL dI hd_mem),
        valU_smul_oPow _ (b c'I) hm.2.1 (coord_mem_ext0 _ c'I) ![b d'I] hd'_mem _ _ _ (hL d'I hd'_mem),
        valU_leb_signedRep Grep H.k H.ε _ H.hε hG1 ![b dI] hd_mem,
        valU_leb_signedRep Grep H.k H.ε _ H.hε hG1 ![b d'I] hd'_mem] at hvalEq
      exact hvalEq)
  obtain ⟨N₁, hN₁⟩ := distFamilySupport_bound_eventually hc ϖ hU S hS D H hH
  obtain ⟨N₂, hN₂⟩ := distFamilyVol_finite_eventually hc ϖ hU S hS D H hH
  refine ⟨max N₀ (max N₁ N₂), fun L hL ψ hψ c c' e a hc0 hc'0 he0 hcc' hce hae => ?_⟩
  have hL0 : N₀ < L.p := (le_max_left _ _).trans_lt hL
  have hL1 : N₁ < L.p := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hL
  have hL2 : N₂ < L.p := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hL
  obtain ⟨u₁, hu₁⟩ := hN₁ L hL1 c e hc0 he0
  obtain ⟨u₂, hu₂⟩ := hN₁ L hL1 c' e hc'0 he0
  let S₂ : Finset (L.carrier ⧸ mmSub L.carrier) := (closedBall_cosets_finite u₂).toFinset
  have hS₂_supp : ∀ x ∈ cube L.carrier a (ordZ L.carrier c),
      ∀ q : L.carrier ⧸ mmSub L.carrier, q ∉ S₂ → familyLocalCoeff H L ![c', e] x (Quotient.out q) = 0 := by
    intro x _ q hq
    apply hu₂ x (Quotient.out q)
    intro hle
    exact hq ((Set.Finite.mem_toFinset _).mpr hle)
  have hbL_of (d v : L.carrier) (hv : vL L.carrier v ≤ 1) :
      L.HoldsAt β (Fin.append ![c, c', e, d + v, d] a) Fin.elim0 := by
    let b : Fin (5 + n) → L.carrier := Fin.append ![c, c', e, d + v, d] a
    have hbc : b cI = c := by simp [b, cI, Fin.append_left]
    have hbc' : b c'I = c' := by simp [b, c'I, Fin.append_left]
    have hbe : b eI = e := by simp [b, eI, Fin.append_left]
    have hbd : b dI = d + v := by simp [b, dI, Fin.append_left]
    have hbd' : b d'I = d := by simp [b, d'I, Fin.append_left]
    have hpt : (fun i => b (aI i)) = a := funext (Fin.append_right _ a)
    change Holds L.pt β (L.assign b Fin.elim0)
    simp only [β, t, holds_and, holds_not, holds_iInf, holds_le, holds_rvEqZero, ptValue_rv,
      ptValue_var, ptValue_rvOne, ptValue_vfSub, PointedLocalField.assign, mixedAssign,
      Sum.elim_inl, rvMap_eq, rvZero_eq, rvOne_eq, le_inr, vfNeg_eq, vfAdd_eq,
      _root_.RVCalc.vrv_rv, _root_.RVCalc.rv_eq_none_iff, Sum.inr.injEq, value_one,
      ← sub_eq_add_neg, hbc, hbc', hbe, hbd, hbd']
    refine ⟨hc0, hc'0, he0, hcc', hce,
      fun i => by rw [congrFun hpt i]; exact ((uniformInBoxL_iff he0 a).mp hae) i, ?_⟩
    rw [add_sub_cancel_left]
    exact hv
  have hA2_vol (j : Fin H.r) (d v : L.carrier) :
      (A₂ j).volL L (Fin.append ![c, c', e, d + v, d] a) Fin.elim0 =
        (ballPintCode (H.code j)).volL L (Fin.append (Fin.append ![c', e] ![c, d + v]) a) Fin.elim0 := by
    dsimp only [A₂]
    apply relabelParams_vol
    have hcomp : Fin.append ![c, c', e, d + v, d] a ∘ cohBallSelect n dI =
        Fin.append (Fin.append ![c', e] ![c, d + v]) a := by
      rw [cohBallSelect_eq]
      have hpt : Fin.append ![c, c', e, d + v, d] a ∘ Fin.natAdd 5 = a := funext (Fin.append_right _ a)
      rw [hpt]
      congr 1
    rw [← hcomp]
    funext u; cases u with | inl l => rfl | inr l => exact l.elim0
  have hA2'_vol (j : Fin H.r) (d v : L.carrier) :
      (A₂' j).volL L (Fin.append ![c, c', e, d + v, d] a) Fin.elim0 =
        (ballPintCode (H.code j)).volL L (Fin.append (Fin.append ![c', e] ![c, d]) a) Fin.elim0 := by
    dsimp only [A₂']
    apply relabelParams_vol
    have hcomp : Fin.append ![c, c', e, d + v, d] a ∘ cohBallSelect n d'I =
        Fin.append (Fin.append ![c', e] ![c, d]) a := by
      rw [cohBallSelect_eq]
      have hpt : Fin.append ![c, c', e, d + v, d] a ∘ Fin.natAdd 5 = a := funext (Fin.append_right _ a)
      rw [hpt]
      congr 1
    rw [← hcomp]
    funext u; cases u with | inl l => rfl | inr l => exact l.elim0
  have hint_d (d : L.carrier) :
      IntegrableOn (fun x => familyLocalCoeff H L ![c', e] x d)
        (cube L.carrier a (ordZ L.carrier c)) (dxMeasure L.carrier n) ∧
      ∫ x in cube L.carrier a (ordZ L.carrier c), familyLocalCoeff H L ![c', e] x d ∂(dxMeasure L.carrier n) =
        ∑ j, (H.ε j : ℝ) * qInvSqrt L.carrier ^ (n + H.k j) *
          ((ballPintCode (H.code j)).volL L (Fin.append (Fin.append ![c', e] ![c, d]) a) Fin.elim0).toReal := by
    have hbridge := hN₀ L hL0 (Fin.append ![c, c', e, d + 0, d] a)
      (hbL_of d 0 (by simp [zero_le]))
    have hterm (j : Fin H.r) :=
      ballPintCode_integrable (H.code j) (H.qf j) L ![c', e] hc0 d a
        (by rw [← hA2'_vol j d 0]; exact hbridge.1.2.2.2 j)
        (fun x _ => hN₂ L hL2 c' e hc'0 he0 j d x)
    simp_rw [auxParamFibreCode_eq] at hterm
    refine ⟨?_, ?_⟩
    · unfold familyLocalCoeff
      refine integrable_finsetSum Finset.univ fun j _ => ?_
      have := (hterm j).1.const_mul (H.ε j : ℝ)
      simpa only [mul_assoc] using this
    · unfold familyLocalCoeff
      rw [integral_finsetSum Finset.univ (fun j _ => by
        have := (hterm j).1.const_mul (H.ε j : ℝ); simpa only [mul_assoc] using this)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have heq := (hterm j).2
      calc ∫ x in cube L.carrier a (ordZ L.carrier c),
            (H.ε j : ℝ) * qInvSqrt L.carrier ^ H.k j *
              ((paramFibreCode (H.code j)).volL L (Fin.append ![c', e] (Fin.append ![d] x)) Fin.elim0).toReal
            ∂(dxMeasure L.carrier n)
          = (H.ε j : ℝ) * ∫ x in cube L.carrier a (ordZ L.carrier c),
              qInvSqrt L.carrier ^ H.k j *
                ((paramFibreCode (H.code j)).volL L (Fin.append ![c', e] (Fin.append ![d] x)) Fin.elim0).toReal
              ∂(dxMeasure L.carrier n) := by
            simp_rw [mul_assoc]; exact integral_const_mul (H.ε j : ℝ) _
        _ = (H.ε j : ℝ) * (qInvSqrt L.carrier ^ (n + H.k j) *
              ((ballPintCode (H.code j)).volL L (Fin.append (Fin.append ![c', e] ![c, d]) a) Fin.elim0).toReal) := by
            rw [heq]
        _ = (H.ε j : ℝ) * qInvSqrt L.carrier ^ (n + H.k j) *
              ((ballPintCode (H.code j)).volL L (Fin.append (Fin.append ![c', e] ![c, d]) a) Fin.elim0).toReal := by
            ring
  have hRHS := integral_spPsi_eq_spPsi_integral L.carrier ψ (measurableSet_cube L.carrier a (ordZ L.carrier c))
    (fun d x => familyLocalCoeff H L ![c', e] x d) S₂ hS₂_supp (fun q _ => (hint_d (Quotient.out q)).1)
  change ((dxMeasure L.carrier n (cube L.carrier 0 (ordZ L.carrier c'))).toReal : ℂ) *
      spPsi (fun d => familyLocalCoeff H L ![c, e] a d) ψ =
    ∫ x in cube L.carrier a (ordZ L.carrier c), spPsi (fun d => familyLocalCoeff H L ![c', e] x d) ψ
      ∂(dxMeasure L.carrier n)
  rw [spPsi_mul_left L.carrier, hRHS.1]
  have hfin₁ : (Function.support fun q : L.carrier ⧸ mmSub L.carrier =>
      (dxMeasure L.carrier n (cube L.carrier 0 (ordZ L.carrier c'))).toReal *
        familyLocalCoeff H L ![c, e] a (Quotient.out q)).Finite :=
    (closedBall_cosets_finite u₁).subset fun q hq => by
      by_contra hnot; exact hq (by simp [hu₁ a (Quotient.out q) hnot])
  refine spPsi_sub_eq_zero hfin₁ hRHS.2 (fun d v hv => ?_) hψ
  have hbr := (hN₀ L hL0 (Fin.append ![c, c', e, d + v, d] a) (hbL_of d v hv)).2
  have hLHS_eq (w : L.carrier) (q : Fin (5 + n)) (hq : (Fin.append ![c, c', e, d + v, d] a) q = w) :
      (∑ j, (H.ε j : ℝ) * qInvSqrt L.carrier ^ (n + H.k j) *
        ((mulOPowCode n c'I (distFibreCode (H.code j) cI eI q aI)).volL L
          (Fin.append ![c, c', e, d + v, d] a) Fin.elim0).toReal) =
      (dxMeasure L.carrier n (cube L.carrier 0 (ordZ L.carrier c'))).toReal *
        familyLocalCoeff H L ![c, e] a w := by
    let b : Fin (5 + n) → L.carrier := Fin.append ![c, c', e, d + v, d] a
    have hbc : b cI = c := by simp [b, cI, Fin.append_left]
    have hbc' : b c'I = c' := by simp [b, c'I, Fin.append_left]
    have hbe : b eI = e := by simp [b, eI, Fin.append_left]
    have hpt : (fun i => b (aI i)) = a := funext (Fin.append_right _ a)
    have hq' : b q = w := hq
    unfold familyLocalCoeff
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (H.ε j : ℝ) * qInvSqrt L.carrier ^ (n + H.k j) *
      ((mulOPowCode n c'I (distFibreCode (H.code j) cI eI q aI)).volL L b Fin.elim0).toReal = _
    rw [mul_assoc, mulOPowCode_volL_dx n c'I (distFibreCode_isQF (H.qf j) _ _ _ _) L b
        (by rw [hbc']; exact hc'0),
      distFibreCode_volL, hbc, hbc', hbe, hq', hpt]
    ring
  rw [hLHS_eq (d + v) dI (by simp [dI, Fin.append_left]),
    hLHS_eq d d'I (by simp [d'I, Fin.append_left])] at hbr
  simp_rw [hA2_vol, hA2'_vol] at hbr
  rw [(hint_d (d + v)).2, (hint_d d).2]
  exact hbr

end DistSpecializations

section PointedOps

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)

private def regBallSelect (n : ℕ) (dIdx : Fin (5 + n)) :
    Fin ((1 + 2) + n) → Fin (5 + n) :=
  Fin.addCases
    (Fin.addCases (fun _ => Fin.castAdd n 2)
      (Fin.cases (Fin.castAdd n 0) (fun _ => dIdx)))
    (Fin.natAdd 5)

private theorem regBallSelect_eq {K : Type} {n : ℕ} (b : Fin (5 + n) → K) (dIdx : Fin (5 + n)) :
    b ∘ regBallSelect n dIdx =
      Fin.append (Fin.append ![b (Fin.castAdd n 2)] ![b (Fin.castAdd n 0), b dIdx])
        (b ∘ Fin.natAdd 5) := by
  funext u
  refine Fin.addCases (fun j => ?_) (fun j => ?_) u
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) j <;> (fin_cases l <;> rfl)
  · simp [regBallSelect]

set_option maxHeartbeats 1800000 in
include hU hS in
/-- Specialization of `AlmostInt.val_dist`:
`Hd.loc L ψ ![c, e] a = ∫ x in cube L.carrier a (ordZ L.carrier c), H.loc L ψ ![E] x ∂dx`. -/
private theorem regDistLoc_eventually {n : ℕ}
    (h : AlmostInt (fourierSetting hc S) n) (H : KCCFamily 1 n) (Hd : KCCFamily 2 n)
    (hH : UniformAlmostInt hc ϖ S h H) (hHd : UniformDist hc ϖ S h.dist Hd) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier,
      ∀ (c e E : L.carrier) (a : Fin n → L.carrier),
        c ≠ 0 → e ≠ 0 → E ≠ 0 → InBoxL e a → InBoxL E a → vL L.carrier c ≤ vL L.carrier E →
        Hd.loc L ψ ![c, e] a =
          ∫ x in cube L.carrier a (ordZ L.carrier c), H.loc L ψ ![E] x ∂(dxMeasure L.carrier n) := by
  let t (i : Fin (5 + n)) : LRVpt.Term (Fin (5 + n) ⊕ Fin 0) := Term.var (Sum.inl i)
  let cI : Fin (5 + n) := Fin.castAdd n 0
  let eI : Fin (5 + n) := Fin.castAdd n 1
  let EI : Fin (5 + n) := Fin.castAdd n 2
  let dI : Fin (5 + n) := Fin.castAdd n 3
  let d'I : Fin (5 + n) := Fin.castAdd n 4
  let aI : Fin n → Fin (5 + n) := Fin.natAdd 5
  let β : LRVpt.Formula (Fin (5 + n) ⊕ Fin 0) :=
    (∼ ((PtTerm.rv (t cI)).equal PtTerm.rvZero)) ⊓
      ((∼ ((PtTerm.rv (t eI)).equal PtTerm.rvZero)) ⊓
        ((∼ ((PtTerm.rv (t EI)).equal PtTerm.rvZero)) ⊓
          ((PtTerm.le (PtTerm.rv (t EI)) (PtTerm.rv (t cI))) ⊓
            ((Formula.iInf fun i : Fin n => PtTerm.le (PtTerm.rv (t eI)) (PtTerm.rv (t (aI i)))) ⊓
              ((Formula.iInf fun i : Fin n => PtTerm.le (PtTerm.rv (t EI)) (PtTerm.rv (t (aI i)))) ⊓
                PtTerm.le PtTerm.rvOne (PtTerm.rv (PtTerm.vfSub (t dI) (t d'I))))))))
  have hβ : β.IsQF := by
    dsimp only [β]
    refine .inf (.not (.of_isAtomic (.equal _ _))) (.inf (.not (.of_isAtomic (.equal _ _)))
      (.inf (.not (.of_isAtomic (.equal _ _))) (.inf (.of_isAtomic (.rel _ _))
        (.inf (isQF_iInf _ fun _ => (.of_isAtomic (.rel _ _)))
          (.inf (isQF_iInf _ fun _ => (.of_isAtomic (.rel _ _)))
            (.of_isAtomic (.rel _ _)))))))
  have hβM (b : Fin (5 + n) → VF M) (hb : Holds ϖ β (vfAssign b)) :
      b cI ≠ 0 ∧ b eI ≠ 0 ∧ b EI ≠ 0 ∧ Valued.v (b cI) ≤ Valued.v (b EI) ∧
      InBox (b eI) (fun i => b (aI i)) ∧ InBox (b EI) (fun i => b (aI i)) ∧
      b dI - b d'I ∈ ooSet := by
    simp only [β, t, holds_and, holds_iInf, holds_le, ptValue_rv, ptValue_var, ptValue_rvOne,
      ptValue_vfSub, vfAssign, Sum.elim_inl] at hb
    have hs : iVFAdd (b dI).val (iVFNeg (b d'I).val) = (b dI - b d'I).val := by
      rw [sub_eq_add_neg]; rfl
    refine ⟨(holds_radius (vfAssign b) (Sum.inl cI) (b cI) rfl).mp hb.1,
      (holds_radius (vfAssign b) (Sum.inl eI) (b eI) rfl).mp hb.2.1,
      (holds_radius (vfAssign b) (Sum.inl EI) (b EI) rfl).mp hb.2.2.1,
      (modelValued_compatible (b cI) (b EI)).mp hb.2.2.2.1,
      fun i => (modelValued_compatible _ _).mp (hb.2.2.2.2.1 i),
      fun i => (modelValued_compatible _ _).mp (hb.2.2.2.2.2.1 i), ?_⟩
    have hdd := hb.2.2.2.2.2.2
    rw [hs, ← SpecialTransformations.Milestone0.RVCalc.rv_one
      (show M ⊨ Axioms.ACVF from inferInstance)] at hdd
    exact (mem_ooSet_iff_v _).mpr ((modelValued_compatible _ (1 : VF M)).mp hdd |>.trans_eq (Valuation.map_one _))
  have hH' := hH
  unfold UniformAlmostInt KCCFamily.RepresentsAt at hH'
  choose XH FH hFH hrepH hrealH using hH'
  have hHd' := hHd
  unfold UniformDist KCCFamily.RepresentsAt at hHd'
  choose XD FD hFD hrepD hrealD using hHd'
  let U (b : Fin (5 + n) → VF M) := ext0 (fourierSetting hc S) b
  let hce (b : Fin (5 + n) → VF M) :=
    sce_le (base_subset_ext0 (fourierSetting hc S) b) (coord_mem_ext0 _ cI) (coord_mem_ext0 _ eI)
  let hboxE (b : Fin (5 + n) → VF M) :=
    sbox_le (base_subset_ext0 (fourierSetting hc S) b) (coord_mem_ext0 _ EI)
  let hadj₁ (b : Fin (5 + n) → VF M) (q : Fin (5 + n)) :=
    adjoinPt_sub_base (hce b) (Fin.append ![b q] (fun i => b (aI i)))
      (Fin.addCases (fun i => by rw [Subsingleton.elim i 0]; simpa [Fin.append_left] using coord_mem_ext0 (S := fourierSetting hc S) b q)
        (fun i => by simpa [Fin.append_right] using coord_mem_ext0 (S := fourierSetting hc S) b (aI i)))
  let hadjD (b : Fin (5 + n) → VF M) (q : Fin (5 + n)) :=
    adjoinPt_sub_base (S := U b) subset_rfl ![b q]
      (fun i => by rw [Subsingleton.elim i 0]; exact coord_mem_ext0 (S := fourierSetting hc S) b q)
  let A₁ (j : Fin Hd.r) := distFibreCode (Hd.code j) cI eI dI aI
  let A₁' (j : Fin Hd.r) := distFibreCode (Hd.code j) cI eI d'I aI
  let A₂ (j : Fin H.r) := relabelParams (ballPintCode (H.code j)) (Sum.map (regBallSelect n dI) id)
  let A₂' (j : Fin H.r) := relabelParams (ballPintCode (H.code j)) (Sum.map (regBallSelect n d'I) id)
  obtain ⟨N₀, hN₀⟩ := bridge_four_families hc ϖ hU S hS β hβ
    Hd.k Hd.ε Hd.hε A₁ A₁'
    (fun j => distFibreCode_isQF (Hd.qf j) _ _ _ _)
    (fun j => distFibreCode_isQF (Hd.qf j) _ _ _ _)
    (fun j => n + H.k j) H.ε H.hε A₂ A₂'
    (fun j => relabelParams_qf (ballPintCode_isQF (H.qf j)) _)
    (fun j => relabelParams_qf (ballPintCode_isQF (H.qf j)) _)
    (fun b hb j => Bounded.extObj (hadj₁ b dI) (Bounded.fibreObject
      (XD (b cI) (b eI) (hβM b hb).1 (hβM b hb).2.1 j) (Fin.append ![b dI] (fun i => b (aI i)))))
    (fun b hb j => Bounded.extObj (hadj₁ b d'I) (Bounded.fibreObject
      (XD (b cI) (b eI) (hβM b hb).1 (hβM b hb).2.1 j) (Fin.append ![b d'I] (fun i => b (aI i)))))
    (fun b hb j => Bounded.extObj (hadjD b dI) (Bounded.fibreObject
      (Bounded.permObj (finCongr (Nat.add_assoc 1 n (H.k j)))
        (restrictBallObj (U b) (fun i => b (aI i)) (b cI) (hβM b hb).1
          (fun i => coord_mem_ext0 _ (aI i)) (coord_mem_ext0 _ cI)
          (Bounded.extObj (hboxE b) (XH (b EI) (hβM b hb).2.2.1 j))))
      ![b dI]))
    (fun b hb j => Bounded.extObj (hadjD b d'I) (Bounded.fibreObject
      (Bounded.permObj (finCongr (Nat.add_assoc 1 n (H.k j)))
        (restrictBallObj (U b) (fun i => b (aI i)) (b cI) (hβM b hb).1
          (fun i => coord_mem_ext0 _ (aI i)) (coord_mem_ext0 _ cI)
          (Bounded.extObj (hboxE b) (XH (b EI) (hβM b hb).2.2.1 j))))
      ![b d'I]))
    (fun b hb j C hC => distFibreCode_realizesIn hc ϖ S b cI eI dI aI _ (Hd.code j) C hC
      (hrealD _ _ (hβM b hb).1 (hβM b hb).2.1 j))
    (fun b hb j C hC => distFibreCode_realizesIn hc ϖ S b cI eI d'I aI _ (Hd.code j) C hC
      (hrealD _ _ (hβM b hb).1 (hβM b hb).2.1 j))
    (fun b hb j C hC => by
      apply relabelParams_realizesIn
      have hsel : vfAssign b ∘ Sum.map (regBallSelect n dI) id =
          vfAssign (Fin.append (Fin.append ![b EI] ![b cI, b dI]) (fun i => b (aI i))) := by
        change vfAssign b ∘ Sum.map (regBallSelect n dI) id =
          vfAssign (Fin.append (Fin.append ![b (Fin.castAdd n 2)]
            ![b (Fin.castAdd n 0), b dI]) (b ∘ Fin.natAdd 5))
        rw [← regBallSelect_eq b dI]
        funext u; cases u with | inl l => rfl | inr l => exact l.elim0
      rw [hsel, Bounded.extObj_comp]
      exact ballPintCode_realizesIn hc ϖ (T := U b) ![b EI] (b cI) (b dI) (fun i => b (aI i))
        (hβM b hb).1 (fun i => coord_mem_ext0 _ (aI i)) (coord_mem_ext0 _ cI) _ (H.code j) C
        ((hadjD b dI).trans hC) (by
          rw [Bounded.extObj_comp]
          exact hrealH (b EI) (hβM b hb).2.2.1 j C
            ((hboxE b).trans ((Bounded.subset_adjoinPt _ _).trans ((hadjD b dI).trans hC)))))
    (fun b hb j C hC => by
      apply relabelParams_realizesIn
      have hsel : vfAssign b ∘ Sum.map (regBallSelect n d'I) id =
          vfAssign (Fin.append (Fin.append ![b EI] ![b cI, b d'I]) (fun i => b (aI i))) := by
        change vfAssign b ∘ Sum.map (regBallSelect n d'I) id =
          vfAssign (Fin.append (Fin.append ![b (Fin.castAdd n 2)]
            ![b (Fin.castAdd n 0), b d'I]) (b ∘ Fin.natAdd 5))
        rw [← regBallSelect_eq b d'I]
        funext u; cases u with | inl l => rfl | inr l => exact l.elim0
      rw [hsel, Bounded.extObj_comp]
      exact ballPintCode_realizesIn hc ϖ (T := U b) ![b EI] (b cI) (b d'I) (fun i => b (aI i))
        (hβM b hb).1 (fun i => coord_mem_ext0 _ (aI i)) (coord_mem_ext0 _ cI) _ (H.code j) C
        ((hadjD b d'I).trans hC) (by
          rw [Bounded.extObj_comp]
          exact hrealH (b EI) (hβM b hb).2.2.1 j C
            ((hboxE b).trans ((Bounded.subset_adjoinPt _ _).trans ((hadjD b d'I).trans hC)))))
    (fun b hb => by
      have hm := hβM b hb
      have hvalD := almostInt_val_dist_anyBox h (U b) (base_subset_ext0 _ b) (fun i => b (aI i))
        (fun i => coord_mem_ext0 _ (aI i)) (b cI) (b eI) (b EI) hm.1 hm.2.1 hm.2.2.1
        (coord_mem_ext0 _ cI) (coord_mem_ext0 _ eI) (coord_mem_ext0 _ EI)
        hm.2.2.2.2.1 hm.2.2.2.2.2.1 hm.2.2.2.1
      unfold Dist.val AlmostInt.on at hvalD
      rw [← hFD (b cI) (b eI) hm.1 hm.2.1, ← hFH (b EI) hm.2.2.1] at hvalD
      obtain ⟨Grep, hG1, hG2⟩ := irep_restrictBall (hboxE b) (FH (b EI) hm.2.2.1)
        H.k H.ε (XH _ hm.2.2.1) H.hε (hrepH _ hm.2.2.1)
        (fun i => b (aI i)) (b cI) hm.1 (fun i => coord_mem_ext0 _ (aI i)) (coord_mem_ext0 _ cI)
      rw [valAt_mk_eq_irepSliceOmega, ← hG2, integralIFn_mk] at hvalD
      have hd_mem : ∀ i : Fin 1, (![b dI] i).val ∈ ((U b).C.base : Set M) :=
        fun i => by rw [Subsingleton.elim i 0]; exact coord_mem_ext0 _ dI
      have hd'_mem : ∀ i : Fin 1, (![b d'I] i).val ∈ ((U b).C.base : Set M) :=
        fun i => by rw [Subsingleton.elim i 0]; exact coord_mem_ext0 _ d'I
      have hvalEq := valU_eq_of_kcc_eq _ _ hvalD ![b dI] ![b d'I] hd_mem hd'_mem hm.2.2.2.2.2.2
      have hL (q : Fin (5 + n)) (hq : ∀ i : Fin 1, (![b q] i).val ∈ ((U b).C.base : Set M)) :
          valU (irepSliceOmega (FD (b cI) (b eI) hm.1 hm.2.1) (fun i => b (aI i)) (hce b)
            (fun i => coord_mem_ext0 _ (aI i))) ![b q] hq =
          ∑ j, (Hd.ε j : KR (U b)) * Bounded.toKRC hc (ModelValueGroup M) _
            (Bounded.cls hc (Bounded.extObj (hadj₁ b q)
              (Bounded.fibreObject (XD (b cI) (b eI) hm.1 hm.2.1 j)
                (Fin.append ![b q] (fun i => b (aI i)))))) := by
        unfold valU
        rw [irepRaw_eq_signed (FD _ _ hm.1 hm.2.1) (fun i => b (aI i)) (hce b)
          (fun i => coord_mem_ext0 _ (aI i)) ![b q] hq Hd.k Hd.ε (XD _ _ hm.1 hm.2.1) Hd.hε
          (hrepD _ _ hm.1 hm.2.1)]
        simp only [Bounded.valueAt, Bounded.baseChangeKRC_toKRC, Bounded.baseChange_cls]
      rw [hL dI hd_mem, hL d'I hd'_mem,
        valU_leb_signedRep Grep H.k H.ε _ H.hε hG1 ![b dI] hd_mem,
        valU_leb_signedRep Grep H.k H.ε _ H.hε hG1 ![b d'I] hd'_mem] at hvalEq
      exact hvalEq)
  obtain ⟨N₁, hN₁⟩ := distFamilySupport_bound_eventually hc ϖ hU S hS h.dist Hd hHd
  obtain ⟨N₂, hN₂⟩ := almostFamilySupport_bound_eventually hc ϖ hU S hS h H hH
  obtain ⟨N₃, hN₃⟩ := almostFamilyVol_finite_eventually hc ϖ hU S hS h H hH
  refine ⟨max N₀ (max N₁ (max N₂ N₃)), fun L hL ψ hψ c e E a hc0 he0 hE0 hae haE hcE => ?_⟩
  have hL0 : N₀ < L.p := (le_max_left _ _).trans_lt hL
  have hL1 : N₁ < L.p := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hL
  have hL2 : N₂ < L.p := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hL
  have hL3 : N₃ < L.p := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hL
  obtain ⟨u₁, hu₁⟩ := hN₁ L hL1 c e hc0 he0
  obtain ⟨u₂, hu₂⟩ := hN₂ L hL2 E hE0
  let S₂ : Finset (L.carrier ⧸ mmSub L.carrier) := (closedBall_cosets_finite u₂).toFinset
  have hS₂_supp : ∀ x ∈ cube L.carrier a (ordZ L.carrier c),
      ∀ q : L.carrier ⧸ mmSub L.carrier, q ∉ S₂ → familyLocalCoeff H L ![E] x (Quotient.out q) = 0 := by
    intro x _ q hq
    apply hu₂ x (Quotient.out q)
    intro hle; exact hq ((Set.Finite.mem_toFinset _).mpr hle)
  have hbL_of (d v : L.carrier) (hv : vL L.carrier v ≤ 1) :
      L.HoldsAt β (Fin.append ![c, e, E, d + v, d] a) Fin.elim0 := by
    let b : Fin (5 + n) → L.carrier := Fin.append ![c, e, E, d + v, d] a
    have hbc : b cI = c := by simp [b, cI, Fin.append_left]
    have hbe : b eI = e := by simp [b, eI, Fin.append_left]
    have hbE : b EI = E := by simp [b, EI, Fin.append_left]
    have hbd : b dI = d + v := by simp [b, dI, Fin.append_left]
    have hbd' : b d'I = d := by simp [b, d'I, Fin.append_left]
    have hpt : (fun i => b (aI i)) = a := funext (Fin.append_right _ a)
    change Holds L.pt β (L.assign b Fin.elim0)
    simp only [β, t, holds_and, holds_not, holds_iInf, holds_le, holds_rvEqZero, ptValue_rv,
      ptValue_var, ptValue_rvOne, ptValue_vfSub, PointedLocalField.assign, mixedAssign,
      Sum.elim_inl, rvMap_eq, rvZero_eq, rvOne_eq, le_inr, vfNeg_eq, vfAdd_eq,
      _root_.RVCalc.vrv_rv, _root_.RVCalc.rv_eq_none_iff, Sum.inr.injEq, value_one,
      ← sub_eq_add_neg, hbc, hbe, hbE, hbd, hbd']
    refine ⟨hc0, he0, hE0, hcE,
      fun i => by rw [congrFun hpt i]; exact ((uniformInBoxL_iff he0 a).mp hae) i,
      fun i => by rw [congrFun hpt i]; exact ((uniformInBoxL_iff hE0 a).mp haE) i, ?_⟩
    rw [add_sub_cancel_left]; exact hv
  have hA2_vol (j : Fin H.r) (d v : L.carrier) :
      (A₂ j).volL L (Fin.append ![c, e, E, d + v, d] a) Fin.elim0 =
        (ballPintCode (H.code j)).volL L (Fin.append (Fin.append ![E] ![c, d + v]) a) Fin.elim0 := by
    dsimp only [A₂]; apply relabelParams_vol
    have hcomp : Fin.append ![c, e, E, d + v, d] a ∘ regBallSelect n dI =
        Fin.append (Fin.append ![E] ![c, d + v]) a := by
      rw [regBallSelect_eq]
      have hpt : Fin.append ![c, e, E, d + v, d] a ∘ Fin.natAdd 5 = a := funext (Fin.append_right _ a)
      rw [hpt]
      congr 1
    rw [← hcomp]; funext u; cases u with | inl l => rfl | inr l => exact l.elim0
  have hA2'_vol (j : Fin H.r) (d v : L.carrier) :
      (A₂' j).volL L (Fin.append ![c, e, E, d + v, d] a) Fin.elim0 =
        (ballPintCode (H.code j)).volL L (Fin.append (Fin.append ![E] ![c, d]) a) Fin.elim0 := by
    dsimp only [A₂']; apply relabelParams_vol
    have hcomp : Fin.append ![c, e, E, d + v, d] a ∘ regBallSelect n d'I =
        Fin.append (Fin.append ![E] ![c, d]) a := by
      rw [regBallSelect_eq]
      have hpt : Fin.append ![c, e, E, d + v, d] a ∘ Fin.natAdd 5 = a := funext (Fin.append_right _ a)
      rw [hpt]
      congr 1
    rw [← hcomp]; funext u; cases u with | inl l => rfl | inr l => exact l.elim0
  have hint_d (d : L.carrier) :
      IntegrableOn (fun x => familyLocalCoeff H L ![E] x d)
        (cube L.carrier a (ordZ L.carrier c)) (dxMeasure L.carrier n) ∧
      ∫ x in cube L.carrier a (ordZ L.carrier c), familyLocalCoeff H L ![E] x d ∂(dxMeasure L.carrier n) =
        ∑ j, (H.ε j : ℝ) * qInvSqrt L.carrier ^ (n + H.k j) *
          ((ballPintCode (H.code j)).volL L (Fin.append (Fin.append ![E] ![c, d]) a) Fin.elim0).toReal := by
    have hbridge := hN₀ L hL0 (Fin.append ![c, e, E, d + 0, d] a) (hbL_of d 0 (by simp [zero_le]))
    have hterm (j : Fin H.r) :=
      ballPintCode_integrable (H.code j) (H.qf j) L ![E] hc0 d a
        (by rw [← hA2'_vol j d 0]; exact hbridge.1.2.2.2 j)
        (fun x _ => hN₃ L hL3 E hE0 j d x)
    simp_rw [auxParamFibreCode_eq] at hterm
    refine ⟨?_, ?_⟩
    · unfold familyLocalCoeff
      refine integrable_finsetSum Finset.univ fun j _ => ?_
      have := (hterm j).1.const_mul (H.ε j : ℝ); simpa only [mul_assoc] using this
    · unfold familyLocalCoeff
      rw [integral_finsetSum Finset.univ (fun j _ => by
        have := (hterm j).1.const_mul (H.ε j : ℝ); simpa only [mul_assoc] using this)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have heq := (hterm j).2
      calc ∫ x in cube L.carrier a (ordZ L.carrier c),
            (H.ε j : ℝ) * qInvSqrt L.carrier ^ H.k j *
              ((paramFibreCode (H.code j)).volL L (Fin.append ![E] (Fin.append ![d] x)) Fin.elim0).toReal
            ∂(dxMeasure L.carrier n)
          = (H.ε j : ℝ) * ∫ x in cube L.carrier a (ordZ L.carrier c),
              qInvSqrt L.carrier ^ H.k j *
                ((paramFibreCode (H.code j)).volL L (Fin.append ![E] (Fin.append ![d] x)) Fin.elim0).toReal
              ∂(dxMeasure L.carrier n) := by
            simp_rw [mul_assoc]; exact integral_const_mul (H.ε j : ℝ) _
        _ = (H.ε j : ℝ) * (qInvSqrt L.carrier ^ (n + H.k j) *
              ((ballPintCode (H.code j)).volL L (Fin.append (Fin.append ![E] ![c, d]) a) Fin.elim0).toReal) := by
            rw [heq]
        _ = _ := by ring
  have hRHS := integral_spPsi_eq_spPsi_integral L.carrier ψ (measurableSet_cube L.carrier a (ordZ L.carrier c))
    (fun d x => familyLocalCoeff H L ![E] x d) S₂ hS₂_supp (fun q _ => (hint_d (Quotient.out q)).1)
  change spPsi (fun d => familyLocalCoeff Hd L ![c, e] a d) ψ =
    ∫ x in cube L.carrier a (ordZ L.carrier c), spPsi (fun d => familyLocalCoeff H L ![E] x d) ψ
      ∂(dxMeasure L.carrier n)
  rw [hRHS.1]
  have hfin₁ : (Function.support fun q : L.carrier ⧸ mmSub L.carrier =>
      familyLocalCoeff Hd L ![c, e] a (Quotient.out q)).Finite :=
    (closedBall_cosets_finite u₁).subset fun q hq => by
      by_contra hnot; exact hq (hu₁ a (Quotient.out q) hnot)
  refine spPsi_sub_eq_zero hfin₁ hRHS.2 (fun d v hv => ?_) hψ
  let b : Fin (5 + n) → L.carrier := Fin.append ![c, e, E, d + v, d] a
  have hbc : b cI = c := by simp [b, cI, Fin.append_left]
  have hbe : b eI = e := by simp [b, eI, Fin.append_left]
  have hbd : b dI = d + v := by simp [b, dI, Fin.append_left]
  have hbd' : b d'I = d := by simp [b, d'I, Fin.append_left]
  have hpt : (fun i => b (aI i)) = a := funext (Fin.append_right _ a)
  have hbr := (hN₀ L hL0 b (hbL_of d v hv)).2
  simp_rw [A₁, A₁', distFibreCode_volL] at hbr
  change ∑ j, (Hd.ε j : ℝ) * qInvSqrt L.carrier ^ Hd.k j *
      ((paramFibreCode (Hd.code j)).volL L
        (Fin.append ![b cI, b eI] (Fin.append ![b dI] (fun i => b (aI i)))) Fin.elim0).toReal -
      ∑ j, (H.ε j : ℝ) * qInvSqrt L.carrier ^ (n + H.k j) *
        ((A₂ j).volL L (Fin.append ![c, e, E, d + v, d] a) Fin.elim0).toReal =
    ∑ j, (Hd.ε j : ℝ) * qInvSqrt L.carrier ^ Hd.k j *
      ((paramFibreCode (Hd.code j)).volL L
        (Fin.append ![b cI, b eI] (Fin.append ![b d'I] (fun i => b (aI i)))) Fin.elim0).toReal -
      ∑ j, (H.ε j : ℝ) * qInvSqrt L.carrier ^ (n + H.k j) *
        ((A₂' j).volL L (Fin.append ![c, e, E, d + v, d] a) Fin.elim0).toReal at hbr
  simp_rw [hA2_vol, hA2'_vol] at hbr
  rw [(hint_d (d + v)).2, (hint_d d).2]
  simpa only [familyLocalCoeff, hbc, hbe, hbd, hbd', hpt] using hbr

private def fourierTwistSelect (n : ℕ) (dIdx : Fin (6 + n)) :
    Fin ((2 + 2) + n) → Fin (6 + n) :=
  Fin.addCases
    (Fin.addCases
      (Fin.cases (Fin.castAdd n 3) (fun _ => Fin.castAdd n 1))
      (Fin.cases (Fin.castAdd n 1) (fun _ => dIdx)))
    (Fin.natAdd 6)

private theorem fourierTwistSelect_eq {K : Type} {n : ℕ} (b : Fin (6 + n) → K) (dIdx : Fin (6 + n)) :
    b ∘ fourierTwistSelect n dIdx =
      Fin.append (Fin.append ![b (Fin.castAdd n 3), b (Fin.castAdd n 1)]
        ![b (Fin.castAdd n 1), b dIdx]) (b ∘ Fin.natAdd 6) := by
  funext u
  refine Fin.addCases (fun j => ?_) (fun j => ?_) u
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) j <;> (fin_cases l <;> rfl)
  · simp [fourierTwistSelect]

set_option maxHeartbeats 2400000 in
include hU hS in
/-- Specialization of `fourierDist_val_eq_oPow_twist`:
`((dxMeasure n (cube 0 (ordZ r))).toReal : ℂ) * Hhat.loc L ψ ![c, e] a =
 ((dxMeasure n (cube 0 (ordZ c))).toReal : ℂ) * ∫ y in {|y| ≤ |c⁻¹|}, ψ (dot a y) * H.loc L ψ ![r, c⁻¹] y ∂dx`. -/
private theorem fourierDistLoc_eventually {n : ℕ}
    (D : Dist (fourierSetting hc S) n) (H Hhat : KCCFamily 2 n)
    (hH : UniformDist hc ϖ S D H) (hHhat : UniformDist hc ϖ S (fourierDist D) Hhat) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier,
      ∀ (c e r : L.carrier) (a : Fin n → L.carrier),
        c ≠ 0 → e ≠ 0 → r ≠ 0 → InBoxL e a →
        vL L.carrier r * vL L.carrier c ≤ 1 →
        (∀ i, vL L.carrier r * vL L.carrier (a i) ≤ 1) →
        ((dxMeasure L.carrier n (cube L.carrier 0 (ordZ L.carrier r))).toReal : ℂ) *
          Hhat.loc L ψ ![c, e] a =
        ((dxMeasure L.carrier n (cube L.carrier 0 (ordZ L.carrier c))).toReal : ℂ) *
          ∫ y in {y : Fin n → L.carrier | ∀ i, vL L.carrier (y i) ≤ vL L.carrier c⁻¹},
            ψ (dot L.carrier a y) * H.loc L ψ ![r, c⁻¹] y ∂(dxMeasure L.carrier n) := by
  let t (i : Fin (6 + n)) : LRVpt.Term (Fin (6 + n) ⊕ Fin 0) := Term.var (Sum.inl i)
  let cI : Fin (6 + n) := Fin.castAdd n 0
  let cInvI : Fin (6 + n) := Fin.castAdd n 1
  let eI : Fin (6 + n) := Fin.castAdd n 2
  let rI : Fin (6 + n) := Fin.castAdd n 3
  let dI : Fin (6 + n) := Fin.castAdd n 4
  let d'I : Fin (6 + n) := Fin.castAdd n 5
  let aI : Fin n → Fin (6 + n) := Fin.natAdd 6
  let β : LRVpt.Formula (Fin (6 + n) ⊕ Fin 0) :=
    ((vfMulT (t cI) (t cInvI)).equal vfOneT) ⊓
      ((∼ ((PtTerm.rv (t eI)).equal PtTerm.rvZero)) ⊓
        ((∼ ((PtTerm.rv (t rI)).equal PtTerm.rvZero)) ⊓
          ((Formula.iInf fun i : Fin n => PtTerm.le (PtTerm.rv (t eI)) (PtTerm.rv (t (aI i)))) ⊓
            ((PtTerm.le (PtTerm.rv (t cInvI)) (PtTerm.rv (t rI))) ⊓
              ((Formula.iInf fun i : Fin n =>
                PtTerm.le PtTerm.rvOne (PtTerm.rv (vfMulT (t rI) (t (aI i))))) ⊓
                PtTerm.le PtTerm.rvOne (PtTerm.rv (PtTerm.vfSub (t dI) (t d'I))))))))
  have hβ : β.IsQF := by
    dsimp only [β]
    refine .inf (.of_isAtomic (.equal _ _)) (.inf (.not (.of_isAtomic (.equal _ _)))
      (.inf (.not (.of_isAtomic (.equal _ _)))
        (.inf (isQF_iInf _ fun _ => (.of_isAtomic (.rel _ _)))
          (.inf (.of_isAtomic (.rel _ _))
            (.inf (isQF_iInf _ fun _ => (.of_isAtomic (.rel _ _)))
              (.of_isAtomic (.rel _ _)))))))
  have hβM (b : Fin (6 + n) → VF M) (hb : Holds ϖ β (vfAssign b)) :
      b cI ≠ 0 ∧ b cInvI = (b cI)⁻¹ ∧ b eI ≠ 0 ∧ b rI ≠ 0 ∧
      InBox (b eI) (fun i => b (aI i)) ∧ Valued.v (b rI) * Valued.v (b cI) ≤ 1 ∧
      (∀ i, Valued.v (b rI) * Valued.v (b (aI i)) ≤ 1) ∧ b dI - b d'I ∈ ooSet := by
    let FM := ambientField (K := M)
    simp only [β, t, holds_and, holds_iInf, holds_le, holds_eq, ptValue_rv, ptValue_var,
      ptValue_rvOne, ptValue_vfSub, vfAssign, Sum.elim_inl] at hb
    have hmul_eq : b cI * b cInvI = 1 := by
      have h1 : ptValue ϖ (vfAssign b) (vfMulT (t cI) (t cInvI)) = ptValue ϖ (vfAssign b) vfOneT :=
        hb.1
      have hL : ptValue ϖ (vfAssign b) (vfMulT (t cI) (t cInvI)) = (b cI * b cInvI).val :=
        realize_vfMulT FM.pack ϖ (vfAssign b) (fun x y => (FM.mul x y).symm) rfl rfl
      have hR : ptValue ϖ (vfAssign b) vfOneT = (1 : VF M).val :=
        realize_vfOneT FM.pack ϖ (vfAssign b) FM.one.symm
      rw [hL, hR] at h1
      exact Subtype.ext h1
    have hc0 : b cI ≠ 0 := left_ne_zero_of_mul_eq_one hmul_eq
    have hcInv : b cInvI = (b cI)⁻¹ := eq_inv_of_mul_eq_one_right hmul_eq
    have he0 : b eI ≠ 0 := (holds_radius (vfAssign b) (Sum.inl eI) (b eI) rfl).mp hb.2.1
    have hr0 : b rI ≠ 0 := (holds_radius (vfAssign b) (Sum.inl rI) (b rI) rfl).mp hb.2.2.1
    have hae : InBox (b eI) (fun i => b (aI i)) :=
      fun i => (modelValued_compatible _ _).mp (hb.2.2.2.1 i)
    have hrc : Valued.v (b rI) * Valued.v (b cI) ≤ 1 := by
      have hle : Valued.v (b rI) ≤ Valued.v (b cInvI) :=
        (modelValued_compatible (b rI) (b cInvI)).mp hb.2.2.2.2.1
      rw [hcInv, map_inv₀] at hle
      calc Valued.v (b rI) * Valued.v (b cI)
          ≤ (Valued.v (b cI))⁻¹ * Valued.v (b cI) := mul_le_mul_of_nonneg_right hle zero_le
        _ = 1 := inv_mul_cancel₀ ((Valuation.ne_zero_iff _).mpr hc0)
    have hra : ∀ i, Valued.v (b rI) * Valued.v (b (aI i)) ≤ 1 := fun i => by
      have hi : iLe iRVOne (iRv (ptValue ϖ (vfAssign b) (vfMulT (t rI) (t (aI i))))) :=
        hb.2.2.2.2.2.1 i
      have hm : ptValue ϖ (vfAssign b) (vfMulT (t rI) (t (aI i))) = (b rI * b (aI i)).val :=
        realize_vfMulT FM.pack ϖ (vfAssign b) (fun x y => (FM.mul x y).symm) rfl rfl
      rw [hm, ← SpecialTransformations.Milestone0.RVCalc.rv_one
        (show M ⊨ Axioms.ACVF from inferInstance)] at hi
      have hle := (modelValued_compatible (b rI * b (aI i)) (1 : VF M)).mp hi
      rwa [map_mul, map_one] at hle
    have hdd : b dI - b d'I ∈ ooSet := by
      have h1 := hb.2.2.2.2.2.2
      have hs : iVFAdd (b dI).val (iVFNeg (b d'I).val) = (b dI - b d'I).val := by
        rw [sub_eq_add_neg]; rfl
      rw [hs, ← SpecialTransformations.Milestone0.RVCalc.rv_one
        (show M ⊨ Axioms.ACVF from inferInstance)] at h1
      exact (mem_ooSet_iff_v _).mpr ((modelValued_compatible _ (1 : VF M)).mp h1 |>.trans_eq (Valuation.map_one _))
    exact ⟨hc0, hcInv, he0, hr0, hae, hrc, hra, hdd⟩
  have hH' := hH
  have hHhat' := hHhat
  unfold UniformDist KCCFamily.RepresentsAt at hH' hHhat'
  choose X F hF hrep hreal using hH'
  choose Xh Fh hFh hreph hrealh using hHhat'
  let U (b : Fin (6 + n) → VF M) := ext0 (fourierSetting hc S) b
  let hce (b : Fin (6 + n) → VF M) :=
    sce_le (base_subset_ext0 (fourierSetting hc S) b) (coord_mem_ext0 _ cI) (coord_mem_ext0 _ eI)
  let hrcInv (b : Fin (6 + n) → VF M) :=
    sce_le (base_subset_ext0 (fourierSetting hc S) b) (coord_mem_ext0 _ rI) (coord_mem_ext0 _ cInvI)
  let hadj₁ (b : Fin (6 + n) → VF M) (q : Fin (6 + n)) :=
    adjoinPt_sub_base (hce b) (Fin.append ![b q] (fun i => b (aI i)))
      (Fin.addCases (fun i => by rw [Subsingleton.elim i 0]; simpa [Fin.append_left] using coord_mem_ext0 (S := fourierSetting hc S) b q)
        (fun i => by simpa [Fin.append_right] using coord_mem_ext0 (S := fourierSetting hc S) b (aI i)))
  let hadjD (b : Fin (6 + n) → VF M) (q : Fin (6 + n)) :=
    adjoinPt_sub_base (S := U b) subset_rfl ![b q]
      (fun i => by rw [Subsingleton.elim i 0]; exact coord_mem_ext0 (S := fourierSetting hc S) b q)
  let A₁ (j : Fin Hhat.r) := mulOPowCode n rI (distFibreCode (Hhat.code j) cI eI dI aI)
  let A₁' (j : Fin Hhat.r) := mulOPowCode n rI (distFibreCode (Hhat.code j) cI eI d'I aI)
  let B₂ (j : Fin H.r) := relabelParams (twistBoxPintCode (H.code j)) (Sum.map (fourierTwistSelect n dI) id)
  let B₂' (j : Fin H.r) := relabelParams (twistBoxPintCode (H.code j)) (Sum.map (fourierTwistSelect n d'I) id)
  let A₂ (j : Fin H.r) := mulOPowCode n cI (B₂ j)
  let A₂' (j : Fin H.r) := mulOPowCode n cI (B₂' j)
  have hcInv_ne (b : Fin (6 + n) → VF M) (hb : Holds ϖ β (vfAssign b)) : b cInvI ≠ 0 := by
    rw [(hβM b hb).2.1]; exact inv_ne_zero (hβM b hb).1
  obtain ⟨N₀, hN₀⟩ := bridge_four_families hc ϖ hU S hS β hβ
    (fun j => n + Hhat.k j) Hhat.ε Hhat.hε A₁ A₁'
    (fun j => mulOPowCode_isQF n rI (distFibreCode_isQF (Hhat.qf j) _ _ _ _))
    (fun j => mulOPowCode_isQF n rI (distFibreCode_isQF (Hhat.qf j) _ _ _ _))
    (fun j => n + (n + H.k j)) H.ε H.hε A₂ A₂'
    (fun j => mulOPowCode_isQF n cI (relabelParams_qf (twistBoxPintCode_isQF (H.qf j)) _))
    (fun j => mulOPowCode_isQF n cI (relabelParams_qf (twistBoxPintCode_isQF (H.qf j)) _))
    (fun b hb j => DiamondProduct.VFObject.product hc
      (oPowObj (U b) n (b rI) (hβM b hb).2.2.2.1 (coord_mem_ext0 _ rI))
      (Bounded.extObj (hadj₁ b dI) (Bounded.fibreObject
        (Xh (b cI) (b eI) (hβM b hb).1 (hβM b hb).2.2.1 j) (Fin.append ![b dI] (fun i => b (aI i))))))
    (fun b hb j => DiamondProduct.VFObject.product hc
      (oPowObj (U b) n (b rI) (hβM b hb).2.2.2.1 (coord_mem_ext0 _ rI))
      (Bounded.extObj (hadj₁ b d'I) (Bounded.fibreObject
        (Xh (b cI) (b eI) (hβM b hb).1 (hβM b hb).2.2.1 j) (Fin.append ![b d'I] (fun i => b (aI i))))))
    (fun b hb j => DiamondProduct.VFObject.product hc
      (oPowObj (U b) n (b cI) (hβM b hb).1 (coord_mem_ext0 _ cI))
      (Bounded.extObj (hadjD b dI) (Bounded.fibreObject
        (Bounded.permObj (finCongr (Nat.add_assoc 1 n (H.k j)))
          ((twistTransport (U b) (fun i => b (aI i)) (fun i => coord_mem_ext0 _ (aI i))).push (H.k j)
            (restrictBoxObj (U b) (b cInvI) (hcInv_ne b hb) (coord_mem_ext0 _ cInvI)
              (Bounded.extObj (hrcInv b) (X (b rI) (b cInvI) (hβM b hb).2.2.2.1 (hcInv_ne b hb) j)))))
        ![b dI])))
    (fun b hb j => DiamondProduct.VFObject.product hc
      (oPowObj (U b) n (b cI) (hβM b hb).1 (coord_mem_ext0 _ cI))
      (Bounded.extObj (hadjD b d'I) (Bounded.fibreObject
        (Bounded.permObj (finCongr (Nat.add_assoc 1 n (H.k j)))
          ((twistTransport (U b) (fun i => b (aI i)) (fun i => coord_mem_ext0 _ (aI i))).push (H.k j)
            (restrictBoxObj (U b) (b cInvI) (hcInv_ne b hb) (coord_mem_ext0 _ cInvI)
              (Bounded.extObj (hrcInv b) (X (b rI) (b cInvI) (hβM b hb).2.2.2.1 (hcInv_ne b hb) j)))))
        ![b d'I])))
    (fun b hb j C hC => mulOPowCode_realizesIn hc ϖ (U b) n rI b (hβM b hb).2.2.2.1
      (coord_mem_ext0 _ rI) _ _ C hC
      (distFibreCode_realizesIn hc ϖ S b cI eI dI aI _ (Hhat.code j) C hC
        (hrealh _ _ (hβM b hb).1 (hβM b hb).2.2.1 j)))
    (fun b hb j C hC => mulOPowCode_realizesIn hc ϖ (U b) n rI b (hβM b hb).2.2.2.1
      (coord_mem_ext0 _ rI) _ _ C hC
      (distFibreCode_realizesIn hc ϖ S b cI eI d'I aI _ (Hhat.code j) C hC
        (hrealh _ _ (hβM b hb).1 (hβM b hb).2.2.1 j)))
    (fun b hb j C hC => mulOPowCode_realizesIn hc ϖ (U b) n cI b (hβM b hb).1
      (coord_mem_ext0 _ cI) _ _ C hC (by
        apply relabelParams_realizesIn
        have hsel : vfAssign b ∘ Sum.map (fourierTwistSelect n dI) id =
            vfAssign (Fin.append (Fin.append ![b rI, b cInvI] ![b cInvI, b dI]) (fun i => b (aI i))) := by
          change vfAssign b ∘ Sum.map (fourierTwistSelect n dI) id =
            vfAssign (Fin.append (Fin.append ![b (Fin.castAdd n 3), b (Fin.castAdd n 1)]
              ![b (Fin.castAdd n 1), b dI]) (b ∘ Fin.natAdd 6))
          rw [← fourierTwistSelect_eq b dI]
          funext u; cases u with | inl l => rfl | inr l => exact l.elim0
        rw [hsel, Bounded.extObj_comp]
        exact twistBoxPintCode_realizesIn hc ϖ (T := U b) ![b rI, b cInvI] (b cInvI) (b dI)
          (fun i => b (aI i)) (hcInv_ne b hb) (coord_mem_ext0 _ cInvI)
          (fun i => coord_mem_ext0 _ (aI i)) _ (H.code j) C ((hadjD b dI).trans hC) (by
            rw [Bounded.extObj_comp]
            exact hreal (b rI) (b cInvI) (hβM b hb).2.2.2.1 (hcInv_ne b hb) j C
              ((hrcInv b).trans ((Bounded.subset_adjoinPt _ _).trans ((hadjD b dI).trans hC))))))
    (fun b hb j C hC => mulOPowCode_realizesIn hc ϖ (U b) n cI b (hβM b hb).1
      (coord_mem_ext0 _ cI) _ _ C hC (by
        apply relabelParams_realizesIn
        have hsel : vfAssign b ∘ Sum.map (fourierTwistSelect n d'I) id =
            vfAssign (Fin.append (Fin.append ![b rI, b cInvI] ![b cInvI, b d'I]) (fun i => b (aI i))) := by
          change vfAssign b ∘ Sum.map (fourierTwistSelect n d'I) id =
            vfAssign (Fin.append (Fin.append ![b (Fin.castAdd n 3), b (Fin.castAdd n 1)]
              ![b (Fin.castAdd n 1), b d'I]) (b ∘ Fin.natAdd 6))
          rw [← fourierTwistSelect_eq b d'I]
          funext u; cases u with | inl l => rfl | inr l => exact l.elim0
        rw [hsel, Bounded.extObj_comp]
        exact twistBoxPintCode_realizesIn hc ϖ (T := U b) ![b rI, b cInvI] (b cInvI) (b d'I)
          (fun i => b (aI i)) (hcInv_ne b hb) (coord_mem_ext0 _ cInvI)
          (fun i => coord_mem_ext0 _ (aI i)) _ (H.code j) C ((hadjD b d'I).trans hC) (by
            rw [Bounded.extObj_comp]
            exact hreal (b rI) (b cInvI) (hβM b hb).2.2.2.1 (hcInv_ne b hb) j C
              ((hrcInv b).trans ((Bounded.subset_adjoinPt _ _).trans ((hadjD b d'I).trans hC))))))
    (fun b hb => by
      have hm := hβM b hb
      have hfd := fourierDist_val_eq_oPow_twist D (U b) (base_subset_ext0 _ b)
        (fun i => b (aI i)) (fun i => coord_mem_ext0 _ (aI i))
        (b cI) (b eI) (b rI) hm.1 hm.2.2.1 hm.2.2.2.1
        (coord_mem_ext0 _ cI) (coord_mem_ext0 _ eI) (coord_mem_ext0 _ rI)
        hm.2.2.2.2.1 hm.2.2.2.2.2.1 hm.2.2.2.2.2.2.1
      unfold Dist.val at hfd
      have hfam_eq : ifnBc (sce_le (base_subset_ext0 (fourierSetting hc S) b) (coord_mem_ext0 _ rI)
            (base_inv (coord_mem_ext0 _ cI))) (D.fam (b rI) (b cI)⁻¹ hm.2.2.2.1 (inv_ne_zero hm.1)) =
          ifnBc (hrcInv b) (D.fam (b rI) (b cInvI) hm.2.2.2.1 (hcInv_ne b hb)) := by
        have aux : ∀ (y₁ y₂ : VF M) (hy : y₁ = y₂) (h1 : y₁ ≠ 0) (h2 : y₂ ≠ 0)
            (hm1 : y₁.val ∈ ((U b).C.base : Set M)) (hm2 : y₂.val ∈ ((U b).C.base : Set M)),
            ifnBc (sce_le (base_subset_ext0 (fourierSetting hc S) b) (coord_mem_ext0 _ rI) hm1)
              (D.fam (b rI) y₁ hm.2.2.2.1 h1) =
            ifnBc (sce_le (base_subset_ext0 (fourierSetting hc S) b) (coord_mem_ext0 _ rI) hm2)
              (D.fam (b rI) y₂ hm.2.2.2.1 h2) := by
          rintro y _ rfl _ _ _ _; rfl
        exact aux _ _ hm.2.1.symm _ _ (base_inv (coord_mem_ext0 _ cI)) (coord_mem_ext0 _ cInvI)
      have hcbox_eq : cBox (n := n) (U b) (b cI)⁻¹ (inv_ne_zero hm.1) (base_inv (coord_mem_ext0 _ cI)) =
          cBox (n := n) (U b) (b cInvI) (hcInv_ne b hb) (coord_mem_ext0 _ cInvI) := by
        have aux : ∀ (y₁ y₂ : VF M) (hy : y₁ = y₂) (h1 : y₁ ≠ 0) (h2 : y₂ ≠ 0)
            (hm1 : y₁.val ∈ ((U b).C.base : Set M)) (hm2 : y₂.val ∈ ((U b).C.base : Set M)),
            cBox (n := n) (U b) y₁ h1 hm1 = cBox (n := n) (U b) y₂ h2 hm2 := by
          rintro y _ rfl _ _ _ _; rfl
        exact aux _ _ hm.2.1.symm _ _ (base_inv (coord_mem_ext0 _ cI)) (coord_mem_ext0 _ cInvI)
      rw [hfam_eq, hcbox_eq, ← hFh (b cI) (b eI) hm.1 hm.2.2.1,
        ← hF (b rI) (b cInvI) hm.2.2.2.1 (hcInv_ne b hb)] at hfd
      obtain ⟨Grep, hG1, hG2⟩ := irep_twistBox (hrcInv b)
        (F (b rI) (b cInvI) hm.2.2.2.1 (hcInv_ne b hb))
        H.k H.ε (X _ _ hm.2.2.2.1 (hcInv_ne b hb)) H.hε (hrep _ _ hm.2.2.2.1 (hcInv_ne b hb))
        (b cInvI) (hcInv_ne b hb) (coord_mem_ext0 _ cInvI)
        (fun i => b (aI i)) (fun i => coord_mem_ext0 _ (aI i))
      rw [valAt_mk_eq_irepSliceOmega, ← hG2, integralIFn_mk] at hfd
      have hmk : Ideal.Quotient.mk (fnVOIdeal (U b))
          (algebraMap (KR (U b)) (FnOmega (U b)) (oPow' (U b) n (b rI) hm.2.2.2.1 (coord_mem_ext0 _ rI)) *
            irepSliceOmega (Fh (b cI) (b eI) hm.1 hm.2.2.1) (fun i => b (aI i)) (hce b)
              (fun i => coord_mem_ext0 _ (aI i))) =
          Ideal.Quotient.mk (fnVOIdeal (U b))
          (algebraMap (KR (U b)) (FnOmega (U b)) (oPow' (U b) n (b cI) hm.1 (coord_mem_ext0 _ cI)) *
            ⟨leb Grep.1, leb_inv Grep.2⟩) := by
        simpa only [toKCC, RingHom.comp_apply, map_mul] using hfd
      have hd_mem : ∀ i : Fin 1, (![b dI] i).val ∈ ((U b).C.base : Set M) :=
        fun i => by rw [Subsingleton.elim i 0]; exact coord_mem_ext0 _ dI
      have hd'_mem : ∀ i : Fin 1, (![b d'I] i).val ∈ ((U b).C.base : Set M) :=
        fun i => by rw [Subsingleton.elim i 0]; exact coord_mem_ext0 _ d'I
      have hvalEq := valU_eq_of_kcc_eq _ _ hmk ![b dI] ![b d'I] hd_mem hd'_mem hm.2.2.2.2.2.2.2
      have hL (q : Fin (6 + n)) (hq : ∀ i : Fin 1, (![b q] i).val ∈ ((U b).C.base : Set M)) :
          valU (irepSliceOmega (Fh (b cI) (b eI) hm.1 hm.2.2.1) (fun i => b (aI i)) (hce b)
            (fun i => coord_mem_ext0 _ (aI i))) ![b q] hq =
          ∑ j, (Hhat.ε j : KR (U b)) * Bounded.toKRC hc (ModelValueGroup M) _
            (Bounded.cls hc (Bounded.extObj (hadj₁ b q)
              (Bounded.fibreObject (Xh (b cI) (b eI) hm.1 hm.2.2.1 j)
                (Fin.append ![b q] (fun i => b (aI i)))))) := by
        unfold valU
        rw [irepRaw_eq_signed (Fh _ _ hm.1 hm.2.2.1) (fun i => b (aI i)) (hce b)
          (fun i => coord_mem_ext0 _ (aI i)) ![b q] hq Hhat.k Hhat.ε (Xh _ _ hm.1 hm.2.2.1) Hhat.hε
          (hreph _ _ hm.1 hm.2.2.1)]
        simp only [Bounded.valueAt, Bounded.baseChangeKRC_toKRC, Bounded.baseChange_cls]
      rw [valU_smul_oPow _ (b rI) hm.2.2.2.1 (coord_mem_ext0 _ rI) ![b dI] hd_mem _ _ _ (hL dI hd_mem),
        valU_smul_oPow _ (b rI) hm.2.2.2.1 (coord_mem_ext0 _ rI) ![b d'I] hd'_mem _ _ _ (hL d'I hd'_mem),
        valU_smul_oPow _ (b cI) hm.1 (coord_mem_ext0 _ cI) ![b dI] hd_mem _ _ _
          (valU_leb_signedRep Grep H.k H.ε _ H.hε hG1 ![b dI] hd_mem),
        valU_smul_oPow _ (b cI) hm.1 (coord_mem_ext0 _ cI) ![b d'I] hd'_mem _ _ _
          (valU_leb_signedRep Grep H.k H.ε _ H.hε hG1 ![b d'I] hd'_mem)] at hvalEq
      exact hvalEq)
  obtain ⟨N₁, hN₁⟩ := distFamilySupport_bound_eventually hc ϖ hU S hS (fourierDist D) Hhat hHhat
  obtain ⟨N₂, hN₂⟩ := distFamilySupport_bound_eventually hc ϖ hU S hS D H hH
  obtain ⟨N₃, hN₃⟩ := distFamilyVol_finite_eventually hc ϖ hU S hS D H hH
  obtain ⟨N₄, hN₄⟩ := distMmInv_eventually hc ϖ hU S hS D H hH
  refine ⟨max N₀ (max N₁ (max N₂ (max N₃ N₄))),
    fun L hL ψ hψ c e r a hc0 he0 hr0 hae hrc hra => ?_⟩
  have hL0 : N₀ < L.p := (le_max_left _ _).trans_lt hL
  have hL1 : N₁ < L.p := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hL
  have hL2 : N₂ < L.p := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hL
  have hL3 : N₃ < L.p := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans_lt hL
  have hL4 : N₄ < L.p := ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans_lt hL
  have hcInv0 : c⁻¹ ≠ 0 := inv_ne_zero hc0
  obtain ⟨u₁, hu₁⟩ := hN₁ L hL1 c e hc0 he0
  obtain ⟨u₂, hu₂⟩ := hN₂ L hL2 r c⁻¹ hr0 hcInv0
  obtain ⟨W, _, hW⟩ := exists_dot_bound L.carrier a hcInv0
  let U₀ : L.carrier := if vL L.carrier u₂ ≤ vL L.carrier W then W else u₂
  have hu₂U₀ : vL L.carrier u₂ ≤ vL L.carrier U₀ := by
    dsimp only [U₀]; split_ifs with hle; exact hle; exact le_rfl
  have hWU₀ : vL L.carrier W ≤ vL L.carrier U₀ := by
    dsimp only [U₀]; split_ifs with hle; exact le_rfl; exact (not_le.mp hle).le
  let box : Set (Fin n → L.carrier) := {y | ∀ i, vL L.carrier (y i) ≤ vL L.carrier c⁻¹}
  have hbox_meas : MeasurableSet box := by
    dsimp only [box]
    rw [← cube_zero_sub_one_eq_box L.carrier hcInv0]
    exact measurableSet_cube L.carrier 0 (ordZ L.carrier c⁻¹ - 1)
  let S₂ : Finset (L.carrier ⧸ mmSub L.carrier) := (closedBall_cosets_finite U₀).toFinset
  have hS₂_supp : ∀ y ∈ box, ∀ q : L.carrier ⧸ mmSub L.carrier, q ∉ S₂ →
      familyLocalCoeff H L ![r, c⁻¹] y (Quotient.out q - dot L.carrier a y) = 0 := by
    intro y hy q hq
    apply hu₂ y (Quotient.out q - dot L.carrier a y)
    intro hle
    apply hq
    apply (Set.Finite.mem_toFinset _).mpr
    change vL L.carrier (Quotient.out q) ≤ vL L.carrier U₀
    have heq : Quotient.out q = (Quotient.out q - dot L.carrier a y) + dot L.carrier a y := by ring
    rw [heq]
    exact ((vL L.carrier).map_add _ _).trans (max_le (hle.trans hu₂U₀) ((hW y hy).trans hWU₀))
  have hbL_of (d v : L.carrier) (hv : vL L.carrier v ≤ 1) :
      L.HoldsAt β (Fin.append ![c, c⁻¹, e, r, d + v, d] a) Fin.elim0 := by
    let FL := SpecialTransformations.Section6.ConcreteValued.fieldInterpretation (vL L.carrier)
    let b : Fin (6 + n) → L.carrier := Fin.append ![c, c⁻¹, e, r, d + v, d] a
    have hbc : b cI = c := by simp [b, cI, Fin.append_left]
    have hbcInv : b cInvI = c⁻¹ := by simp [b, cInvI, Fin.append_left]
    have hbe : b eI = e := by simp [b, eI, Fin.append_left]
    have hbr : b rI = r := by simp [b, rI, Fin.append_left]
    have hbd : b dI = d + v := by simp [b, dI, Fin.append_left]
    have hbd' : b d'I = d := by simp [b, d'I, Fin.append_left]
    have hpt : (fun i => b (aI i)) = a := funext (Fin.append_right _ a)
    change Holds L.pt β (L.assign b Fin.elim0)
    simp only [β, t, holds_and, holds_not, holds_iInf, holds_le, holds_rvEqZero,
      ptValue_rv, ptValue_var, ptValue_rvOne, ptValue_vfSub, PointedLocalField.assign,
      mixedAssign, Sum.elim_inl, rvMap_eq, rvZero_eq, rvOne_eq, le_inr, vfNeg_eq, vfAdd_eq,
      _root_.RVCalc.vrv_rv, _root_.RVCalc.rv_eq_none_iff, Sum.inr.injEq, value_one,
      ← sub_eq_add_neg, hbcInv, hbe, hbr, hbd, hbd']
    refine ⟨?_, he0, hr0,
      fun i => by rw [congrFun hpt i]; exact ((uniformInBoxL_iff he0 a).mp hae) i,
      vL_le_inv_of_mul_le_one L.carrier hc0 hrc, fun i => ?_, ?_⟩
    · change Holds L.pt ((vfMulT (Term.var (Sum.inl cI)) (Term.var (Sum.inl cInvI))).equal vfOneT)
        (L.assign b Fin.elim0)
      rw [holds_eq]
      have hL : ptValue L.pt (L.assign b Fin.elim0)
          (vfMulT (Term.var (Sum.inl cI)) (Term.var (Sum.inl cInvI))) = FL.pack (c * c⁻¹) :=
        realize_vfMulT FL.pack L.pt _ (fun x y => (FL.mul x y).symm)
          (by change Sum.inl (b cI) = FL.pack c; rw [hbc]; rfl)
          (by change Sum.inl (b cInvI) = FL.pack c⁻¹; rw [hbcInv]; rfl)
      have hR : ptValue L.pt (L.assign b Fin.elim0) vfOneT = FL.pack 1 :=
        realize_vfOneT FL.pack L.pt _ FL.one.symm
      rw [hL, hR, mul_inv_cancel₀ hc0]
    · have hM : ptValue L.pt (L.assign b Fin.elim0)
          (vfMulT (Term.var (Sum.inl rI)) (Term.var (Sum.inl (aI i)))) = Sum.inl (r * a i) :=
        realize_vfMulT FL.pack L.pt (L.assign b Fin.elim0) (fun x y => (FL.mul x y).symm)
          (by change Sum.inl (b rI) = FL.pack r; rw [hbr]; rfl)
          (by change Sum.inl (b (aI i)) = FL.pack (a i); rw [congrFun hpt i]; rfl)
      change iLe iRVOne (iRv (ptValue L.pt (L.assign b Fin.elim0)
        (vfMulT (Term.var (Sum.inl rI)) (Term.var (Sum.inl (aI i))))))
      rw [hM, rvMap_eq, rvOne_eq, le_inr, _root_.RVCalc.vrv_rv, value_one, map_mul]
      exact hra i
    · rw [add_sub_cancel_left]; exact hv
  have hB2_vol (j : Fin H.r) (d v : L.carrier) :
      (B₂ j).volL L (Fin.append ![c, c⁻¹, e, r, d + v, d] a) Fin.elim0 =
        (twistBoxPintCode (H.code j)).volL L (Fin.append (Fin.append ![r, c⁻¹] ![c⁻¹, d + v]) a) Fin.elim0 := by
    dsimp only [B₂]; apply relabelParams_vol
    have hcomp : Fin.append ![c, c⁻¹, e, r, d + v, d] a ∘ fourierTwistSelect n dI =
        Fin.append (Fin.append ![r, c⁻¹] ![c⁻¹, d + v]) a := by
      rw [fourierTwistSelect_eq]
      have hpt : Fin.append ![c, c⁻¹, e, r, d + v, d] a ∘ Fin.natAdd 6 = a := funext (Fin.append_right _ a)
      rw [hpt]
      congr 1
    rw [← hcomp]; funext u; cases u with | inl l => rfl | inr l => exact l.elim0
  have hB2'_vol (j : Fin H.r) (d v : L.carrier) :
      (B₂' j).volL L (Fin.append ![c, c⁻¹, e, r, d + v, d] a) Fin.elim0 =
        (twistBoxPintCode (H.code j)).volL L (Fin.append (Fin.append ![r, c⁻¹] ![c⁻¹, d]) a) Fin.elim0 := by
    dsimp only [B₂']; apply relabelParams_vol
    have hcomp : Fin.append ![c, c⁻¹, e, r, d + v, d] a ∘ fourierTwistSelect n d'I =
        Fin.append (Fin.append ![r, c⁻¹] ![c⁻¹, d]) a := by
      rw [fourierTwistSelect_eq]
      have hpt : Fin.append ![c, c⁻¹, e, r, d + v, d] a ∘ Fin.natAdd 6 = a := funext (Fin.append_right _ a)
      rw [hpt]
      congr 1
    rw [← hcomp]; funext u; cases u with | inl l => rfl | inr l => exact l.elim0
  have hhaar_pos : 0 < haarPi L.carrier n (cube L.carrier 0 (ordZ L.carrier c)) := by
    have hdx_pos := dxMeasure_cube_toReal_pos L.carrier (n := n) 0 (ordZ L.carrier c)
    by_contra hle
    have h0 : haarPi L.carrier n (cube L.carrier 0 (ordZ L.carrier c)) = 0 :=
      le_antisymm (not_lt.mp hle) zero_le
    have hdx0 : dxMeasure L.carrier n (cube L.carrier 0 (ordZ L.carrier c)) = 0 := by
      unfold dxMeasure; simp [h0]
    rw [hdx0, ENNReal.toReal_zero] at hdx_pos
    exact lt_irrefl _ hdx_pos
  have hint_d (d : L.carrier) :
      IntegrableOn (fun y => familyLocalCoeff H L ![r, c⁻¹] y (d - dot L.carrier a y))
        box (dxMeasure L.carrier n) ∧
      ∫ y in box, familyLocalCoeff H L ![r, c⁻¹] y (d - dot L.carrier a y) ∂(dxMeasure L.carrier n) =
        ∑ j, (H.ε j : ℝ) * qInvSqrt L.carrier ^ (n + H.k j) *
          ((twistBoxPintCode (H.code j)).volL L
            (Fin.append (Fin.append ![r, c⁻¹] ![c⁻¹, d]) a) Fin.elim0).toReal := by
    have hbridge := hN₀ L hL0 (Fin.append ![c, c⁻¹, e, r, d + 0, d] a) (hbL_of d 0 (by simp [zero_le]))
    have hB2'_fin (j : Fin H.r) :
        (twistBoxPintCode (H.code j)).volL L
          (Fin.append (Fin.append ![r, c⁻¹] ![c⁻¹, d]) a) Fin.elim0 < ⊤ := by
      let b : Fin (6 + n) → L.carrier := Fin.append ![c, c⁻¹, e, r, d + 0, d] a
      have hbc : b cI = c := by simp [b, cI, Fin.append_left]
      have hA := hbridge.1.2.2.2 j
      change (mulOPowCode n cI (B₂' j)).volL L b Fin.elim0 < ⊤ at hA
      rw [mulOPowCode_volL n cI (relabelParams_qf (twistBoxPintCode_isQF (H.qf j)) _) L b
          (by rw [hbc]; exact hc0),
        hbc, hB2'_vol j d 0] at hA
      by_contra htop
      have heq : (twistBoxPintCode (H.code j)).volL L
          (Fin.append (Fin.append ![r, c⁻¹] ![c⁻¹, d]) a) Fin.elim0 = ⊤ :=
        top_unique (not_lt.mp htop)
      rw [heq, ENNReal.mul_top hhaar_pos.ne'] at hA
      exact lt_irrefl ⊤ hA
    have hterm (j : Fin H.r) :=
      twistBoxPintCode_integrable (H.code j) (H.qf j) L ![r, c⁻¹] hcInv0 d a (hB2'_fin j)
        (fun y _ => hN₃ L hL3 r c⁻¹ hr0 hcInv0 j (d - dot L.carrier a y) y)
    simp_rw [auxParamFibreCode_eq] at hterm
    refine ⟨?_, ?_⟩
    · unfold familyLocalCoeff
      refine integrable_finsetSum Finset.univ fun j _ => ?_
      have := (hterm j).1.const_mul (H.ε j : ℝ); simpa only [box, mul_assoc] using this
    · unfold familyLocalCoeff
      rw [integral_finsetSum Finset.univ (fun j _ => by
        have := (hterm j).1.const_mul (H.ε j : ℝ); simpa only [box, mul_assoc] using this)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have heq := (hterm j).2
      calc ∫ y in box, (H.ε j : ℝ) * qInvSqrt L.carrier ^ H.k j *
              ((paramFibreCode (H.code j)).volL L
                (Fin.append ![r, c⁻¹] (Fin.append ![d - dot L.carrier a y] y)) Fin.elim0).toReal
            ∂(dxMeasure L.carrier n)
          = (H.ε j : ℝ) * ∫ y in box, qInvSqrt L.carrier ^ H.k j *
              ((paramFibreCode (H.code j)).volL L
                (Fin.append ![r, c⁻¹] (Fin.append ![d - dot L.carrier a y] y)) Fin.elim0).toReal
            ∂(dxMeasure L.carrier n) := by
            simp_rw [mul_assoc]; exact integral_const_mul (H.ε j : ℝ) _
        _ = (H.ε j : ℝ) * (qInvSqrt L.carrier ^ (n + H.k j) *
              ((twistBoxPintCode (H.code j)).volL L
                (Fin.append (Fin.append ![r, c⁻¹] ![c⁻¹, d]) a) Fin.elim0).toReal) := by
            dsimp only [box]; rw [heq]
        _ = _ := by ring
  have hshift_eq : ∀ y : Fin n → L.carrier,
      ψ (dot L.carrier a y) * H.loc L ψ ![r, c⁻¹] y =
        spPsi (fun d => familyLocalCoeff H L ![r, c⁻¹] y (d - dot L.carrier a y)) ψ := by
    intro y
    change ψ (dot L.carrier a y) * spPsi (fun d => familyLocalCoeff H L ![r, c⁻¹] y d) ψ = _
    exact (spPsi_shift (f := fun d => familyLocalCoeff H L ![r, c⁻¹] y d)
      (fun d u hu => hN₄ L hL4 r c⁻¹ y d u hr0 hcInv0 hu) hψ (dot L.carrier a y)).symm
  have hRHS := integral_spPsi_eq_spPsi_integral L.carrier ψ hbox_meas
    (fun d y => familyLocalCoeff H L ![r, c⁻¹] y (d - dot L.carrier a y)) S₂ hS₂_supp
    (fun q _ => (hint_d (Quotient.out q)).1)
  have hcon_int : ∫ y in box, ψ (dot L.carrier a y) * H.loc L ψ ![r, c⁻¹] y ∂(dxMeasure L.carrier n) =
      ∫ y in box, spPsi (fun d => familyLocalCoeff H L ![r, c⁻¹] y (d - dot L.carrier a y)) ψ
        ∂(dxMeasure L.carrier n) :=
    setIntegral_congr_fun hbox_meas fun y _ => hshift_eq y
  change ((dxMeasure L.carrier n (cube L.carrier 0 (ordZ L.carrier r))).toReal : ℂ) *
      spPsi (fun d => familyLocalCoeff Hhat L ![c, e] a d) ψ =
    ((dxMeasure L.carrier n (cube L.carrier 0 (ordZ L.carrier c))).toReal : ℂ) *
      ∫ y in box, ψ (dot L.carrier a y) * H.loc L ψ ![r, c⁻¹] y ∂(dxMeasure L.carrier n)
  rw [hcon_int, hRHS.1, spPsi_mul_left L.carrier, spPsi_mul_left L.carrier]
  have hfin₁ : (Function.support fun q : L.carrier ⧸ mmSub L.carrier =>
      (dxMeasure L.carrier n (cube L.carrier 0 (ordZ L.carrier r))).toReal *
        familyLocalCoeff Hhat L ![c, e] a (Quotient.out q)).Finite :=
    (closedBall_cosets_finite u₁).subset fun q hq => by
      by_contra hnot; exact hq (by simp [hu₁ a (Quotient.out q) hnot])
  have hfin₂ : (Function.support fun q : L.carrier ⧸ mmSub L.carrier =>
      (dxMeasure L.carrier n (cube L.carrier 0 (ordZ L.carrier c))).toReal *
        ∫ y in box, familyLocalCoeff H L ![r, c⁻¹] y (Quotient.out q - dot L.carrier a y)
          ∂(dxMeasure L.carrier n)).Finite :=
    hRHS.2.subset fun q hq => by
      intro h0; exact hq (by simp [h0])
  refine spPsi_sub_eq_zero hfin₁ hfin₂ (fun d v hv => ?_) hψ
  have hbr := (hN₀ L hL0 (Fin.append ![c, c⁻¹, e, r, d + v, d] a) (hbL_of d v hv)).2
  let b : Fin (6 + n) → L.carrier := Fin.append ![c, c⁻¹, e, r, d + v, d] a
  have hbc : b cI = c := by simp [b, cI, Fin.append_left]
  have hbe : b eI = e := by simp [b, eI, Fin.append_left]
  have hbr' : b rI = r := by simp [b, rI, Fin.append_left]
  have hpt : (fun i => b (aI i)) = a := funext (Fin.append_right _ a)
  have hLHS_eq (w : L.carrier) (q : Fin (6 + n)) (hq : b q = w) :
      (∑ j, (Hhat.ε j : ℝ) * qInvSqrt L.carrier ^ (n + Hhat.k j) *
        ((mulOPowCode n rI (distFibreCode (Hhat.code j) cI eI q aI)).volL L b Fin.elim0).toReal) =
      (dxMeasure L.carrier n (cube L.carrier 0 (ordZ L.carrier r))).toReal *
        familyLocalCoeff Hhat L ![c, e] a w := by
    unfold familyLocalCoeff
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, mulOPowCode_volL_dx n rI (distFibreCode_isQF (Hhat.qf j) _ _ _ _) L b
        (by rw [hbr']; exact hr0),
      distFibreCode_volL, hbc, hbe, hbr', hq, hpt]
    ring
  have hRHS_eq (w : L.carrier) (B : (j : Fin H.r) → VFCode (6 + n) 0 (n + H.k j))
      (hBqf : ∀ j, (B j).IsQF)
      (hBvol : ∀ j, (B j).volL L b Fin.elim0 =
        (twistBoxPintCode (H.code j)).volL L (Fin.append (Fin.append ![r, c⁻¹] ![c⁻¹, w]) a) Fin.elim0) :
      (∑ j, (H.ε j : ℝ) * qInvSqrt L.carrier ^ (n + (n + H.k j)) *
        ((mulOPowCode n cI (B j)).volL L b Fin.elim0).toReal) =
      (dxMeasure L.carrier n (cube L.carrier 0 (ordZ L.carrier c))).toReal *
        ∫ y in box, familyLocalCoeff H L ![r, c⁻¹] y (w - dot L.carrier a y) ∂(dxMeasure L.carrier n) := by
    rw [(hint_d w).2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, mulOPowCode_volL_dx n cI (hBqf j) L b (by rw [hbc]; exact hc0), hbc, hBvol j]
    ring
  rw [hLHS_eq (d + v) dI (by simp [b, dI, Fin.append_left]),
    hLHS_eq d d'I (by simp [b, d'I, Fin.append_left]),
    hRHS_eq (d + v) B₂ (fun j => relabelParams_qf (twistBoxPintCode_isQF (H.qf j)) _) (fun j => hB2_vol j d v),
    hRHS_eq d B₂' (fun j => relabelParams_qf (twistBoxPintCode_isQF (H.qf j)) _) (fun j => hB2'_vol j d v)] at hbr
  exact hbr

end PointedOps

end UniformDistAndOps

section Pointed

open private cube_subset_of_mem_of_le from SpecializingHK.PaperII.Section5.Schwartz

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
  (hhens : SpecializingHK.PaperI.Section3.IsHenselian S.base)

include hU hS hhens in
/-- **Proposition 3.7 (1).** For a uniform `h` with family `H`, for `p_L` large and every `ψ ∈ Ψ_L`, the function
`h_{L,ψ}(x) = H_{L,ψ}(e, x)` for `e ∈ L^×` with `x ∈ 𝔠(0, v_L(e))(L)` is well defined and locally constant. -/
theorem proposition_3_7_1 {n : ℕ} (h : FourierSection5.Bdd.AlmostInt (fourierSetting hc S) n)
    (H : KCCFamily 1 n) (hH : UniformAlmostInt hc ϖ S h H) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier,
      ∃ hL : (Fin n → L.carrier) → ℂ, IsLocallyConstant hL ∧
        ∀ (e : L.carrier) (x : Fin n → L.carrier), e ≠ 0 → InBoxL e x → hL x = H.loc L ψ ![e] x := by
  have hfin := almostFamilySupport_eventually hc ϖ hU S hS h H hH
  obtain ⟨N₁, h₁⟩ := compatLoc_eventually hc ϖ hU S hS h H hH hfin
  obtain ⟨N₂, h₂⟩ := uniform_loc_constancy hc ϖ hU S hS h H hH
  refine ⟨max N₁ N₂, fun L hL ψ hψ => ?_⟩
  refine glue_inBoxL (fun e => H.loc L ψ ![e])
    (h₁ L ((le_max_left _ _).trans_lt hL) ψ hψ) ?_
  intro e he
  obtain ⟨r, hr, hconst⟩ := h₂ L ((le_max_right _ _).trans_lt hL) e he
  exact ⟨r, hr, fun x y _ _ hxy => hconst ψ x y hxy⟩

include hU hS hhens in
/-- **Proposition 3.7 (2).** For a uniform `𝔇` with family `D`, for `p_L` large and every `ψ ∈ Ψ_L`,
`𝔇_{L,ψ}(𝔬(a, v_L(c))) = D_{L,ψ}(c, e, a)` (for `e` with `a ∈ 𝔠(0, v_L(e))(L)`) is a well-defined finitely additive
function on the open cubes of `L^n`; hence it defines a distribution on `L^n` (`extend_cube_additive`). -/
theorem proposition_3_7_2 {n : ℕ} (D : FourierSection5.Bdd.Dist (fourierSetting hc S) n)
    (H : KCCFamily 2 n) (hH : UniformDist hc ϖ S D H) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier,
      ∃ DL : (Fin n → L.carrier) → ℤ → ℂ, CubeAdditive L.carrier DL ∧
        ∀ (c e : L.carrier) (a : Fin n → L.carrier), c ≠ 0 → e ≠ 0 → InBoxL e a →
          DL a (ordZ L.carrier c) = H.loc L ψ ![c, e] a := by
  obtain ⟨N₁, hCompat⟩ := distCompatLoc_eventually hc ϖ hU S hS D H hH
  obtain ⟨N₂, hInv⟩ := distInvLoc_eventually hc ϖ hU S hS D H hH
  obtain ⟨N₃, hCoh⟩ := distCohLoc_eventually hc ϖ hU S hS D H hH
  refine ⟨max N₁ (max N₂ N₃), fun L hL ψ hψ => ?_⟩
  have hL1 : N₁ < L.p := (le_max_left _ _).trans_lt hL
  have hL2 : N₂ < L.p := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hL
  have hL3 : N₃ < L.p := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hL
  let cOf (γ : ℤ) : L.carrier := Classical.choose (ordZ_surjective (L := L.carrier) γ)
  have hcOf (γ : ℤ) : cOf γ ≠ 0 := (Classical.choose_spec (ordZ_surjective (L := L.carrier) γ)).1
  have hordOf (γ : ℤ) : ordZ L.carrier (cOf γ) = γ :=
    (Classical.choose_spec (ordZ_surjective (L := L.carrier) γ)).2
  let eOf (a : Fin n → L.carrier) : L.carrier := Classical.choose (exists_inBoxL (L := L) a)
  have heOf (a : Fin n → L.carrier) : eOf a ≠ 0 :=
    (Classical.choose_spec (exists_inBoxL (L := L) a)).1
  have hboxOf (a : Fin n → L.carrier) : InBoxL (eOf a) a :=
    (Classical.choose_spec (exists_inBoxL (L := L) a)).2
  let DL (a : Fin n → L.carrier) (γ : ℤ) : ℂ := H.loc L ψ ![cOf γ, eOf a] a
  have hagree : ∀ (c e : L.carrier) (a : Fin n → L.carrier), c ≠ 0 → e ≠ 0 → InBoxL e a →
      DL a (ordZ L.carrier c) = H.loc L ψ ![c, e] a := fun c e a hc0 he0 hae =>
    hCompat L hL1 ψ hψ (cOf (ordZ L.carrier c)) c (eOf a) e a
      (hcOf _) hc0 (heOf a) he0 (hordOf _) (hboxOf a) hae
  refine ⟨DL, ⟨?_, ?_⟩, hagree⟩
  · intro a b γ hba
    obtain ⟨e, he0, hae, hbe⟩ := UniformAux.exists_vL_bound_pair L.carrier a b
    have hae' : InBoxL e a := (uniformInBoxL_iff he0 a).mpr hae
    have hbe' : InBoxL e b := (uniformInBoxL_iff he0 b).mpr hbe
    have hba' : b ∈ cube L.carrier a (ordZ L.carrier (cOf γ)) := (hordOf γ).symm ▸ hba
    rw [← hordOf γ, hagree (cOf γ) e a (hcOf γ) he0 hae', hagree (cOf γ) e b (hcOf γ) he0 hbe']
    exact hInv L hL2 ψ hψ (cOf γ) e a b (hcOf γ) he0 hae' hbe' hba'
  · intro a γ γ' hγ s hsub hdis hcov
    let c := cOf γ
    let c' := cOf γ'
    have hc0 : c ≠ 0 := hcOf γ
    have hc'0 : c' ≠ 0 := hcOf γ'
    have hcc' : vL L.carrier c' ≤ vL L.carrier c :=
      (vL_le_iff hc'0 hc0).mpr (by rw [hordOf γ, hordOf γ']; exact hγ)
    obtain ⟨e, he0, hae, hce⟩ := UniformAux.exists_vL_bound_with_rad L.carrier a hc0
    have hae' : InBoxL e a := (uniformInBoxL_iff he0 a).mpr hae
    have hcoh_eq := hCoh L hL3 ψ hψ c c' e a hc0 hc'0 he0 hcc' hce hae'
    have hconst : ∀ b ∈ s, ∀ x ∈ cube L.carrier b γ',
        H.loc L ψ ![c', e] x = H.loc L ψ ![c', e] b := by
      intro b hbs x hxb
      have hba : b ∈ cube L.carrier a (ordZ L.carrier c) := hordOf γ ▸ hsub b hbs
      have hxa : x ∈ cube L.carrier a (ordZ L.carrier c) :=
        hordOf γ ▸ cube_subset_of_mem_of_le L.carrier (hsub b hbs) hγ hxb
      have hbe' : InBoxL e b :=
        (uniformInBoxL_iff he0 b).mpr (UniformAux.vL_le_of_mem_cube L.carrier hc0 hae hce hba)
      have hxe' : InBoxL e x :=
        (uniformInBoxL_iff he0 x).mpr (UniformAux.vL_le_of_mem_cube L.carrier hc0 hae hce hxa)
      exact (hInv L hL2 ψ hψ c' e b x hc'0 he0 hbe' hxe' (hordOf γ' ▸ hxb)).symm
    have hint_eq := UniformAux.integral_cube_of_partition_const L.carrier a γ γ' hγ s
      hsub hdis hcov (fun x => H.loc L ψ ![c', e] x) hconst
    rw [hordOf γ, hordOf γ'] at hcoh_eq
    rw [hint_eq] at hcoh_eq
    have hpos : ((dxMeasure L.carrier n (cube L.carrier 0 γ')).toReal : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (UniformAux.dxMeasure_cube_toReal_pos L.carrier 0 γ').ne'
    have hsum_eq : H.loc L ψ ![c, e] a = ∑ b ∈ s, H.loc L ψ ![c', e] b :=
      mul_left_cancel₀ hpos hcoh_eq
    rw [← hordOf γ, hagree c e a hc0 he0 hae', hsum_eq]
    refine Finset.sum_congr rfl fun b hbs => ?_
    have hbe' : InBoxL e b :=
      (uniformInBoxL_iff he0 b).mpr
        (UniformAux.vL_le_of_mem_cube L.carrier hc0 hae hce (hordOf γ ▸ hsub b hbs))
    exact (hordOf γ' ▸ hagree c' e b hc'0 he0 hbe').symm

include hU hS hhens in
/-- **Proposition 3.7 (3).** (a) The regular distribution of a uniform `h` (Fourier-ACVF's `AlmostInt.dist`)
specializes to the regular distribution of `h_{L,ψ}` with respect to `dx`: for a uniform family `D` of `dist h`,
`D_{L,ψ}(c, e, a) = ∫_{𝔬(a, v_L(c))} h_{L,ψ} dx`. (b) The Fourier transform of a uniform `𝔇` (`fourierDist`, given
with a uniform family `D̂`) specializes to the Fourier transform of `𝔇_{L,ψ}`: the distribution defined by `D̂` is
`φ ↦ 𝔇_{L,ψ}(𝓕_ψ φ)`. -/
theorem proposition_3_7_3 {n : ℕ} :
    (∀ (h : FourierSection5.Bdd.AlmostInt (fourierSetting hc S) n) (H : KCCFamily 1 n)
      (Hd : KCCFamily 2 n), UniformAlmostInt hc ϖ S h H → UniformDist hc ϖ S h.dist Hd →
      ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ ψ ∈ Psi L.carrier,
        ∀ (hL : (Fin n → L.carrier) → ℂ), (∀ (e : L.carrier) (x : Fin n → L.carrier), e ≠ 0 →
          InBoxL e x → hL x = H.loc L ψ ![e] x) →
        ∀ (c e : L.carrier) (a : Fin n → L.carrier), c ≠ 0 → e ≠ 0 → InBoxL e a →
          Hd.loc L ψ ![c, e] a = ∫ x in cube L.carrier a (ordZ L.carrier c), hL x ∂(dxMeasure L.carrier n)) ∧
    (∀ (D : FourierSection5.Bdd.Dist (fourierSetting hc S) n) (H Hhat : KCCFamily 2 n),
      UniformDist hc ϖ S D H → UniformDist hc ϖ S (FourierSection5.Bdd.fourierDist D) Hhat →
      ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ (ψ : AddChar L.carrier ℂ) (hψ : ψ ∈ Psi L.carrier),
        ∀ (T That : schwartzBruhat L.carrier n →ₗ[ℂ] ℂ),
          (∀ (c e : L.carrier) (a : Fin n → L.carrier), c ≠ 0 → e ≠ 0 → InBoxL e a →
            T ⟨(cube L.carrier a (ordZ L.carrier c)).indicator 1, cubeIndicator_mem L.carrier a _⟩ = H.loc L ψ ![c, e] a) →
          (∀ (c e : L.carrier) (a : Fin n → L.carrier), c ≠ 0 → e ≠ 0 → InBoxL e a →
            That ⟨(cube L.carrier a (ordZ L.carrier c)).indicator 1, cubeIndicator_mem L.carrier a _⟩ = Hhat.loc L ψ ![c, e] a) →
          ∀ φ : schwartzBruhat L.carrier n, That φ = T ⟨fourierDx L.carrier ψ φ, fourierDx_mem L.carrier ψ hψ φ⟩) := by
  constructor
  · intro h H Hd hH hHd
    obtain ⟨N, hReg⟩ := regDistLoc_eventually hc ϖ hU S hS h H Hd hH hHd
    refine ⟨N, fun L hL ψ hψ hL_fn hL_eq c e a hc0 he0 hae => ?_⟩
    let E : L.carrier := if vL L.carrier c ≤ vL L.carrier e then e else c
    have hE0 : E ≠ 0 := by dsimp only [E]; split_ifs <;> assumption
    have heE : vL L.carrier e ≤ vL L.carrier E := by
      dsimp only [E]; split_ifs with hle; exact le_rfl; exact (not_le.mp hle).le
    have hcE : vL L.carrier c ≤ vL L.carrier E := by
      dsimp only [E]; split_ifs with hle; exact hle; exact le_rfl
    have haE_vL : ∀ i, vL L.carrier (a i) ≤ vL L.carrier E := fun i =>
      (((uniformInBoxL_iff he0 a).mp hae) i).trans heE
    have haE : InBoxL E a := (uniformInBoxL_iff hE0 a).mpr haE_vL
    rw [hReg L hL ψ hψ c e E a hc0 he0 hE0 hae haE hcE]
    refine setIntegral_congr_fun (UniformAux.measurableSet_cube L.carrier a (ordZ L.carrier c))
      fun x hx => ?_
    have hxE : InBoxL E x :=
      (uniformInBoxL_iff hE0 x).mpr (UniformAux.vL_le_of_mem_cube L.carrier hc0 haE_vL hcE hx)
    exact (hL_eq E x hE0 hxE).symm
  · intro D H Hhat hH hHhat
    obtain ⟨N₁, hFour⟩ := fourierDistLoc_eventually hc ϖ hU S hS D H Hhat hH hHhat
    obtain ⟨N₂, hInv⟩ := distInvLoc_eventually hc ϖ hU S hS D H hH
    refine ⟨max N₁ N₂, fun L hL ψ hψ T That hT hThat => ?_⟩
    have hL1 : N₁ < L.p := (le_max_left _ _).trans_lt hL
    have hL2 : N₂ < L.p := (le_max_right _ _).trans_lt hL
    let T_F : schwartzBruhat L.carrier n →ₗ[ℂ] ℂ :=
      { toFun := fun φ => T ⟨fourierDx L.carrier ψ φ, fourierDx_mem L.carrier ψ hψ φ⟩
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
    exact UniformAux.linear_eq_of_eq_on_cubeIndicators L.carrier That T_F fun a γ hm => by
      obtain ⟨c, hc0, hcγ⟩ := ordZ_surjective (L := L.carrier) γ
      obtain ⟨e, he0, hae⟩ := exists_inBoxL (L := L) a
      have hae_vL : ∀ i, vL L.carrier (a i) ≤ vL L.carrier e := (uniformInBoxL_iff he0 a).mp hae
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
      have hThat_eq : That ⟨(cube L.carrier a (ordZ L.carrier c)).indicator 1, hm⟩ =
          Hhat.loc L ψ ![c, e] a := hThat c e a hc0 he0 hae
      have hFour_eq := hFour L hL1 ψ hψ c e r a hc0 he0 hr0 hae hrc hra
      have hTF_eq := UniformAux.linear_eval_fourierDx_cubeIndicator L.carrier ψ hψ T a hc0 hr0
        hrc hra (fun y => H.loc L ψ ![r, c⁻¹] y)
        (fun b hb hmb => hT r c⁻¹ b hr0 hcInv0 ((uniformInBoxL_iff hcInv0 b).mpr hb))
        (fun b y hb hy hyb =>
          (hInv L hL2 ψ hψ r c⁻¹ b y hr0 hcInv0 ((uniformInBoxL_iff hcInv0 b).mpr hb)
            ((uniformInBoxL_iff hcInv0 y).mpr hy) hyb).symm)
        (fourierDx_mem L.carrier ψ hψ ⟨(cube L.carrier a (ordZ L.carrier c)).indicator 1, hm⟩)
      have hpos : ((dxMeasure L.carrier n (cube L.carrier 0 (ordZ L.carrier r))).toReal : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (UniformAux.dxMeasure_cube_toReal_pos L.carrier 0 _).ne'
      apply mul_left_cancel₀ hpos
      rw [hThat_eq, hFour_eq]
      exact hTF_eq.symm

end Pointed

end SpecializingHK.PaperIII.Section3
