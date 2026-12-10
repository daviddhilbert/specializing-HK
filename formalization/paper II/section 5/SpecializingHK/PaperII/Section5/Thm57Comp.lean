import SpecializingHK.PaperII.Section5.Interfaces
import SpecializingHK.PaperII.Section5.Schwartz

/-!
# Paper II, §5.3: the computation in the proof of Theorem 5.7

This module proves `thm57Comp : Thm57Comp`: given a nonarchimedean local field `K`, a nonzero
polynomial `G ∈ K[y_1, …, y_n]`, data `P`, `V`, `ρ` satisfying `Thm57Hyp K G P V ρ` (`Θ_0` and
`𝒫'` from the proof of Theorem 5.7), and a character `ψ ∈ Ψ_K`, there is a function
`g : K^n → ℂ` that is locally constant on `W = {x | P(x) ≠ 0}` and agrees with `𝓕(abs(G)_K)` on
`W`:

1. Whenever `bernVol K G γ < ∞`, decomposing `Y_γ(K)` by the cosets of `a · y` in `K / 𝔪_K` gives
   `(𝐃_{a,γ})_K(ψ) = ∑_{c ∈ K / 𝔪_K} bernShiftVol K G a γ c · ψ(c)`, absolutely convergent.
2. Equation (5.3): for `a ∈ V`, `a' ∈ cube K a (ρ a)` and `γ' ≥ ρ a`,
   `(𝐃_{a',γ'})_K(ψ) = (𝐃_{a,ρ(a)})_K(ψ)`, by `𝒪_K`-invariance of the difference of shifted
   volumes and vanishing of the character sum over the finite group `𝒪_K / 𝔪_K`.
3. Defining `g(a) := (𝐃_{a,ρ(a)})_K(ψ)`, `g` is constant on `cube K a (ρ a)` for every `a ∈ V`,
   hence locally constant on `W ⊆ V`.
4. For `a ∈ V`, `b ∈ cube K a (ρ a)` and `γ ≥ ρ a`,
   `𝓕(abs(G)_K)(1_{cube K b γ}) = q_K^{-nγ} g(b) = ∫_{cube K b γ} g dμ_K`.
5. Every `φ ∈ 𝒮(K^n)` with support contained in `W` decomposes into a finite linear combination of
   indicators of pairwise disjoint cubes `cube K b γ₀` inside `W` with each `b` lying in some
   `cube K a_j (ρ a_j)` with `ρ a_j ≤ γ₀`; linearity of `𝓕(abs(G)_K)` and of the integral yields
   `𝓕(abs(G)_K)(φ) = ∫_W g φ dμ_K`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ValuativeRel
open scoped ENNReal Pointwise Topology

namespace SpecializingHK.PaperII.Section5

open SpecializingHK.PaperI.Section2

section Local

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-! ## Additive quotients `K / 𝔪_K`, `K / 𝒪_K`, `𝒪_K / 𝔪_K` and characters `ψ ∈ Ψ_K` -/

private def maxIdealSubgroup : AddSubgroup K where
  carrier := maxIdeal K
  zero_mem' := by
    change vL K 0 < 1
    rw [map_zero]
    exact zero_lt_one
  add_mem' := fun {x y} hx hy => by
    change vL K x < 1 at hx
    change vL K y < 1 at hy
    change vL K (x + y) < 1
    exact ((vL K).map_add x y).trans_lt (max_lt hx hy)
  neg_mem' := fun {x} hx => by
    change vL K x < 1 at hx
    change vL K (-x) < 1
    rw [Valuation.map_neg]
    exact hx

private def integersSubgroup : AddSubgroup K where
  carrier := integers K
  zero_mem' := by
    change vL K 0 ≤ 1
    rw [map_zero]
    exact zero_le_one
  add_mem' := fun {x y} hx hy => by
    change vL K x ≤ 1 at hx
    change vL K y ≤ 1 at hy
    change vL K (x + y) ≤ 1
    exact ((vL K).map_add x y).trans (max_le hx hy)
  neg_mem' := fun {x} hx => by
    change vL K x ≤ 1 at hx
    change vL K (-x) ≤ 1
    rw [Valuation.map_neg]
    exact hx

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem maxIdealSubgroup_le_integersSubgroup :
    maxIdealSubgroup K ≤ integersSubgroup K := by
  intro x hx
  change vL K x < 1 at hx
  exact le_of_lt hx

private abbrev QMax : Type := K ⧸ maxIdealSubgroup K

private abbrev QInt : Type := K ⧸ integersSubgroup K

private abbrev ResAdd : Type := 𝒪[K] ⧸ (IsLocalRing.maximalIdeal 𝒪[K]).toAddSubgroup

private theorem mem_maxIdeal_iff_mem_maximalIdeal (x : 𝒪[K]) :
    (x : K) ∈ maxIdeal K ↔ x ∈ IsLocalRing.maximalIdeal 𝒪[K] := by
  change vL K (x : K) < 1 ↔ _
  rw [← Valuation.mem_maximalIdeal_iff]
  rfl

private theorem finite_resAdd : Finite (ResAdd K) := by
  let f : ResAdd K →+ 𝓀[K] :=
    QuotientAddGroup.lift (IsLocalRing.maximalIdeal 𝒪[K]).toAddSubgroup
      (IsLocalRing.residue 𝒪[K]).toAddMonoidHom fun x hx =>
        (IsLocalRing.residue_eq_zero_iff x).mpr hx
  refine Finite.of_injective f ?_
  intro q₁ q₂ h
  refine QuotientAddGroup.induction_on q₁
    (fun x₁ => QuotientAddGroup.induction_on q₂ fun x₂ h => ?_) h
  change IsLocalRing.residue 𝒪[K] x₁ = IsLocalRing.residue 𝒪[K] x₂ at h
  rw [QuotientAddGroup.eq]
  change -x₁ + x₂ ∈ IsLocalRing.maximalIdeal 𝒪[K]
  rw [← IsLocalRing.residue_eq_zero_iff, map_add, map_neg, h, neg_add_cancel]

private def resAddToQMax : ResAdd K →+ QMax K :=
  QuotientAddGroup.lift (IsLocalRing.maximalIdeal 𝒪[K]).toAddSubgroup
    ((QuotientAddGroup.mk' (maxIdealSubgroup K)).comp 𝒪[K].toAddSubgroup.subtype)
    fun x hx => by
      change (QuotientAddGroup.mk (x : K) : QMax K) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      exact (mem_maxIdeal_iff_mem_maximalIdeal K x).mpr hx

private theorem resAddToQMax_mk (x : 𝒪[K]) :
    resAddToQMax K (QuotientAddGroup.mk x) = QuotientAddGroup.mk (x : K) :=
  rfl

private theorem resAddToQMax_injective : Function.Injective (resAddToQMax K) := by
  intro q₁ q₂ h
  refine QuotientAddGroup.induction_on q₁
    (fun x₁ => QuotientAddGroup.induction_on q₂ fun x₂ h => ?_) h
  rw [resAddToQMax_mk, resAddToQMax_mk, QuotientAddGroup.eq] at h
  rw [QuotientAddGroup.eq]
  exact (mem_maxIdeal_iff_mem_maximalIdeal K (-x₁ + x₂)).mp h

private def qMaxToQInt : QMax K →+ QInt K :=
  QuotientAddGroup.map (maxIdealSubgroup K) (integersSubgroup K) (AddMonoidHom.id K)
    (maxIdealSubgroup_le_integersSubgroup K)

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem qMaxToQInt_mk (x : K) :
    qMaxToQInt K (QuotientAddGroup.mk x) = QuotientAddGroup.mk x :=
  rfl

private theorem qMaxToQInt_resAddToQMax (g : ResAdd K) :
    qMaxToQInt K (resAddToQMax K g) = 0 := by
  refine QuotientAddGroup.induction_on g fun x => ?_
  rw [resAddToQMax_mk, qMaxToQInt_mk, QuotientAddGroup.eq_zero_iff]
  exact x.property

private def qMaxEquiv : QInt K × ResAdd K ≃ QMax K :=
  Equiv.ofBijective
    (fun p => QuotientAddGroup.mk (Quotient.out p.1) + resAddToQMax K p.2)
    ⟨by
      rintro ⟨a₁, g₁⟩ ⟨a₂, g₂⟩ h
      have ha : a₁ = a₂ := by
        have h' := congrArg (qMaxToQInt K) h
        simp only [map_add, qMaxToQInt_mk, qMaxToQInt_resAddToQMax, add_zero] at h'
        simpa only [QuotientAddGroup.out_eq'] using h'
      subst ha
      have hg : g₁ = g₂ := resAddToQMax_injective K (add_left_cancel h)
      exact Prod.ext rfl hg,
    by
      intro q
      refine QuotientAddGroup.induction_on q fun x => ?_
      let a : QInt K := QuotientAddGroup.mk x
      have hdiff : -(Quotient.out a) + x ∈ integersSubgroup K := by
        rw [← QuotientAddGroup.eq]
        change QuotientAddGroup.mk (Quotient.out a) = a
        exact QuotientAddGroup.out_eq' a
      let y : 𝒪[K] := ⟨-(Quotient.out a) + x, hdiff⟩
      refine ⟨(a, QuotientAddGroup.mk y), ?_⟩
      change QuotientAddGroup.mk (Quotient.out a) + QuotientAddGroup.mk (y : K) =
        QuotientAddGroup.mk x
      rw [← QuotientAddGroup.mk_add]
      congr 1
      change Quotient.out a + (-(Quotient.out a) + x) = x
      abel⟩

private theorem qMaxEquiv_apply (a : QInt K) (g : ResAdd K) :
    qMaxEquiv K (a, g) = QuotientAddGroup.mk (Quotient.out a) + resAddToQMax K g :=
  rfl

private theorem countable_qMax [MeasurableSpace K] [BorelSpace K] : Countable (QMax K) := by
  let S (q : QMax K) : Set K := (QuotientAddGroup.mk : K → QMax K) ⁻¹' {q}
  have hS_eq (q : QMax K) : S q = Quotient.out q +ᵥ maxIdeal K := by
    ext x
    simp only [S, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_vadd_set_iff_neg_vadd_mem,
      vadd_eq_add]
    have hq : (QuotientAddGroup.mk (Quotient.out q) : QMax K) = q := QuotientAddGroup.out_eq' q
    conv_lhs => rw [← hq, eq_comm]
    rw [QuotientAddGroup.eq]
    rfl
  have hmeas (q : QMax K) : MeasurableSet (S q) := by
    rw [hS_eq q]
    exact ((isOpen_maxIdeal K).vadd (Quotient.out q)).measurableSet
  have hdisj : Pairwise (fun q₁ q₂ => Disjoint (S q₁) (S q₂)) := by
    intro q₁ q₂ hne
    refine Set.disjoint_left.2 fun x hx₁ hx₂ => hne ?_
    exact (show QuotientAddGroup.mk x = q₁ from hx₁).symm.trans hx₂
  have hcnt := Measure.countable_meas_pos_of_disjoint_iUnion (μ := haar K) hmeas hdisj
  have hpos (q : QMax K) : 0 < haar K (S q) := by
    rw [hS_eq q, haar_vadd, haar_maxIdeal]
    exact zero_lt_one
  have huniv : {q : QMax K | 0 < haar K (S q)} = Set.univ := Set.eq_univ_of_forall hpos
  exact Set.countable_univ_iff.mp (huniv ▸ hcnt)

private theorem p_mem_maxIdeal : ((p K : ℕ) : K) ∈ maxIdeal K := by
  have hres : IsLocalRing.residue 𝒪[K] ((p K : ℕ) : 𝒪[K]) = 0 := by
    rw [map_natCast]
    exact ringChar.Nat.cast_ringChar
  have hmem : ((p K : ℕ) : 𝒪[K]) ∈ IsLocalRing.maximalIdeal 𝒪[K] :=
    (IsLocalRing.residue_eq_zero_iff _).mp hres
  have h := (mem_maxIdeal_iff_mem_maximalIdeal K ((p K : ℕ) : 𝒪[K])).mpr hmem
  have hcoe : (((p K : ℕ) : 𝒪[K]) : K) = ((p K : ℕ) : K) := by
    push_cast
    rfl
  rwa [hcoe] at h

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem psi_eq_of_sub_mem {ψ : AddChar K ℂ} (hψ : ψ ∈ Psi K) {x y : K}
    (h : x - y ∈ maxIdeal K) : ψ x = ψ y := by
  have hx : x = (x - y) + y := (sub_add_cancel x y).symm
  rw [hx, AddChar.map_add_eq_mul, hψ.1 (x - y) h, one_mul]

private theorem norm_psi_eq_one {ψ : AddChar K ℂ} (hψ : ψ ∈ Psi K) (x : K) : ‖ψ x‖ = 1 := by
  let p₀ := p K
  have hp : p₀.Prime := p_prime K
  have hex : ∃ N : ℕ, (p₀ ^ N : ℕ) • x ∈ maxIdeal K := by
    by_cases hx : x = 0
    · refine ⟨0, ?_⟩
      rw [hx, smul_zero]
      exact (maxIdealSubgroup K).zero_mem
    · by_cases hp0 : ((p₀ : ℕ) : K) = 0
      · refine ⟨1, ?_⟩
        rw [pow_one, nsmul_eq_mul, hp0, zero_mul]
        exact (maxIdealSubgroup K).zero_mem
      · have hp_ord : 0 < ordZ K ((p₀ : ℕ) : K) :=
          (vL_lt_one_iff hp0).mp (p_mem_maxIdeal K)
        let N : ℕ := (1 - ordZ K x).toNat
        refine ⟨N, ?_⟩
        rw [nsmul_eq_mul, Nat.cast_pow]
        have hpN : ((p₀ : ℕ) : K) ^ N ≠ 0 := pow_ne_zero N hp0
        rw [show ((p₀ : ℕ) : K) ^ N * x ∈ maxIdeal K ↔
              vL K (((p₀ : ℕ) : K) ^ N * x) < 1 from Iff.rfl,
          vL_lt_one_iff (mul_ne_zero hpN hx), ordZ_mul hpN hx, ordZ_pow]
        have hN : 1 - ordZ K x ≤ (N : ℤ) := Int.self_le_toNat (1 - ordZ K x)
        have hmul : (N : ℤ) * 1 ≤ (N : ℤ) * ordZ K ((p₀ : ℕ) : K) :=
          mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg N)
        omega
  obtain ⟨N, hN⟩ := hex
  have hpow : ψ x ^ (p₀ ^ N) = 1 := by
    rw [← AddChar.map_nsmul_eq_pow]
    exact hψ.1 _ hN
  have hnorm_pow : ‖ψ x‖ ^ (p₀ ^ N) = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have hm : p₀ ^ N ≠ 0 := (pow_pos hp.pos N).ne'
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (pow_lt_one₀ (norm_nonneg _) hlt hm).ne hnorm_pow
  · exact (one_lt_pow₀ hgt hm).ne' hnorm_pow

private def psiQMax {ψ : AddChar K ℂ} (hψ : ψ ∈ Psi K) : AddChar (QMax K) ℂ where
  toFun q := Quotient.liftOn' q ψ fun a b hab => by
    have h : -a + b ∈ maxIdealSubgroup K := QuotientAddGroup.leftRel_apply.mp hab
    have hsub : b - a ∈ maxIdeal K := by
      change b - a ∈ maxIdealSubgroup K
      rwa [sub_eq_add_neg, add_comm]
    exact (psi_eq_of_sub_mem K hψ hsub).symm
  map_zero_eq_one' := AddChar.map_zero_eq_one ψ
  map_add_eq_mul' q₁ q₂ :=
    QuotientAddGroup.induction_on q₁ fun x₁ =>
      QuotientAddGroup.induction_on q₂ fun x₂ => AddChar.map_add_eq_mul ψ x₁ x₂

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem psiQMax_mk {ψ : AddChar K ℂ} (hψ : ψ ∈ Psi K) (x : K) :
    psiQMax K hψ (QuotientAddGroup.mk x) = ψ x :=
  rfl

private theorem norm_psiQMax_eq_one {ψ : AddChar K ℂ} (hψ : ψ ∈ Psi K) (q : QMax K) :
    ‖psiQMax K hψ q‖ = 1 :=
  QuotientAddGroup.induction_on q fun x => norm_psi_eq_one K hψ x

private def psiResAdd {ψ : AddChar K ℂ} (hψ : ψ ∈ Psi K) : AddChar (ResAdd K) ℂ :=
  (psiQMax K hψ).compAddMonoidHom (resAddToQMax K)

private theorem sum_psiResAdd_eq_zero {ψ : AddChar K ℂ} (hψ : ψ ∈ Psi K)
    [Fintype (ResAdd K)] : ∑ g : ResAdd K, psiResAdd K hψ g = 0 := by
  obtain ⟨x, hx, hψx⟩ := hψ.2
  let g₀ : ResAdd K := QuotientAddGroup.mk ⟨x, hx⟩
  have hg₀ : psiResAdd K hψ g₀ ≠ 1 := by
    simpa [g₀, psiResAdd, resAddToQMax_mk, psiQMax_mk] using hψx
  have hshift : psiResAdd K hψ g₀ * ∑ g : ResAdd K, psiResAdd K hψ g =
      ∑ g : ResAdd K, psiResAdd K hψ g := by
    rw [Finset.mul_sum]
    simp_rw [← AddChar.map_add_eq_mul]
    exact Fintype.sum_bijective (g₀ + ·) (AddGroup.addLeft_bijective g₀) _ _ fun _ => rfl
  have hzero : (psiResAdd K hψ g₀ - 1) * ∑ g : ResAdd K, psiResAdd K hψ g = 0 := by
    linear_combination hshift
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hg₀)

private theorem qMaxEquiv_add_eq (a : QInt K) (g : ResAdd K) :
    ∃ t' : K, t' ∈ integers K ∧
      qMaxEquiv K (a, g) = QuotientAddGroup.mk (Quotient.out a + t') := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective g
  refine ⟨y.1, y.2, ?_⟩
  rw [qMaxEquiv_apply, resAddToQMax_mk, ← QuotientAddGroup.mk_add]

private theorem psiQMax_qMaxEquiv {ψ : AddChar K ℂ} (hψ : ψ ∈ Psi K)
    (a : QInt K) (g : ResAdd K) :
    psiQMax K hψ (qMaxEquiv K (a, g)) = ψ (Quotient.out a) * psiResAdd K hψ g := by
  rw [qMaxEquiv_apply, AddChar.map_add_eq_mul, psiQMax_mk]
  rfl

private theorem tsum_inv_mul_psiQMax_eq_zero {ψ : AddChar K ℂ} (hψ : ψ ∈ Psi K)
    (Φ : QMax K → ℝ)
    (hΦ_inv : ∀ c t : K, t ∈ integers K →
      Φ (QuotientAddGroup.mk (c + t)) = Φ (QuotientAddGroup.mk c))
    (hsum : Summable fun q' : QMax K => (Φ q' : ℂ) * psiQMax K hψ q') :
    (∑' q' : QMax K, (Φ q' : ℂ) * psiQMax K hψ q') = 0 := by
  have _ : Finite (ResAdd K) := finite_resAdd K
  let _ : Fintype (ResAdd K) := Fintype.ofFinite (ResAdd K)
  let f : QMax K → ℂ := fun q' => (Φ q' : ℂ) * psiQMax K hψ q'
  have hsum_prod : Summable (f ∘ qMaxEquiv K) :=
    ((qMaxEquiv K).summable_iff (f := f)).mpr hsum
  have hreidx : (∑' q' : QMax K, f q') = ∑' p : QInt K × ResAdd K, f (qMaxEquiv K p) :=
    ((qMaxEquiv K).tsum_eq f).symm
  have hprod : (∑' p : QInt K × ResAdd K, f (qMaxEquiv K p)) =
      ∑' a : QInt K, ∑' g : ResAdd K, f (qMaxEquiv K (a, g)) :=
    hsum_prod.tsum_prod' fun _ => Summable.of_finite
  have hinner (a : QInt K) :
      (∑' g : ResAdd K, f (qMaxEquiv K (a, g))) = 0 := by
    have hΦ_const (g : ResAdd K) :
        Φ (qMaxEquiv K (a, g)) = Φ (QuotientAddGroup.mk (Quotient.out a)) := by
      obtain ⟨t, ht, heq⟩ := qMaxEquiv_add_eq K a g
      rw [heq]
      exact hΦ_inv (Quotient.out a) t ht
    have hterm (g : ResAdd K) :
        f (qMaxEquiv K (a, g)) =
          ((Φ (QuotientAddGroup.mk (Quotient.out a)) : ℂ) * ψ (Quotient.out a)) *
            psiResAdd K hψ g := by
      dsimp only [f]
      rw [hΦ_const g, psiQMax_qMaxEquiv K hψ a g, mul_assoc]
    simp_rw [hterm]
    rw [tsum_fintype, ← Finset.mul_sum, sum_psiResAdd_eq_zero K hψ, mul_zero]
  calc (∑' q' : QMax K, (Φ q' : ℂ) * psiQMax K hψ q')
      = ∑' p : QInt K × ResAdd K, f (qMaxEquiv K p) := hreidx
    _ = ∑' a : QInt K, ∑' g : ResAdd K, f (qMaxEquiv K (a, g)) := hprod
    _ = ∑' _ : QInt K, (0 : ℂ) := tsum_congr hinner
    _ = 0 := tsum_zero

/-! ## Topology, cubes, continuity, and measure helpers -/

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

private theorem fracIdeal_anti {m₁ m₂ : ℤ} (h : m₁ ≤ m₂) :
    fracIdeal K m₂ ⊆ fracIdeal K m₁ := fun _ hx =>
  le_trans (WithTop.coe_le_coe.mpr h) hx

private theorem isCompact_fracIdeal (m : ℤ) : IsCompact (fracIdeal K m) := by
  obtain ⟨c, hc, hord⟩ := ordZ_surjective (L := K) (m - 1)
  have hEq : c • maxIdeal K = fracIdeal K m := by
    rw [← fracIdeal_one K, smul_fracIdeal K hc 1, hord]
    congr 1
    omega
  rw [← hEq]
  exact (isCompact_maxIdeal K).image (continuous_const_smul c)

private theorem isClosed_fracIdeal (m : ℤ) : IsClosed (fracIdeal K m) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  refine Filter.mem_of_superset
    (((isOpen_fracIdeal K m).vadd x).mem_nhds
      ⟨0, zero_mem_fracIdeal K m, by simp⟩) ?_
  rintro y ⟨t, ht, rfl⟩ hy
  have hmem : x ∈ fracIdeal K m := by
    have h1 := add_mem_fracIdeal K hy (neg_mem_fracIdeal K ht)
    simpa [vadd_eq_add, add_neg_cancel_right] using h1
  exact hx hmem

private theorem exists_fracIdeal_subset_nhds_zero {U : Set K} (hU : U ∈ 𝓝 (0 : K)) :
    ∃ m : ℤ, fracIdeal K m ⊆ U := by
  obtain ⟨γ, hγ, hγU⟩ := (IsValuativeTopology.hasBasis_nhds_zero' K).mem_iff.mp hU
  obtain ⟨c, hcEq⟩ := ValuativeRel.valuation_surjective γ
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hγ (by simpa using hcEq.symm)
  refine ⟨ordZ K c + 1, fun x hx => hγU ?_⟩
  change vL K x < γ
  rw [← hcEq]
  by_cases hx0 : x = 0
  · rw [hx0, map_zero, hcEq]
    exact zero_lt_iff.mpr hγ
  · rw [vL_lt_iff hx0 hc0]
    have hle : ((ordZ K c + 1 : ℤ) : WithTop ℤ) ≤ (ordZ K x : WithTop ℤ) := by
      simpa [fracIdeal, ord_of_ne_zero hx0] using hx
    rw [WithTop.coe_le_coe] at hle
    omega

private theorem mem_cube_self {n : ℕ} (a : Fin n → K) (γ : ℤ) : a ∈ cube K a γ := by
  intro i
  simp [WithTop.coe_lt_top]

private theorem isOpen_cube {n : ℕ} (a : Fin n → K) (γ : ℤ) : IsOpen (cube K a γ) := by
  rw [cube_eq_pi K a γ]
  exact isOpen_set_pi Set.finite_univ fun i _ => (isOpen_fracIdeal K (γ + 1)).vadd (a i)

private theorem isClosed_cube {n : ℕ} (a : Fin n → K) (γ : ℤ) : IsClosed (cube K a γ) := by
  rw [cube_eq_pi K a γ]
  exact isClosed_set_pi fun i _ => by
    have hEq : a i +ᵥ fracIdeal K (γ + 1) = (fun x => x - a i) ⁻¹' fracIdeal K (γ + 1) := by
      ext x
      simp [Set.mem_vadd_set_iff_neg_vadd_mem, neg_add_eq_sub]
    rw [hEq]
    exact (isClosed_fracIdeal K (γ + 1)).preimage (continuous_id.sub continuous_const)

private theorem isCompact_cube {n : ℕ} (a : Fin n → K) (γ : ℤ) : IsCompact (cube K a γ) := by
  rw [cube_eq_pi K a γ]
  exact isCompact_univ_pi fun i =>
    (isCompact_fracIdeal K (γ + 1)).image (continuous_const_vadd (a i))

private theorem cube_symm {n : ℕ} {a b : Fin n → K} {γ : ℤ} (h : a ∈ cube K b γ) :
    b ∈ cube K a γ := by
  intro i
  have hi : a i - b i ∈ fracIdeal K (γ + 1) :=
    (lt_ord_iff_add_one_le_ord K γ (a i - b i)).mp (h i)
  have hneg : b i - a i ∈ fracIdeal K (γ + 1) := by
    simpa [neg_sub] using neg_mem_fracIdeal K hi
  exact (lt_ord_iff_add_one_le_ord K γ (b i - a i)).mpr hneg

private theorem cube_subset_of_mem_of_le {n : ℕ} {a x : Fin n → K} {γ₁ γ₂ : ℤ}
    (hx : x ∈ cube K a γ₁) (hγ : γ₁ ≤ γ₂) : cube K x γ₂ ⊆ cube K a γ₁ := by
  intro y hy i
  have h1 : y i - x i ∈ fracIdeal K (γ₁ + 1) :=
    fracIdeal_anti K (by omega) ((lt_ord_iff_add_one_le_ord K γ₂ (y i - x i)).mp (hy i))
  have h2 : x i - a i ∈ fracIdeal K (γ₁ + 1) :=
    (lt_ord_iff_add_one_le_ord K γ₁ (x i - a i)).mp (hx i)
  have hsum : y i - a i ∈ fracIdeal K (γ₁ + 1) := by
    simpa [sub_add_sub_cancel] using add_mem_fracIdeal K h1 h2
  exact (lt_ord_iff_add_one_le_ord K γ₁ (y i - a i)).mpr hsum

private theorem cube_eq_of_mem {n : ℕ} {a b : Fin n → K} {γ : ℤ} (h : a ∈ cube K b γ) :
    cube K a γ = cube K b γ :=
  Set.Subset.antisymm
    (cube_subset_of_mem_of_le K h le_rfl)
    (cube_subset_of_mem_of_le K (cube_symm K h) le_rfl)

private theorem disjoint_cube_of_notMem {n : ℕ} {a b : Fin n → K} {γ : ℤ}
    (h : a ∉ cube K b γ) : Disjoint (cube K a γ) (cube K b γ) := by
  refine Set.disjoint_left.mpr fun x hxa hxb => h ?_
  rw [← cube_eq_of_mem K hxb]
  exact cube_symm K hxa

private theorem exists_cube_subset_nhds {n : ℕ} {a : Fin n → K} {U : Set (Fin n → K)}
    (hU : U ∈ 𝓝 a) : ∃ γ : ℤ, cube K a γ ⊆ U := by
  rw [nhds_pi, Filter.mem_pi'] at hU
  obtain ⟨s, V, hV, hVU⟩ := hU
  have hmf : ∀ i : Fin n, ∃ m : ℤ, a i +ᵥ fracIdeal K m ⊆ V i := by
    intro i
    have h0 : (fun t => a i + t) ⁻¹' V i ∈ 𝓝 (0 : K) := by
      have hcont : ContinuousAt (fun t : K => a i + t) 0 :=
        (continuous_const.add continuous_id).continuousAt
      simpa using hcont.preimage_mem_nhds (by simpa using hV i)
    obtain ⟨m, hm⟩ := exists_fracIdeal_subset_nhds_zero K h0
    refine ⟨m, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hm ht
  choose m hm using hmf
  let γ : ℤ := ∑ i : Fin n, max (m i) 0
  refine ⟨γ, ?_⟩
  rw [cube_eq_pi K a γ]
  refine Set.Subset.trans ?_ hVU
  intro x hx i _
  have hle : m i ≤ γ + 1 := by
    have h1 : max (m i) 0 ≤ γ :=
      Finset.single_le_sum (fun j _ => le_max_right (m j) 0) (Finset.mem_univ i)
    have h2 : m i ≤ max (m i) 0 := le_max_left _ _
    omega
  obtain ⟨t, ht, hxt⟩ := hx i (Set.mem_univ i)
  exact hm i ⟨t, fracIdeal_anti K hle ht, hxt⟩

private theorem isLocallyConstant_of_psi {ψ : AddChar K ℂ} (hψ : ψ ∈ Psi K) :
    IsLocallyConstant ψ := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  refine Filter.mem_of_superset
    (((isOpen_maxIdeal K).vadd x).mem_nhds ⟨0, by simp [maxIdeal], by simp⟩) ?_
  rintro y ⟨t, ht, rfl⟩
  simp [vadd_eq_add, AddChar.map_add_eq_mul, hψ.1 t ht]

private theorem isLocallyConstant_indicator_clopen {α : Type*} [TopologicalSpace α]
    {s : Set α} (hopen : IsOpen s) (hclosed : IsClosed s) {f : α → ℂ}
    (hf : IsLocallyConstant f) :
    IsLocallyConstant (s.indicator f) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  by_cases hx : x ∈ s
  · have h1 : ∀ᶠ y in 𝓝 x, y ∈ s := hopen.mem_nhds hx
    have h2 : ∀ᶠ y in 𝓝 x, f y = f x := (IsLocallyConstant.iff_eventually_eq (f := f)).mp hf x
    filter_upwards [h1, h2] with y hys hyf
    simp [Set.indicator_of_mem hys, Set.indicator_of_mem hx, hyf]
  · have h1 : ∀ᶠ y in 𝓝 x, y ∉ s := hclosed.isOpen_compl.mem_nhds hx
    filter_upwards [h1] with y hys
    simp [Set.indicator_of_notMem hys, Set.indicator_of_notMem hx]

private theorem exists_disjoint_cubes_same_union {n : ℕ} (γ : ℤ) (S : Finset (Fin n → K)) :
    ∃ T : Finset (Fin n → K), T ⊆ S ∧
      (⋃ a ∈ T, cube K a γ) = (⋃ a ∈ S, cube K a γ) ∧
      ∀ a ∈ T, ∀ b ∈ T, a ≠ b → Disjoint (cube K a γ) (cube K b γ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
  | @insert a S' _ ih =>
    obtain ⟨T', hT'sub, hU, hD⟩ := ih
    by_cases hcov : ∃ b ∈ T', a ∈ cube K b γ
    · obtain ⟨b, hbT', hab⟩ := hcov
      refine ⟨T', hT'sub.trans (Finset.subset_insert a S'), ?_, hD⟩
      rw [Finset.set_biUnion_insert, ← hU]
      refine Set.Subset.antisymm Set.subset_union_right (Set.union_subset ?_ Set.Subset.rfl)
      rw [cube_eq_of_mem K hab]
      intro x hx
      exact Set.mem_biUnion hbT' hx
    · push Not at hcov
      refine ⟨insert a T', Finset.insert_subset_insert a hT'sub, ?_, ?_⟩
      · rw [Finset.set_biUnion_insert, Finset.set_biUnion_insert, hU]
      · intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with rfl | hx' <;>
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact absurd rfl hxy
        · exact disjoint_cube_of_notMem K (hcov y hy')
        · exact (disjoint_cube_of_notMem K (hcov x hx')).symm
        · exact hD x hx' y hy' hxy

private theorem toReal_q_zpow (k : ℤ) :
    (((q K : ℝ≥0∞) ^ k).toReal : ℂ) = (q K : ℂ) ^ k := by
  rw [← ENNReal.rpow_intCast, ← ENNReal.toReal_rpow, ENNReal.toReal_natCast,
    Real.rpow_intCast, Complex.ofReal_zpow, Complex.ofReal_natCast]

private theorem qpow_ne_top (w : WithTop ℤ) : qpow K w ≠ ⊤ := by
  cases w using WithTop.recTopCoe with
  | top => simp [qpow]
  | coe k =>
    rw [qpow_coe, ← ENNReal.rpow_intCast]
    have hq0 : (q K : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (Nat.zero_lt_one.trans (one_lt_q K)).ne'
    exact ENNReal.rpow_ne_top_of_ne_zero hq0 (ENNReal.natCast_ne_top _)

private theorem absR_of_ne_zero {x : K} (hx : x ≠ 0) :
    absR K x = (q K : ℝ) ^ (-ordZ K x) := by
  unfold absR
  rw [ord_of_ne_zero hx, qpow_coe, ← ENNReal.rpow_intCast, ← ENNReal.toReal_rpow,
    ENNReal.toReal_natCast, Real.rpow_intCast]

private theorem continuous_absR : Continuous (absR K) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [ContinuousAt, absR_zero, Metric.tendsto_nhds]
    intro ε hε
    have hq1 : (1 : ℝ) < (q K : ℝ) := by exact_mod_cast one_lt_q K
    have hinv_lt : (q K : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq1
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε hinv_lt
    refine Filter.mem_of_superset
      ((isOpen_fracIdeal K (m : ℤ)).mem_nhds (zero_mem_fracIdeal K (m : ℤ))) ?_
    intro y hy
    change dist (absR K y) 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ absR K y from ENNReal.toReal_nonneg)]
    by_cases hy0 : y = 0
    · simpa [hy0, absR_zero] using hε
    · rw [absR_of_ne_zero K hy0]
      have hle : ((m : ℤ) : WithTop ℤ) ≤ (ordZ K y : WithTop ℤ) := by
        simpa [fracIdeal, ord_of_ne_zero hy0] using hy
      rw [WithTop.coe_le_coe] at hle
      have hpow : (q K : ℝ) ^ (-ordZ K y) ≤ (q K : ℝ) ^ (-(m : ℤ)) :=
        zpow_le_zpow_right₀ hq1.le (neg_le_neg hle)
      have hmEq : (q K : ℝ) ^ (-(m : ℤ)) = ((q K : ℝ)⁻¹) ^ m := by
        rw [zpow_neg, zpow_natCast, inv_pow]
      exact lt_of_le_of_lt (hpow.trans_eq hmEq) hm
  · have hnhds : x +ᵥ fracIdeal K (ordZ K x + 1) ∈ 𝓝 x :=
      ((isOpen_fracIdeal K (ordZ K x + 1)).vadd x).mem_nhds
        ⟨0, zero_mem_fracIdeal K _, by simp⟩
    have hev : absR K =ᶠ[𝓝 x] fun _ => absR K x := by
      refine Filter.mem_of_superset hnhds ?_
      rintro _ ⟨t, ht, rfl⟩
      change absR K (x + t) = absR K x
      have hlt : vL K t < vL K x := by
        by_cases ht0 : t = 0
        · rw [ht0, map_zero]
          exact zero_lt_iff.mpr ((vL K).ne_zero_iff.mpr hx)
        · rw [vL_lt_iff ht0 hx]
          have hle : ((ordZ K x + 1 : ℤ) : WithTop ℤ) ≤ (ordZ K t : WithTop ℤ) := by
            simpa [fracIdeal, ord_of_ne_zero ht0] using ht
          rw [WithTop.coe_le_coe] at hle
          omega
      have hvEq : vL K (x + t) = vL K x := by
        rw [add_comm]
        exact (vL K).map_add_eq_of_lt_right hlt
      have hxt0 : x + t ≠ 0 := by
        intro h0
        have : vL K x = 0 := by simpa [h0] using hvEq.symm
        exact hx ((vL K).zero_iff.mp this)
      have hordEq : ordZ K (x + t) = ordZ K x := (vL_eq_iff hxt0 hx).mp hvEq
      rw [absR_of_ne_zero K hxt0, absR_of_ne_zero K hx, hordEq]
    exact continuousAt_const.congr hev.symm

private theorem continuous_polyAbs {n : ℕ} (G : MvPolynomial (Fin n) K) :
    Continuous (polyAbs K G) :=
  (continuous_absR K).comp (MvPolynomial.continuous_eval G)

private theorem isSchwartzBruhat_indicator_cube {n : ℕ} (a : Fin n → K) (γ : ℤ) :
    IsSchwartzBruhat K ((cube K a γ).indicator (1 : (Fin n → K) → ℂ)) := by
  refine ⟨isLocallyConstant_indicator_clopen (isOpen_cube K a γ) (isClosed_cube K a γ)
    (IsLocallyConstant.const 1), ?_⟩
  exact HasCompactSupport.of_support_subset_isCompact (isCompact_cube K a γ)
    Set.support_indicator_subset

variable [MeasurableSpace K] [BorelSpace K]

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

/-! ## Step 1: Decomposition of `bernDL` over `K / 𝔪_K` -/

private def bernShiftSet {n : ℕ} (G : MvPolynomial (Fin n) K) (a : Fin n → K) (γ : ℤ) (c : K) :
    Set (Fin n → K) :=
  {y | y ∈ bernY K G γ ∧ dot K a y - c ∈ maxIdeal K}

private theorem measurableSet_bernShiftSet {n : ℕ} (G : MvPolynomial (Fin n) K)
    (a : Fin n → K) (γ : ℤ) (c : K) :
    MeasurableSet (bernShiftSet K G a γ c) := by
  have _ : SecondCountableTopology K := secondCountableTopology_localField K
  have hdot : Continuous (fun y : Fin n → K => dot K a y - c) :=
    (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)).sub
      continuous_const
  have hopen : IsOpen {y : Fin n → K | dot K a y - c ∈ maxIdeal K} :=
    (isOpen_maxIdeal K).preimage hdot
  exact (measurableSet_bernY K G γ).inter hopen.measurableSet

omit [MeasurableSpace K] [BorelSpace K] in
private theorem bernShiftSet_eq_of_sub_mem {n : ℕ} (G : MvPolynomial (Fin n) K)
    (a : Fin n → K) (γ : ℤ) {c₁ c₂ : K} (h : c₁ - c₂ ∈ maxIdeal K) :
    bernShiftSet K G a γ c₁ = bernShiftSet K G a γ c₂ := by
  have hsub : c₁ - c₂ ∈ maxIdealSubgroup K := h
  ext y
  simp only [bernShiftSet, Set.mem_ofPred_eq]
  refine and_congr_right fun _ => ⟨fun h₁ => ?_, fun h₂ => ?_⟩
  · have hsum := (maxIdealSubgroup K).add_mem h₁ hsub
    have heq : dot K a y - c₁ + (c₁ - c₂) = dot K a y - c₂ := by abel
    rwa [heq] at hsum
  · have hdiff := (maxIdealSubgroup K).sub_mem h₂ hsub
    have heq : dot K a y - c₂ - (c₁ - c₂) = dot K a y - c₁ := by abel
    rwa [heq] at hdiff

private theorem bernShiftVol_eq_of_sub_mem {n : ℕ} (G : MvPolynomial (Fin n) K)
    (a : Fin n → K) (γ : ℤ) {c₁ c₂ : K} (h : c₁ - c₂ ∈ maxIdeal K) :
    bernShiftVol K G a γ c₁ = bernShiftVol K G a γ c₂ := by
  unfold bernShiftVol
  have hEq :
      {y | y ∈ bernY K G γ ∧ dot K a y - c₁ ∈ maxIdeal K} =
        {y | y ∈ bernY K G γ ∧ dot K a y - c₂ ∈ maxIdeal K} :=
    bernShiftSet_eq_of_sub_mem K G a γ h
  rw [hEq]

private def bernShiftSetQ {n : ℕ} (G : MvPolynomial (Fin n) K) (a : Fin n → K) (γ : ℤ)
    (q' : QMax K) : Set (Fin n → K) :=
  bernShiftSet K G a γ (Quotient.out q')

private def bernShiftVolQ {n : ℕ} (G : MvPolynomial (Fin n) K) (a : Fin n → K) (γ : ℤ)
    (q' : QMax K) : ℝ≥0∞ :=
  bernShiftVol K G a γ (Quotient.out q')

private theorem measurableSet_bernShiftSetQ {n : ℕ} (G : MvPolynomial (Fin n) K)
    (a : Fin n → K) (γ : ℤ) (q' : QMax K) :
    MeasurableSet (bernShiftSetQ K G a γ q') :=
  measurableSet_bernShiftSet K G a γ (Quotient.out q')

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K] in
private theorem out_mk_sub_mem (c : K) :
    Quotient.out (QuotientAddGroup.mk c : QMax K) - c ∈ maxIdeal K := by
  have h : -c + Quotient.out (QuotientAddGroup.mk c : QMax K) ∈ maxIdealSubgroup K := by
    rw [← QuotientAddGroup.eq]
    exact (QuotientAddGroup.out_eq' (QuotientAddGroup.mk c : QMax K)).symm
  change Quotient.out (QuotientAddGroup.mk c : QMax K) - c ∈ maxIdealSubgroup K
  rwa [sub_eq_add_neg, add_comm]

omit [MeasurableSpace K] [BorelSpace K] in
private theorem bernShiftSetQ_mk {n : ℕ} (G : MvPolynomial (Fin n) K) (a : Fin n → K)
    (γ : ℤ) (c : K) :
    bernShiftSetQ K G a γ (QuotientAddGroup.mk c) = bernShiftSet K G a γ c :=
  bernShiftSet_eq_of_sub_mem K G a γ (out_mk_sub_mem K c)

private theorem bernShiftVolQ_mk {n : ℕ} (G : MvPolynomial (Fin n) K) (a : Fin n → K)
    (γ : ℤ) (c : K) :
    bernShiftVolQ K G a γ (QuotientAddGroup.mk c) = bernShiftVol K G a γ c :=
  bernShiftVol_eq_of_sub_mem K G a γ (out_mk_sub_mem K c)

omit [MeasurableSpace K] [BorelSpace K] in
private theorem bernShiftSetQ_pairwise_disjoint {n : ℕ} (G : MvPolynomial (Fin n) K)
    (a : Fin n → K) (γ : ℤ) :
    Pairwise fun q₁ q₂ : QMax K =>
      Disjoint (bernShiftSetQ K G a γ q₁) (bernShiftSetQ K G a γ q₂) := by
  intro q₁ q₂ hne
  refine Set.disjoint_left.2 fun y hy₁ hy₂ => hne ?_
  have h1 : dot K a y - Quotient.out q₁ ∈ maxIdealSubgroup K := hy₁.2
  have h2 : dot K a y - Quotient.out q₂ ∈ maxIdealSubgroup K := hy₂.2
  have hdiff : -(Quotient.out q₁) + Quotient.out q₂ ∈ maxIdealSubgroup K := by
    have h := (maxIdealSubgroup K).sub_mem h1 h2
    have heq : (dot K a y - Quotient.out q₁) - (dot K a y - Quotient.out q₂) =
        -(Quotient.out q₁) + Quotient.out q₂ := by abel
    rwa [heq] at h
  have hmk : (QuotientAddGroup.mk (Quotient.out q₁) : QMax K) =
      QuotientAddGroup.mk (Quotient.out q₂) := QuotientAddGroup.eq.mpr hdiff
  simpa only [QuotientAddGroup.out_eq'] using hmk

omit [MeasurableSpace K] [BorelSpace K] in
private theorem iUnion_bernShiftSetQ {n : ℕ} (G : MvPolynomial (Fin n) K)
    (a : Fin n → K) (γ : ℤ) :
    (⋃ q' : QMax K, bernShiftSetQ K G a γ q') = bernY K G γ := by
  ext y
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨q', hq'⟩
    exact hq'.1
  · intro hy
    refine ⟨QuotientAddGroup.mk (dot K a y), ?_⟩
    rw [bernShiftSetQ_mk]
    refine ⟨hy, ?_⟩
    rw [sub_self]
    exact (maxIdealSubgroup K).zero_mem

private theorem tsum_bernShiftVolQ_eq_bernVol {n : ℕ} (G : MvPolynomial (Fin n) K)
    (a : Fin n → K) (γ : ℤ) :
    (∑' q' : QMax K, bernShiftVolQ K G a γ q') = bernVol K G γ := by
  have _ : Countable (QMax K) := countable_qMax K
  change (∑' q' : QMax K,
      ∫⁻ y in bernShiftSetQ K G a γ q',
        qpow K (ord K (MvPolynomial.eval y G)) ∂(haarPi K n)) = _
  rw [← lintegral_iUnion (measurableSet_bernShiftSetQ K G a γ)
    (bernShiftSetQ_pairwise_disjoint K G a γ), iUnion_bernShiftSetQ]
  rfl

private theorem summable_bernShiftVolQ_mul_psi {ψ : AddChar K ℂ} (hψ : ψ ∈ Psi K)
    {n : ℕ} (G : MvPolynomial (Fin n) K) (a : Fin n → K) (γ : ℤ)
    (hVol : bernVol K G γ < ⊤) :
    Summable fun q' : QMax K => ((bernShiftVolQ K G a γ q').toReal : ℂ) * psiQMax K hψ q' := by
  have hsum_real : Summable fun q' : QMax K => (bernShiftVolQ K G a γ q').toReal := by
    refine ENNReal.summable_toReal ?_
    rw [tsum_bernShiftVolQ_eq_bernVol]
    exact hVol.ne
  refine Summable.of_norm ?_
  have hnorm (q' : QMax K) :
      ‖((bernShiftVolQ K G a γ q').toReal : ℂ) * psiQMax K hψ q'‖ =
        (bernShiftVolQ K G a γ q').toReal := by
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      norm_psiQMax_eq_one K hψ, mul_one]
  simpa only [hnorm] using hsum_real

omit [MeasurableSpace K] [BorelSpace K] in
private theorem enorm_bernIntegrand {ψ : AddChar K ℂ} (hψ : ψ ∈ Psi K)
    {n : ℕ} (G : MvPolynomial (Fin n) K) (a : Fin n → K) (y : Fin n → K) :
    ‖(polyAbs K G y : ℂ) * ψ (dot K a y)‖ₑ = qpow K (ord K (MvPolynomial.eval y G)) := by
  rw [enorm_eq_nnnorm, nnnorm_mul, Complex.nnnorm_real]
  have hnn : 0 ≤ polyAbs K G y := ENNReal.toReal_nonneg
  rw [Real.nnnorm_of_nonneg hnn]
  have hψ1 : ‖ψ (dot K a y)‖₊ = 1 := by
    ext
    exact norm_psi_eq_one K hψ (dot K a y)
  rw [hψ1, mul_one, ← ENNReal.ofReal_eq_coe_nnreal hnn]
  unfold polyAbs absR
  exact ENNReal.ofReal_toReal (qpow_ne_top K _)

private theorem integrableOn_bernIntegrand {ψ : AddChar K ℂ} (hψ : ψ ∈ Psi K)
    {n : ℕ} (G : MvPolynomial (Fin n) K) (a : Fin n → K) (γ : ℤ)
    (hVol : bernVol K G γ < ⊤) :
    IntegrableOn (fun y => (polyAbs K G y : ℂ) * ψ (dot K a y))
      (bernY K G γ) (haarPi K n) := by
  have _ : SecondCountableTopology K := secondCountableTopology_localField K
  have hcont : Continuous (fun y : Fin n → K => (polyAbs K G y : ℂ) * ψ (dot K a y)) := by
    have hdot : Continuous (fun y : Fin n → K => dot K a y) :=
      continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
    exact (Complex.continuous_ofReal.comp (continuous_polyAbs K G)).mul
      ((isLocallyConstant_of_psi K hψ).continuous.comp hdot)
  refine ⟨hcont.measurable.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  simp_rw [enorm_bernIntegrand K hψ G a]
  exact hVol

private theorem setIntegral_bernShiftSetQ {ψ : AddChar K ℂ} (hψ : ψ ∈ Psi K)
    {n : ℕ} (G : MvPolynomial (Fin n) K) (a : Fin n → K) (γ : ℤ) (q' : QMax K) :
    (∫ y in bernShiftSetQ K G a γ q',
        (polyAbs K G y : ℂ) * ψ (dot K a y) ∂(haarPi K n)) =
      ((bernShiftVolQ K G a γ q').toReal : ℂ) * psiQMax K hψ q' := by
  have _ : SecondCountableTopology K := secondCountableTopology_localField K
  have hcongr : Set.EqOn (fun y => (polyAbs K G y : ℂ) * ψ (dot K a y))
      (fun y => (polyAbs K G y : ℂ) * psiQMax K hψ q') (bernShiftSetQ K G a γ q') := by
    intro y hy
    dsimp only
    congr 1
    have hψeq : ψ (dot K a y) = ψ (Quotient.out q') := psi_eq_of_sub_mem K hψ hy.2
    rw [hψeq, ← psiQMax_mk K hψ (Quotient.out q'), QuotientAddGroup.out_eq']
  have hqmeas : Measurable (fun y : Fin n → K => qpow K (ord K (MvPolynomial.eval y G))) := by
    have hEq : (fun y : Fin n → K => qpow K (ord K (MvPolynomial.eval y G))) =
        fun y => ENNReal.ofReal (polyAbs K G y) := by
      ext y
      unfold polyAbs absR
      exact (ENNReal.ofReal_toReal (qpow_ne_top K _)).symm
    rw [hEq]
    exact (ENNReal.continuous_ofReal.comp (continuous_polyAbs K G)).measurable
  rw [setIntegral_congr_fun (measurableSet_bernShiftSetQ K G a γ q') hcongr,
    integral_mul_const, integral_complex_ofReal]
  congr 2
  unfold polyAbs absR bernShiftVolQ bernShiftVol
  exact integral_toReal hqmeas.aemeasurable
    (Filter.Eventually.of_forall fun y => (qpow_ne_top K _).lt_top)

/-- **Step 1:** If `bernVol K G γ < ∞`, then
`(𝐃_{a,γ})_K(ψ) = ∑_{q' ∈ K / 𝔪_K} bernShiftVolQ(q') · ψ(q')`. -/
private theorem bernDL_eq_tsum_bernShiftVolQ {ψ : AddChar K ℂ} (hψ : ψ ∈ Psi K)
    {n : ℕ} (G : MvPolynomial (Fin n) K) (a : Fin n → K) (γ : ℤ)
    (hVol : bernVol K G γ < ⊤) :
    bernDL K ψ G a γ =
      ∑' q' : QMax K, ((bernShiftVolQ K G a γ q').toReal : ℂ) * psiQMax K hψ q' := by
  have _ : Countable (QMax K) := countable_qMax K
  unfold bernDL
  have hint : IntegrableOn (fun y => (polyAbs K G y : ℂ) * ψ (dot K a y))
      (⋃ q' : QMax K, bernShiftSetQ K G a γ q') (haarPi K n) := by
    rw [iUnion_bernShiftSetQ]
    exact integrableOn_bernIntegrand K hψ G a γ hVol
  rw [← iUnion_bernShiftSetQ K G a γ,
    integral_iUnion (measurableSet_bernShiftSetQ K G a γ)
      (bernShiftSetQ_pairwise_disjoint K G a γ) hint]
  exact tsum_congr fun q' => setIntegral_bernShiftSetQ K hψ G a γ q'

/-! ## Steps 2–4: Equation (5.3), `g`, local constancy, and cubes -/

/-- **Step 2 (equation (5.3)):** Under `Thm57Hyp`, for `a ∈ V`, `a' ∈ cube K a (ρ a)` and
`γ' ≥ ρ a`, `(𝐃_{a',γ'})_K(ψ) = (𝐃_{a,ρ(a)})_K(ψ)`. -/
private theorem bernDL_eq_of_thm57Hyp {n : ℕ} {G P : MvPolynomial (Fin n) K}
    {V : Set (Fin n → K)} {ρ : (Fin n → K) → ℤ}
    (hHyp : Thm57Hyp K G P V ρ) {ψ : AddChar K ℂ} (hψ : ψ ∈ Psi K)
    {a a' : Fin n → K} (ha : a ∈ V) (ha' : a' ∈ cube K a (ρ a))
    {γ' : ℤ} (hγ' : ρ a ≤ γ') :
    bernDL K ψ G a' γ' = bernDL K ψ G a (ρ a) := by
  have h0 := hHyp.2.2.2 a ha a' ha' γ' hγ' 0 0 (integersSubgroup K).zero_mem
  have hVol' : bernVol K G γ' < ⊤ := h0.2.2.2.2.2.1
  have hVol : bernVol K G (ρ a) < ⊤ := h0.2.2.2.2.2.2
  let Φ : QMax K → ℝ := fun q' =>
    (bernShiftVolQ K G a' γ' q').toReal - (bernShiftVolQ K G a (ρ a) q').toReal
  have hΦ_inv : ∀ c t : K, t ∈ integers K →
      Φ (QuotientAddGroup.mk (c + t)) = Φ (QuotientAddGroup.mk c) := by
    intro c t ht
    obtain ⟨h1, h2, h3, h4, heq, _, _⟩ := hHyp.2.2.2 a ha a' ha' γ' hγ' c t ht
    have hreal := congrArg ENNReal.toReal heq
    rw [ENNReal.toReal_add h1.ne h4.ne, ENNReal.toReal_add h2.ne h3.ne] at hreal
    dsimp only [Φ]
    rw [bernShiftVolQ_mk, bernShiftVolQ_mk, bernShiftVolQ_mk, bernShiftVolQ_mk]
    linarith
  have hsum' := summable_bernShiftVolQ_mul_psi K hψ G a' γ' hVol'
  have hsum := summable_bernShiftVolQ_mul_psi K hψ G a (ρ a) hVol
  have hdiff_eq (q' : QMax K) :
      ((bernShiftVolQ K G a' γ' q').toReal : ℂ) * psiQMax K hψ q' -
        ((bernShiftVolQ K G a (ρ a) q').toReal : ℂ) * psiQMax K hψ q' =
        (Φ q' : ℂ) * psiQMax K hψ q' := by
    simp only [Φ, Complex.ofReal_sub, sub_mul]
  have hsumΦ : Summable fun q' : QMax K => (Φ q' : ℂ) * psiQMax K hψ q' :=
    (hsum'.sub hsum).congr hdiff_eq
  have hsub : bernDL K ψ G a' γ' - bernDL K ψ G a (ρ a) = 0 := by
    rw [bernDL_eq_tsum_bernShiftVolQ K hψ G a' γ' hVol',
      bernDL_eq_tsum_bernShiftVolQ K hψ G a (ρ a) hVol,
      ← hsum'.tsum_sub hsum, tsum_congr hdiff_eq]
    exact tsum_inv_mul_psiQMax_eq_zero K hψ Φ hΦ_inv hsumΦ
  exact sub_eq_zero.mp hsub

/-- **Step 3a:** With `g(a) := (𝐃_{a,ρ(a)})_K(ψ)`, `g` is constant on `cube K a (ρ a)` for every
`a ∈ V`. -/
private theorem bernG_eq_of_mem_cube {n : ℕ} {G P : MvPolynomial (Fin n) K}
    {V : Set (Fin n → K)} {ρ : (Fin n → K) → ℤ}
    (hHyp : Thm57Hyp K G P V ρ) {ψ : AddChar K ℂ} (hψ : ψ ∈ Psi K)
    {a a'' : Fin n → K} (ha : a ∈ V) (ha'' : a'' ∈ cube K a (ρ a)) :
    bernDL K ψ G a'' (ρ a'') = bernDL K ψ G a (ρ a) := by
  have ha''V : a'' ∈ V := hHyp.2.2.1 a ha ha''
  let γ : ℤ := max (ρ a) (ρ a'')
  have h1 : bernDL K ψ G a'' γ = bernDL K ψ G a (ρ a) :=
    bernDL_eq_of_thm57Hyp K hHyp hψ ha ha'' (le_max_left _ _)
  have h2 : bernDL K ψ G a'' γ = bernDL K ψ G a'' (ρ a'') :=
    bernDL_eq_of_thm57Hyp K hHyp hψ ha''V (mem_cube_self K a'' (ρ a'')) (le_max_right _ _)
  exact h2.symm.trans h1

/-- **Step 3b:** `g(a) := (𝐃_{a,ρ(a)})_K(ψ)` is locally constant on `W = {x | P(x) ≠ 0}`. -/
private theorem isLocallyConstant_bernG {n : ℕ} {G P : MvPolynomial (Fin n) K}
    {V : Set (Fin n → K)} {ρ : (Fin n → K) → ℤ}
    (hHyp : Thm57Hyp K G P V ρ) {ψ : AddChar K ℂ} (hψ : ψ ∈ Psi K) :
    IsLocallyConstant
      (fun x : {x : Fin n → K // MvPolynomial.eval x P ≠ 0} => bernDL K ψ G x.1 (ρ x.1)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hxV : x.1 ∈ V := hHyp.2.1 x.2
  have hopen : IsOpen (Subtype.val ⁻¹' cube K x.1 (ρ x.1) :
      Set {y : Fin n → K // MvPolynomial.eval y P ≠ 0}) :=
    (isOpen_cube K x.1 (ρ x.1)).preimage continuous_subtype_val
  have hmem : x ∈ (Subtype.val ⁻¹' cube K x.1 (ρ x.1) :
      Set {y : Fin n → K // MvPolynomial.eval y P ≠ 0}) :=
    mem_cube_self K x.1 (ρ x.1)
  refine Filter.mem_of_superset (hopen.mem_nhds hmem) fun y hy => ?_
  exact bernG_eq_of_mem_cube K hHyp hψ hxV hy

/-- **Step 4:** For `a ∈ V`, `b ∈ cube K a (ρ a)` and `γ ≥ ρ a`,
`𝓕(abs(G)_K)(1_{cube K b γ}) = ∫_{cube K b γ} g dμ_K`. -/
private theorem fourierAbs_indicator_cube_eq_setIntegral {n : ℕ} {G P : MvPolynomial (Fin n) K}
    {V : Set (Fin n → K)} {ρ : (Fin n → K) → ℤ}
    (hG : G ≠ 0) (hHyp : Thm57Hyp K G P V ρ) {ψ : AddChar K ℂ} (hψ : ψ ∈ Psi K)
    {a b : Fin n → K} (ha : a ∈ V) (hb : b ∈ cube K a (ρ a)) {γ : ℤ} (hγ : ρ a ≤ γ) :
    fourierAbs K ψ G ((cube K b γ).indicator 1) =
      ∫ x in cube K b γ, bernDL K ψ G x (ρ x) ∂(haarPi K n) := by
  have h_eq52 : fourierAbs K ψ G ((cube K b γ).indicator 1) =
      qpowC K n γ * bernDL K ψ G b γ :=
    eq52 K ψ hψ G hG b γ
  have h_dl : bernDL K ψ G b γ = bernDL K ψ G a (ρ a) :=
    bernDL_eq_of_thm57Hyp K hHyp hψ ha hb hγ
  have h_const : Set.EqOn (fun x => bernDL K ψ G x (ρ x)) (fun _ => bernDL K ψ G a (ρ a))
      (cube K b γ) := by
    intro x hx
    exact bernG_eq_of_mem_cube K hHyp hψ ha (cube_subset_of_mem_of_le K hb hγ hx)
  have _ : SecondCountableTopology K := secondCountableTopology_localField K
  rw [h_eq52, h_dl, setIntegral_congr_fun (isOpen_cube K b γ).measurableSet h_const,
    setIntegral_const, Measure.real_def, (cubeFacts K b γ).2, Complex.real_smul,
    toReal_q_zpow K (-((n : ℤ) * γ))]
  rfl

/-! ## Step 5: Linearity on Schwartz–Bruhat functions and decomposition in `W` -/

private theorem fourierAbs_sum_indicator_cubes {ψ : AddChar K ℂ} (hψ : ψ ∈ Psi K)
    {n : ℕ} (G : MvPolynomial (Fin n) K) (γ : ℤ) (T : Finset (Fin n → K))
    (c : (Fin n → K) → ℂ) :
    fourierAbs K ψ G (fun x => ∑ b ∈ T, c b * (cube K b γ).indicator 1 x) =
      ∑ b ∈ T, c b * fourierAbs K ψ G ((cube K b γ).indicator 1) := by
  have _ : SecondCountableTopology K := secondCountableTopology_localField K
  have _ : IsFiniteMeasureOnCompacts (haarPi K n) := isFiniteMeasureOnCompacts_haarPi K n
  have hψ_cont : Continuous ψ := (isLocallyConstant_of_psi K hψ).continuous
  have hfourier : ∀ y : Fin n → K,
      fourier K ψ (fun x => ∑ b ∈ T, c b * (cube K b γ).indicator 1 x) y =
        ∑ b ∈ T, c b * fourier K ψ ((cube K b γ).indicator 1) y := by
    intro y
    unfold fourier
    have hdot_cont : Continuous (fun x : Fin n → K => dot K x y) :=
      continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
    have hterm_int : ∀ b ∈ T,
        Integrable
          (fun x : Fin n → K =>
            c b * ((cube K b γ).indicator (1 : (Fin n → K) → ℂ) x * ψ (dot K x y)))
          (haarPi K n) := by
      intro b _
      have hind_lc : IsLocallyConstant ((cube K b γ).indicator (1 : (Fin n → K) → ℂ)) :=
        (isSchwartzBruhat_indicator_cube K b γ).1
      have hcont : Continuous
          (fun x : Fin n → K =>
            c b * ((cube K b γ).indicator (1 : (Fin n → K) → ℂ) x * ψ (dot K x y))) :=
        continuous_const.mul (hind_lc.continuous.mul (hψ_cont.comp hdot_cont))
      have hsupp : HasCompactSupport
          (fun x : Fin n → K =>
            c b * ((cube K b γ).indicator (1 : (Fin n → K) → ℂ) x * ψ (dot K x y))) := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_cube K b γ) ?_
        intro x hx
        by_contra hnot
        exact hx (by simp [Set.indicator_of_notMem hnot])
      exact hcont.integrable_of_hasCompactSupport hsupp
    have hfun :
        (fun x : Fin n → K =>
            (∑ b ∈ T, c b * (cube K b γ).indicator (1 : (Fin n → K) → ℂ) x) * ψ (dot K x y)) =
          (fun x : Fin n → K =>
            ∑ b ∈ T, c b * ((cube K b γ).indicator (1 : (Fin n → K) → ℂ) x * ψ (dot K x y))) := by
      ext x
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [hfun, integral_finsetSum T hterm_int]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_const_mul]
  unfold fourierAbs
  have hterm_abs : ∀ b ∈ T,
      Integrable
        (fun y : Fin n → K =>
          c b * (fourier K ψ ((cube K b γ).indicator 1) y * (polyAbs K G y : ℂ)))
        (haarPi K n) := by
    intro b _
    have hsb : IsSchwartzBruhat K (fourier K ψ ((cube K b γ).indicator 1)) :=
      fourierMem K ψ hψ _ (isSchwartzBruhat_indicator_cube K b γ)
    exact ((absLocallyBounded K G).2 _ hsb).const_mul (c b)
  have hfun_abs :
      (fun y : Fin n → K =>
          fourier K ψ (fun x => ∑ b ∈ T, c b * (cube K b γ).indicator 1 x) y *
            (polyAbs K G y : ℂ)) =
        (fun y : Fin n → K =>
          ∑ b ∈ T,
            c b * (fourier K ψ ((cube K b γ).indicator 1) y * (polyAbs K G y : ℂ))) := by
    ext y
    rw [hfourier y, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [hfun_abs, integral_finsetSum T hterm_abs]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_const_mul]

private theorem isClosed_support_of_isLocallyConstant {α : Type*} [TopologicalSpace α]
    {φ : α → ℂ} (hφ : IsLocallyConstant φ) : IsClosed (Function.support φ) := by
  have hopen : IsOpen (φ ⁻¹' {0}) := hφ.isOpen_fiber 0
  have hEq : Function.support φ = (φ ⁻¹' {0})ᶜ := by
    ext x
    simp [Function.mem_support]
  rw [hEq]
  exact hopen.isClosed_compl

omit [MeasurableSpace K] [BorelSpace K] in
private theorem schwartz_decomp_in_open {n : ℕ} {V W : Set (Fin n → K)}
    (hWV : W ⊆ V) (ρ : (Fin n → K) → ℤ)
    {φ : (Fin n → K) → ℂ} (hφ : IsSchwartzBruhat K φ) (hsupp : Function.support φ ⊆ W) :
    ∃ (γ₀ : ℤ) (T : Finset (Fin n → K)),
      (φ = fun x => ∑ b ∈ T, φ b * (cube K b γ₀).indicator 1 x) ∧
      ∀ b ∈ T, cube K b γ₀ ⊆ W ∧ ∃ a ∈ V, b ∈ cube K a (ρ a) ∧ ρ a ≤ γ₀ := by
  classical
  have hsupp_closed : IsClosed (Function.support φ) :=
    isClosed_support_of_isLocallyConstant hφ.1
  have htsupp : tsupport φ = Function.support φ := by
    unfold tsupport
    exact hsupp_closed.closure_eq
  have hsupp_compact : IsCompact (Function.support φ) := by
    rw [← htsupp]
    exact hφ.2
  have hlocal : ∀ a : Fin n → K, ∃ γ : ℤ, ∀ x ∈ cube K a γ, φ x = φ a := by
    intro a
    have hnhds : {x | φ x = φ a} ∈ 𝓝 a :=
      (IsLocallyConstant.iff_eventually_eq (f := φ)).mp hφ.1 a
    obtain ⟨γ, hγ⟩ := exists_cube_subset_nhds K hnhds
    exact ⟨γ, fun x hx => hγ hx⟩
  choose γ_φ hγ_φ using hlocal
  let γ₁ : (Fin n → K) → ℤ := fun a => max (ρ a) (γ_φ a)
  have hcover1 : Function.support φ ⊆ ⋃ a ∈ Function.support φ, cube K a (γ₁ a) := fun a ha =>
    Set.mem_biUnion ha (mem_cube_self K a (γ₁ a))
  obtain ⟨S₁, hS₁_sub, hS₁_fin, hS₁_cov⟩ :=
    hsupp_compact.elim_finite_subcover_image (fun a _ => isOpen_cube K a (γ₁ a)) hcover1
  let γ₀ : ℤ := ∑ a ∈ hS₁_fin.toFinset, max (γ₁ a) 0
  have hγ₀_ge : ∀ a ∈ S₁, γ₁ a ≤ γ₀ := fun a ha => by
    have h1 : max (γ₁ a) 0 ≤ γ₀ :=
      Finset.single_le_sum (fun j _ => le_max_right (γ₁ j) 0) (hS₁_fin.mem_toFinset.mpr ha)
    exact le_trans (le_max_left _ _) h1
  have hcover2 : Function.support φ ⊆ ⋃ b ∈ Function.support φ, cube K b γ₀ := fun b hb =>
    Set.mem_biUnion hb (mem_cube_self K b γ₀)
  obtain ⟨S₂, hS₂_sub, hS₂_fin, hS₂_cov⟩ :=
    hsupp_compact.elim_finite_subcover_image (fun b _ => isOpen_cube K b γ₀) hcover2
  obtain ⟨T, hT_sub, hT_cov, hT_disj⟩ := exists_disjoint_cubes_same_union K γ₀ hS₂_fin.toFinset
  have hb_props : ∀ b ∈ T,
      (∀ x ∈ cube K b γ₀, φ x = φ b) ∧
      cube K b γ₀ ⊆ W ∧
      ∃ a ∈ V, b ∈ cube K a (ρ a) ∧ ρ a ≤ γ₀ := by
    intro b hbT
    have hb_supp : b ∈ Function.support φ := hS₂_sub (hS₂_fin.mem_toFinset.mp (hT_sub hbT))
    obtain ⟨a, haS₁, hba⟩ := Set.mem_iUnion₂.mp (hS₁_cov hb_supp)
    have ha_supp : a ∈ Function.support φ := hS₁_sub haS₁
    have hle_γ₀ : γ₁ a ≤ γ₀ := hγ₀_ge a haS₁
    have hρ_le : ρ a ≤ γ₁ a := le_max_left _ _
    have hγφ_le : γ_φ a ≤ γ₁ a := le_max_right _ _
    have hcube_sub : cube K b γ₀ ⊆ cube K a (γ₁ a) :=
      cube_subset_of_mem_of_le K hba hle_γ₀
    have hconst : ∀ x ∈ cube K b γ₀, φ x = φ b := by
      intro x hx
      have hx_φ : x ∈ cube K a (γ_φ a) :=
        cube_subset_of_mem_of_le K (mem_cube_self K a (γ_φ a)) hγφ_le (hcube_sub hx)
      have hb_φ : b ∈ cube K a (γ_φ a) :=
        cube_subset_of_mem_of_le K (mem_cube_self K a (γ_φ a)) hγφ_le hba
      rw [hγ_φ a x hx_φ, hγ_φ a b hb_φ]
    have hsubW : cube K b γ₀ ⊆ W := by
      intro x hx
      apply hsupp
      rw [Function.mem_support, hconst x hx]
      exact hb_supp
    have hba_ρ : b ∈ cube K a (ρ a) :=
      cube_subset_of_mem_of_le K (mem_cube_self K a (ρ a)) hρ_le hba
    exact ⟨hconst, hsubW, a, hWV (hsupp ha_supp), hba_ρ, le_trans hρ_le hle_γ₀⟩
  refine ⟨γ₀, T, ?_, fun b hb => ⟨(hb_props b hb).2.1, (hb_props b hb).2.2⟩⟩
  ext x
  by_cases hx : ∃ b ∈ T, x ∈ cube K b γ₀
  · obtain ⟨b, hbT, hxb⟩ := hx
    rw [Finset.sum_eq_single b]
    · rw [Set.indicator_of_mem hxb, Pi.one_apply, mul_one, (hb_props b hbT).1 x hxb]
    · intro b' hb'T hb'b
      have hxb' : x ∉ cube K b' γ₀ :=
        Set.disjoint_left.mp (hT_disj b hbT b' hb'T hb'b.symm) hxb
      rw [Set.indicator_of_notMem hxb', mul_zero]
    · intro hb'
      exact absurd hbT hb'
  · push Not at hx
    have hx_not_supp : x ∉ Function.support φ := by
      intro hxs
      have hmem : x ∈ ⋃ b ∈ hS₂_fin.toFinset, cube K b γ₀ := by
        simpa [hS₂_fin.mem_toFinset] using hS₂_cov hxs
      rw [← hT_cov] at hmem
      obtain ⟨b, hbT, hxb⟩ := Set.mem_iUnion₂.mp hmem
      exact hx b hbT hxb
    rw [Function.notMem_support.mp hx_not_supp]
    symm
    refine Finset.sum_eq_zero fun b hbT => ?_
    rw [Set.indicator_of_notMem (hx b hbT), mul_zero]

end Local

/-- **The computation in the proof of Theorem 5.7.** -/
theorem thm57Comp : Thm57Comp := by
  intro K _ _ _ _ _ _ n G P V ρ hG hHyp ψ hψ
  have _ : SecondCountableTopology K := secondCountableTopology_localField K
  let W : Set (Fin n → K) := {x | MvPolynomial.eval x P ≠ 0}
  let g : (Fin n → K) → ℂ := fun a => bernDL K ψ G a (ρ a)
  refine ⟨g, isLocallyConstant_bernG K hHyp hψ, ?_⟩
  intro φ hφ hsupp
  obtain ⟨γ₀, T, hφ_eq, hT_props⟩ := schwartz_decomp_in_open K hHyp.2.1 ρ hφ hsupp
  have hLHS : fourierAbs K ψ G φ =
      ∑ b ∈ T, φ b * ∫ x in cube K b γ₀, g x ∂(haarPi K n) := by
    conv_lhs => rw [hφ_eq]
    rw [fourierAbs_sum_indicator_cubes K hψ G γ₀ T φ]
    refine Finset.sum_congr rfl fun b hb => ?_
    obtain ⟨_, a, haV, hba, hρ_le⟩ := hT_props b hb
    rw [fourierAbs_indicator_cube_eq_setIntegral K hG hHyp hψ haV hba hρ_le]
  have hRHS : (∫ x in W, g x * φ x ∂(haarPi K n)) =
      ∑ b ∈ T, φ b * ∫ x in cube K b γ₀, g x ∂(haarPi K n) := by
    have hfun : (fun x : Fin n → K => g x * φ x) =
        fun x => ∑ b ∈ T, (cube K b γ₀).indicator (fun _ => φ b * g b) x := by
      ext x
      conv_lhs => rw [hφ_eq]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      by_cases hxb : x ∈ cube K b γ₀
      · rw [Set.indicator_of_mem hxb, Set.indicator_of_mem hxb, Pi.one_apply, mul_one]
        obtain ⟨_, a, haV, hba, hρ_le⟩ := hT_props b hb
        have hgx : g x = g a :=
          bernG_eq_of_mem_cube K hHyp hψ haV (cube_subset_of_mem_of_le K hba hρ_le hxb)
        have hgb : g b = g a := bernG_eq_of_mem_cube K hHyp hψ haV hba
        rw [hgx, hgb, mul_comm]
      · rw [Set.indicator_of_notMem hxb, Set.indicator_of_notMem hxb, mul_zero, mul_zero]
    have hint : ∀ b ∈ T,
        Integrable ((cube K b γ₀).indicator (fun _ => φ b * g b))
          ((haarPi K n).restrict W) := by
      intro b _
      rw [integrable_indicator_iff (isOpen_cube K b γ₀).measurableSet]
      refine integrableOn_const ?_
      refine ne_of_lt (lt_of_le_of_lt (Measure.restrict_apply_le _ _) ?_)
      rw [(cubeFacts K b γ₀).2, ← ENNReal.rpow_intCast]
      have hq0 : (q K : ℝ≥0∞) ≠ 0 := by
        exact_mod_cast (Nat.zero_lt_one.trans (one_lt_q K)).ne'
      exact (ENNReal.rpow_ne_top_of_ne_zero hq0 (ENNReal.natCast_ne_top _)).lt_top
    rw [hfun, integral_finsetSum T hint]
    refine Finset.sum_congr rfl fun b hb => ?_
    obtain ⟨hsubW, a, haV, hba, hρ_le⟩ := hT_props b hb
    rw [integral_indicator (isOpen_cube K b γ₀).measurableSet,
      Measure.restrict_restrict (isOpen_cube K b γ₀).measurableSet,
      Set.inter_eq_left.mpr hsubW, integral_const_mul]
    congr 1
    have hconst : Set.EqOn (fun _ => g b) g (cube K b γ₀) := by
      intro x hx
      have hgx : g x = g a :=
        bernG_eq_of_mem_cube K hHyp hψ haV (cube_subset_of_mem_of_le K hba hρ_le hx)
      have hgb : g b = g a := bernG_eq_of_mem_cube K hHyp hψ haV hba
      rw [hgx, hgb]
    exact setIntegral_congr_fun (isOpen_cube K b γ₀).measurableSet hconst
  rw [hLHS, hRHS]

end SpecializingHK.PaperII.Section5
