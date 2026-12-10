import SpecializingHK.PaperII.Section5.Interfaces
import SpecializingHK.PaperI.Section4.Borel

/-!
# Paper II, §5.1: the computation in the proof of Theorem 5.4

This module proves `thm54Comp : Thm54Comp`: for quantifier-free codes `𝐄_1, …, 𝐄_r` and a pointed
local field `(L, b, c)` satisfying properties `(P1)`–`(P3)` from the proof of Theorem 5.4:

1. Each `(𝐄_i)_L(ψ)` is well defined (`ExpCode.WellDefinedL`): `vol_L(A_i, ω_i) < ∞`, the formula
   for `ξ_i` defines a function on `A_i(L)`, each fibre `(A_i)_t(L)` is measurable (as the
   countable union of the measurable pieces `shiftFibreL c'` over `c' ∈ L / 𝔪_L`), and the
   integrand `q_L^{-ω_i(x, t)} ψ(ξ_i(x, t))` is measurable on each fibre.
2. For every `ψ ∈ Ψ_L`, `∑_i n_i (𝐄_i)_L(ψ) = 0`: decomposing each fibre over `L / 𝔪_L` gives
   `(𝐄_i)_L(ψ) = ∑_{c' ∈ L / 𝔪_L} ψ(c') φ_i(c')` with `φ_i = shiftVolL` absolutely summable; by
   `(P3)`, `Φ = ∑_i n_i φ_i` is `𝒪_L`-invariant, so grouping by cosets of `𝒪_L / 𝔪_L` reduces the
   sum to `∑_{c'' ∈ L / 𝒪_L} Φ(c'') ψ(c'') ∑_{t ∈ 𝒪_L / 𝔪_L} ψ(t) = 0`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ValuativeRel
open scoped ENNReal Pointwise

namespace SpecializingHK.PaperII.Section5

open SpecializingHK.PaperI
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4

/-! ## Additive quotients `L / 𝔪_L`, `L / 𝒪_L`, `𝒪_L / 𝔪_L` and characters `ψ ∈ Ψ_L` -/

section LocalQuotients

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The maximal ideal `𝔪_K` as an additive subgroup of `K`. -/
def maxIdealAddSubgroup : AddSubgroup K where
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

/-- The valuation ring `𝒪_K` as an additive subgroup of `K`. -/
def integersAddSubgroup : AddSubgroup K where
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
theorem maxIdeal_le_integers : maxIdealAddSubgroup K ≤ integersAddSubgroup K := by
  intro x hx
  change vL K x < 1 at hx
  exact le_of_lt hx

/-- The additive quotient `K / 𝔪_K`. -/
abbrev QMax : Type := K ⧸ maxIdealAddSubgroup K

/-- The additive quotient `K / 𝒪_K`. -/
abbrev QInt : Type := K ⧸ integersAddSubgroup K

/-- The additive quotient `𝒪_K / 𝔪_K`. -/
abbrev ResAdd : Type := 𝒪[K] ⧸ (IsLocalRing.maximalIdeal 𝒪[K]).toAddSubgroup

private theorem mem_maxIdeal_iff_mem_maximalIdeal (x : 𝒪[K]) :
    (x : K) ∈ maxIdeal K ↔ x ∈ IsLocalRing.maximalIdeal 𝒪[K] := by
  change vL K (x : K) < 1 ↔ _
  rw [← Valuation.mem_maximalIdeal_iff]
  rfl

/-- `𝒪_K / 𝔪_K` is finite (it injects into the finite residue field `𝓀[K]`). -/
private theorem finite_resAdd : Finite (ResAdd K) := by
  let f : ResAdd K →+ 𝓀[K] :=
    QuotientAddGroup.lift (IsLocalRing.maximalIdeal 𝒪[K]).toAddSubgroup
      (IsLocalRing.residue 𝒪[K]).toAddMonoidHom fun x hx =>
        (IsLocalRing.residue_eq_zero_iff x).mpr hx
  refine Finite.of_injective f ?_
  intro q₁ q₂ h
  refine QuotientAddGroup.induction_on q₁ (fun x₁ => QuotientAddGroup.induction_on q₂ fun x₂ h => ?_) h
  change IsLocalRing.residue 𝒪[K] x₁ = IsLocalRing.residue 𝒪[K] x₂ at h
  rw [QuotientAddGroup.eq]
  change -x₁ + x₂ ∈ IsLocalRing.maximalIdeal 𝒪[K]
  rw [← IsLocalRing.residue_eq_zero_iff, map_add, map_neg, h, neg_add_cancel]

/-- The inclusion `𝒪_K / 𝔪_K →+ K / 𝔪_K`. -/
private def resAddToQMax : ResAdd K →+ QMax K :=
  QuotientAddGroup.lift (IsLocalRing.maximalIdeal 𝒪[K]).toAddSubgroup
    ((QuotientAddGroup.mk' (maxIdealAddSubgroup K)).comp 𝒪[K].toAddSubgroup.subtype)
    fun x hx => by
      change (QuotientAddGroup.mk (x : K) : QMax K) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      exact (mem_maxIdeal_iff_mem_maximalIdeal K x).mpr hx

private theorem resAddToQMax_mk (x : 𝒪[K]) :
    resAddToQMax K (QuotientAddGroup.mk x) = QuotientAddGroup.mk (x : K) :=
  rfl

private theorem resAddToQMax_injective : Function.Injective (resAddToQMax K) := by
  intro q₁ q₂ h
  refine QuotientAddGroup.induction_on q₁ (fun x₁ => QuotientAddGroup.induction_on q₂ fun x₂ h => ?_) h
  rw [resAddToQMax_mk, resAddToQMax_mk, QuotientAddGroup.eq] at h
  rw [QuotientAddGroup.eq]
  exact (mem_maxIdeal_iff_mem_maximalIdeal K (-x₁ + x₂)).mp h

/-- The canonical projection `K / 𝔪_K →+ K / 𝒪_K`. -/
private def qMaxToQInt : QMax K →+ QInt K :=
  QuotientAddGroup.map (maxIdealAddSubgroup K) (integersAddSubgroup K) (AddMonoidHom.id K)
    (maxIdeal_le_integers K)

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem qMaxToQInt_mk (x : K) :
    qMaxToQInt K (QuotientAddGroup.mk x) = QuotientAddGroup.mk x :=
  rfl

private theorem qMaxToQInt_resAddToQMax (g : ResAdd K) :
    qMaxToQInt K (resAddToQMax K g) = 0 := by
  refine QuotientAddGroup.induction_on g fun x => ?_
  rw [resAddToQMax_mk, qMaxToQInt_mk, QuotientAddGroup.eq_zero_iff]
  exact x.property

/-- A set-theoretic splitting `(K / 𝒪_K) × (𝒪_K / 𝔪_K) ≃ K / 𝔪_K` sending `(a, g)` to
`rep(a) + ι(g)`. -/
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
      have hdiff : -(Quotient.out a) + x ∈ integersAddSubgroup K := by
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

/-- `K / 𝔪_K` is countable: its cosets are pairwise disjoint open sets of Haar measure `1` in a
σ-finite space. -/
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

/-- The residue characteristic `p_K` lies in `𝔪_K`. -/
private theorem p_mem_maxIdeal : ((Section2.p K : ℕ) : K) ∈ maxIdeal K := by
  have hres : IsLocalRing.residue 𝒪[K] ((Section2.p K : ℕ) : 𝒪[K]) = 0 := by
    rw [map_natCast]
    exact ringChar.Nat.cast_ringChar
  have hmem : ((Section2.p K : ℕ) : 𝒪[K]) ∈ IsLocalRing.maximalIdeal 𝒪[K] :=
    (IsLocalRing.residue_eq_zero_iff _).mp hres
  have h := (mem_maxIdeal_iff_mem_maximalIdeal K ((Section2.p K : ℕ) : 𝒪[K])).mpr hmem
  have hcoe : (((Section2.p K : ℕ) : 𝒪[K]) : K) = ((Section2.p K : ℕ) : K) := by
    push_cast
    rfl
  rwa [hcoe] at h

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- If `ψ ∈ Ψ_K` and `x - y ∈ 𝔪_K`, then `ψ x = ψ y`. -/
private theorem psi_eq_of_sub_mem {ψ : AddChar K ℂ} (hψ : ψ ∈ Psi K) {x y : K}
    (h : x - y ∈ maxIdeal K) : ψ x = ψ y := by
  have hx : x = (x - y) + y := (sub_add_cancel x y).symm
  rw [hx, AddChar.map_add_eq_mul, hψ.1 (x - y) h, one_mul]

/-- Every `ψ ∈ Ψ_K` takes values on the unit circle (since every element of `K` is `p^N`-torsion
modulo `𝔪_K`). -/
private theorem norm_psi_eq_one {ψ : AddChar K ℂ} (hψ : ψ ∈ Psi K) (x : K) : ‖ψ x‖ = 1 := by
  let p := Section2.p K
  have hp : p.Prime := p_prime K
  have hex : ∃ N : ℕ, (p ^ N : ℕ) • x ∈ maxIdeal K := by
    by_cases hx : x = 0
    · refine ⟨0, ?_⟩
      rw [hx, smul_zero]
      exact (maxIdealAddSubgroup K).zero_mem
    · by_cases hp0 : ((p : ℕ) : K) = 0
      · refine ⟨1, ?_⟩
        rw [pow_one, nsmul_eq_mul, hp0, zero_mul]
        exact (maxIdealAddSubgroup K).zero_mem
      · have hp_ord : 0 < ordZ K ((p : ℕ) : K) :=
          (vL_lt_one_iff hp0).mp (p_mem_maxIdeal K)
        let N : ℕ := (1 - ordZ K x).toNat
        refine ⟨N, ?_⟩
        rw [nsmul_eq_mul, Nat.cast_pow]
        have hpN : ((p : ℕ) : K) ^ N ≠ 0 := pow_ne_zero N hp0
        rw [show ((p : ℕ) : K) ^ N * x ∈ maxIdeal K ↔ vL K (((p : ℕ) : K) ^ N * x) < 1 from Iff.rfl,
          vL_lt_one_iff (mul_ne_zero hpN hx), ordZ_mul hpN hx, ordZ_pow]
        have hN : 1 - ordZ K x ≤ (N : ℤ) := Int.self_le_toNat (1 - ordZ K x)
        have hmul : (N : ℤ) * 1 ≤ (N : ℤ) * ordZ K ((p : ℕ) : K) :=
          mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg N)
        omega
  obtain ⟨N, hN⟩ := hex
  have hpow : ψ x ^ (p ^ N) = 1 := by
    rw [← AddChar.map_nsmul_eq_pow]
    exact hψ.1 _ hN
  have hnorm_pow : ‖ψ x‖ ^ (p ^ N) = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have hm : p ^ N ≠ 0 := (pow_pos hp.pos N).ne'
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (pow_lt_one₀ (norm_nonneg _) hlt hm).ne hnorm_pow
  · exact (one_lt_pow₀ hgt hm).ne' hnorm_pow

/-- The character `ψ` descended to `K / 𝔪_K`. -/
private def psiQMax {ψ : AddChar K ℂ} (hψ : ψ ∈ Psi K) : AddChar (QMax K) ℂ where
  toFun q := Quotient.liftOn' q ψ fun a b hab => by
    have h : -a + b ∈ maxIdealAddSubgroup K := QuotientAddGroup.leftRel_apply.mp hab
    have hsub : b - a ∈ maxIdeal K := by
      change b - a ∈ maxIdealAddSubgroup K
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

/-- The character `ψ` restricted to the finite group `𝒪_K / 𝔪_K`. -/
private def psiResAdd {ψ : AddChar K ℂ} (hψ : ψ ∈ Psi K) : AddChar (ResAdd K) ℂ :=
  (psiQMax K hψ).compAddMonoidHom (resAddToQMax K)

/-- The sum of the values of the nontrivial character `ψ` over the finite group `𝒪_K / 𝔪_K`
vanishes. -/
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
    ∃ t' : K, t' ∈ integers K ∧ qMaxEquiv K (a, g) = QuotientAddGroup.mk (Quotient.out a + t') := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective g
  refine ⟨y.1, y.2, ?_⟩
  rw [qMaxEquiv_apply, resAddToQMax_mk, ← QuotientAddGroup.mk_add]

private theorem psiQMax_qMaxEquiv {ψ : AddChar K ℂ} (hψ : ψ ∈ Psi K)
    (a : QInt K) (g : ResAdd K) :
    psiQMax K hψ (qMaxEquiv K (a, g)) = ψ (Quotient.out a) * psiResAdd K hψ g := by
  rw [qMaxEquiv_apply, AddChar.map_add_eq_mul, psiQMax_mk]
  rfl

/-- If `Φ : K / 𝔪_K → ℝ` is `𝒪_K`-invariant and `q' ↦ Φ(q') ψ(q')` is summable, then
`∑'_{q' ∈ K / 𝔪_K} Φ(q') ψ(q') = 0`. -/
private theorem tsum_inv_mul_psiQMax_eq_zero {ψ : AddChar K ℂ} (hψ : ψ ∈ Psi K)
    (Φ : QMax K → ℝ)
    (hΦ_inv : ∀ c' t' : K, t' ∈ integers K →
      Φ (QuotientAddGroup.mk (c' + t')) = Φ (QuotientAddGroup.mk c'))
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
      obtain ⟨t', ht', heq⟩ := qMaxEquiv_add_eq K a g
      rw [heq]
      exact hΦ_inv (Quotient.out a) t' ht'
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

end LocalQuotients

/-! ## Single exponential code: measurability, integrability, and `L / 𝔪_L`-decomposition -/

section SingleCode

variable {p q k : ℕ} (E : ExpCode p q k) (L : PointedLocalField)
  (b : Fin p → L.carrier) (c : Fin q → L.RV)

private theorem qpowQ_ne_top (w : WithTop ℚ) : qpowQ L.carrier w ≠ ⊤ := by
  cases w using WithTop.recTopCoe with
  | top => simp [qpowQ]
  | coe r =>
    have hq0 : (Section2.q L.carrier : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (Nat.zero_lt_one.trans (one_lt_q L.carrier)).ne'
    exact ENNReal.rpow_ne_top_of_ne_zero hq0 (ENNReal.natCast_ne_top _)

private theorem shiftFibreL_eq_of_sub_mem {c₁ c₂ : L.carrier}
    (h : c₁ - c₂ ∈ maxIdeal L.carrier) (t : Fin E.A.m → L.RV) :
    E.shiftFibreL L b c c₁ t = E.shiftFibreL L b c c₂ t := by
  have hsub : c₁ - c₂ ∈ maxIdealAddSubgroup L.carrier := h
  ext x
  simp only [ExpCode.shiftFibreL, Set.mem_ofPred_eq]
  refine and_congr_right fun _ => ⟨fun h₁ => ?_, fun h₂ => ?_⟩
  · have hsum := (maxIdealAddSubgroup L.carrier).add_mem h₁ hsub
    have heq : E.phaseL L b c x t - c₁ + (c₁ - c₂) = E.phaseL L b c x t - c₂ := by abel
    rw [heq] at hsum
    exact hsum
  · have hdiff := (maxIdealAddSubgroup L.carrier).sub_mem h₂ hsub
    have heq : E.phaseL L b c x t - c₂ - (c₁ - c₂) = E.phaseL L b c x t - c₁ := by abel
    rw [heq] at hdiff
    exact hdiff

private theorem shiftVolL_eq_of_sub_mem {c₁ c₂ : L.carrier}
    (h : c₁ - c₂ ∈ maxIdeal L.carrier) :
    E.shiftVolL L b c c₁ = E.shiftVolL L b c c₂ := by
  unfold ExpCode.shiftVolL
  exact tsum_congr fun t => by rw [shiftFibreL_eq_of_sub_mem E L b c h t]

/-- The piece `shiftFibreL` indexed by a coset `q' ∈ L / 𝔪_L`. -/
private def shiftFibreQ (q' : QMax L.carrier) (t : Fin E.A.m → L.RV) : Set (Fin k → L.carrier) :=
  E.shiftFibreL L b c (Quotient.out q') t

/-- The volume `shiftVolL` indexed by a coset `q' ∈ L / 𝔪_L`. -/
private def shiftVolQ (q' : QMax L.carrier) : ℝ≥0∞ :=
  E.shiftVolL L b c (Quotient.out q')

private theorem measurableSet_shiftFibreQ
    (hMeas : ∀ (c' : L.carrier) (t : Fin E.A.m → L.RV), MeasurableSet (E.shiftFibreL L b c c' t))
    (q' : QMax L.carrier) (t : Fin E.A.m → L.RV) :
    MeasurableSet (shiftFibreQ E L b c q' t) :=
  hMeas (Quotient.out q') t

private theorem out_mk_sub_mem (c' : L.carrier) :
    Quotient.out (QuotientAddGroup.mk c' : QMax L.carrier) - c' ∈ maxIdeal L.carrier := by
  have h : -c' + Quotient.out (QuotientAddGroup.mk c' : QMax L.carrier) ∈
      maxIdealAddSubgroup L.carrier := by
    rw [← QuotientAddGroup.eq]
    exact (QuotientAddGroup.out_eq' (QuotientAddGroup.mk c' : QMax L.carrier)).symm
  change Quotient.out (QuotientAddGroup.mk c' : QMax L.carrier) - c' ∈ maxIdealAddSubgroup L.carrier
  rwa [sub_eq_add_neg, add_comm]

private theorem shiftFibreQ_mk (c' : L.carrier) (t : Fin E.A.m → L.RV) :
    shiftFibreQ E L b c (QuotientAddGroup.mk c') t = E.shiftFibreL L b c c' t :=
  shiftFibreL_eq_of_sub_mem E L b c (out_mk_sub_mem L c') t

private theorem shiftVolQ_mk (c' : L.carrier) :
    shiftVolQ E L b c (QuotientAddGroup.mk c') = E.shiftVolL L b c c' :=
  shiftVolL_eq_of_sub_mem E L b c (out_mk_sub_mem L c')

private theorem shiftFibreQ_pairwise_disjoint (t : Fin E.A.m → L.RV) :
    Pairwise fun q₁ q₂ : QMax L.carrier =>
      Disjoint (shiftFibreQ E L b c q₁ t) (shiftFibreQ E L b c q₂ t) := by
  intro q₁ q₂ hne
  refine Set.disjoint_left.2 fun x hx₁ hx₂ => hne ?_
  have h1 : E.phaseL L b c x t - Quotient.out q₁ ∈ maxIdealAddSubgroup L.carrier := hx₁.2
  have h2 : E.phaseL L b c x t - Quotient.out q₂ ∈ maxIdealAddSubgroup L.carrier := hx₂.2
  have hdiff : -(Quotient.out q₁) + Quotient.out q₂ ∈ maxIdealAddSubgroup L.carrier := by
    have h := (maxIdealAddSubgroup L.carrier).sub_mem h1 h2
    have heq : (E.phaseL L b c x t - Quotient.out q₁) -
        (E.phaseL L b c x t - Quotient.out q₂) = -(Quotient.out q₁) + Quotient.out q₂ := by
      abel
    rwa [heq] at h
  have hmk : (QuotientAddGroup.mk (Quotient.out q₁) : QMax L.carrier) =
      QuotientAddGroup.mk (Quotient.out q₂) := QuotientAddGroup.eq.mpr hdiff
  simpa only [QuotientAddGroup.out_eq'] using hmk

private theorem mem_shiftFibreQ_self {t : Fin E.A.m → L.RV} {x : Fin k → L.carrier}
    (hx : x ∈ E.A.fibreL L b c t) :
    x ∈ shiftFibreQ E L b c (QuotientAddGroup.mk (E.phaseL L b c x t)) t := by
  rw [shiftFibreQ_mk]
  refine ⟨hx, ?_⟩
  rw [sub_self]
  exact (maxIdealAddSubgroup L.carrier).zero_mem

private theorem iUnion_shiftFibreQ (t : Fin E.A.m → L.RV) :
    (⋃ q' : QMax L.carrier, shiftFibreQ E L b c q' t) = E.A.fibreL L b c t := by
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨q', hq'⟩
    exact hq'.1
  · intro hx
    exact ⟨QuotientAddGroup.mk (E.phaseL L b c x t), mem_shiftFibreQ_self E L b c hx⟩

private theorem measurableSet_fibreL_of_shift
    (hMeas : ∀ (c' : L.carrier) (t : Fin E.A.m → L.RV), MeasurableSet (E.shiftFibreL L b c c' t))
    (t : Fin E.A.m → L.RV) :
    MeasurableSet (E.A.fibreL L b c t) := by
  have _ : Countable (QMax L.carrier) := countable_qMax L.carrier
  rw [← iUnion_shiftFibreQ E L b c t]
  exact MeasurableSet.iUnion fun q' => measurableSet_shiftFibreQ E L b c hMeas q' t

private theorem measurable_indicator_psi_phaseL
    (hMeas : ∀ (c' : L.carrier) (t : Fin E.A.m → L.RV), MeasurableSet (E.shiftFibreL L b c c' t))
    {ψ : AddChar L.carrier ℂ} (hψ : ψ ∈ Psi L.carrier) (t : Fin E.A.m → L.RV) :
    Measurable ((E.A.fibreL L b c t).indicator fun x => ψ (E.phaseL L b c x t)) := by
  classical
  have _ : Countable (QMax L.carrier) := countable_qMax L.carrier
  let _ : MeasurableSpace (Option (QMax L.carrier)) := ⊤
  let _ : MeasurableSingletonClass (Option (QMax L.carrier)) := ⟨fun _ => trivial⟩
  let idx (x : Fin k → L.carrier) : Option (QMax L.carrier) :=
    if x ∈ E.A.fibreL L b c t then some (QuotientAddGroup.mk (E.phaseL L b c x t)) else none
  have hidx : Measurable idx := by
    refine measurable_to_countable' fun o => ?_
    cases o with
    | none =>
      have heq : idx ⁻¹' {none} = (E.A.fibreL L b c t)ᶜ := by
        ext x
        simp only [idx, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff]
        by_cases hx : x ∈ E.A.fibreL L b c t <;> simp [hx]
      rw [heq]
      exact (measurableSet_fibreL_of_shift E L b c hMeas t).compl
    | some q' =>
      have heq : idx ⁻¹' {some q'} = shiftFibreQ E L b c q' t := by
        ext x
        simp only [idx, Set.mem_preimage, Set.mem_singleton_iff]
        by_cases hx : x ∈ E.A.fibreL L b c t
        · simp only [ite_eq_left hx, Option.some.injEq]
          constructor
          · intro hmk
            have hmem := mem_shiftFibreQ_self E L b c hx
            rwa [hmk] at hmem
          · intro hmem
            have hmem' := mem_shiftFibreQ_self E L b c hx
            by_contra hne
            exact (Set.disjoint_left.mp (shiftFibreQ_pairwise_disjoint E L b c t hne)) hmem' hmem
        · simp only [ite_eq_right hx, reduceCtorEq, false_iff]
          exact fun hmem => hx hmem.1
      rw [heq]
      exact measurableSet_shiftFibreQ E L b c hMeas q' t
  let g : Option (QMax L.carrier) → ℂ := Option.elim' 0 (psiQMax L.carrier hψ)
  have hcomp : (E.A.fibreL L b c t).indicator (fun x => ψ (E.phaseL L b c x t)) = g ∘ idx := by
    ext x
    by_cases hx : x ∈ E.A.fibreL L b c t
    · rw [Set.indicator_of_mem hx]
      simp only [Function.comp_apply, idx, ite_eq_left hx, g, Option.elim'_some, psiQMax_mk]
    · rw [Set.indicator_of_notMem hx]
      simp only [Function.comp_apply, idx, ite_eq_right hx, g, Option.elim'_none]
  rw [hcomp]
  exact measurable_from_top.comp hidx

private theorem measurable_indicator_integrandL
    (hQF : E.A.IsQF)
    (hMeas : ∀ (c' : L.carrier) (t : Fin E.A.m → L.RV), MeasurableSet (E.shiftFibreL L b c c' t))
    {ψ : AddChar L.carrier ℂ} (hψ : ψ ∈ Psi L.carrier) (t : Fin E.A.m → L.RV) :
    Measurable ((E.A.fibreL L b c t).indicator (E.integrandL L ψ b c t)) := by
  have hq : Measurable (fun x : Fin k → L.carrier =>
      ((qpowQ L.carrier (E.A.formL L b c x t)).toReal : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (measurable_qpow_formL E.A hQF L b c t).ennreal_toReal
  have hmul :
      (E.A.fibreL L b c t).indicator (E.integrandL L ψ b c t) =
        fun x => ((qpowQ L.carrier (E.A.formL L b c x t)).toReal : ℂ) *
          (E.A.fibreL L b c t).indicator (fun y => ψ (E.phaseL L b c y t)) x := by
    ext x
    by_cases hx : x ∈ E.A.fibreL L b c t
    · simp [Set.indicator_of_mem hx, ExpCode.integrandL]
    · simp [Set.indicator_of_notMem hx]
  rw [hmul]
  exact hq.mul (measurable_indicator_psi_phaseL E L b c hMeas hψ t)

private theorem wellDefinedL_of_hyp
    (hQF : E.A.IsQF)
    (hVol : E.A.volL L b c < ⊤)
    (hFn : ∀ (t : Fin E.A.m → L.RV) (x : Fin k → L.carrier), x ∈ E.A.fibreL L b c t →
      ∃! z : L.carrier,
        Holds L.pt E.ξ (Sum.elim (E.A.assignL L b c x t) (L.assign ![z] Fin.elim0)))
    (hMeas : ∀ (c' : L.carrier) (t : Fin E.A.m → L.RV), MeasurableSet (E.shiftFibreL L b c c' t)) :
    E.WellDefinedL L b c := by
  refine ⟨hVol, hFn, fun t => ⟨measurableSet_fibreL_of_shift E L b c hMeas t, fun ψ hψ => ?_⟩⟩
  have hsub :
      (fun x : E.A.fibreL L b c t => E.integrandL L ψ b c t x.1) =
        ((E.A.fibreL L b c t).indicator (E.integrandL L ψ b c t)) ∘ Subtype.val := by
    ext x
    simp
  rw [hsub]
  exact (measurable_indicator_integrandL E L b c hQF hMeas hψ t).comp measurable_subtype_coe

private theorem tsum_shiftVolQ_eq_volL
    (hMeas : ∀ (c' : L.carrier) (t : Fin E.A.m → L.RV), MeasurableSet (E.shiftFibreL L b c c' t)) :
    (∑' q' : QMax L.carrier, shiftVolQ E L b c q') = E.A.volL L b c := by
  have _ : Countable (QMax L.carrier) := countable_qMax L.carrier
  unfold shiftVolQ ExpCode.shiftVolL VFCode.volL
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun t => ?_
  change (∑' q' : QMax L.carrier,
      ∫⁻ x in shiftFibreQ E L b c q' t,
        qpowQ L.carrier (E.A.formL L b c x t) ∂haarPi L.carrier k) = _
  rw [← lintegral_iUnion (fun q' => measurableSet_shiftFibreQ E L b c hMeas q' t)
    (shiftFibreQ_pairwise_disjoint E L b c t), iUnion_shiftFibreQ]

private theorem shiftVolL_ne_top
    (hVol : E.A.volL L b c < ⊤)
    (hMeas : ∀ (c' : L.carrier) (t : Fin E.A.m → L.RV), MeasurableSet (E.shiftFibreL L b c c' t))
    (c' : L.carrier) :
    E.shiftVolL L b c c' ≠ ⊤ := by
  rw [← shiftVolQ_mk E L b c c']
  have hle : shiftVolQ E L b c (QuotientAddGroup.mk c') ≤ E.A.volL L b c := by
    rw [← tsum_shiftVolQ_eq_volL E L b c hMeas]
    exact ENNReal.le_tsum _
  exact (lt_of_le_of_lt hle hVol).ne

private theorem summable_shiftVolQ_toReal
    (hVol : E.A.volL L b c < ⊤)
    (hMeas : ∀ (c' : L.carrier) (t : Fin E.A.m → L.RV), MeasurableSet (E.shiftFibreL L b c c' t)) :
    Summable fun q' : QMax L.carrier => (shiftVolQ E L b c q').toReal := by
  refine ENNReal.summable_toReal ?_
  rw [tsum_shiftVolQ_eq_volL E L b c hMeas]
  exact hVol.ne

private theorem enorm_integrandL {ψ : AddChar L.carrier ℂ} (hψ : ψ ∈ Psi L.carrier)
    (t : Fin E.A.m → L.RV) (x : Fin k → L.carrier) :
    ‖E.integrandL L ψ b c t x‖ₑ = qpowQ L.carrier (E.A.formL L b c x t) := by
  rw [ExpCode.integrandL, enorm_eq_nnnorm, nnnorm_mul, Complex.nnnorm_real,
    Real.nnnorm_of_nonneg ENNReal.toReal_nonneg]
  have hψ1 : ‖ψ (E.phaseL L b c x t)‖₊ = 1 := by
    ext
    exact norm_psi_eq_one L.carrier hψ (E.phaseL L b c x t)
  rw [hψ1, mul_one, ← ENNReal.ofReal_eq_coe_nnreal ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (qpowQ_ne_top L _)]

private theorem integrableOn_integrandL
    (hQF : E.A.IsQF)
    (hVol : E.A.volL L b c < ⊤)
    (hMeas : ∀ (c' : L.carrier) (t : Fin E.A.m → L.RV), MeasurableSet (E.shiftFibreL L b c c' t))
    {ψ : AddChar L.carrier ℂ} (hψ : ψ ∈ Psi L.carrier) (t : Fin E.A.m → L.RV) :
    IntegrableOn (E.integrandL L ψ b c t) (E.A.fibreL L b c t) (haarPi L.carrier k) := by
  refine ⟨?_, ?_⟩
  · have hm : AEStronglyMeasurable
        ((E.A.fibreL L b c t).indicator (E.integrandL L ψ b c t))
        ((haarPi L.carrier k).restrict (E.A.fibreL L b c t)) :=
      (measurable_indicator_integrandL E L b c hQF hMeas hψ t).aestronglyMeasurable
    refine hm.congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_fibreL_of_shift E L b c hMeas t)] with x hx
    exact Set.indicator_of_mem hx _
  · unfold HasFiniteIntegral
    simp_rw [enorm_integrandL E L b c hψ t]
    have hle :
        (∫⁻ x in E.A.fibreL L b c t,
            qpowQ L.carrier (E.A.formL L b c x t) ∂haarPi L.carrier k) ≤
          E.A.volL L b c :=
      ENNReal.le_tsum (f := fun t => ∫⁻ x in E.A.fibreL L b c t,
        qpowQ L.carrier (E.A.formL L b c x t) ∂haarPi L.carrier k) t
    exact lt_of_le_of_lt hle hVol

private theorem setIntegral_shiftFibreQ
    (hQF : E.A.IsQF)
    (hMeas : ∀ (c' : L.carrier) (t : Fin E.A.m → L.RV), MeasurableSet (E.shiftFibreL L b c c' t))
    {ψ : AddChar L.carrier ℂ} (hψ : ψ ∈ Psi L.carrier)
    (t : Fin E.A.m → L.RV) (q' : QMax L.carrier) :
    (∫ x in shiftFibreQ E L b c q' t, E.integrandL L ψ b c t x ∂(haarPi L.carrier k)) =
      ((∫⁻ x in shiftFibreQ E L b c q' t,
          qpowQ L.carrier (E.A.formL L b c x t) ∂(haarPi L.carrier k)).toReal : ℂ) *
        psiQMax L.carrier hψ q' := by
  have hcongr : Set.EqOn (E.integrandL L ψ b c t)
      (fun x => ((qpowQ L.carrier (E.A.formL L b c x t)).toReal : ℂ) * psiQMax L.carrier hψ q')
      (shiftFibreQ E L b c q' t) := by
    intro x hx
    unfold ExpCode.integrandL
    congr 1
    have hψeq : ψ (E.phaseL L b c x t) = ψ (Quotient.out q') :=
      psi_eq_of_sub_mem L.carrier hψ hx.2
    rw [hψeq, ← psiQMax_mk L.carrier hψ (Quotient.out q'), QuotientAddGroup.out_eq']
  rw [setIntegral_congr_fun (measurableSet_shiftFibreQ E L b c hMeas q' t) hcongr,
    integral_mul_const, integral_complex_ofReal,
    integral_toReal (measurable_qpow_formL E.A hQF L b c t).aemeasurable
      (Filter.Eventually.of_forall fun x => (qpowQ_ne_top L _).lt_top)]

/-- For `(E, L, b, c)` satisfying `(P1)` and `(P2)`,
`E_L(ψ) = ∑_{q' ∈ L / 𝔪_L} shiftVolQ(q') * ψ(q')`. -/
private theorem expIntL_eq_tsum_shiftVolQ
    (hQF : E.A.IsQF)
    (hVol : E.A.volL L b c < ⊤)
    (hMeas : ∀ (c' : L.carrier) (t : Fin E.A.m → L.RV), MeasurableSet (E.shiftFibreL L b c c' t))
    {ψ : AddChar L.carrier ℂ} (hψ : ψ ∈ Psi L.carrier) :
    E.expIntL L ψ b c =
      ∑' q' : QMax L.carrier, ((shiftVolQ E L b c q').toReal : ℂ) * psiQMax L.carrier hψ q' := by
  have _ : Countable (QMax L.carrier) := countable_qMax L.carrier
  let I (t : Fin E.A.m → L.RV) (q' : QMax L.carrier) : ℝ≥0∞ :=
    ∫⁻ x in shiftFibreQ E L b c q' t, qpowQ L.carrier (E.A.formL L b c x t) ∂(haarPi L.carrier k)
  let term (t : Fin E.A.m → L.RV) (q' : QMax L.carrier) : ℂ :=
    ((I t q').toReal : ℂ) * psiQMax L.carrier hψ q'
  have hsumI : (∑' p : (Fin E.A.m → L.RV) × QMax L.carrier, I p.1 p.2) = E.A.volL L b c := by
    rw [ENNReal.tsum_prod]
    unfold VFCode.volL
    refine tsum_congr fun t => ?_
    dsimp only [I]
    rw [← lintegral_iUnion (fun q' => measurableSet_shiftFibreQ E L b c hMeas q' t)
      (shiftFibreQ_pairwise_disjoint E L b c t), iUnion_shiftFibreQ]
  have hsum_norm : Summable fun p : (Fin E.A.m → L.RV) × QMax L.carrier =>
      ‖Function.uncurry term p‖ := by
    have hnorm (p : (Fin E.A.m → L.RV) × QMax L.carrier) :
        ‖Function.uncurry term p‖ = (I p.1 p.2).toReal := by
      simp only [Function.uncurry, term, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ENNReal.toReal_nonneg, norm_psiQMax_eq_one L.carrier hψ, mul_one]
    simp_rw [hnorm]
    exact ENNReal.summable_toReal (hsumI.symm ▸ hVol.ne)
  have hsum_term : Summable (Function.uncurry term) := hsum_norm.of_norm
  have hfibre (t : Fin E.A.m → L.RV) :
      (∫ x in E.A.fibreL L b c t, E.integrandL L ψ b c t x ∂(haarPi L.carrier k)) =
        ∑' q' : QMax L.carrier, term t q' := by
    have hint : IntegrableOn (E.integrandL L ψ b c t)
        (⋃ q' : QMax L.carrier, shiftFibreQ E L b c q' t) (haarPi L.carrier k) := by
      rw [iUnion_shiftFibreQ]
      exact integrableOn_integrandL E L b c hQF hVol hMeas hψ t
    rw [← iUnion_shiftFibreQ E L b c t,
      integral_iUnion (fun q' => measurableSet_shiftFibreQ E L b c hMeas q' t)
        (shiftFibreQ_pairwise_disjoint E L b c t) hint]
    exact tsum_congr fun q' => setIntegral_shiftFibreQ E L b c hQF hMeas hψ t q'
  unfold ExpCode.expIntL
  simp_rw [hfibre]
  rw [← hsum_term.tsum_comm]
  refine tsum_congr fun q' => ?_
  have hI_ne_top (t : Fin E.A.m → L.RV) : I t q' ≠ ⊤ := by
    have hle : I t q' ≤ shiftVolQ E L b c q' :=
      ENNReal.le_tsum (f := fun t => I t q') t
    have hq_ne_top : shiftVolQ E L b c q' ≠ ⊤ :=
      shiftVolL_ne_top E L b c hVol hMeas (Quotient.out q')
    exact ne_top_of_le_ne_top hq_ne_top hle
  simp only [term]
  rw [tsum_mul_right, ← Complex.ofReal_tsum, ← ENNReal.tsum_toReal_eq hI_ne_top]
  rfl

end SingleCode

/-! ## Proof of `Thm54Comp` -/

private theorem phi_invariant_of_P3 {p q k r : ℕ} (E : Fin r → ExpCode p q k) (n : Fin r → ℤ)
    (L : PointedLocalField) (b : Fin p → L.carrier) (c : Fin q → L.RV)
    (hP1 : P1 E L b c) (hP2 : P2 E L b c) (hP3 : P3 E n L b c)
    (c' t' : L.carrier) (ht' : t' ∈ integers L.carrier) :
    (∑ i : Fin r, (n i : ℝ) * (shiftVolQ (E i) L b c (QuotientAddGroup.mk (c' + t'))).toReal) =
      ∑ i : Fin r, (n i : ℝ) * (shiftVolQ (E i) L b c (QuotientAddGroup.mk c')).toReal := by
  have hfin (i : Fin r) (x : L.carrier) : (E i).shiftVolL L b c x ≠ ⊤ :=
    shiftVolL_ne_top (E i) L b c (hP1 i) (hP2 i).2 x
  have hEq := congrArg ENNReal.toReal (hP3 c' t' ht')
  have hL : ∀ i ∈ (Finset.univ : Finset (Fin r)),
      (if 0 < n i then (n i).toNat • (E i).shiftVolL L b c c'
        else (-n i).toNat • (E i).shiftVolL L b c (c' + t')) ≠ ⊤ := by
    intro i _
    split_ifs <;> simp [nsmul_eq_mul, ENNReal.mul_eq_top, hfin i]
  have hR : ∀ i ∈ (Finset.univ : Finset (Fin r)),
      (if 0 < n i then (n i).toNat • (E i).shiftVolL L b c (c' + t')
        else (-n i).toNat • (E i).shiftVolL L b c c') ≠ ⊤ := by
    intro i _
    split_ifs <;> simp [nsmul_eq_mul, ENNReal.mul_eq_top, hfin i]
  rw [ENNReal.toReal_sum hL, ENNReal.toReal_sum hR] at hEq
  have hdiff :
      (∑ i : Fin r,
        ((if 0 < n i then (n i).toNat • (E i).shiftVolL L b c c'
            else (-n i).toNat • (E i).shiftVolL L b c (c' + t')).toReal -
          (if 0 < n i then (n i).toNat • (E i).shiftVolL L b c (c' + t')
            else (-n i).toNat • (E i).shiftVolL L b c c').toReal)) = 0 := by
    rw [Finset.sum_sub_distrib, hEq, sub_self]
  have hterm (i : Fin r) :
      ((if 0 < n i then (n i).toNat • (E i).shiftVolL L b c c'
          else (-n i).toNat • (E i).shiftVolL L b c (c' + t')).toReal -
        (if 0 < n i then (n i).toNat • (E i).shiftVolL L b c (c' + t')
          else (-n i).toNat • (E i).shiftVolL L b c c').toReal) =
        (n i : ℝ) * (shiftVolQ (E i) L b c (QuotientAddGroup.mk c')).toReal -
          (n i : ℝ) * (shiftVolQ (E i) L b c (QuotientAddGroup.mk (c' + t'))).toReal := by
    rw [shiftVolQ_mk, shiftVolQ_mk]
    split_ifs with hpos
    · rw [nsmul_eq_mul, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_natCast]
      have hcast : ((n i).toNat : ℝ) = (n i : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hpos.le
      rw [hcast]
    · rw [nsmul_eq_mul, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_natCast]
      have hcast : ((-n i).toNat : ℝ) = -(n i : ℝ) := by
        have hnn : 0 ≤ -n i := by omega
        have h1 : ((-n i).toNat : ℤ) = -n i := Int.toNat_of_nonneg hnn
        exact_mod_cast h1
      rw [hcast]
      ring
  simp_rw [hterm, Finset.sum_sub_distrib, sub_eq_zero] at hdiff
  exact hdiff.symm

/-- **The computation in the proof of Theorem 5.4.** -/
theorem thm54Comp : Thm54Comp := by
  intro p q k r E n hQF L b c hP1 hP2 hP3
  refine ⟨fun i => wellDefinedL_of_hyp (E i) L b c (hQF i) (hP1 i) (hP2 i).1 (hP2 i).2, ?_⟩
  intro ψ hψ
  let φR (i : Fin r) (q' : QMax L.carrier) : ℝ := (shiftVolQ (E i) L b c q').toReal
  let Φ (q' : QMax L.carrier) : ℝ := ∑ i : Fin r, (n i : ℝ) * φR i q'
  let f (i : Fin r) (q' : QMax L.carrier) : ℂ :=
    (n i : ℂ) * ((φR i q' : ℂ) * psiQMax L.carrier hψ q')
  have hsum_i (i : Fin r) : Summable (f i) := by
    have h1 : Summable fun q' : QMax L.carrier => ‖(φR i q' : ℂ) * psiQMax L.carrier hψ q'‖ := by
      have hnorm (q' : QMax L.carrier) :
          ‖(φR i q' : ℂ) * psiQMax L.carrier hψ q'‖ = φR i q' := by
        simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
          norm_psiQMax_eq_one L.carrier hψ, mul_one, φR]
      simp_rw [hnorm]
      exact summable_shiftVolQ_toReal (E i) L b c (hP1 i) (hP2 i).2
    exact h1.of_norm.mul_left (n i : ℂ)
  have hsum_f_eq (q' : QMax L.carrier) :
      (∑ i : Fin r, f i q') = (Φ q' : ℂ) * psiQMax L.carrier hψ q' := by
    simp only [f, Φ, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast,
      Finset.sum_mul, mul_assoc]
  have hsum_eq :
      (∑ i : Fin r, (n i : ℂ) * (E i).expIntL L ψ b c) =
        ∑' q' : QMax L.carrier, (Φ q' : ℂ) * psiQMax L.carrier hψ q' := by
    calc (∑ i : Fin r, (n i : ℂ) * (E i).expIntL L ψ b c)
        = ∑ i : Fin r, (n i : ℂ) *
            ∑' q' : QMax L.carrier, (φR i q' : ℂ) * psiQMax L.carrier hψ q' := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [expIntL_eq_tsum_shiftVolQ (E i) L b c (hQF i) (hP1 i) (hP2 i).2 hψ]
      _ = ∑ i : Fin r, ∑' q' : QMax L.carrier, f i q' := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact (tsum_mul_left (a := (n i : ℂ))).symm
      _ = ∑' q' : QMax L.carrier, ∑ i : Fin r, f i q' :=
          (Summable.tsum_finsetSum (f := f) (s := Finset.univ) fun i _ => hsum_i i).symm
      _ = ∑' q' : QMax L.carrier, (Φ q' : ℂ) * psiQMax L.carrier hψ q' :=
          tsum_congr hsum_f_eq
  have hsumΦ : Summable fun q' : QMax L.carrier => (Φ q' : ℂ) * psiQMax L.carrier hψ q' :=
    (summable_sum (f := f) (s := Finset.univ) fun i _ => hsum_i i).congr hsum_f_eq
  rw [hsum_eq]
  exact tsum_inv_mul_psiQMax_eq_zero L.carrier hψ Φ
    (fun c' t' ht' => phi_invariant_of_P3 E n L b c hP1 hP2 hP3 c' t' ht') hsumΦ

end SpecializingHK.PaperII.Section5
