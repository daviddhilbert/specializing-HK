import SpecializingHK.PaperIII.Section5.Basic

/-!
# Paper III, Section 5: fields of Laurent series over finite fields as local fields

Step 3 of the proof of Proposition 5.1 takes, for finite fields `𝔽_{q_i}`, members `L_i ∈ 𝔏` with
residue field `𝔽_{q_i}` and a uniformizer `π_i`. We use `L_i = 𝔽_{q_i}((t))`: Mathlib's
`LaurentSeries F` for a finite field `F` is a nonarchimedean local field (`IsNonarchimedeanLocalField`)
whose valuation `vL` (paper I's notation for `ValuativeRel.valuation`) has the constants
`HahnSeries.C a`, `a ≠ 0`, as units, the uniformizer `t = HahnSeries.single 1 1`, residues given by
constant terms, and residue characteristic `ringChar F`.
-/

set_option autoImplicit false

noncomputable section

open SpecializingHK.PaperI.Section2

namespace SpecializingHK.PaperIII.Section5.Laurent

variable (F : Type) [Field F] [Finite F]

/-- The uniformizer `t` of `F((t))`. -/
abbrev t : LaurentSeries F := HahnSeries.single (1 : ℤ) (1 : F)

/-- The valuative relation of `F((t))`, that of its `t`-adic valuation. -/
instance instValuativeRel : ValuativeRel (LaurentSeries F) :=
  ValuativeRel.ofValuation (LaurentSeries.valued F).v

private instance instCompatibleValued : (LaurentSeries.valued F).v.Compatible :=
  Valuation.Compatible.ofValuation _

omit [Finite F] in
private lemma valued_t : (LaurentSeries.valued F).v (t F) = WithZero.exp (-1 : ℤ) := by
  simpa [t] using LaurentSeries.valuation_single_zpow F 1

omit [Finite F] in
private lemma valued_isNontrivial : (LaurentSeries.valued F).v.IsNontrivial :=
  ⟨t F, by rw [valued_t]; exact WithZero.exp_ne_zero,
    by rw [valued_t]; exact (WithZero.exp_lt_one_iff.mpr (by decide)).ne⟩

omit [Finite F] in
private lemma valuativeRel_isNontrivial : ValuativeRel.IsNontrivial (LaurentSeries F) :=
  (ValuativeRel.isNontrivial_iff_isNontrivial (LaurentSeries.valued F).v).mpr (valued_isNontrivial F)

omit [Finite F] in
private lemma isValuativeTopology : IsValuativeTopology (LaurentSeries F) :=
  IsValuativeTopology.of_mem_nhds_zero_iff_vle (LaurentSeries.valued F).v
    fun {s} ↦ (LaurentSeries.valued F).is_topological_valuation s

omit [Finite F] in
private lemma powerSeries_as_subring_eq_valuedInteger :
    LaurentSeries.powerSeries_as_subring F = Valued.integer (LaurentSeries F) := by
  ext f
  simp only [LaurentSeries.powerSeries_as_subring, Subring.mem_map, Subring.mem_top, true_and,
    Valued.integer, Valuation.mem_integer_iff]
  exact (LaurentSeries.val_le_one_iff_eq_coe F f).symm

private def powerSeriesEquivValuedInteger :
    PowerSeries F ≃+* Valued.integer (LaurentSeries F) :=
  (LaurentSeries.powerSeriesEquivSubring F).trans
    (RingEquiv.subringCongr (powerSeries_as_subring_eq_valuedInteger F))

private lemma locallyCompactSpace : LocallyCompactSpace (LaurentSeries F) := by
  have : (LaurentSeries.valued F).v.IsNontrivial := valued_isNontrivial F
  have harch : MulArchimedean (LaurentSeries.valued F).v.ValueGroup₀ :=
    MulArchimedean.comap MonoidWithZeroHom.ValueGroup₀.embedding.toMonoidHom
      MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
  obtain ⟨hRankOne⟩ :=
    (Valuation.nonempty_rankOne_iff_mulArchimedean (v := (LaurentSeries.valued F).v)).mpr harch
  have : IsDiscreteValuationRing (Valued.integer (LaurentSeries F)) :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
      (powerSeriesEquivValuedInteger F)
  have eRes : Valued.ResidueField (LaurentSeries F) ≃+* F :=
    (IsLocalRing.ResidueField.mapEquiv (powerSeriesEquivValuedInteger F).symm).trans
      PowerSeries.residueFieldOfPowerSeries
  have : Finite (Valued.ResidueField (LaurentSeries F)) := Finite.of_equiv F eRes.symm
  let := Valued.toNormedField (LaurentSeries F) (WithZero (Multiplicative ℤ))
  have : ProperSpace (LaurentSeries F) :=
    (Valued.integer.properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField
      (K := LaurentSeries F) (Γ₀ := WithZero (Multiplicative ℤ))).mpr
      ⟨inferInstance, inferInstance, inferInstance⟩
  infer_instance

/-- `F((t))` is a nonarchimedean local field, for its `t`-adic topology (Mathlib's `Valued`
instance on `LaurentSeries F`). -/
instance instIsNonarchimedeanLocalField : IsNonarchimedeanLocalField (LaurentSeries F) where
  toIsValuativeTopology := isValuativeTopology F
  toLocallyCompactSpace := locallyCompactSpace F
  toIsNontrivial := valuativeRel_isNontrivial F

omit [Finite F] in
private lemma isEquiv_vL_valued :
    (vL (LaurentSeries F)).IsEquiv (LaurentSeries.valued F).v :=
  ValuativeRel.isEquiv (vL (LaurentSeries F)) (LaurentSeries.valued F).v

omit [Finite F] in
private lemma valued_C_le_one (a : F) : (LaurentSeries.valued F).v (HahnSeries.C a) ≤ 1 := by
  exact (LaurentSeries.val_le_one_iff_eq_coe F (HahnSeries.C a)).mpr
    ⟨PowerSeries.C a, PowerSeries.coe_C a⟩

omit [Finite F] in
private lemma powerSeries_as_subring_eq_integer :
    LaurentSeries.powerSeries_as_subring F = (vL (LaurentSeries F)).integer := by
  ext f
  rw [powerSeries_as_subring_eq_valuedInteger F]
  exact (isEquiv_vL_valued F).le_one_iff_le_one.symm

variable {F}

set_option linter.unusedSectionVars false in
/-- Nonzero constants are units of the valuation ring. -/
theorem vL_C {a : F} (ha : a ≠ 0) : vL (LaurentSeries F) (HahnSeries.C a) = 1 := by
  have h1 : vL (LaurentSeries F) (HahnSeries.C a) ≤ 1 :=
    (isEquiv_vL_valued F).le_one_iff_le_one.mpr (valued_C_le_one F a)
  have h2 : vL (LaurentSeries F) (HahnSeries.C a⁻¹) ≤ 1 :=
    (isEquiv_vL_valued F).le_one_iff_le_one.mpr (valued_C_le_one F a⁻¹)
  have hmul : vL (LaurentSeries F) (HahnSeries.C a) *
      vL (LaurentSeries F) (HahnSeries.C a⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ ha, map_one, map_one]
  refine le_antisymm h1 ?_
  calc (1 : ValuativeRel.ValueGroupWithZero (LaurentSeries F))
      = vL (LaurentSeries F) (HahnSeries.C a) * vL (LaurentSeries F) (HahnSeries.C a⁻¹) :=
        hmul.symm
    _ ≤ vL (LaurentSeries F) (HahnSeries.C a) * 1 := by gcongr
    _ = vL (LaurentSeries F) (HahnSeries.C a) := mul_one _

set_option linter.unusedSectionVars false in
/-- `t ≠ 0`. -/
theorem t_ne_zero : t F ≠ 0 := by
  exact HahnSeries.single_ne_zero one_ne_zero

set_option linter.unusedSectionVars false in
/-- `t` lies in the maximal ideal. -/
theorem vL_t_lt_one : vL (LaurentSeries F) (t F) < 1 := by
  rw [(isEquiv_vL_valued F).lt_one_iff_lt_one, valued_t]
  exact WithZero.exp_lt_one_iff.mpr (by decide)

set_option linter.unusedSectionVars false in
/-- Residues are given by constant terms: every element of the valuation ring is congruent modulo
the maximal ideal to a constant. -/
theorem exists_C_close (x : LaurentSeries F) (hx : vL (LaurentSeries F) x ≤ 1) :
    ∃ a : F, vL (LaurentSeries F) (x - HahnSeries.C a) < 1 := by
  refine ⟨x.coeff 0, ?_⟩
  rw [(isEquiv_vL_valued F).lt_one_iff_lt_one]
  have hx' : (LaurentSeries.valued F).v x ≤ WithZero.exp (-0 : ℤ) := by
    simpa using (isEquiv_vL_valued F).le_one_iff_le_one.mp hx
  have hneg : ∀ n : ℤ, n < 0 → x.coeff n = 0 :=
    (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero F).mp hx'
  have hle : (LaurentSeries.valued F).v (x - HahnSeries.C (x.coeff 0)) ≤ WithZero.exp (-1 : ℤ) := by
    refine (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero F).mpr fun n hn ↦ ?_
    rw [HahnSeries.coeff_sub, HahnSeries.C_apply]
    rcases lt_or_eq_of_le (show n ≤ 0 by omega) with hn0 | rfl
    · rw [hneg n hn0, HahnSeries.coeff_single_of_ne hn0.ne, sub_zero]
    · rw [HahnSeries.coeff_single_same, sub_self]
  exact hle.trans_lt (WithZero.exp_lt_one_iff.mpr (by decide))

set_option linter.unusedSectionVars false in
/-- `t` is a uniformizer: every nonzero value is an integral power of `vL t`. -/
theorem exists_zpow (x : LaurentSeries F) (hx : x ≠ 0) :
    ∃ k : ℤ, vL (LaurentSeries F) x = vL (LaurentSeries F) (t F) ^ k := by
  let v0 := (LaurentSeries.valued F).v
  have hvx : v0 x ≠ 0 := (Valuation.ne_zero_iff v0).mpr hx
  refine ⟨-WithZero.log (v0 x), ?_⟩
  apply (ValuativeRel.ValueGroupWithZero.embed_strictMono v0).injective
  apply MonoidWithZeroHom.ValueGroup₀.embedding_injective
  rw [map_zpow₀, map_zpow₀,
    ValuativeRel.ValueGroupWithZero.embed_valuation_eq_restrict₀,
    ValuativeRel.ValueGroupWithZero.embed_valuation_eq_restrict₀,
    MonoidWithZeroHom.ValueGroup₀.embedding_restrict₀,
    MonoidWithZeroHom.ValueGroup₀.embedding_restrict₀]
  change v0 x = v0 (t F) ^ (-WithZero.log (v0 x))
  rw [valued_t, ← WithZero.exp_zsmul]
  simp [WithZero.exp_log hvx]

/-- The residue characteristic of `F((t))` is the characteristic of `F`. -/
theorem p_eq : SpecializingHK.PaperI.Section2.p (LaurentSeries F) = ringChar F := by
  have eInt : PowerSeries F ≃+* Valuation.integer (ValuativeRel.valuation (LaurentSeries F)) :=
    (LaurentSeries.powerSeriesEquivSubring F).trans
      (RingEquiv.subringCongr (powerSeries_as_subring_eq_integer F))
  have eRes : IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation (LaurentSeries F))) ≃+* F :=
    (IsLocalRing.ResidueField.mapEquiv eInt.symm).trans PowerSeries.residueFieldOfPowerSeries
  change ringChar (IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation (LaurentSeries F)))) =
    ringChar F
  rw [ringChar.eq_iff]
  refine ⟨fun n ↦ ?_⟩
  rw [← map_eq_zero_iff eRes eRes.injective, map_natCast, ringChar.spec]

end SpecializingHK.PaperIII.Section5.Laurent
