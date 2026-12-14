import SpecializingHK.PaperII.Section6.Statements

/-!
# Paper II, Section 6: polynomials with coefficients in `E`

Presentations `G(ϑ, x)/d` of polynomials over `E = ℚ(ϑ)` (`EPoly`): every polynomial has one, the
value at `ϑ_L` does not depend on the presentation for `p_L` large, and in characteristic zero it
is the value under the embedding `E → L` given by `ϑ_L` (`ePolyFacts`). Also: a nonzero integer
`d` is a unit of `𝒪_L` once `p_L > |d|`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal ValuativeRel
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer

namespace SpecializingHK.PaperII.Section6

open SpecializingHK.PaperI
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section6

open SpecializingHK.PaperII.Section4 (absL)

private theorem intCast_residue_ne_zero_of_natAbs_lt (L : PointedLocalField)
    {d : ℤ} (hd : d ≠ 0) (hp : d.natAbs < L.p) : (d : 𝓀[L.carrier]) ≠ 0 := by
  have hpos : 0 < d.natAbs := Int.natAbs_pos.mpr hd
  have hnotdvd : ¬ L.p ∣ d.natAbs := Nat.not_dvd_of_pos_of_lt hpos hp
  have hnat : (d.natAbs : 𝓀[L.carrier]) ≠ 0 := fun hzero =>
    hnotdvd ((CharP.cast_eq_zero_iff 𝓀[L.carrier] L.p d.natAbs).mp hzero)
  rcases Int.natAbs_eq d with h | h
  · rw [h, Int.cast_natCast]; exact hnat
  · have h' : d = -(d.natAbs : ℤ) := by omega
    rw [h', Int.cast_neg, Int.cast_natCast, neg_ne_zero]
    exact hnat

private theorem vL_intCast_eq_one_of_residue_ne_zero (L : PointedLocalField)
    {d : ℤ} (hne : (d : 𝓀[L.carrier]) ≠ 0) : vL L.carrier (d : L.carrier) = 1 := by
  have hle : vL L.carrier (d : L.carrier) ≤ 1 := by
    have hm : ((d : 𝒪[L.carrier]) : L.carrier) = (d : L.carrier) :=
      map_intCast (𝒪[L.carrier]).subtype d
    exact hm ▸ (d : 𝒪[L.carrier]).property
  apply le_antisymm hle
  by_contra hlt
  have hmemd : (d : 𝒪[L.carrier]) ∈ IsLocalRing.maximalIdeal 𝒪[L.carrier] := by
    apply Valuation.Integer.not_isUnit_iff_valuation_lt_one.mpr
    have hm : ((d : 𝒪[L.carrier]) : L.carrier) = (d : L.carrier) :=
      map_intCast (𝒪[L.carrier]).subtype d
    exact hm.symm ▸ not_le.mp hlt
  have hz := (IsLocalRing.residue_eq_zero_iff (d : 𝒪[L.carrier])).mpr hmemd
  rw [map_intCast] at hz
  exact hne hz

/-- A nonzero integer `d` is a unit of `𝒪_L` when `p_L > |d|`: `d ≠ 0` in `L`,
`abs(d)_L = 1` and `val_L(d) = 0`. -/
theorem intCast_unit_of_natAbs_lt (d : ℤ) (hd : d ≠ 0) (L : PointedLocalField)
    (hL : d.natAbs < L.p) :
    (d : L.carrier) ≠ 0 ∧ absL L (d : L.carrier) = 1 ∧ ordZ L.carrier (d : L.carrier) = 0 := by
  have hv : vL L.carrier (d : L.carrier) = 1 :=
    vL_intCast_eq_one_of_residue_ne_zero L (intCast_residue_ne_zero_of_natAbs_lt L hd hL)
  have hd0 : (d : L.carrier) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hv
    exact zero_ne_one hv
  have hord : ordZ L.carrier (d : L.carrier) = 0 := (vL_eq_one_iff hd0).mp hv
  refine ⟨hd0, ?_, hord⟩
  rw [absL, ord_of_ne_zero hd0, hord, qpow_coe, neg_zero, zpow_zero]

private theorem absL_mul (L : PointedLocalField) (a b : L.carrier) :
    absL L (a * b) = absL L a * absL L b := by
  by_cases ha : a = 0
  · subst ha; simp [absL]
  by_cases hb : b = 0
  · subst hb; simp [absL]
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  rw [absL, absL, absL, ord_of_ne_zero hab, ord_of_ne_zero ha, ord_of_ne_zero hb,
    ordZ_mul ha hb, WithTop.coe_add, qpow_add]

/-- Dividing by an element of absolute value `1` does not change the absolute value. -/
theorem absL_div_of_absL_eq_one (L : PointedLocalField) (a c : L.carrier)
    (hc : absL L c = 1) : absL L (a / c) = absL L a := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp [absL] at hc
  have hmul := absL_mul L (a / c) c
  rw [div_mul_cancel₀ a hc0, hc, mul_one] at hmul
  exact hmul.symm

/-- Dividing a nonzero element by an element of valuation `0` does not change the valuation. -/
theorem ordZ_div_of_ordZ_eq_zero (L : PointedLocalField) (a c : L.carrier) (ha : a ≠ 0)
    (hc0 : c ≠ 0) (hc : ordZ L.carrier c = 0) : ordZ L.carrier (a / c) = ordZ L.carrier a := by
  rw [div_eq_mul_inv, ordZ_mul ha (inv_ne_zero hc0), ordZ_inv, hc, neg_zero, add_zero]

private theorem charZero_numberField (D : PrimitivePolynomial) : CharZero D.NumberField :=
  charZero_of_injective_algebraMap (algebraMap ℚ D.NumberField).injective

private theorem aeval_toE_poly (D : PrimitivePolynomial) {σ : Type} (p : Polynomial ℤ) :
    MvPolynomial.aeval
        (Option.elim' (MvPolynomial.C D.gen) (MvPolynomial.X : σ → MvPolynomial σ D.NumberField))
        (Polynomial.aeval (MvPolynomial.X none : MvPolynomial (Option σ) ℤ) p) =
      MvPolynomial.C (p.eval₂ (Int.castRingHom D.NumberField) D.gen) := by
  let φ : MvPolynomial (Option σ) ℤ →ₐ[ℤ] MvPolynomial σ D.NumberField :=
    MvPolynomial.aeval (Option.elim' (MvPolynomial.C D.gen) MvPolynomial.X)
  change φ (Polynomial.aeval (MvPolynomial.X none) p) = _
  rw [← Polynomial.aeval_algHom_apply φ (MvPolynomial.X none) p]
  have hX : φ (MvPolynomial.X none) = MvPolynomial.C D.gen := by simp [φ]
  rw [hX, Polynomial.aeval_def, Polynomial.hom_eval₂]
  have hcomp : MvPolynomial.C.comp (Int.castRingHom D.NumberField) =
      algebraMap ℤ (MvPolynomial σ D.NumberField) := RingHom.ext_int _ _
  rw [hcomp]

private theorem aeval_toE_rename_monomial (D : PrimitivePolynomial) {σ : Type} (m : σ →₀ ℕ) :
    MvPolynomial.aeval
        (Option.elim' (MvPolynomial.C D.gen) (MvPolynomial.X : σ → MvPolynomial σ D.NumberField))
        (MvPolynomial.rename some (MvPolynomial.monomial m (1 : ℤ))) =
      MvPolynomial.monomial m (1 : D.NumberField) := by
  rw [MvPolynomial.aeval_rename]
  have hcomp :
      (Option.elim' (MvPolynomial.C D.gen) (MvPolynomial.X : σ → MvPolynomial σ D.NumberField)) ∘
        some = MvPolynomial.X := rfl
  rw [hcomp, MvPolynomial.aeval_def, MvPolynomial.eval₂_monomial, map_one, one_mul,
    MvPolynomial.monomial_eq, map_one, one_mul]

private theorem ePoly_toE_surjective (D : PrimitivePolynomial) {σ : Type} :
    Function.Surjective (EPoly.toE : EPoly D σ → MvPolynomial σ D.NumberField) := by
  classical
  have : CharZero D.NumberField := charZero_numberField D
  intro f
  choose g dm hdm he using fun m : σ →₀ ℕ => D.exists_intPoly_div (f.coeff m)
  let d : ℤ := ∏ m ∈ f.support, dm m
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ => hdm m
  let q : (σ →₀ ℕ) → ℤ := fun m => ∏ m' ∈ f.support.erase m, dm m'
  let G : MvPolynomial (Option σ) ℤ :=
    ∑ m ∈ f.support,
      MvPolynomial.C (q m) * Polynomial.aeval (MvPolynomial.X none) (g m) *
        MvPolynomial.rename some (MvPolynomial.monomial m (1 : ℤ))
  refine ⟨⟨G, d, hd⟩, ?_⟩
  rw [EPoly.toE]
  have hG : MvPolynomial.aeval (Option.elim' (MvPolynomial.C D.gen) MvPolynomial.X) G =
      MvPolynomial.C (d : D.NumberField) * f := by
    simp only [G, map_sum, map_mul, MvPolynomial.aeval_C, aeval_toE_poly, aeval_toE_rename_monomial]
    have hterm : ∀ m ∈ f.support,
        (algebraMap ℤ (MvPolynomial σ D.NumberField) (q m) *
            MvPolynomial.C ((g m).eval₂ (Int.castRingHom D.NumberField) D.gen)) *
          MvPolynomial.monomial m (1 : D.NumberField) =
        MvPolynomial.C (d : D.NumberField) * MvPolynomial.monomial m (f.coeff m) := by
      intro m hm
      have hqm : q m * dm m = d := Finset.prod_erase_mul f.support dm hm
      have hdmE : (dm m : D.NumberField) ≠ 0 := Int.cast_ne_zero.mpr (hdm m)
      have hval : (q m : D.NumberField) * (g m).eval₂ (Int.castRingHom D.NumberField) D.gen =
          (d : D.NumberField) * f.coeff m := by
        rw [he m, ← hqm, Int.cast_mul, mul_assoc, ← mul_div_assoc,
          mul_comm (dm m : D.NumberField), mul_div_cancel_right₀ _ hdmE]
      rw [eq_intCast,
        ← map_intCast (MvPolynomial.C : D.NumberField →+* MvPolynomial σ D.NumberField),
        ← map_mul, MvPolynomial.C_mul_monomial, mul_one, hval, ← MvPolynomial.C_mul_monomial]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← f.as_sum]
  rw [hG, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (Int.cast_ne_zero.mpr hd), map_one, one_mul]

/-- View `H ∈ ℤ[y, x]` as a polynomial in the `x`-variables with coefficients in `ℤ[y]`. -/
private def toPolyCoeff {σ : Type} :
    MvPolynomial (Option σ) ℤ →ₐ[ℤ] MvPolynomial σ (Polynomial ℤ) :=
  MvPolynomial.aeval (Option.elim' (MvPolynomial.C Polynomial.X) MvPolynomial.X)

private theorem map_toPolyCoeff {σ : Type} {R : Type*} [CommRing R] (θ : R)
    (H : MvPolynomial (Option σ) ℤ) :
    MvPolynomial.map (Polynomial.eval₂RingHom (Int.castRingHom R) θ) (toPolyCoeff H) =
      MvPolynomial.aeval (Option.elim' (MvPolynomial.C θ) MvPolynomial.X) H := by
  let f : MvPolynomial (Option σ) ℤ →+* MvPolynomial σ R :=
    (MvPolynomial.map (Polynomial.eval₂RingHom (Int.castRingHom R) θ)).comp toPolyCoeff.toRingHom
  let g : MvPolynomial (Option σ) ℤ →+* MvPolynomial σ R :=
    (MvPolynomial.aeval (Option.elim' (MvPolynomial.C θ) MvPolynomial.X)).toRingHom
  change f H = g H
  have hfg : f = g := by
    apply MvPolynomial.ringHom_ext'
    · exact RingHom.ext_int _ _
    · intro o
      cases o with
      | none => simp [f, g, toPolyCoeff]
      | some i => simp [f, g, toPolyCoeff]
  exact RingHom.congr_fun hfg H

private theorem eval_aeval_option {σ : Type} {R : Type*} [CommRing R] (θ : R) (z : σ → R)
    (H : MvPolynomial (Option σ) ℤ) :
    MvPolynomial.eval z (MvPolynomial.aeval (Option.elim' (MvPolynomial.C θ) MvPolynomial.X) H) =
      MvPolynomial.aeval (Option.elim' θ z) H := by
  let f : MvPolynomial (Option σ) ℤ →+* R :=
    (MvPolynomial.eval z).comp
      (MvPolynomial.aeval (Option.elim' (MvPolynomial.C θ) MvPolynomial.X)).toRingHom
  let g : MvPolynomial (Option σ) ℤ →+* R :=
    (MvPolynomial.aeval (Option.elim' θ z)).toRingHom
  change f H = g H
  have hfg : f = g := by
    apply MvPolynomial.ringHom_ext'
    · exact RingHom.ext_int _ _
    · intro o
      cases o with
      | none => simp [f, g]
      | some i => simp [f, g]
  exact RingHom.congr_fun hfg H

private theorem dvd_of_eval_gen_eq_zero (D : PrimitivePolynomial) (c : Polynomial ℤ)
    (hc : c.eval₂ (Int.castRingHom D.NumberField) D.gen = 0) : D.P ∣ c := by
  have hcomp : (algebraMap ℚ D.NumberField).comp (Int.castRingHom ℚ) =
      Int.castRingHom D.NumberField := RingHom.ext_int _ _
  have hmk : AdjoinRoot.mk (D.P.map (Int.castRingHom ℚ)) (c.map (Int.castRingHom ℚ)) = 0 := by
    rw [← AdjoinRoot.aeval_eq, ← PrimitivePolynomial.gen, Polynomial.aeval_def,
      Polynomial.eval₂_map, hcomp]
    exact hc
  have hdvdQ : D.P.map (Int.castRingHom ℚ) ∣ c.map (Int.castRingHom ℚ) :=
    AdjoinRoot.mk_eq_zero.mp hmk
  exact (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast D.P c D.prim).mpr hdvdQ

private theorem aeval_eq_zero_at_root (D : PrimitivePolynomial) {σ : Type}
    (H : MvPolynomial (Option σ) ℤ)
    (hH : MvPolynomial.aeval (Option.elim' (MvPolynomial.C D.gen) MvPolynomial.X) H = 0)
    {R : Type*} [CommRing R] (θ : R) (hθ : D.P.eval₂ (Int.castRingHom R) θ = 0) (z : σ → R) :
    MvPolynomial.aeval (Option.elim' θ z) H = 0 := by
  have hmap_gen : MvPolynomial.map (Polynomial.eval₂RingHom (Int.castRingHom D.NumberField) D.gen)
      (toPolyCoeff H) = 0 := by
    rw [map_toPolyCoeff, hH]
  have hmap_θ : MvPolynomial.map (Polynomial.eval₂RingHom (Int.castRingHom R) θ)
      (toPolyCoeff H) = 0 := by
    ext m
    rw [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    have hcoeff : ((toPolyCoeff H).coeff m).eval₂ (Int.castRingHom D.NumberField) D.gen = 0 := by
      have hm := congrArg (fun p => p.coeff m) hmap_gen
      simpa only [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
        Polynomial.coe_eval₂RingHom] using hm
    obtain ⟨q, hq⟩ := dvd_of_eval_gen_eq_zero D ((toPolyCoeff H).coeff m) hcoeff
    rw [hq, map_mul]
    change D.P.eval₂ (Int.castRingHom R) θ * _ = 0
    rw [hθ, zero_mul]
  rw [map_toPolyCoeff] at hmap_θ
  rw [← eval_aeval_option θ z H, hmap_θ, map_zero]

private theorem ePoly_evalAt_eventually_eq (D : PrimitivePolynomial) {σ : Type}
    (F F' : EPoly D σ) (hEq : F.toE = F'.toE) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      ∀ z : σ → T.toPointedLocalField.carrier, F.evalAt T.theta z = F'.evalAt T.theta z := by
  have : CharZero D.NumberField := charZero_numberField D
  let H : MvPolynomial (Option σ) ℤ :=
    (F'.d : MvPolynomial (Option σ) ℤ) * F.G - (F.d : MvPolynomial (Option σ) ℤ) * F'.G
  have hH : MvPolynomial.aeval (Option.elim' (MvPolynomial.C D.gen) MvPolynomial.X) H = 0 := by
    have hd : (F.d : D.NumberField) ≠ 0 := Int.cast_ne_zero.mpr F.d_ne_zero
    have hd' : (F'.d : D.NumberField) ≠ 0 := Int.cast_ne_zero.mpr F'.d_ne_zero
    have hmul : MvPolynomial.C ((F.d : D.NumberField) * (F'.d : D.NumberField)) * F.toE =
        MvPolynomial.C ((F.d : D.NumberField) * (F'.d : D.NumberField)) * F'.toE :=
      congrArg (MvPolynomial.C ((F.d : D.NumberField) * (F'.d : D.NumberField)) * ·) hEq
    simp only [EPoly.toE, ← mul_assoc, ← map_mul] at hmul
    have hL : (F.d : D.NumberField) * (F'.d : D.NumberField) * (F.d : D.NumberField)⁻¹ =
        (F'.d : D.NumberField) := by
      rw [mul_right_comm, mul_inv_cancel₀ hd, one_mul]
    have hR : (F.d : D.NumberField) * (F'.d : D.NumberField) * (F'.d : D.NumberField)⁻¹ =
        (F.d : D.NumberField) := by
      rw [mul_assoc, mul_inv_cancel₀ hd', mul_one]
    rw [hL, hR] at hmul
    simp only [H, map_sub, map_mul, map_intCast]
    rw [← map_intCast (MvPolynomial.C : D.NumberField →+* MvPolynomial σ D.NumberField) F'.d,
      ← map_intCast (MvPolynomial.C : D.NumberField →+* MvPolynomial σ D.NumberField) F.d]
    exact sub_eq_zero.mpr hmul
  refine ⟨max F.d.natAbs F'.d.natAbs, fun T hT z => ?_⟩
  have hH0 := aeval_eq_zero_at_root D H hH T.theta T.root_eq z
  simp only [H, map_sub, map_mul, map_intCast] at hH0
  have hmul :
      (F'.d : T.toPointedLocalField.carrier) * MvPolynomial.aeval (Option.elim' T.theta z) F.G =
      (F.d : T.toPointedLocalField.carrier) * MvPolynomial.aeval (Option.elim' T.theta z) F'.G :=
    sub_eq_zero.mp hH0
  have hdL : (F.d : T.toPointedLocalField.carrier) ≠ 0 :=
    (intCast_unit_of_natAbs_lt F.d F.d_ne_zero T.toPointedLocalField
      (lt_of_le_of_lt (le_max_left _ _) hT)).1
  have hd'L : (F'.d : T.toPointedLocalField.carrier) ≠ 0 :=
    (intCast_unit_of_natAbs_lt F'.d F'.d_ne_zero T.toPointedLocalField
      (lt_of_le_of_lt (le_max_right _ _) hT)).1
  rw [EPoly.evalAt, EPoly.evalAt, div_eq_div_iff hdL hd'L,
    mul_comm _ (F'.d : T.toPointedLocalField.carrier),
    mul_comm _ (F.d : T.toPointedLocalField.carrier)]
  exact hmul

private theorem ePoly_evalAt_eq_eval_map (D : PrimitivePolynomial) {σ K : Type} [Field K]
    [CharZero K] (F : EPoly D σ) (θ : K) (hθ : D.P.eval₂ (Int.castRingHom K) θ = 0)
    (z : σ → K) :
    F.evalAt θ z =
      MvPolynomial.eval z
        (MvPolynomial.map ((D.rootsEquivAlgHom K ⟨θ, hθ⟩ : D.NumberField →ₐ[ℚ] K) :
          D.NumberField →+* K) F.toE) := by
  let ι : D.NumberField →ₐ[ℚ] K := D.rootsEquivAlgHom K ⟨θ, hθ⟩
  have hgen : ι D.gen = θ := D.rootsEquivAlgHom_apply_gen ⟨θ, hθ⟩
  have hG : MvPolynomial.eval z
      (MvPolynomial.map (ι : D.NumberField →+* K)
        (MvPolynomial.aeval (Option.elim' (MvPolynomial.C D.gen) MvPolynomial.X) F.G)) =
      MvPolynomial.aeval (Option.elim' θ z) F.G := by
    let f : MvPolynomial (Option σ) ℤ →+* K :=
      (MvPolynomial.eval z).comp ((MvPolynomial.map (ι : D.NumberField →+* K)).comp
        (MvPolynomial.aeval (Option.elim' (MvPolynomial.C D.gen) MvPolynomial.X)).toRingHom)
    let g : MvPolynomial (Option σ) ℤ →+* K :=
      (MvPolynomial.aeval (Option.elim' θ z)).toRingHom
    change f F.G = g F.G
    have hfg : f = g := by
      apply MvPolynomial.ringHom_ext'
      · exact RingHom.ext_int _ _
      · intro o
        cases o with
        | none => simp [f, g, hgen]
        | some i => simp [f, g]
    exact RingHom.congr_fun hfg F.G
  rw [EPoly.toE, map_mul, MvPolynomial.map_C, map_mul, MvPolynomial.eval_C]
  change F.evalAt θ z =
    ι ((F.d : D.NumberField)⁻¹) *
      MvPolynomial.eval z
        (MvPolynomial.map (ι : D.NumberField →+* K)
          (MvPolynomial.aeval (Option.elim' (MvPolynomial.C D.gen) MvPolynomial.X) F.G))
  rw [hG, map_inv₀, map_intCast, EPoly.evalAt, div_eq_mul_inv, mul_comm]

/-- **Polynomials with coefficients in `E`** (the encoding of Remark 6.1 (2) and (3)). -/
theorem ePolyFacts (D : PrimitivePolynomial) : EPolyFacts D :=
  ⟨ePoly_toE_surjective D, ePoly_evalAt_eventually_eq D, ePoly_evalAt_eq_eval_map D⟩

end SpecializingHK.PaperII.Section6
