import SpecializingHK.PaperIII.Section5.Hypotheses
import SpecializingHK.PaperIII.Section5.FieldAux
import SpecializingHK.PaperIII.Section5.Presentations
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Paper III, Section 5: statement `(*)` of Step 1 with a non-square

Under the assumption of Proposition 5.1 (2), Step 1 needs homomorphisms from finitely generated
subrings `R` of the residue field to finite fields of large characteristic that keep a given unit
`ū` a non-square. The proof in the paper uses the Lang–Weil estimate (fact (a)), the geometric
integrality of the fibres of a family (EGA IV₃ 9.7.7) and the Chebotarev density theorem in its
quadratic case (fact (b)).
-/

set_option autoImplicit false

noncomputable section

namespace SpecializingHK.PaperIII.Section5

/-- **Statement `(*)` of Step 1 with the condition on `ū`.** For a finitely generated subring `R` of
a field of characteristic `0` and a unit `ū` of `R` that is not a square in the fraction field of
`R`, and for every `N`, there is a ring homomorphism `χ` from `R` to a finite field of characteristic
greater than `N` such that `χ(ū)` is not a square. -/
def ResidueChoiceTwo : Prop :=
  ∀ {k : Type} [Field k] [CharZero k] (R : Subring k),
    (∃ s : Finset k, Subring.closure (s : Set k) = R) → ∀ u : R, IsUnit u →
    (∀ w ∈ Subfield.closure (R : Set k), w ^ 2 ≠ (u : k)) → ∀ N : ℕ,
      ∃ (F : Type) (_ : Field F) (_ : Finite F) (χ : R →+* F), N < ringChar F ∧ ¬ IsSquare (χ u)

open scoped NumberField TensorProduct
open MvPolynomial IntermediateField

private theorem exists_dimension {F : Type} [Field F] {n m : ℕ}
    (f : Fin m → MvPolynomial (Fin n) F) (hf : GeomIntegral f) :
    ∃ d : ℕ, ringKrullDim (MvPolynomial (Fin n) F ⧸ Ideal.span (Set.range f)) = d := by
  let I := Ideal.span (Set.range f)
  let J := Ideal.span (Set.range fun j => map (algebraMap F (AlgebraicClosure F)) (f j))
  have hmap : I.map (map (algebraMap F (AlgebraicClosure F))) = J := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  have hI : I ≠ ⊤ := by
    intro h
    exact hf.ne_top (show J = ⊤ by rw [← hmap, h, Ideal.map_top])
  let : Nontrivial (MvPolynomial (Fin n) F ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  let D := ringKrullDim (MvPolynomial (Fin n) F ⧸ I)
  have hD₀ : 0 ≤ D := ringKrullDim_nonneg_of_nontrivial
  have hDₙ : D ≤ (n : WithBot ℕ∞) := by
    simpa [ringKrullDim_eq_zero_of_field] using ringKrullDim_quotient_le I
  cases hD : D with
  | bot => simp [hD] at hD₀
  | coe e =>
    cases e with
    | top =>
      rw [hD] at hDₙ
      exact ((WithBot.coe_le_coe.mp hDₙ).not_gt (ENat.natCast_lt_top n)).elim
    | coe d => exact ⟨d, hD⟩

-- For a fixed system, reduction can only shrink the support of each equation.
private theorem langWeil_bounds (hLW : LangWeil)
    {A : Type} [CommRing A] {n m : ℕ} (f : Fin m → MvPolynomial (Fin n) A) :
    ∃ B : ℕ, ∀ {F : Type} [Field F] [Finite F] (ψ : A →+* F),
      let fRed := fun j => map ψ (f j)
      let q : ℝ := Nat.card F
      B < Nat.card F → GeomIntegral fRed →
      ∃ d : ℕ, (3 / 4 : ℝ) * q ^ d ≤ Nat.card (zeroSet fRed) ∧
        (Nat.card (zeroSet fRed) : ℝ) ≤ (5 / 4 : ℝ) * q ^ d := by
  classical
  let D := Finset.univ.sup fun j => (f j).totalDegree
  obtain ⟨C, hC⟩ := hLW n m D
  obtain ⟨B, hB⟩ := exists_nat_gt ((4 * max C 0) ^ 2)
  refine ⟨B, ?_⟩
  intro F _ _ ψ fRed q hq hf
  obtain ⟨d, hd⟩ := exists_dimension fRed hf
  have hdeg (j : Fin m) : (fRed j).totalDegree ≤ D := by
    have hm : (map ψ (f j)).totalDegree ≤ (f j).totalDegree := by
      unfold totalDegree
      exact Finset.sup_mono (support_map_subset ψ (f j))
    exact hm.trans
      (Finset.le_sup (f := fun j => (f j).totalDegree) (Finset.mem_univ j))
  have h := hC F fRed hdeg hf d hd
  have hq₀ : 0 < q := by
    change (0 : ℝ) < (Nat.card F : ℝ)
    exact_mod_cast (Nat.card_pos (α := F))
  have hsq : (4 * max C 0) ^ 2 < q := hB.trans (by
    change (B : ℝ) < (Nat.card F : ℝ)
    exact_mod_cast hq)
  have hsqrt : 0 < √q := Real.sqrt_pos.2 hq₀
  have hlarge : 4 * max C 0 < √q := Real.lt_sqrt_of_sq_lt hsq
  have hC' : C / √q ≤ 1 / 4 := by
    apply (div_le_iff₀ hsqrt).2
    linarith [le_max_left C 0]
  change |(Nat.card (zeroSet fRed) : ℝ) - q ^ d| ≤ C * q ^ ((d : ℝ) - 1 / 2) at h
  rw [Real.rpow_sub hq₀, Real.rpow_natCast, ← Real.sqrt_eq_rpow] at h
  have herr : |(Nat.card (zeroSet fRed) : ℝ) - q ^ d| ≤ (1 / 4 : ℝ) * q ^ d := by
    calc
      _ ≤ (C / √q) * q ^ d := by simpa only [div_mul_eq_mul_div, mul_div_assoc] using h
      _ ≤ _ := mul_le_mul_of_nonneg_right hC' (pow_nonneg hq₀.le _)
  obtain ⟨hl, hu⟩ := abs_le.mp herr
  exact ⟨d, by linarith, by linarith⟩

private def residueEquiv {K : Type} [Field K] [NumberField K]
    (P : Ideal (𝓞 K)) [P.IsMaximal] : (𝓞 K ⧸ P) ≃+* P.ResidueField :=
  RingEquiv.ofBijective _ P.bijective_algebraMap_quotient_residueField

private theorem finite_residue {K : Type} [Field K] [NumberField K]
    (P : Ideal (𝓞 K)) [P.IsMaximal] : Finite P.ResidueField := by
  have : Finite (𝓞 K ⧸ P) :=
    Ring.HasFiniteQuotients.finiteQuotient (Ideal.IsMaximal.ne_bot_of_isIntegral_int P)
  exact Finite.of_equiv _ (residueEquiv P).toEquiv

private theorem infinite_maximal_ideals (K : Type) [Field K] [NumberField K] :
    {P : Ideal (𝓞 K) | P.IsMaximal}.Infinite := by
  classical
  have liftPrime (p : {p : ℕ // p.Prime}) :
      ∃ (P : Ideal (𝓞 K)) (_ : P.IsMaximal), ringChar P.ResidueField = p.val := by
    have hp : Prime (p.val : ℤ) := Nat.prime_iff_prime_int.mp p.property
    obtain ⟨P, hP, hI, _⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm hp
      (⊥ : Ideal (𝓞 K)) (by simp)
    let := hP
    have hmem : (p.val : 𝓞 K) ∈ P := by
      have h : (p.val : ℤ) ∈ P.under ℤ := hI.symm ▸ Ideal.subset_span (Set.mem_singleton _)
      simpa only [Ideal.under_def, Ideal.mem_comap, map_natCast] using h
    have hzero : (p.val : P.ResidueField) = 0 := by
      rw [← map_natCast (algebraMap (𝓞 K) P.ResidueField)]
      exact RingHom.mem_ker.mp (P.ker_algebraMap_residueField.symm ▸ hmem)
    exact ⟨P, hP, CharP.ringChar_of_prime_eq_zero p.property hzero⟩
  choose P hP hchar using liftPrime
  let char (Q : {P : Ideal (𝓞 K) // P.IsMaximal}) : ℕ :=
    let := Q.property
    ringChar Q.val.ResidueField
  have hinj : Function.Injective (fun p => (⟨P p, hP p⟩ : {P : Ideal (𝓞 K) // P.IsMaximal})) := by
    intro p q h
    exact Subtype.ext ((hchar p).symm.trans ((congrArg char h).trans (hchar q)))
  let : Infinite {p : ℕ // p.Prime} := Nat.infinite_setOfPred_prime.to_subtype
  exact Set.infinite_coe_iff.mp (Infinite.of_injective _ hinj)

private theorem choose_residue_prime {K : Type} [Field K] [NumberField K]
    {T : Set (Ideal (𝓞 K))} (hT : T.Infinite) (hmax : ∀ P ∈ T, P.IsMaximal)
    (S : Finset (Ideal (𝓞 K))) (B N : ℕ) :
    ∃ (P : Ideal (𝓞 K)) (_ : P.IsMaximal),
      P ∈ T ∧ P ∉ S ∧ B < Nat.card P.ResidueField ∧ N < ringChar P.ResidueField := by
  classical
  -- Every residue characteristic at most N divides N!.
  let a : 𝓞 K := (N.factorial : ℕ)
  have ha : a ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hbad := (S.finite_toSet.union (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) B)).union
    (Ring.HasFiniteQuotients.finite_setOfPred_mem a ha)
  obtain ⟨P, hPT, hP⟩ := hT.exists_notMem_finite hbad
  let := hmax P hPT
  let := finite_residue P
  have hnorm : Ideal.absNorm P = Nat.card P.ResidueField :=
    Nat.card_congr (residueEquiv P).toEquiv
  refine ⟨P, ‹P.IsMaximal›, hPT, fun h => hP (Or.inl (Or.inl h)), ?_, ?_⟩
  · rw [← hnorm]
    exact lt_of_not_ge fun h => hP (Or.inl (Or.inr h))
  · apply lt_of_not_ge
    intro h
    have hdvd := Nat.dvd_factorial
      (Nat.pos_of_ne_zero (CharP.ringChar_ne_zero_of_finite (R := P.ResidueField))) h
    have hz : (N.factorial : P.ResidueField) = 0 := (ringChar.spec _ _).2 hdvd
    apply hP
    right
    rw [← P.ker_algebraMap_residueField]
    exact RingHom.mem_ker.mpr (by simpa only [a, map_natCast] using hz)

private def doubleCover {A : Type} [CommRing A] {n m : ℕ}
    (f : Fin m → MvPolynomial (Fin n) A) (U : MvPolynomial (Fin n) A) :
    Fin (m + 1) → MvPolynomial (Fin (n + 1)) A :=
  Fin.snoc (fun j => rename Fin.castSucc (f j))
    (X (Fin.last n) ^ 2 - rename Fin.castSucc U)

private def zeroSet_doubleCover {A F : Type} [CommRing A] [Field F] {n m : ℕ}
    (ψ : A →+* F) (f : Fin m → MvPolynomial (Fin n) A) (U : MvPolynomial (Fin n) A) :
    zeroSet (fun j => map ψ (doubleCover f U j)) ≃
      Σ x : zeroSet (fun j => map ψ (f j)), {z : F // z ^ 2 = eval₂ ψ x.val U} := by
  have heval (x : Fin (n + 1) → F) :
      (∀ j, eval₂ ψ x (doubleCover f U j) = 0) ↔
        (∀ j, eval₂ ψ ((x ∘ Fin.castSucc)) (f j) = 0) ∧
          x (Fin.last n) ^ 2 = eval₂ ψ ((x ∘ Fin.castSucc)) U := by
    constructor
    · intro h
      refine ⟨fun j => ?_, ?_⟩
      · simpa only [doubleCover, Fin.snoc_castSucc, eval₂_rename] using h j.castSucc
      · simpa only [doubleCover, Fin.snoc_last, map_sub, map_pow, coe_eval₂Hom,
          eval₂_sub, eval₂_pow, eval₂_X, eval₂_rename, sub_eq_zero] using h (Fin.last m)
    · rintro ⟨hf, hU⟩ j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa only [doubleCover, Fin.snoc_last, eval₂_sub, eval₂_pow, eval₂_X,
          eval₂_rename, sub_eq_zero] using hU
      · simpa only [doubleCover, Fin.snoc_castSucc, eval₂_rename] using hf i
  refine
    { toFun := fun x =>
        let h := (heval x.val).mp (fun j => by simpa only [eval_map] using x.property j)
        ⟨⟨x.val ∘ Fin.castSucc, fun j => by simpa only [eval_map] using h.1 j⟩, ⟨_, h.2⟩⟩
      invFun := fun x =>
        ⟨Fin.snoc x.1.val x.2.val, fun j => by
          rw [eval_map]
          apply (heval _).mpr _ j
          simpa only [Fin.snoc_comp_castSucc, Fin.snoc_last, ← eval_map] using
            And.intro x.1.property x.2.property⟩
      left_inv := fun x => Subtype.ext (Fin.snoc_init_self x.val)
      right_inv := ?_ }
  rintro ⟨⟨x, hx⟩, z, hz⟩
  apply Sigma.ext
  · exact Subtype.ext Fin.snoc_comp_castSucc
  · apply (Subtype.heq_iff_coe_eq (fun a => by
        change a ^ 2 = eval₂ ψ (Fin.snoc x z ∘ Fin.castSucc) U ↔ a ^ 2 = eval₂ ψ x U
        rw [Fin.snoc_comp_castSucc])).2
    change @Fin.snoc n (fun _ => F) x z (Fin.last n) = z
    simp only [Fin.snoc_last]

private theorem exists_nonsquare_of_doubleCover
    {F V W : Type} [Field F] [Finite V] [Finite W] {q : ℝ} (hq : 4 < q)
    {d e : ℕ} (hV : (3 / 4 : ℝ) * q ^ d ≤ Nat.card V)
    (hV' : (Nat.card V : ℝ) ≤ (5 / 4 : ℝ) * q ^ d)
    (hW : (3 / 4 : ℝ) * q ^ e ≤ Nat.card W)
    (hW' : (Nat.card W : ℝ) ≤ (5 / 4 : ℝ) * q ^ e)
    (a : V → F) (ha : ∀ x, a x ≠ 0) (h₂ : (2 : F) ≠ 0)
    (cover : W ≃ Σ x : V, {z : F // z ^ 2 = a x}) : ∃ x, ¬ IsSquare (a x) := by
  classical
  let Sq := {x : V // IsSquare (a x)}
  choose r hr using fun x : Sq => x.property.exists_sq
  have hrne (x : Sq) : r x ≠ 0 := by
    intro h
    exact ha x (by simp [hr x, h])
  have hneg (x : Sq) : r x ≠ -r x := by
    intro h
    have hz : 2 * r x = 0 := by rw [two_mul, ← eq_neg_iff_add_eq_zero]; exact h
    exact (mul_ne_zero h₂ (hrne x)) hz
  let pair (x : Sq) : Bool → {z : F // z ^ 2 = a x}
    | false => ⟨r x, (hr x).symm⟩
    | true => ⟨-r x, by simp [hr x]⟩
  have hpair (x : Sq) : Function.Bijective (pair x) := by
    constructor
    · intro b c h
      cases b <;> cases c
      · rfl
      · exact (hneg x (congrArg Subtype.val h)).elim
      · exact (hneg x (congrArg Subtype.val h).symm).elim
      · rfl
    · intro z
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (z.property.trans (hr x)) with h | h
      · exact ⟨false, Subtype.ext h.symm⟩
      · exact ⟨true, Subtype.ext h.symm⟩
  let sqCover := (Equiv.sigmaSubtypeEquivOfSubset (fun x => {z : F // z ^ 2 = a x})
    (fun x => IsSquare (a x)) (fun x z => (isSquare_iff_exists_sq (a x)).mpr ⟨z, z.property.symm⟩)).symm
  let equiv := cover.trans (sqCover.trans
    ((Equiv.sigmaCongrRight fun x : Sq => (Equiv.ofBijective _ (hpair x)).symm).trans
      (Equiv.sigmaEquivProd Sq Bool)))
  have hcard : Nat.card W = 2 * Nat.card Sq := by
    rw [Nat.card_congr equiv, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool),
      Fintype.card_bool, Nat.mul_comm]
  have hcard' : (Nat.card W : ℝ) = 2 * (Nat.card Sq : ℝ) := by exact_mod_cast hcard
  have hsle : (Nat.card Sq : ℝ) ≤ Nat.card V := by
    exact_mod_cast Nat.card_le_card_of_injective (Subtype.val : Sq → V) Subtype.val_injective
  have hq₀ : 0 < q := by linarith
  have hd : 0 < q ^ d := pow_pos hq₀ _
  -- A larger dimension for the cover would force more than two points per base point.
  have hed : e ≤ d := by
    by_contra! h
    have hpow : q ^ (d + 1) ≤ q ^ e :=
      pow_le_pow_right₀ (by linarith) (by omega)
    rw [pow_succ] at hpow
    have hlarge : 4 * q ^ d < q ^ d * q := by nlinarith
    linarith
  have hpow : q ^ e ≤ q ^ d := pow_le_pow_right₀ (by linarith) hed
  have hstrict : (Nat.card Sq : ℝ) < Nat.card V := by linarith
  by_contra! hall
  have hle : (Nat.card V : ℝ) ≤ Nat.card Sq := by
    exact_mod_cast Nat.card_le_card_of_injective (fun x : V => (⟨x, hall x⟩ : Sq))
      (fun _ _ h => congrArg Subtype.val h)
  exact (not_lt_of_ge hle) hstrict

private theorem regular_adjoin {Ω : Type} [Field Ω] [CharZero Ω]
    (K : Subfield Ω) [NumberField K] {n : ℕ} (t : Fin n → Ω)
    (h : ∀ y ∈ adjoin K (Set.range t), IsAlgebraic ℚ y → y ∈ K) :
    IsDomain (adjoin K (Set.range t) ⊗[K] AlgebraicClosure K) := by
  apply isDomain_tensorProduct_algebraicClosure
  intro x hx
  have hx' := (hx.algHom (adjoin K (Set.range t)).val).restrictScalars ℚ
  exact ⟨⟨x.val, h x.val x.property hx'⟩, Subtype.ext rfl⟩

private theorem adjoin_le_subfield {Ω : Type} [Field Ω]
    {K L : Subfield Ω} (hKL : K ≤ L) {s : Set Ω} (hs : s ⊆ L) :
    (adjoin K s).toSubfield ≤ L :=
  Subfield.closure_le.mpr (Set.union_subset (fun _ ⟨a, ha⟩ => ha ▸ hKL a.property) hs)

private theorem integral_square_factor {Ω : Type} [Field Ω] [CharZero Ω]
    {K L : Subfield Ω} [NumberField K]
    {c : K} {w u : Ω} (hw : w ∈ L) (hw₀ : w ≠ 0) (hu : u = (c : Ω) * w ^ 2) :
    ∃ (a : 𝓞 K) (v : Ω), v ∈ L ∧ v ≠ 0 ∧ u = intIncl K a * v ^ 2 := by
  have hc : IsAlgebraic ℤ c := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr
    ((NumberField.isAlgebraic K).isAlgebraic c)
  obtain ⟨d, a, hd, ha⟩ := hc.exists_nsmul_eq (𝓞 K)
  have ha' : (d : Ω) * (c : Ω) = intIncl K a := by
    change (d : Ω) * K.subtype c = K.subtype (algebraMap (𝓞 K) K a)
    simpa only [nsmul_eq_mul, map_mul, map_natCast] using congrArg K.subtype ha
  have hdΩ : (d : Ω) ≠ 0 := Nat.cast_ne_zero.mpr hd
  refine ⟨a * (d : 𝓞 K), w / (d : Ω), L.div_mem hw (natCast_mem L d), div_ne_zero hw₀ hdΩ, ?_⟩
  rw [map_mul, map_natCast, ← ha', hu, div_pow]
  field_simp

private theorem exists_polynomial {Ω : Type} [Field Ω] [CharZero Ω]
    (K : Subfield Ω) [NumberField K] {n : ℕ} (t : Fin n → Ω)
    {u : Ω} (hu : u ∈ Subring.closure (Set.range t)) :
    ∃ U : MvPolynomial (Fin n) (𝓞 K), eval₂ (intIncl K) t U = u := by
  have hu' : u ∈ (aeval t : MvPolynomial (Fin n) ℤ →ₐ[ℤ] Ω).range := by
    rwa [aeval_range, Algebra.adjoin_int]
  obtain ⟨U, hU⟩ := hu'
  refine ⟨map (Int.castRingHom (𝓞 K)) U, ?_⟩
  change eval₂Hom (intIncl K) t (map (Int.castRingHom (𝓞 K)) U) = u
  have hc : (intIncl K).comp (Int.castRingHom (𝓞 K)) = algebraMap ℤ Ω :=
    Subsingleton.elim _ _
  rw [eval₂Hom_map_hom, hc]
  exact hU

private theorem point_evaluates_polynomial {Ω F : Type} [Field Ω] [CharZero Ω] [Field F]
    (K : Subfield Ω) [NumberField K] {n : ℕ} (t : Fin n → Ω) (ψ : 𝓞 K →+* F)
    (x : Fin n → F)
    (χ : Subring.closure (Set.range (intIncl K) ∪ Set.range t) →+* F)
    (hχ₀ : ∀ c : 𝓞 K, χ ⟨intIncl K c, Subring.subset_closure (Or.inl ⟨c, rfl⟩)⟩ = ψ c)
    (hχt : ∀ i, χ ⟨t i, Subring.subset_closure (Or.inr ⟨i, rfl⟩)⟩ = x i)
    (U : MvPolynomial (Fin n) (𝓞 K))
    (v : Subring.closure (Set.range (intIncl K) ∪ Set.range t))
    (hv : eval₂ (intIncl K) t U = v.val) : eval₂ ψ x U = χ v := by
  let P := Subring.closure (Set.range (intIncl K) ∪ Set.range t)
  let c : 𝓞 K →+* P := (intIncl K).codRestrict P
    (fun a => Subring.subset_closure (Or.inl ⟨a, rfl⟩))
  let y : Fin n → P := fun i => ⟨t i, Subring.subset_closure (Or.inr ⟨i, rfl⟩)⟩
  have hval : eval₂ c y U = v := by
    apply Subtype.ext
    change P.subtype (eval₂ c y U) = v.val
    rw [hom_eval₂]
    exact hv
  have hc : χ.comp c = ψ := RingHom.ext hχ₀
  rw [← hval, hom_eval₂, hc, show (fun i => χ (y i)) = x from funext hχt]

private theorem constant_case (hLW : LangWeil) (hEGA : GeometricIntegralityOfFibres)
    (hC : ChebotarevQuadratic) {Ω : Type} [Field Ω] [CharZero Ω]
    (K : Subfield Ω) [NumberField K] {n : ℕ} (t : Fin n → Ω)
    (R : Subring Ω) (hR : R ≤ Subring.closure (Set.range (intIncl K) ∪ Set.range t))
    (u : R) (hu : ∀ w ∈ adjoin K (Set.range t), w ^ 2 ≠ (u : Ω))
    (hreg : IsDomain (adjoin K (Set.range t) ⊗[K] AlgebraicClosure K))
    (c : 𝓞 K) (v vInv : Subring.closure (Set.range (intIncl K) ∪ Set.range t))
    (hv : v * vInv = 1) (heq : (u : Ω) = intIncl K c * (v : Ω) ^ 2)
    (hv' : (v : Ω) ∈ adjoin K (Set.range t)) (N : ℕ) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (χ : R →+* F), N < ringChar F ∧ ¬ IsSquare (χ u) := by
  have hcs : ¬ IsSquare (algebraMap (𝓞 K) K c) := by
    intro hc
    obtain ⟨z, hz⟩ := hc.exists_sq
    have hz' := congrArg K.subtype hz
    apply hu ((z : Ω) * (v : Ω))
      ((adjoin K (Set.range t)).mul_mem ((adjoin K (Set.range t)).algebraMap_mem z) hv')
    rw [mul_pow, heq]
    exact congrArg (fun a : Ω => a * (v : Ω) ^ 2) ((map_pow K.subtype z 2).symm.trans hz'.symm)
  obtain ⟨m, f, hf₀, hker⟩ := exists_kernel_generators K t
  obtain ⟨S, hS⟩ := hEGA K n m f (geomIntegral_of_kernel K t f hf₀ hker hreg)
  obtain ⟨B, hB⟩ := langWeil_bounds hLW f
  obtain ⟨P, hP, hPc, hPS, hq, hp⟩ :=
    choose_residue_prime (hC K c hcs) (fun _ h => h.1) S B N
  let := hP
  let := finite_residue P
  let ψ := algebraMap (𝓞 K) P.ResidueField
  obtain ⟨d, hqV, _⟩ := hB ψ hq (hS P hPS)
  have hcard : 0 < (Nat.card (zeroSet (fun j => map ψ (f j))) : ℝ) :=
    (mul_pos (by norm_num) (pow_pos (by exact_mod_cast Nat.card_pos (α := P.ResidueField)) _)).trans_le hqV
  have hcardNat : 0 < Nat.card (zeroSet (fun j => map ψ (f j))) := by exact_mod_cast hcard
  have hnonempty := (Nat.card_pos_iff.mp hcardNat).1
  obtain ⟨x⟩ := hnonempty
  obtain ⟨χ, hχ₀, _⟩ := exists_ringHom_of_zero K t f hker ψ x.val
    (fun j => by simpa only [eval_map] using x.property j)
  let χR := χ.comp (Subring.inclusion hR)
  have hχv : χ v ≠ 0 := IsUnit.ne_zero ((IsUnit.of_mul_eq_one vInv hv).map χ)
  have hχu : χR u = ψ c * χ v ^ 2 := by
    let c' : Subring.closure (Set.range (intIncl K) ∪ Set.range t) :=
      ⟨_, Subring.subset_closure (Or.inl ⟨c, rfl⟩)⟩
    have h : Subring.inclusion hR u = c' * v ^ 2 := Subtype.ext heq
    change χ (Subring.inclusion hR u) = _
    rw [h, map_mul, map_pow, hχ₀]
  have hψc : ¬ IsSquare (ψ c) := by
    intro hc
    apply hPc.2
    have h : residueEquiv P (Ideal.Quotient.mk P c) = ψ c :=
      P.algebraMap_quotient_residueField_mk c
    rw [← h] at hc
    simpa using hc.map (residueEquiv P).symm
  refine ⟨P.ResidueField, inferInstance, inferInstance, χR, hp, fun hs => hψc ?_⟩
  obtain ⟨z, hz⟩ := hs.exists_sq
  rw [hχu] at hz
  refine (isSquare_iff_exists_sq _).2 ⟨z / χ v, ?_⟩
  rw [div_pow, ← hz, mul_div_cancel_right₀ _ (pow_ne_zero _ hχv)]

private theorem cover_case (hLW : LangWeil) (hEGA : GeometricIntegralityOfFibres)
    {Ω : Type} [Field Ω] [CharZero Ω]
    (K : Subfield Ω) [NumberField K] {n : ℕ} (t : Fin n → Ω)
    (R : Subring Ω) (hR : R = Subring.closure (Set.range t))
    (u : R) (huUnit : IsUnit u) (hu : ∀ w ∈ adjoin K (Set.range t), w ^ 2 ≠ (u : Ω))
    (hreg : IsDomain (adjoin K (Set.range t) ⊗[K] AlgebraicClosure K))
    (r : Ω) (hr : r ^ 2 = (u : Ω))
    (hreg' : IsDomain (adjoin K (Set.range (Fin.snoc t r)) ⊗[K] AlgebraicClosure K))
    (N : ℕ) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (χ : R →+* F), N < ringChar F ∧ ¬ IsSquare (χ u) := by
  classical
  obtain ⟨m, f, hf₀, hker⟩ := exists_kernel_generators K t
  obtain ⟨U, hU⟩ := exists_polynomial K t (u := u.val) (show u.val ∈ Subring.closure (Set.range t) by
    rw [← hR]
    exact u.property)
  let g := doubleCover f U
  obtain ⟨hg₀, hgker⟩ := kernel_doubleCover K t f hf₀ hker U
    (fun w hw => by rw [hU]; exact hu w hw) r (hr.trans hU.symm)
  obtain ⟨S, hS⟩ := hEGA K n m f (geomIntegral_of_kernel K t f hf₀ hker hreg)
  obtain ⟨S', hS'⟩ := hEGA K (n + 1) (m + 1) g
    (geomIntegral_of_kernel K (Fin.snoc t r) g hg₀ hgker hreg')
  obtain ⟨B, hB⟩ := langWeil_bounds hLW f
  obtain ⟨B', hB'⟩ := langWeil_bounds hLW g
  obtain ⟨P, hP, _, hPS, hq, hp⟩ := choose_residue_prime (infinite_maximal_ideals K)
    (fun _ h => h) (S ∪ S') (max 4 (max B B')) (max N 2)
  let := hP
  let := finite_residue P
  let ψ := algebraMap (𝓞 K) P.ResidueField
  have hvInt := hS P (fun h => hPS (Finset.mem_union_left _ h))
  have hwInt := hS' P (fun h => hPS (Finset.mem_union_right _ h))
  obtain ⟨d, hd, hd'⟩ := hB ψ (by omega) hvInt
  obtain ⟨e, he, he'⟩ := hB' ψ (by omega) hwInt
  have hle : R ≤ Subring.closure (Set.range (intIncl K) ∪ Set.range t) := by
    rw [hR]
    exact Subring.closure_mono Set.subset_union_right
  have hpoint (x : zeroSet (fun j => map ψ (f j))) :
      ∃ χ : R →+* P.ResidueField, eval₂ ψ x.val U = χ u := by
    obtain ⟨χ, hχ₀, hχt⟩ := exists_ringHom_of_zero K t f hker ψ x.val
      (fun j => by simpa only [eval_map] using x.property j)
    exact ⟨χ.comp (Subring.inclusion hle),
      point_evaluates_polynomial K t ψ x.val χ hχ₀ hχt U (Subring.inclusion hle u) hU⟩
  have hnonzero (x : zeroSet (fun j => map ψ (f j))) : eval₂ ψ x.val U ≠ 0 := by
    obtain ⟨χ, hχ⟩ := hpoint x
    rw [hχ]
    exact (huUnit.map χ).ne_zero
  have hp₂ : (2 : P.ResidueField) ≠ 0 := by
    intro hz
    have hh : ringChar P.ResidueField ∣ 2 := ringChar.dvd hz
    have hle' := Nat.le_of_dvd (by decide : 0 < 2) hh
    omega
  have hq₄ : (4 : ℝ) < Nat.card P.ResidueField := by
    exact_mod_cast (by omega : 4 < Nat.card P.ResidueField)
  obtain ⟨x, hx⟩ := exists_nonsquare_of_doubleCover hq₄ hd hd' he he' _ hnonzero hp₂
    (zeroSet_doubleCover ψ f U)
  obtain ⟨χ, hχ⟩ := hpoint x
  exact ⟨P.ResidueField, inferInstance, inferInstance, χ, by omega, hχ ▸ hx⟩

private theorem residueChoiceTwo_algClosed (hLW : LangWeil)
    (hEGA : GeometricIntegralityOfFibres) (hC : ChebotarevQuadratic)
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] {n : ℕ} (s : Fin n → Ω)
    (R : Subring Ω) (hR : R = Subring.closure (Set.range s)) (u : R) (huUnit : IsUnit u)
    (hu : ∀ w ∈ Subfield.closure (R : Set Ω), w ^ 2 ≠ (u : Ω)) (N : ℕ) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (χ : R →+* F), N < ringChar F ∧ ¬ IsSquare (χ u) := by
  classical
  let E := adjoin ℚ (Set.range s)
  have hE : E.toSubfield = Subfield.closure (R : Set Ω) := by
    rw [hR]
    apply le_antisymm
    · apply Subfield.closure_le.mpr
      rintro x (⟨q, rfl⟩ | hx)
      · exact SubfieldClass.ratCast_mem (Subfield.closure _) q
      · exact Subfield.subset_closure (Subring.subset_closure hx)
    · apply Subfield.closure_le.mpr
      exact Subring.closure_le.mpr (subset_adjoin ℚ _)
  let sE : Fin n → E := fun i => ⟨s i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  let T := Finset.univ.image sE
  have hT : (T : Set E) = Set.range sE := by simp [T]
  have hTtop : adjoin ℚ (T : Set E) = ⊤ := by
    apply (IntermediateField.map_injective E.val)
    have himage : E.val '' (T : Set E) = Set.range s := by
      rw [hT, ← Set.range_comp]
      rfl
    rw [adjoin_map, himage, ← AlgHom.fieldRange_eq_map]
    exact E.fieldRange_val.symm
  let K := algebraicClosure ℚ E
  let k₀ : Subfield Ω := (K.map E.val).toSubfield
  let : FiniteDimensional ℚ K := finiteDimensional_algebraicClosure_of_fg T hTtop
  let : NumberField K := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : NumberField k₀ := NumberField.of_ringEquiv K k₀ (K.equivMap E.val).toRingEquiv
  have hk₀E : k₀ ≤ E.toSubfield := fun x ⟨a, _, ha⟩ => ha ▸ a.property
  have hk₀ (x : E) (hx : IsAlgebraic K x) : x ∈ K.toSubfield :=
    mem_algebraicClosure_iff.mpr (hx.restrictScalars ℚ)
  have hclosed (y : Ω) (hy : y ∈ E) (hyalg : IsAlgebraic ℚ y) : y ∈ k₀ := by
    let yE : E := ⟨y, hy⟩
    have : IsAlgebraic ℚ yE :=
      (isAlgebraic_algebraMap_iff E.val.injective).mp hyalg
    exact ⟨yE, mem_algebraicClosure_iff.mpr this, rfl⟩
  have hadjoin : (adjoin k₀ (Set.range s)).toSubfield ≤ E.toSubfield :=
    adjoin_le_subfield hk₀E (subset_adjoin ℚ _)
  let uE : E := ⟨u.val, show u.val ∈ E.toSubfield by
    rw [hE]
    exact Subfield.subset_closure u.property⟩
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq u.val zero_lt_two
  let E' := adjoin E {r}
  let r' : E' := AdjoinSimple.gen E r
  have hr' : r' ^ 2 = algebraMap E E' uE := Subtype.ext hr
  have hE'gen : Algebra.adjoin E {r'} = ⊤ := by
    have hmap := adjoin_map (F := E) {r'} E'.val
    rw [Set.image_singleton] at hmap
    have hrAlg : IsAlgebraic E r' := by
      refine ⟨Polynomial.X ^ 2 - Polynomial.C uE, ?_, ?_⟩
      · exact (Polynomial.monic_X_pow_sub_C uE (by decide : 2 ≠ 0)).ne_zero
      · simp [hr']
    apply Algebra.adjoin_eq_top_of_primitive_element hrAlg
    apply IntermediateField.map_injective E'.val
    rw [hmap, ← AlgHom.fieldRange_eq_map]
    exact E'.fieldRange_val.symm
  have huE (x : Ω) (hx : x ∈ E) : x ^ 2 ≠ u.val :=
    hu x (show x ∈ Subfield.closure (R : Set Ω) by
      rw [← hE]
      exact hx)
  have hns (w : E) : w ^ 2 ≠ uE :=
    fun hw => huE w.val w.property (congrArg Subtype.val hw)
  rcases quadratic_dichotomy K.toSubfield hk₀ uE hns r' hr' hE'gen with h | h
  · obtain ⟨c, hc, w, hw, heq⟩ := h
    let c₀ : k₀ := ⟨(c : Ω), c, hc, rfl⟩
    have hw₀ : (w : Ω) ≠ 0 := E.val.injective.ne hw
    have huFactor : u.val = (c₀ : Ω) * (w : Ω) ^ 2 := congrArg Subtype.val heq
    obtain ⟨a, v, hvE, hv₀, hv⟩ :=
      integral_square_factor (L := E.toSubfield) w.property hw₀ huFactor
    let t : Fin (n + 1 + 1) → Ω := Fin.snoc (Fin.snoc s v) (v⁻¹)
    have ht : Set.range t = insert v⁻¹ (insert v (Set.range s)) := by simp [t, Fin.range_snoc]
    have hle : (adjoin k₀ (Set.range t)).toSubfield ≤ E.toSubfield := by
      apply adjoin_le_subfield hk₀E
      rw [ht]
      exact Set.insert_subset (E.inv_mem hvE) (Set.insert_subset hvE (subset_adjoin ℚ _))
    have hR' : R ≤ Subring.closure (Set.range (intIncl k₀) ∪ Set.range t) := by
      rw [hR]
      apply Subring.closure_le.mpr
      intro x hx
      apply Subring.subset_closure
      right
      rw [ht]
      exact Or.inr (Or.inr hx)
    have hvT : v ∈ Set.range t := by rw [ht]; simp
    have hvInvT : v⁻¹ ∈ Set.range t := by rw [ht]; simp
    let v' : Subring.closure (Set.range (intIncl k₀) ∪ Set.range t) :=
      ⟨v, Subring.subset_closure (Or.inr hvT)⟩
    let vInv : Subring.closure (Set.range (intIncl k₀) ∪ Set.range t) :=
      ⟨v⁻¹, Subring.subset_closure (Or.inr hvInvT)⟩
    exact constant_case hLW hEGA hC k₀ t R hR' u (fun x hx => huE x (hle hx))
      (regular_adjoin k₀ t fun y hy => hclosed y (hle hy)) a v' vInv
      (Subtype.ext (mul_inv_cancel₀ hv₀)) hv (subset_adjoin k₀ _ hvT) N
  · have hle : (adjoin k₀ (Set.range (Fin.snoc s r))).toSubfield ≤ E'.toSubfield := by
      have hEE' : E.toSubfield ≤ E'.toSubfield := fun x hx =>
        E'.set_range_subset ⟨⟨x, hx⟩, rfl⟩
      apply adjoin_le_subfield (hk₀E.trans hEE')
      rw [Fin.range_snoc]
      exact Set.insert_subset r'.property (fun _ hx => hEE' (subset_adjoin ℚ _ hx))
    have hclosed' (y : Ω) (hy : y ∈ E') (hyalg : IsAlgebraic ℚ y) : y ∈ k₀ := by
      let y' : E' := ⟨y, hy⟩
      have hyQ : IsAlgebraic ℚ y' :=
        (isAlgebraic_algebraMap_iff E'.val.injective).mp hyalg
      obtain ⟨c, hc, heq⟩ := h y' (hyQ.tower_top K)
      exact ⟨c, hc, (congrArg Subtype.val heq).symm⟩
    exact cover_case hLW hEGA k₀ s R hR u huUnit (fun x hx => huE x (hadjoin hx))
      (regular_adjoin k₀ s fun y hy => hclosed y (hadjoin hy)) r hr
      (regular_adjoin k₀ (Fin.snoc s r) fun y hy => hclosed' y (hle hy)) N

/-- **Statement `(*)` of Step 1** (the proof in the paper), from facts (a) and (b) and EGA IV₃,
Théorème 9.7.7. -/
theorem residueChoiceTwo (hLW : LangWeil) (hEGA : GeometricIntegralityOfFibres)
    (hC : ChebotarevQuadratic) : ResidueChoiceTwo := by
  classical
  intro k _ _ R ⟨S, hS⟩ u huUnit hu N
  let Ω := AlgebraicClosure k
  let ι : k →+* Ω := algebraMap k Ω
  let R' := R.map ι
  let t : Fin S.card → Ω := fun i => ι ((S.equivFin.symm i : S) : k)
  have ht : Set.range t = ι '' (S : Set k) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, (S.equivFin.symm i).property, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨S.equivFin ⟨y, hy⟩, by simp [t]⟩
  have hR' : R' = Subring.closure (Set.range t) := by
    rw [ht, ← RingHom.map_closure, hS]
  let j : R →+* R' := (ι.comp R.subtype).codRestrict R' (fun a => ⟨a.val, a.property, rfl⟩)
  have hu' (w : Ω) (hw : w ∈ Subfield.closure (R' : Set Ω)) : w ^ 2 ≠ (j u : Ω) := by
    rw [show (R' : Set Ω) = ι '' (R : Set k) from rfl, ← RingHom.map_field_closure] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    intro h
    apply hu v hv
    exact ι.injective ((map_pow ι v 2).trans h)
  obtain ⟨F, _, _, χ, hchar, hχ⟩ :=
    residueChoiceTwo_algClosed hLW hEGA hC t R' hR' (j u) (huUnit.map j) hu' N
  exact ⟨F, inferInstance, inferInstance, χ.comp j, hchar, hχ⟩

end SpecializingHK.PaperIII.Section5
