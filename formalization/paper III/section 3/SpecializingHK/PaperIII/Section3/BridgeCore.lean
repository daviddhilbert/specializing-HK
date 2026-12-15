import SpecializingHK.PaperIII.Section3.Spec31
import SpecializingHK.PaperII.Section5.Thm54CertConstructions
import SpecializingHK.PaperI.Section5.BoundedClasses
import SpecializingHK.PaperI.Section5.Certificate
import FourierSection2.BoundedLemmaAFull

/-!
# Proof of `bridgeCore` (Paper III, Proposition 3.3 at one realization)

Helper lemmas and the proof of the bridge lemma at a single henselian realization `R`:
parity decomposition in `KRC`, clearing powers of `u` in `K^⋄`, passing via `toKVF` and
`diamondToBdd` into `BddRing` and down to `BddK` via `degreeHom_injective`, assembling
codes for the two sides using `omPowCode` and `coprodCode`, applying Paper I's Lemma 5.3
(`bdd_cert`), and rescaling by `q_L^{-(N + K/2)}`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4
open DiamondIntegral.Section2 (VF vfValue)
open DiamondIntegral.Section3
open DiamondIntegral.Section6 DiamondIntegral.Section7
open FourierSection2

namespace SpecializingHK.PaperIII.Section3

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5
open SpecializingHK.PaperII.Section5.CertificateCodes

namespace BridgeCoreAux

/-! ### Homogeneity helpers in `K^⋄` -/

private theorem isHomogeneous_uD_pow_mul_eq {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M))
    (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G] {S : Set M}
    {k m K : ℕ} {x : Bounded.KD hc G S} (hx : Bounded.IsHomogeneous hc G k x)
    (hdeg : 2 * m + k = K) :
    Bounded.IsHomogeneous hc G K (Bounded.uD hc G S ^ m * x) :=
  hdeg ▸ hx.uD_pow_mul hc G m

private theorem isHomogeneous_intCast_mul {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M))
    (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G] {S : Set M}
    {k : ℕ} {x : Bounded.KD hc G S} (m : ℤ) (hx : Bounded.IsHomogeneous hc G k x) :
    Bounded.IsHomogeneous hc G k ((m : Bounded.KD hc G S) * x) := by
  rw [Bounded.IsHomogeneous, map_mul, hx, map_mul, map_intCast, map_intCast, mul_assoc]

private theorem isHomogeneous_finset_sum {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M))
    (G : Type) [LinearOrderedCommGroupWithZero G] [Valued (VF M) G] {S : Set M}
    {ι : Type*} (I : Finset ι) {k : ℕ} (f : ι → Bounded.KD hc G S)
    (hf : ∀ i ∈ I, Bounded.IsHomogeneous hc G k (f i)) :
    Bounded.IsHomogeneous hc G k (∑ i ∈ I, f i) := by
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact Bounded.isHomogeneous_zero hc G k
  | insert a I ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a I)).add hc G
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-! ### From `K^⋄` to `BddRing` and the image of `u = 𝐜₀ 𝐨₀` -/

private def kdToBdd (R : HenRealization) :
    Bounded.KD R.hc R.G (R.S.base : Set R.M) →+* BddRing R.hc R.hv R.S :=
  (diamondToBdd R.hc R.hv R.S).comp
    (Bounded.toKVF R.G R.S.model00 R.hc R.S.uncountable R.S.saturated R.hv R.S.base R.S.small
      R.S.nontrivialDefinableGamma)

private theorem kdToBdd_cls (R : HenRealization) {k : ℕ}
    (A : DiamondCategory.VFObject (R.S.base : Set R.M) k) :
    kdToBdd R (Bounded.cls R.hc A) =
      bddClass R.hc R.hv R.S (diamondBddObj R.hc R.hv R.S A) := by
  change diamondToBdd R.hc R.hv R.S
      (Bounded.toKVF R.G R.S.model00 R.hc R.S.uncountable R.S.saturated R.hv R.S.base R.S.small
        R.S.nontrivialDefinableGamma (Bounded.cls R.hc A)) = _
  rw [Bounded.toKVF_cls]
  exact diamondToBdd_ringClass R.hc R.hv R.S A

private theorem obj_eq {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M) {k r : ℕ}
    {D E : GammaGroundDefSet hc S.toGammaGroundContext.base (rawMixedSpace (M := M) k r)}
    (hDE : D.carrier = E.carrier)
    (f : GammaGroundVolumeForm hc S.toGammaGroundContext.base D)
    (g : GammaGroundVolumeForm hc S.toGammaGroundContext.base E)
    (hD : ∀ a, {t | (a, t) ∈ D.carrier}.Finite)
    (hE : ∀ a, {t | (a, t) ∈ E.carrier}.Finite)
    (hform : ∀ (p : D) (q : E), p.val = q.val →
      gammaGroundFormValue f p = gammaGroundFormValue g q) :
    (⟨r, D, hD, f⟩ : Obj hc S k) = ⟨r, E, hE, g⟩ := by
  have h : D = E := gammaGroundDefSet_eq_of_carrier_eq hDE
  subst E
  have hfg : f = g := by
    apply GammaGroundMap.ext
    intro p
    apply Subtype.ext
    exact (Equiv.cast (gammaCarrier hc)).injective (hform p p rfl)
  subst g
  rfl

private def bddO (R : HenRealization) : BddObj R.hc R.S 1 :=
  ⟨objO R.hc R.S, objO_bounded R.hc R.S⟩

private def bddOM (R : HenRealization) : BddObj R.hc R.S 2 :=
  bddProduct R.hc R.S (bddO R) (bddM R.hc R.S)

private theorem diamondBddObj_closedDisc_one (R : HenRealization) :
    diamondBddObj R.hc R.hv R.S
      (Bounded.closedDiscObject R.hc (Bounded.gammaNamed_one R.hc (R.S.base : Set R.M))) =
    bddO R := by
  apply Subtype.ext
  apply obj_eq R.hc R.S rfl
  intro p q _
  exact (show gammaGroundFormValue _ p = 1 from rfl).trans (objO_form R.hc R.S q).symm

private theorem diamondBddObj_openDisc_one (R : HenRealization) :
    diamondBddObj R.hc R.hv R.S
      (Bounded.openDiscObject R.hc (Bounded.gammaNamed_one R.hc (R.S.base : Set R.M))) =
    bddM R.hc R.S := by
  apply Subtype.ext
  apply obj_eq R.hc R.S rfl
  intro p q _
  exact (show gammaGroundFormValue _ p = 1 from rfl).trans (objM_form R.hc R.S q).symm

private theorem kdToBdd_uD (R : HenRealization) :
    kdToBdd R (Bounded.uD R.hc R.G (R.S.base : Set R.M)) =
      bddClass R.hc R.hv R.S (bddOM R) := by
  rw [Bounded.uD, map_mul, Bounded.c0, Bounded.cD, Bounded.o0, Bounded.oD,
    kdToBdd_cls, kdToBdd_cls, diamondBddObj_closedDisc_one, diamondBddObj_openDisc_one,
    ← bddClass_product]
  rfl

/-! ### Powers of `𝐎 × 𝐌` and their codes -/

private def omPow (R : HenRealization) : (m : ℕ) → BddObj R.hc R.S (2 * m)
  | 0 => bddUnit R.hc R.S
  | m + 1 => bddProduct R.hc R.S (omPow R m) (bddOM R)

private theorem bddClass_omPow (R : HenRealization) (m : ℕ) :
    bddClass R.hc R.hv R.S (omPow R m) = (bddClass R.hc R.hv R.S (bddOM R)) ^ m := by
  induction m with
  | zero => simp [omPow]
  | succ m ih => rw [omPow, bddClass_product, ih, pow_succ]

private def codeOMParams (p q : ℕ) : VFCode p q 2 :=
  relabelParams (codeO.prod codeM) (Sum.elim Fin.elim0 Fin.elim0)

private theorem codeOMParams_isQF (p q : ℕ) : (codeOMParams p q).IsQF :=
  relabelParams_qf (VFCode.prod_isQF codeO_isQF codeM_isQF) _

private theorem codeOMParams_realizes (R : HenRealization) {p q : ℕ} (s : Fin p ⊕ Fin q → R.M) :
    (codeOMParams p q).Realizes R s (bddOM R).1 := by
  apply relabelParams_realizes
  have h0 : s ∘ Sum.elim Fin.elim0 Fin.elim0 = noParams := by
    funext i
    rcases i with i | i <;> exact i.elim0
  rw [h0]
  exact codeOM_realizes R.hc R.S R.ϖ

private theorem codeOMParams_volL {p q : ℕ} (L : PointedLocalField)
    (b : Fin p → L.carrier) (c : Fin q → L.RV) :
    (codeOMParams p q).volL L b c = (L.q : ℝ≥0∞) := by
  rw [codeOMParams,
    relabelParams_vol (u := Fin.elim0) (v := Fin.elim0) _ _ L b c (by
      funext i; rcases i with i | i <;> exact i.elim0)]
  exact codeOM_volL L

private def omPowCode (p q : ℕ) : (m : ℕ) → VFCode p q (2 * m)
  | 0 => mPowCode p q 0
  | m + 1 => (omPowCode p q m).prod (codeOMParams p q)

private theorem omPowCode_isQF (p q m : ℕ) : (omPowCode p q m).IsQF := by
  induction m with
  | zero => exact mPowCode_qf 0
  | succ m ih => exact VFCode.prod_isQF ih (codeOMParams_isQF p q)

private theorem omPowCode_realizes (R : HenRealization) {p q : ℕ}
    (s : Fin p ⊕ Fin q → R.M) (m : ℕ) :
    (omPowCode p q m).Realizes R s (omPow R m).1 := by
  induction m with
  | zero => exact mPowCode_realizes R s 0
  | succ m ih => exact prod_realizes R ih (codeOMParams_realizes R s)

private theorem omPowCode_volL {p q : ℕ} (L : PointedLocalField)
    (b : Fin p → L.carrier) (c : Fin q → L.RV) (m : ℕ) :
    (omPowCode p q m).volL L b c = (L.q : ℝ≥0∞) ^ m := by
  induction m with
  | zero =>
    rw [pow_zero]
    exact mPowCode_vol L b c 0
  | succ m ih =>
    rw [omPowCode, volL_prod _ _ (omPowCode_isQF p q m) (codeOMParams_isQF p q),
      ih, codeOMParams_volL, pow_succ]

/-! ### Degree casting and bounded code coproducts -/

private def castCode {p q d₁ d₂ : ℕ} (h : d₁ = d₂) (C : VFCode p q d₁) : VFCode p q d₂ :=
  h ▸ C

private def castBddObj {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {hc : CanonicalStructure.IsCanonical (M := M)} {S : PaperBase M}
    {d₁ d₂ : ℕ} (h : d₁ = d₂) (W : BddObj hc S d₁) : BddObj hc S d₂ :=
  h ▸ W

private theorem castCode_isQF {p q d₁ d₂ : ℕ} (h : d₁ = d₂) (C : VFCode p q d₁) (hC : C.IsQF) :
    (castCode h C).IsQF := by
  subst h; exact hC

private theorem castCode_realizes {R : HenRealization} {p q d₁ d₂ : ℕ}
    {s : Fin p ⊕ Fin q → R.M} (h : d₁ = d₂) (C : VFCode p q d₁) (W : BddObj R.hc R.S d₁)
    (hCW : C.Realizes R s W.1) :
    (castCode h C).Realizes R s (castBddObj h W).1 := by
  subst h; exact hCW

private theorem castCode_volL {p q d₁ d₂ : ℕ} (h : d₁ = d₂) (C : VFCode p q d₁)
    (L : PointedLocalField) (b : Fin p → L.carrier) (c : Fin q → L.RV) :
    (castCode h C).volL L b c = C.volL L b c := by
  subst h; rfl

private theorem bddClass_castBddObj (R : HenRealization) {d₁ d₂ : ℕ} (h : d₁ = d₂)
    (W : BddObj R.hc R.S d₁) :
    bddClass R.hc R.hv R.S (castBddObj h W) = bddClass R.hc R.hv R.S W := by
  subst h; rfl

private structure BoundedCode (R : HenRealization) {p q : ℕ} (s : Fin p ⊕ Fin q → R.M) (k : ℕ) where
  code : VFCode p q k
  obj : BddObj R.hc R.S k
  qf : code.IsQF
  realizes : code.Realizes R s obj.1

namespace BoundedCode

variable {R : HenRealization} {p q k : ℕ} {s : Fin p ⊕ Fin q → R.M}

private def classOf (A : BoundedCode R s k) : BddK R.hc R.hv R.S k :=
  bddKClass R.hc R.hv R.S A.obj

private def empty : BoundedCode R s k :=
  ⟨emptyCode p q k, bddEmpty R.hc R.S k, emptyCode_qf, emptyCode_realizes R s⟩

private def coprod (A B : BoundedCode R s k) : BoundedCode R s k :=
  ⟨coprodCode A.code B.code, bddCoprod R.hc R.S A.obj B.obj, coprodCode_qf A.qf B.qf,
    coprodCode_realizes R A.realizes B.realizes⟩

private theorem classOf_empty : (empty (R := R) (s := s) (k := k)).classOf = 0 :=
  DiamondIntegral.Section3.groupClass_empty _

private theorem classOf_coprod (A B : BoundedCode R s k) :
    (A.coprod B).classOf = A.classOf + B.classOf := by
  change Algebra.GrothendieckAddGroup.of
      (bddPlusClass R.hc R.hv R.S (bddCoprod R.hc R.S A.obj B.obj)) = _
  rw [bddPlusClass_coprod, map_add]
  rfl

private theorem exists_coproduct {r : ℕ} (A : Fin r → BoundedCode R s k) (I : Finset (Fin r)) :
    ∃ C : BoundedCode R s k, C.classOf = ∑ i ∈ I, (A i).classOf ∧
      ∀ L b c, C.code.volL L b c = ∑ i ∈ I, (A i).code.volL L b c := by
  induction I using Finset.induction_on with
  | empty =>
    exact ⟨empty, by rw [Finset.sum_empty, classOf_empty],
      fun L b c => by rw [Finset.sum_empty]; exact emptyCode_vol L b c⟩
  | insert i I hi ih =>
    obtain ⟨C, hC, hvol⟩ := ih
    refine ⟨(A i).coprod C, by rw [classOf_coprod, hC, Finset.sum_insert hi], fun L b c => ?_⟩
    change (coprodCode _ _).volL L b c = _
    rw [coprodCode_vol, hvol, Finset.sum_insert hi]

end BoundedCode

/-! ### Monotonicity of `CertifiedAt` and local power arithmetic -/

private theorem certifiedAt_mono {p q : ℕ} {K : Type} [LRV.Structure K] {pt : K}
    {s : Fin p ⊕ Fin q → K} {P Q : LocalProperty p q}
    (h : CertifiedAt P pt s) (himplies : ∀ L b c, P L b c → Q L b c) :
    CertifiedAt Q pt s :=
  ⟨h.choose, fun L b c hL => himplies L b c (h.choose_spec.1 L b c hL), h.choose_spec.2⟩

private theorem qInvSqrt_sq_mul_q (L : PointedLocalField) :
    qInvSqrt L.carrier ^ 2 * (L.q : ℝ) = 1 := by
  have hq : (0 : ℝ) < (L.q : ℕ) := Nat.cast_pos.mpr (Nat.zero_lt_one.trans (one_lt_q L.carrier))
  change (((L.q : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 * ((L.q : ℕ) : ℝ) = 1
  rw [sq, ← Real.rpow_add hq]
  have h1 : -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = (-1 : ℝ) := by norm_num
  rw [h1, Real.rpow_neg_one, inv_mul_cancel₀ hq.ne']

private theorem qInvSqrt_pow_mul_q_pow (L : PointedLocalField) (m : ℕ) :
    qInvSqrt L.carrier ^ (2 * m) * (L.q : ℝ) ^ m = 1 := by
  rw [pow_mul, ← mul_pow, qInvSqrt_sq_mul_q, one_pow]

/-! ### Single-parity case -/

private theorem bridgeCore_sameParity (R : HenRealization) {p q r : ℕ}
    (s : Fin p ⊕ Fin q → R.base) (hs : IsSorted s)
    (k : Fin r → ℕ) (ε : Fin r → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (A : (i : Fin r) → VFCode p q (k i)) (hA : ∀ i, (A i).IsQF)
    (D : (i : Fin r) → DiamondCategory.VFObject (R.S.base : Set R.M) (k i))
    (hAD : ∀ i, (A i).Realizes R (Subtype.val ∘ s)
      (Corollary727.forgetMVF R.S.toGammaGroundContext R.hc (D i)))
    (I : Finset (Fin r)) (K : ℕ) (hK : ∀ i ∈ I, k i ≤ K ∧ (K - k i) % 2 = 0)
    (hI : Bounded.toKRC R.hc R.G (R.S.base : Set R.M)
      (∑ i ∈ I, (ε i : Bounded.KD R.hc R.G (R.S.base : Set R.M)) *
        (Bounded.uD R.hc R.G (R.S.base : Set R.M) ^ ((K - k i) / 2) *
          Bounded.cls R.hc (D i))) = 0) :
    CertifiedAt (fun L b c => (∀ i ∈ I, (A i).volL L b c < ⊤) ∧
      ∑ i ∈ I, (ε i : ℝ) * qInvSqrt L.carrier ^ (k i) * ((A i).volL L b c).toReal = 0)
      R.basePt s := by
  let KD := Bounded.KD R.hc R.G (R.S.base : Set R.M)
  let u : KD := Bounded.uD R.hc R.G (R.S.base : Set R.M)
  let Ipos : Finset (Fin r) := I.filter (fun i => ε i = 1)
  let Ineg : Finset (Fin r) := I.filter (fun i => ε i ≠ 1)
  have hIneg_val : ∀ i ∈ Ineg, ε i = -1 := by
    intro i hi
    rcases hε i with h1 | hm1
    · exact ((Finset.mem_filter.mp hi).2 h1).elim
    · exact hm1
  let xpos : KD := ∑ i ∈ Ipos, u ^ ((K - k i) / 2) * Bounded.cls R.hc (D i)
  let xneg : KD := ∑ i ∈ Ineg, u ^ ((K - k i) / 2) * Bounded.cls R.hc (D i)
  have hdiff :
      (∑ i ∈ I, (ε i : KD) * (u ^ ((K - k i) / 2) * Bounded.cls R.hc (D i))) = xpos - xneg := by
    rw [← Finset.sum_filter_add_sum_filter_not I (fun i => ε i = 1)]
    have h1 :
        (∑ i ∈ Ipos, (ε i : KD) * (u ^ ((K - k i) / 2) * Bounded.cls R.hc (D i))) = xpos := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.mp hi).2, Int.cast_one, one_mul]
    have h2 :
        (∑ i ∈ Ineg, (ε i : KD) * (u ^ ((K - k i) / 2) * Bounded.cls R.hc (D i))) = -xneg := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hIneg_val i hi, Int.cast_neg, Int.cast_one, neg_one_mul]
    change (∑ i ∈ Ipos, _) + (∑ i ∈ Ineg, _) = xpos - xneg
    rw [h1, h2, sub_eq_add_neg]
  have hhom_term : ∀ i ∈ I,
      Bounded.IsHomogeneous R.hc R.G K (u ^ ((K - k i) / 2) * Bounded.cls R.hc (D i)) := by
    intro i hi
    exact isHomogeneous_uD_pow_mul_eq R.hc R.G (Bounded.isHomogeneous_cls R.hc R.G (D i))
      (by have := hK i hi; omega)
  have hxpos : Bounded.IsHomogeneous R.hc R.G K xpos :=
    isHomogeneous_finset_sum R.hc R.G Ipos _ fun i hi =>
      hhom_term i (Finset.mem_filter.mp hi).1
  have hxneg : Bounded.IsHomogeneous R.hc R.G K xneg :=
    isHomogeneous_finset_sum R.hc R.G Ineg _ fun i hi =>
      hhom_term i (Finset.mem_filter.mp hi).1
  have hKRC_eq :
      Bounded.toKRC R.hc R.G (R.S.base : Set R.M) xpos =
      Bounded.toKRC R.hc R.G (R.S.base : Set R.M) xneg := by
    rw [hdiff, map_sub] at hI
    exact sub_eq_zero.mp hI
  obtain ⟨N, hN⟩ := (Bounded.toKRC_eq_iff R.hc R.G hxpos hxneg).mp hKRC_eq
  have hKD_eq :
      (∑ i ∈ Ipos, u ^ (N + (K - k i) / 2) * Bounded.cls R.hc (D i)) =
      ∑ i ∈ Ineg, u ^ (N + (K - k i) / 2) * Bounded.cls R.hc (D i) := by
    have hmul (J : Finset (Fin r)) :
        u ^ N * (∑ i ∈ J, u ^ ((K - k i) / 2) * Bounded.cls R.hc (D i)) =
          ∑ i ∈ J, u ^ (N + (K - k i) / 2) * Bounded.cls R.hc (D i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, ← pow_add]
    rw [← hmul Ipos, ← hmul Ineg]
    exact hN
  -- Pass the identity into `BddRing`
  have hBdd_eq :
      (∑ i ∈ Ipos, bddClass R.hc R.hv R.S (bddOM R) ^ (N + (K - k i) / 2) *
          bddClass R.hc R.hv R.S (diamondBddObj R.hc R.hv R.S (D i))) =
      ∑ i ∈ Ineg, bddClass R.hc R.hv R.S (bddOM R) ^ (N + (K - k i) / 2) *
          bddClass R.hc R.hv R.S (diamondBddObj R.hc R.hv R.S (D i)) := by
    have hmap := congrArg (kdToBdd R) hKD_eq
    simpa only [u, map_sum, map_mul, map_pow, kdToBdd_uD, kdToBdd_cls] using hmap
  -- Assemble codes and bounded objects of degree `2 * N + K`
  let term (i : Fin r) : BoundedCode R (Subtype.val ∘ s) (2 * N + K) :=
    if hi : i ∈ I then
      let m := N + (K - k i) / 2
      have hdeg : 2 * m + k i = 2 * N + K := by
        have := hK i hi
        omega
      ⟨castCode hdeg ((omPowCode p q m).prod (A i)),
       castBddObj hdeg (bddProduct R.hc R.S (omPow R m) (diamondBddObj R.hc R.hv R.S (D i))),
       castCode_isQF hdeg _ (VFCode.prod_isQF (omPowCode_isQF p q m) (hA i)),
       castCode_realizes hdeg _ _ (prod_realizes R (omPowCode_realizes R _ m) (hAD i))⟩
    else BoundedCode.empty
  have hterm_deg : ∀ i ∈ I,
      degreeHom R.hc R.hv R.S (2 * N + K) (term i).classOf =
        bddClass R.hc R.hv R.S (bddOM R) ^ (N + (K - k i) / 2) *
          bddClass R.hc R.hv R.S (diamondBddObj R.hc R.hv R.S (D i)) := by
    intro i hi
    simp only [term, dite_eq_left hi, BoundedCode.classOf, degreeHom_class,
      bddClass_castBddObj, bddClass_product, bddClass_omPow]
  have hterm_vol : ∀ i ∈ I, ∀ (L : PointedLocalField) (b : Fin p → L.carrier) (c : Fin q → L.RV),
      (term i).code.volL L b c = (L.q : ℝ≥0∞) ^ (N + (K - k i) / 2) * (A i).volL L b c := by
    intro i hi L b c
    simp only [term, dite_eq_left hi, castCode_volL]
    rw [volL_prod _ _ (omPowCode_isQF p q _) (hA i), omPowCode_volL]
  obtain ⟨P, hP_cls, hP_vol⟩ := BoundedCode.exists_coproduct term Ipos
  obtain ⟨Q, hQ_cls, hQ_vol⟩ := BoundedCode.exists_coproduct term Ineg
  have hPQ_class : P.classOf = Q.classOf := by
    apply degreeHom_injective R.hc R.hv R.S (2 * N + K)
    rw [hP_cls, hQ_cls, map_sum, map_sum]
    have hL : (∑ i ∈ Ipos, degreeHom R.hc R.hv R.S (2 * N + K) (term i).classOf) =
        ∑ i ∈ Ipos, bddClass R.hc R.hv R.S (bddOM R) ^ (N + (K - k i) / 2) *
          bddClass R.hc R.hv R.S (diamondBddObj R.hc R.hv R.S (D i)) :=
      Finset.sum_congr rfl fun i hi => hterm_deg i (Finset.mem_filter.mp hi).1
    have hR : (∑ i ∈ Ineg, degreeHom R.hc R.hv R.S (2 * N + K) (term i).classOf) =
        ∑ i ∈ Ineg, bddClass R.hc R.hv R.S (bddOM R) ^ (N + (K - k i) / 2) *
          bddClass R.hc R.hv R.S (diamondBddObj R.hc R.hv R.S (D i)) :=
      Finset.sum_congr rfl fun i hi => hterm_deg i (Finset.mem_filter.mp hi).1
    rw [hL, hR]
    exact hBdd_eq
  -- Apply Lemma I.5.3 (`bdd_cert`) and rescale the resulting volume equality
  have hcert := bdd_cert R P.code Q.code P.qf Q.qf s hs P.obj Q.obj P.realizes Q.realizes hPQ_class
  refine certifiedAt_mono hcert fun L b c ⟨hvol_eq, hP_fin⟩ => ?_
  have hQ_fin : Q.code.volL L b c < ⊤ := hvol_eq ▸ hP_fin
  have hP_exp : P.code.volL L b c =
      ∑ i ∈ Ipos, (L.q : ℝ≥0∞) ^ (N + (K - k i) / 2) * (A i).volL L b c :=
    (hP_vol L b c).trans (Finset.sum_congr rfl fun i hi =>
      hterm_vol i (Finset.mem_filter.mp hi).1 L b c)
  have hQ_exp : Q.code.volL L b c =
      ∑ i ∈ Ineg, (L.q : ℝ≥0∞) ^ (N + (K - k i) / 2) * (A i).volL L b c :=
    (hQ_vol L b c).trans (Finset.sum_congr rfl fun i hi =>
      hterm_vol i (Finset.mem_filter.mp hi).1 L b c)
  have hq_ne_zero : (L.q : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_one.trans (one_lt_q L.carrier)).ne'
  have hq_ne_top : (L.q : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top L.q
  have hfin_of_mul : ∀ (m : ℕ) (v : ℝ≥0∞), (L.q : ℝ≥0∞) ^ m * v < ⊤ → v < ⊤ := by
    intro m v hmv
    by_contra hv
    rw [not_lt, top_le_iff] at hv
    rw [hv, ENNReal.mul_top (pow_ne_zero m hq_ne_zero)] at hmv
    exact lt_irrefl _ hmv
  have hfin : ∀ i ∈ I, (A i).volL L b c < ⊤ := by
    intro i hi
    by_cases h1 : ε i = 1
    · have hi' : i ∈ Ipos := Finset.mem_filter.mpr ⟨hi, h1⟩
      have hle : (L.q : ℝ≥0∞) ^ (N + (K - k i) / 2) * (A i).volL L b c ≤ P.code.volL L b c := by
        rw [hP_exp]
        exact Finset.single_le_sum
          (f := fun j => (L.q : ℝ≥0∞) ^ (N + (K - k j) / 2) * (A j).volL L b c)
          (fun _ _ => bot_le) hi'
      exact hfin_of_mul _ _ (lt_of_le_of_lt hle hP_fin)
    · have hi' : i ∈ Ineg := Finset.mem_filter.mpr ⟨hi, h1⟩
      have hle : (L.q : ℝ≥0∞) ^ (N + (K - k i) / 2) * (A i).volL L b c ≤ Q.code.volL L b c := by
        rw [hQ_exp]
        exact Finset.single_le_sum
          (f := fun j => (L.q : ℝ≥0∞) ^ (N + (K - k j) / 2) * (A j).volL L b c)
          (fun _ _ => bot_le) hi'
      exact hfin_of_mul _ _ (lt_of_le_of_lt hle hQ_fin)
  refine ⟨hfin, ?_⟩
  have hterm_ne_top : ∀ i ∈ I,
      (L.q : ℝ≥0∞) ^ (N + (K - k i) / 2) * (A i).volL L b c ≠ ⊤ := fun i hi =>
    ENNReal.mul_ne_top (ENNReal.pow_ne_top hq_ne_top) (hfin i hi).ne
  have hreal_eq :
      (∑ i ∈ Ipos, (L.q : ℝ) ^ (N + (K - k i) / 2) * ((A i).volL L b c).toReal) =
      ∑ i ∈ Ineg, (L.q : ℝ) ^ (N + (K - k i) / 2) * ((A i).volL L b c).toReal := by
    have hto := congrArg ENNReal.toReal hvol_eq
    rw [hP_exp, hQ_exp,
      ENNReal.toReal_sum fun i hi => hterm_ne_top i (Finset.mem_filter.mp hi).1,
      ENNReal.toReal_sum fun i hi => hterm_ne_top i (Finset.mem_filter.mp hi).1] at hto
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast] using hto
  have hscaled_term : ∀ i ∈ I,
      qInvSqrt L.carrier ^ (2 * N + K) *
        ((L.q : ℝ) ^ (N + (K - k i) / 2) * ((A i).volL L b c).toReal) =
      qInvSqrt L.carrier ^ (k i) * ((A i).volL L b c).toReal := by
    intro i hi
    have hdeg : 2 * N + K = 2 * (N + (K - k i) / 2) + k i := by
      have := hK i hi
      omega
    rw [hdeg, pow_add]
    calc
      qInvSqrt L.carrier ^ (2 * (N + (K - k i) / 2)) * qInvSqrt L.carrier ^ (k i) *
          ((L.q : ℝ) ^ (N + (K - k i) / 2) * ((A i).volL L b c).toReal)
        = (qInvSqrt L.carrier ^ (2 * (N + (K - k i) / 2)) * (L.q : ℝ) ^ (N + (K - k i) / 2)) *
            (qInvSqrt L.carrier ^ (k i) * ((A i).volL L b c).toReal) := by ring
      _ = qInvSqrt L.carrier ^ (k i) * ((A i).volL L b c).toReal := by
          rw [qInvSqrt_pow_mul_q_pow, one_mul]
  have hscaled :
      (∑ i ∈ Ipos, qInvSqrt L.carrier ^ (k i) * ((A i).volL L b c).toReal) =
      ∑ i ∈ Ineg, qInvSqrt L.carrier ^ (k i) * ((A i).volL L b c).toReal := by
    have hmul := congrArg (fun x : ℝ => qInvSqrt L.carrier ^ (2 * N + K) * x) hreal_eq
    rw [Finset.mul_sum, Finset.mul_sum] at hmul
    have hL :
        (∑ i ∈ Ipos, qInvSqrt L.carrier ^ (2 * N + K) *
          ((L.q : ℝ) ^ (N + (K - k i) / 2) * ((A i).volL L b c).toReal)) =
        ∑ i ∈ Ipos, qInvSqrt L.carrier ^ (k i) * ((A i).volL L b c).toReal :=
      Finset.sum_congr rfl fun i hi => hscaled_term i (Finset.mem_filter.mp hi).1
    have hR :
        (∑ i ∈ Ineg, qInvSqrt L.carrier ^ (2 * N + K) *
          ((L.q : ℝ) ^ (N + (K - k i) / 2) * ((A i).volL L b c).toReal)) =
        ∑ i ∈ Ineg, qInvSqrt L.carrier ^ (k i) * ((A i).volL L b c).toReal :=
      Finset.sum_congr rfl fun i hi => hscaled_term i (Finset.mem_filter.mp hi).1
    rw [hL, hR] at hmul
    exact hmul
  rw [← Finset.sum_filter_add_sum_filter_not I (fun i => ε i = 1)]
  have hL :
      (∑ i ∈ Ipos, (ε i : ℝ) * qInvSqrt L.carrier ^ (k i) * ((A i).volL L b c).toReal) =
      ∑ i ∈ Ipos, qInvSqrt L.carrier ^ (k i) * ((A i).volL L b c).toReal := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.mp hi).2, Int.cast_one, one_mul]
  have hR :
      (∑ i ∈ Ineg, (ε i : ℝ) * qInvSqrt L.carrier ^ (k i) * ((A i).volL L b c).toReal) =
      -(∑ i ∈ Ineg, qInvSqrt L.carrier ^ (k i) * ((A i).volL L b c).toReal) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hIneg_val i hi, Int.cast_neg, Int.cast_one]
    ring
  change (∑ i ∈ Ipos, _) + (∑ i ∈ Ineg, _) = 0
  rw [hL, hR, hscaled, add_neg_cancel]

/-! ### Full `bridgeCore` via parity split -/

theorem bridgeCore_proof (R : HenRealization) {p q r : ℕ} (s : Fin p ⊕ Fin q → R.base)
    (hs : IsSorted s)
    (k : Fin r → ℕ) (ε : Fin r → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (A : (i : Fin r) → VFCode p q (k i)) (hA : ∀ i, (A i).IsQF)
    (D : (i : Fin r) → DiamondCategory.VFObject (R.S.base : Set R.M) (k i))
    (hAD : ∀ i, (A i).Realizes R (Subtype.val ∘ s)
      (Corollary727.forgetMVF R.S.toGammaGroundContext R.hc (D i)))
    (h : ∑ i, (ε i : Bounded.KRCD R.hc R.G (R.S.base : Set R.M)) *
      Bounded.toKRC R.hc R.G _ (Bounded.cls R.hc (D i)) = 0) :
    CertifiedAt (fun L b c => (∀ i, (A i).volL L b c < ⊤) ∧
      ∑ i, (ε i : ℝ) * qInvSqrt L.carrier ^ (k i) * ((A i).volL L b c).toReal = 0)
      R.basePt s := by
  let KD := Bounded.KD R.hc R.G (R.S.base : Set R.M)
  let u : KD := Bounded.uD R.hc R.G (R.S.base : Set R.M)
  let J : ℕ := Finset.univ.sup (fun i : Fin r => k i / 2)
  let E : Finset (Fin r) := Finset.univ.filter (fun i => k i % 2 = 0)
  let O : Finset (Fin r) := Finset.univ.filter (fun i => ¬ k i % 2 = 0)
  have hE_deg : ∀ i ∈ E, k i ≤ 2 * J ∧ (2 * J - k i) % 2 = 0 := by
    intro i hi
    have hle : k i / 2 ≤ J := Finset.le_sup (f := fun j : Fin r => k j / 2) (Finset.mem_univ i)
    have hmod : k i % 2 = 0 := (Finset.mem_filter.mp hi).2
    omega
  have hO_deg : ∀ i ∈ O, k i ≤ 2 * J + 1 ∧ (2 * J + 1 - k i) % 2 = 0 := by
    intro i hi
    have hle : k i / 2 ≤ J := Finset.le_sup (f := fun j : Fin r => k j / 2) (Finset.mem_univ i)
    have hmod : ¬ k i % 2 = 0 := (Finset.mem_filter.mp hi).2
    omega
  let xE : KD := ∑ i ∈ E, (ε i : KD) * (u ^ ((2 * J - k i) / 2) * Bounded.cls R.hc (D i))
  let xO : KD := ∑ i ∈ O, (ε i : KD) * (u ^ ((2 * J + 1 - k i) / 2) * Bounded.cls R.hc (D i))
  have hxE : Bounded.IsHomogeneous R.hc R.G (2 * J) xE := by
    refine isHomogeneous_finset_sum R.hc R.G E _ fun i hi => ?_
    apply isHomogeneous_intCast_mul
    exact isHomogeneous_uD_pow_mul_eq R.hc R.G (Bounded.isHomogeneous_cls R.hc R.G (D i))
      (by have := hE_deg i hi; omega)
  have hxO : Bounded.IsHomogeneous R.hc R.G (2 * J + 1) xO := by
    refine isHomogeneous_finset_sum R.hc R.G O _ fun i hi => ?_
    apply isHomogeneous_intCast_mul
    exact isHomogeneous_uD_pow_mul_eq R.hc R.G (Bounded.isHomogeneous_cls R.hc R.G (D i))
      (by have := hO_deg i hi; omega)
  have hu1 : Bounded.toKRC R.hc R.G (R.S.base : Set R.M) u = 1 := Bounded.dehom_u _
  have hsum : Bounded.toKRC R.hc R.G (R.S.base : Set R.M) (xE + xO) = 0 := by
    rw [map_add]
    have h1 : Bounded.toKRC R.hc R.G (R.S.base : Set R.M) xE =
        ∑ i ∈ E, (ε i : Bounded.KRCD R.hc R.G (R.S.base : Set R.M)) *
          Bounded.toKRC R.hc R.G _ (Bounded.cls R.hc (D i)) := by
      simp only [xE, map_sum, map_mul, map_intCast, map_pow, hu1, one_pow, one_mul]
    have h2 : Bounded.toKRC R.hc R.G (R.S.base : Set R.M) xO =
        ∑ i ∈ O, (ε i : Bounded.KRCD R.hc R.G (R.S.base : Set R.M)) *
          Bounded.toKRC R.hc R.G _ (Bounded.cls R.hc (D i)) := by
      simp only [xO, map_sum, map_mul, map_intCast, map_pow, hu1, one_pow, one_mul]
    rw [h1, h2, Finset.sum_filter_add_sum_filter_not]
    exact h
  obtain ⟨hE0, hO0⟩ := Bounded.toKRC_parity R.hc R.G hxE hxO hsum
  have hcertE := bridgeCore_sameParity R s hs k ε hε A hA D hAD E (2 * J) hE_deg hE0
  have hcertO := bridgeCore_sameParity R s hs k ε hε A hA D hAD O (2 * J + 1) hO_deg hO0
  refine certifiedAt_mono (hcertE.and hcertO) fun L b c ⟨⟨hfinE, hsumE⟩, ⟨hfinO, hsumO⟩⟩ => ?_
  constructor
  · intro i
    by_cases hi : k i % 2 = 0
    · exact hfinE i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    · exact hfinO i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => k i % 2 = 0)]
    change (∑ i ∈ E, _) + (∑ i ∈ O, _) = 0
    rw [hsumE, hsumO, add_zero]

end BridgeCoreAux

end SpecializingHK.PaperIII.Section3
