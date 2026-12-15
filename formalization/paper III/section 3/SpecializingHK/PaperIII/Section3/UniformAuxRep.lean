import SpecializingHK.PaperIII.Section3.UniformAuxCode

/-!
# Auxiliary representative and local-field summation lemmas for Proposition 3.7 (2)–(3)

* Signed representative operations (`auxSignedRep`, `auxSignedRep_pint`, `auxSignedRep_push`);
* Evaluating `FnOmega` / `leb` / `oPow'` products at base points (`valU`, `valU_eq_of_kcc_eq`,
  `valU_smul_oPow`, `valU_leb_signedRep`);
* Explicit signed representatives for ball restriction (`irep_restrictBall`), box restriction
  (`irep_restrictBox`), and twisted box restriction (`irep_twistBox`);
* 4-block signed sum identity (`sum_four_families`), `spPsi` sum-integral interchange
  (`integral_spPsi_eq_spPsi_integral`), `mulOPowCode_volL_dx`, and linearity of `fourierDx` on
  `schwartzBruhat` (`fourierDx_linear`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical MeasureTheory
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section2 (VF)
open DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory DiamondIntegral.Section7
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd FourierSection5.Bdd

namespace SpecializingHK.PaperIII.Section3.UniformAux

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4
open SpecializingHK.PaperII.Section5 (Psi schwartzBruhat cube dot)

/-! ### Part 1: Signed representatives and `valU` -/

section SignedReps

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

local notation "G" => ModelValueGroup M

/-- Definitionally identical to `signedRep` in `Uniform.lean`. -/
def auxSignedRep {T : Set M} {n r : ℕ} (k : Fin r → ℕ)
    (ε : Fin r → ℤ) (X : (i : Fin r) → DiamondCategory.VFObject T (n + k i)) :
    Bounded.Rep (M := M) T n :=
  ⟨(List.finRange r).filterMap fun i => if ε i = 1 then some ⟨k i, X i⟩ else none,
    (List.finRange r).filterMap fun i => if ε i = 1 then none else some ⟨k i, X i⟩⟩

private theorem auxSigned_list_sum {ι A : Type} [Ring A] (l : List ι) (ε : ι → ℤ) (f : ι → A)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    (l.filterMap fun i => if ε i = 1 then some (f i) else none).sum -
      (l.filterMap fun i => if ε i = 1 then none else some (f i)).sum =
      (l.map fun i => (ε i : A) * f i).sum := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    rcases hε j with hj | hj <;> simp [hj] <;> abel

theorem auxSignedRep_sum {T : Set M} {n r : ℕ} (k : Fin r → ℕ) (ε : Fin r → ℤ)
    (X : ∀ j, DiamondCategory.VFObject T (n + k j)) (hε : ∀ j, ε j = 1 ∨ ε j = -1)
    {A : Type} [Ring A] (f : Bounded.HomRep (M := M) T n → A) :
    ((auxSignedRep k ε X).pos.map f).sum - ((auxSignedRep k ε X).neg.map f).sum =
      ∑ j, (ε j : A) * f ⟨k j, X j⟩ := by
  simp only [auxSignedRep, List.map_filterMap]
  have hpos (j : Fin r) :
      (if ε j = 1 then some (⟨k j, X j⟩ : Bounded.HomRep (M := M) T n) else none).map f =
        if ε j = 1 then some (f ⟨k j, X j⟩) else none := by
    split <;> rfl
  have hneg (j : Fin r) :
      (if ε j = 1 then none else some (⟨k j, X j⟩ : Bounded.HomRep (M := M) T n)).map f =
        if ε j = 1 then none else some (f ⟨k j, X j⟩) := by
    split <;> rfl
  simp_rw [hpos, hneg]
  rw [auxSigned_list_sum _ _ _ hε, ← List.sum_toFinset _ (List.nodup_finRange r),
    List.toFinset_finRange]

theorem auxSignedRep_pint {T : Set M} {n m r : ℕ} (k : Fin r → ℕ) (ε : Fin r → ℤ)
    (X : ∀ j, DiamondCategory.VFObject T ((n + m) + k j)) :
    Bounded.Rep.pint (n := n) (m := m) (auxSignedRep k ε X) =
      auxSignedRep (fun j => m + k j) ε
        (fun j => Bounded.permObj (finCongr (Nat.add_assoc n m (k j))) (X j)) := by
  simp only [Bounded.Rep.pint, auxSignedRep, List.map_filterMap]
  congr 1 <;> apply List.filterMap_congr <;> intro j _ <;> split <;> rfl

theorem auxSignedRep_push {T : Set M} {n r : ℕ} (τ : Bounded.Transport (M := M) T n)
    (k : Fin r → ℕ) (ε : Fin r → ℤ) (X : ∀ j, DiamondCategory.VFObject T (n + k j)) :
    Bounded.Rep.push τ (auxSignedRep k ε X) =
      auxSignedRep k ε (fun j => τ.push (k j) (X j)) := by
  simp only [Bounded.Rep.push, auxSignedRep, List.map_filterMap]
  congr 1 <;> apply List.filterMap_congr <;> intro j _ <;> split <;> rfl

/-- Value of an element of `FnOmega U` at a base point `d ∈ VF(U)¹`, pushed down to `KR U`. -/
def valU {U : Setting M} (Φ : FnOmega U) (d : Fin 1 → VF M)
    (hd : ∀ i, (d i).val ∈ (U.C.base : Set M)) : KR U :=
  Bounded.baseChangeKRC U.hc G (adjoinPt_sub_base (S := U) subset_rfl d hd)
    (Setting.Fun.value U Φ.1 d)

/-- An equality `[Φ₁] = [Φ₂]` in `KCC U` gives `𝒪`-invariance of `valU Φ₁ - valU Φ₂`. -/
theorem valU_eq_of_kcc_eq {U : Setting M} (Φ₁ Φ₂ : FnOmega U)
    (heq : Ideal.Quotient.mk (fnVOIdeal U) Φ₁ = Ideal.Quotient.mk (fnVOIdeal U) Φ₂)
    (d d' : Fin 1 → VF M)
    (hd : ∀ i, (d i).val ∈ (U.C.base : Set M))
    (hd' : ∀ i, (d' i).val ∈ (U.C.base : Set M))
    (hdd' : d 0 - d' 0 ∈ ooSet) :
    valU Φ₁ d hd - valU Φ₂ d hd = valU Φ₁ d' hd' - valU Φ₂ d' hd' := by
  rw [Ideal.Quotient.eq] at heq
  have hinv : Inv U ooSet (Φ₁.1 - Φ₂.1) := (mem_fnVOIdeal _).mp heq
  have h := hinv d d' hdd'
  simp only [value_sub_fun] at h
  have hh := h.bc_eq (adjoinPt_sub_base (S := U) subset_rfl d hd)
    (adjoinPt_sub_base (S := U) subset_rfl d' hd')
  simpa only [valU, map_sub] using hh

/-- Multiplying `Φ : FnOmega U` by `algebraMap (oPow' U n r)` multiplies its objects by
`oPowObj U n r`. -/
theorem valU_smul_oPow {U : Setting M} {n s : ℕ} (Φ : FnOmega U)
    (r : VF M) (hr : r ≠ 0) (hrU : r.val ∈ (U.C.base : Set M))
    (d : Fin 1 → VF M) (hd : ∀ i, (d i).val ∈ (U.C.base : Set M))
    (k : Fin s → ℕ) (ε : Fin s → ℤ)
    (Z : ∀ j, DiamondCategory.VFObject (U.C.base : Set M) (k j))
    (hΦ : valU Φ d hd =
      ∑ j, (ε j : KR U) * Bounded.toKRC U.hc G _ (Bounded.cls U.hc (Z j))) :
    valU (algebraMap (KR U) (FnOmega U) (oPow' U n r hr hrU) * Φ) d hd =
      ∑ j, (ε j : KR U) * Bounded.toKRC U.hc G _
        (Bounded.cls U.hc (DiamondProduct.VFObject.product U.hc (oPowObj U n r hr hrU) (Z j))) := by
  have hsmul : (algebraMap (KR U) (FnOmega U) (oPow' U n r hr hrU) * Φ).1 =
      oPow' U n r hr hrU • Φ.1 := by
    rw [← Algebra.smul_def]
    rfl
  unfold valU
  rw [hsmul, smul_value, map_mul]
  have hpt : Bounded.baseChangeKRC U.hc G (adjoinPt_sub_base (S := U) subset_rfl d hd)
      (toPt U d (oPow' U n r hr hrU)) = oPow' U n r hr hrU := by
    rw [toPt, baseChangeKRC_baseChangeKRC, baseChangeKRC_congr U.hc G _ (subset_refl _),
      baseChangeKRC_refl]
  rw [hpt, show Bounded.baseChangeKRC U.hc G (adjoinPt_sub_base (S := U) subset_rfl d hd)
      (Setting.Fun.value U Φ.1 d) = valU Φ d hd from rfl, hΦ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, mul_comm (oPow' U n r hr hrU) (ε j : KR U), mul_assoc]
  congr 1
  rw [← toKRC_cls_oPowObj U n r hr hrU, ← map_mul]
  congr 1
  exact (DiamondRing.ringClass_product G U.hc (Bounded.pointObject U.hc (U.C.base : Set M))
    (oPowObj U n r hr hrU) (Z j)).symm

/-- Evaluating `leb F.1` at a base point `d ∈ VF(U)¹` for a signed representative `F`. -/
theorem valU_leb_signedRep {U : Setting M} {n s : ℕ} (F : IRep U n)
    (k : Fin s → ℕ) (ε : Fin s → ℤ)
    (Y : ∀ j, DiamondCategory.VFObject (U.C.base : Set M) ((1 + n) + k j))
    (hε : ∀ j, ε j = 1 ∨ ε j = -1)
    (hF : F.1 = Quotient.mk _ (auxSignedRep k ε Y))
    (d : Fin 1 → VF M) (hd : ∀ i, (d i).val ∈ (U.C.base : Set M)) :
    valU ⟨leb F.1, leb_inv F.2⟩ d hd =
      ∑ j, (ε j : KR U) * Bounded.toKRC U.hc G _
        (Bounded.cls U.hc (Bounded.extObj (adjoinPt_sub_base (S := U) subset_rfl d hd)
          (Bounded.fibreObject (Bounded.permObj (finCongr (Nat.add_assoc 1 n (k j))) (Y j)) d))) := by
  unfold valU
  have hleb : leb F.1 = Quotient.mk _ (auxSignedRep (fun j => n + k j) ε
      (fun j => Bounded.permObj (finCongr (Nat.add_assoc 1 n (k j))) (Y j))) := by
    rw [leb, hF]
    exact congrArg (Quotient.mk _) (auxSignedRep_pint k ε Y)
  change Bounded.baseChangeKRC U.hc G _ (Setting.Fun.value U (leb F.1) d) = _
  rw [hleb]
  have hval : Setting.Fun.value U (Quotient.mk _ (auxSignedRep (fun j => n + k j) ε
      (fun j => Bounded.permObj (finCongr (Nat.add_assoc 1 n (k j))) (Y j)))) d =
      ∑ j, (ε j : Bounded.KRCD U.hc G (Bounded.adjoinPt (U.C.base : Set M) d)) *
        Bounded.valueAt U.hc G (Bounded.permObj (finCongr (Nat.add_assoc 1 n (k j))) (Y j)) d :=
    auxSignedRep_sum (fun j => n + k j) ε _ hε (fun W => Bounded.valueAt U.hc G W.2 d)
  rw [hval, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_intCast]
  congr 1
  simp only [Bounded.valueAt, Bounded.baseChangeKRC_toKRC, Bounded.baseChange_cls]

end SignedReps

/-! ### Part 2: Signed representatives for `indBall`, `cBox`, and `twistIFn` -/

section RestrictedReps

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

local notation "G" => ModelValueGroup M

theorem irep_restrictBall {T U : Setting M} {n s : ℕ}
    (hTU : (T.C.base : Set M) ⊆ U.C.base) (F : IRep T n)
    (k : Fin s → ℕ) (ε : Fin s → ℤ)
    (X : ∀ j, DiamondCategory.VFObject (T.C.base : Set M) ((1 + n) + k j))
    (hε : ∀ j, ε j = 1 ∨ ε j = -1)
    (hF : F.1 = Quotient.mk _ (auxSignedRep k ε X))
    (a : Fin n → VF M) (c : VF M) (hc : c ≠ 0)
    (ha : ∀ i, (a i).val ∈ (U.C.base : Set M)) (hcU : c.val ∈ (U.C.base : Set M)) :
    ∃ Grep : IRep U n,
      Grep.1 = Quotient.mk _ (auxSignedRep k ε
        (fun j => restrictBallObj U a c hc ha hcU (Bounded.extObj hTU (X j)))) ∧
      Submodule.Quotient.mk Grep =
        mulIFn U n (indBall U a c hc ha hcU) (ifnBc hTU (Submodule.Quotient.mk F)) := by
  let Y : ∀ j, DiamondCategory.VFObject (U.C.base : Set M) ((1 + n) + k j) :=
    fun j => restrictBallObj U a c hc ha hcU (Bounded.extObj hTU (X j))
  let Fb : U.Fun (1 + n) := Quotient.mk _ (auxSignedRep k ε Y)
  have hval (d : Fin 1 → VF M) (x : Fin n → VF M) :
      Setting.Fun.value U Fb (Fin.append d x) =
        if ∀ i, Valued.v (x i - a i) < Valued.v c then
          Setting.Fun.value U (funBc T U hTU F.1) (Fin.append d x)
        else 0 := by
    have h1 : Setting.Fun.value U Fb (Fin.append d x) =
        ∑ j, (ε j : Bounded.KRCD U.hc G (Bounded.adjoinPt (U.C.base : Set M) (Fin.append d x))) *
          Bounded.valueAt U.hc G (Y j) (Fin.append d x) :=
      auxSignedRep_sum k ε Y hε (fun W => Bounded.valueAt U.hc G W.2 (Fin.append d x))
    rw [h1]
    by_cases hx : ∀ i, Valued.v (x i - a i) < Valued.v c
    · rw [ite_eq_left_iff.mpr (fun hn => absurd hx hn)]
      rw [funBc_value, hF]
      have h2 : Setting.Fun.value T (Quotient.mk _ (auxSignedRep k ε X)) (Fin.append d x) =
          ∑ j, (ε j : Bounded.KRCD T.hc G (Bounded.adjoinPt (T.C.base : Set M) (Fin.append d x))) *
            Bounded.valueAt T.hc G (X j) (Fin.append d x) :=
        auxSignedRep_sum k ε X hε (fun W => Bounded.valueAt T.hc G W.2 (Fin.append d x))
      rw [h2, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_intCast, restrictBallObj_valueAt U a c hc ha hcU _ d x,
        ite_eq_left_iff.mpr (fun hn => absurd hx hn), valueAt_extObj]
    · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hx)]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [restrictBallObj_valueAt U a c hc ha hcU _ d x,
        ite_eq_right_iff.mpr (fun hp => absurd hp hx), mul_zero]
  have hinv : FirstInv U mmSet Fb := by
    intro d d' x hdd'
    rw [hval d x, hval d' x]
    by_cases hx : ∀ i, Valued.v (x i - a i) < Valued.v c
    · rw [ite_eq_left_iff.mpr (fun hn => absurd hx hn),
        ite_eq_left_iff.mpr (fun hn => absurd hx hn)]
      exact firstInv_funBc hTU F.2 d d' x hdd'
    · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hx),
        ite_eq_right_iff.mpr (fun hp => absurd hp hx)]
      exact Agr.zero
  let Grep : IRep U n := ⟨Fb, hinv⟩
  refine ⟨Grep, rfl, ?_⟩
  refine ifn_ext fun x => ?_
  rw [valueKCC_mulIFn]
  by_cases hx : ∀ i, Valued.v (x i - a i) < Valued.v c
  · rw [valueKCC_indBall_mem a c hc ha hcU x hx, one_mul, ifnBc_mk, valueKCC_mk, valueKCC_mk]
    have hsl : lastSlice U Grep.1 x = lastSlice U (irepBc hTU F).1 x :=
      lastSlice_eq_of_agr Grep.1 x (lastSlice U (irepBc hTU F).1 x) (fun d => by
        change Agr U.hc (Setting.Fun.value U Fb (Fin.append d x)) _
        rw [hval d x, ite_eq_left_iff.mpr (fun hn => absurd hx hn)]
        exact (lastSlice_value (funBc T U hTU F.1) x d).symm)
    unfold kccAt
    congr 1
    exact Subtype.ext hsl
  · rw [valueKCC_indBall_not_mem a c hc ha hcU x hx, zero_mul, valueKCC_mk]
    have hsl : lastSlice U Grep.1 x = 0 :=
      lastSlice_zero_of_value (fun d => by
        change Setting.Fun.value U Fb (Fin.append d x) = 0
        rw [hval d x, ite_eq_right_iff.mpr (fun hp => absurd hp hx)])
    unfold kccAt
    convert map_zero (Ideal.Quotient.mk (fnVOIdeal (ext0 U x))) using 2
    exact Subtype.ext hsl

theorem irep_restrictBox {T U : Setting M} {n s : ℕ}
    (hTU : (T.C.base : Set M) ⊆ U.C.base) (F : IRep T n)
    (k : Fin s → ℕ) (ε : Fin s → ℤ)
    (X : ∀ j, DiamondCategory.VFObject (T.C.base : Set M) ((1 + n) + k j))
    (hε : ∀ j, ε j = 1 ∨ ε j = -1)
    (hF : F.1 = Quotient.mk _ (auxSignedRep k ε X))
    (E : VF M) (hE : E ≠ 0) (hEU : E.val ∈ (U.C.base : Set M)) :
    ∃ Grep : IRep U n,
      Grep.1 = Quotient.mk _ (auxSignedRep k ε
        (fun j => restrictBoxObj U E hE hEU (Bounded.extObj hTU (X j)))) ∧
      Submodule.Quotient.mk Grep =
        mulIFn U n (cBox U E hE hEU) (ifnBc hTU (Submodule.Quotient.mk F)) := by
  let Y : ∀ j, DiamondCategory.VFObject (U.C.base : Set M) ((1 + n) + k j) :=
    fun j => restrictBoxObj U E hE hEU (Bounded.extObj hTU (X j))
  let Fb : U.Fun (1 + n) := Quotient.mk _ (auxSignedRep k ε Y)
  have hval (d : Fin 1 → VF M) (x : Fin n → VF M) :
      Setting.Fun.value U Fb (Fin.append d x) =
        if InBox E x then
          Setting.Fun.value U (funBc T U hTU F.1) (Fin.append d x)
        else 0 := by
    have h1 : Setting.Fun.value U Fb (Fin.append d x) =
        ∑ j, (ε j : Bounded.KRCD U.hc G (Bounded.adjoinPt (U.C.base : Set M) (Fin.append d x))) *
          Bounded.valueAt U.hc G (Y j) (Fin.append d x) :=
      auxSignedRep_sum k ε Y hε (fun W => Bounded.valueAt U.hc G W.2 (Fin.append d x))
    rw [h1]
    by_cases hx : InBox E x
    · rw [ite_eq_left_iff.mpr (fun hn => absurd hx hn)]
      rw [funBc_value, hF]
      have h2 : Setting.Fun.value T (Quotient.mk _ (auxSignedRep k ε X)) (Fin.append d x) =
          ∑ j, (ε j : Bounded.KRCD T.hc G (Bounded.adjoinPt (T.C.base : Set M) (Fin.append d x))) *
            Bounded.valueAt T.hc G (X j) (Fin.append d x) :=
        auxSignedRep_sum k ε X hε (fun W => Bounded.valueAt T.hc G W.2 (Fin.append d x))
      rw [h2, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_intCast, restrictBoxObj_valueAt U E hE hEU _ d x,
        ite_eq_left_iff.mpr (fun hn => absurd hx hn), valueAt_extObj]
    · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hx)]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [restrictBoxObj_valueAt U E hE hEU _ d x,
        ite_eq_right_iff.mpr (fun hp => absurd hp hx), mul_zero]
  have hinv : FirstInv U mmSet Fb := by
    intro d d' x hdd'
    rw [hval d x, hval d' x]
    by_cases hx : InBox E x
    · rw [ite_eq_left_iff.mpr (fun hn => absurd hx hn),
        ite_eq_left_iff.mpr (fun hn => absurd hx hn)]
      exact firstInv_funBc hTU F.2 d d' x hdd'
    · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hx),
        ite_eq_right_iff.mpr (fun hp => absurd hp hx)]
      exact Agr.zero
  let Grep : IRep U n := ⟨Fb, hinv⟩
  refine ⟨Grep, rfl, ?_⟩
  refine ifn_ext fun x => ?_
  rw [valueKCC_mulIFn]
  by_cases hx : InBox E x
  · rw [valueKCC_cBox_mem E hE hEU x hx, one_mul, ifnBc_mk, valueKCC_mk, valueKCC_mk]
    have hsl : lastSlice U Grep.1 x = lastSlice U (irepBc hTU F).1 x :=
      lastSlice_eq_of_agr Grep.1 x (lastSlice U (irepBc hTU F).1 x) (fun d => by
        change Agr U.hc (Setting.Fun.value U Fb (Fin.append d x)) _
        rw [hval d x, ite_eq_left_iff.mpr (fun hn => absurd hx hn)]
        exact (lastSlice_value (funBc T U hTU F.1) x d).symm)
    unfold kccAt
    congr 1
    exact Subtype.ext hsl
  · rw [valueKCC_cBox_not_mem E hE hEU x hx, zero_mul, valueKCC_mk]
    have hsl : lastSlice U Grep.1 x = 0 :=
      lastSlice_zero_of_value (fun d => by
        change Setting.Fun.value U Fb (Fin.append d x) = 0
        rw [hval d x, ite_eq_right_iff.mpr (fun hp => absurd hp hx)])
    unfold kccAt
    convert map_zero (Ideal.Quotient.mk (fnVOIdeal (ext0 U x))) using 2
    exact Subtype.ext hsl

theorem irep_twistBox {T U : Setting M} {n s : ℕ}
    (hTU : (T.C.base : Set M) ⊆ U.C.base) (F : IRep T n)
    (k : Fin s → ℕ) (ε : Fin s → ℤ)
    (X : ∀ j, DiamondCategory.VFObject (T.C.base : Set M) ((1 + n) + k j))
    (hε : ∀ j, ε j = 1 ∨ ε j = -1)
    (hF : F.1 = Quotient.mk _ (auxSignedRep k ε X))
    (E : VF M) (hE : E ≠ 0) (hEU : E.val ∈ (U.C.base : Set M))
    (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (U.C.base : Set M)) :
    ∃ Grep : IRep U n,
      Grep.1 = Quotient.mk _ (auxSignedRep k ε
        (fun j => (twistTransport U a ha).push (k j)
          (restrictBoxObj U E hE hEU (Bounded.extObj hTU (X j))))) ∧
      Submodule.Quotient.mk Grep =
        twistIFn U a ha (mulIFn U n (cBox U E hE hEU) (ifnBc hTU (Submodule.Quotient.mk F))) := by
  obtain ⟨Gbox, hGbox1, hGbox2⟩ := irep_restrictBox hTU F k ε X hε hF E hE hEU
  refine ⟨twistIRep U a ha Gbox, ?_, ?_⟩
  · change FourierSection4.Bdd.twist U a ha Gbox.1 = _
    rw [← twistTransport_fn_eq U a ha Gbox.1, hGbox1]
    exact congrArg (Quotient.mk _) (auxSignedRep_push (twistTransport U a ha) k ε _)
  · rw [← hGbox2, twistIFn_mk]

end RestrictedReps

/-! ### Part 3: 4-block signed sums, `spPsi` integration, and `fourierDx` linearity -/

section FourBlock

/-- Index equivalence for a 4-block family `(r₁ + r₂) + (r₁ + r₂)`. -/
def fourEquiv (r₁ r₂ : ℕ) :
    ((Fin r₁ ⊕ Fin r₂) ⊕ (Fin r₁ ⊕ Fin r₂)) ≃ Fin ((r₁ + r₂) + (r₁ + r₂)) :=
  (Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv

def fourSign {r₁ r₂ : ℕ} (ε₁ : Fin r₁ → ℤ) (ε₂ : Fin r₂ → ℤ)
    (i : Fin ((r₁ + r₂) + (r₁ + r₂))) : ℤ :=
  match (fourEquiv r₁ r₂).symm i with
  | Sum.inl (Sum.inl j) => ε₁ j
  | Sum.inl (Sum.inr j) => -ε₂ j
  | Sum.inr (Sum.inl j) => -ε₁ j
  | Sum.inr (Sum.inr j) => ε₂ j

theorem fourSign_eq {r₁ r₂ : ℕ} {ε₁ : Fin r₁ → ℤ} {ε₂ : Fin r₂ → ℤ}
    (hε₁ : ∀ j, ε₁ j = 1 ∨ ε₁ j = -1) (hε₂ : ∀ j, ε₂ j = 1 ∨ ε₂ j = -1)
    (i : Fin ((r₁ + r₂) + (r₁ + r₂))) :
    fourSign ε₁ ε₂ i = 1 ∨ fourSign ε₁ ε₂ i = -1 := by
  unfold fourSign
  rcases (fourEquiv r₁ r₂).symm i with (j | j) | (j | j)
  · exact hε₁ j
  · rcases hε₂ j with h | h <;> simp [h]
  · rcases hε₁ j with h | h <;> simp [h]
  · exact hε₂ j

theorem sum_four_families {A : Type} [Ring A] {r₁ r₂ : ℕ}
    (ε₁ : Fin r₁ → ℤ) (ε₂ : Fin r₂ → ℤ)
    (V₁ V₁' : Fin r₁ → A) (V₂ V₂' : Fin r₂ → A) :
    let V : Fin ((r₁ + r₂) + (r₁ + r₂)) → A := fun i =>
      match (fourEquiv r₁ r₂).symm i with
      | Sum.inl (Sum.inl j) => V₁ j
      | Sum.inl (Sum.inr j) => V₂ j
      | Sum.inr (Sum.inl j) => V₁' j
      | Sum.inr (Sum.inr j) => V₂' j
    (∑ i, (fourSign ε₁ ε₂ i : A) * V i) =
      ((∑ j, (ε₁ j : A) * V₁ j) - (∑ j, (ε₂ j : A) * V₂ j)) -
      ((∑ j, (ε₁ j : A) * V₁' j) - (∑ j, (ε₂ j : A) * V₂' j)) := by
  intro V
  rw [← (fourEquiv r₁ r₂).sum_comp]
  simp only [fourSign, V, Equiv.symm_apply_apply, Fintype.sum_sum_type, Int.cast_neg, neg_mul,
    Finset.sum_neg_distrib]
  abel

end FourBlock

section LocalHelpers

theorem mulOPowCode_volL_dx {p k : ℕ} (n : ℕ) (rIdx : Fin p) {A : VFCode p 0 k} (hA : A.IsQF)
    (L : PointedLocalField) (b : Fin p → L.carrier) (hr : b rIdx ≠ 0) :
    qInvSqrt L.carrier ^ (n + k) * ((mulOPowCode n rIdx A).volL L b Fin.elim0).toReal =
      (dxMeasure L.carrier n (cube L.carrier 0 (ordZ L.carrier (b rIdx)))).toReal *
        (qInvSqrt L.carrier ^ k * (A.volL L b Fin.elim0).toReal) := by
  have hdx : (dxMeasure L.carrier n (cube L.carrier 0 (ordZ L.carrier (b rIdx)))).toReal =
      qInvSqrt L.carrier ^ n * (haarPi L.carrier n (cube L.carrier 0 (ordZ L.carrier (b rIdx)))).toReal := by
    unfold dxMeasure
    simp only [Measure.smul_apply, smul_eq_mul]
    have hqnn : 0 ≤ qInvSqrt L.carrier ^ n :=
      pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) n
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hqnn]
  rw [mulOPowCode_volL n rIdx hA L b hr, ENNReal.toReal_mul, hdx, pow_add]
  ring

section FieldHelpers

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem spPsi_eq_finset_sum (f : K → ℝ) (ψ : AddChar K ℂ)
    (S : Finset (K ⧸ mmSub K)) (hS : ∀ q : K ⧸ mmSub K, q ∉ S → f (Quotient.out q) = 0) :
    spPsi f ψ = ∑ q ∈ S, (f (Quotient.out q) : ℂ) * ψ (Quotient.out q) := by
  unfold spPsi
  rw [finsum_eq_sum_of_support_subset _ (s := S)]
  intro q hq
  by_contra hnot
  exact hq (by simp [hS q hnot])

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem spPsi_mul_left (a : ℝ) (f : K → ℝ) (ψ : AddChar K ℂ) :
    (a : ℂ) * spPsi f ψ = spPsi (fun d => a * f d) ψ := by
  unfold spPsi
  rw [mul_comm, finsum_mul]
  refine finsum_congr fun q => ?_
  rw [Complex.ofReal_mul]
  ring

theorem exists_dot_bound {n : ℕ} (a : Fin n → K) {E : K} (hE : E ≠ 0) :
    ∃ W : K, W ≠ 0 ∧ ∀ x : Fin n → K, (∀ i, vL K (x i) ≤ vL K E) →
      vL K (dot K a x) ≤ vL K W := by
  obtain ⟨e, he, hae, _⟩ := exists_vL_bound_pair K a (0 : Fin n → K)
  refine ⟨e * E, mul_ne_zero he hE, fun x hx => ?_⟩
  unfold dot
  rw [map_mul]
  refine Valuation.map_sum_le (vL K) fun i _ => ?_
  rw [map_mul]
  exact mul_le_mul' (hae i) (hx i)

variable [MeasurableSpace K] [BorelSpace K]

theorem integral_spPsi_eq_spPsi_integral {n : ℕ} (ψ : AddChar K ℂ)
    {U : Set (Fin n → K)} (hU : MeasurableSet U) (c : K → (Fin n → K) → ℝ)
    (S : Finset (K ⧸ mmSub K))
    (hsupp : ∀ x ∈ U, ∀ q : K ⧸ mmSub K, q ∉ S → c (Quotient.out q) x = 0)
    (hint : ∀ q ∈ S, IntegrableOn (fun x => c (Quotient.out q) x) U (dxMeasure K n)) :
    (∫ x in U, spPsi (fun d => c d x) ψ ∂(dxMeasure K n) =
      spPsi (fun d => ∫ x in U, c d x ∂(dxMeasure K n)) ψ) ∧
    (Function.support fun q : K ⧸ mmSub K =>
      ∫ x in U, c (Quotient.out q) x ∂(dxMeasure K n)).Finite := by
  have hzero (q : K ⧸ mmSub K) (hq : q ∉ S) :
      ∫ x in U, c (Quotient.out q) x ∂(dxMeasure K n) = 0 := by
    have heq : Set.EqOn (fun x => c (Quotient.out q) x) (fun _ => (0 : ℝ)) U :=
      fun x hx => hsupp x hx q hq
    rw [setIntegral_congr_fun hU heq]
    simp
  have hfin : (Function.support fun q : K ⧸ mmSub K =>
      ∫ x in U, c (Quotient.out q) x ∂(dxMeasure K n)).Finite :=
    S.finite_toSet.subset fun q hq => by
      by_contra hnot
      exact hq (hzero q hnot)
  refine ⟨?_, hfin⟩
  rw [spPsi_eq_finset_sum K _ ψ S hzero]
  have hcon : Set.EqOn (fun x => spPsi (fun d => c d x) ψ)
      (fun x => ∑ q ∈ S, (c (Quotient.out q) x : ℂ) * ψ (Quotient.out q)) U :=
    fun x hx => spPsi_eq_finset_sum K _ ψ S (hsupp x hx)
  have hintC (q : K ⧸ mmSub K) (hq : q ∈ S) :
      IntegrableOn (fun x => (c (Quotient.out q) x : ℂ) * ψ (Quotient.out q)) U (dxMeasure K n) :=
    ((hint q hq).ofReal).mul_const (ψ (Quotient.out q))
  calc ∫ x in U, spPsi (fun d => c d x) ψ ∂(dxMeasure K n)
      = ∫ x in U, ∑ q ∈ S, (c (Quotient.out q) x : ℂ) * ψ (Quotient.out q) ∂(dxMeasure K n) :=
        setIntegral_congr_fun hU hcon
    _ = ∑ q ∈ S, ∫ x in U, (c (Quotient.out q) x : ℂ) * ψ (Quotient.out q) ∂(dxMeasure K n) :=
        integral_finsetSum S hintC
    _ = ∑ q ∈ S, ((∫ x in U, c (Quotient.out q) x ∂(dxMeasure K n) : ℝ) : ℂ) * ψ (Quotient.out q) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [integral_mul_const]
        congr 1
        exact integral_ofReal

open private cube_subset_of_mem_of_le schwartz_eq_sum_cube_indicators
  from SpecializingHK.PaperII.Section5.Schwartz

private theorem integrable_cubeIndicator_mul_psi (ψ : AddChar K ℂ) (hψ : ψ ∈ Psi K)
    {n : ℕ} (a y : Fin n → K) (γ : ℤ) :
    Integrable (fun x : Fin n → K => (cube K a γ).indicator (1 : (Fin n → K) → ℂ) x * ψ (dot K x y))
      (dxMeasure K n) := by
  obtain ⟨e, he, hye, _⟩ := exists_vL_bound_pair K y (0 : Fin n → K)
  let γ' : ℤ := max γ (ordZ K e⁻¹)
  have hle : γ ≤ γ' := le_max_left _ _
  obtain ⟨r, hr, hrγ'⟩ := ordZ_surjective (L := K) γ'
  have hry : ∀ i, vL K r * vL K (y i) ≤ 1 := by
    intro i
    have hre : vL K r ≤ vL K e⁻¹ :=
      (vL_le_iff hr (inv_ne_zero he)).mpr (by rw [hrγ']; exact le_max_right _ _)
    calc vL K r * vL K (y i)
        ≤ vL K e⁻¹ * vL K e := mul_le_mul' hre (hye i)
      _ = 1 := by rw [map_inv₀, inv_mul_cancel₀ ((vL K).ne_zero_iff.mpr he)]
  obtain ⟨s, hsub, _, hcov⟩ := exists_cube_partition K a hle
  have hunion : cube K a γ = ⋃ b ∈ s, cube K b γ' := by
    ext x
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · exact hcov x
    · rintro ⟨b, hbs, hxb⟩
      exact cube_subset_of_mem_of_le K (hsub b hbs) hle hxb
  have hconst (b : Fin n → K) (x : Fin n → K) (hx : x ∈ cube K b γ') :
      ψ (dot K x y) = ψ (dot K b y) := by
    have hxb : ∀ i, vL K (x i - b i) < vL K r :=
      (cube_mem_iff_vL_lt K b hr x).mp (hrγ'.symm ▸ hx)
    have hdiff : dot K x y - dot K b y ∈ maxIdeal K := by
      change vL K (dot K x y - dot K b y) < 1
      have hsum : dot K x y - dot K b y = ∑ i : Fin n, (x i - b i) * y i := by
        unfold dot
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsum]
      refine Valuation.map_sum_lt (vL K) one_ne_zero fun i _ => ?_
      rw [map_mul]
      by_cases hyi : y i = 0
      · rw [hyi, map_zero, mul_zero]; exact zero_lt_one
      · have hpos : (0 : _) < vL K (y i) := zero_lt_iff.mpr ((vL K).ne_zero_iff.mpr hyi)
        calc vL K (x i - b i) * vL K (y i)
            < vL K r * vL K (y i) := mul_lt_mul_of_pos_right (hxb i) hpos
          _ ≤ 1 := hry i
    rw [show dot K x y = dot K b y + (dot K x y - dot K b y) by ring,
      AddChar.map_add_eq_mul, hψ.1 _ hdiff, mul_one]
  have hint_on : IntegrableOn (fun x : Fin n → K => ψ (dot K x y)) (cube K a γ) (dxMeasure K n) := by
    rw [hunion]
    refine integrableOn_finset_iUnion.mpr fun b _ => ?_
    exact (integrableOn_const (dxMeasure_cube_ne_top K b γ')).congr_fun
      (fun x hx => (hconst b x hx).symm) (measurableSet_cube K b γ')
  have hfun : (fun x : Fin n → K => (cube K a γ).indicator (1 : (Fin n → K) → ℂ) x * ψ (dot K x y)) =
      (cube K a γ).indicator (fun x => ψ (dot K x y)) := by
    funext x
    by_cases hx : x ∈ cube K a γ <;> simp [hx]
  rw [hfun, integrable_indicator_iff (measurableSet_cube K a γ)]
  exact hint_on

theorem integrable_schwartz_mul_psi (ψ : AddChar K ℂ) (hψ : ψ ∈ Psi K)
    {n : ℕ} (φ : schwartzBruhat K n) (y : Fin n → K) :
    Integrable (fun x : Fin n → K => φ.1 x * ψ (dot K x y)) (dxMeasure K n) := by
  obtain ⟨γ, s, hs⟩ := schwartz_eq_sum_cube_indicators K φ.2
  have hfun : (fun x : Fin n → K => φ.1 x * ψ (dot K x y)) =
      fun x => ∑ a ∈ s, φ.1 a * ((cube K a γ).indicator (1 : (Fin n → K) → ℂ) x * ψ (dot K x y)) := by
    funext x
    rw [congrFun hs x, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [mul_assoc]
  rw [hfun]
  exact integrable_finsetSum s fun a _ =>
    (integrable_cubeIndicator_mul_psi K ψ hψ a y γ).const_mul (φ.1 a)

theorem fourierDx_add (ψ : AddChar K ℂ) (hψ : ψ ∈ Psi K) {n : ℕ}
    (φ₁ φ₂ : schwartzBruhat K n) (y : Fin n → K) :
    fourierDx K ψ (φ₁ + φ₂ : schwartzBruhat K n).1 y =
      fourierDx K ψ φ₁.1 y + fourierDx K ψ φ₂.1 y := by
  unfold fourierDx
  simp only [Submodule.coe_add, Pi.add_apply, add_mul]
  exact integral_add (integrable_schwartz_mul_psi K ψ hψ φ₁ y)
    (integrable_schwartz_mul_psi K ψ hψ φ₂ y)

theorem fourierDx_smul (ψ : AddChar K ℂ) {n : ℕ}
    (c : ℂ) (φ : schwartzBruhat K n) (y : Fin n → K) :
    fourierDx K ψ (c • φ : schwartzBruhat K n).1 y = c * fourierDx K ψ φ.1 y := by
  unfold fourierDx
  simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c _

end FieldHelpers

end LocalHelpers

end SpecializingHK.PaperIII.Section3.UniformAux
