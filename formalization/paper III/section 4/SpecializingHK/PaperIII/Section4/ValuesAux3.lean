import SpecializingHK.PaperIII.Section4.ValuesAux1

/-!
# Auxiliary lemmas for `Section4.Values`: `redObject` and Proposition 4.6 (4)

For a residue set `Ȳ ⊆ 𝕂^n` definable over `K`, we construct:
* `redPreimage Y = {x ∈ 𝒪^n | res(x) ∈ Y}` and `redObject_aux Y hY : VFObject K n` with zero
  labels and trivial volume form `1` (additively `0`), together with `redObject_aux_mem`,
  `redObject_aux_form`, and scissor additivity on finite pairwise disjoint unions.
* A general degree-`n` label-dropping isomorphism (`labelDrop_iso_any`) and finite coordinatewise
  translations by `+1` on subsets `I ⊆ Fin n` (`shift_finset_iso`) via `rvLabelTranslation`.
* Decomposition of `Y` into pairwise disjoint pieces `zeroPiece Y I = {y ∈ Y | ∀ i, y i = 0 ↔ i ∈ I}`.
  Shifting coordinates in `I` by `+1` turns `redObject_aux (zeroPiece Y I)` into the lift of a
  bounded RV-chart `pieceChart Y hY I` whose `ev^ℤ` equals `[zeroPiece Y I]` (computed by comparing
  term-by-term with `constOneChart n` via `rvtPow_unit_mem_base` and Lemma 4.1 (2)).
* Summing over `I : Finset (Fin n)` and multiplying by `𝐨_0^{-n}` yields **Proposition 4.6 (4)**:
  `μ_K(⟦Ȳ⟧) = [Ȳ]`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.Section4.ResiduePurity
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 (VF vfValue finiteValue Gamma)
open DiamondIntegral.Section4 DiamondIntegral.Section4.RVMeasuredCharts
open DiamondIntegral.Section4.RVBoundedCharts
open DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section7
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section3 SpecializingHK.PaperI.Section5
open SpecializingHK.PaperIII.Section3
open FourierSection2

namespace SpecializingHK.PaperIII.Section4

/-! ### `LRV` helper formulas and `join` predicate -/

section LRVHelpers3

private def lrvRv3 {α : Type} (a : LRV.Term α) : LRV.Term α :=
  Term.func Fn.rvMap ![a]

private def lrvRVOne3 {α : Type} : LRV.Term α :=
  Term.func Fn.rvOne Fin.elim0

private def lrvRVZero3 {α : Type} : LRV.Term α :=
  Term.func Fn.rvZero Fin.elim0

private def lrvRVMul3 {α : Type} (a b : LRV.Term α) : LRV.Term α :=
  Term.func Fn.rvMul ![a, b]

private def lrvLe3 {α : Type} (a b : LRV.Term α) : LRV.Formula α :=
  Relations.formula₂ Rel.rvLe a b

private def lrvMemVF3 {α : Type} (a : LRV.Term α) : LRV.Formula α :=
  Relations.formula₁ Rel.memVF a

private def lrvMemRV3 {α : Type} (a : LRV.Term α) : LRV.Formula α :=
  Relations.formula₁ Rel.memRV a

private def lrvFinAnd3 {α : Type} : ∀ {n : ℕ}, (Fin n → LRV.Formula α) → LRV.Formula α
  | 0, _ => ⊤
  | _ + 1, f => f 0 ⊓ lrvFinAnd3 (fun i => f i.succ)

private theorem realize_lrvRv3 {M α : Type} [LRV.Structure M] (z : α → M) (a : LRV.Term α) :
    (lrvRv3 a).realize z = iRv (a.realize z) :=
  Term.realize_functions_apply₁ (L := LRV) (f := Fn.rvMap) (t := a) (v := z)

private theorem realize_lrvRVOne3 {M α : Type} [LRV.Structure M] (z : α → M) :
    (lrvRVOne3 : LRV.Term α).realize z = iRVOne := by
  change Structure.funMap (L := LRV) Fn.rvOne _ = Structure.funMap (L := LRV) Fn.rvOne _
  congr; funext i; exact i.elim0

private theorem realize_lrvRVZero3 {M α : Type} [LRV.Structure M] (z : α → M) :
    (lrvRVZero3 : LRV.Term α).realize z = iRVZero := by
  change Structure.funMap (L := LRV) Fn.rvZero _ = Structure.funMap (L := LRV) Fn.rvZero _
  congr; funext i; exact i.elim0

private theorem realize_lrvRVMul3 {M α : Type} [LRV.Structure M] (z : α → M)
    (a b : LRV.Term α) :
    (lrvRVMul3 a b).realize z = iRVMul (a.realize z) (b.realize z) :=
  Term.realize_functions_apply₂ (L := LRV) (f := Fn.rvMul) (t₁ := a) (t₂ := b) (v := z)

private theorem realize_lrvLe3 {M α : Type} [LRV.Structure M] (z : α → M) (a b : LRV.Term α) :
    (lrvLe3 a b).Realize z ↔ iLe (a.realize z) (b.realize z) :=
  Formula.realize_rel₂ (L := LRV) (R := Rel.rvLe) (t₁ := a) (t₂ := b) (v := z)

private theorem realize_lrvMemVF3 {M α : Type} [LRV.Structure M] (z : α → M) (a : LRV.Term α) :
    (lrvMemVF3 a).Realize z ↔ iVF (a.realize z) :=
  Formula.realize_rel₁ (L := LRV) (R := Rel.memVF) (t := a) (v := z)

private theorem realize_lrvMemRV3 {M α : Type} [LRV.Structure M] (z : α → M) (a : LRV.Term α) :
    (lrvMemRV3 a).Realize z ↔ iRV (a.realize z) :=
  Formula.realize_rel₁ (L := LRV) (R := Rel.memRV) (t := a) (v := z)

private theorem realize_lrvFinAnd3 {M α : Type} [LRV.Structure M] (z : α → M) :
    ∀ {n : ℕ} (f : Fin n → LRV.Formula α), (lrvFinAnd3 f).Realize z ↔ ∀ i, (f i).Realize z
  | 0, _ => ⟨fun _ i => i.elim0, fun _ => Formula.realize_top.mpr trivial⟩
  | _ + 1, f => by
      rw [lrvFinAnd3, Formula.realize_inf, realize_lrvFinAnd3 z (fun i => f i.succ),
        Fin.forall_fin_succ]

private theorem forall_join {α : Type*} (P : α → Prop) (n : ℕ) :
    ∀ (m : ℕ) (u : Fin m → α) (y : Fin n → α),
      (∀ i, P (u i)) → (∀ i, P (y i)) → ∀ j, P (FiniteTupleBlocks.join n m u y j)
  | 0, _, _, _, hy, j => hy j
  | m + 1, u, y, hu, hy, j =>
      Fin.cases (hu 0) (fun k => forall_join P n m (Fin.tail u) y (fun i => hu i.succ) hy k) j

private theorem KL_pow_half {k : Type} [Field k] (n : ℕ) :
    (KL (ConsSet.pt k) false (1 / 2)) ^ n = KL (ConsSet.pt k) false ((n : ℚ) / 2) := by
  induction n with
  | zero =>
      simp only [pow_zero, Nat.cast_zero, zero_div]
      exact (KL_zero_v (ConsSet.pt k) false).symm
  | succ n ih =>
      rw [pow_succ, ih, ← KR.L_add]
      congr 1
      push_cast
      ring

end LRVHelpers3

/-! ### Valuation subring and residue reduction helpers -/

section ResidueReduction

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- Membership in the valuation subring `𝒪` is equivalent to `1 ≤ vfValue x` (additively `v(x) ≥ 0`). -/
theorem mem_valuationSubring_iff_one_le (x : VF M) :
    x ∈ (Values.presentationValuation (M := M)).valuationSubring ↔ (1 : Gamma M).val ≤ vfValue x := by
  rw [Valuation.mem_valuationSubring_iff]
  change ambientValuation x ≤ 1 ↔ _
  rw [← map_one ambientValuation, ← LaurentSetting.vfValue_le_iff_ambientValuation,
    show vfValue (1 : VF M) = (1 : Gamma M).val from Values.vf_value_one.trans Values.gamma_val_one.symm]

/-- Membership in `𝒪` in terms of `iLe iRVOne (iRv x.val)`. -/
theorem mem_valuationSubring_iff_iLe (x : VF M) :
    x ∈ (Values.presentationValuation (M := M)).valuationSubring ↔ iLe iRVOne (iRv x.val) := by
  rw [mem_valuationSubring_iff_one_le]
  change (1 : Gamma M).val ≤ Values.vrv (CanonicalRV.encodedRv x) ↔ _
  rw [Values.gamma_val_one, ← RVOperations.vrv_one, Values.vrv_le_iff 1 (CanonicalRV.encodedRv x),
    RVOperations.one_val]
  rfl

/-- For `x ∈ 𝒪`, `ambientValuation x = 1` iff `iLe (iRv x.val) iRVOne`. -/
theorem ambientValuation_eq_one_iff_iLe {x : VF M}
    (hx : x ∈ (Values.presentationValuation (M := M)).valuationSubring) :
    Values.presentationValuation x = 1 ↔ iLe (iRv x.val) iRVOne := by
  have hle : ambientValuation x ≤ ambientValuation (1 : VF M) := by
    rw [map_one]
    exact (Valuation.mem_valuationSubring_iff _ x).mp hx
  have hge : ambientValuation (1 : VF M) ≤ ambientValuation x ↔ iLe (iRv x.val) iRVOne := by
    rw [← LaurentSetting.vfValue_le_iff_ambientValuation]
    change Values.vrv (CanonicalRV.encodedRv x) ≤ Values.vrv (CanonicalRV.encodedRv (1 : VF M)) ↔ _
    rw [Values.vf_value_one, ← RVOperations.vrv_one, Values.vrv_le_iff (CanonicalRV.encodedRv x) 1,
      RVOperations.one_val]
    rfl
  constructor
  · intro h1
    exact hge.mp (by change ambientValuation 1 ≤ ambientValuation x; rw [map_one]; exact h1.ge)
  · intro hle'
    have hge' : ambientValuation (1 : VF M) ≤ ambientValuation x := hge.mpr hle'
    rw [map_one] at hle hge'
    exact le_antisymm hle hge'

/-- For `x ∈ 𝒪`, `residueRV (res x)` is `encodedRv x` if `iLe (iRv x.val) iRVOne` and `0` otherwise. -/
theorem residueRV_residue_eq {x : VF M}
    (hx : x ∈ (Values.presentationValuation (M := M)).valuationSubring) :
    (residueRV (IsLocalRing.residue _ ⟨x, hx⟩)).val =
      if iLe (iRv x.val) iRVOne then iRv x.val else iRVZero := by
  change (CanonicalResidue.toRV Values.presentationValuation Values.presentation_compatible
      (IsLocalRing.residue _ ⟨x, hx⟩)).val = _
  rw [CanonicalResidue.toRV_residue]
  change (if Values.presentationValuation x = 1 then CanonicalRV.encodedRv x
      else ValuedModelMap.zeroRV).val = _
  by_cases h : iLe (iRv x.val) iRVOne
  · have h1 : Values.presentationValuation x = 1 := (ambientValuation_eq_one_iff_iLe hx).mpr h
    simp [h, h1, CanonicalRV.encodedRv]
  · have h1 : Values.presentationValuation x ≠ 1 := fun heq => h ((ambientValuation_eq_one_iff_iLe hx).mp heq)
    simp [h, h1, ValuedModelMap.zeroRV]

/-- Definable reduction map on `M` taking `x ∈ 𝒪` to `(residueRV (res x)).val`. -/
def redRV (m : M) : M :=
  if iLe (iRv m) iRVOne then iRv m else iRVZero

omit [M ⊨ Axioms.ACVF] in
/-- Each coordinate map `z ↦ redRV (z i)` is `S`-definable in `LRV`. -/
theorem definableFun_redRV (S : Set M) {n : ℕ} (i : Fin n) :
    S.DefinableFun LRV (fun z : Fin n → M => redRV (z i)) := by
  have hp : S.Definable LRV {z : Fin n → M | iLe (iRv (z i)) iRVOne} := by
    let φ : LRV.Formula (Fin n) := lrvLe3 (lrvRv3 (Term.var i)) lrvRVOne3
    have hφ : S.Definable LRV {z : Fin n → M | φ.Realize z} :=
      (Set.empty_definable_iff.mpr ⟨φ, rfl⟩).mono (Set.empty_subset _)
    convert hφ using 1
    ext z
    simp only [φ, realize_lrvLe3, realize_lrvRv3, realize_lrvRVOne3, Term.realize_var]
  have hf : S.DefinableFun LRV (fun z : Fin n → M => iRv (z i)) :=
    (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.rvMap)).comp
      (fun j : Fin 1 => by fin_cases j; exact Set.DefinableFun.proj LRV)
  have hg : S.DefinableFun LRV (fun _ : Fin n → M => (iRVZero : M)) :=
    (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.rvZero)).comp
      (fun j => j.elim0)
  exact Set.DefinableFun.ite hp hf hg

/-- If `x ∈ 𝒪` has nonzero residue `z = res x ≠ 0`, then `rv x = residueRV z`. -/
theorem rv_eq_residueRV_of_residue_ne_zero {x : VF M}
    (hx : x ∈ (Values.presentationValuation (M := M)).valuationSubring)
    (hne : IsLocalRing.residue _ (⟨x, hx⟩ : (Values.presentationValuation (M := M)).valuationSubring) ≠ 0) :
    DiamondIntegral.Section2.rv M x =
      residueRV (IsLocalRing.residue _ (⟨x, hx⟩ : (Values.presentationValuation (M := M)).valuationSubring)) := by
  have hunit : Values.presentationValuation x = 1 :=
    (CanonicalResidue.residue_nonzero_iff Values.presentationValuation
      (⟨x, hx⟩ : (Values.presentationValuation (M := M)).valuationSubring)).mp hne
  have h := CanonicalResidue.toRV_residue Values.presentationValuation Values.presentation_compatible ⟨x, hx⟩
  change residueRV (IsLocalRing.residue _ ⟨x, hx⟩) =
    if Values.presentationValuation x = 1 then CanonicalRV.encodedRv x else ValuedModelMap.zeroRV at h
  simp only [hunit, ↓reduceIte] at h
  exact h.symm

/-- If `rv x = residueRV z` with `z ≠ 0`, then `x ∈ 𝒪` and `res x = z`. -/
theorem mem_valuationSubring_and_residue_of_rv_eq_residueRV {x : VF M} {z : Res M} (hz : z ≠ 0)
    (hrv : DiamondIntegral.Section2.rv M x = residueRV z) :
    ∃ hx : x ∈ (Values.presentationValuation (M := M)).valuationSubring,
      IsLocalRing.residue _ ⟨x, hx⟩ = z := by
  have hu : iUnits (residueRV z).val :=
    (CanonicalResidue.toRV_units_iff Values.presentationValuation
      Values.presentation_compatible z).mpr hz
  have hle := (GuardedRVNormalForm.units_iff_nonzero_orders (residueRV z)).mp hu
  have hv1 : Values.vrv (residueRV z) = (1 : Gamma M).val := by
    rw [le_antisymm ((Values.vrv_le_iff _ 1).mpr hle.2.1) ((Values.vrv_le_iff 1 _).mpr hle.2.2),
      RVOperations.vrv_one, Values.gamma_val_one]
  have hvf1 : vfValue x = (1 : Gamma M).val := by
    change Values.vrv (DiamondIntegral.Section2.rv M x) = _
    rw [hrv, hv1]
  have hx : x ∈ (Values.presentationValuation (M := M)).valuationSubring :=
    (mem_valuationSubring_iff_one_le x).mpr hvf1.ge
  have hval1 : Values.presentationValuation x = 1 := by
    refine (ambientValuation_eq_one_iff_iLe hx).mpr ?_
    have hle1 : Values.vrv (CanonicalRV.encodedRv x) ≤ Values.vrv (1 : CanonicalRV.RVSort M) := by
      rw [RVOperations.vrv_one, ← Values.gamma_val_one]
      exact hvf1.le
    have hle2 := (Values.vrv_le_iff (CanonicalRV.encodedRv x) 1).mp hle1
    rw [RVOperations.one_val] at hle2
    exact hle2
  have hres : residueRV (IsLocalRing.residue _ ⟨x, hx⟩) = residueRV z := by
    have h := CanonicalResidue.toRV_residue Values.presentationValuation
      Values.presentation_compatible ⟨x, hx⟩
    change residueRV (IsLocalRing.residue _ ⟨x, hx⟩) =
      if Values.presentationValuation x = 1 then CanonicalRV.encodedRv x else ValuedModelMap.zeroRV at h
    simp only [hval1, ↓reduceIte] at h
    exact h.trans hrv
  exact ⟨hx, residueRV_injective hres⟩

/-- A nonzero residue `z : Res M` gives a proper RV-code `(residueRV z).val` with `codeValue = 1`. -/
theorem nonzeroRV_and_codeValue_residueRV {z : Res M} (hz : z ≠ 0) :
    NonzeroRV (residueRV z).val ∧ codeValue (residueRV z).val = 1 := by
  have hu : iUnits (residueRV z).val :=
    (CanonicalResidue.toRV_units_iff Values.presentationValuation
      Values.presentation_compatible z).mpr hz
  have hle := (GuardedRVNormalForm.units_iff_nonzero_orders (residueRV z)).mp hu
  have hv1 : Values.vrv (residueRV z) = (1 : Gamma M).val := by
    rw [le_antisymm ((Values.vrv_le_iff _ 1).mpr hle.2.1) ((Values.vrv_le_iff 1 _).mpr hle.2.2),
      RVOperations.vrv_one, Values.gamma_val_one]
  have hnz : NonzeroRV (residueRV z).val :=
    ⟨(residueRV z).property, fun h0 => hz ((residueRV_eq_zero z).mp (Subtype.ext (h0.trans RVOperations.zero_val.symm)))⟩
  refine ⟨hnz, ?_⟩
  simp only [codeValue, hnz, ↓reduceDIte]
  exact Subtype.ext hv1

end ResidueReduction

/-! ### `redPreimage`, `redObject_aux`, and scissor additivity -/

namespace LaurentSetting

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)

/-- The preimage `red⁻¹(Y) = {x ∈ 𝒪^n | res(x) ∈ Y}` in `VF^n`. -/
def redPreimage {n : ℕ} (Y : Set (Fin n → Res M)) : Set (Fin n → VF M) :=
  {x | ∃ hx : ∀ i, x i ∈ (Values.presentationValuation (M := M)).valuationSubring,
    (fun i => IsLocalRing.residue _ ⟨x i, hx i⟩) ∈ Y}

/-- `vfValues '' redPreimage Y` is definable over `K` whenever `Y` is `ResDef` over `K`. -/
theorem redPreimage_definable {n : ℕ} {Y : Set (Fin n → Res M)}
    (hY : ResDef (L.S.base : Set M) Y) :
    (L.S.base : Set M).Definable LRV (vfValues '' redPreimage Y) := by
  obtain ⟨A, hYA⟩ := hY
  let F : (Fin n → M) → (Fin n → M) := fun z i => redRV (z i)
  have hF : (L.S.base : Set M).DefinableMap LRV F := fun i => definableFun_redRV _ i
  have hpre : (L.S.base : Set M).Definable LRV (F ⁻¹' (rawRVSpace (M := M) n).preimage A.carrier) :=
    A.definable.preimage_map hF
  let φ : LRV.Formula (Fin n) :=
    lrvFinAnd3 fun i => lrvMemVF3 (Term.var i) ⊓ lrvLe3 lrvRVOne3 (lrvRv3 (Term.var i))
  have hφ : (L.S.base : Set M).Definable LRV {z : Fin n → M | φ.Realize z} :=
    (Set.empty_definable_iff.mpr ⟨φ, rfl⟩).mono (Set.empty_subset _)
  have hint := hφ.inter hpre
  convert hint using 1
  ext z
  simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
    φ, realize_lrvFinAnd3, Formula.realize_inf, realize_lrvMemVF3, realize_lrvLe3,
    realize_lrvRVOne3, realize_lrvRv3, Term.realize_var]
  constructor
  · rintro ⟨x, ⟨hx, hres⟩, rfl⟩
    refine ⟨fun i => ⟨(x i).property, (mem_valuationSubring_iff_iLe (x i)).mp (hx i)⟩, ?_⟩
    let u : Fin n → CanonicalRV.RVSort M := fun i => residueRV (IsLocalRing.residue _ ⟨x i, hx i⟩)
    have hFu : F (vfValues x) = rvValues u := by
      funext i
      exact (residueRV_residue_eq (hx i)).symm
    have hdom : F (vfValues x) ∈ (rawRVSpace (M := M) n).domain := ⟨u, hFu.symm⟩
    refine ⟨hdom, ?_⟩
    have hdec : (rawRVSpace (M := M) n).decode ⟨F (vfValues x), hdom⟩ = u := by
      apply rvValues_injective
      exact (SpecialTransformations.Section4.rvValues_decode ⟨F (vfValues x), hdom⟩).trans hFu
    change (rawRVSpace (M := M) n).decode ⟨F (vfValues x), hdom⟩ ∈ A.carrier
    rw [hdec]
    rw [hYA] at hres
    exact hres
  · rintro ⟨hVFO, ⟨hdom, hA⟩⟩
    let x : Fin n → VF M := fun i => ⟨z i, (hVFO i).1⟩
    have hxz : vfValues x = z := rfl
    have hx : ∀ i, x i ∈ (Values.presentationValuation (M := M)).valuationSubring :=
      fun i => (mem_valuationSubring_iff_iLe (x i)).mpr (hVFO i).2
    refine ⟨x, ⟨hx, ?_⟩, hxz⟩
    rw [hYA]
    let u : Fin n → CanonicalRV.RVSort M := fun i => residueRV (IsLocalRing.residue _ ⟨x i, hx i⟩)
    have hFu : F z = rvValues u := by
      funext i
      exact (residueRV_residue_eq (hx i)).symm
    have hdec : (rawRVSpace (M := M) n).decode ⟨F z, hdom⟩ = u := by
      apply rvValues_injective
      exact (SpecialTransformations.Section4.rvValues_decode ⟨F z, hdom⟩).trans hFu
    change u ∈ A.carrier
    rw [← hdec]
    exact hA

/-- `redPreimage Y` is `AlphaInvariant` at radius `1` (additively `0`). -/
theorem redPreimage_invariant {n : ℕ} (Y : Set (Fin n → Res M)) :
    AlphaInvariant (fun _ : Fin n => (1 : Gamma M)) (redPreimage Y) := by
  have key : ∀ a b : Fin n → VF M, Congruent (fun _ : Fin n => (1 : Gamma M)) a b →
      a ∈ redPreimage Y → b ∈ redPreimage Y := by
    intro a b hab ⟨ha, hres⟩
    have hb : ∀ i, b i ∈ (Values.presentationValuation (M := M)).valuationSubring := fun i => by
      rw [mem_valuationSubring_iff_one_le]
      have hai : (1 : Gamma M).val ≤ vfValue (a i) := (mem_valuationSubring_iff_one_le (a i)).mp (ha i)
      exact (le_min hai (hab i).le).trans (Bounded.min_le_value_of_sub (a i) (b i))
    refine ⟨hb, ?_⟩
    have heq : (fun i => IsLocalRing.residue _ (⟨b i, hb i⟩ : (Values.presentationValuation (M := M)).valuationSubring)) =
        (fun i => IsLocalRing.residue _ (⟨a i, ha i⟩ : (Values.presentationValuation (M := M)).valuationSubring)) := by
      funext i
      symm
      rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
      change ambientValuation (a i - b i) < 1
      have h1 : (1 : Gamma M).val < vfValue (a i - b i) := hab i
      have hle : ambientValuation (a i - b i) ≤ 1 := by
        rw [← map_one ambientValuation, ← vfValue_le_iff_ambientValuation,
          show vfValue (1 : VF M) = (1 : Gamma M).val from Values.vf_value_one.trans Values.gamma_val_one.symm]
        exact h1.le
      have hne : ambientValuation (a i - b i) ≠ 1 := by
        intro heq1
        have hvf : vfValue (a i - b i) = vfValue (1 : VF M) :=
          (Values.vf_value_eq_iff Values.presentationValuation Values.presentation_compatible
            (a i - b i) 1).mpr (by rw [map_one]; exact heq1)
        rw [hvf, show vfValue (1 : VF M) = (1 : Gamma M).val from
          Values.vf_value_one.trans Values.gamma_val_one.symm] at h1
        exact lt_irrefl _ h1
      exact lt_of_le_of_ne hle hne
    rw [heq]
    exact hres
  exact fun a b hab => ⟨key a b hab, key b a hab.symm⟩

/-- `redPreimage Y` as a definable set in `rawMixedSpace n 0` over `K`. -/
def redDefSet {n : ℕ} (Y : Set (Fin n → Res M)) (hY : ResDef (L.S.base : Set M) Y) :
    DefSet (rawMixedSpace (M := M) n 0) (L.S.base : Set M) :=
  ⟨{p | p.1 ∈ redPreimage Y}, Bounded.mixed_vf_definable (L.redPreimage_definable hY)⟩

/-- `redDefSet Y hY` is proper invariant over `K`. -/
theorem redPreimage_proper {n : ℕ} (Y : Set (Fin n → Res M)) (hY : ResDef (L.S.base : Set M) Y) :
    ProperInvariant (L.S.base : Set M) (L.redDefSet Y hY).carrier :=
  ⟨Bounded.mixed_vf_definable (L.redPreimage_definable hY),
    ⟨1, fun p hp i => (mem_valuationSubring_iff_one_le (p.1 i)).mp (hp.1 i)⟩,
    ⟨1, fun _ _ i => i.elim0⟩,
    fun _ => ⟨fun _ => 1,
      fun _ => (Bounded.gammaNamed_one L.hc (L.S.base : Set M)).mono Set.subset_union_left,
      fun a b hab => redPreimage_invariant Y a b hab⟩⟩

/-- Degree-`n` object `(X, 0)` with zero labels and trivial volume form `1`. -/
def formZeroObjectN {n : ℕ} (X : DefSet (rawMixedSpace (M := M) n 0) (L.S.base : Set M))
    (hP : ProperInvariant (L.S.base : Set M) X.carrier) :
    VFObject (M := M) (L.S.base : Set M) n where
  labels := 0
  carrier := X
  form := gammaOneMap L.hc X
  proper := hP
  formCovariant _ := ⟨fun _ => 1,
    fun _ => (Bounded.gammaNamed_one L.hc (L.S.base : Set M)).mono Set.subset_union_left,
    fun _ _ _ _ _ => rfl⟩
  finiteRV _ := Set.toFinite _

/-- Auxiliary construction of `redObject`: `(red⁻¹(Y), 0)` in `μVF^⋄[n]` over `K`. -/
def redObject_aux {n : ℕ} (Y : Set (Fin n → Res M)) (hY : ResDef (L.S.base : Set M) Y) :
    VFObject (M := M) (L.S.base : Set M) n :=
  L.formZeroObjectN (L.redDefSet Y hY) (L.redPreimage_proper Y hY)

/-- Membership characterization for `redObject_aux`. -/
theorem redObject_aux_mem {n : ℕ} (Y : Set (Fin n → Res M)) (hY : ResDef (L.S.base : Set M) Y)
    (x : Fin n → VF M) :
    (∃ t, (x, t) ∈ (L.redObject_aux Y hY).carrier.carrier) ↔
      ∃ hx : ∀ i, x i ∈ (Values.presentationValuation (M := M)).valuationSubring,
        (fun i => IsLocalRing.residue _ ⟨x i, hx i⟩) ∈ Y :=
  ⟨fun ⟨_, hp⟩ => hp, fun hx => ⟨Fin.elim0, hx⟩⟩

/-- Volume form characterization for `redObject_aux`. -/
theorem redObject_aux_form {n : ℕ} (Y : Set (Fin n → Res M)) (hY : ResDef (L.S.base : Set M) Y)
    (z : (L.redObject_aux Y hY).carrier) :
    gammaMapValue (L.redObject_aux Y hY).form z = 1 :=
  rfl

/-- Scissor additivity of `Bounded.cls (L.redObject_aux ...)` on disjoint `ResDef` unions. -/
theorem cls_redObject_union_disjoint {n : ℕ} {Y₁ Y₂ : Set (Fin n → Res M)}
    (h₁ : ResDef (L.S.base : Set M) Y₁) (h₂ : ResDef (L.S.base : Set M) Y₂)
    (hdisj : Disjoint Y₁ Y₂) (h12 : ResDef (L.S.base : Set M) (Y₁ ∪ Y₂)) :
    Bounded.cls L.hc (L.redObject_aux (Y₁ ∪ Y₂) h12) =
      Bounded.cls L.hc (L.redObject_aux Y₁ h₁) + Bounded.cls L.hc (L.redObject_aux Y₂ h₂) := by
  have hsub : (L.redDefSet Y₁ h₁).carrier ⊆ (L.redObject_aux (Y₁ ∪ Y₂) h12).carrier.carrier := by
    rintro p ⟨hx, hmem⟩
    exact ⟨hx, Or.inl hmem⟩
  have hsc := DiamondRing.ringClass_scissor (ModelValueGroup M) L.hc
    (Bounded.pointObject L.hc (L.S.base : Set M))
    (L.redObject_aux (Y₁ ∪ Y₂) h12) (L.redDefSet Y₁ h₁) hsub (L.redPreimage_proper Y₁ h₁)
  have hres : DiamondGrothendieck.restrictObject (L.redObject_aux (Y₁ ∪ Y₂) h12)
      (L.redDefSet Y₁ h₁) hsub (L.redPreimage_proper Y₁ h₁) = L.redObject_aux Y₁ h₁ :=
    Bounded.obj_ext rfl (fun _ => Iff.rfl) (fun _ _ _ => rfl)
  have hcomp : DiamondGrothendieck.complObject (L.redObject_aux (Y₁ ∪ Y₂) h12)
      (L.redDefSet Y₁ h₁) (L.redPreimage_proper Y₁ h₁) = L.redObject_aux Y₂ h₂ := by
    refine Bounded.obj_ext rfl (fun p => ?_) (fun _ _ _ => rfl)
    show (p.1 ∈ redPreimage (Y₁ ∪ Y₂) ∧ ¬ p.1 ∈ redPreimage Y₁) ↔ p.1 ∈ redPreimage Y₂
    constructor
    · rintro ⟨⟨hx, h1 | h2⟩, hnot1⟩
      · exact False.elim (hnot1 ⟨hx, h1⟩)
      · exact ⟨hx, h2⟩
    · rintro ⟨hx, h2⟩
      refine ⟨⟨hx, Or.inr h2⟩, fun ⟨_, h1⟩ => Set.disjoint_left.mp hdisj h1 h2⟩
  rw [hres, hcomp] at hsc
  exact hsc.symm

/-- Scissor additivity of `Bounded.cls (L.redObject_aux ...)` on finite pairwise disjoint unions. -/
theorem cls_redObject_biUnion_pairwiseDisjoint {n : ℕ} {ι : Type*} (s : Finset ι)
    (Y : ι → Set (Fin n → Res M)) (hY : ∀ i, ResDef (L.S.base : Set M) (Y i))
    (hdisj : (s : Set ι).PairwiseDisjoint Y)
    (hU : ResDef (L.S.base : Set M) (⋃ i ∈ s, Y i)) :
    Bounded.cls L.hc (L.redObject_aux (⋃ i ∈ s, Y i) hU) =
      ∑ i ∈ s, Bounded.cls L.hc (L.redObject_aux (Y i) (hY i)) := by
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      have hemp : L.redObject_aux (⋃ i ∈ (∅ : Finset ι), Y i) hU =
          DiamondGrothendieck.emptyObject (S := (L.S.base : Set M)) L.hc n := by
        refine Bounded.obj_ext rfl (fun p => ?_) (fun _ _ _ => rfl)
        show p.1 ∈ redPreimage (⋃ i ∈ (∅ : Finset ι), Y i) ↔ False
        simp [redPreimage]
      rw [hemp]
      exact DiamondRing.ringClass_empty (ModelValueGroup M) L.hc _ n
  | insert a s ha ih =>
      have hU_s : ResDef (L.S.base : Set M) (⋃ i ∈ s, Y i) := resDef_biUnion s Y (fun i _ => hY i)
      have hdisj_s : (s : Set ι).PairwiseDisjoint Y :=
        hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s))
      have hdisj_a : Disjoint (Y a) (⋃ i ∈ s, Y i) := by
        rw [Set.disjoint_iUnion₂_right]
        intro i hi
        exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (fun heq => ha (heq ▸ hi))
      have hunion : (⋃ i ∈ insert a s, Y i) = Y a ∪ (⋃ i ∈ s, Y i) := by
        ext x; simp
      have hEq : L.redObject_aux (⋃ i ∈ insert a s, Y i) hU =
          L.redObject_aux (Y a ∪ ⋃ i ∈ s, Y i) (hunion ▸ hU) :=
        Bounded.obj_ext rfl (fun p =>
          Iff.of_eq (congrArg (p.1 ∈ ·) (congrArg redPreimage hunion))) (fun _ _ _ => rfl)
      rw [hEq, L.cls_redObject_union_disjoint (hY a) hU_s hdisj_a (hunion ▸ hU),
        ih hdisj_s hU_s, Finset.sum_insert ha]

/-! ### General degree-`n` label dropping and coordinatewise `+1` shifts -/

/-- **Dropping labels in arbitrary degree `n`.** Generalizes `Bounded.labelDrop_iso` from degree `1`
to any `n : ℕ`. -/
theorem labelDrop_iso_any {n : ℕ} (A : VFObject (M := M) (L.S.base : Set M) n)
    (X : DefSet (rawMixedSpace (M := M) n 0) (L.S.base : Set M))
    (hP : ProperInvariant (L.S.base : Set M) X.carrier)
    (hmem : ∀ p ∈ A.carrier.carrier, (p.1, (Fin.elim0 : Fin 0 → DiamondIntegral.Section2.RVInfinity M)) ∈ X.carrier)
    (hinj : ∀ p ∈ A.carrier.carrier, ∀ q ∈ A.carrier.carrier, p.1 = q.1 → p = q)
    (hsurj : ∀ x : Fin n → VF M, (x, (Fin.elim0 : Fin 0 → DiamondIntegral.Section2.RVInfinity M)) ∈ X.carrier →
      ∃ t, (x, t) ∈ A.carrier.carrier)
    (hform : ∀ p : A.carrier, gammaMapValue A.form p = 1) :
    Isomorphic (ModelValueGroup M) A (L.formZeroObjectN X hP) := by
  have hcod : ∀ a : A.carrier,
      ((selectRVLabelsMap A.carrier (Fin.elim0 : Fin 0 → Fin A.labels)) a).val ∈ X.carrier := by
    intro a
    have he : ((a.val.1, a.val.2 ∘ (Fin.elim0 : Fin 0 → Fin A.labels)) :
        DiamondIntegral.Section2.Mixed M n 0) = (a.val.1, Fin.elim0) :=
      Prod.ext rfl (funext fun i : Fin 0 => i.elim0)
    show ((a.val.1, a.val.2 ∘ (Fin.elim0 : Fin 0 → Fin A.labels)) :
        DiamondIntegral.Section2.Mixed M n 0) ∈ X.carrier
    rw [he]
    exact hmem a.val a.property
  let f : Map A.carrier (L.formZeroObjectN X hP).carrier :=
    (selectRVLabelsMap A.carrier (Fin.elim0 : Fin 0 → Fin A.labels)).corestrict hcod
  have hVF : ∀ p : A.carrier, (f p).val.1 = p.val.1 := fun _ => rfl
  have hLab : ∀ p p' : A.carrier, p.val.2 = p'.val.2 → (f p).val.2 = (f p').val.2 :=
    fun _ _ _ => funext fun i => i.elim0
  have hbij : Function.Bijective f := by
    constructor
    · intro p q hpq
      exact Subtype.ext (hinj p.val p.property q.val q.property
        ((hVF p).symm.trans ((congrArg (fun z : (L.formZeroObjectN X hP).carrier => z.val.1) hpq).trans (hVF q))))
    · intro y
      have hy : (y.val.1, (Fin.elim0 : Fin 0 → DiamondIntegral.Section2.RVInfinity M)) ∈ X.carrier := by
        have he : (y.val : DiamondIntegral.Section2.Mixed M n 0) = (y.val.1, Fin.elim0) :=
          Prod.ext rfl (funext fun i : Fin 0 => i.elim0)
        rw [← he]
        exact y.property
      obtain ⟨t, ht⟩ := hsurj y.val.1 hy
      refine ⟨⟨(y.val.1, t), ht⟩, Subtype.ext (Prod.ext rfl (funext fun i => i.elim0))⟩
  have homeo := ProgramContractions.labelMap_home (G := ModelValueGroup M) L.S.model00 L.hc
    DiamondIntegral.Section5.GammaQE.gamma_piecewise_rational_affine L.S.uncountable L.S.saturated
    modelValued_compatible L.S.small L.S.nontrivialDefinableGamma f A.proper hP hbij hVF hLab
  have hunary : n = 0 ∨ ∃ i : Fin n, VFUnaryRelativeAt f i := by
    cases n with
    | zero => exact Or.inl rfl
    | succ m => exact Or.inr ⟨0, fun p j _ => congrFun (hVF p) j⟩
  obtain ⟨K, -⟩ := DiamondGroupoid.morphism_of_step (G := ModelValueGroup M) L.S.model00 L.hc
    L.S.saturated L.S.small f homeo hunary (fun p _ => by
      obtain ⟨Lm, hL, hdet⟩ := ProgramContractions.labelMap_unit modelValued_compatible f A.proper hVF hLab p
      refine ⟨Lm, hL, ?_⟩
      rw [hdet, hform p]
      change vfValue (1 : VF M) = ((1 : Gamma M) / 1).val
      rw [div_one]
      exact Values.vf_value_one)
  exact ⟨K⟩

/-- Standard basis displacement `e_i : Fin n → VF M` (`1` at `i`, `0` elsewhere). -/
def basisVec {n : ℕ} (i : Fin n) : Fin n → VF M :=
  fun j => if j = i then 1 else 0

/-- Constant displacement map `p ↦ e_i` for `rvLabelTranslation`. -/
def shiftCoordMap {n : ℕ} (X : DefSet (rawMixedSpace (M := M) n 0) (L.S.base : Set M)) (i : Fin n) :
    Map X (DefSet.univ (rawVFSpace (M := M) n) (L.S.base : Set M)) :=
  Map.ofCodes _ (fun _ => basisVec i)
    (fun _ j => if j = i then Transfer.iVFOne else Transfer.iVFZero)
    (fun j => by
      by_cases hji : j = i
      · simp only [hji, ↓reduceIte]
        exact (Set.DefinableFun.of_empty
          (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.vfOne)).comp
          (fun l => l.elim0)
      · simp only [hji, ↓reduceIte]
        exact (Set.DefinableFun.of_empty
          (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.vfZero)).comp
          (fun l => l.elim0))
    (fun _ => ⟨basisVec i, funext fun j => by
      by_cases hji : j = i
      · simp [vfValues, basisVec, hji]; rfl
      · simp [vfValues, basisVec, hji]⟩)
    (fun _ => vfValues_injective ((vfValues_decode _).trans (funext fun j => by
      by_cases hji : j = i
      · simp [vfValues, basisVec, hji]; rfl
      · simp [vfValues, basisVec, hji])))

/-- Adding `1` in coordinate `i` induces an isomorphism of degree-`n` form-zero objects whenever
the translated set stays inside `𝒪^n`. -/
theorem shift_single_iso {n : ℕ}
    (X : DefSet (rawMixedSpace (M := M) n 0) (L.S.base : Set M))
    (hP : ProperInvariant (L.S.base : Set M) X.carrier)
    (i : Fin n)
    (hbd : VFBounded (rvLabelTranslationMap (L.shiftCoordMap X i)).image.carrier) :
    Isomorphic (ModelValueGroup M) (L.formZeroObjectN X hP)
      (L.formZeroObjectN (rvLabelTranslationMap (L.shiftCoordMap X i)).image
        (rvLabelTranslation_image_proper (L.shiftCoordMap X i) (fun _ _ _ => rfl)
          L.S.model00 L.hc L.S.uncountable L.S.saturated modelValued_compatible hP hbd)) := by
  have hconst : ∀ p z : X, p.val.2 = z.val.2 → L.shiftCoordMap X i p = L.shiftCoordMap X i z :=
    fun _ _ _ => rfl
  have homeo := rvLabelTranslation_properHomeomorphism (G := ModelValueGroup M)
    (L.shiftCoordMap X i) hconst L.S.model00 L.hc
    DiamondIntegral.Section5.GammaQE.gamma_piecewise_rational_affine L.S.uncountable L.S.saturated
    modelValued_compatible L.S.small L.S.nontrivialDefinableGamma hP hbd
  have hunary : n = 0 ∨ ∃ k : Fin n, VFUnaryRelativeAt (rvLabelTranslation (L.shiftCoordMap X i)) k :=
    Or.inr ⟨i, fun p j hj => by
      change p.val.1 j + (if j = i then (1 : VF M) else 0) = p.val.1 j
      simp [hj]⟩
  obtain ⟨K, -⟩ := DiamondGroupoid.morphism_of_step (G := ModelValueGroup M) L.S.model00 L.hc
    L.S.saturated L.S.small
    (A := L.formZeroObjectN X hP)
    (B := L.formZeroObjectN (rvLabelTranslationMap (L.shiftCoordMap X i)).image
      (rvLabelTranslation_image_proper (L.shiftCoordMap X i) hconst
        L.S.model00 L.hc L.S.uncountable L.S.saturated modelValued_compatible hP hbd))
    (rvLabelTranslation (L.shiftCoordMap X i)) homeo hunary (fun p _ => by
      obtain ⟨Lm, hL, hdet⟩ := rvLabelTranslation_unit_derivative (G := ModelValueGroup M)
        (L.shiftCoordMap X i) hconst hP modelValued_compatible p
      refine ⟨Lm, hL, ?_⟩
      rw [hdet]
      change _ = ((1 : Gamma M) / 1).val
      rw [div_one]
      exact Values.vf_value_one)
  exact ⟨K⟩

/-- Shifting coordinates in `I : Finset (Fin n)` by `+1` on any proper invariant subset of `𝒪^n`
produces an isomorphic form-zero object whose carrier is `{x | x - 1_I ∈ X}`. -/
theorem shift_finset_iso {n : ℕ} (I : Finset (Fin n))
    (X : DefSet (rawMixedSpace (M := M) n 0) (L.S.base : Set M))
    (hP : ProperInvariant (L.S.base : Set M) X.carrier)
    (hO : ∀ p ∈ X.carrier, ∀ j, (1 : Gamma M).val ≤ vfValue (p.1 j)) :
    ∃ (X' : DefSet (rawMixedSpace (M := M) n 0) (L.S.base : Set M))
      (hP' : ProperInvariant (L.S.base : Set M) X'.carrier),
      (∀ p, p ∈ X'.carrier ↔
        ((fun j => p.1 j - if j ∈ I then (1 : VF M) else 0), p.2) ∈ X.carrier) ∧
      Isomorphic (ModelValueGroup M) (L.formZeroObjectN X hP) (L.formZeroObjectN X' hP') := by
  have hE := DiamondGroupoid.isomorphic_equivalence (G := ModelValueGroup M) (S := (L.S.base : Set M))
    (n := n) L.S.model00 L.hc L.S.uncountable.le L.S.saturated L.S.small modelValued_compatible
  induction I using Finset.induction_on with
  | empty =>
      refine ⟨X, hP, fun p => ?_, hE.refl _⟩
      have heq : ((fun j => p.1 j - if j ∈ (∅ : Finset (Fin n)) then (1 : VF M) else 0), p.2) = p := by
        apply Prod.ext
        · funext j; simp
        · rfl
      rw [heq]
  | insert a s ha ih =>
      obtain ⟨Xs, hPs, hmem_s, hiso_s⟩ := ih
      have hOs : ∀ p ∈ Xs.carrier, ∀ j, (1 : Gamma M).val ≤ vfValue (p.1 j) := by
        intro p hp j
        have hsub := hO _ ((hmem_s p).mp hp) j
        by_cases hjs : j ∈ s
        · simp only [hjs, ↓reduceIte] at hsub
          have h1 : (1 : Gamma M).val ≤ vfValue (1 : VF M) :=
            (Values.vf_value_one.trans Values.gamma_val_one.symm).ge
          have hadd : min (vfValue (1 : VF M)) (vfValue (1 - p.1 j)) ≤ vfValue (p.1 j) :=
            Bounded.min_le_value_of_sub (1 : VF M) (p.1 j)
          have hneg : vfValue (1 - p.1 j) = vfValue (p.1 j - 1) := by
            rw [show (1 : VF M) - p.1 j = -(p.1 j - 1) by ring]
            exact SpecialTransformations.Section9.vfValue_neg (p.1 j - 1)
          rw [hneg] at hadd
          exact (le_min h1 hsub).trans hadd
        · simpa only [hjs, ↓reduceIte, sub_zero] using hsub
      let X' := (rvLabelTranslationMap (L.shiftCoordMap Xs a)).image
      have hmem' : ∀ p : DiamondIntegral.Section2.Mixed M n 0,
          p ∈ X'.carrier ↔ ((fun j => p.1 j - if j = a then (1 : VF M) else 0), p.2) ∈ Xs.carrier := by
        intro p
        constructor
        · rintro ⟨q, rfl⟩
          have heq : ((fun j => (q.val.1 j + basisVec a j) - if j = a then (1 : VF M) else 0), q.val.2) =
              q.val := by
            apply Prod.ext
            · funext j; simp [basisVec]
            · rfl
          show ((fun j => (q.val.1 j + basisVec a j) - if j = a then (1 : VF M) else 0), q.val.2) ∈ Xs.carrier
          rw [heq]
          exact q.property
        · intro hp
          let q : Xs := ⟨((fun j => p.1 j - if j = a then (1 : VF M) else 0), p.2), hp⟩
          refine ⟨q, Prod.ext ?_ rfl⟩
          funext j
          change (p.1 j - if j = a then (1 : VF M) else 0) + basisVec a j = p.1 j
          simp [basisVec]
      have hbd : VFBounded X'.carrier := by
        refine ⟨1, fun p hp j => ?_⟩
        have hsub := hOs _ ((hmem' p).mp hp) j
        by_cases hja : j = a
        · subst hja
          simp only [↓reduceIte] at hsub
          have h1 : (1 : Gamma M).val ≤ vfValue (1 : VF M) :=
            (Values.vf_value_one.trans Values.gamma_val_one.symm).ge
          have hadd : min (vfValue (1 : VF M)) (vfValue (1 - p.1 j)) ≤ vfValue (p.1 j) :=
            Bounded.min_le_value_of_sub (1 : VF M) (p.1 j)
          have hneg : vfValue (1 - p.1 j) = vfValue (p.1 j - 1) := by
            rw [show (1 : VF M) - p.1 j = -(p.1 j - 1) by ring]
            exact SpecialTransformations.Section9.vfValue_neg (p.1 j - 1)
          rw [hneg] at hadd
          exact (le_min h1 hsub).trans hadd
        · simpa only [hja, ↓reduceIte, sub_zero] using hsub
      let hP' := rvLabelTranslation_image_proper (L.shiftCoordMap Xs a) (fun _ _ _ => rfl)
        L.S.model00 L.hc L.S.uncountable L.S.saturated modelValued_compatible hPs hbd
      refine ⟨X', hP', fun p => ?_, hE.trans hiso_s (L.shift_single_iso Xs hPs a hbd)⟩
      rw [hmem' p, hmem_s]
      have heq : (fun j => (p.1 j - if j = a then (1 : VF M) else 0) - if j ∈ s then (1 : VF M) else 0) =
          (fun j => p.1 j - if j ∈ insert a s then (1 : VF M) else 0) := by
        funext j
        by_cases hja : j = a
        · subst hja
          simp [ha]
        · by_cases hjs : j ∈ s <;> simp [hja, hjs]
      rw [heq]

/-! ### Decomposition of `Y ⊆ 𝕂^n` by zero-coordinates `I : Finset (Fin n)` -/

/-- The piece of `Y ⊆ 𝕂^n` where the vanishing coordinates are exactly `I`. -/
def zeroPiece {n : ℕ} (Y : Set (Fin n → Res M)) (I : Finset (Fin n)) : Set (Fin n → Res M) :=
  {y ∈ Y | ∀ i, y i = 0 ↔ i ∈ I}

/-- The shifted piece `Z_I ⊆ (𝕂^\times)^n` obtained by setting the `I`-coordinates to `1`. -/
def shiftedRes {n : ℕ} (Y : Set (Fin n → Res M)) (I : Finset (Fin n)) : Set (Fin n → Res M) :=
  {z | (∀ i ∈ I, z i = 1) ∧ (∀ i ∉ I, z i ≠ 0) ∧ (fun i => if i ∈ I then 0 else z i) ∈ Y}

/-- `zeroPiece Y I` is `ResDef` whenever `Y` is `ResDef`. -/
theorem zeroPiece_resDef {n : ℕ} {Y : Set (Fin n → Res M)} (hY : ResDef (L.S.base : Set M) Y)
    (I : Finset (Fin n)) :
    ResDef (L.S.base : Set M) (zeroPiece Y I) := by
  obtain ⟨A, hYA⟩ := hY
  let φ : LRV.Formula (Fin n) := lrvFinAnd3 fun i =>
    lrvMemRV3 (Term.var i) ⊓
      if i ∈ I then (Term.var i).equal lrvRVZero3 else ∼((Term.var i).equal lrvRVZero3)
  have hφ : (L.S.base : Set M).Definable LRV {z : Fin n → M | φ.Realize z} :=
    (Set.empty_definable_iff.mpr ⟨φ, rfl⟩).mono (Set.empty_subset _)
  let C : Set (Fin n → CanonicalRV.RVSort M) :=
    {u | u ∈ A.carrier ∧ ∀ i, (i ∈ I → u i = 0) ∧ (i ∉ I → u i ≠ 0)}
  have hCdef : (L.S.base : Set M).Definable LRV ((rawRVSpace (M := M) n).preimage C) := by
    have hint : (L.S.base : Set M).Definable LRV
        ((rawRVSpace (M := M) n).preimage A.carrier ∩ {z : Fin n → M | φ.Realize z}) :=
      Set.Definable.inter A.definable hφ
    have heq : (rawRVSpace (M := M) n).preimage C =
        (rawRVSpace (M := M) n).preimage A.carrier ∩ {z : Fin n → M | φ.Realize z} := by
      ext z
      simp only [Set.mem_inter_iff, φ, realize_lrvFinAnd3,
        Formula.realize_inf, realize_lrvMemRV3, Term.realize_var]
      constructor
      · rintro ⟨hz, hA, hI⟩
        refine ⟨⟨hz, hA⟩, fun i => ?_⟩
        have hd : rvValues ((rawRVSpace (M := M) n).decode ⟨z, hz⟩) i = z i :=
          congrFun (SpecialTransformations.Section4.rvValues_decode ⟨z, hz⟩) i
        refine ⟨by rw [← hd]; exact (((rawRVSpace (M := M) n).decode ⟨z, hz⟩) i).property, ?_⟩
        by_cases hi : i ∈ I
        · simp only [hi, ↓reduceIte, Formula.realize_equal, realize_lrvRVZero3, Term.realize_var]
          have h0 := (hI i).1 hi
          have hval := congrArg Subtype.val h0
          rw [RVOperations.zero_val] at hval
          exact hd.symm.trans hval
        · simp only [hi, ↓reduceIte, Formula.realize_not, Formula.realize_equal, realize_lrvRVZero3,
            Term.realize_var]
          intro h0
          exact (hI i).2 hi (Subtype.ext (hd.trans (h0.trans RVOperations.zero_val.symm)))
      · rintro ⟨⟨hz, hA⟩, hφz⟩
        refine ⟨hz, hA, fun i => ?_⟩
        have hd : rvValues ((rawRVSpace (M := M) n).decode ⟨z, hz⟩) i = z i :=
          congrFun (SpecialTransformations.Section4.rvValues_decode ⟨z, hz⟩) i
        constructor
        · intro hi
          have h0 := (hφz i).2
          simp only [hi, ↓reduceIte, Formula.realize_equal, realize_lrvRVZero3, Term.realize_var] at h0
          exact Subtype.ext (hd.trans (h0.trans RVOperations.zero_val.symm))
        · intro hi h0
          have hne := (hφz i).2
          simp only [hi, ↓reduceIte, Formula.realize_not, Formula.realize_equal, realize_lrvRVZero3,
            Term.realize_var] at hne
          have hval := congrArg Subtype.val h0
          rw [RVOperations.zero_val] at hval
          exact hne (hd.symm.trans hval)
    rw [heq]
    exact hint
  refine ⟨⟨C, hCdef⟩, ?_⟩
  ext y
  simp only [zeroPiece, C, hYA, Set.mem_ofPred_eq, residueRV_eq_zero, residueRV_ne_zero]
  refine and_congr Iff.rfl ⟨fun h i => ⟨fun hi => (h i).mpr hi, fun hi => mt (h i).mp hi⟩,
    fun h i => ⟨fun h0 => by_contra fun hi => (h i).2 hi h0, (h i).1⟩⟩

/-- `zeroPiece Y` is pairwise disjoint as `I` ranges over `Finset (Fin n)`. -/
theorem zeroPiece_pairwiseDisjoint {n : ℕ} (Y : Set (Fin n → Res M)) :
    ((Finset.univ : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint (zeroPiece Y) := by
  intro I _ J _ hIJ
  refine Set.disjoint_left.mpr fun {y} hyI hyJ => hIJ ?_
  ext i
  exact (hyI.2 i).symm.trans (hyJ.2 i)

/-- The pieces `zeroPiece Y I` partition `Y`. -/
theorem iUnion_zeroPiece {n : ℕ} (Y : Set (Fin n → Res M)) :
    (⋃ I ∈ (Finset.univ : Finset (Finset (Fin n))), zeroPiece Y I) = Y := by
  ext y
  simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, zeroPiece, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, hy, _⟩; exact hy
  · intro hy
    refine ⟨Finset.univ.filter (fun i => y i = 0), hy, fun i => ?_⟩
    simp

/-- `shiftedRes Y I` is `ResDef` whenever `Y` is `ResDef`. -/
theorem shiftedRes_resDef {n : ℕ} {Y : Set (Fin n → Res M)} (hY : ResDef (L.S.base : Set M) Y)
    (I : Finset (Fin n)) :
    ResDef (L.S.base : Set M) (shiftedRes Y I) := by
  obtain ⟨A, hYA⟩ := hY
  let G : (Fin n → M) → (Fin n → M) := fun w i => if i ∈ I then iRVZero else w i
  have hG : (L.S.base : Set M).DefinableMap LRV G := by
    intro i
    by_cases hi : i ∈ I
    · simp only [G, hi, ↓reduceIte]
      exact (Set.DefinableFun.of_empty
        (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.rvZero)).comp (fun j => j.elim0)
    · simp only [G, hi, ↓reduceIte]
      exact Set.DefinableFun.proj LRV
  have hpre : (L.S.base : Set M).Definable LRV (G ⁻¹' (rawRVSpace (M := M) n).preimage A.carrier) :=
    A.definable.preimage_map hG
  let φ : LRV.Formula (Fin n) := lrvFinAnd3 fun i =>
    lrvMemRV3 (Term.var i) ⊓
      if i ∈ I then (Term.var i).equal lrvRVOne3 else ∼((Term.var i).equal lrvRVZero3)
  have hφ : (L.S.base : Set M).Definable LRV {z : Fin n → M | φ.Realize z} :=
    (Set.empty_definable_iff.mpr ⟨φ, rfl⟩).mono (Set.empty_subset _)
  let C : Set (Fin n → CanonicalRV.RVSort M) :=
    {u | (∀ i ∈ I, u i = 1) ∧ (∀ i ∉ I, u i ≠ 0) ∧
      (fun i => if i ∈ I then (0 : CanonicalRV.RVSort M) else u i) ∈ A.carrier}
  have hCdef : (L.S.base : Set M).Definable LRV ((rawRVSpace (M := M) n).preimage C) := by
    have hint := hφ.inter hpre
    have heq : (rawRVSpace (M := M) n).preimage C =
        {z : Fin n → M | φ.Realize z} ∩ G ⁻¹' (rawRVSpace (M := M) n).preimage A.carrier := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_preimage,
        φ, realize_lrvFinAnd3, Formula.realize_inf, realize_lrvMemRV3, Term.realize_var]
      constructor
      · rintro ⟨hz, h1, h0, hA⟩
        let u : Fin n → CanonicalRV.RVSort M := (rawRVSpace (M := M) n).decode ⟨z, hz⟩
        have hdu : ∀ i, (u i).val = z i := fun i =>
          congrFun (SpecialTransformations.Section4.rvValues_decode ⟨z, hz⟩) i
        refine ⟨fun i => ⟨by rw [← hdu i]; exact (u i).property, ?_⟩, ?_⟩
        · by_cases hi : i ∈ I
          · simp only [hi, ↓reduceIte, Formula.realize_equal, realize_lrvRVOne3, Term.realize_var]
            have h1i : u i = 1 := h1 i hi
            rw [← hdu i, h1i, RVOperations.one_val]
          · simp only [hi, ↓reduceIte, Formula.realize_not, Formula.realize_equal, realize_lrvRVZero3,
              Term.realize_var]
            intro hzi
            exact h0 i hi (Subtype.ext ((hdu i).trans (hzi.trans RVOperations.zero_val.symm)))
        · let v : Fin n → CanonicalRV.RVSort M := fun i => if i ∈ I then 0 else u i
          have hGv : G z = rvValues v := by
            funext i
            by_cases hi : i ∈ I
            · simp [G, v, rvValues, hi, RVOperations.zero_val]
            · simp [G, v, rvValues, hi, hdu i]
          have hdom : G z ∈ (rawRVSpace (M := M) n).domain := ⟨v, hGv.symm⟩
          refine ⟨hdom, ?_⟩
          have hdec : (rawRVSpace (M := M) n).decode ⟨G z, hdom⟩ = v := by
            apply rvValues_injective
            exact (SpecialTransformations.Section4.rvValues_decode ⟨G z, hdom⟩).trans hGv
          change (rawRVSpace (M := M) n).decode ⟨G z, hdom⟩ ∈ A.carrier
          rw [hdec]
          exact hA
      · rintro ⟨hφz, ⟨hdom, hA⟩⟩
        let u : Fin n → CanonicalRV.RVSort M := fun i => ⟨z i, (hφz i).1⟩
        have huz : rvValues u = z := rfl
        have hz : z ∈ (rawRVSpace (M := M) n).domain := ⟨u, huz⟩
        have hdec : (rawRVSpace (M := M) n).decode ⟨z, hz⟩ = u := by
          apply rvValues_injective
          exact (SpecialTransformations.Section4.rvValues_decode ⟨z, hz⟩).trans huz.symm
        refine ⟨hz, ?_⟩
        change (∀ i ∈ I, ((rawRVSpace (M := M) n).decode ⟨z, hz⟩) i = 1) ∧
          (∀ i ∉ I, ((rawRVSpace (M := M) n).decode ⟨z, hz⟩) i ≠ 0) ∧
          (fun i => if i ∈ I then (0 : CanonicalRV.RVSort M) else ((rawRVSpace (M := M) n).decode ⟨z, hz⟩) i) ∈ A.carrier
        rw [hdec]
        refine ⟨fun i hi => ?_, fun i hi h0 => ?_, ?_⟩
        · have h1 := (hφz i).2
          simp only [hi, ↓reduceIte, Formula.realize_equal, realize_lrvRVOne3, Term.realize_var] at h1
          exact Subtype.ext (h1.trans RVOperations.one_val.symm)
        · have hne := (hφz i).2
          simp only [hi, ↓reduceIte, Formula.realize_not, Formula.realize_equal, realize_lrvRVZero3,
            Term.realize_var] at hne
          have hval := congrArg Subtype.val h0
          rw [RVOperations.zero_val] at hval
          exact hne hval
        · let v : Fin n → CanonicalRV.RVSort M := fun i => if i ∈ I then 0 else u i
          have hGv : G z = rvValues v := by
            funext i
            by_cases hi : i ∈ I
            · simp [G, v, rvValues, hi, RVOperations.zero_val]
            · simp [G, v, rvValues, hi, u]
          have hdecG : (rawRVSpace (M := M) n).decode ⟨G z, hdom⟩ = v := by
            apply rvValues_injective
            exact (SpecialTransformations.Section4.rvValues_decode ⟨G z, hdom⟩).trans hGv
          change v ∈ A.carrier
          exact hdecG ▸ hA
    rw [heq]
    exact hint
  refine ⟨⟨C, hCdef⟩, ?_⟩
  ext z
  simp only [shiftedRes, C, hYA, Set.mem_ofPred_eq]
  have h1iff (i : Fin n) : residueRV (z i) = 1 ↔ z i = 1 :=
    ⟨fun h => residueRV_injective (h.trans residueRV_one.symm), fun h => by rw [h, residueRV_one]⟩
  have h0iff (i : Fin n) : residueRV (z i) ≠ 0 ↔ z i ≠ 0 := residueRV_ne_zero (z i)
  have hfun : (fun i => residueRV (if i ∈ I then (0 : Res M) else z i)) =
      (fun i => if i ∈ I then (0 : CanonicalRV.RVSort M) else residueRV (z i)) := by
    funext i
    by_cases hi : i ∈ I <;> simp [hi, residueRV_zero]
  simp only [h1iff, h0iff, hfun]

/-- `[shiftedRes Y I] = [zeroPiece Y I]` in `K_0(Var_k)` by Lemma 4.1 (2). -/
theorem resClass_shiftedRes_eq_zeroPiece {n : ℕ} {Y : Set (Fin n → Res M)}
    (hY : ResDef (L.S.base : Set M) Y) (I : Finset (Fin n)) :
    letI := L.residueAlgebra
    resClass L.hc L.S.model00 L.S.base L.setup_residueField (shiftedRes Y I)
        (L.shiftedRes_resDef hY I) =
      resClass L.hc L.S.model00 L.S.base L.setup_residueField (zeroPiece Y I)
        (L.zeroPiece_resDef hY I) := by
  let _ := L.residueAlgebra
  let e : shiftedRes Y I ≃ zeroPiece Y I :=
    { toFun := fun z => ⟨fun i => if i ∈ I then 0 else z.1 i, z.2.2.2, fun i => by
        by_cases hi : i ∈ I
        · simp [hi]
        · simp [hi, z.2.2.1 i hi]⟩
      invFun := fun y => ⟨fun i => if i ∈ I then 1 else y.1 i,
        fun i hi => by simp [hi],
        fun i hi => by simp [hi]; exact mt (y.2.2 i).mp hi,
        by
          have heq : (fun i => if i ∈ I then (0 : Res M) else if i ∈ I then 1 else y.1 i) = y.1 := by
            funext i
            by_cases hi : i ∈ I
            · simp [hi, (y.2.2 i).mpr hi]
            · simp [hi]
          rw [heq]; exact y.2.1⟩
      left_inv := fun z => by
        apply Subtype.ext; funext i
        by_cases hi : i ∈ I
        · simp [hi, z.2.1 i hi]
        · simp [hi]
      right_inv := fun y => by
        apply Subtype.ext; funext i
        by_cases hi : i ∈ I
        · simp [hi, (y.2.2 i).mpr hi]
        · simp [hi] }
  have hgraph : ResDef (L.S.base : Set M)
      {w : Fin (n + n) → Res M | ∃ z : shiftedRes Y I, w = Fin.append z.1 (e z).1} := by
    obtain ⟨A, hA⟩ := L.shiftedRes_resDef hY I
    let F : (Fin (n + n) → M) → (Fin n → M) := fun w i => w (Fin.castAdd n i)
    have hF : (L.S.base : Set M).DefinableMap LRV F := fun _ => Set.DefinableFun.proj LRV
    have hpre : (L.S.base : Set M).Definable LRV (F ⁻¹' (rawRVSpace (M := M) n).preimage A.carrier) :=
      A.definable.preimage_map hF
    let φ : LRV.Formula (Fin (n + n)) :=
      (lrvFinAnd3 fun j => lrvMemRV3 (Term.var j)) ⊓
      (lrvFinAnd3 fun i =>
        if i ∈ I then (Term.var (Fin.natAdd n i)).equal lrvRVZero3
        else (Term.var (Fin.natAdd n i)).equal (Term.var (Fin.castAdd n i)))
    have hφ : (L.S.base : Set M).Definable LRV {w : Fin (n + n) → M | φ.Realize w} :=
      (Set.empty_definable_iff.mpr ⟨φ, rfl⟩).mono (Set.empty_subset _)
    let C : Set (Fin (n + n) → CanonicalRV.RVSort M) :=
      {u | (fun i => u (Fin.castAdd n i)) ∈ A.carrier ∧
        ∀ i, u (Fin.natAdd n i) = if i ∈ I then 0 else u (Fin.castAdd n i)}
    have hCdef : (L.S.base : Set M).Definable LRV ((rawRVSpace (M := M) (n + n)).preimage C) := by
      have hint := hφ.inter hpre
      have heq : (rawRVSpace (M := M) (n + n)).preimage C =
          {w : Fin (n + n) → M | φ.Realize w} ∩ F ⁻¹' (rawRVSpace (M := M) n).preimage A.carrier := by
        ext w
        simp only [Set.mem_inter_iff, Set.mem_preimage,
          φ, Formula.realize_inf, realize_lrvFinAnd3, realize_lrvMemRV3, Term.realize_var]
        constructor
        · rintro ⟨hw, hA1, hEq2⟩
          let u : Fin (n + n) → CanonicalRV.RVSort M := (rawRVSpace (M := M) (n + n)).decode ⟨w, hw⟩
          have hdu : ∀ j, (u j).val = w j := fun j =>
            congrFun (SpecialTransformations.Section4.rvValues_decode ⟨w, hw⟩) j
          refine ⟨⟨fun j => by rw [← hdu j]; exact (u j).property, fun i => ?_⟩, ?_⟩
          · by_cases hi : i ∈ I
            · simp only [hi, ↓reduceIte, Formula.realize_equal, realize_lrvRVZero3, Term.realize_var]
              have h0 : u (Fin.natAdd n i) = 0 := by simpa only [hi, ↓reduceIte] using hEq2 i
              rw [← hdu (Fin.natAdd n i), h0, RVOperations.zero_val]
            · simp only [hi, ↓reduceIte, Formula.realize_equal, Term.realize_var]
              have h0 : u (Fin.natAdd n i) = u (Fin.castAdd n i) := by
                simpa only [hi, ↓reduceIte] using hEq2 i
              rw [← hdu (Fin.natAdd n i), ← hdu (Fin.castAdd n i), h0]
          · let v : Fin n → CanonicalRV.RVSort M := fun i => u (Fin.castAdd n i)
            have hFv : F w = rvValues v := funext fun i => (hdu (Fin.castAdd n i)).symm
            have hdom : F w ∈ (rawRVSpace (M := M) n).domain := ⟨v, hFv.symm⟩
            refine ⟨hdom, ?_⟩
            have hdec : (rawRVSpace (M := M) n).decode ⟨F w, hdom⟩ = v := by
              apply rvValues_injective
              exact (SpecialTransformations.Section4.rvValues_decode ⟨F w, hdom⟩).trans hFv
            change (rawRVSpace (M := M) n).decode ⟨F w, hdom⟩ ∈ A.carrier
            rw [hdec]
            exact hA1
        · rintro ⟨⟨hRV, hEq2⟩, ⟨hdom, hA1⟩⟩
          let u : Fin (n + n) → CanonicalRV.RVSort M := fun j => ⟨w j, hRV j⟩
          have huw : rvValues u = w := rfl
          have hw : w ∈ (rawRVSpace (M := M) (n + n)).domain := ⟨u, huw⟩
          have hdec : (rawRVSpace (M := M) (n + n)).decode ⟨w, hw⟩ = u := by
            apply rvValues_injective
            exact (SpecialTransformations.Section4.rvValues_decode ⟨w, hw⟩).trans huw.symm
          refine ⟨hw, ?_⟩
          change (fun i => ((rawRVSpace (M := M) (n + n)).decode ⟨w, hw⟩) (Fin.castAdd n i)) ∈ A.carrier ∧
            ∀ i, ((rawRVSpace (M := M) (n + n)).decode ⟨w, hw⟩) (Fin.natAdd n i) =
              if i ∈ I then 0 else ((rawRVSpace (M := M) (n + n)).decode ⟨w, hw⟩) (Fin.castAdd n i)
          rw [hdec]
          constructor
          · let v : Fin n → CanonicalRV.RVSort M := fun i => u (Fin.castAdd n i)
            have hFv : F w = rvValues v := rfl
            have hdecF : (rawRVSpace (M := M) n).decode ⟨F w, hdom⟩ = v := by
              apply rvValues_injective
              exact (SpecialTransformations.Section4.rvValues_decode ⟨F w, hdom⟩).trans hFv
            change v ∈ A.carrier
            exact hdecF ▸ hA1
          · intro i
            have h0 := hEq2 i
            by_cases hi : i ∈ I
            · simp only [hi, ↓reduceIte, Formula.realize_equal, realize_lrvRVZero3, Term.realize_var] at h0 ⊢
              exact Subtype.ext (h0.trans RVOperations.zero_val.symm)
            · simp only [hi, ↓reduceIte, Formula.realize_equal, Term.realize_var] at h0 ⊢
              exact Subtype.ext h0
      rw [heq]
      exact hint
    refine ⟨⟨C, hCdef⟩, ?_⟩
    ext w
    simp only [C, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨?_, fun i => ?_⟩
      · have h1 : (fun i => residueRV (Fin.append z.1 (e z).1 (Fin.castAdd n i))) =
            fun i => residueRV (z.1 i) := funext fun i => by simp [Fin.append_left]
        rw [h1]
        exact (Set.ext_iff.mp hA z.1).mp z.2
      · simp only [Fin.append_right, Fin.append_left]
        by_cases hi : i ∈ I <;> simp [e, hi, residueRV_zero]
    · rintro ⟨hA1, hEq2⟩
      let z1 : Fin n → Res M := fun i => w (Fin.castAdd n i)
      have hz1 : z1 ∈ shiftedRes Y I := by rw [hA]; exact hA1
      refine ⟨⟨z1, hz1⟩, ?_⟩
      funext j
      refine Fin.addCases (fun i => by simp [z1, Fin.append_left]) (fun i => ?_) j
      rw [Fin.append_right]
      apply residueRV_injective
      change residueRV (w (Fin.natAdd n i)) = residueRV (if i ∈ I then 0 else z1 i)
      have h0 := hEq2 i
      by_cases hi : i ∈ I
      · simp only [hi, ↓reduceIte, residueRV_zero] at h0 ⊢
        exact h0
      · simp only [z1, hi, ↓reduceIte] at h0 ⊢
        exact h0
  exact lemma_4_1_2 L.hc L.S.model00 L.S.base L.setup_residueField
    (shiftedRes Y I) (L.shiftedRes_resDef hY I)
    (zeroPiece Y I) (L.zeroPiece_resDef hY I) e hgraph

/-! ### The bounded RV-chart for `shiftedRes Y I` and its isomorphism / `ev^ℤ` -/

/-- Domain of `pieceChart Y hY I`: tuples `(residueRV (z i)).val` for `z ∈ shiftedRes Y I`. -/
def pieceDomain {n : ℕ} (Y : Set (Fin n → Res M)) (I : Finset (Fin n)) : Set (Fin n → M) :=
  {u | ∃ z ∈ shiftedRes Y I, u = fun i => (residueRV (z i)).val}

/-- Every tuple in `pieceDomain Y I` is proper and has `codeValue = 1` in every coordinate. -/
theorem pieceDomain_proper_and_one {n : ℕ} {Y : Set (Fin n → Res M)} {I : Finset (Fin n)}
    {u : Fin n → M} (hu : u ∈ pieceDomain Y I) :
    Proper u ∧ ∀ i, codeValue (u i) = 1 := by
  obtain ⟨z, hz, rfl⟩ := hu
  have hne : ∀ i, z i ≠ 0 := fun i => by
    by_cases hi : i ∈ I
    · rw [hz.1 i hi]; exact one_ne_zero
    · exact hz.2.1 i hi
  exact ⟨fun i => (nonzeroRV_and_codeValue_residueRV (hne i)).1,
    fun i => (nonzeroRV_and_codeValue_residueRV (hne i)).2⟩

/-- `pieceDomain Y I` is definable over `K` in `LRV`. -/
theorem pieceDomain_definable {n : ℕ} {Y : Set (Fin n → Res M)}
    (hY : ResDef (L.S.base : Set M) Y) (I : Finset (Fin n)) :
    (L.S.base : Set M).Definable LRV (pieceDomain Y I) := by
  obtain ⟨A, hA⟩ := L.shiftedRes_resDef hY I
  let φ : LRV.Formula (Fin n) := lrvFinAnd3 fun i =>
    (lrvMemRV3 (Term.var i) ⊓ ∼((Term.var i).equal lrvRVZero3)) ⊓
      (lrvLe3 (Term.var i) lrvRVOne3 ⊓ lrvLe3 lrvRVOne3 (Term.var i))
  have hφ : (L.S.base : Set M).Definable LRV {u : Fin n → M | φ.Realize u} :=
    (Set.empty_definable_iff.mpr ⟨φ, rfl⟩).mono (Set.empty_subset _)
  have hint := hφ.inter A.definable
  convert hint using 1
  ext u
  simp only [pieceDomain, Set.mem_inter_iff, Set.mem_ofPred_eq, φ, realize_lrvFinAnd3,
    Formula.realize_inf, Formula.realize_not, Formula.realize_equal, realize_lrvMemRV3,
    realize_lrvRVZero3, realize_lrvLe3, realize_lrvRVOne3, Term.realize_var]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hne : ∀ i, z i ≠ 0 := fun i => by
      by_cases hi : i ∈ I
      · rw [hz.1 i hi]; exact one_ne_zero
      · exact hz.2.1 i hi
    refine ⟨fun i => ?_, ?_⟩
    · have hu : iUnits (residueRV (z i)).val :=
        (CanonicalResidue.toRV_units_iff Values.presentationValuation
          Values.presentation_compatible (z i)).mpr (hne i)
      have hle := (GuardedRVNormalForm.units_iff_nonzero_orders (residueRV (z i))).mp hu
      refine ⟨⟨(residueRV (z i)).property,
        fun h0 => hne i ((residueRV_eq_zero (z i)).mp (Subtype.ext (h0.trans RVOperations.zero_val.symm)))⟩,
        ?_, ?_⟩
      · simpa only [RVOperations.one_val] using hle.2.1
      · simpa only [RVOperations.one_val] using hle.2.2
    · let r : Fin n → CanonicalRV.RVSort M := fun i => residueRV (z i)
      have hdom : (fun i => (residueRV (z i)).val) ∈ (rawRVSpace (M := M) n).domain := ⟨r, rfl⟩
      refine ⟨hdom, ?_⟩
      have hdec : (rawRVSpace (M := M) n).decode ⟨fun i => (residueRV (z i)).val, hdom⟩ = r := by
        apply rvValues_injective
        exact SpecialTransformations.Section4.rvValues_decode _
      change (rawRVSpace (M := M) n).decode ⟨fun i => (residueRV (z i)).val, hdom⟩ ∈ A.carrier
      rw [hdec]
      rw [hA] at hz
      exact hz
  · rintro ⟨hunits, ⟨hdom, hAu⟩⟩
    let r := (rawRVSpace (M := M) n).decode ⟨u, hdom⟩
    have hdr : ∀ i, (r i).val = u i := fun i =>
      congrFun (SpecialTransformations.Section4.rvValues_decode ⟨u, hdom⟩) i
    have hex : ∀ i, ∃ z : Res M, z ≠ 0 ∧ residueRV z = r i := by
      intro i
      have hne0 : r i ≠ 0 := fun h0 => (hunits i).1.2 ((hdr i).symm.trans (congrArg Subtype.val h0 |>.trans RVOperations.zero_val))
      have hle1 : Values.vrv (r i) ≤ Values.vrv (1 : CanonicalRV.RVSort M) :=
        (Values.vrv_le_iff (r i) 1).mpr (by rw [hdr i, RVOperations.one_val]; exact (hunits i).2.1)
      have hle2 : Values.vrv (1 : CanonicalRV.RVSort M) ≤ Values.vrv (r i) :=
        (Values.vrv_le_iff 1 (r i)).mpr (by rw [hdr i, RVOperations.one_val]; exact (hunits i).2.2)
      have hv1 : Values.vrv (r i) = (1 : Gamma M).val := by
        rw [le_antisymm hle1 hle2, RVOperations.vrv_one, Values.gamma_val_one]
      exact exists_residueRV_of_vrv_eq_one hne0 hv1
    choose z _ hzrv using hex
    have hzr : (fun i => residueRV (z i)) = r := funext hzrv
    refine ⟨z, ?_, funext fun i => by rw [hzrv i, hdr i]⟩
    rw [hA]
    change (fun i => residueRV (z i)) ∈ A.carrier
    rw [hzr]
    exact hAu

/-- `pieceDomain Y I` is `DefinableOverBase L.baseRV`. -/
theorem pieceDomain_definableOverBase {n : ℕ} {Y : Set (Fin n → Res M)}
    (hY : ResDef (L.S.base : Set M) Y) (I : Finset (Fin n)) :
    DefinableOverBase L.baseRV (fun _ : Fin n => .rv) (pieceDomain Y I) :=
  real_definableOverBase L.baseRV (fun _ : Fin n => .rv) (pieceDomain Y I)
    (raw_definableOver_sorted L.hc (L.S.base : Set M) (fun _ : Fin n => .rv) (pieceDomain Y I)
      (L.pieceDomain_definable hY I) (fun _ hu i => ((pieceDomain_proper_and_one hu).1 i).1))

/-- The bounded degree-`n`, arity-`n` RV-chart `(pieceDomain Y I, id, 1)`. -/
abbrev pieceChart {n : ℕ} (Y : Set (Fin n → Res M)) (hY : ResDef (L.S.base : Set M) Y)
    (I : Finset (Fin n)) : BoundedChart L.baseRV n where
  arity := n
  domain := pieceDomain Y I
  domain_definable := L.pieceDomain_definableOverBase hY I
  coordinate := id
  coordinate_definable := by
    have h1 : (L.S.base : Set M).Definable LRV
        {w : Fin (n + n) → M | w ∘ FiniteTupleBlocks.headIndex n n ∈ pieceDomain Y I} :=
      (L.pieceDomain_definable hY I).preimage_comp (FiniteTupleBlocks.headIndex n n)
    let φ : LRV.Formula (Fin (n + n)) :=
      lrvFinAnd3 fun i =>
        (Term.var (FiniteTupleBlocks.headIndex n n i)).equal
          (Term.var (FiniteTupleBlocks.tailIndex n n i))
    have h2 : (L.S.base : Set M).Definable LRV {w : Fin (n + n) → M | φ.Realize w} :=
      (Set.empty_definable_iff.mpr ⟨φ, rfl⟩).mono (Set.empty_subset _)
    have hdef : (L.S.base : Set M).Definable LRV (graphOn (pieceDomain Y I) id) := by
      convert h1.inter h2 using 1
      ext w
      simp only [graphOn, id_eq, Set.mem_inter_iff, Set.mem_ofPred_eq, φ, realize_lrvFinAnd3,
        Formula.realize_equal, Term.realize_var]
      exact and_congr Iff.rfl ⟨fun h i => congrFun h i, fun h => funext h⟩
    refine real_definableOverBase L.baseRV (fun _ : Fin (n + n) => .rv) _
      (raw_definableOver_sorted L.hc (L.S.base : Set M) (fun _ : Fin (n + n) => .rv) _ hdef ?_)
    intro w ⟨hdom, heq⟩ j
    have hhead : ∀ i, iRV ((w ∘ FiniteTupleBlocks.headIndex n n) i) :=
      fun i => ((pieceDomain_proper_and_one hdom).1 i).1
    have htail : ∀ i, iRV ((w ∘ FiniteTupleBlocks.tailIndex n n) i) := fun i => by
      have hi : w (FiniteTupleBlocks.headIndex n n i) = w (FiniteTupleBlocks.tailIndex n n i) :=
        congrFun heq i
      change iRV (w (FiniteTupleBlocks.tailIndex n n i))
      rw [← hi]
      exact hhead i
    rw [← FiniteTupleBlocks.join_reconstruct n n w]
    exact forall_join (iRV (M := M)) n n _ _ hhead htail j
  coordinate_proper := fun _ hu => (pieceDomain_proper_and_one hu).1
  finite_fibres := fun t => (Set.finite_singleton t).subset (fun _ h => h.2)
  volume := fun _ => 1
  volume_definable :=
    constant_volume_definable L.baseRV (pieceDomain Y I) (L.pieceDomain_definableOverBase hY I)
      1 (GammaGroupNames.one_definable_base L.baseRV)
  domain_bounded := by
    refine ⟨1, fun u hu i _ => ?_⟩
    change u ∈ pieceDomain Y I at hu
    rw [(pieceDomain_proper_and_one hu).2 i, inv_one]
    exact ⟨le_rfl, le_rfl⟩

/-- `redObject_aux (zeroPiece Y I)` is isomorphic to `liftOf (pieceChart Y hY I)`. -/
theorem redObject_zeroPiece_iso_pieceChart {n : ℕ} (Y : Set (Fin n → Res M))
    (hY : ResDef (L.S.base : Set M) Y) (I : Finset (Fin n)) :
    Isomorphic (ModelValueGroup M) (L.redObject_aux (zeroPiece Y I) (L.zeroPiece_resDef hY I))
      (Theorem726.liftOf (ModelValueGroup M) L.S.model00 L.hc L.S.uncountable L.S.saturated
        modelValued_compatible L.S.base L.S.small L.S.nontrivialDefinableGamma
        (L.pieceChart Y hY I)) := by
  have hE := DiamondGroupoid.isomorphic_equivalence (G := ModelValueGroup M) (S := (L.S.base : Set M))
    (n := n) L.S.model00 L.hc L.S.uncountable.le L.S.saturated L.S.small modelValued_compatible
  have hO : ∀ p ∈ (L.redDefSet (zeroPiece Y I) (L.zeroPiece_resDef hY I)).carrier,
      ∀ j, (1 : Gamma M).val ≤ vfValue (p.1 j) :=
    fun p hp j => (mem_valuationSubring_iff_one_le (p.1 j)).mp (hp.1 j)
  obtain ⟨X', hP', hmem', hiso_shift⟩ := L.shift_finset_iso I
    (L.redDefSet (zeroPiece Y I) (L.zeroPiece_resDef hY I))
    (L.redPreimage_proper (zeroPiece Y I) (L.zeroPiece_resDef hY I)) hO
  -- Key equivalence: `x' ∈ shifted redPreimage (zeroPiece Y I) ↔ tupleRV x' ∈ pieceDomain Y I`.
  have hshift_iff (x' : Fin n → VF M) :
      (x', (Fin.elim0 : Fin 0 → DiamondIntegral.Section2.RVInfinity M)) ∈ X'.carrier ↔
        rvValues (tupleRV x') ∈ pieceDomain Y I := by
    rw [hmem']
    change (fun j => x' j - if j ∈ I then (1 : VF M) else 0) ∈ redPreimage (zeroPiece Y I) ↔ _
    constructor
    · rintro ⟨hx, hyY, hy0⟩
      let x : Fin n → VF M := fun j => x' j - if j ∈ I then (1 : VF M) else 0
      let y : Fin n → Res M := fun j => IsLocalRing.residue _ ⟨x j, hx j⟩
      have hy0' : ∀ i, y i = 0 ↔ i ∈ I := hy0
      let z : Fin n → Res M := fun j => if j ∈ I then 1 else y j
      have hz_mem : z ∈ shiftedRes Y I := by
        refine ⟨fun i hi => by simp [z, hi], fun i hi => by simp [z, hi]; exact mt (hy0' i).mp hi, ?_⟩
        have heq : (fun i => if i ∈ I then (0 : Res M) else z i) = y := by
          funext i
          by_cases hi : i ∈ I
          · simp [z, hi, (hy0' i).mpr hi]
          · simp [z, hi]
        rw [heq]
        exact hyY
      refine ⟨z, hz_mem, funext fun j => ?_⟩
      have hx'j : x' j ∈ (Values.presentationValuation (M := M)).valuationSubring := by
        by_cases hj : j ∈ I
        · have h1 : (1 : VF M) ∈ (Values.presentationValuation (M := M)).valuationSubring :=
            Subring.one_mem _
          have heq : x' j = x j + 1 := by simp [x, hj]
          rw [heq]
          exact Subring.add_mem _ (hx j) h1
        · have heq : x' j = x j := by simp [x, hj]
          rw [heq]
          exact hx j
      have hres_x' : IsLocalRing.residue _ (⟨x' j, hx'j⟩ : (Values.presentationValuation (M := M)).valuationSubring) = z j := by
        by_cases hj : j ∈ I
        · have heq : (⟨x' j, hx'j⟩ : (Values.presentationValuation (M := M)).valuationSubring) =
              ⟨x j, hx j⟩ + 1 := Subtype.ext (by simp [x, hj])
          rw [heq, map_add, map_one]
          change y j + 1 = z j
          rw [(hy0' j).mpr hj, zero_add]
          simp [z, hj]
        · have heq : (⟨x' j, hx'j⟩ : (Values.presentationValuation (M := M)).valuationSubring) =
              ⟨x j, hx j⟩ := Subtype.ext (by simp [x, hj])
          rw [heq]
          simp [z, y, hj]
      have hzne : z j ≠ 0 := by
        by_cases hj : j ∈ I
        · simp [z, hj]
        · simp [z, hj]; exact mt (hy0' j).mp hj
      have hrv := rv_eq_residueRV_of_residue_ne_zero hx'j (by rw [hres_x']; exact hzne)
      rw [hres_x'] at hrv
      exact congrArg Subtype.val hrv
    · rintro ⟨z, hz, hrv⟩
      have hzne : ∀ j, z j ≠ 0 := fun j => by
        by_cases hj : j ∈ I
        · rw [hz.1 j hj]; exact one_ne_zero
        · exact hz.2.1 j hj
      have hx' : ∀ j, ∃ hx'j : x' j ∈ (Values.presentationValuation (M := M)).valuationSubring,
          IsLocalRing.residue _ ⟨x' j, hx'j⟩ = z j := fun j =>
        mem_valuationSubring_and_residue_of_rv_eq_residueRV (hzne j)
          (Subtype.ext (congrFun hrv j))
      choose hx'j hres_x' using hx'
      have hx : ∀ j, (x' j - if j ∈ I then (1 : VF M) else 0) ∈
          (Values.presentationValuation (M := M)).valuationSubring := fun j => by
        by_cases hj : j ∈ I
        · simp only [hj, ↓reduceIte]
          exact Subring.sub_mem _ (hx'j j) (Subring.one_mem _)
        · simp only [hj, ↓reduceIte, sub_zero]
          exact hx'j j
      have hres_x : ∀ j, IsLocalRing.residue _ ⟨x' j - if j ∈ I then (1 : VF M) else 0, hx j⟩ =
          if j ∈ I then 0 else z j := fun j => by
        by_cases hj : j ∈ I
        · have heq : (⟨x' j - if j ∈ I then (1 : VF M) else 0, hx j⟩ :
              (Values.presentationValuation (M := M)).valuationSubring) = ⟨x' j, hx'j j⟩ - 1 :=
            Subtype.ext (by simp [hj])
          rw [heq, map_sub, map_one, hres_x' j, hz.1 j hj, sub_self]
          simp [hj]
        · have heq : (⟨x' j - if j ∈ I then (1 : VF M) else 0, hx j⟩ :
              (Values.presentationValuation (M := M)).valuationSubring) = ⟨x' j, hx'j j⟩ :=
            Subtype.ext (by simp [hj])
          rw [heq, hres_x' j]
          simp [hj]
      refine ⟨hx, ?_, fun j => ?_⟩
      · have hfun : (fun j => IsLocalRing.residue _
            ⟨x' j - if j ∈ I then (1 : VF M) else 0, hx j⟩) =
            (fun j => if j ∈ I then 0 else z j) := funext hres_x
        rw [hfun]
        exact hz.2.2
      · change IsLocalRing.residue _
            (⟨x' j - if j ∈ I then (1 : VF M) else 0, hx j⟩ : (Values.presentationValuation (M := M)).valuationSubring) = 0 ↔ j ∈ I
        rw [hres_x j]
        by_cases hj : j ∈ I
        · simp [hj]
        · simp [hj, hz.2.1 j hj]
  have hmemLift (x : Fin n → VF M) (t : Fin (n + n) → DiamondIntegral.Section2.RVInfinity M) :
      (x, t) ∈ (Theorem726.liftOf (ModelValueGroup M) L.S.model00 L.hc L.S.uncountable L.S.saturated
          modelValued_compatible L.S.base L.S.small L.S.nontrivialDefinableGamma
          (L.pieceChart Y hY I)).carrier.carrier ↔
        rvValues t = StrictCharts.encode (rvValues (tupleRV x)) ∧
          rvValues (tupleRV x) ∈ pieceDomain Y I := by
    refine (Bounded.mem_liftOf (ModelValueGroup M) L.S.model00 L.hc L.S.uncountable L.S.saturated
      modelValued_compatible L.S.base L.S.small L.S.nontrivialDefinableGamma
      (L.pieceChart Y hY I) x t).trans ?_
    constructor
    · rintro ⟨u, hu, he, hcoord⟩
      have hcoord' : u = rvValues (tupleRV x) := hcoord
      subst hcoord'
      exact ⟨he, hu⟩
    · rintro ⟨he, hu⟩
      exact ⟨rvValues (tupleRV x), hu, he, rfl⟩
  have hiso_lift : Isomorphic (ModelValueGroup M)
      (Theorem726.liftOf (ModelValueGroup M) L.S.model00 L.hc L.S.uncountable L.S.saturated
        modelValued_compatible L.S.base L.S.small L.S.nontrivialDefinableGamma
        (L.pieceChart Y hY I))
      (L.formZeroObjectN X' hP') := by
    refine L.labelDrop_iso_any _ X' hP' ?_ ?_ ?_ ?_
    · intro p hp
      exact (hshift_iff p.1).mpr ((hmemLift p.1 p.2).mp hp).2
    · intro p hp q hq hpq
      have h1 := ((hmemLift p.1 p.2).mp hp).1
      have h2 := ((hmemLift q.1 q.2).mp hq).1
      rw [hpq] at h1
      exact Prod.ext hpq (rvValues_injective (h1.trans h2.symm))
    · intro x hx
      have hu : rvValues (tupleRV x) ∈ pieceDomain Y I := (hshift_iff x).mp hx
      have hu0 : rvValues (tupleRV x) ∈ sortedUniverse (fun _ : Fin n => SortTag.rv) :=
        fun i => ((pieceDomain_proper_and_one hu).1 i).1
      obtain ⟨t, ht⟩ := Bounded.exists_labels _ (StrictCharts.encode_nonzero hu0)
      exact ⟨t, (hmemLift x t).mpr ⟨ht, hu⟩⟩
    · intro p
      rfl
  exact hE.trans hiso_shift (hE.symm hiso_lift)

/-- `L.evZ (pieceChart Y hY I) = Kι [zeroPiece Y I]` in `𝐊_k`. -/
theorem evZ_pieceChart {n : ℕ} (Y : Set (Fin n → Res M)) (hY : ResDef (L.S.base : Set M) Y)
    (I : Finset (Fin n)) :
    letI := L.residueAlgebra
    L.evZ (L.pieceChart Y hY I) =
      Kι (ConsSet.pt k) false
        (resClass L.hc L.S.model00 L.S.base L.setup_residueField (zeroPiece Y I)
          (L.zeroPiece_resDef hY I)) := by
  let _ := L.residueAlgebra
  let P (γ : Fin n → WithTop ℤ) : Prop :=
    ∀ i, ∃ m : ℤ, γ i = (m : WithTop ℤ) ∧
      L.rvtPow (m : WithTop ℤ) ≠ 0 ∧ Values.vrv (L.rvtPow (m : WithTop ℤ)) = (1 : Gamma M).val
  have hterm : ∀ p : (Fin n → WithTop ℤ) × ℚ,
      Kι (ConsSet.pt k) false (L.evClass (L.pieceChart Y hY I) p.1 p.2) *
          KL (ConsSet.pt k) false (-p.2) =
        (Kι (ConsSet.pt k) false (L.evClass (L.constOneChart n) p.1 p.2) *
          KL (ConsSet.pt k) false (-p.2)) *
          Kι (ConsSet.pt k) false
            (resClass L.hc L.S.model00 L.S.base L.setup_residueField (zeroPiece Y I)
              (L.zeroPiece_resDef hY I)) := by
    rintro ⟨γ, w⟩
    dsimp only
    by_cases hw : w = 0
    · subst hw
      by_cases hP : P γ
      · have hex : ∀ i, ∃ c : Res M, c ≠ 0 ∧ residueRV c = L.rvtPow (γ i) ∧
            (residueRV c).val ∈ (L.S.base : Set M) := by
          intro i
          obtain ⟨m, hm, h0, hv1⟩ := hP i
          obtain ⟨c, hc0, hcrv, hbase⟩ := L.rvtPow_unit_mem_base h0 hv1
          exact ⟨c, hc0, by rw [hm]; exact hcrv, hbase⟩
        choose c hc0 hcrv hbase using hex
        have hγ_ne_top : ∀ i, γ i ≠ ⊤ := fun i => by
          obtain ⟨m, hm, _, _⟩ := hP i
          rw [hm]; exact WithTop.coe_ne_top
        have h1set : L.evSet (L.constOneChart n) γ 0 = {fun i => (c i)⁻¹} := by
          apply Set.ext
          intro (x : Fin n → Res M)
          simp only [evSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
          constructor
          · rintro ⟨_, _, hdom, _⟩
            funext i
            have hui : (L.rvtPow (γ i) * residueRV (x i)).val = (1 : CanonicalRV.RVSort M).val :=
              congrFun hdom i
            rw [← hcrv i, ← residueRV_mul] at hui
            have hmul : c i * x i = 1 :=
              residueRV_injective ((Subtype.ext hui).trans residueRV_one.symm)
            exact eq_inv_of_mul_eq_one_right hmul
          · rintro rfl
            refine ⟨fun i _ => inv_ne_zero (hc0 i), fun i hi => absurd hi (hγ_ne_top i), ?_, ?_⟩
            · funext i
              change (L.rvtPow (γ i) * residueRV (c i)⁻¹).val = (1 : CanonicalRV.RVSort M).val
              rw [← hcrv i, ← residueRV_mul, mul_inv_cancel₀ (hc0 i), residueRV_one]
            · simp [Chart.correctedWeight, L.ratValue_zero]
        have h1cls : L.evClass (L.constOneChart n) γ 0 = 1 := by
          unfold evClass
          rw [resClass_congr_v L.hc L.S.model00 L.S.base L.setup_residueField h1set
            (L.evSet_resDef (L.constOneChart n) γ 0)
            (h1set ▸ L.evSet_resDef (L.constOneChart n) γ 0)]
          exact Section4.resClass_singleton L.hc L.S.model00 L.S.base L.setup_residueField (fun i => (c i)⁻¹) _
        have hPset : L.evSet (L.pieceChart Y hY I) γ 0 =
            {x : Fin n → Res M | (fun i => c i * x i) ∈ shiftedRes Y I} := by
          apply Set.ext
          intro (x : Fin n → Res M)
          simp only [evSet, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨_, _, ⟨z, hz, hdom⟩, _⟩
            have heq : (fun i => c i * x i) = z := by
              funext i
              have hi := congrFun hdom i
              rw [← hcrv i, ← residueRV_mul] at hi
              exact residueRV_injective (Subtype.ext hi)
            rw [heq]
            exact hz
          · intro hcx
            have hne_cx : ∀ i, c i * x i ≠ 0 := fun i => by
              by_cases hi : i ∈ I
              · have h1 : c i * x i = 1 := hcx.1 i hi
                rw [h1]; exact one_ne_zero
              · exact hcx.2.1 i hi
            have hdom : (fun i => (L.rvtPow (γ i) * residueRV (x i)).val) ∈ pieceDomain Y I :=
              ⟨fun i => c i * x i, hcx, funext fun i => by rw [← hcrv i, ← residueRV_mul]⟩
            refine ⟨fun i _ => fun hx0 => hne_cx i (by rw [hx0, mul_zero]),
              fun i hi => absurd hi (hγ_ne_top i), hdom, ?_⟩
            change (1 : Gamma M) *
              (∏ i : Fin n, codeValue (L.rvtPow (γ i) * residueRV (x i)).val) = L.ratValue 0
            have hprod : (∏ i : Fin n, codeValue (L.rvtPow (γ i) * residueRV (x i)).val) = 1 :=
              Finset.prod_eq_one fun i _ => (pieceDomain_proper_and_one hdom).2 i
            rw [hprod, one_mul, L.ratValue_zero]
        -- Bijection `x ↦ fun i => c i * x i` from `evSet (pieceChart) γ 0` to `shiftedRes Y I`.
        let e : {x : Fin n → Res M | (fun i => c i * x i) ∈ shiftedRes Y I} ≃ shiftedRes Y I :=
          { toFun := fun x => ⟨fun i => c i * x.1 i, x.2⟩
            invFun := fun z => ⟨fun i => (c i)⁻¹ * z.1 i, by
              show (fun i => c i * ((c i)⁻¹ * z.1 i)) ∈ shiftedRes Y I
              have heq : (fun i => c i * ((c i)⁻¹ * z.1 i)) = z.1 :=
                funext fun i => by rw [mul_inv_cancel_left₀ (hc0 i)]
              rw [heq]; exact z.2⟩
            left_inv := fun x => Subtype.ext (funext fun i => by
              dsimp only; rw [inv_mul_cancel_left₀ (hc0 i)])
            right_inv := fun z => Subtype.ext (funext fun i => by
              dsimp only; rw [mul_inv_cancel_left₀ (hc0 i)]) }
        have hgraph : ResDef (L.S.base : Set M)
            {w : Fin (n + n) → Res M |
              ∃ x : {x : Fin n → Res M | (fun i => c i * x i) ∈ shiftedRes Y I},
                w = Fin.append x.1 (e x).1} := by
          obtain ⟨A, hA⟩ := L.shiftedRes_resDef hY I
          let F2 : (Fin (n + n) → M) → (Fin n → M) := fun w i => w (Fin.natAdd n i)
          have hF2 : (L.S.base : Set M).DefinableMap LRV F2 := fun _ => Set.DefinableFun.proj LRV
          have hpre : (L.S.base : Set M).Definable LRV (F2 ⁻¹' (rawRVSpace (M := M) n).preimage A.carrier) :=
            A.definable.preimage_map hF2
          -- Equality `w (natAdd n i) = iRVMul (residueRV (c i)).val (w (castAdd n i))`
          let mulF : Fin n → (Fin (n + n) → M) → M :=
            fun i w => iRVMul (residueRV (c i)).val (w (Fin.castAdd n i))
          have hmulF : ∀ i, (L.S.base : Set M).DefinableFun LRV (mulF i) := fun i =>
            (Set.DefinableFun.of_empty
              (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.rvMul)).comp
              (fun j : Fin 2 => by
                fin_cases j
                · exact LRV.definableFun_const (Fin (n + n)) (hbase i)
                · exact Set.DefinableFun.proj LRV)
          have heq_def : ∀ i : Fin n, (L.S.base : Set M).Definable LRV
              {w : Fin (n + n) → M | w (Fin.natAdd n i) = mulF i w} := fun i => by
            let φeq : LRV.Formula (Fin 2) := (Term.var 0).equal (Term.var 1)
            have hφeq : (L.S.base : Set M).Definable LRV {z : Fin 2 → M | φeq.Realize z} :=
              (Set.empty_definable_iff.mpr ⟨φeq, rfl⟩).mono (Set.empty_subset _)
            let M2 : (Fin (n + n) → M) → (Fin 2 → M) :=
              fun w => ![w (Fin.natAdd n i), mulF i w]
            have hM2 : (L.S.base : Set M).DefinableMap LRV M2 := fun j => by
              fin_cases j
              · exact Set.DefinableFun.proj LRV
              · exact hmulF i
            convert hφeq.preimage_map hM2 using 1
            ext w
            simp [φeq, M2]
          have hRV_all : (L.S.base : Set M).Definable LRV
              {w : Fin (n + n) → M | ∀ j, iRV (w j)} := by
            let φrv : LRV.Formula (Fin (n + n)) := lrvFinAnd3 fun j => lrvMemRV3 (Term.var j)
            have hφrv : (L.S.base : Set M).Definable LRV {w : Fin (n + n) → M | φrv.Realize w} :=
              (Set.empty_definable_iff.mpr ⟨φrv, rfl⟩).mono (Set.empty_subset _)
            convert hφrv using 1
            ext w
            simp [φrv, realize_lrvFinAnd3, realize_lrvMemRV3]
          have hall_eq : (L.S.base : Set M).Definable LRV
              (⋂ i : Fin n, {w : Fin (n + n) → M | w (Fin.natAdd n i) = mulF i w}) :=
            Set.definable_iInter_of_finite heq_def
          let C : Set (Fin (n + n) → CanonicalRV.RVSort M) :=
            {u | (fun i => u (Fin.natAdd n i)) ∈ A.carrier ∧
              ∀ i, u (Fin.natAdd n i) = residueRV (c i) * u (Fin.castAdd n i)}
          have hCdef : (L.S.base : Set M).Definable LRV ((rawRVSpace (M := M) (n + n)).preimage C) := by
            have hint := (hRV_all.inter hall_eq).inter hpre
            have heq : (rawRVSpace (M := M) (n + n)).preimage C =
                ({w : Fin (n + n) → M | ∀ j, iRV (w j)} ∩
                  ⋂ i : Fin n, {w : Fin (n + n) → M | w (Fin.natAdd n i) = mulF i w}) ∩
                  F2 ⁻¹' (rawRVSpace (M := M) n).preimage A.carrier := by
              ext w
              simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
              constructor
              · rintro ⟨hw, hA2, hEq2⟩
                let u : Fin (n + n) → CanonicalRV.RVSort M := (rawRVSpace (M := M) (n + n)).decode ⟨w, hw⟩
                have hdu : ∀ j, (u j).val = w j := fun j =>
                  congrFun (SpecialTransformations.Section4.rvValues_decode ⟨w, hw⟩) j
                refine ⟨⟨fun j => by rw [← hdu j]; exact (u j).property, fun i => ?_⟩, ?_⟩
                · change w (Fin.natAdd n i) = iRVMul (residueRV (c i)).val (w (Fin.castAdd n i))
                  have heqi : u (Fin.natAdd n i) = residueRV (c i) * u (Fin.castAdd n i) := hEq2 i
                  rw [← hdu (Fin.natAdd n i), heqi, RVOperations.mul_val, hdu (Fin.castAdd n i)]
                · let v : Fin n → CanonicalRV.RVSort M := fun i => u (Fin.natAdd n i)
                  have hFv : F2 w = rvValues v := funext fun i => (hdu (Fin.natAdd n i)).symm
                  have hdom : F2 w ∈ (rawRVSpace (M := M) n).domain := ⟨v, hFv.symm⟩
                  refine ⟨hdom, ?_⟩
                  have hdec : (rawRVSpace (M := M) n).decode ⟨F2 w, hdom⟩ = v := by
                    apply rvValues_injective
                    exact (SpecialTransformations.Section4.rvValues_decode ⟨F2 w, hdom⟩).trans hFv
                  change (rawRVSpace (M := M) n).decode ⟨F2 w, hdom⟩ ∈ A.carrier
                  rw [hdec]
                  exact hA2
              · rintro ⟨⟨hRV, hEq2⟩, ⟨hdom, hA2⟩⟩
                let u : Fin (n + n) → CanonicalRV.RVSort M := fun j => ⟨w j, hRV j⟩
                have huw : rvValues u = w := rfl
                have hw : w ∈ (rawRVSpace (M := M) (n + n)).domain := ⟨u, huw⟩
                have hdec : (rawRVSpace (M := M) (n + n)).decode ⟨w, hw⟩ = u := by
                  apply rvValues_injective
                  exact (SpecialTransformations.Section4.rvValues_decode ⟨w, hw⟩).trans huw.symm
                refine ⟨hw, ?_⟩
                change (fun i => ((rawRVSpace (M := M) (n + n)).decode ⟨w, hw⟩) (Fin.natAdd n i)) ∈ A.carrier ∧
                  ∀ i, ((rawRVSpace (M := M) (n + n)).decode ⟨w, hw⟩) (Fin.natAdd n i) =
                    residueRV (c i) * ((rawRVSpace (M := M) (n + n)).decode ⟨w, hw⟩) (Fin.castAdd n i)
                rw [hdec]
                constructor
                · let v : Fin n → CanonicalRV.RVSort M := fun i => u (Fin.natAdd n i)
                  have hFv : F2 w = rvValues v := rfl
                  have hdecF : (rawRVSpace (M := M) n).decode ⟨F2 w, hdom⟩ = v := by
                    apply rvValues_injective
                    exact (SpecialTransformations.Section4.rvValues_decode ⟨F2 w, hdom⟩).trans hFv
                  change v ∈ A.carrier
                  exact hdecF ▸ hA2
                · intro i
                  have hi : w (Fin.natAdd n i) = iRVMul (residueRV (c i)).val (w (Fin.castAdd n i)) :=
                    hEq2 i
                  exact Subtype.ext (hi.trans (RVOperations.mul_val (residueRV (c i)) (u (Fin.castAdd n i))).symm)
            rw [heq]
            exact hint
          refine ⟨⟨C, hCdef⟩, ?_⟩
          ext w
          simp only [C, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨x, rfl⟩
            refine ⟨?_, fun i => ?_⟩
            · have h2 : (fun i => residueRV (Fin.append x.1 (e x).1 (Fin.natAdd n i))) =
                  fun i => residueRV (c i * x.1 i) := funext fun i => by
                rw [Fin.append_right]
                rfl
              rw [h2]
              exact (Set.ext_iff.mp hA (fun i => c i * x.1 i)).mp x.2
            · rw [Fin.append_right, Fin.append_left]
              change residueRV (c i * x.1 i) = residueRV (c i) * residueRV (x.1 i)
              exact residueRV_mul (c i) (x.1 i)
          · rintro ⟨hA2, hEq2⟩
            have hmul_eq : ∀ i, w (Fin.natAdd n i) = c i * w (Fin.castAdd n i) := fun i =>
              residueRV_injective ((hEq2 i).trans (residueRV_mul (c i) _).symm)
            let x1 : Fin n → Res M := fun i => w (Fin.castAdd n i)
            have hx1 : (fun i => c i * x1 i) ∈ shiftedRes Y I := by
              rw [hA]
              change (fun i => residueRV (c i * x1 i)) ∈ A.carrier
              have heq : (fun i => residueRV (c i * x1 i)) = fun i => residueRV (w (Fin.natAdd n i)) :=
                funext fun i => by rw [hmul_eq i]
              rw [heq]
              exact hA2
            refine ⟨⟨x1, hx1⟩, ?_⟩
            funext j
            refine Fin.addCases (fun i => by rw [Fin.append_left]) (fun i => ?_) j
            rw [Fin.append_right]
            exact hmul_eq i
        have hPcls : L.evClass (L.pieceChart Y hY I) γ 0 =
            resClass L.hc L.S.model00 L.S.base L.setup_residueField (zeroPiece Y I)
              (L.zeroPiece_resDef hY I) := by
          unfold evClass
          rw [resClass_congr_v L.hc L.S.model00 L.S.base L.setup_residueField hPset
            (L.evSet_resDef (L.pieceChart Y hY I) γ 0)
            (hPset ▸ L.evSet_resDef (L.pieceChart Y hY I) γ 0)]
          exact (lemma_4_1_2 L.hc L.S.model00 L.S.base L.setup_residueField
            _ (hPset ▸ L.evSet_resDef (L.pieceChart Y hY I) γ 0)
            (shiftedRes Y I) (L.shiftedRes_resDef hY I) e hgraph).trans
            (L.resClass_shiftedRes_eq_zeroPiece hY I)
        rw [hPcls, h1cls, map_one, neg_zero, KL_zero_v, mul_one, mul_one, one_mul]
      · -- Some coordinate `i` fails `P`: both `evSet`s are empty.
        dsimp only [P] at hP
        push Not at hP
        obtain ⟨i, hi⟩ := hP
        have hbad : ∀ (x : Fin n → Res M), (∀ j, γ j ≠ ⊤ → x j ≠ 0) →
            ¬ (NonzeroRV (L.rvtPow (γ i) * residueRV (x i)).val ∧
              codeValue (L.rvtPow (γ i) * residueRV (x i)).val = 1) := by
          intro x hx ⟨hnz, hcv⟩
          cases hγi : γ i with
          | top =>
              rw [hγi] at hnz
              change NonzeroRV ((0 : CanonicalRV.RVSort M) * residueRV (x i)).val at hnz
              rw [zero_mul, RVOperations.zero_val] at hnz
              exact hnz.2 rfl
          | coe m =>
              have hxi : x i ≠ 0 := hx i (by rw [hγi]; exact WithTop.coe_ne_top)
              have hrxv : Values.vrv (residueRV (x i)) = (1 : Gamma M).val := by
                have hu_u : iUnits (residueRV (x i)).val :=
                  (CanonicalResidue.toRV_units_iff Values.presentationValuation
                    Values.presentation_compatible (x i)).mpr hxi
                have hle := (GuardedRVNormalForm.units_iff_nonzero_orders (residueRV (x i))).mp hu_u
                rw [le_antisymm ((Values.vrv_le_iff _ 1).mpr hle.2.1) ((Values.vrv_le_iff 1 _).mpr hle.2.2),
                  RVOperations.vrv_one, Values.gamma_val_one]
              simp only [codeValue, hnz, ↓reduceDIte] at hcv
              have hv_prod : Values.vrv (L.rvtPow (m : WithTop ℤ) * residueRV (x i)) = (1 : Gamma M).val := by
                have h' : Values.vrv (L.rvtPow (γ i) * residueRV (x i)) = (1 : Gamma M).val :=
                  congrArg Subtype.val hcv
                rwa [hγi] at h'
              have hmul_v : Values.vrv (L.rvtPow (m : WithTop ℤ) * residueRV (x i)) =
                  Values.vrv (L.rvtPow (m : WithTop ℤ)) := by
                change RVOperations.vrvHom (L.rvtPow (m : WithTop ℤ) * residueRV (x i)) = _
                rw [map_mul]
                change Values.vrv (L.rvtPow (m : WithTop ℤ)) * Values.vrv (residueRV (x i)) = _
                rw [hrxv, Values.gamma_val_one, mul_one]
              have hv1 : Values.vrv (L.rvtPow (m : WithTop ℤ)) = (1 : Gamma M).val :=
                hmul_v.symm.trans hv_prod
              have hne0 : L.rvtPow (m : WithTop ℤ) ≠ 0 := by
                intro h0
                rw [h0, RVOperations.vrv_zero] at hv1
                exact (1 : Gamma M).property (hv1.symm.trans Values.infinity_eq_zero.symm)
              exact hi m hγi hne0 hv1
        have hP0 : L.evSet (L.pieceChart Y hY I) γ 0 = ∅ := by
          apply Set.ext
          intro (x : Fin n → Res M)
          simp only [evSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨hx, _, hdom, _⟩
          exact hbad x hx ⟨(pieceDomain_proper_and_one hdom).1 i, (pieceDomain_proper_and_one hdom).2 i⟩
        have h10 : L.evSet (L.constOneChart n) γ 0 = ∅ := by
          apply Set.ext
          intro (x : Fin n → Res M)
          simp only [evSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨hx, _, hdom, _⟩
          have heq : (L.rvtPow (γ i) * residueRV (x i)).val = (1 : CanonicalRV.RVSort M).val :=
            congrFun hdom i
          exact hbad x hx (by
            rw [heq]
            exact ⟨GammaRVLifts.unit_nonzero_code 1, GammaRVLifts.valueHom.map_one⟩)
        rw [L.evClass_eq_zero_of_empty (L.pieceChart Y hY I) γ 0 hP0,
          L.evClass_eq_zero_of_empty (L.constOneChart n) γ 0 h10, map_zero, zero_mul, zero_mul]
    · -- `w ≠ 0`: both `evSet`s are empty since `correctedWeight = 1 = ratValue 0`.
      have hP0 : L.evSet (L.pieceChart Y hY I) γ w = ∅ := by
        apply Set.ext
        intro (x : Fin n → Res M)
        simp only [evSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, _, hdom, hwt⟩
        have h1 : (L.pieceChart Y hY I).correctedWeight
            (fun i => (L.rvtPow (γ i) * residueRV (x i)).val) = 1 := by
          change (1 : Gamma M) *
            (∏ i : Fin n, codeValue (L.rvtPow (γ i) * residueRV (x i)).val) = 1
          rw [Finset.prod_eq_one fun i _ => (pieceDomain_proper_and_one hdom).2 i, one_mul]
        rw [h1, ← L.ratValue_zero] at hwt
        exact hw (L.ratValue_injective hwt.symm)
      have h10 : L.evSet (L.constOneChart n) γ w = ∅ := by
        apply Set.ext
        intro (x : Fin n → Res M)
        simp only [evSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, _, _, hwt⟩
        have h1 : (L.constOneChart n).correctedWeight
            (fun i => (L.rvtPow (γ i) * residueRV (x i)).val) = 1 := by
          simp [Chart.correctedWeight]
        rw [h1, ← L.ratValue_zero] at hwt
        exact hw (L.ratValue_injective hwt.symm)
      rw [L.evClass_eq_zero_of_empty (L.pieceChart Y hY I) γ w hP0,
        L.evClass_eq_zero_of_empty (L.constOneChart n) γ w h10, map_zero, zero_mul, zero_mul]
  let F : Finset ((Fin n → WithTop ℤ) × ℚ) := (L.evZ_finite (L.constOneChart n)).toFinset
  have hsub : (Function.support fun p : (Fin n → WithTop ℤ) × ℚ =>
      Kι (ConsSet.pt k) false (L.evClass (L.constOneChart n) p.1 p.2) *
        KL (ConsSet.pt k) false (-p.2)) ⊆ (F : Set _) := by
    intro p hp
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    by_contra hne
    simp only [Set.mem_ofPred_eq, Set.not_nonempty_iff_eq_empty] at hne
    exact hp (by dsimp only; rw [L.evClass_eq_zero_of_empty (L.constOneChart n) p.1 p.2 hne, map_zero, zero_mul])
  have hsub2 : (Function.support fun p : (Fin n → WithTop ℤ) × ℚ =>
      Kι (ConsSet.pt k) false (L.evClass (L.constOneChart n) p.1 p.2) *
        KL (ConsSet.pt k) false (-p.2) *
        Kι (ConsSet.pt k) false
          (resClass L.hc L.S.model00 L.S.base L.setup_residueField (zeroPiece Y I)
            (L.zeroPiece_resDef hY I))) ⊆ (F : Set _) := by
    intro p hp
    apply hsub
    intro h0
    dsimp only at h0
    exact hp (by dsimp only; rw [h0, zero_mul])
  change ∑ᶠ p : (Fin n → WithTop ℤ) × ℚ,
      Kι (ConsSet.pt k) false (L.evClass (L.pieceChart Y hY I) p.1 p.2) *
        KL (ConsSet.pt k) false (-p.2) = _
  simp_rw [hterm]
  rw [finsum_eq_sum_of_support_subset _ hsub2, ← Finset.sum_mul,
    ← finsum_eq_sum_of_support_subset _ hsub]
  change L.evZ (L.constOneChart n) * _ = _
  rw [L.evZ_constOneChart n, one_mul]

/-! ### Proposition 4.6 (4) -/

section WithCharZero

variable [CharZero (VF M)]

/-- **Proposition 4.6 (4).** `μ_K(𝐨_0^{-n} [red⁻¹(Y)]) = [Y]`. -/
theorem proposition_4_6_4_aux {n : ℕ} (Y : Set (Fin n → Res M))
    (hY : ResDef (L.S.base : Set M) Y)
    (h0 : Bounded.GammaNamed (L.S.base : Set M) (L.ratValue 0))
    (hu : IsUnit (Bounded.toKRC L.hc (ModelValueGroup M) (L.S.base : Set M)
      (Bounded.oD L.hc (ModelValueGroup M) h0))) :
    letI := L.residueAlgebra
    L.muKRC (((hu.unit⁻¹ : (L.KRCK)ˣ) : L.KRCK) ^ n *
        Bounded.toKRC L.hc (ModelValueGroup M) (L.S.base : Set M)
          (Bounded.cls L.hc (L.redObject_aux Y hY))) =
      Kι (ConsSet.pt k) false
        (resClass L.hc L.S.model00 L.S.base L.setup_residueField Y hY) := by
  let _ := L.residueAlgebra
  -- Step 1: `L.muKRC (↑hu.unit⁻¹) = KL (1 / 2)`.
  have ho := (L.proposition_4_6_1_aux h0).1
  have hinv_mul : L.muK (Bounded.oD L.hc (ModelValueGroup M) h0) * L.muKRC (↑hu.unit⁻¹) = 1 := by
    rw [← L.muKRC_toKRC_v, ← map_mul]
    have h1 : Bounded.toKRC L.hc (ModelValueGroup M) (L.S.base : Set M)
        (Bounded.oD L.hc (ModelValueGroup M) h0) * ↑hu.unit⁻¹ = 1 :=
      (congrArg (· * (↑hu.unit⁻¹ : L.KRCK)) hu.unit_spec.symm).trans hu.unit.val_inv
    rw [h1, map_one]
  have hinv : L.muKRC (↑hu.unit⁻¹) = KL (ConsSet.pt k) false (1 / 2) := by
    have hcancel : KL (ConsSet.pt k) false (1 / 2) * KL (ConsSet.pt k) false (-1 / 2) = 1 := by
      rw [← KR.L_add]
      norm_num [KL_zero_v]
    calc L.muKRC (↑hu.unit⁻¹)
        = (KL (ConsSet.pt k) false (1 / 2) * KL (ConsSet.pt k) false (-1 / 2)) *
            L.muKRC (↑hu.unit⁻¹) := by rw [hcancel, one_mul]
      _ = KL (ConsSet.pt k) false (1 / 2) *
            (L.muK (Bounded.oD L.hc (ModelValueGroup M) h0) * L.muKRC (↑hu.unit⁻¹)) := by
            rw [ho, mul_assoc]
      _ = KL (ConsSet.pt k) false (1 / 2) := by rw [hinv_mul, mul_one]
  -- Step 2: `L.muK [redObject_aux Y hY] = KL (-n / 2) * Kι [Y]`.
  have hU_def : ResDef (L.S.base : Set M)
      (⋃ I ∈ (Finset.univ : Finset (Finset (Fin n))), zeroPiece Y I) :=
    (iUnion_zeroPiece Y).symm ▸ hY
  have hobj_eq : L.redObject_aux Y hY =
      L.redObject_aux (⋃ I ∈ (Finset.univ : Finset (Finset (Fin n))), zeroPiece Y I) hU_def :=
    Bounded.obj_ext rfl (fun p => by
      show p.1 ∈ redPreimage Y ↔ p.1 ∈ redPreimage (⋃ I ∈ (Finset.univ : Finset (Finset (Fin n))), zeroPiece Y I)
      rw [iUnion_zeroPiece])
      (fun _ _ _ => rfl)
  have hred : L.muK (Bounded.cls L.hc (L.redObject_aux Y hY)) =
      KL (ConsSet.pt k) false (-(n : ℚ) / 2) *
        Kι (ConsSet.pt k) false
          (resClass L.hc L.S.model00 L.S.base L.setup_residueField Y hY) := by
    rw [hobj_eq, L.cls_redObject_biUnion_pairwiseDisjoint Finset.univ (zeroPiece Y)
      (L.zeroPiece_resDef hY) (zeroPiece_pairwiseDisjoint Y) hU_def, map_sum]
    have hpiece : ∀ I : Finset (Fin n),
        L.muK (Bounded.cls L.hc (L.redObject_aux (zeroPiece Y I) (L.zeroPiece_resDef hY I))) =
          KL (ConsSet.pt k) false (-(n : ℚ) / 2) *
            Kι (ConsSet.pt k) false
              (resClass L.hc L.S.model00 L.S.base L.setup_residueField (zeroPiece Y I)
                (L.zeroPiece_resDef hY I)) := fun I => by
      rw [L.muK_cls_of_iso_liftOf (L.pieceChart Y hY I) (L.redObject_zeroPiece_iso_pieceChart Y hY I),
        L.evZ_pieceChart Y hY I]
    simp_rw [hpiece, ← Finset.mul_sum, ← map_sum]
    rw [← resClass_biUnion_pairwiseDisjoint L.hc L.S.model00 L.S.base L.setup_residueField
      Finset.univ (zeroPiece Y) (L.zeroPiece_resDef hY) (zeroPiece_pairwiseDisjoint Y) hU_def,
      resClass_congr_v L.hc L.S.model00 L.S.base L.setup_residueField (iUnion_zeroPiece Y) hU_def hY]
  -- Step 3: combine `KL (n / 2) * (KL (-n / 2) * Kι [Y]) = Kι [Y]`.
  rw [map_mul, map_pow, L.muKRC_toKRC_v, hinv, KL_pow_half, hred, ← mul_assoc, ← KR.L_add]
  have hzero : (n : ℚ) / 2 + -(n : ℚ) / 2 = 0 := by ring
  rw [hzero]
  change KL (ConsSet.pt k) false 0 * _ = _
  rw [KL_zero_v, one_mul]

end WithCharZero

end LaurentSetting

end SpecializingHK.PaperIII.Section4
