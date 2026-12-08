import SpecializingHK.PaperI.Section3.Basic
import HilbertMathlib.Foundation.Definability.DefinableCategory
import Section6.HenselianAlgebraicClosure
import Section3.GammaPresentation

/-!
# Paper I, §3: henselian substructures (Definition 3.1, Fact 3.2, Lemma 3.3 (1))

A substructure `𝕄` of `𝕌` is *henselian* if it is VF-generated, `VF(𝕄)` is a field, and the valued
field `(VF(𝕄), 𝒪(𝕄))` is henselian and nontrivially valued.

## Encoding

* `VF(N)` is a field iff it is closed under inverses (`IsVFField`); it is then the subfield
  `vfSubfield N` (special-transformations' `vfFieldOfInverseClosed`).
* `𝒪(N) = 𝒪 ∩ VF(N)` is the valuation subring of `VF(N)` for the restriction of a Mathlib
  valuation on `VF` compatible with the language (`VFValued.predV x y ↔ v x ≤ v y`). The definition
  uses the canonical compatible valuation `Values.presentationValuation` of special-transformations;
  `isHenselian_iff` shows that any compatible valuation gives the same notion.
* "Henselian" is Mathlib's `HenselianLocalRing` for the valuation ring; "nontrivially valued" is the
  existence of a nonzero `x ∈ VF(N)` with `v x ≠ 1`.
* Fact 3.2 (Yin, *Special transformations*, Lemma 6.2, formalized there as
  `SpecialTransformations.Section6.Paper.lemma_6_2`): `𝕄` is definably closed, hence a base, and
  functionally closed. "𝕄-definable" is definability over the parameter set `𝕄` (special-
  transformations' `DefSet`/`Map`), or, for the measured categories over the base `𝕄`,
  diamond-integral's ground definability over `⟨𝕄, Γ(𝕄)⟩` (the same sets, `Section2.gammaGroundDefinable_iff_real`).
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section4 (rawMixedSpace rawRVSpace mixedValues mixedValues_mem_domain
  mixedValues_decode decode_mixedValues rvValues rvValues_injective)
open DiamondIntegral.Section3

namespace SpecializingHK.PaperI.Section3

open Section2
open DiamondIntegral.Section2 (VF RVInfinity Mixed)

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-! ## Definition 3.1 -/

/-- `VF(N)` is a field. (It is a subring, since `N` is closed under the field operations of the
language; the condition is closure under inverses.) -/
def IsVFField (N : LRV.Substructure M) : Prop :=
  ∀ x : VFType (M := M), x.val ∈ N → (x⁻¹).val ∈ N

/-- The field `VF(N)`. -/
noncomputable def vfSubfield (N : LRV.Substructure M) (h : IsVFField N) :
    Subfield (VFType (M := M)) :=
  vfFieldOfInverseClosed N h

theorem mem_vfSubfield {N : LRV.Substructure M} (h : IsVFField N) (x : VFType (M := M)) :
    x ∈ vfSubfield N h ↔ x.val ∈ N :=
  Iff.rfl

/-- The canonical Mathlib valuation on `VF` compatible with the language
(`Values.presentation_compatible`). -/
noncomputable abbrev ambientValuation :
    Valuation (VFType (M := M)) (Values.presentationType (M := M)) :=
  Values.presentationValuation

/-- `𝒪(N) = 𝒪 ∩ VF(N)`, the valuation ring of the valued field `(VF(N), 𝒪(N))`. -/
noncomputable def valuationRing (N : LRV.Substructure M) (h : IsVFField N) :
    ValuationSubring (vfSubfield N h) :=
  ((ambientValuation (M := M)).comap (vfSubfield N h).subtype).valuationSubring

/-- **Definition 3.1.** A substructure `N` is henselian if it is VF-generated
(`RV_∞(N) = rv(VF(N))`), `VF(N)` is a field, and the valued field `(VF(N), 𝒪(N))` is henselian and
nontrivially valued. -/
structure IsHenselian (N : LRV.Substructure M) : Prop where
  vfGenerated : IsVFGenerated (N : Set M)
  isField : IsVFField N
  henselian : HenselianLocalRing (valuationRing N isField)
  nontrivial : ∃ x : VFType (M := M), x.val ∈ N ∧ x ≠ 0 ∧ ambientValuation x ≠ 1

/-- `𝒪(N)` does not depend on the compatible valuation: it is `{x ∈ VF(N) | val x ≥ 0}`, read in
the language as `predV x 1`. -/
theorem mem_valuationRing_iff {N : LRV.Substructure M} (h : IsVFField N) (x : vfSubfield N h) :
    x ∈ valuationRing N h ↔ VFValued.predV x.val 1 := by
  change ambientValuation x.val ≤ 1 ↔ VFValued.predV x.val 1
  rw [← (ambientValuation (M := M)).map_one]
  exact (Values.presentation_compatible x.val 1).symm

/-- Definition 3.1 does not depend on the choice of the compatible valuation. -/
theorem isHenselian_iff {Γ₀ : Type} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation (VFType (M := M)) Γ₀) (hv : ∀ x y, VFValued.predV x y ↔ v x ≤ v y)
    (N : LRV.Substructure M) :
    IsHenselian N ↔ IsVFGenerated (N : Set M) ∧ ∃ h : IsVFField N,
      HenselianLocalRing (v.comap (vfSubfield N h).subtype).valuationSubring ∧
        ∃ x : VFType (M := M), x.val ∈ N ∧ x ≠ 0 ∧ v x ≠ 1 := by
  have hring (h : IsVFField N) :
      valuationRing N h = (v.comap (vfSubfield N h).subtype).valuationSubring := by
    ext x
    rw [mem_valuationRing_iff, Valuation.mem_valuationSubring_iff]
    change VFValued.predV x.val 1 ↔ v x.val ≤ 1
    rw [← v.map_one]
    exact hv x.val 1
  have hone (x : VFType (M := M)) : ambientValuation x = 1 ↔ v x = 1 := by
    calc
      ambientValuation x = 1 ↔ VFValued.predV x 1 ∧ VFValued.predV 1 x := by
        rw [Values.presentation_compatible, Values.presentation_compatible, map_one]
        exact le_antisymm_iff
      _ ↔ v x = 1 := by
        rw [hv, hv, map_one]
        exact le_antisymm_iff.symm
  constructor
  · intro hN
    obtain ⟨x, hx, hx₀, hx₁⟩ := hN.nontrivial
    exact ⟨hN.vfGenerated, hN.isField, hring hN.isField ▸ hN.henselian,
      x, hx, hx₀, fun hvx => hx₁ ((hone x).mpr hvx)⟩
  · rintro ⟨hgen, hfield, hhens, x, hx, hx₀, hx₁⟩
    exact ⟨hgen, hfield, (hring hfield).symm ▸ hhens, x, hx, hx₀,
      fun hvx => hx₁ ((hone x).mp hvx)⟩

/-! ## Fact 3.2 -/

variable (hc : CanonicalStructure.IsCanonical (M := M)) (h00 : M ⊨ Axioms.ACVF00)

include hc h00 in
private theorem IsHenselian.rawDclClosed {N : LRV.Substructure M} (hN : IsHenselian N) :
    SpecialTransformations.Section6.DclClosed (L := LRV) (N : Set M) := by
  let K := vfSubfield N hN.isField
  have hnt : ∃ a : K, a ≠ 0 ∧ ambientValuation a.val < 1 := by
    obtain ⟨x, hx, hx₀, hx₁⟩ := hN.nontrivial
    let a : K := ⟨x, (mem_vfSubfield hN.isField x).mpr hx⟩
    have ha₀ : a ≠ 0 := fun h => hx₀ (congrArg Subtype.val h)
    rcases lt_or_gt_of_ne hx₁ with hlt | hgt
    · exact ⟨a, ha₀, hlt⟩
    · refine ⟨a⁻¹, inv_ne_zero ha₀, ?_⟩
      change ambientValuation x⁻¹ < 1
      calc
        ambientValuation x⁻¹ = (ambientValuation x)⁻¹ := ambientValuation.map_inv x
        _ < 1 := inv_lt_one_of_one_lt₀ hgt
  have hRV (t : M) (ht : t ∈ N) (htRV : iRV t) : ∃ a : K, iRv a.val.val = t := by
    obtain ⟨x, hx, hxVF, he⟩ := hN.vfGenerated t ht htRV
    exact ⟨⟨⟨x, hxVF⟩, hx⟩, he⟩
  have hclosed := SpecialTransformations.Section6.Paper.lemma_6_2 h00 N K
    (mem_vfSubfield hN.isField) ambientValuation Values.presentation_compatible
    hnt hN.henselian hRV
  unfold SpecialTransformations.Section6.NormalizedFunctionallyClosed at hclosed
  rw [SpecialTransformations.Section8.normalize_eq_of_isCanonical hc] at hclosed
  exact (SpecialTransformations.Section6.functionallyClosed_iff_dclClosed (N : Set M)).mp hclosed

include hc h00 in
/-- **Fact 3.2** (Yin, *Special transformations*, Lemma 6.2): a henselian substructure is
definably closed. -/
theorem IsHenselian.definableClosure_subset {N : LRV.Substructure M} (hN : IsHenselian N) :
    definableClosure (N : Set M) ⊆ N := by
  intro x hx
  exact hN.rawDclClosed hc h00 x ((mem_definableClosure_iff_raw hc (N : Set M) x).mp hx)

/-- The value group of a henselian substructure is nontrivial. -/
theorem IsHenselian.valueGroup_nontrivial {N : LRV.Substructure M} (hN : IsHenselian N) :
    ∃ γ ∈ valueGroup (N : Set M), γ ≠ 1 := by
  obtain ⟨x, hx, hx₀, hx₁⟩ := hN.nontrivial
  let t : DiamondIntegral.Section2.RV M := ⟨CanonicalRV.encodedRv x, fun h =>
    hx₀ ((CanonicalRV.encodedRv_zero_iff x).mp (congrArg Subtype.val h))⟩
  have ht : t.val.val ∈ N := N.fun_mem Fn.rvMap ![x.val] (by
    intro i
    fin_cases i
    exact hx)
  refine ⟨DiamondIntegral.Section2.rvFiniteValue t, ⟨t, ht, rfl⟩, ?_⟩
  intro h
  have hvalue := congrArg Subtype.val h
  rw [DiamondIntegral.Section2.rvFiniteValue_val, Values.gamma_val_one] at hvalue
  have he := congrArg (Values.paperValueEquiv (M := M)) hvalue
  rw [Values.paperValue_one] at he
  change Values.valueEquiv ambientValuation Values.presentation_compatible
    (Values.vrv (CanonicalRV.encodedRv x)) = 1 at he
  rw [Values.valueEquiv_apply_vf] at he
  exact hx₁ ((Valuation.restrict_eq_one_iff (v := ambientValuation)).mp he)

include hc h00 in
/-- **Fact 3.2**: a henselian substructure is a base. -/
theorem IsHenselian.isBase {N : LRV.Substructure M} (hN : IsHenselian N) : IsBase N :=
  ⟨hN.vfGenerated, hN.definableClosure_subset hc h00, hN.valueGroup_nontrivial⟩

/-- **Fact 3.2**: a small henselian substructure `N` of the ambient model is the base of a
`PaperBase` (with base exactly `N`). -/
noncomputable def PaperBase.ofHenselian (κ : Cardinal) (uncountable : Cardinal.aleph0 < κ)
    (saturated : Saturated M κ) (homogeneous : StronglyHomogeneous M κ)
    (N : LRV.Substructure M) (small : Cardinal.mk N < κ) (hN : IsHenselian N) : PaperBase M where
  model00 := h00
  κ := κ
  uncountable := uncountable
  saturated := saturated
  homogeneous := homogeneous
  base := N
  small := small
  isBase := hN.isBase hc h00

@[simp] theorem PaperBase.ofHenselian_base (κ : Cardinal) (uncountable : Cardinal.aleph0 < κ)
    (saturated : Saturated M κ) (homogeneous : StronglyHomogeneous M κ)
    (N : LRV.Substructure M) (small : Cardinal.mk N < κ) (hN : IsHenselian N) :
    (PaperBase.ofHenselian hc h00 κ uncountable saturated homogeneous N small hN).base = N :=
  rfl

private theorem map_code_mem {S : Set M} {P Q : Space LRV M}
    {A : DefSet P S} {B : DefSet Q S}
    (hS : SpecialTransformations.Section6.DclClosed (L := LRV) S)
    (f : Map A B) (a : A) (u : P.domain) (hu : P.decode u = a.val)
    (ha : ∀ i, u.val i ∈ S) (encode : Q.Carrier → Q.Index → M)
    (hencode : ∀ v : Q.domain, encode (Q.decode v) = v.val) :
    ∀ j, encode (f a).val j ∈ S := by
  have hsingle : S.Definable LRV {encode (f a).val} := by
    apply SpecialTransformations.Section6.singleton_of_unique_relation f.graph_definable u.val ha
    intro y
    simp only [Space.relation, Set.mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_comp_inr]
    constructor
    · rintro ⟨_, hy, hg⟩
      have hgraph : f.graph a.val (Q.decode ⟨y, hy⟩) := by
        rw [← hu]
        exact hg
      calc
        y = encode (Q.decode ⟨y, hy⟩) := (hencode ⟨y, hy⟩).symm
        _ = encode (f a).val := congrArg encode ((f.graph_apply _ _).mp hgraph).symm
    · intro hy
      obtain ⟨v, hv⟩ := Q.onto (f a).val
      have hvy : v.val = y := (hencode v).symm.trans ((congrArg encode hv).trans hy.symm)
      rw [← hvy]
      exact ⟨u.property, v.property, by rw [hu, hv]; exact ⟨a, rfl, rfl⟩⟩
  exact fun j => hS _ (SpecialTransformations.Section6.singleton_tuple_coordinates hsingle j)

include hc h00 in
/-- **Fact 3.2**, functional closure: an `N`-definable function `f : A → B` between `N`-definable
sets `A ⊆ VF^n × RV_∞^r`, `B ⊆ VF^{n'} × RV_∞^{r'}` maps `A(N)` into `B(N)`. -/
theorem IsHenselian.map_mem_trace {N : LRV.Substructure M} (hN : IsHenselian N) {n r n' r' : ℕ}
    {A : DefSet (rawMixedSpace (M := M) n r) (N : Set M)}
    {B : DefSet (rawMixedSpace (M := M) n' r') (N : Set M)}
    (f : Map A B) (a : A) (ha : a.val ∈ trace A.carrier (N : Set M)) :
    (f a).val ∈ trace B.carrier (N : Set M) := by
  let u : (rawMixedSpace (M := M) n r).domain := ⟨mixedValues a.val, mixedValues_mem_domain a.val⟩
  have hcoords := map_code_mem (hN.rawDclClosed hc h00) f a u (decode_mixedValues a.val)
    (fun i => match i with
      | .inl j => ha.2.1 j
      | .inr j => ha.2.2 j)
    mixedValues mixedValues_decode
  exact ⟨(f a).property, fun i => hcoords (.inl i), fun j => hcoords (.inr j)⟩

include hc h00 in
/-- **Fact 3.2**, functional closure, for sets of RV tuples. -/
theorem IsHenselian.rvMap_mem_rvTrace {N : LRV.Substructure M} (hN : IsHenselian N) {r r' : ℕ}
    {A : DefSet (rawRVSpace (M := M) r) (N : Set M)}
    {B : DefSet (rawRVSpace (M := M) r') (N : Set M)}
    (f : Map A B) (a : A) (ha : a.val ∈ rvTrace A.carrier (N : Set M)) :
    (f a).val ∈ rvTrace B.carrier (N : Set M) := by
  let u : (rawRVSpace (M := M) r).domain := ⟨rvValues a.val, Set.mem_range_self a.val⟩
  have hu : (rawRVSpace r).decode u = a.val :=
    rvValues_injective (Classical.choose_spec u.property)
  exact ⟨(f a).property, map_code_mem (hN.rawDclClosed hc h00) f a u hu ha.2
    rvValues (fun v => Classical.choose_spec v.property)⟩

/-! ### Functional closure over the base, in the measured categories -/

section Ground

variable (S : PaperBase M)

include hc in
/-- **Fact 3.2** for ground-definable maps over the base `S` (diamond-integral's definability over
`⟨S, Γ(S)⟩`, which is definability over `S`), when `S` is henselian. -/
theorem groundMap_mem_trace (hS : IsHenselian S.base) {n r n' r' : ℕ}
    {A : GammaGroundDefSet hc S.toGammaGroundContext.base (rawMixedSpace (M := M) n r)}
    {B : GammaGroundDefSet hc S.toGammaGroundContext.base (rawMixedSpace (M := M) n' r')}
    (f : GammaGroundMap A B) (a : A) (ha : a.val ∈ trace A.carrier (S.base : Set M)) :
    (f a).val ∈ trace B.carrier (S.base : Set M) := by
  exact hS.map_mem_trace hc S.model00 (Section2.realMap S f) a ha

include hc in
/-- **Fact 3.2** for ground-definable maps between sets of RV tuples over a henselian base `S`. -/
theorem groundRVMap_mem_rvTrace (hS : IsHenselian S.base) {r r' : ℕ}
    {A : GammaGroundDefSet hc S.toGammaGroundContext.base (rawRVSpace (M := M) r)}
    {B : GammaGroundDefSet hc S.toGammaGroundContext.base (rawRVSpace (M := M) r')}
    (f : GammaGroundMap A B) (a : A) (ha : a.val ∈ rvTrace A.carrier (S.base : Set M)) :
    (f a).val ∈ rvTrace B.carrier (S.base : Set M) := by
  exact hS.rvMap_mem_rvTrace hc S.model00 (Section2.realMap S f) a ha

end Ground

/-! ## Lemma 3.3 (1) -/

include hc h00 in
/-- **Lemma 3.3 (1).** An `N`-definable bijection `F : X → Y` restricts to a bijection
`X(N) → Y(N)`. -/
theorem IsHenselian.bijection_trace {N : LRV.Substructure M} (hN : IsHenselian N)
    {n r n' r' : ℕ}
    {X : DefSet (rawMixedSpace (M := M) n r) (N : Set M)}
    {Y : DefSet (rawMixedSpace (M := M) n' r') (N : Set M)}
    (F : Map X Y) (hF : Function.Bijective F) :
    ∃ e : {x : X // x.val ∈ trace X.carrier (N : Set M)} ≃
        {y : Y // y.val ∈ trace Y.carrier (N : Set M)},
      ∀ x, (e x).val = F x.val := by
  refine ⟨{
    toFun := fun x => ⟨F x.val, hN.map_mem_trace hc h00 F x.val x.property⟩
    invFun := fun y => ⟨F.inverse hF y.val,
      hN.map_mem_trace hc h00 (F.inverse hF) y.val y.property⟩
    left_inv := fun x => Subtype.ext (F.inverse_apply hF x.val)
    right_inv := fun y => Subtype.ext (F.apply_inverse hF y.val)
  }, fun _ => rfl⟩

end SpecializingHK.PaperI.Section3
