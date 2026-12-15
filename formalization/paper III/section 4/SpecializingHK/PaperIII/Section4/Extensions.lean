import SpecializingHK.PaperIII.Section4.CoefficientLoci
import SpecializingHK.PaperIII.Section4.ExtensionsAux1
import SpecializingHK.PaperIII.Section4.ExtensionsAux2
import SpecializingHK.PaperIII.Section4.ExtensionsAux3
import SpecializingHK.PaperIII.Section4.ExtensionsAux4
import FubiniTheorems.Decomposition.VFFieldSmallPresentation
import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.RingTheory.Localization.Cardinality

/-!
# Paper III, Section 4: the fields `E_F = F((t))` exist in `M`

The paper writes `E_F = F((t))`, "embedded in `𝕌` over `K`", for every field `F ⊇ k`, and its
statements over `F` are statements over the base `E_F`. Such embeddings exist when `F` is not too
large: the algebraic closure of `F^a((t))` with its valuation is a model of `ACVF(0,0)` containing
`K' = k^a((t))`, so, by quantifier elimination in `ACVF` and the saturation of `M`, it embeds into `M`
over `K'`; the images of `F((t))` and `F^a((t))` are henselian substructures, and the image of
`F((t))` is a base.

* `LaurentSetting.exists_ext`: for `|F| ≤ |k|` (for instance `F = κ(p)` for a scheme point `p` of an
  affine space over `k`), an embedding of `E_F` over `K` exists.
* `ResField.charZero`, `ResField.card_le`: the residue fields of the points of `𝔸^m_k` have
  characteristic zero and cardinality at most `|k|`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section6
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section3
open SpecializingHK.PaperI.Section4 (model_acvf_of_model00)

namespace SpecializingHK.PaperIII.Section4

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] [CharZero (DiamondIntegral.Section2.VF M)]
variable {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)

/-- The residue fields of the scheme points of `𝔸^m_k` have characteristic zero. -/
instance ResField.charZero (m : ℕ) (p : Aff k m) : CharZero (ResField m p) := by
  exact Algebra.charZero_of_charZero k _

open AlgebraicGeometry Cardinal in
/-- The residue fields of the scheme points of `𝔸^m_k` have cardinality at most `max |k| ℵ₀`, that
is, at most `|k|` (`k` is infinite). -/
theorem ResField.card_le (m : ℕ) (p : Aff k m) :
    Cardinal.mk (ResField m p) ≤ Cardinal.mk k := by
  let R := MvPolynomial (Fin m) k
  let e := (Scheme.Spec.residueFieldIso (CommRingCat.of R) p).commRingCatIsoToRingEquiv
  have hℵ₀ : ℵ₀ ≤ mk k := by
    rw [← mk_nat]
    exact mk_le_of_injective (Nat.cast_injective (R := k))
  have hFin : mk (Fin m) ≤ ℵ₀ := by
    rw [mk_fin]
    exact natCast_le_aleph0
  calc
    mk (ResField m p) = mk (R ⧸ p.asIdeal) :=
      (mk_congr e.toEquiv).trans (IsFractionRing.cardinalMk _ _)
    _ ≤ mk R := mk_le_of_surjective (Ideal.Quotient.mk_surjective (I := p.asIdeal))
    _ ≤ mk k ⊔ mk (Fin m) ⊔ ℵ₀ := MvPolynomial.cardinalMk_le_max
    _ ≤ mk k := sup_le (sup_le le_rfl (hFin.trans hℵ₀)) hℵ₀

namespace LaurentSetting

open CoefficientLoci (mapLaurentCoeffs mapLaurentCoeffs_single)
open DiamondIntegral.Section5 (vfFieldSubstructure vfFieldSubstructureBase vfFieldSubstructure_small)

private theorem mapLaurent_t {E F : Type} [Field E] [Field F] (f : E →+* F) :
    mapLaurentCoeffs f (laurentT E) = laurentT F := by
  rw [laurentT, mapLaurentCoeffs_single, map_one]

omit [CharZero (DiamondIntegral.Section2.VF M)] in
private theorem isHenselian_laurentImage {E : Type} [Field E]
    (hc : CanonicalStructure.IsCanonical (M := M)) (f : LaurentSeries E →+* VFType (M := M))
    (hf : ∀ a b, ambientValuation (f a) ≤ ambientValuation (f b) ↔
      laurentValuation E a ≤ laurentValuation E b) :
    IsHenselian (vfFieldSubstructure hc f.fieldRange) := by
  let B := vfFieldSubstructureBase hc f.fieldRange
  let := laurentValuation_henselian E
  refine isHenselian_of_valuedFieldImage (laurentValuation E) f _ (fun x => (B.mem_iff x).symm)
    ?_ hf ⟨laurentT E, HahnSeries.single_ne_zero one_ne_zero, (laurentValuation_lt_one E).ne⟩
  intro x hx hrv
  obtain ⟨a, ha⟩ := B.rv_lift x hx hrv
  exact ⟨a.val.val, (B.mem_iff _).mp a.property, a.val.property, ha⟩

omit [CharZero (DiamondIntegral.Section2.VF M)] in
private theorem laurentUniformizer_lt_one {E : Type} [Field E]
    (f : LaurentSeries E →+* VFType (M := M))
    (hf : ∀ a b, ambientValuation (f a) ≤ ambientValuation (f b) ↔
      laurentValuation E a ≤ laurentValuation E b) :
    ambientValuation (f (laurentT E)) < 1 := by
  have h := (hf 1 (laurentT E)).not
  rw [map_one, map_one, map_one, not_le, not_le] at h
  exact h.mpr (laurentValuation_lt_one E)

/-- **`E_F` exists.** For a field extension `F ⊇ k` with `|F| ≤ |k|`, there is an embedding of
`E_F = F((t))` (and of `F^a((t))`) into `M` over `K`, making `E_F` a base. -/
theorem exists_ext (F : Type) [Field F] [CharZero F] [Algebra k F]
    (hF : Cardinal.mk F ≤ Cardinal.mk k) : Nonempty (L.Ext F) := by
  let Ka := LaurentSeries (AlgebraicClosure k)
  let Fa := LaurentSeries (AlgebraicClosure F)
  let Ω := AlgebraicClosure Fa
  let φ : AlgebraicClosure k →ₐ[k] AlgebraicClosure F := IsAlgClosed.lift
  let j : Ka →+* Fa := mapLaurentCoeffs φ.toRingHom
  obtain ⟨Γ, hΓ, w, hw, hU00⟩ := exists_laurentClosureValuation (AlgebraicClosure F)
  let := hΓ
  let := hw
  let U := ConcreteValued.Carrier w
  let : LRV.Structure U := ConcreteValued.nativeStructure w
  let : U ⊨ Axioms.ACVF := model_acvf_of_model00 hU00
  let θ := ConcreteValued.fieldEquiv w
  let v := laurentValuation (AlgebraicClosure k)
  let := ConcreteValued.nativeStructure v
  have ht' : ambientValuation (L.ι' (laurentT (AlgebraicClosure k))) < 1 := by
    have ht := L.ext (laurentT k)
    change L.ι' (mapLaurentCoeffs (algebraMap k (AlgebraicClosure k)) (laurentT k)) =
      L.ι (laurentT k) at ht
    rw [mapLaurent_t] at ht
    rw [ht]
    exact L.ambientValuation_t_lt_one
  obtain ⟨i, hi⟩ := exists_concreteEmbedding L.hc v L.ι'
    ((laurentValuation_comparison_iff L.ι' ambientValuation ht').mpr L.val_ι')
  let jΩ := (algebraMap Fa Ω).comp j
  have hjVal (a b : Ka) : w (jΩ a) ≤ w (jΩ b) ↔ v a ≤ v b := by
    change w (algebraMap Fa Ω (j a)) ≤ w (algebraMap Fa Ω (j b)) ↔ _
    rw [Valuation.HasExtension.val_map_le_iff (laurentValuation (AlgebraicClosure F)) w]
    change laurentValuation (AlgebraicClosure F) (a.map φ.toRingHom) ≤
      laurentValuation (AlgebraicClosure F) (b.map φ.toRingHom) ↔ _
    rw [laurentValuation_map, laurentValuation_map]
  let : Algebra Ka Ω := jΩ.toAlgebra
  let : v.HasExtension w := ⟨fun a b => (hjVal a b).symm⟩
  let e₀ : ConcreteValued.Carrier v ↪[LRV] U := ConcreteValued.extension v w
  have hK : Cardinal.mk (LaurentSeries k) < L.S.κ :=
    (Cardinal.mk_le_of_injective
      (f := fun a : LaurentSeries k => (⟨(L.ι a).val, (L.base_vf _).mpr ⟨a, rfl⟩⟩ : L.S.base))
      (fun _ _ h => L.ι.injective (Subtype.ext (congrArg (fun a : L.S.base => a.val) h)))).trans_lt
        L.S.small
  let : Infinite Ω := Infinite.of_injective (fun c : F =>
    algebraMap Fa Ω (HahnSeries.single (0 : ℤ) (algebraMap F (AlgebraicClosure F) c)))
    ((algebraMap Fa Ω).injective.comp ((HahnSeries.single_injective _).comp
      (algebraMap F (AlgebraicClosure F)).injective))
  have hUcard : Cardinal.mk U < L.S.κ :=
    ((concreteValued_card_le w).trans (algebraicClosure_laurentSeries_card_le hF)).trans_lt hK
  have hUcan : U ⊨ CanonicalTheory.CanonicalACVF :=
    CanonicalTheory.model_CanonicalACVF_iff.mpr ⟨inferInstance, ConcreteValued.canonical w⟩
  have hMcan : M ⊨ CanonicalTheory.CanonicalACVF :=
    CanonicalTheory.model_CanonicalACVF_iff.mpr ⟨inferInstance, L.hc⟩
  obtain ⟨e, he⟩ := exists_embedding_of_small hUcan hMcan L.S.saturated hUcard
    e₀.toHom.range (i.comp e₀.equivRange.symm.toEmbedding)
  have hagree (a : Ka) : e (Sum.inl (jΩ a)) = (L.ι' a).val := by
    have h := he (e₀.equivRange (Sum.inl a))
    change e (Sum.inl (jΩ a)) = i (e₀.equivRange.symm (e₀.equivRange (Sum.inl a))) at h
    rw [FirstOrder.Language.Equiv.symm_apply_apply, hi] at h
    exact h
  let ι' := (embeddingVFMap e).comp (θ.toRingHom.comp (algebraMap Fa Ω))
  let ι := ι'.comp (mapLaurentCoeffs (algebraMap F (AlgebraicClosure F)))
  have hι' (a b : Fa) : ambientValuation (ι' a) ≤ ambientValuation (ι' b) ↔
      laurentValuation (AlgebraicClosure F) a ≤ laurentValuation (AlgebraicClosure F) b := by
    change ambientValuation (embeddingVFMap e (θ (algebraMap Fa Ω a))) ≤
      ambientValuation (embeddingVFMap e (θ (algebraMap Fa Ω b))) ↔ _
    rw [embedding_preserves_valuation, ← SpecialTransformations.Section3.Values.presentation_compatible]
    exact (ConcreteValued.fieldEquiv_valuation w _ _).trans (by
      rw [θ.symm_apply_apply, θ.symm_apply_apply]
      exact Valuation.HasExtension.val_map_le_iff _ w _ _)
  have hι (a b : LaurentSeries F) : ambientValuation (ι a) ≤ ambientValuation (ι b) ↔
      laurentValuation F a ≤ laurentValuation F b := by
    refine (hι' _ _).trans ?_
    change laurentValuation (AlgebraicClosure F) (a.map (algebraMap F (AlgebraicClosure F))) ≤
      laurentValuation (AlgebraicClosure F) (b.map (algebraMap F (AlgebraicClosure F))) ↔ _
    rw [laurentValuation_map, laurentValuation_map]
  have hcomp (a : LaurentSeries k) : ι (a.map (algebraMap k F)) = L.ι a := by
    have hseries : mapLaurentCoeffs (algebraMap F (AlgebraicClosure F))
        (a.map (algebraMap k F)) = j (a.map (algebraMap k (AlgebraicClosure k))) := by
      apply HahnSeries.ext
      funext n
      change algebraMap F (AlgebraicClosure F) (algebraMap k F (a.coeff n)) =
        φ (algebraMap k (AlgebraicClosure k) (a.coeff n))
      rw [φ.commutes, ← IsScalarTower.algebraMap_apply]
    rw [← L.ext a]
    apply Subtype.ext
    change (ι' (mapLaurentCoeffs (algebraMap F (AlgebraicClosure F))
      (a.map (algebraMap k F)))).val = _
    rw [hseries]
    change (embeddingVFMap e (θ (jΩ (a.map (algebraMap k (AlgebraicClosure k)))))).val = _
    rw [embeddingVFMap_val]
    exact hagree _
  let N := vfFieldSubstructure L.hc ι.fieldRange
  let N' := vfFieldSubstructure L.hc ι'.fieldRange
  have hN := isHenselian_laurentImage L.hc ι hι
  have hN' := isHenselian_laurentImage L.hc ι' hι'
  have hNvf (x : VFType (M := M)) : x.val ∈ N ↔ x ∈ Set.range ι :=
    ((vfFieldSubstructureBase L.hc ι.fieldRange).mem_iff x).symm
  have hN'vf (x : VFType (M := M)) : x.val ∈ N' ↔ x ∈ Set.range ι' :=
    ((vfFieldSubstructureBase L.hc ι'.fieldRange).mem_iff x).symm
  have hsmall : Cardinal.mk N < L.S.κ := by
    apply vfFieldSubstructure_small L.hc ι.fieldRange L.S.uncountable.le
    rw [← Cardinal.mk_congr ι.rangeRestrictFieldEquiv.toEquiv]
    exact (laurentSeries_card_le hF).trans_lt hK
  let S := PaperBase.ofHenselian L.hc L.S.model00 L.S.κ L.S.uncountable L.S.saturated
    L.S.homogeneous N hsmall hN
  have hVFle (x : VFType (M := M)) (hx : x.val ∈ L.S.base) : x.val ∈ N := by
    obtain ⟨a, rfl⟩ := (L.base_vf x).mp hx
    exact (hNvf _).mpr ⟨_, hcomp a⟩
  have hbase : L.S.base ≤ N := by
    intro x hx
    rcases TypedModelMap.sort_cover x with hvf | hrv
    · exact hVFle ⟨x, hvf⟩ hx
    · obtain ⟨a, ha, hvf, rfl⟩ := L.henselian.vfGenerated x hx hrv
      exact N.fun_mem Fn.rvMap ![a] (fun n => by
        rw [Fin.eq_zero n]
        exact hVFle ⟨a, hvf⟩ ha)
  exact ⟨⟨{
    hc := L.hc
    S := S
    henselian := hN
    ι := ι
    base_vf := hNvf
    val_ι := (laurentValuation_comparison_iff ι ambientValuation (laurentUniformizer_lt_one ι hι)).mp hι
    S' := N'
    henselian' := hN'
    ι' := ι'
    ext := fun _ => rfl
    base'_vf := hN'vf
    val_ι' := (laurentValuation_comparison_iff ι' ambientValuation
      (laurentUniformizer_lt_one ι' hι')).mp hι'
  }, hcomp, hbase⟩⟩

/-- An embedding of `E_{κ(p)}` over `K` for every scheme point `p` of `𝔸^m_k`. -/
theorem exists_ext_resField (m : ℕ) (p : Aff k m) : Nonempty (L.Ext (ResField m p)) :=
  L.exists_ext (ResField m p) (ResField.card_le m p)

end LaurentSetting

end SpecializingHK.PaperIII.Section4
