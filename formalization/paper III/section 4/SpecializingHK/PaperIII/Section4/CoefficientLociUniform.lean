import SpecializingHK.PaperIII.Section4.CoefficientLoci

/-!
# Uniform form values over Laurent extensions

The paragraph before Proposition 4.9 bounds the values of a form on points over all the
fields `E_F = F((t))` using the exponent of its presentation over `K`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section4
open DiamondIntegral.Section2 DiamondIntegral.Section3 DiamondIntegral.Section6
open SpecializingHK.PaperI.Section2

namespace SpecializingHK.PaperIII.Section4

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)

private def coefficientVolumeForm {n m : ℕ}
    {A : DefSet (rawMixedSpace (M := M) n m) (L.S.base : Set M)}
    (ω : Map A (DefSet.univ (rawGammaPresentation (M := M)) (L.S.base : Set M))) :
    GammaGroundVolumeForm L.hc L.S.toGammaGroundContext.base (GammaGroundDefSet.ofReal A) := by
  let Q := rawMixedSpace (M := M) n m
  let W := volumeGammaSpace L.hc
  let f : Map A (DefSet.univ W (L.S.base : Set M)) := by
    refine ⟨fun p => ⟨gammaMapValue ω p, Set.mem_univ _⟩, ?_⟩
    have hdecode (z : W.domain) : W.decode z = GammaParameters.codeValue (z.val (0 : Fin 1)) := by
      change Values.gammaOf ⟨z.val (0 : Fin 1), z.property.1⟩ z.property.2 =
        GammaParameters.codeValue (z.val (0 : Fin 1))
      have hz : GammaParameters.NonzeroRV (z.val (0 : Fin 1)) := z.property
      simp only [GammaParameters.codeValue, dite_eq_left hz]
      rfl
    have hgraph :
        Q.relation W (fun x y => ∃ p : A, p.val = x ∧ gammaMapValue ω p = y) =
          Q.relation (rawGammaPresentation (M := M)) ω.graph := by
      ext z
      unfold Space.relation
      constructor
      · rintro ⟨hx, hy, p, hp, he⟩
        exact ⟨hx, hy, p, hp, he.trans (hdecode ⟨z ∘ Sum.inr, hy⟩)⟩
      · rintro ⟨hx, hy, p, hp, he⟩
        exact ⟨hx, hy, p, hp, he.trans (hdecode ⟨z ∘ Sum.inr, hy⟩).symm⟩
    change (L.S.base : Set M).Definable LRV
      (Q.relation W (fun x y => ∃ p : A, p.val = x ∧ gammaMapValue ω p = y))
    rw [hgraph]
    exact ω.graph_definable
  exact (GammaGroundMap.ofReal (hc := L.hc) (ground := L.S.toGammaGroundContext.base) f).toUniv

/-- Paragraph before Proposition 4.9, the presentation of the form. The form `ω` on the
mixed carrier `A` uses `rawGammaPresentation` for its value group. The same function in
the ground presentation of the value group has the type of presentations supplied by
`nonempty_presentation`. -/
abbrev CoefficientFormPresentation {n m : ℕ}
    {A : DefSet (rawMixedSpace (M := M) n m) (L.S.base : Set M)}
    (ω : Map A (DefSet.univ (rawGammaPresentation (M := M)) (L.S.base : Set M))) :=
  Presentation L.hc L.S (GammaGroundDefSet.ofReal A) (coefficientVolumeForm L ω)

/-- Paragraph before Proposition 4.9, the denominator of the form.
Given (i) a presentation `P` of `ω` over `K`, (ii) a Laurent setting `L'` over a
characteristic-zero field containing the base of `L`, and (iii) a point `p` of `A` whose
VF and RV coordinates belong to the base of `L'`, the `P.exponent`-th power of the form
value belongs to the value group of that base. Powers encode integer multiplication in
the paper's additive value group. -/
theorem coefficientFormPowers_in_valueGroup_uniform {n m : ℕ}
    {A : DefSet (rawMixedSpace (M := M) n m) (L.S.base : Set M)}
    {ω : Map A (DefSet.univ (rawGammaPresentation (M := M)) (L.S.base : Set M))}
    (P : CoefficientFormPresentation L ω)
    {F : Type} [Field F] [CharZero F] (L' : LaurentSetting F M) (hLL' : L.S.base ≤ L'.S.base)
    (p : A) (hp : ∀ i, mixedValues p.val i ∈ L'.S.base) :
    gammaMapValue ω p ^ P.exponent ∈ valueGroup (L'.S.base : Set M) := by
  have hspec : gammaMapValue ω p ^ P.exponent =
      rvFiniteValue ⟨(P.map p).val 0, P.ne_infinity p⟩ := P.spec p
  rw [hspec]
  refine ⟨⟨(P.map p).val 0, P.ne_infinity p⟩, ?_, rfl⟩
  let Q := rawMixedSpace (M := M) n m
  let W := rawRVSpace (M := M) 1
  let f := realMap L.S P.map
  let u : Q.domain := ⟨mixedValues p.val, mixedValues_mem_domain p.val⟩
  have hgraph : (L'.S.base : Set M).Definable LRV (Q.relation W f.graph) :=
    Set.Definable.mono f.graph_definable hLL'
  have hsingle : (L'.S.base : Set M).Definable LRV {rvValues (f p).val} := by
    apply SpecialTransformations.Section6.singleton_of_unique_relation hgraph u.val hp
    intro y
    simp only [Space.relation, Set.mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_comp_inr]
    constructor
    · rintro ⟨_, hy, h⟩
      change f.graph (Q.decode u) (W.decode ⟨y, hy⟩) at h
      rw [show Q.decode u = p.val from decode_mixedValues p.val] at h
      exact (SpecialTransformations.Section4.rvValues_decode ⟨y, hy⟩).symm.trans
        (congrArg rvValues ((f.graph_apply p _).mp h).symm)
    · intro hy
      rw [hy]
      let v : W.domain := ⟨rvValues (f p).val, Set.mem_range_self _⟩
      have hv : W.decode v = (f p).val :=
        rvValues_injective (SpecialTransformations.Section4.rvValues_decode v)
      exact ⟨u.property, v.property, p, (decode_mixedValues p.val).symm, hv.symm⟩
  exact L'.S.isBase.dclClosed ((mem_definableClosure_iff_raw L.hc (L'.S.base : Set M) _).mpr
    (SpecialTransformations.Section6.singleton_tuple_coordinates hsingle 0))

private theorem extension_vt_eq {F : Type} [Field F] [CharZero F] [Algebra k F]
    (E : L.Ext F) : E.LF.vt = L.vt := by
  have ht := E.t_eq
  unfold LaurentSetting.vt
  generalize E.LF.t_ne_zero = hF
  generalize L.t_ne_zero = hk
  congr

/-- Paragraph before Proposition 4.9, the finite set of form values.
Given (i) an object `A` of `μVF^⋄[n]` over `K`, and (ii) a presentation `P` of its form
on the full mixed carrier, the interval bound `β` and the positive denominator
`d = P.exponent` are fixed over `K`. For every embedded Laurent extension `E_F` of `K`
(`L.Ext F`), the value at every point over its base is `L.ratValue r`, where

`r ∈ d⁻¹ ℤ ∩ [−β, β]`.

The named two-sided bound is supplied by `coefficientNamedFormBounds`, which uses
Forey–Yin, Corollary 6.23. -/
theorem coefficientFormValues_uniform {n : ℕ} (A : DiamondCategory.VFObject (L.S.base : Set M) n)
    (P : CoefficientFormPresentation L A.form) :
    0 < P.exponent ∧ ∃ β : ℚ, 0 ≤ β ∧
      let R := Set.range (fun j : ℤ => (j : ℚ) / (P.exponent : ℚ)) ∩ Set.Icc (-β) β
      R.Finite ∧
        ∀ (F : Type) [Field F] [CharZero F] [Algebra k F] (E : L.Ext F)
          (p : A.carrier), (∀ i, mixedValues p.val i ∈ E.LF.S.base) →
            ∃ r ∈ R, gammaMapValue A.form p = L.ratValue r := by
  obtain ⟨δ, hδ, hbounds⟩ := L.coefficientNamedFormBounds A
  have hcode :
      (L.S.base : Set M).Definable LRV
        (GammaStable.codeSet ({fun _ => δ} : Set (Fin 1 → Γ M))) := by
    have hsingleton : ({z : Fin 1 → Γ M | z 0 ∈ ({δ} : Set (Γ M))} : Set (Fin 1 → Γ M)) =
        {fun _ => δ} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun hz => funext (fun i => Fin.eq_zero i ▸ hz), fun hz => congrFun hz 0⟩
    rw [← hsingleton, LaurentSetting.codeSet_unary_eq]
    exact hδ
  obtain ⟨b, hb⟩ := (L.mem_range_ratValueAux_iff δ).mpr
    (mem_divisibleHull_of_definable L.hc L.S L.S.base δ hcode)
  change L.ratValue b = δ at hb
  refine ⟨P.exponent_pos, |b|, abs_nonneg b, ?_, ?_⟩
  · refine ((Set.finite_Icc ⌈(-|b|) * (P.exponent : ℚ)⌉ ⌊|b| * (P.exponent : ℚ)⌋).image
      (fun j : ℤ => (j : ℚ) / (P.exponent : ℚ))).subset ?_
    rintro r ⟨⟨j, rfl⟩, hlo, hhi⟩
    have hd : (0 : ℚ) < (P.exponent : ℚ) := Nat.cast_pos.mpr P.exponent_pos
    exact ⟨j, ⟨Int.ceil_le.mpr ((le_div_iff₀ hd).mp hlo),
      Int.le_floor.mpr ((div_le_iff₀ hd).mp hhi)⟩, rfl⟩
  · intro F _ _ _ E p hp
    have hpow := coefficientFormPowers_in_valueGroup_uniform L P E.LF E.base_le p hp
    rw [E.LF.setup_valueGroup, extension_vt_eq L E] at hpow
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hpow
    let r : ℚ := (j : ℚ) / (P.exponent : ℚ)
    have hr : gammaMapValue A.form p = L.ratValue r :=
      L.ratValueAux_of_pow_eq _ j _ P.exponent_pos hj.symm
    have hlo : L.ratValue (-b) ≤ L.ratValue r := by
      rw [L.ratValue_neg, hb, ← hr]
      exact (hbounds p).1
    have hhi : L.ratValue r ≤ L.ratValue b := by
      rw [hb, ← hr]
      exact (hbounds p).2
    exact ⟨r, ⟨⟨j, rfl⟩, (neg_le_neg (le_abs_self b)).trans
      (L.ratValue_strictMono.le_iff_le.mp hlo),
      (L.ratValue_strictMono.le_iff_le.mp hhi).trans (le_abs_self b)⟩, hr⟩

end SpecializingHK.PaperIII.Section4
