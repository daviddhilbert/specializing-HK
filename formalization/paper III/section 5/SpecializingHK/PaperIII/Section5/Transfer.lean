import SpecializingHK.PaperIII.Section5.SameRV

/-!
# Paper III, Section 5: transfer between henselian substructures with the same `RV` part (Step 4)

Step 4 of the proof of Proposition 5.1: by Proposition II.3.2, applied to the substructure generated
by `ϖ`, every `L_RV(ϖ)`-sentence is equivalent modulo `HEN₀` to a sentence in the sort `RV`. Here the
two models of `HEN₀` are henselian substructures `A`, `B` of one canonical model `V` of `ACVF(0,0)`,
both containing `ϖ`, with the same elements of sort `RV`; then they satisfy the same
`L_RV(ϖ)`-sentences. The elimination of `VF`-quantifiers is special-transformations'
`HenselianRelationalSorting.eliminate` (the elimination behind Fact II.3.1 and Proposition II.3.2,
used as in the proof of Theorem II.3.6 (1), with `ϖ` a free variable of sort `VF`), and the
comparison of the eliminated formulas is `realize_iff_of_rv_eq`.
-/

set_option autoImplicit false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3
open SpecialTransformations.Section6
open SpecializingHK.PaperI
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4

namespace SpecializingHK.PaperIII.Section5

/-- A henselian substructure of a canonical model of `ACVF(0,0)` is a model of `canonicalHen00`
(the `L_RV`-part of `HEN₀`). -/
theorem isHenselian_models_canonicalHen00 {V : Type} [LRV.Structure V] [V ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := V)) (h00 : V ⊨ Axioms.ACVF00)
    (A : LRV.Substructure V) (hA : SpecializingHK.PaperI.Section3.IsHenselian A) :
    A ⊨ HenselianTheory.canonicalHen00 := by
  have : V ⊨ HenselianTheory.valuedField := Section4.valuedField_of_acvf
  let K := Section3.vfSubfield A hA.isField
  let v := Section3.ambientValuation (M := V)
  let vK := v.comap K.subtype
  have : CharZero (VFType (M := V)) := charZero_of_inj_zero fun n hn => by
    by_contra hne
    exact Barycentre.natCast_ne_zero h00 n hne hn
  have : CharZero K := inferInstance
  have : CharZero (ConcreteRV.Residue vK) := by
    apply (CharZero.charZero_iff_forall_prime_ne_zero _).mpr
    intro p hp hz
    have hpw : vK (p : K) = 1 := by
      change v (K.subtype (p : K)) = 1
      rw [map_natCast]
      exact Barycentre.natCast_value_one v Values.presentation_compatible h00 p hp.ne_zero
    let z : vK.valuationSubring := p
    have hz' : IsLocalRing.residue vK.valuationSubring z = 0 := by
      simpa only [z, map_natCast] using hz
    have hsmall := (Valuation.mem_maximalIdeal_iff K vK).mp
      ((IsLocalRing.residue_eq_zero_iff z).mp hz')
    change vK (vK.valuationSubring.subtype z) < 1 at hsmall
    rw [show vK.valuationSubring.subtype z = (p : K) from
      map_natCast vK.valuationSubring.subtype p, hpw] at hsmall
    exact lt_irrefl _ hsmall
  have : HenselianLocalRing vK.valuationSubring := hA.henselian
  have hnt : ∃ a : K, a ≠ 0 ∧ vK a < 1 := by
    obtain ⟨x, hx, hx0, hx1⟩ := hA.nontrivial
    let a : K := ⟨x, (Section3.mem_vfSubfield hA.isField x).mpr hx⟩
    have ha0 : a ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
    rcases lt_or_gt_of_ne hx1 with hlt | hgt
    · exact ⟨a, ha0, hlt⟩
    · refine ⟨a⁻¹, inv_ne_zero ha0, ?_⟩
      rw [map_inv₀ vK a]
      exact inv_lt_one_of_one_lt₀ hgt
  let sK : LRV.Structure (ConcreteValued.Carrier vK) := ConcreteValued.nativeStructure vK
  have hModelK : @Theory.Model LRV (ConcreteValued.Carrier vK) sK
      HenselianTheory.canonicalHen00 := by
    let _ := sK
    exact ConcreteValued.model_canonicalHen00 vK hnt
  let Φ := Section4.nativeVFMap (Embedding.refl LRV V)
  let w := v.comap Φ
  have hw (x y : NativeField.VF V) : NativeValuation.predV x y ↔ w x ≤ w y :=
    Values.presentation_compatible (Φ x) (Φ y)
  let ι : K →+* NativeField.VF V := (Section4.nativeVFEquiv V).symm.toRingHom.comp K.subtype
  let : Algebra K (NativeField.VF V) := ι.toAlgebra
  have hΦι (x : K) : Φ (ι x) = x.val := by
    apply Subtype.ext
    exact Section4.nativeVFEquiv_symm_val x.val
  have : vK.HasExtension w :=
    ⟨fun x y => by
      change vK x ≤ vK y ↔ v (Φ (ι x)) ≤ v (Φ (ι y))
      rw [hΦι, hΦι]
      rfl⟩
  let sw : LRV.Structure (ConcreteValued.Carrier w) := ConcreteValued.nativeStructure w
  let extEmb : @Language.Embedding LRV (ConcreteValued.Carrier vK) (ConcreteValued.Carrier w)
      sK sw := ConcreteValued.extension vK w
  let pres : @Language.Equiv LRV (ConcreteValued.Carrier w) V sw _ := by
    let _ := sw
    exact NativePresentation.presentation w hw (Section4.native_of_canonical hc)
  let g : @Language.Embedding LRV (ConcreteValued.Carrier vK) V sK _ := by
    let _ := sK
    let _ := sw
    exact pres.toEmbedding.comp extEmb
  have hg_vf (x : K) : g (Sum.inl x) = x.val.val := by
    change NativePresentation.pack w hw (Sum.inl (ι x)) = x.val.val
    exact Section4.nativeVFEquiv_symm_val x.val
  have hg_rv (x : K) : g (Sum.inr (RVCalc.rv vK x)) = iRv x.val.val := by
    let _ := sK
    have hm := g.map_fun Fn.rvMap (![Sum.inl x] : Fin 1 → ConcreteValued.Carrier vK)
    have harg : g ∘ (![Sum.inl x] : Fin 1 → ConcreteValued.Carrier vK) = ![x.val.val] := by
      funext i
      fin_cases i
      exact hg_vf x
    have hfun : @Structure.funMap LRV (ConcreteValued.Carrier vK) sK 1 Fn.rvMap ![Sum.inl x] =
        Sum.inr (RVCalc.rv vK x) := by
      classical
      change (if ∀ i : Fin 1, ConcreteValued.hasSort vK (Fn.argSort Fn.rvMap i) (![Sum.inl x] i)
        then ConcreteValued.functionValue vK Fn.rvMap ![Sum.inl x]
        else ConcreteValued.zeroOf vK (Fn.resSort Fn.rvMap)) = _
      have hs : ∀ i : Fin 1, ConcreteValued.hasSort vK (Fn.argSort Fn.rvMap i) (![Sum.inl x] i) := by
        intro i; fin_cases i; trivial
      split_ifs
      rfl
    rw [hfun, harg] at hm
    exact hm
  have hg_mem (z : ConcreteValued.Carrier vK) : g z ∈ A := by
    cases z with
    | inl x =>
      rw [hg_vf]
      exact x.property
    | inr q =>
      obtain ⟨x, rfl⟩ := ConcreteValued.rv_surjective vK q
      rw [hg_rv]
      exact A.fun_mem Fn.rvMap ![x.val.val] (fun i => by fin_cases i; exact x.property)
  have hg_surj : ∀ y : A, ∃ z : ConcreteValued.Carrier vK, g z = y.val := by
    intro y
    rcases TypedModelMap.sort_cover y.val with hy | hy
    · let x : K := ⟨⟨y.val, hy⟩, y.property⟩
      exact ⟨Sum.inl x, hg_vf x⟩
    · obtain ⟨a, ha_mem, ha_vf, ha_rv⟩ := hA.vfGenerated y.val y.property hy
      let x : K := ⟨⟨a, ha_vf⟩, ha_mem⟩
      exact ⟨Sum.inr (RVCalc.rv vK x), (hg_rv x).trans ha_rv⟩
  let _ := sK
  let toA : ConcreteValued.Carrier vK → A := fun z => ⟨g z, hg_mem z⟩
  have hbij : Function.Bijective toA := by
    refine ⟨fun z₁ z₂ h => g.injective (congrArg Subtype.val h), fun y => ?_⟩
    obtain ⟨z, hz⟩ := hg_surj y
    exact ⟨z, Subtype.ext hz⟩
  let eA : ConcreteValued.Carrier vK ≃[LRV] A :=
    { toEquiv := _root_.Equiv.ofBijective toA hbij
      map_fun' := fun {_} f z => Subtype.ext (g.map_fun f z)
      map_rel' := fun {_} r z => (A.subtype.map_rel r (toA ∘ z)).symm.trans (g.map_rel r z) }
  exact (eA.toElementaryEmbedding.theory_model_iff HenselianTheory.canonicalHen00).mp hModelK

private theorem models_expanded_empty {K : Type} [LRV.Structure K]
    (h : K ⊨ HenselianTheory.canonicalHen00) :
    @Theory.Model _ K (emptyExpandedStructure K) (HenselianTheory.expanded EmptyLang) := by
  let _ : EmptyLang.Structure K := Language.emptyStructure
  change K ⊨ (LHom.sumInl : LRV →ᴸ RVTermSupport.Expanded EmptyLang).onTheory
      HenselianTheory.canonicalHen00 ∪
    HenselianTheory.extraSortAxioms EmptyLang
  refine Theory.Model.union
    ((LHom.onTheory_model (LHom.sumInl : LRV →ᴸ RVTermSupport.Expanded EmptyLang)
      HenselianTheory.canonicalHen00).mpr h) ⟨?_⟩
  rintro σ ((⟨_, f, _⟩ | ⟨_, f, _⟩) | ⟨_, r, _⟩)
  · exact Empty.elim f
  · exact Empty.elim f
  · exact Empty.elim r

private theorem tagEval_vf_subtype {V : Type} [LRV.Structure V] (A : LRV.Substructure V)
    (a : A) :
    @ExpandedLogic.tagEval EmptyLang A (emptyExpandedStructure A) .vf a ↔ iVF (a : V) := by
  have htuple : (fun i => ((![a] : Fin 1 → A) i : V)) = ![(a : V)] := by
    funext i
    fin_cases i
    rfl
  change Structure.RelMap (L := LRV) Rel.memVF (fun i => ((![a] : Fin 1 → A) i : V)) ↔
    Structure.RelMap (L := LRV) Rel.memVF ![(a : V)]
  rw [htuple]

/-- **Transfer.** Two henselian substructures `A`, `B` of a canonical model `V` of `ACVF(0,0)` that
contain an element `ϖ` of sort `VF` and have the same elements of sort `RV` satisfy the same
`L_RV(ϖ)`-sentences. -/
theorem models_iff_of_rv_eq {V : Type} [LRV.Structure V] [V ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := V)) (h00 : V ⊨ Axioms.ACVF00)
    (A B : LRV.Substructure V) (hA : SpecializingHK.PaperI.Section3.IsHenselian A)
    (hB : SpecializingHK.PaperI.Section3.IsHenselian B)
    (hAB : ∀ x : V, iRV x → (x ∈ A ↔ x ∈ B))
    (ϖ : V) (hϖ : iVF ϖ) (hϖA : ϖ ∈ A) (hϖB : ϖ ∈ B) (σ : LRVpt.Sentence) :
    Models (⟨ϖ, hϖA⟩ : A) σ ↔ Models (⟨ϖ, hϖB⟩ : B) σ := by
  let φ₀ : (RVTermSupport.Expanded EmptyLang).Formula (Unit ⊕ Empty) :=
    (LHom.sumInl : LRV →ᴸ RVTermSupport.Expanded EmptyLang).onFormula
      (BoundedFormula.constantsVarsEquiv σ)
  let s : Unit ⊕ Empty → SortTag := fun _ => SortTag.vf
  have hEnv := UniformNormalizedElimination.nativeEnvelopes EmptyLang
  obtain ⟨φ₁, hVFQF₁, _, hEquiv₁⟩ :=
    HenselianRelationalSorting.eliminate
      EnvelopeUniformity.earlierPreparation hEnv
      (HenselianElimination.rvLiteralNormalForm_of_nativeEnvelopes hEnv)
      s (n := 0) Fin.elim0 φ₀
  have hstep : ∀ (C : LRV.Substructure V) (hC : SpecializingHK.PaperI.Section3.IsHenselian C)
      (hϖC : ϖ ∈ C),
      Models (⟨ϖ, hϖC⟩ : C) σ ↔
        @BoundedFormula.Realize _ C (emptyExpandedStructure C) _ _ φ₁
          (Sum.elim (fun _ : Unit => (⟨ϖ, hϖC⟩ : C)) default) default := by
    intro C hC hϖC
    have hCcan : C ⊨ HenselianTheory.canonicalHen00 :=
      isHenselian_models_canonicalHen00 hc h00 C hC
    have hCexp : @Theory.Model _ C (emptyExpandedStructure C)
        (HenselianTheory.expanded EmptyLang) :=
      models_expanded_empty hCcan
    let _ : EmptyLang.Structure C := Language.emptyStructure
    let vC : Unit ⊕ Empty → C := Sum.elim (fun _ : Unit => (⟨ϖ, hϖC⟩ : C)) default
    have hvC_sort : ∀ z : Unit ⊕ Empty,
        @ExpandedLogic.tagEval EmptyLang C (emptyExpandedStructure C) (s z) (vC z) := by
      rintro (⟨⟩ | e)
      · exact (tagEval_vf_subtype C ⟨ϖ, hϖC⟩).mpr hϖ
      · exact e.elim
    have h1 : Models (⟨ϖ, hϖC⟩ : C) σ ↔
        (BoundedFormula.constantsVarsEquiv σ).Realize (M := C) vC default :=
      (BoundedFormula.realize_constantsVarsEquiv
        (M := Pointed C ⟨ϖ, hϖC⟩) (φ := σ)).symm
    have h2 : φ₀.Realize (M := C) vC ↔
        Formula.Realize (M := C) (BoundedFormula.constantsVarsEquiv σ) vC :=
      (LHom.sumInl : LRV →ᴸ RVTermSupport.Expanded EmptyLang).realize_onFormula _
    have h3 : φ₀.Realize (M := C) vC ↔
        Formula.Realize (M := C) φ₁ vC :=
      hEquiv₁ C hCexp vC default hvC_sort (fun i => i.elim0)
    exact h1.trans (h2.symm.trans h3)
  rw [hstep A hA hϖA, hstep B hB hϖB]
  exact realize_iff_of_rv_eq A B hAB φ₁ hVFQF₁
    (Sum.elim (fun _ : Unit => (⟨ϖ, hϖA⟩ : A)) default)
    (Sum.elim (fun _ : Unit => (⟨ϖ, hϖB⟩ : B)) default)
    (fun z => by cases z with | inl _ => rfl | inr e => exact e.elim)
    default default (fun i => i.elim0)

end SpecializingHK.PaperIII.Section5
