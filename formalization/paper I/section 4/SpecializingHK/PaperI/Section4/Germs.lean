import SpecializingHK.PaperI.Section4.VolEv
import SpecializingHK.PaperI.Section4.PointedBase
import Batteries.Tactic.OpenPrivate

/-!
# Paper I, Corollary 4.17: the specialization homomorphisms

The ambient model `𝕌 ⊨ ACVF ∪ {ϖ ∈ 𝔪 \ 0}` has base `S.base = 𝕊_ϖ = dcl(ϖ)`.
The hypothesis `hhens` supplies the henselianity of this base from §4.1
(`pointedBase_isHenselian`, given the henselization input). The maps `ev_L` and `vol_L`
induce semiring homomorphisms

  `ev : K₊ μRV[*] / μI_sp → [0, ∞]^𝔏 / 𝔉`
  `vol : K₊ μVF[*] → [0, ∞]^𝔏 / 𝔉`

with `vol = ev ∘ ∫₊^μ`. The target is `Filter.Germ largeP ℝ≥0∞`, the semiring of
functions `𝔏 → [0, ∞]` modulo agreement on a member of `𝔉`, with `0 · ∞ = 0`. An object over
`𝕊_ϖ` has a quantifier-free code without parameters (Convention 4.2,
`exists_rvCode_paramFree`, `exists_vfCode_paramFree`). Its class maps to the germ of
the corresponding local evaluation or volume of any such code.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section4
  (rawMixedSpace rawVFSpace rawRVSpace mixedValues rvValues mixedValues_mem_domain
    decode_mixedValues decode_rvValues)
open DiamondIntegral.Section3

namespace SpecializingHK.PaperI.Section4

open SpecializingHK.PaperI.Section2

/-- The empty tuple of parameters. -/
def noParams {K : Type} : Fin 0 ⊕ Fin 0 → K := Sum.elim Fin.elim0 Fin.elim0

open private point_subst_isQF from SpecializingHK.PaperI.Section4.PointedBase

private theorem pointedQE {M α : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (pt : M) (φ : LRVpt.Formula α) :
    ∃ ψ : LRVpt.Formula α, ψ.IsQF ∧ ∀ x, Holds pt ψ x ↔ Holds pt φ x := by
  let θ : LRV.Formula (Unit ⊕ α) := BoundedFormula.constantsVarsEquiv φ
  obtain ⟨χ, hχ, hqe⟩ := LocalAssembly.fullQE (Unit ⊕ α) 0 θ
  let f : (Unit ⊕ α) ⊕ Fin 0 → LRVpt.Term α :=
    Sum.elim (Sum.elim (fun _ => tPt) Term.var) Fin.elim0
  refine ⟨(incl.onFormula χ.toFormula).subst f, point_subst_isQF hχ f, fun x => ?_⟩
  change ((incl.onBoundedFormula χ.toFormula).subst f).Realize
    (M := Pointed M pt) x default ↔ φ.Realize (M := Pointed M pt) x
  rw [BoundedFormula.realize_subst, LHom.realize_onBoundedFormula]
  have he : (fun i => (f i).realize (M := Pointed M pt) x) =
      Sum.elim (Sum.elim (fun _ => pt) x) Fin.elim0 := by
    funext i
    rcases i with (i | i) | i
    · rfl
    · rfl
    · exact i.elim0
  rw [he]
  change χ.toFormula.Realize (M := M) (Sum.elim (Sum.elim (fun _ => pt) x) Fin.elim0) ↔ _
  rw [BoundedFormula.realize_toFormula, Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hm : M ⊨ CanonicalTheory.CanonicalACVF :=
    CanonicalTheory.model_CanonicalACVF_iff.mpr ⟨inferInstance, hc⟩
  exact (hqe M hm _ Fin.elim0).symm.trans
    (BoundedFormula.realize_constantsVarsEquiv (M := Pointed M pt) (φ := φ)
      (v := x) (xs := default))

private theorem singletonFormula {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) {pt a : M} (ha : a ∈ pointedBase hc pt) :
    ∃ φ : LRVpt.Formula (Fin 1), ∀ x : Fin 1 → M, Holds pt φ x ↔ x 0 = a := by
  have h := (SpecialTransformations.Section3.mem_definableClosure_iff_raw hc {pt} a).mp ha
  obtain ⟨ψ, hψ⟩ := Set.definable_iff_exists_formula_sum.mp h
  let f : ({pt} : Set M) ⊕ Fin 1 → LRVpt.Term (Fin 1) :=
    Sum.elim (fun _ => tPt) Term.var
  refine ⟨(incl.onFormula ψ).subst f, fun x => ?_⟩
  change ((incl.onBoundedFormula ψ).subst f).Realize (M := Pointed M pt) x default ↔ _
  rw [BoundedFormula.realize_subst, LHom.realize_onBoundedFormula]
  have he : (fun i => (f i).realize (M := Pointed M pt) x) = Sum.elim Subtype.val x := by
    funext i
    rcases i with i | i
    · exact (Set.mem_singleton_iff.mp i.property).symm
    · rfl
  rw [he]
  exact (Set.ext_iff.mp hψ x).symm

/-- A finite tuple in the pointed base has a single quantifier-free defining formula. -/
private theorem tupleFormula {M α : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] [Finite α]
    (hc : CanonicalStructure.IsCanonical (M := M)) {pt : M} (s : α → pointedBase hc pt) :
    ∃ θ : LRVpt.Formula α, θ.IsQF ∧ ∀ x, Holds pt θ x ↔ x = Subtype.val ∘ s := by
  classical
  choose φ hφ using fun i => singletonFormula hc (s i).property
  let ψ := Formula.iInf fun i : α => (φ i).relabel (fun _ => i)
  obtain ⟨θ, hθ, eq⟩ := pointedQE hc pt ψ
  refine ⟨θ, hθ, fun x => (eq x).trans ?_⟩
  change ψ.Realize (M := Pointed M pt) x ↔ _
  simp only [ψ, Formula.realize_iInf, Formula.realize_relabel]
  exact ⟨fun h => funext fun i => (hφ i _).mp (h i),
    fun h i => (hφ i _).mpr (congrFun h i)⟩

private theorem eliminateTuple {M α β : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] [Finite α]
    (hc : CanonicalStructure.IsCanonical (M := M)) {pt : M} (s : α → pointedBase hc pt)
    (φ : LRVpt.Formula (α ⊕ β)) :
    ∃ ψ : LRVpt.Formula β, ψ.IsQF ∧ ∀ x, Holds pt ψ x ↔
      Holds pt φ (Sum.elim (Subtype.val ∘ s) x) := by
  obtain ⟨θ, _, hθ⟩ := tupleFormula hc s
  let swap : α ⊕ β → β ⊕ α := Sum.elim Sum.inr Sum.inl
  let χ := Formula.iExs α (θ.relabel (Sum.inr : α → β ⊕ α) ⊓ φ.relabel swap)
  obtain ⟨ψ, hψ, eq⟩ := pointedQE hc pt χ
  refine ⟨ψ, hψ, fun x => (eq x).trans ?_⟩
  change χ.Realize (M := Pointed M pt) x ↔ _
  simp only [χ, Formula.realize_iExs, Formula.realize_inf, Formula.realize_relabel,
    Sum.elim_comp_inr]
  have he (y : α → M) : Sum.elim x y ∘ swap = Sum.elim y x := by
    funext i
    cases i <;> rfl
  simp only [he]
  change (∃ y : α → M, Holds pt θ y ∧ Holds pt φ (Sum.elim y x)) ↔ _
  simp only [hθ, exists_eq_left]

private theorem groundFormula {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (pt : M) (S : PaperBase M)
    (hS : S.base = pointedBase hc pt) {Q : Space LRV M}
    (D : GammaGroundDefSet hc S.toGammaGroundContext.base Q) :
    ∃ φ : LRVpt.Formula ((Fin 0 ⊕ Fin 0) ⊕ Q.Index), φ.IsQF ∧
      ∀ z : Q.domain, Q.decode z ∈ D.carrier ↔ Holds pt φ (Sum.elim noParams z.val) := by
  have hdef := (gammaGroundDefinable_iff_real S).mp D.definable
  obtain ⟨F, hF, hD⟩ := Set.definable_iff_finitely_definable.mp hdef
  obtain ⟨θ, hθ⟩ := Set.definable_iff_exists_formula_sum.mp hD
  let s : F → pointedBase hc pt := fun i => ⟨i.val, hS ▸ hF i.property⟩
  obtain ⟨ψ, hψ, hψsem⟩ := eliminateTuple hc s (incl.onFormula θ)
  refine ⟨ψ.relabel Sum.inr, isQF_relabel hψ _, fun z => ?_⟩
  rw [← Q.preimage_decode, hθ]
  change θ.Realize (M := M) (Sum.elim Subtype.val z.val) ↔
    (ψ.relabel Sum.inr).Realize (M := Pointed M pt) (Sum.elim noParams z.val)
  rw [Formula.realize_relabel, Sum.elim_comp_inr]
  exact ((hψsem z.val).trans (LHom.realize_onFormula (M := Pointed M pt) incl θ)).symm

open private graphFormula graphFormula_isQF graphFormula_holds
  from SpecializingHK.PaperI.Section4.Extraction

private theorem pointedGraph {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {hc : CanonicalStructure.IsCanonical (M := M)} {pt : M} {S : PaperBase M}
    {Q : Space LRV M} {k : ℕ}
    {D : GammaGroundDefSet hc S.toGammaGroundContext.base Q}
    {E : GammaGroundDefSet hc S.toGammaGroundContext.base (rawRVSpace k)}
    (f : GammaGroundMap D E) {α : Type} {φ : LRVpt.Formula (α ⊕ (Q.Index ⊕ Fin k))}
    (s : α → M)
    (hφ : ∀ z : (Q.prod (rawRVSpace k)).domain,
      (Q.prod (rawRVSpace k)).decode z ∈ f.graphSet.carrier ↔ Holds pt φ (Sum.elim s z.val))
    (w : D) (z : Q.domain) (hz : Q.decode z = w.val)
    (t : Fin k → M) (ht : ∀ i, iRV (t i)) :
    Holds pt (graphFormula φ) (Sum.elim (Sum.elim s z.val) t) ↔
      t = rvValues (f w).val := by
  let u : Fin k → CanonicalRV.RVSort M := fun i => ⟨t i, ht i⟩
  have h := hφ ⟨Sum.elim z.val (rvValues u), z.property, ⟨u, rfl⟩⟩
  change
    (Q.decode z, (rawRVSpace k).decode ⟨rvValues u, ⟨u, rfl⟩⟩) ∈ f.graphSet.carrier ↔
      Holds pt φ (Sum.elim s (Sum.elim z.val t)) at h
  rw [hz, decode_rvValues] at h
  rw [graphFormula_holds, ← h]
  change (∃ a : D, a.val = w.val ∧ (f a).val = u) ↔ t = rvValues (f w).val
  constructor
  · rintro ⟨a, ha, hv⟩
    rw [Subtype.ext ha] at hv
    exact congrArg rvValues hv.symm
  · intro ht'
    exact ⟨w, rfl, funext fun i => Subtype.ext (congrFun ht'.symm i)⟩

private theorem pointedPresentation {M α : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {pt : M} (P : PresCode α) (v : α → M) (γ : Γ M) (t : Fin 1 → CanonicalRV.RVSort M)
    (ht : t 0 ≠ DiamondIntegral.Section2.rvZero M)
    (hgraph : ∀ y : Fin 1 → M, (∀ j, iRV (y j)) →
      (Holds pt P.graph (Sum.elim v y) ↔ y = rvValues t))
    (hpow : γ ^ P.n = DiamondIntegral.Section2.rvFiniteValue ⟨t 0, ht⟩) :
    ∃ δ : Fin 1 → Γ M,
      (∀ j, ∃ u : DiamondIntegral.Section2.RV M,
        (∀ y : M, iRV y →
          (Holds pt P.graph (Sum.elim v (fun _ => y)) ↔ y = u.val.val)) ∧
        δ j ^ P.n = DiamondIntegral.Section2.rvFiniteValue u) ∧
      γ = ∏ j, δ j := by
  refine ⟨fun _ => γ, fun _ => ⟨⟨t 0, ht⟩, ?_, hpow⟩,
    (Fin.prod_univ_one (fun _ : Fin 1 => γ)).symm⟩
  intro y hy
  exact (hgraph (fun _ => y) (fun _ => hy)).trans
    ⟨fun he => congrFun he 0, fun he => funext fun j => Fin.eq_zero j ▸ he⟩

private def pointedRealization {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (DiamondIntegral.Section2.VF M)]
    {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (DiamondIntegral.Section2.VF M) G]
    (hv : ∀ x y : DiamondIntegral.Section2.VF M,
      VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    (pt : M) (hpt : ModelsTheory pt ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc pt)
    (hhens : Section3.IsHenselian S.base) : HenRealization where
  M := M
  hc := hc
  S := S
  hens := hhens
  ϖ := pt
  mem := hS.symm ▸ SpecialTransformations.Section3.subset_definableClosure {pt} (by simp)
  point := ((modelsTheory_ACVFpt_iff pt).mp hpt).2.2
  G := G
  hv := hv

section Germs

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (DiamondIntegral.Section2.VF M)]
  {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (DiamondIntegral.Section2.VF M) G]
  (hv : ∀ x y : DiamondIntegral.Section2.VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
  (hhens : Section3.IsHenselian S.base)

set_option linter.unusedSectionVars false in
include hU hS in
/-- Convention 4.2: every object of `μRV[k]` over `𝕊_ϖ` is defined by a quantifier-free code
without parameters. -/
theorem exists_rvCode_paramFree {k : ℕ}
    (U : GammaGroundMeasuredRVObject hc S.toGammaGroundContext.base k) :
    ∃ c : RVCode 0 0 k,
      c.IsQF ∧ c.RealizesIn hc S.toGammaGroundContext.base ϖ noParams U := by
  let D := U.underlying.domain
  let m := U.underlying.arity
  let V := GammaGroundDefSet.univ hc S.toGammaGroundContext.base (rawVFSpace (M := M) 0)
  let X := V.prod D
  let proj : GammaGroundMap X D := GammaGroundMap.ofGlobal X D
    (universalProductSnd (rawVFSpace 0) (rawRVSpace m)
      S.toGammaGroundContext.base.real) (fun x => x.property.2)
  have hproj : Function.Bijective proj := by
    constructor
    · intro x y h
      exact Subtype.ext (Prod.ext (funext fun i => i.elim0) (congrArg Subtype.val h))
    · intro w
      exact ⟨⟨(Fin.elim0, w.val), Set.mem_univ _, w.property⟩, rfl⟩
  let pad := proj.inverse hproj
  obtain ⟨P⟩ := nonempty_presentation hc S X (U.form.comp proj)
  let τ := P.map.comp pad
  have hτ (w : D) : (τ w).val 0 ≠ DiamondIntegral.Section2.rvZero M :=
    P.ne_infinity (pad w)
  have hpow (w : D) : gammaGroundFormValue U.form w ^ P.exponent =
      DiamondIntegral.Section2.rvFiniteValue ⟨(τ w).val 0, hτ w⟩ := by
    have h := P.spec (pad w)
    change gammaGroundFormValue U.form (proj (pad w)) ^ P.exponent = _ at h
    rwa [GammaGroundMap.apply_inverse] at h
  obtain ⟨φ, hφ, hD⟩ := groundFormula hc ϖ S hS D
  obtain ⟨ψ, hψ, hG⟩ := groundFormula hc ϖ S hS U.underlying.volume.graphSet
  obtain ⟨θ, hθ, hT⟩ := groundFormula hc ϖ S hS τ.graphSet
  let pres : PresCode ((Fin 0 ⊕ Fin 0) ⊕ Fin m) :=
    ⟨P.exponent, P.exponent_pos, graphFormula θ⟩
  let c : RVCode 0 0 k := ⟨m, φ, graphFormula ψ, ⟨1, fun _ => pres⟩⟩
  refine ⟨c, ⟨hφ, graphFormula_isQF hψ, fun _ => graphFormula_isQF hθ⟩,
    ⟨rfl, ?_, ?_, ?_⟩⟩
  · intro u
    have hu := hD ⟨rvValues u, ⟨u, rfl⟩⟩
    rwa [decode_rvValues] at hu
  · intro w t ht
    exact pointedGraph U.underlying.volume noParams hG
      w ⟨rvValues w.val, ⟨w.val, rfl⟩⟩ (decode_rvValues w.val) t ht
  · intro w
    exact pointedPresentation pres (Sum.elim noParams (rvValues w.val))
      (gammaGroundFormValue U.form w) (τ w).val (hτ w)
      (pointedGraph τ noParams hT w ⟨rvValues w.val, ⟨w.val, rfl⟩⟩
        (decode_rvValues w.val))
      (hpow w)

set_option linter.unusedSectionVars false in
include hU hS in
/-- Convention 4.2: every object of `μVF[k]` over `𝕊_ϖ` is defined by a quantifier-free code
without parameters. -/
theorem exists_vfCode_paramFree {k : ℕ}
    (A : GammaGroundMeasuredVFData hc S.toGammaGroundContext.base k) :
    ∃ c : VFCode 0 0 k,
      c.IsQF ∧ c.RealizesIn hc S.toGammaGroundContext.base ϖ noParams A := by
  obtain ⟨P⟩ := nonempty_presentation hc S A.domain A.form
  obtain ⟨φ, hφ, hD⟩ := groundFormula hc ϖ S hS A.domain
  obtain ⟨θ, hθ, hG⟩ := groundFormula hc ϖ S hS P.map.graphSet
  let pres : PresCode ((Fin 0 ⊕ Fin 0) ⊕ (Fin k ⊕ Fin A.arity)) :=
    ⟨P.exponent, P.exponent_pos, graphFormula θ⟩
  let c : VFCode 0 0 k := ⟨A.arity, φ, ⟨1, fun _ => pres⟩⟩
  refine ⟨c, ⟨hφ, fun _ => graphFormula_isQF hθ⟩, ⟨rfl, ?_, ?_⟩⟩
  · intro x t
    let z : (rawMixedSpace (M := M) k A.arity).Carrier := (x, t)
    have hz := hD ⟨mixedValues z, mixedValues_mem_domain z⟩
    rwa [decode_mixedValues] at hz
  · intro w
    exact pointedPresentation pres (Sum.elim noParams (mixedValues w.val))
      (gammaGroundFormValue A.form w) (P.map w).val (P.ne_infinity w)
      (pointedGraph P.map noParams hG w
        ⟨mixedValues w.val, mixedValues_mem_domain w.val⟩ (decode_mixedValues w.val))
      (P.spec w)

end Germs

/-! ## Specialization of weighted RV domains -/

open private WeightChart WeightChart.m WeightChart.dom WeightChart.IsQF WeightChart.points
  WeightChart.functional WeightChart.functional_down WeightChart.holds_functional
  WeightChart.product WeightChart.product_qf WeightChart.cut WeightChart.cut_qf
  modelView localView ChartModel ChartModel.dom ChartModel.arity
  ChartModel.witness ChartModel.points chartOf chartOf_qf code_model chartOf_eval chartValid
  chartEval localWeight chartEval_product chartEval_cut model_product model_cut
  holds_inf holds_relabel pairTarget
  linkFormula linkFormula_down linkFormula_local holds_link_model
  one_qf posR_qf one_realizes posR_realizes
  from SpecializingHK.PaperI.Section4.EvIsp

private abbrev Param := Fin 0 ⊕ Fin 0
private abbrev VolumeGerm := Filter.Germ largeP ℝ≥0∞

private theorem downward_relabel {α β : Type} {φ : LRVpt.Formula α} (hφ : Downward φ)
    (f : α → β) : Downward (φ.relabel f) := by
  intro M _ _ hc h00 N hN pt hpt a ha
  apply (holds_relabel _ _ _ _).mpr
  exact hφ M hc h00 N hN pt hpt (a ∘ f) ((holds_relabel pt φ f (Subtype.val ∘ a)).mp ha)

private theorem eventually_noParams (R : HenRealization) (hR : ModelsTheory R.ϖ ACVFpt)
    {φ : LRVpt.Formula Param} (hφ : Downward φ) (h : Holds R.ϖ φ noParams) :
    ∀ᶠ L : PointedLocalField in largeP, Holds L.pt φ noParams := by
  let σ : LRVpt.Sentence := φ.relabel noParams
  have hσ : Models R.ϖ σ := (holds_relabel _ _ _ _).mpr
    ((Subsingleton.elim noParams ((default : Empty → R.M) ∘ noParams)) ▸ h)
  obtain ⟨N, hN⟩ := eventually_of_downward (downward_relabel hφ noParams) hR hσ
  apply (eventually_largeP_iff _).mpr
  refine ⟨N, fun L hL => ?_⟩
  let a : Empty → Pointed L.K L.pt := default
  have hlocal : Holds L.pt σ a := hN L hL
  have hl := (holds_relabel L.pt φ noParams a).mp hlocal
  exact (Subsingleton.elim (a ∘ noParams : Param → L.K) noParams) ▸ hl

private def evalChart (C : WeightChart Param) : VolumeGerm :=
  ((fun L : PointedLocalField => chartEval C L noParams) : VolumeGerm)

private theorem eventually_chartValid (R : HenRealization) (hR : ModelsTheory R.ϖ ACVFpt)
    {C : WeightChart Param} (hC : WeightChart.IsQF C) {k : ℕ} {U : RVCode.Obj R k}
    (HC : ChartModel R C noParams U) :
    ∀ᶠ L : PointedLocalField in largeP, chartValid C L noParams := by
  have h : Holds R.ϖ (WeightChart.functional C) noParams :=
    (WeightChart.holds_functional C (modelView R) R.ϖ noParams).mpr
      fun x => ChartModel.witness HC (ChartModel.points HC x)
  exact (eventually_noParams R hR (WeightChart.functional_down hC) h).mono fun L hl =>
    (WeightChart.holds_functional C (localView L) L.pt noParams).mp hl

private theorem evalChart_iso (R : HenRealization) (hR : ModelsTheory R.ϖ ACVFpt)
    (hS : R.S.base = pointedBase R.hc R.ϖ)
    {C D : WeightChart Param} (hC : WeightChart.IsQF C) (hD : WeightChart.IsQF D)
    {k : ℕ} {U V : RVCode.Obj R k}
    (HC : ChartModel R C noParams U) (HD : ChartModel R D noParams V)
    (f : GammaGroundMeasuredRVHom U V) : evalChart C = evalChart D := by
  obtain ⟨φ, hφ, hφsem⟩ := groundFormula R.hc R.ϖ R.S hS f.bijection.map.graphSet
  let castVars := Sum.map (Sum.map (id : Param → Param) (Fin.cast (ChartModel.arity HC)))
    (Fin.cast (ChartModel.arity HD))
  let F := (graphFormula φ).relabel castVars
  let G := ((WeightChart.dom C).relabel Sum.inl ⊓ (WeightChart.dom D).relabel pairTarget) ⊓ F
  have hG : G.IsQF := ((isQF_relabel hC.1 _).inf (isQF_relabel hD.1 _)).inf
    (isQF_relabel (graphFormula_isQF hφ) castVars)
  have hsplit (x : Fin (WeightChart.m C) → CanonicalRV.RVSort R.M)
      (y : Fin (WeightChart.m D) → CanonicalRV.RVSort R.M) :
      Holds R.ϖ G (Sum.elim (Sum.elim noParams (Subtype.val ∘ x)) (Subtype.val ∘ y)) ↔
        (Holds R.ϖ (WeightChart.dom C) (Sum.elim noParams (Subtype.val ∘ x)) ∧
          Holds R.ϖ (WeightChart.dom D) (Sum.elim noParams (Subtype.val ∘ y))) ∧
        Holds R.ϖ F (Sum.elim (Sum.elim noParams (Subtype.val ∘ x)) (Subtype.val ∘ y)) := by
    have hr : Sum.elim (Sum.elim noParams (Subtype.val ∘ x)) (Subtype.val ∘ y) ∘ pairTarget =
        Sum.elim noParams (Subtype.val ∘ y) := by
      funext i
      cases i <;> rfl
    simp only [G, holds_inf, holds_relabel, Sum.elim_comp_inl, hr]
  have h : Holds R.ϖ (linkFormula C D G) noParams := by
    apply holds_link_model R C D noParams HC HD f G
    · intro x y
      rw [hsplit, and_iff_right ⟨x.property, y.property⟩, holds_relabel]
      have he : Sum.elim (Sum.elim noParams (Subtype.val ∘ x.val)) (Subtype.val ∘ y.val) ∘
          castVars = Sum.elim (Sum.elim noParams (rvValues (ChartModel.points HC x).val))
            (rvValues (ChartModel.points HD y).val) := by
        funext i
        rcases i with (i | i) | i <;> rfl
      rw [he, graphFormula_holds]
      let u := ChartModel.points HC x
      let v := ChartModel.points HD y
      have hs := hφsem ⟨Sum.elim (rvValues u.val) (rvValues v.val),
        ⟨u.val, rfl⟩, ⟨v.val, rfl⟩⟩
      change ((rawRVSpace _).decode ⟨rvValues u.val, ⟨u.val, rfl⟩⟩,
        (rawRVSpace _).decode ⟨rvValues v.val, ⟨v.val, rfl⟩⟩) ∈
          f.bijection.map.graphSet.carrier ↔ _ at hs
      rw [decode_rvValues, decode_rvValues] at hs
      refine hs.symm.trans ?_
      change (∃ a : U.underlying.domain, a.val = u.val ∧
        (f.bijection.map a).val = v.val) ↔ f.bijection.map u = v
      exact ⟨fun ⟨a, ha, hv⟩ => (Subtype.ext ha : a = u) ▸ Subtype.ext hv,
        fun hv => ⟨u, rfl, congrArg Subtype.val hv⟩⟩
    · intro x y hxy
      exact ((hsplit x y).mp hxy).1
  apply Filter.Germ.coe_eq.mpr
  exact (eventually_noParams R hR (linkFormula_down hC hD hG) h).mono fun L hl =>
    (linkFormula_local L noParams C D G hl).2.2

private theorem evalChart_code (R : HenRealization) (hR : ModelsTheory R.ϖ ACVFpt)
    {k : ℕ} {U : RVCode.Obj R k} {c : RVCode 0 0 k} (hc : c.IsQF)
    (hU : c.Realizes R noParams U) :
    evalChart (chartOf c) = ((fun L : PointedLocalField => c.evL L Fin.elim0 Fin.elim0) :
      VolumeGerm) := by
  apply Filter.Germ.coe_eq.mpr
  exact (eventually_chartValid R hR (chartOf_qf hc) (code_model hU)).mono fun L h => by
    have he : (noParams : Param → L.K) = L.assign Fin.elim0 Fin.elim0 := Subsingleton.elim _ _
    change chartEval (chartOf c) L noParams = c.evL L Fin.elim0 Fin.elim0
    rw [he]
    exact chartOf_eval c L Fin.elim0 Fin.elim0 (he ▸ h)

private theorem evalChart_mul (R : HenRealization) (hR : ModelsTheory R.ϖ ACVFpt)
    {C D : WeightChart Param} (hC : WeightChart.IsQF C) (hD : WeightChart.IsQF D) {k l : ℕ}
    {U : RVCode.Obj R k} {V : RVCode.Obj R l}
    (HC : ChartModel R C noParams U) (HD : ChartModel R D noParams V) :
    evalChart (WeightChart.product C D) = evalChart C * evalChart D := by
  change evalChart _ = ((fun L : PointedLocalField =>
    chartEval C L noParams * chartEval D L noParams) : VolumeGerm)
  apply Filter.Germ.coe_eq.mpr
  filter_upwards [eventually_chartValid R hR hC HC, eventually_chartValid R hR hD HD,
    eventually_chartValid R hR (WeightChart.product_qf hC hD) (model_product HC HD)]
    with L hc hd hp
  exact chartEval_product C D L noParams hc hd hp

section RVInvariant

open SpecialTransformations.Section4
open private WeightChart.mk ChartModel.mk chartWeightL_eq
  from SpecializingHK.PaperI.Section4.EvIsp

variable (R : HenRealization) (hR : ModelsTheory R.ϖ ACVFpt)
  (hS : R.S.base = pointedBase R.hc R.ϖ)

private abbrev ground := R.S.toGammaGroundContext.base

private def rvGerm {k : ℕ} (U : RVCode.Obj R k) : VolumeGerm :=
  evalChart (chartOf (exists_rvCode_paramFree R.hc R.ϖ hR R.S hS U).choose)

private theorem rvGerm_chart {k : ℕ} (U : RVCode.Obj R k) {C : WeightChart Param}
    (hC : WeightChart.IsQF C) (HC : ChartModel R C noParams U) :
    rvGerm R hR hS U = evalChart C := by
  let hc := (exists_rvCode_paramFree R.hc R.ϖ hR R.S hS U).choose_spec
  exact evalChart_iso R hR hS (chartOf_qf hc.1) hC (code_model hc.2) HC
    (CategoryTheory.CategoryStruct.id U)

private theorem rvGerm_code {k : ℕ} (U : RVCode.Obj R k) {c : RVCode 0 0 k}
    (hc : c.IsQF) (hU : c.Realizes R noParams U) :
    rvGerm R hR hS U = ((fun L : PointedLocalField => c.evL L Fin.elim0 Fin.elim0) :
      VolumeGerm) :=
  (rvGerm_chart R hR hS U (chartOf_qf hc) (code_model hU)).trans
    (evalChart_code R hR hc hU)

private theorem rvGerm_iso {k : ℕ} {U V : RVCode.Obj R k}
    (f : GammaGroundMeasuredRVHom U V) : rvGerm R hR hS U = rvGerm R hR hS V := by
  let hu := (exists_rvCode_paramFree R.hc R.ϖ hR R.S hS U).choose_spec
  let hv := (exists_rvCode_paramFree R.hc R.ϖ hR R.S hS V).choose_spec
  exact evalChart_iso R hR hS (chartOf_qf hu.1) (chartOf_qf hv.1)
    (code_model hu.2) (code_model hv.2) f

private abbrev constantChart (dom : LRVpt.Formula (Param ⊕ Fin 0)) : WeightChart Param :=
  WeightChart.mk 0 0 dom ⊤ Fin.elim0 (fun i => i.elim0)

private theorem rvGerm_empty (k : ℕ) :
    rvGerm R hR hS (GammaGroundMeasuredRVObject.empty R.hc (ground R) k) = 0 := by
  let C := constantChart ⊥
  have hc : WeightChart.IsQF C := ⟨BoundedFormula.isQF_bot, BoundedFormula.IsQF.top⟩
  have h : ChartModel R C noParams (GammaGroundMeasuredRVObject.empty R.hc (ground R) k) :=
    ChartModel.mk rfl (fun _ => ⟨False.elim, Formula.realize_bot.mp⟩)
      (fun w => False.elim w.property) (fun w => False.elim w.property)
  rw [rvGerm_chart R hR hS _ hc h]
  apply Filter.Germ.coe_eq.mpr
  exact Filter.Eventually.of_forall fun L => by
    change chartEval C L noParams = 0
    unfold chartEval
    let : IsEmpty (WeightChart.points C (localView L) L.pt noParams) :=
      ⟨fun x => Formula.realize_bot.mp x.property⟩
    exact tsum_empty

private theorem rvGerm_unit :
    rvGerm R hR hS (GammaGroundMeasuredRVObject.unit R.hc (ground R)) = 1 := by
  let C := constantChart ⊤
  have hc : WeightChart.IsQF C := ⟨BoundedFormula.IsQF.top, BoundedFormula.IsQF.top⟩
  have h : ChartModel R C noParams (GammaGroundMeasuredRVObject.unit R.hc (ground R)) := by
    refine ChartModel.mk rfl (fun _ => ⟨fun _ => Formula.realize_top.mpr trivial,
      fun _ => Set.mem_univ _⟩) (fun _ => ?_) (fun w _ _ N _ => ?_)
    · exact ⟨Fin.elim0, ⟨fun j => j.elim0, Formula.realize_top.mpr trivial⟩,
        fun _ _ => funext fun j => j.elim0⟩
    · simp only [C, constantChart, Fin.prod_univ_zero,
        GammaGroundMeasuredRVObject.unit_combinedWeight,
        SpecialTransformations.Section3.Values.gamma_val_one, one_pow]
  rw [rvGerm_chart R hR hS _ hc h]
  apply Filter.Germ.coe_eq.mpr
  exact Filter.Eventually.of_forall fun L => by
    change chartEval C L noParams = 1
    let x : WeightChart.points C (localView L) L.pt noParams :=
      ⟨Fin.elim0, Formula.realize_top.mpr trivial⟩
    unfold chartEval
    rw [tsum_eq_single x (fun y hy => (hy (Subtype.ext (funext fun i => i.elim0))).elim)]
    have hv : chartValid C L noParams := fun _ =>
      ⟨Fin.elim0, ⟨fun j => j.elim0, Formula.realize_top.mpr trivial⟩,
        fun _ _ => funext fun j => j.elim0⟩
    rw [chartWeightL_eq C L noParams hv _ Fin.elim0
      ⟨fun j => j.elim0, Formula.realize_top.mpr trivial⟩,
      show localWeight L C Fin.elim0 = 0 from Fin.sum_univ_zero _]
    change (Section2.q L.carrier : ℝ≥0∞) ^ (-((0 : ℚ) : ℝ)) = 1
    rw [Rat.cast_zero, neg_zero, ENNReal.rpow_zero]

private theorem rvGerm_product {k l : ℕ} (U : RVCode.Obj R k) (V : RVCode.Obj R l) :
    rvGerm R hR hS (U.product V) = rvGerm R hR hS U * rvGerm R hR hS V := by
  obtain ⟨c, hc, hu⟩ := exists_rvCode_paramFree R.hc R.ϖ hR R.S hS U
  obtain ⟨d, hd, hv⟩ := exists_rvCode_paramFree R.hc R.ϖ hR R.S hS V
  let HC := code_model (R := R) hu
  let HD := code_model (R := R) hv
  rw [rvGerm_chart R hR hS (U.product V)
      (WeightChart.product_qf (chartOf_qf hc) (chartOf_qf hd)) (model_product HC HD),
    rvGerm_chart R hR hS U (chartOf_qf hc) HC, rvGerm_chart R hR hS V (chartOf_qf hd) HD]
  exact evalChart_mul R hR (chartOf_qf hc) (chartOf_qf hd) HC HD

private theorem rvGerm_scissor {k : ℕ} (U : RVCode.Obj R k)
    (X : GammaGroundDefSet R.hc (ground R) (rawRVSpace U.underlying.arity))
    (hX : X.carrier ⊆ U.underlying.domain.carrier) :
    rvGerm R hR hS (U.restrict X hX) +
      rvGerm R hR hS (U.restrict (U.underlying.domain.sdiff X) (fun _ h => h.1)) =
        rvGerm R hR hS U := by
  obtain ⟨c, hc, hcu⟩ := exists_rvCode_paramFree R.hc R.ϖ hR R.S hS U
  let C := chartOf c
  let HC := code_model (R := R) hcu
  obtain ⟨ψ, hψ, hmem⟩ := groundFormula R.hc R.ϖ R.S hS X
  let g := Sum.map (id : Param → Param) (Fin.cast (ChartModel.arity HC))
  let φ := ψ.relabel g
  have hφ := isQF_relabel hψ g
  have h (x : Fin c.m → CanonicalRV.RVSort R.M) :
      (fun i => x (Fin.cast (ChartModel.arity HC) i)) ∈ X.carrier ↔
        Holds R.ϖ φ (Sum.elim noParams (Subtype.val ∘ x)) := by
    let y := fun i => x (Fin.cast (ChartModel.arity HC) i)
    have hy := hmem ⟨rvValues y, ⟨y, rfl⟩⟩
    rw [decode_rvValues] at hy
    exact hy.trans ((holds_relabel R.ϖ ψ g _).trans
      (congrArg (Holds R.ϖ ψ) (by funext j; cases j <;> rfl)).to_iff).symm
  have H₁ := model_cut HC X hX φ (fun x _ => h x)
  have H₂ := model_cut HC (U.underlying.domain.sdiff X) (fun _ hx => hx.1) (∼φ)
    (fun x hx => (and_iff_right ((ChartModel.dom HC x).mpr hx)).trans
      ((not_congr (h x)).trans Formula.realize_not.symm))
  rw [rvGerm_chart R hR hS _ (WeightChart.cut_qf (chartOf_qf hc) hφ) H₁,
    rvGerm_chart R hR hS _ (WeightChart.cut_qf (chartOf_qf hc) hφ.not) H₂,
    rvGerm_chart R hR hS _ (chartOf_qf hc) HC]
  apply Filter.Germ.coe_eq.mpr
  exact Filter.Eventually.of_forall fun L => (chartEval_cut C L noParams φ).symm

private def rvInvariant :
    PositiveGrothendieck.Invariant (gammaGroundMeasuredRVSemiringPresentation R.hc (ground R))
      (R := VolumeGerm) where
  toFun U := rvGerm R hR hS U.2
  iso := by
    rintro _ _ ⟨k, U, V, ⟨e⟩, rfl, rfl⟩
    exact rvGerm_iso R hR hS e.hom
  empty := rvGerm_empty R hR hS 0
  unit := rvGerm_unit R hR hS
  product := fun U V => rvGerm_product R hR hS U.2 V.2
  scissor := by
    rintro _ _ _ _ (⟨k, A, B, D, E, h, rfl, rfl, rfl, rfl⟩ | ⟨k, rfl, rfl, rfl, rfl⟩)
    · obtain ⟨U, X, hX, rfl, rfl, rfl, rfl⟩ := h
      change rvGerm R hR hS _ + rvGerm R hR hS _ = rvGerm R hR hS _ + rvGerm R hR hS _
      rw [rvGerm_empty, add_zero]
      exact rvGerm_scissor R hR hS _ X hX
    · change rvGerm R hR hS _ + rvGerm R hR hS _ = rvGerm R hR hS _ + rvGerm R hR hS _
      simp only [rvGerm_empty]

private def beforeQuotient : GammaGroundMeasuredRVPositiveSemiring R.hc (ground R) →+*
    VolumeGerm :=
  PositiveGrothendieck.lift _ (rvInvariant R hR hS)

private theorem beforeQuotient_apply {k : ℕ} (U : RVCode.Obj R k) :
    beforeQuotient R hR hS (gammaGroundMeasuredRVSemiringClass U) = rvGerm R hR hS U :=
  PositiveGrothendieck.lift_of _ (rvInvariant R hR hS) ⟨k, U⟩

private theorem respectsSpecial :
    gammaGroundMeasuredRVSpecialCongruence R.hc (ground R) ≤
      RingCon.ker (beforeQuotient R hR hS) := by
  apply RingCon.ringConGen_le.mpr
  rintro _ _ ⟨rfl, rfl⟩
  change beforeQuotient R hR hS _ = beforeQuotient R hR hS _
  rw [beforeQuotient_apply, beforeQuotient_apply,
    rvGerm_code R hR hS _ one_qf (one_realizes R noParams),
    rvGerm_code R hR hS _ posR_qf (posR_realizes R noParams)]
  apply Filter.Germ.coe_eq.mpr
  exact Filter.Eventually.of_forall fun L =>
    (evL_one L Fin.elim0 Fin.elim0).trans (evL_posR L Fin.elim0 Fin.elim0).symm

private def evGerm :
    (gammaGroundMeasuredRVSpecialCongruence R.hc (ground R)).Quotient →+* VolumeGerm :=
  (gammaGroundMeasuredRVSpecialCongruence R.hc (ground R)).lift _
    (respectsSpecial R hR hS)

private theorem evGerm_apply {k : ℕ} (U : RVCode.Obj R k) :
    evGerm R hR hS ((gammaGroundMeasuredRVSpecialCongruence R.hc (ground R)).mk'
      (gammaGroundMeasuredRVSemiringClass U)) = rvGerm R hR hS U := by
  rw [evGerm, RingCon.lift_mk', beforeQuotient_apply]

end RVInvariant

/-! ## A resolution with no parameters -/

section PointedResolution

open SpecialTransformations.Section5 (carrier canonical canonicalImage)
open private Point StageDefines Request Request.set Extracted Extracted.mk
  Extracted.formula Extracted.qf presentationRequest labelsRequest extract_chain presentation_spec
  holds_initial canonical_mem_iff graph_tau_mem PresAt pres_cert form_agreement_cert holds_and
  holds_all_point holds_iff holds_iInf last_stage_labels subst_labels labels_spec
  realizes_contraction
  from SpecializingHK.PaperI.Section4.ResolutionExists
open private ResolutionCode.A0 ResolutionCode.labelsCert ResolutionCode.chainIndex
  ResolutionCode.qfInf
  from SpecializingHK.PaperI.Section4.ResolutionCert

/-- The construction of Lemma 4.12 with the presentation and all stages coded over the point.
This retains the truth of the resolution certificate in the ambient model. -/
private theorem pointedResolution (R : HenRealization) (hS : R.S.base = pointedBase R.hc R.ϖ)
    {k : ℕ} (A : VFCode 0 0 k) (hA : A.IsQF) (W : VFCode.Obj R k)
    (hW : A.Realizes R noParams W) :
    ∃ T : ResolutionCode 0 0 k, T.IsQF ∧ T.vfCode = A ∧ Holds R.ϖ T.cert noParams ∧
      ∃ U : RVCode.Obj R k, T.contraction.Realizes R noParams U ∧ IntegralEq R W U := by
  rcases A with ⟨m, dom, form⟩
  have hm : W.arity = m := hW.arity
  subst m
  obtain ⟨P, ⟨D⟩⟩ := exists_measured_resolution W
  let a : Param → R.M := noParams
  have extract (E : Request R) : Nonempty (Extracted R a E) := by
    obtain ⟨φ, hφ, hspec⟩ := groundFormula R.hc R.ϖ R.S hS (Request.set E)
    exact ⟨Extracted.mk φ hφ hspec⟩
  obtain ⟨b⟩ := extract (presentationRequest R W P)
  obtain ⟨U⟩ := extract (labelsRequest R D)
  obtain ⟨chain, hChainQF, hIndex, hChain⟩ :=
    extract_chain R D.chain.chain (fun E _ => extract E)
  let T : ResolutionCode 0 0 k :=
    ⟨W.arity, dom, form, ⟨P.exponent, P.exponent_pos, graphFormula (Extracted.formula b)⟩,
      D.l, chain, Extracted.formula U⟩
  have hDom (x : Point R k W.arity) :
      Holds R.ϖ T.dom (Sum.elim a (mixedValues x)) ↔ x ∈ W.domain.carrier :=
    (hW.dom x.1 x.2).symm
  have hPres (w : W.domain) (v : CanonicalRV.RVSort R.M) :
      PresAt T.pres (Sum.elim a (mixedValues w.val)) v ↔ v = (P.map w).val 0 :=
    presentation_spec b w v
  have hInitial : StageDefines a (ResolutionCode.A0 T) (canonicalImage (graphTau W P)) := by
    intro x
    rw [show _ ↔ _ from holds_initial T a x]
    rw [canonical_mem_iff, graph_tau_mem]
    let y : Point R k W.arity := (x.1, x.2 ∘ Fin.natAdd k ∘ Fin.castSucc)
    constructor
    · rintro ⟨⟨hx, hrv⟩, hp⟩
      let w : W.domain := ⟨y, (hDom y).mp hx⟩
      exact ⟨hrv, w.property, (hPres w _).mp hp⟩
    · rintro ⟨hrv, hx, hp⟩
      let w : W.domain := ⟨y, hx⟩
      exact ⟨⟨(hDom y).mpr hx, hrv⟩, (hPres w _).mpr hp⟩
  obtain ⟨hChainCert, hLast⟩ := hChain (ResolutionCode.A0 T) hInitial
  have hT : T.IsQF := by
    exact ⟨hA.1, hA.2, graphFormula_isQF (Extracted.qf b), hChainQF, Extracted.qf U⟩
  have hCert : Holds R.ϖ T.cert a := by
    simp only [ResolutionCode.cert, holds_and, holds_iInf]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, hChainCert⟩, ?_⟩
    · intro j
      apply pres_cert
      intro x hx
      let w : W.domain := ⟨x, (hDom x).mp hx⟩
      obtain ⟨_, h, _⟩ := hW.form w
      obtain ⟨v, hv, _⟩ := h j
      exact ⟨v, fun u => (hv u.val u.property).trans Subtype.val_inj⟩
    · apply form_agreement_cert
      intro x u hx hu hτ
      let w : W.domain := ⟨x, (hDom x).mp hx⟩
      obtain ⟨γ, h, hprod⟩ := hW.form w
      refine ⟨γ, fun j => ?_, ?_⟩
      · obtain ⟨v, hv, hpow⟩ := h j
        have he : u j.castSucc = v.val :=
          Subtype.ext ((hv _ (u j.castSucc).property).mp (hu j))
        rw [he, hpow]
        rfl
      · have he := (hPres w _).mp hτ
        rw [he, ← hprod, P.spec w]
        rfl
    · apply pres_cert
      intro x hx
      let w : W.domain := ⟨x, (hDom x).mp hx⟩
      exact ⟨⟨(P.map w).val 0, P.ne_infinity w⟩, hPres w⟩
    · simp only [ResolutionCode.labelsCert, holds_all_point, holds_iff]
      intro x
      exact (hLast x).trans ((last_stage_labels D x).trans
        (((subst_labels a (Extracted.formula U) x).trans (labels_spec U (canonical x).2)).symm))
  refine ⟨T, hT, rfl, hCert, D.contraction, ?_, D.integral_eq_contraction R.hv⟩
  apply realizes_contraction D T a rfl rfl
  · change Fin.natAdd k (ResolutionCode.chainIndex chain (Fin.natAdd k (Fin.last W.arity))) = _
    rw [hIndex]
    rfl
  · exact labels_spec U

private theorem contraction_isQF {k : ℕ} (T : ResolutionCode 0 0 k) (hT : T.IsQF) :
    T.contraction.IsQF := by
  refine ⟨hT.2.2.2.2.inf ?_, ?_, fun _ => ?_⟩
  · apply ResolutionCode.qfInf
    intro _
    exact (BoundedFormula.IsAtomic.equal _ _).isQF.not
  · apply ResolutionCode.qfInf
    intro _
    exact (BoundedFormula.IsAtomic.equal _ _).isQF
  · exact (BoundedFormula.IsAtomic.equal _ _).isQF

end PointedResolution

private theorem evGerm_integral (R : HenRealization) (hR : ModelsTheory R.ϖ ACVFpt)
    (hS : R.S.base = pointedBase R.hc R.ϖ) {k : ℕ}
    (W : VFCode.Obj R k) (A : VFCode 0 0 k) (hA : A.IsQF) (hW : A.Realizes R noParams W) :
    evGerm R hR hS (gammaGroundMeasuredPositiveIntegral
      (completedGammaGroundMeasuredLiftInput R.S.toGammaGroundContext R.hc R.hv)
      (gammaGroundMeasuredVFSemiringClass R.S.toGammaGroundContext R.hc R.hv W)) =
        ((fun L : PointedLocalField => A.volL L Fin.elim0 Fin.elim0) : VolumeGerm) := by
  obtain ⟨T, hT, hTA, hcert, U, hU, hi⟩ := pointedResolution R hS A hA W hW
  unfold IntegralEq at hi
  rw [hi, evGerm_apply, rvGerm_code R hR hS U (contraction_isQF T hT) hU]
  apply Filter.Germ.coe_eq.mpr
  exact (eventually_noParams R hR (T.downward_cert hT) hcert).mono fun L h => by
    have he : (noParams : Param → L.K) = L.assign Fin.elim0 Fin.elim0 := Subsingleton.elim _ _
    have hlocal : L.HoldsAt T.cert Fin.elim0 Fin.elim0 := by
      change Holds L.pt T.cert (L.assign Fin.elim0 Fin.elim0)
      rw [← he]
      exact h
    exact ((T.volL_eq_evL hT L Fin.elim0 Fin.elim0 hlocal).symm).trans
      (congrArg (fun c : VFCode 0 0 k => c.volL L Fin.elim0 Fin.elim0) hTA)

section Germs

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (DiamondIntegral.Section2.VF M)]
  {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (DiamondIntegral.Section2.VF M) G]
  (hv : ∀ x y : DiamondIntegral.Section2.VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
  (hhens : Section3.IsHenselian S.base)

include hU hS hhens in
/-- **Corollary 4.17.** The local evaluations and volumes over `𝕊_ϖ` induce semiring
homomorphisms `ev` on `K₊ μRV[*] / μI_sp` and `vol` on `K₊ μVF[*]`, with
`vol = ev ∘ ∫₊^μ`. The class of an object with a parameter-free quantifier-free code `c`
maps to the germ of `L ↦ ev_L(c)` or `L ↦ vol_L(c)`, respectively. -/
theorem germ_hom :
    ∃ (ev : (gammaGroundMeasuredRVSpecialCongruence hc S.toGammaGroundContext.base).Quotient
        →+* Filter.Germ largeP ℝ≥0∞)
      (vol : GammaGroundMeasuredVFPositiveSemiring S.toGammaGroundContext hc hv →+*
        Filter.Germ largeP ℝ≥0∞),
      (∀ {k : ℕ} (U : GammaGroundMeasuredRVObject hc S.toGammaGroundContext.base k)
        (c : RVCode 0 0 k), c.IsQF →
        c.RealizesIn hc S.toGammaGroundContext.base ϖ noParams U →
        ev ((gammaGroundMeasuredRVSpecialCongruence hc S.toGammaGroundContext.base).mk'
            (gammaGroundMeasuredRVSemiringClass U)) =
          ((fun L : PointedLocalField => c.evL L Fin.elim0 Fin.elim0 :
            PointedLocalField → ℝ≥0∞) :
            Filter.Germ largeP ℝ≥0∞)) ∧
      (∀ {k : ℕ} (A : GammaGroundMeasuredVFData hc S.toGammaGroundContext.base k)
        (c : VFCode 0 0 k), c.IsQF →
        c.RealizesIn hc S.toGammaGroundContext.base ϖ noParams A →
        vol (gammaGroundMeasuredVFSemiringClass S.toGammaGroundContext hc hv A) =
          ((fun L : PointedLocalField => c.volL L Fin.elim0 Fin.elim0 :
            PointedLocalField → ℝ≥0∞) :
            Filter.Germ largeP ℝ≥0∞)) ∧
      ∀ x, vol x = ev (gammaGroundMeasuredPositiveIntegral
        (completedGammaGroundMeasuredLiftInput S.toGammaGroundContext hc hv) x) := by
  let R := pointedRealization hc hv ϖ hU S hS hhens
  let hR : ModelsTheory R.ϖ ACVFpt := hU
  let hbase : R.S.base = pointedBase R.hc R.ϖ := hS
  let ev := evGerm R hR hbase
  let integral := gammaGroundMeasuredPositiveIntegral
    (completedGammaGroundMeasuredLiftInput S.toGammaGroundContext hc hv)
  refine ⟨ev, ev.comp integral.toRingHom, ?_, ?_, fun _ => rfl⟩
  · intro k U c hc' hU'
    exact (evGerm_apply R hR hbase U).trans (rvGerm_code R hR hbase U hc' hU')
  · intro k A c hc' hA
    exact evGerm_integral R hR hbase A c hc' hA

end Germs

end SpecializingHK.PaperI.Section4
