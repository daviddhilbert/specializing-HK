import SpecializingHK.PaperI.Section4.FormulaKit
import SpecializingHK.PaperI.Section4.Realize
import SpecializingHK.PaperI.Section2.Bridge
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundGraphSets
import Theorem23
import TypedModelMap

/-!
# Quantifier-free codes of objects over a henselian realization

Convention 4.2 in the converse direction: over a henselian realization `R` (`𝕄 = R.S.base`),
definable sets, maps and objects of the measured categories over `𝕄` are given by quantifier-free
`L_RV(ϖ)`-formulas with finitely many parameters in `𝕄` ("Since `ACVF` eliminates quantifiers,
every definable set is defined by a quantifier-free formula", §2.1).

* `exists_code_of_mixed`, `exists_code_of_rv`: a set definable over `𝕄` (diamond-integral's
  `GammaGroundDefSet` over `S.toGammaGroundContext.base`, the same sets as special-transformations'
  `DefSet` over `𝕄`, Section 2) of points of `VF^n × RV_∞^m`, resp. `RV_∞^m`, is defined
  by a quantifier-free formula at a sorted tuple of parameters in `𝕄`.
* `exists_rvCode_realizing`, `exists_vfCode_realizing`: every object of `μRV[k]_𝕄`, resp.
  `μVF[k]_𝕄`, is defined by a quantifier-free code (its form by one presentation, Lemma 2.2).

The parameters are sorted tuples `s : Fin p ⊕ Fin q → 𝕄` (`p` of sort VF, `q` of sort RV).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section3
open SpecialTransformations.Section4
  (rawMixedSpace rawVFSpace rawRVSpace mixedValues rvValues mixedValues_mem_domain
    decode_mixedValues decode_rvValues)

namespace SpecializingHK.PaperI.Section4

open SpecializingHK.PaperI.Section2

private theorem pointed_isQF {α : Type} {n : ℕ} {φ : LRV.BoundedFormula α n}
    (hφ : φ.IsQF) : (incl.onBoundedFormula φ).IsQF := by
  induction hφ with
  | falsum => exact BoundedFormula.isQF_bot
  | of_isAtomic h =>
    cases h
    · exact (BoundedFormula.IsAtomic.equal _ _).isQF
    · exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ h₁ h₂ => exact h₁.imp h₂

private theorem base_rel_one (R : HenRealization) (r : LRV.Relations 1) (x : R.base) :
    Structure.RelMap (L := LRV) r ![x.val] ↔ Structure.RelMap (L := LRV) r ![x] := by
  have h : R.S.base.subtype ∘ ![x] = ![x.val] := by
    funext i
    fin_cases i
    rfl
  simpa only [h] using R.S.base.subtype.map_rel r ![x]

/-- Extract formulas for a finite family over a shared tuple of real parameters. -/
private theorem exists_codes_of_ground (R : HenRealization) {ι : Type} [Fintype ι]
    (Q : ι → Space LRV R.M)
    (A : ∀ i, GammaGroundDefSet R.hc R.S.toGammaGroundContext.base (Q i)) :
    ∃ (p q : ℕ) (s : Fin p ⊕ Fin q → R.base)
      (φ : ∀ i, LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Q i).Index)),
      IsSorted s ∧ ∀ i, (φ i).IsQF ∧ ∀ z : (Q i).domain,
        (Q i).decode z ∈ (A i).carrier ↔
          Holds R.ϖ (φ i) (Sum.elim (Subtype.val ∘ s) z.val) := by
  classical
  have hdef (i : ι) : (R.S.base : Set R.M).Definable LRV ((Q i).preimage (A i).carrier) :=
    (gammaGroundDefinable_iff_real R.S).mp (A i).definable
  choose F hF hD using fun i => Set.definable_iff_finitely_definable.mp (hdef i)
  let B : Finset R.M := Finset.univ.biUnion F
  have hFB (i : ι) : (F i : Set R.M) ⊆ (B : Set R.M) :=
    fun _ hx => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩
  have hB : (B : Set R.M) ⊆ (R.S.base : Set R.M) := by
    intro x hx
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    exact hF i hi
  let V := {x : B // iVF x.val}
  let T := {x : B // ¬ iVF x.val}
  let eV : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let eT : Fin (Fintype.card T) ≃ T := (Fintype.equivFin T).symm
  let e : Fin (Fintype.card V) ⊕ Fin (Fintype.card T) ≃ B :=
    (Equiv.sumCongr eV eT).trans (Equiv.sumCompl (fun x : B => iVF x.val))
  let s : Fin (Fintype.card V) ⊕ Fin (Fintype.card T) → R.base :=
    fun j => ⟨(e j).val, hB (e j).property⟩
  have hs : IsSorted s := by
    constructor
    · intro j
      apply (base_rel_one R Rel.memVF _).mp
      exact (eV j).property
    · intro j
      apply (base_rel_one R Rel.memRV _).mp
      exact (TypedModelMap.sort_cover (eT j).val.val).resolve_left (eT j).property
  have hformula (i : ι) := Set.definable_iff_exists_formula_sum.mp ((hD i).mono (hFB i))
  choose θ hθ using hformula
  -- Definability supplies unrestricted formulas, so use full QE on canonical models.
  choose ψ hψ hqe using fun i => LocalAssembly.fullQE (B ⊕ (Q i).Index) 0 (θ i)
  let ψf (i : ι) : LRV.Formula (B ⊕ (Q i).Index) := ψ i
  have hmodel : R.M ⊨ CanonicalTheory.CanonicalACVF :=
    CanonicalTheory.model_CanonicalACVF_iff.mpr ⟨R.acvf, R.hc⟩
  let g (i : ι) : B ⊕ (Q i).Index → _ ⊕ (Q i).Index := Sum.map e.symm id
  refine ⟨_, _, s, fun i => incl.onFormula ((ψf i).relabel (g i)), hs, ?_⟩
  intro i
  refine ⟨pointed_isQF ((hψ i).relabel (Sum.inl ∘ g i)), ?_⟩
  intro z
  have he : Sum.elim (Subtype.val ∘ s) z.val ∘ g i = Sum.elim Subtype.val z.val := by
    funext j
    cases j with
    | inl j =>
      change (e (e.symm j)).val = j.val
      rw [e.apply_symm_apply]
    | inr j => rfl
  rw [← (Q i).preimage_decode, hθ i]
  change (θ i).Realize (Sum.elim Subtype.val z.val) ↔ _
  have hp : Holds R.ϖ (incl.onFormula ((ψf i).relabel (g i)))
      (Sum.elim (Subtype.val ∘ s) z.val) ↔
      ((ψf i).relabel (g i)).Realize (Sum.elim (Subtype.val ∘ s) z.val) :=
    LHom.realize_onFormula (M := Pointed R.M R.ϖ) incl _
  rw [hp, Formula.realize_relabel, he]
  exact hqe i R.M hmodel _ Fin.elim0

private theorem exists_code_of_ground (R : HenRealization) {Q : Space LRV R.M}
    (A : GammaGroundDefSet R.hc R.S.toGammaGroundContext.base Q) :
    ∃ (p q : ℕ) (s : Fin p ⊕ Fin q → R.base)
      (φ : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ Q.Index)),
      IsSorted s ∧ φ.IsQF ∧ ∀ z : Q.domain,
        Q.decode z ∈ A.carrier ↔ Holds R.ϖ φ (Sum.elim (Subtype.val ∘ s) z.val) := by
  obtain ⟨p, q, s, φ, hs, hφ⟩ := exists_codes_of_ground R (fun _ : Unit => Q) (fun _ => A)
  exact ⟨p, q, s, φ (), hs, hφ ()⟩

/-- A set of points of `VF^n × RV_∞^m` definable over `𝕄` is defined by a quantifier-free
formula at a sorted tuple of parameters in `𝕄`. -/
theorem exists_code_of_mixed (R : HenRealization) {n m : ℕ}
    (A : GammaGroundDefSet R.hc R.S.toGammaGroundContext.base (rawMixedSpace (M := R.M) n m)) :
    ∃ (p q : ℕ) (s : Fin p ⊕ Fin q → R.base)
      (φ : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ (Fin n ⊕ Fin m))),
      IsSorted s ∧ φ.IsQF ∧ ∀ x : (rawMixedSpace (M := R.M) n m).Carrier,
        x ∈ A.carrier ↔ Holds R.ϖ φ (Sum.elim (Subtype.val ∘ s) (mixedValues x)) := by
  obtain ⟨p, q, s, φ, hs, hq, hφ⟩ := exists_code_of_ground R A
  refine ⟨p, q, s, φ, hs, hq, fun x => ?_⟩
  have hx := hφ ⟨mixedValues x, mixedValues_mem_domain x⟩
  rw [decode_mixedValues] at hx
  exact hx

/-- A set of points of `RV_∞^m` definable over `𝕄` is defined by a quantifier-free formula at a
sorted tuple of parameters in `𝕄`. -/
theorem exists_code_of_rv (R : HenRealization) {m : ℕ}
    (A : GammaGroundDefSet R.hc R.S.toGammaGroundContext.base (rawRVSpace (M := R.M) m)) :
    ∃ (p q : ℕ) (s : Fin p ⊕ Fin q → R.base)
      (φ : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ Fin m)),
      IsSorted s ∧ φ.IsQF ∧ ∀ u : (rawRVSpace (M := R.M) m).Carrier,
        u ∈ A.carrier ↔ Holds R.ϖ φ (Sum.elim (Subtype.val ∘ s) (rvValues u)) := by
  obtain ⟨p, q, s, φ, hs, hq, hφ⟩ := exists_code_of_ground R A
  refine ⟨p, q, s, φ, hs, hq, fun u => ?_⟩
  have hu := hφ ⟨rvValues u, ⟨u, rfl⟩⟩
  rw [decode_rvValues] at hu
  exact hu

/-- Reassociate the parameter, input and output variables into the order of a graph code. -/
private def graphFormula {α β γ : Type} (φ : LRVpt.Formula (α ⊕ (β ⊕ γ))) :
    LRVpt.Formula ((α ⊕ β) ⊕ γ) := φ.relabel (Equiv.sumAssoc α β γ).symm

private theorem graphFormula_isQF {α β γ : Type} {φ : LRVpt.Formula (α ⊕ (β ⊕ γ))}
    (hφ : φ.IsQF) : (graphFormula φ).IsQF :=
  isQF_relabel hφ (Equiv.sumAssoc α β γ).symm

private theorem graphFormula_holds {M α β γ : Type} [LRV.Structure M] (ϖ : M)
    (φ : LRVpt.Formula (α ⊕ (β ⊕ γ))) (s : α → M) (x : β → M) (t : γ → M) :
    Holds ϖ (graphFormula φ) (Sum.elim (Sum.elim s x) t) ↔
      Holds ϖ φ (Sum.elim s (Sum.elim x t)) := by
  have h : Sum.elim (Sum.elim s x) t ∘ (Equiv.sumAssoc α β γ).symm =
      Sum.elim s (Sum.elim x t) := by
    funext j
    rcases j with j | (j | j) <;> rfl
  simp only [graphFormula, Holds, Formula.realize_relabel, h]

private theorem graph_at (R : HenRealization) {P : Space LRV R.M} {k : ℕ}
    {A : GammaGroundDefSet R.hc R.S.toGammaGroundContext.base P}
    {B : GammaGroundDefSet R.hc R.S.toGammaGroundContext.base (rawRVSpace k)}
    (f : GammaGroundMap A B) {α : Type} {φ : LRVpt.Formula (α ⊕ (P.Index ⊕ Fin k))}
    (s : α → R.M)
    (hφ : ∀ z : (P.prod (rawRVSpace k)).domain,
      (P.prod (rawRVSpace k)).decode z ∈ f.graphSet.carrier ↔
        Holds R.ϖ φ (Sum.elim s z.val))
    (w : A) (z : P.domain) (hz : P.decode z = w.val)
    (t : Fin k → R.M) (ht : ∀ i, iRV (t i)) :
    Holds R.ϖ (graphFormula φ) (Sum.elim (Sum.elim s z.val) t) ↔
      t = rvValues (f w).val := by
  let u : Fin k → CanonicalRV.RVSort R.M := fun i => ⟨t i, ht i⟩
  have h := hφ ⟨Sum.elim z.val (rvValues u), z.property, ⟨u, rfl⟩⟩
  change
    (P.decode z, (rawRVSpace k).decode ⟨rvValues u, ⟨u, rfl⟩⟩) ∈ f.graphSet.carrier ↔
      Holds R.ϖ φ (Sum.elim s (Sum.elim z.val t)) at h
  rw [hz, decode_rvValues] at h
  rw [graphFormula_holds, ← h]
  change (∃ a : A, a.val = w.val ∧ (f a).val = u) ↔ t = rvValues (f w).val
  constructor
  · rintro ⟨a, ha, hv⟩
    rw [Subtype.ext ha] at hv
    exact congrArg rvValues hv.symm
  · intro ht'
    exact ⟨w, rfl, funext fun i => Subtype.ext (congrFun ht'.symm i)⟩

private theorem realize_single_pres (R : HenRealization) {α : Type}
    (P : PresCode α) (v : α → R.M) (γ : Γ R.M) (t : Fin 1 → CanonicalRV.RVSort R.M)
    (ht : t 0 ≠ DiamondIntegral.Section2.rvZero R.M)
    (hgraph : ∀ y : Fin 1 → R.M, (∀ j, iRV (y j)) →
      (Holds R.ϖ P.graph (Sum.elim v y) ↔ y = rvValues t))
    (hpow : γ ^ P.n = DiamondIntegral.Section2.rvFiniteValue ⟨t 0, ht⟩) :
    ∃ δ : Fin 1 → Γ R.M,
      (∀ j, ∃ u : DiamondIntegral.Section2.RV R.M,
        (∀ y : R.M, iRV y →
          (Holds R.ϖ P.graph (Sum.elim v (fun _ => y)) ↔ y = u.val.val)) ∧
        δ j ^ P.n = DiamondIntegral.Section2.rvFiniteValue u) ∧
      γ = ∏ j, δ j := by
  refine ⟨fun _ => γ, fun _ => ⟨⟨t 0, ht⟩, ?_, hpow⟩,
    (Fin.prod_univ_one (fun _ : Fin 1 => γ)).symm⟩
  intro y hy
  refine (hgraph (fun _ => y) (fun _ => hy)).trans ⟨fun he => congrFun he 0, fun he => ?_⟩
  funext j
  fin_cases j
  exact he

/-- Every object of `μRV[k]_𝕄` is defined by a quantifier-free code at a sorted tuple of
parameters in `𝕄`. -/
theorem exists_rvCode_realizing (R : HenRealization) {k : ℕ} (W : RVCode.Obj R k) :
    ∃ (p q : ℕ) (s : Fin p ⊕ Fin q → R.base) (U : RVCode p q k),
      IsSorted s ∧ U.IsQF ∧ U.Realizes R (Subtype.val ∘ s) W := by
  let ground := R.S.toGammaGroundContext.base
  let D := W.underlying.domain
  let m := W.underlying.arity
  -- Apply Lemma 2.2 by attaching the unique empty VF tuple to the RV domain.
  let V := GammaGroundDefSet.univ R.hc ground (rawVFSpace (M := R.M) 0)
  let X := V.prod D
  let proj : GammaGroundMap X D :=
    GammaGroundMap.ofGlobal X D (universalProductSnd (rawVFSpace 0) (rawRVSpace m) ground.real)
      (fun x => x.property.2)
  have hproj : Function.Bijective proj := by
    constructor
    · intro x y h
      refine Subtype.ext (Prod.ext ?_ (congrArg Subtype.val h))
      funext i
      exact Fin.elim0 i
    · intro w
      exact ⟨⟨(Fin.elim0, w.val), Set.mem_univ _, w.property⟩, rfl⟩
  let pad := proj.inverse hproj
  obtain ⟨P⟩ := nonempty_presentation R.hc R.S X (W.form.comp proj)
  let τ := P.map.comp pad
  have hτ (w : D) : (τ w).val 0 ≠ DiamondIntegral.Section2.rvZero R.M :=
    P.ne_infinity (pad w)
  have hpow (w : D) : gammaGroundFormValue W.form w ^ P.exponent =
      DiamondIntegral.Section2.rvFiniteValue ⟨(τ w).val 0, hτ w⟩ := by
    have h := P.spec (pad w)
    change gammaGroundFormValue W.form (proj (pad w)) ^ P.exponent = _ at h
    rwa [GammaGroundMap.apply_inverse] at h
  let Q : Option Bool → Space LRV R.M
    | none => rawRVSpace m
    | some false => (rawRVSpace m).prod (rawRVSpace k)
    | some true => (rawRVSpace m).prod (rawRVSpace 1)
  let A (i : Option Bool) : GammaGroundDefSet R.hc ground (Q i) :=
    match i with
    | none => D
    | some false => W.underlying.volume.graphSet
    | some true => τ.graphSet
  obtain ⟨p, q, s, φ, hs, hφ⟩ := exists_codes_of_ground R Q A
  let pres : PresCode ((Fin p ⊕ Fin q) ⊕ Fin m) :=
    ⟨P.exponent, P.exponent_pos, graphFormula (φ (some true))⟩
  let U : RVCode p q k := ⟨m, φ none, graphFormula (φ (some false)), ⟨1, fun _ => pres⟩⟩
  refine ⟨p, q, s, U, hs, ⟨(hφ none).1, graphFormula_isQF (hφ (some false)).1,
    fun _ => graphFormula_isQF (hφ (some true)).1⟩, ⟨rfl, ?_, ?_, ?_⟩⟩
  · intro u
    have hu := (hφ none).2 ⟨rvValues u, ⟨u, rfl⟩⟩
    rwa [decode_rvValues] at hu
  · intro w t ht
    exact graph_at R W.underlying.volume (Subtype.val ∘ s) (hφ (some false)).2
      w ⟨rvValues w.val, ⟨w.val, rfl⟩⟩ (decode_rvValues w.val) t ht
  · intro w
    refine realize_single_pres R pres (Sum.elim (Subtype.val ∘ s) (rvValues w.val))
      (gammaGroundFormValue W.form w) (τ w).val (hτ w) ?_ (hpow w)
    exact graph_at R τ (Subtype.val ∘ s) (hφ (some true)).2
      w ⟨rvValues w.val, ⟨w.val, rfl⟩⟩ (decode_rvValues w.val)

/-- Every object of `μVF[k]_𝕄` is defined by a quantifier-free code at a sorted tuple of
parameters in `𝕄`. -/
theorem exists_vfCode_realizing (R : HenRealization) {k : ℕ} (W : VFCode.Obj R k) :
    ∃ (p q : ℕ) (s : Fin p ⊕ Fin q → R.base) (A : VFCode p q k),
      IsSorted s ∧ A.IsQF ∧ A.Realizes R (Subtype.val ∘ s) W := by
  let m := W.arity
  obtain ⟨P⟩ := nonempty_presentation R.hc R.S W.domain W.form
  let Q : Bool → Space LRV R.M
    | false => rawMixedSpace k m
    | true => (rawMixedSpace k m).prod (rawRVSpace 1)
  let D (i : Bool) : GammaGroundDefSet R.hc R.S.toGammaGroundContext.base (Q i) := by
    cases i
    · exact W.domain
    · exact P.map.graphSet
  obtain ⟨p, q, s, φ, hs, hφ⟩ := exists_codes_of_ground R Q D
  let pres : PresCode ((Fin p ⊕ Fin q) ⊕ (Fin k ⊕ Fin m)) :=
    ⟨P.exponent, P.exponent_pos, graphFormula (φ true)⟩
  let A : VFCode p q k := ⟨m, φ false, ⟨1, fun _ => pres⟩⟩
  refine ⟨p, q, s, A, hs, ⟨(hφ false).1, fun _ => graphFormula_isQF (hφ true).1⟩,
    ⟨rfl, ?_, ?_⟩⟩
  · intro x t
    let z : (rawMixedSpace (M := R.M) k m).Carrier := (x, t)
    have hz := (hφ false).2 ⟨mixedValues z, mixedValues_mem_domain z⟩
    rw [decode_mixedValues] at hz
    exact hz
  · intro w
    refine realize_single_pres R pres (Sum.elim (Subtype.val ∘ s) (mixedValues w.val))
      (gammaGroundFormValue W.form w) (P.map w).val (P.ne_infinity w) ?_ (P.spec w)
    exact graph_at R P.map (Subtype.val ∘ s) (hφ true).2
      w ⟨mixedValues w.val, mixedValues_mem_domain w.val⟩ (decode_mixedValues w.val)

end SpecializingHK.PaperI.Section4
