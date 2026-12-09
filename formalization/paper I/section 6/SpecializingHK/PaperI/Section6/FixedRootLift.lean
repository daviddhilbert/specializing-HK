import SpecializingHK.PaperI.Section6.FixedRootAmbient
import SpecializingHK.PaperI.Section4.Transfer

/-!
# Paper I, §6: first-order object-validity transfer and reduction of (1)–(2) to (3) via `𝕃`

1. **First-order single-fibre object validity** (`rvObjectValid`, `vfObjectValid`): at a parameter
   tuple `a₀` in a `PointedAmbient` `U`, an object realized by an `RVCode` (resp. `VFCode`) over any
   ground satisfies first-order map/presentation laws together with a uniform fibre-cardinality bound
   `≤ n` (obtained from `U.saturated` over the finite parameter tuple `(U.ϖ, a₀)`). Pushing this
   single `L_RV(ϖ)`-formula across `SamePointedType` to `a` in `R.S.base` reconstructs a realizing
   object over `R.S.base` (`rvCode_realizes_of_samePointedType`,
   `vfCode_realizes_of_samePointedType`).
2. **Lift realization and reductions to measured VF class equality**: whenever `c : RVCode` realizes
   `U'`, `c.lift : VFCode` realizes `𝕃 U' = gammaGroundMeasuredObjectLift U'`
   (`RVCode.realizesIn_lift`). Since `∫₊^μ` is an isomorphism modulo `μI_sp` with inverse induced
   by `𝕃`, both `μI_sp`-congruence (relation (1)) and `∫₊^μ [A'] = [U'] / μI_sp` (relation (2))
   reduce to degree-`k` `GammaGroundMeasuredVFKPlus` equality (relation (3)).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3
open DiamondIntegral.Section3

namespace SpecializingHK.PaperI.Section6

open Section2 Section4

variable {p q k : ℕ}

/-! ## Single-fibre object-validity formulas and realization transfer -/

/-- First-order `L_RV(ϖ)`-formula at parameter variables `Params (p + 1) q` asserting that `c`
defines a valid `μRV[k]`-object with uniform fibre cardinality `≤ n`: on RV-sorted domain points,
`c.graph` and each presentation of `c.form` assign a unique finite RV output, and every RV-sorted
output fibre has at most `n` elements. -/
def rvObjectValid (c : RVCode (p + 1) q k) (n : ℕ) :
    LRVpt.Formula (Params (p + 1) q) :=
  (((rvSorts Sum.inr ⊓ c.dom).imp
      (rvMapLaw c.graph ⊓
        Formula.iInf fun j => rvMapLaw (c.form.pres j).graph)).iAlls (Fin c.m)) ⊓
    (((rvSorts Sum.inr).imp (∼ (hasMore (rvFibre c) n))).iAlls (Fin k))

/-- First-order `L_RV(ϖ)`-formula at parameter variables `Params (p + 1) q` asserting that `A`
defines a valid `μVF[k]`-object with uniform RV-fibre cardinality `≤ n`: on sorted domain points,
each presentation of `A.form` assigns a unique finite RV output, and every VF-sorted point has at
most `n` RV fibre points. -/
def vfObjectValid (A : VFCode (p + 1) q k) (n : ℕ) :
    LRVpt.Formula (Params (p + 1) q) :=
  ((((sortedFormula k A.m).relabel Sum.inr ⊓ A.dom).imp
      (Formula.iInf fun j => rvMapLaw (A.form.pres j).graph)).iAlls (Fin k ⊕ Fin A.m)) ⊓
    (((vfSorts Sum.inr).imp (∼ (hasMore (vfFibre A) n))).iAlls (Fin k))

section Validity

variable {M : Type} [LRV.Structure M] {ϖ : M}

private theorem holds_inf {α : Type} (φ ψ : LRVpt.Formula α) (a : α → M) :
    Holds ϖ (φ ⊓ ψ) a ↔ Holds ϖ φ a ∧ Holds ϖ ψ a := Formula.realize_inf

private theorem holds_imp {α : Type} (φ ψ : LRVpt.Formula α) (a : α → M) :
    Holds ϖ (φ.imp ψ) a ↔ (Holds ϖ φ a → Holds ϖ ψ a) := Formula.realize_imp

private theorem holds_iAlls {α β : Type} [Finite β] (φ : LRVpt.Formula (α ⊕ β)) (a : α → M) :
    Holds ϖ (φ.iAlls β) a ↔ ∀ x : β → M, Holds ϖ φ (Sum.elim a x) := Formula.realize_iAlls

private theorem holds_iInf {α ι : Type} [Finite ι] (φ : ι → LRVpt.Formula α) (a : α → M) :
    Holds ϖ (Formula.iInf φ) a ↔ ∀ i, Holds ϖ (φ i) a := Formula.realize_iInf

private theorem holds_relabel {α β : Type} (φ : LRVpt.Formula α) (f : α → β) (b : β → M) :
    Holds ϖ (φ.relabel f) b ↔ Holds ϖ φ (b ∘ f) := Formula.realize_relabel

private theorem holds_rvObjectValid (c : RVCode (p + 1) q k) (n : ℕ)
    (a : Params (p + 1) q → M) :
    Holds ϖ (rvObjectValid c n) a ↔
      (∀ u : Fin c.m → M, (∀ j, iRV (u j)) → Holds ϖ c.dom (Sum.elim a u) →
        Holds ϖ (rvMapLaw c.graph) (Sum.elim a u) ∧
        ∀ j, Holds ϖ (rvMapLaw (c.form.pres j).graph) (Sum.elim a u)) ∧
      (∀ t : Fin k → M, (∀ i, iRV (t i)) →
        Holds ϖ (∼ (hasMore (rvFibre c) n)) (Sum.elim a t)) := by
  simp only [rvObjectValid, holds_inf, holds_iAlls, holds_imp, holds_iInf,
    holds_rvSorts, Sum.elim_inr, and_imp]

private theorem holds_vfObjectValid (A : VFCode (p + 1) q k) (n : ℕ)
    (a : Params (p + 1) q → M) :
    Holds ϖ (vfObjectValid A n) a ↔
      (∀ x : Fin k ⊕ Fin A.m → M, IsSorted x → Holds ϖ A.dom (Sum.elim a x) →
        ∀ j, Holds ϖ (rvMapLaw (A.form.pres j).graph) (Sum.elim a x)) ∧
      (∀ x : Fin k → M, (∀ i, iVF (x i)) →
        Holds ϖ (∼ (hasMore (vfFibre A) n)) (Sum.elim a x)) := by
  simp only [vfObjectValid, holds_inf, holds_iAlls, holds_imp, holds_iInf, holds_relabel,
    Sum.elim_comp_inr, holds_sortedFormula, holds_vfSorts, Sum.elim_inr, and_imp]

private theorem holds_rvFibre (c : RVCode (p + 1) q k) (a : Params (p + 1) q → M)
    (t : Fin k → M) (u : Fin c.m → M) :
    Holds ϖ (rvFibre c) (Sum.elim (Sum.elim a t) u) ↔
      (∀ j, iRV (u j)) ∧ Holds ϖ c.dom (Sum.elim a u) ∧
        Holds ϖ c.graph (Sum.elim (Sum.elim a u) t) := by
  have hdom : Sum.elim (Sum.elim a t) u ∘ Sum.map Sum.inl id = Sum.elim a u := by
    funext i
    cases i <;> rfl
  have hgraph : Sum.elim (Sum.elim a t) u ∘
      Sum.elim (Sum.map Sum.inl id) (Sum.inl ∘ Sum.inr) = Sum.elim (Sum.elim a u) t := by
    funext i
    rcases i with (i | i) | i <;> rfl
  simp only [Section4.rvFibre, holds_inf, holds_relabel, holds_rvSorts, Sum.elim_inr,
    hdom, hgraph, and_assoc]

private theorem holds_vfFibre (A : VFCode (p + 1) q k) (a : Params (p + 1) q → M)
    (x : Fin k → M) (t : Fin A.m → M) :
    Holds ϖ (vfFibre A) (Sum.elim (Sum.elim a x) t) ↔
      (∀ j, iRV (t j)) ∧ Holds ϖ A.dom (Sum.elim a (Sum.elim x t)) := by
  have hdom : Sum.elim (Sum.elim a x) t ∘ (Equiv.sumAssoc _ _ _).symm =
      Sum.elim a (Sum.elim x t) := by
    funext i
    rcases i with i | i | i <;> rfl
  simp only [vfFibre, holds_inf, holds_relabel, holds_rvSorts, Sum.elim_inr, hdom]

-- Treat the distinguished point and the fixed tuple as free parameters for saturation.
private def formulaOverTuple {α : Type} (φ : LRVpt.Formula (α ⊕ Fin k)) :
    LRV.BoundedFormula (Unit ⊕ α) k :=
  (BoundedFormula.constantsVarsEquiv φ).relabel (Equiv.sumAssoc _ _ _).symm

private theorem realize_formulaOverTuple {α : Type} (a : α → M) (x : Fin k → M)
    (φ : LRVpt.Formula (α ⊕ Fin k)) :
    (formulaOverTuple φ).Realize (Sum.elim (fun _ => ϖ) a) x ↔ Holds ϖ φ (Sum.elim a x) := by
  have hargs : Sum.elim (Sum.elim (fun _ : Unit => ϖ) a) (x ∘ Fin.castAdd 0) ∘
      (Equiv.sumAssoc _ _ _).symm = Sum.elim (fun _ : Unit => ϖ) (Sum.elim a x) := by
    funext i
    rcases i with i | i | i <;> rfl
  have htail : x ∘ (Fin.natAdd k : Fin 0 → Fin (k + 0)) = Fin.elim0 := Subsingleton.elim _ _
  rw [formulaOverTuple, BoundedFormula.realize_relabel, hargs, htail]
  exact BoundedFormula.realize_constantsVarsEquiv (M := Pointed M ϖ)
    (φ := φ) (xs := Fin.elim0)

private theorem uniform_fibre_bound {α β : Type} [Finite α] [Finite β] {κ : Cardinal}
    (hsat : Saturated M κ) (hκ : Cardinal.aleph0 < κ)
    (a : α → M) (guard : LRVpt.Formula (α ⊕ Fin k))
    (φ : LRVpt.Formula ((α ⊕ Fin k) ⊕ β))
    (hfin : ∀ x : Fin k → M, Holds ϖ guard (Sum.elim a x) →
      {t | Holds ϖ φ (Sum.elim (Sum.elim a x) t)}.Finite) :
    ∃ n : ℕ, ∀ x : Fin k → M, Holds ϖ guard (Sum.elim a x) →
      Holds ϖ (∼ (hasMore φ n)) (Sum.elim a x) := by
  classical
  let v : Unit ⊕ α → M := Sum.elim (fun _ => ϖ) a
  let bound (n : ℕ) := formulaOverTuple (∼ (hasMore φ n))
  have hsmall : Cardinal.mk (Unit ⊕ α) < κ :=
    (Cardinal.lt_aleph0_of_finite _).trans hκ
  obtain ⟨F, hF, hcover⟩ := hsat.finite_subcover v hsmall (formulaOverTuple guard)
    (Set.range bound) (by
      intro x hx
      let T := {t | Holds ϖ φ (Sum.elim (Sum.elim a x) t)}
      exact ⟨bound T.ncard, Set.mem_range_self _, (realize_formulaOverTuple a x _).mpr
        ((holds_fibreBound φ _ _).mpr ⟨hfin x ((realize_formulaOverTuple a x _).mp hx), le_rfl⟩)⟩)
  choose index hindex using fun f : F => hF f f.property
  refine ⟨Finset.univ.sup index, fun x hx => ?_⟩
  obtain ⟨f, hf, hfx⟩ := hcover x ((realize_formulaOverTuple a x _).mpr hx)
  let f' : F := ⟨f, hf⟩
  have hb : (bound (index f')).Realize v x := hindex f' ▸ hfx
  obtain ⟨hfinite, hn⟩ := (holds_fibreBound φ _ _).mp ((realize_formulaOverTuple a x _).mp hb)
  exact (holds_fibreBound φ _ _).mpr ⟨hfinite, hn.trans (Finset.le_sup (Finset.mem_univ f'))⟩

private theorem presLaw_of_value [M ⊨ Axioms.ACVF] {α : Type}
    (graph : LRVpt.Formula (α ⊕ Fin 1)) (a : α → M) (t : DiamondIntegral.Section2.RV M)
    (ht : ∀ y : M, iRV y → (Holds ϖ graph (Sum.elim a (fun _ => y)) ↔ y = t.val.val)) :
    Holds ϖ (rvMapLaw graph) a := by
  apply (holds_presLaw graph a).mpr
  have hsort := t.val.property
  refine ⟨⟨t.val.val, ⟨hsort, (ht _ hsort).mpr rfl⟩, fun y hy => (ht y hy.1).mp hy.2⟩,
    fun y hy hg => ?_⟩
  rw [(ht y hy).mp hg]
  exact fun he => t.property (Subtype.ext he)

private theorem sumElim_comp_map_id {α β γ X : Type} (b : β → X) (u : γ → X) (f : α → β) :
    Sum.elim b u ∘ Sum.map f id = Sum.elim (b ∘ f) u := by
  funext i
  cases i <;> rfl

-- The family constructors take sorted parameters. Put each coordinate in a slot of its sort.
private theorem exists_sorted_reindex [hM : M ⊨ Axioms.ACVF] (S : PaperBase M)
    (a : Params (p + 1) q → M) (ha : ∀ i, a i ∈ S.base) :
    ∃ (f : Params (p + 1) q → Params (p + 1 + q) (p + 1 + q))
      (b : Params (p + 1 + q) (p + 1 + q) → M),
      IsSorted b ∧ (∀ i, b i ∈ S.base) ∧ b ∘ f = a := by
  classical
  let e : Params (p + 1) q ≃ Fin (p + 1 + q) := finSumFinEquiv
  let f : Params (p + 1) q → Params (p + 1 + q) (p + 1 + q) :=
    fun i => if iVF (a i) then Sum.inl (e i) else Sum.inr (e i)
  let b : Params (p + 1 + q) (p + 1 + q) → M := Sum.elim
    (fun i => if iVF (a (e.symm i)) then a (e.symm i) else iVFZero)
    (fun i => if iVF (a (e.symm i)) then iRVZero else a (e.symm i))
  have hv : iVFZero ∈ S.base := S.base.fun_mem Fn.vfZero Fin.elim0 (fun i => i.elim0)
  have hr : iRVZero ∈ S.base := S.base.fun_mem Fn.rvZero Fin.elim0 (fun i => i.elim0)
  refine ⟨f, b, ⟨fun i => ?_, fun i => ?_⟩, ?_, ?_⟩
  · change iVF (if iVF (a (e.symm i)) then a (e.symm i) else iVFZero)
    split_ifs with hi
    · exact hi
    · exact vf_zero_mem hM
  · change iRV (if iVF (a (e.symm i)) then iRVZero else a (e.symm i))
    split_ifs with hi
    · exact rv_zero_mem hM
    · exact (TypedModelMap.sort_cover _).resolve_left hi
  · rintro (i | i)
    · change (if iVF (a (e.symm i)) then a (e.symm i) else iVFZero) ∈ S.base
      split_ifs
      · exact ha _
      · exact hv
    · change (if iVF (a (e.symm i)) then iRVZero else a (e.symm i)) ∈ S.base
      split_ifs
      · exact hr
      · exact ha _
  · funext i
    by_cases hi : iVF (a i) <;> simp [b, f, hi]

end Validity

/-- In a `κ`-saturated `PointedAmbient` `U`, if `c` realizes an object `W₀` at `a₀`, then
compactness over the finite parameter tuple `(U.ϖ, a₀)` (`< ℵ₀ < U.κ`) yields a uniform fibre
bound `n` such that `rvObjectValid c n` holds at `a₀`. -/
theorem exists_rvObjectValid_of_realizesIn
    (U : PointedAmbient) (ground : GammaParameters.Base (M := U.M))
    (c : RVCode (p + 1) q k) (a₀ : Params (p + 1) q → U.M)
    (W₀ : GammaGroundMeasuredRVObject U.hc ground k)
    (hW₀ : c.RealizesIn U.hc ground U.ϖ a₀ W₀) :
    ∃ n : ℕ, Holds U.ϖ (rvObjectValid c n) a₀ := by
  let raw (w : W₀.underlying.domain) : Fin c.m → U.M :=
    fun j => (w.val (Fin.cast hW₀.arity.symm j)).val
  let point (u : Fin c.m → U.M) (hu : ∀ j, iRV (u j))
      (hd : Holds U.ϖ c.dom (Sum.elim a₀ u)) : W₀.underlying.domain :=
    ⟨fun j => ⟨u (Fin.cast hW₀.arity j), hu _⟩,
      (hW₀.dom (fun j => ⟨u j, hu j⟩)).mpr hd⟩
  have hraw (u : Fin c.m → U.M) (hu : ∀ j, iRV (u j))
      (hd : Holds U.ϖ c.dom (Sum.elim a₀ u)) : raw (point u hu hd) = u := by
    funext j
    change u (Fin.cast hW₀.arity (Fin.cast hW₀.arity.symm j)) = u j
    rw [Fin.cast_cast]
    rfl
  obtain ⟨n, hn⟩ := uniform_fibre_bound (ϖ := U.ϖ) U.saturated U.uncountable a₀
    (rvSorts (Sum.inr : Fin k → Params (p + 1) q ⊕ Fin k)) (Section4.rvFibre c) (by
      intro t ht
      have hsort : ∀ i, iRV (t i) := (holds_rvSorts Sum.inr (Sum.elim a₀ t)).mp ht
      let b : GammaGroundDefSet.univ U.hc ground (SpecialTransformations.Section4.rawRVSpace k) :=
        ⟨fun i => ⟨t i, hsort i⟩, Set.mem_univ _⟩
      refine ((W₀.underlying.finite b).image raw).subset ?_
      intro u hu
      obtain ⟨hus, hud, hug⟩ := (holds_rvFibre c a₀ t u).mp hu
      let w := point u hus hud
      rw [← hraw u hus hud] at hug
      refine ⟨w, ?_, hraw u hus hud⟩
      apply Subtype.ext
      funext i
      exact Subtype.ext (congrFun ((hW₀.graph w t hsort).mp hug) i).symm)
  refine ⟨n, (holds_rvObjectValid c n a₀).mpr ⟨?_, fun t ht => hn t ((holds_rvSorts _ _).mpr ht)⟩⟩
  intro u hu hd
  let w := point u hu hd
  have hw : raw w = u := hraw u hu hd
  refine ⟨(holds_rvMapLaw c.graph (Sum.elim a₀ u)).mpr ?_, ?_⟩
  · let v : Fin k → U.M := fun i => ((W₀.underlying.volume w).val i).val
    have hv : ∀ i, iRV (v i) := fun i => ((W₀.underlying.volume w).val i).property
    have hg (t : Fin k → U.M) (ht : ∀ i, iRV (t i)) :
        Holds U.ϖ c.graph (Sum.elim (Sum.elim a₀ u) t) ↔ t = v := by
      rw [← hw]
      exact hW₀.graph w t ht
    refine ⟨⟨v, ⟨hv, (hg v hv).mpr rfl⟩, fun t ht => (hg t ht.1).mp ht.2⟩, ?_⟩
    intro t ht hg' i
    rw [(hg t ht).mp hg']
    exact W₀.underlying.nonzero w i
  · intro j
    obtain ⟨_, hp, _⟩ := hW₀.form w
    obtain ⟨t, ht, _⟩ := hp j
    rw [← hw]
    exact presLaw_of_value _ _ t ht

/-- Over any `PaperBase` `S` containing `ϖ` and `a`, `Holds ϖ (rvObjectValid c n) a` constructs a
measured RV object `W` over `S` realized by `c` at `a`. -/
theorem exists_realizesIn_of_rvObjectValid
    {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M)
    (ϖ : M) (hϖ : ϖ ∈ S.base)
    (c : RVCode (p + 1) q k) (a : Params (p + 1) q → M) (ha : ∀ i, a i ∈ S.base)
    {n : ℕ} (hvalid : Holds ϖ (rvObjectValid c n) a) :
    ∃ W : GammaGroundMeasuredRVObject hc S.toGammaGroundContext.base k,
      c.RealizesIn hc S.toGammaGroundContext.base ϖ a W := by
  obtain ⟨f, b, hsort, hmem, hba⟩ := exists_sorted_reindex S a ha
  let B := (rvObjectValid c n).relabel f
  let g : Params (p + 1) q ⊕ Fin c.m → Params (p + 1 + q) (p + 1 + q) ⊕ Fin c.m :=
    Sum.map f id
  let D : RVCode (p + 1 + q) (p + 1 + q) k :=
    ⟨c.m, B.relabel Sum.inl ⊓ c.dom.relabel g, c.graph.relabel (Sum.map g id), c.form.relabel g⟩
  have hdom (s : Params (p + 1 + q) (p + 1 + q) → M) (u : Fin c.m → M) :
      Holds ϖ D.dom (Sum.elim s u) ↔ Holds ϖ B s ∧ Holds ϖ c.dom (Sum.elim (s ∘ f) u) := by
    simp only [D, g, holds_inf, holds_relabel, Sum.elim_comp_inl, sumElim_comp_map_id]
  have hb : Holds ϖ B b := (holds_relabel _ _ _).mpr (hba.symm ▸ hvalid)
  have hfam : D.IsFamily B ϖ := by
    intro s _
    refine ⟨fun u _ hd => ((hdom s u).mp hd).1, fun hs => ?_⟩
    obtain ⟨hlaws, hbound⟩ := (holds_rvObjectValid c n (s ∘ f)).mp ((holds_relabel _ _ _).mp hs)
    refine ⟨?_, ?_, ?_⟩
    · intro u hu hd
      simpa only [D, g, holds_relabel, sumElim_comp_map_id] using
        (holds_rvMapLaw c.graph _).mp (hlaws u hu ((hdom s u).mp hd).2).1
    · intro t ht
      have hfin := ((holds_fibreBound (Section4.rvFibre c) n _).mp (hbound t ht)).1
      refine hfin.subset ?_
      rintro u ⟨hu, hd, hg⟩
      exact (holds_rvFibre c (s ∘ f) t u).mpr ⟨hu, ((hdom s u).mp hd).2, by
        simpa only [D, g, holds_relabel, sumElim_comp_map_id] using hg⟩
    · intro j u hu hd
      simpa only [D, g, FormCode.relabel, PresCode.relabel, holds_relabel, sumElim_comp_map_id] using
        (holds_presLaw (c.form.pres j).graph _).mp ((hlaws u hu ((hdom s u).mp hd).2).2 j)
  obtain ⟨W, hW⟩ := D.exists_realizesIn hc S ϖ hϖ B hfam b hsort hmem hb
  refine ⟨W, ⟨hW.arity, ?_, ?_, ?_⟩⟩
  · intro u
    simpa only [hdom, hb, true_and, hba] using hW.dom u
  · intro w t ht
    simpa only [D, g, holds_relabel, sumElim_comp_map_id, hba] using hW.graph w t ht
  · intro w
    simpa only [D, g, FormCode.relabel, PresCode.relabel, holds_relabel, sumElim_comp_map_id, hba]
      using hW.form w

/-- Pushing `rvObjectValid` across `SamePointedType` transfers `RVCode` realizability from `a₀` in
`U.M` to `a` in `R.S.base`. -/
theorem rvCode_realizes_of_samePointedType
    (U : PointedAmbient) (ground : GammaParameters.Base (M := U.M))
    (R : HenRealization) (c : RVCode (p + 1) q k)
    (a₀ : Params (p + 1) q → U.M) (a : Params (p + 1) q → R.M)
    (ha : ∀ i, a i ∈ R.S.base) (htype : SamePointedType U.ϖ a₀ R.ϖ a)
    (W₀ : GammaGroundMeasuredRVObject U.hc ground k)
    (hW₀ : c.RealizesIn U.hc ground U.ϖ a₀ W₀) :
    ∃ W : RVCode.Obj R k, c.Realizes R a W := by
  obtain ⟨n, hn⟩ := exists_rvObjectValid_of_realizesIn U ground c a₀ W₀ hW₀
  exact exists_realizesIn_of_rvObjectValid R.hc R.S R.ϖ R.mem c a ha ((htype _).mp hn)

/-- In a `κ`-saturated `PointedAmbient` `U`, if `A` realizes an object `W₀` at `a₀`, then
compactness over `(U.ϖ, a₀)` yields a uniform RV-fibre bound `n` such that `vfObjectValid A n`
holds at `a₀`. -/
theorem exists_vfObjectValid_of_realizesIn
    (U : PointedAmbient) (ground : GammaParameters.Base (M := U.M))
    (A : VFCode (p + 1) q k) (a₀ : Params (p + 1) q → U.M)
    (W₀ : GammaGroundMeasuredVFData U.hc ground k)
    (hW₀ : A.RealizesIn U.hc ground U.ϖ a₀ W₀) :
    ∃ n : ℕ, Holds U.ϖ (vfObjectValid A n) a₀ := by
  let raw (t : Fin W₀.arity → CanonicalRV.RVSort U.M) : Fin A.m → U.M :=
    fun j => (t (Fin.cast hW₀.arity.symm j)).val
  let label (t : Fin A.m → U.M) (ht : ∀ j, iRV (t j)) :
      Fin W₀.arity → CanonicalRV.RVSort U.M := fun j => ⟨t (Fin.cast hW₀.arity j), ht _⟩
  have hraw (t : Fin A.m → U.M) (ht : ∀ j, iRV (t j)) : raw (label t ht) = t := by
    funext j
    change t (Fin.cast hW₀.arity (Fin.cast hW₀.arity.symm j)) = t j
    rw [Fin.cast_cast]
    rfl
  obtain ⟨n, hn⟩ := uniform_fibre_bound (ϖ := U.ϖ) U.saturated U.uncountable a₀
    (vfSorts Sum.inr) (vfFibre A) (by
      intro x hx
      let v : Fin k → DiamondIntegral.Section2.VF U.M :=
        fun i => ⟨x i, (holds_vfSorts Sum.inr (Sum.elim a₀ x)).mp hx i⟩
      refine ((W₀.finite v).image raw).subset ?_
      intro t ht
      obtain ⟨hts, htd⟩ := (holds_vfFibre A a₀ x t).mp ht
      exact ⟨label t hts, (hW₀.dom v (fun j => ⟨t j, hts j⟩)).mpr htd, hraw t hts⟩)
  refine ⟨n, (holds_vfObjectValid A n a₀).mpr ⟨?_, fun x hx => hn x ((holds_vfSorts _ _).mpr hx)⟩⟩
  intro x hx hd j
  let v : Fin k → DiamondIntegral.Section2.VF U.M := fun i => ⟨x (Sum.inl i), hx.1 i⟩
  let t : Fin A.m → U.M := x ∘ Sum.inr
  have hsplit : Sum.elim (fun i => (v i).val) t = x := Sum.elim_comp_inl_inr x
  let w : W₀.domain := ⟨(v, label t hx.2),
    (hW₀.dom v (fun j => ⟨t j, hx.2 j⟩)).mpr (hsplit.symm ▸ hd)⟩
  obtain ⟨_, hp, _⟩ := hW₀.form w
  obtain ⟨y, hy, _⟩ := hp j
  have hw : Sum.elim (fun i => (w.val.1 i).val) (raw w.val.2) = x := by
    change Sum.elim (fun i => (v i).val) (raw (label t hx.2)) = x
    rw [hraw, hsplit]
  rw [← hw]
  exact presLaw_of_value _ _ y hy

/-- Over any `PaperBase` `S` containing `ϖ` and `a`, `Holds ϖ (vfObjectValid A n) a` constructs a
measured VF object `W` over `S` realized by `A` at `a`. -/
theorem exists_realizesIn_of_vfObjectValid
    {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M)
    (ϖ : M) (hϖ : ϖ ∈ S.base)
    (A : VFCode (p + 1) q k) (a : Params (p + 1) q → M) (ha : ∀ i, a i ∈ S.base)
    {n : ℕ} (hvalid : Holds ϖ (vfObjectValid A n) a) :
    ∃ W : GammaGroundMeasuredVFData hc S.toGammaGroundContext.base k,
      A.RealizesIn hc S.toGammaGroundContext.base ϖ a W := by
  obtain ⟨f, b, hsort, hmem, hba⟩ := exists_sorted_reindex S a ha
  let B := (vfObjectValid A n).relabel f
  let g : Params (p + 1) q ⊕ (Fin k ⊕ Fin A.m) →
      Params (p + 1 + q) (p + 1 + q) ⊕ (Fin k ⊕ Fin A.m) := Sum.map f id
  let D : VFCode (p + 1 + q) (p + 1 + q) k :=
    ⟨A.m, B.relabel Sum.inl ⊓ A.dom.relabel g, A.form.relabel g⟩
  have hdom (s : Params (p + 1 + q) (p + 1 + q) → M) (x : Fin k ⊕ Fin A.m → M) :
      Holds ϖ D.dom (Sum.elim s x) ↔ Holds ϖ B s ∧ Holds ϖ A.dom (Sum.elim (s ∘ f) x) := by
    simp only [D, g, holds_inf, holds_relabel, Sum.elim_comp_inl, sumElim_comp_map_id]
  have hb : Holds ϖ B b := (holds_relabel _ _ _).mpr (hba.symm ▸ hvalid)
  have hfam : D.IsFamily B ϖ := by
    intro s _
    refine ⟨fun x _ hd => ((hdom s x).mp hd).1, fun hs => ?_⟩
    obtain ⟨hlaws, hbound⟩ := (holds_vfObjectValid A n (s ∘ f)).mp ((holds_relabel _ _ _).mp hs)
    refine ⟨?_, ?_⟩
    · intro x hx
      have hfin := ((holds_fibreBound (vfFibre A) n _).mp (hbound x hx)).1
      refine hfin.subset ?_
      rintro t ⟨ht, hd⟩
      exact (holds_vfFibre A (s ∘ f) x t).mpr ⟨ht, ((hdom s _).mp hd).2⟩
    · intro j x hx hd
      simpa only [D, g, FormCode.relabel, PresCode.relabel, holds_relabel, sumElim_comp_map_id] using
        (holds_presLaw (A.form.pres j).graph _).mp (hlaws x hx ((hdom s x).mp hd).2 j)
  obtain ⟨W, hW⟩ := D.exists_realizesIn hc S ϖ hϖ B hfam b hsort hmem hb
  refine ⟨W, ⟨hW.arity, ?_, ?_⟩⟩
  · intro x t
    simpa only [hdom, hb, true_and, hba] using hW.dom x t
  · intro w
    simpa only [D, g, FormCode.relabel, PresCode.relabel, holds_relabel, sumElim_comp_map_id, hba]
      using hW.form w

/-- Pushing `vfObjectValid` across `SamePointedType` transfers `VFCode` realizability from `a₀` in
`U.M` to `a` in `R.S.base`. -/
theorem vfCode_realizes_of_samePointedType
    (U : PointedAmbient) (ground : GammaParameters.Base (M := U.M))
    (R : HenRealization) (A : VFCode (p + 1) q k)
    (a₀ : Params (p + 1) q → U.M) (a : Params (p + 1) q → R.M)
    (ha : ∀ i, a i ∈ R.S.base) (htype : SamePointedType U.ϖ a₀ R.ϖ a)
    (W₀ : GammaGroundMeasuredVFData U.hc ground k)
    (hW₀ : A.RealizesIn U.hc ground U.ϖ a₀ W₀) :
    ∃ W : VFCode.Obj R k, A.Realizes R a W := by
  obtain ⟨n, hn⟩ := exists_vfObjectValid_of_realizesIn U ground A a₀ W₀ hW₀
  exact exists_realizesIn_of_vfObjectValid R.hc R.S R.ϖ R.mem A a ha ((htype _).mp hn)

/-! ## Lift realization (`RVCode.lift` realizes `gammaGroundMeasuredObjectLift`) -/

/-- Whenever `c : RVCode (p + 1) q k` realizes `U'` over `ground` at `a`, `c.lift : VFCode (p + 1) q k`
realizes `𝕃 U' = gammaGroundMeasuredObjectLift U'` over `ground` at `a`. -/
theorem realizesIn_lift
    {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {hc : CanonicalStructure.IsCanonical (M := M)}
    {ground : GammaParameters.Base (M := M)} {ϖ : M}
    {c : RVCode (p + 1) q k} {a : Params (p + 1) q → M}
    {U' : GammaGroundMeasuredRVObject hc ground k}
    (hU' : c.RealizesIn hc ground ϖ a U') :
    c.lift.RealizesIn hc ground ϖ a (gammaGroundMeasuredObjectLift U') where
  arity := hU'.arity
  dom x t := by
    change Fin c.m → CanonicalRV.RVSort M at t
    let v : (Params (p + 1) q) ⊕ (Fin k ⊕ Fin c.m) → M :=
      Sum.elim a (Sum.elim (fun i => (x i).val) (fun j => (t j).val))
    change (x, fun j => t (Fin.cast hU'.arity j)) ∈
        (gammaGroundObjectLift U'.underlying).carrier ↔
      (c.lift.dom).Realize (M := Pointed M ϖ) v
    rw [mem_gammaGroundObjectLift]
    dsimp only [RVCode.lift]
    rw [Formula.realize_inf, Formula.realize_relabel]
    unfold Formula.Realize
    rw [BoundedFormula.realize_subst]
    change _ ↔ c.dom.Realize (M := Pointed M ϖ) (v ∘ Sum.map id (fun j => Sum.inr j)) ∧
      c.graph.Realize (M := Pointed M ϖ) _
    have hdom_args : v ∘ Sum.map id (fun j : Fin c.m => (Sum.inr j : Fin k ⊕ Fin c.m)) =
        Sum.elim a (fun j => (t j).val) := by
      funext z
      cases z <;> rfl
    have hsubst_args :
        (fun z => (Sum.elim
          (Sum.elim (fun idx => Term.var (Sum.inl idx))
            (fun j => Term.var (Sum.inr (Sum.inr j))))
          (fun i => RVCode.rvVar (p := p + 1) (q := q) (m := c.m) i) z).realize
            (M := Pointed M ϖ) v) =
          Sum.elim (Sum.elim a (fun j => (t j).val))
            (fun i => ((DiamondIntegral.Section2.tupleRV M x) i).val) := by
      funext z
      rcases z with (idx | j) | i
      · rfl
      · rfl
      · exact Term.realize_functions_apply₁ (L := LRVpt) (M := Pointed M ϖ)
          (f := Sum.inl Fn.rvMap) (t := Term.var (Sum.inr (Sum.inl i))) (v := v)
    rw [hdom_args, hsubst_args]
    have hrv_sort : ∀ i : Fin k, iRV (((DiamondIntegral.Section2.tupleRV M x) i).val) :=
      fun i => ((DiamondIntegral.Section2.tupleRV M x) i).property
    constructor
    · rintro ⟨u, hu, hvol⟩
      have hut : (fun j => (u.val (Fin.cast hU'.arity.symm j)).val) = fun j => (t j).val := by
        funext j
        rw [hu]
        change (t (Fin.cast hU'.arity (Fin.cast hU'.arity.symm j))).val = (t j).val
        rw [Fin.cast_cast]
        rfl
      have hdom : Holds ϖ c.dom (Sum.elim a (fun j => (t j).val)) :=
        (hU'.dom t).mp (hu ▸ u.property)
      have hgr : Holds ϖ c.graph
          (Sum.elim (Sum.elim a (fun j => (t j).val))
            (fun i => ((DiamondIntegral.Section2.tupleRV M x) i).val)) := by
        rw [← hut]
        exact (hU'.graph u _ hrv_sort).mpr (by rw [hvol])
      exact ⟨hdom, hgr⟩
    · rintro ⟨hdom, hgr⟩
      let u : U'.underlying.domain := ⟨fun j => t (Fin.cast hU'.arity j), (hU'.dom t).mpr hdom⟩
      have hut : (fun j => (u.val (Fin.cast hU'.arity.symm j)).val) = fun j => (t j).val := by
        funext j
        change (t (Fin.cast hU'.arity (Fin.cast hU'.arity.symm j))).val = (t j).val
        rw [Fin.cast_cast]
        rfl
      rw [← hut] at hgr
      have hvol_val := (hU'.graph u _ hrv_sort).mp hgr
      refine ⟨u, rfl, ?_⟩
      funext i
      exact Subtype.ext (congrFun hvol_val i).symm
  form q_pt := by
    let w : U'.underlying.domain := gammaGroundObjectLiftLabel U'.underlying q_pt
    obtain ⟨γ, hγ, hval⟩ := hU'.form w
    refine ⟨γ, fun j => ?_, ?_⟩
    · change Fin c.form.r at j
      obtain ⟨t, ht, hpow⟩ := hγ j
      refine ⟨t, fun t' ht' => ?_, hpow⟩
      change ((c.form.pres j).graph.relabel
          (Sum.map (Sum.map id (fun i : Fin c.m => (Sum.inr i : Fin k ⊕ Fin c.m))) id)).Realize
          (M := Pointed M ϖ) _ ↔ t' = t.val.val
      rw [Formula.realize_relabel]
      refine (Iff.of_eq (congrArg ((c.form.pres j).graph.Realize (M := Pointed M ϖ)) ?_)).trans
        (ht t' ht')
      funext z
      rcases z with (z | z) | z <;> rfl
    · exact (gammaGroundMeasuredObjectLift_form U' q_pt).trans hval

/-! ## Algebraic reductions of relations (1), (2), (3) to `GammaGroundMeasuredVFKPlus` equality -/

section Reductions

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M))
  [CharZero (DiamondIntegral.Section2.VF M)]
  {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (DiamondIntegral.Section2.VF M) G]
  (hv : ∀ x y : DiamondIntegral.Section2.VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
  (S : PaperBase M)

/-- Relation (3) in the positive semiring `K₊ μVF[*]` is equivalent to equality in the degree-`k`
positive monoid `K₊ μVF[k]`. -/
theorem vfSemiringClass_eq_iff_vfClass_eq
    (A' D' : GammaGroundMeasuredVFData hc S.toGammaGroundContext.base k) :
    gammaGroundMeasuredVFSemiringClass S.toGammaGroundContext hc hv A' =
      gammaGroundMeasuredVFSemiringClass S.toGammaGroundContext hc hv D' ↔
      gammaGroundMeasuredVFClass S.uncountable.le S.saturated S.small hv A' =
        gammaGroundMeasuredVFClass S.uncountable.le S.saturated S.small hv D' := by
  let C := S.toGammaGroundContext
  simp only [← gammaGroundMeasuredVFKPlusToSemiring_class]
  exact (gammaGroundMeasuredVFKPlusToSemiring_injective
    (completedGammaGroundMeasuredLiftInput C hc hv)
    (completedGammaGroundDegreeMeasuredLiftInput C hc hv) k).eq_iff

/-- Relation (1) (`μI_sp`-congruence in degree `k`) is equivalent to equality of the lifted
measured VF classes `[𝕃 U'] = [𝕃 V']` in `K₊ μVF[k]`. -/
theorem fixedSpecialCongruence_iff_lift_vfClass_eq
    (U' V' : GammaGroundMeasuredRVObject hc S.toGammaGroundContext.base k) :
    gammaGroundMeasuredRVFixedSpecialCongruence S.toGammaGroundContext hc k
      (gammaGroundMeasuredRVClass U') (gammaGroundMeasuredRVClass V') ↔
      gammaGroundMeasuredVFClass S.uncountable.le S.saturated S.small hv
        (gammaGroundMeasuredObjectLift U') =
        gammaGroundMeasuredVFClass S.uncountable.le S.saturated S.small hv
          (gammaGroundMeasuredObjectLift V') := by
  let C := S.toGammaGroundContext
  let H := completedGammaGroundDegreeMeasuredLiftInput C hc hv
  rw [H.kernel k]
  change H.lift k (gammaGroundMeasuredRVClass U') = H.lift k (gammaGroundMeasuredRVClass V') ↔ _
  rw [H.lift_class, H.lift_class]

/-- Relation (2) (`∫₊^μ [A'] = [U'] / μI_sp`) is equivalent to `[A'] = [𝕃 U']` in `K₊ μVF[k]`. -/
theorem positiveIntegral_eq_iff_lift_vfClass_eq
    (A' : GammaGroundMeasuredVFData hc S.toGammaGroundContext.base k)
    (U' : GammaGroundMeasuredRVObject hc S.toGammaGroundContext.base k) :
    gammaGroundMeasuredPositiveIntegral
        (completedGammaGroundMeasuredLiftInput S.toGammaGroundContext hc hv)
        (gammaGroundMeasuredVFSemiringClass S.toGammaGroundContext hc hv A') =
      (gammaGroundMeasuredRVSpecialCongruence hc S.toGammaGroundContext.base).mk'
        (gammaGroundMeasuredRVSemiringClass U') ↔
      gammaGroundMeasuredVFClass S.uncountable.le S.saturated S.small hv A' =
        gammaGroundMeasuredVFClass S.uncountable.le S.saturated S.small hv
          (gammaGroundMeasuredObjectLift U') := by
  let C := S.toGammaGroundContext
  let H := completedGammaGroundMeasuredLiftInput C hc hv
  exact (gammaGroundMeasuredPositiveIntegral_characterization H A' U').trans
    (vfSemiringClass_eq_iff_vfClass_eq hc hv S A' (gammaGroundMeasuredObjectLift U'))

end Reductions

end SpecializingHK.PaperI.Section6
