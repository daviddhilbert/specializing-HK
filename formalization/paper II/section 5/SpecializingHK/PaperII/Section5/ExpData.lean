import SpecializingHK.PaperII.Section5.Statements
import SpecializingHK.PaperI.Section2.Bridge
import SpecializingHK.PaperI.Section2.DivisibleHull
import «section 3».GammaMeasuredVFProductArrows
import «section 3».GammaGroundFiniteTopForms
import Integration7.NonzeroScalarRVMaps

/-!
# Paper II, Section 5: exponential data (Definition 5.1, Example 5.3, and `𝐃_{a,γ}`)

This module proves:
* `def51Shift`: existence and boundedness of `𝐄[c]` over every base `𝕋 ⊇ 𝕊` containing `c`
  (Definition 5.1);
* `stableBaseChange`: a combination stably negligible over `𝕊` is stably negligible over every
  larger base `𝕋 ⊇ 𝕊` (the sentence after Definition 5.1);
* `exam53_2`: existence and negligibility of `𝐄⁺ = (A × 𝒪, ω, ξ + z)` (Example 5.3 (2));
* `bernDatum`: `𝐃_{a,γ} = (Y_γ, vv ∘ G, a · y)` is a bounded exponential datum (text before (5.2));
* `exam53_1`: an essential bijection preserving volume and `ξ` modulo `𝔪` outside a small set
  restricts to an isomorphism `𝐄[c] ≅ 𝐄'[c]` and makes `𝐄 - 𝐄'` negligible (Example 5.3 (1)).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open IntegrationInACVF.Section7
open DiamondIntegral.Section3
open DiamondIntegral.Section2 (VF vfValue)

namespace SpecializingHK.PaperII.Section5

open SpecializingHK.PaperI
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section5

set_option allowUnsafeReducibility true in
attribute [local reducible] SpecialTransformations.DefinableGeometry.Space.prod
  SpecialTransformations.DefinableGeometry.Space.ofEmbedding
  SpecialTransformations.Section4.rawMixedSpace
  SpecialTransformations.Section4.rawVFSpace SpecialTransformations.Section4.rawRVSpace

/-! ## Valuation, definability, and base-change helpers -/

section Helpers

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

private theorem vfValue_le_iff (x y : VF M) :
    vfValue y ≤ vfValue x ↔
      Values.presentationValuation (M := M) x ≤ Values.presentationValuation (M := M) y :=
  (Values.vf_pred_iff_gamma_le x y).symm.trans (Values.presentation_compatible x y)

private theorem vfValue_add_ge_min (x y : VF M) :
    min (vfValue x) (vfValue y) ≤ vfValue (x + y) := by
  have hle := (Values.presentationValuation (M := M)).map_add x y
  rcases le_total (Values.presentationValuation (M := M) x)
      (Values.presentationValuation (M := M) y) with h | h
  · rw [max_eq_right h] at hle
    exact (min_le_right _ _).trans ((vfValue_le_iff _ _).mpr hle)
  · rw [max_eq_left h] at hle
    exact (min_le_left _ _).trans ((vfValue_le_iff _ _).mpr hle)

private theorem vfValue_neg (x : VF M) : vfValue (-x) = vfValue x := by
  apply le_antisymm
  · exact (vfValue_le_iff x (-x)).mpr (by rw [Valuation.map_neg])
  · exact (vfValue_le_iff (-x) x).mpr (by rw [Valuation.map_neg])

private theorem inO_add {x y : VF M} (hx : InO x) (hy : InO y) : InO (x + y) :=
  (le_min hx hy).trans (vfValue_add_ge_min x y)

private theorem inO_neg {x : VF M} (hx : InO x) : InO (-x) := by
  unfold InO at hx ⊢
  rwa [vfValue_neg]

private theorem inMax_add {x y : VF M} (hx : InMax x) (hy : InMax y) : InMax (x + y) :=
  (lt_min hx hy).trans_le (vfValue_add_ge_min x y)

private theorem inMax_neg {x : VF M} (hx : InMax x) : InMax (-x) := by
  unfold InMax at hx ⊢
  rwa [vfValue_neg]

private theorem inMax_add_iff_right {x y : VF M} (hx : InMax x) :
    InMax (x + y) ↔ InMax y := by
  constructor
  · intro hxy
    have : y = (-x) + (x + y) := by ring
    rw [this]
    exact inMax_add (inMax_neg hx) hxy
  · exact inMax_add hx

private theorem baseChange_gamma {S T : PaperBase M} (hST : S.base ≤ T.base) :
    S.toGammaGroundContext.base.gamma ⊆ T.toGammaGroundContext.base.gamma := by
  rintro γ ⟨t, ht, rfl⟩
  exact ⟨t, hST ht, rfl⟩

private theorem vf_add_mem_base (T : PaperBase M) {x y : VF M}
    (hx : x.val ∈ (T.base : Set M)) (hy : y.val ∈ (T.base : Set M)) :
    (x + y).val ∈ (T.base : Set M) :=
  T.base.fun_mem Fn.vfAdd ![x.val, y.val] (fun i => by fin_cases i <;> assumption)

private theorem vf_neg_mem_base (T : PaperBase M) {x : VF M}
    (hx : x.val ∈ (T.base : Set M)) : (-x).val ∈ (T.base : Set M) :=
  T.base.fun_mem Fn.vfNeg ![x.val] (fun i => by fin_cases i; exact hx)

omit [M ⊨ Axioms.ACVF] in
private theorem definableFun_const_mem {α : Type} {P : Set M} {a : M} (ha : a ∈ P) :
    P.DefinableFun LRV (fun _ : α → M => a) :=
  LRV.definableFun_const α ha

omit [M ⊨ Axioms.ACVF] in
private theorem definableFun_funSym {α : Type} {P : Set M} {k : ℕ} (fn : LRV.Functions k)
    (args : Fin k → (α → M) → M) (hargs : ∀ i, P.DefinableFun LRV (args i)) :
    P.DefinableFun LRV (fun z => Structure.funMap (L := LRV) fn (fun i => args i z)) :=
  (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := M) (L := LRV) fn)).comp
    (fun i => hargs i)

omit [M ⊨ Axioms.ACVF] in
private theorem definableFun_vfAdd {α : Type} {P : Set M} {f g : (α → M) → M}
    (hf : P.DefinableFun LRV f) (hg : P.DefinableFun LRV g) :
    P.DefinableFun LRV (fun z => iVFAdd (f z) (g z)) := by
  have h := definableFun_funSym (P := P) Fn.vfAdd ![f, g] (fun i => by
    fin_cases i
    · exact hf
    · exact hg)
  convert h using 1
  funext z
  exact congrArg (Structure.funMap (L := LRV) Fn.vfAdd) (funext fun i => by fin_cases i <;> rfl)

omit [M ⊨ Axioms.ACVF] in
private theorem definableFun_vfMul {α : Type} {P : Set M} {f g : (α → M) → M}
    (hf : P.DefinableFun LRV f) (hg : P.DefinableFun LRV g) :
    P.DefinableFun LRV (fun z => iVFMul (f z) (g z)) := by
  have h := definableFun_funSym (P := P) Fn.vfMul ![f, g] (fun i => by
    fin_cases i
    · exact hf
    · exact hg)
  convert h using 1
  funext z
  exact congrArg (Structure.funMap (L := LRV) Fn.vfMul) (funext fun i => by fin_cases i <;> rfl)

omit [M ⊨ Axioms.ACVF] in
private theorem definableFun_vfNeg {α : Type} {P : Set M} {f : (α → M) → M}
    (hf : P.DefinableFun LRV f) :
    P.DefinableFun LRV (fun z => iVFNeg (f z)) := by
  have h := definableFun_funSym (P := P) Fn.vfNeg ![f] (fun i => by fin_cases i; exact hf)
  convert h using 1
  funext z
  exact congrArg (Structure.funMap (L := LRV) Fn.vfNeg) (funext fun i => by fin_cases i; rfl)

omit [M ⊨ Axioms.ACVF] in
private theorem definableFun_vfZero {α : Type} (P : Set M) :
    P.DefinableFun LRV (fun _ : α → M => (iVFZero : M)) := by
  have h := definableFun_funSym (α := α) (P := P) Fn.vfZero Fin.elim0 (fun i => i.elim0)
  convert h using 1
  funext z
  exact congrArg (Structure.funMap (L := LRV) Fn.vfZero) (funext fun i => i.elim0)

omit [M ⊨ Axioms.ACVF] in
private theorem definableFun_vfOne {α : Type} (P : Set M) :
    P.DefinableFun LRV (fun _ : α → M => (iVFOne : M)) := by
  have h := definableFun_funSym (α := α) (P := P) Fn.vfOne Fin.elim0 (fun i => i.elim0)
  convert h using 1
  funext z
  exact congrArg (Structure.funMap (L := LRV) Fn.vfOne) (funext fun i => i.elim0)

omit [M ⊨ Axioms.ACVF] in
private theorem definableFun_rvMap {α : Type} {P : Set M} {f : (α → M) → M}
    (hf : P.DefinableFun LRV f) :
    P.DefinableFun LRV (fun z => iRv (f z)) := by
  have h := definableFun_funSym (P := P) Fn.rvMap ![f] (fun i => by fin_cases i; exact hf)
  convert h using 1
  funext z
  exact congrArg (Structure.funMap (L := LRV) Fn.rvMap) (funext fun i => by fin_cases i; rfl)

omit [M ⊨ Axioms.ACVF] in
private theorem definableFun_rvInv {α : Type} {P : Set M} {f : (α → M) → M}
    (hf : P.DefinableFun LRV f) :
    P.DefinableFun LRV (fun z => iRVInvFn (f z)) := by
  have h := definableFun_funSym (P := P) Fn.rvInv ![f] (fun i => by fin_cases i; exact hf)
  convert h using 1
  funext z
  exact congrArg (Structure.funMap (L := LRV) Fn.rvInv) (funext fun i => by fin_cases i; rfl)

omit [M ⊨ Axioms.ACVF] in
private theorem definableFun_rvOne {α : Type} (P : Set M) :
    P.DefinableFun LRV (fun _ : α → M => (iRVOne : M)) := by
  have h := definableFun_funSym (α := α) (P := P) Fn.rvOne Fin.elim0 (fun i => i.elim0)
  convert h using 1
  funext z
  exact congrArg (Structure.funMap (L := LRV) Fn.rvOne) (funext fun i => i.elim0)

omit [M ⊨ Axioms.ACVF] in
private theorem definable_rvLe {α : Type} {P : Set M} {f g : (α → M) → M}
    (hf : P.DefinableFun LRV f) (hg : P.DefinableFun LRV g) :
    P.Definable LRV {z | iLe (f z) (g z)} := by
  have hrel : (∅ : Set M).Definable LRV {w : Fin 2 → M | iLe (w 0) (w 1)} := by
    refine Set.empty_definable_iff.mpr
      ⟨Relations.formula₂ (L := LRV) Rel.rvLe (Term.var 0) (Term.var 1), ?_⟩
    ext w
    exact (Formula.realize_rel₂ (L := LRV) (R := Rel.rvLe)
      (t₁ := Term.var 0) (t₂ := Term.var 1) (v := w)).symm
  let h : (α → M) → Fin 2 → M := fun z i => Fin.cases (f z) (fun _ => g z) i
  have hh : P.DefinableMap LRV h := by
    intro i; fin_cases i
    · exact hf
    · exact hg
  have hpre := (hrel.mono (Set.empty_subset P)).preimage_map hh
  convert hpre using 1
  ext z
  rfl

private theorem inMax_iff_not_iLe (a : VF M) :
    InMax a ↔ ¬ iLe (iRv a.val) iRVOne := by
  let t := DiamondIntegral.Section2.rv M a
  have h : iLe (iRv a.val) iRVOne ↔ vfValue a ≤ (1 : Section2.Γ M).val := by
    change iLe t.val iRVOne ↔ Values.vrv t ≤ (1 : Section2.Γ M).val
    simpa only [RVOperations.one_val, RVOperations.vrv_one, Values.gamma_val_one] using
      (Values.vrv_le_iff t 1).symm
  rw [InMax, h, not_le]

/-- The shifted maximal ideal `{u ∈ VF¹ | u 0 - c ∈ 𝔪}` as a definable set over `𝕋 ∋ c`. -/
private def shiftedMaxSet (hc : CanonicalStructure.IsCanonical (M := M)) (T : PaperBase M)
    (c : VF M) (hcT : c.val ∈ (T.base : Set M)) :
    GammaGroundDefSet hc T.toGammaGroundContext.base (rawVFSpace (M := M) 1) where
  carrier := {u | InMax (u 0 - c)}
  definable := by
    refine (gammaGroundDefinable_iff_real T).mpr ?_
    change (T.base : Set M).Definable LRV ((rawVFSpace (M := M) 1).preimage {u | InMax (u 0 - c)})
    have hdiff : (T.base : Set M).DefinableFun LRV
        (fun z : Fin 1 → M => iVFAdd (z 0) (iVFNeg c.val)) :=
      definableFun_vfAdd (Set.DefinableFun.proj LRV)
        (definableFun_vfNeg (definableFun_const_mem hcT))
    have hcond : (T.base : Set M).Definable LRV
        {z : Fin 1 → M | ¬ iLe (iRv (iVFAdd (z 0) (iVFNeg c.val))) iRVOne} :=
      (definable_rvLe (definableFun_rvMap hdiff) (definableFun_rvOne (T.base : Set M))).compl
    have heq : (rawVFSpace (M := M) 1).preimage {u | InMax (u 0 - c)} =
        (rawVFSpace (M := M) 1).domain ∩
          {z : Fin 1 → M | ¬ iLe (iRv (iVFAdd (z 0) (iVFNeg c.val))) iRVOne} := by
      ext z
      constructor
      · rintro ⟨hz, hu⟩
        refine ⟨hz, ?_⟩
        have hz0 : ((rawVFSpace (M := M) 1).decode ⟨z, hz⟩ 0).val = z 0 :=
          congrFun (vfValues_decode ⟨z, hz⟩) 0
        have hsub : (((rawVFSpace (M := M) 1).decode ⟨z, hz⟩ 0 - c : VF M)).val =
            iVFAdd (z 0) (iVFNeg c.val) := by
          rw [← hz0]; rfl
        change ¬ iLe (iRv (iVFAdd (z 0) (iVFNeg c.val))) iRVOne
        rw [← hsub]
        exact (inMax_iff_not_iLe _).mp hu
      · rintro ⟨hz, hu⟩
        refine ⟨hz, ?_⟩
        have hz0 : ((rawVFSpace (M := M) 1).decode ⟨z, hz⟩ 0).val = z 0 :=
          congrFun (vfValues_decode ⟨z, hz⟩) 0
        have hsub : (((rawVFSpace (M := M) 1).decode ⟨z, hz⟩ 0 - c : VF M)).val =
            iVFAdd (z 0) (iVFNeg c.val) := by
          rw [← hz0]; rfl
        change ¬ iLe (iRv (iVFAdd (z 0) (iVFNeg c.val))) iRVOne at hu
        exact (inMax_iff_not_iLe _).mpr (by rwa [hsub])
    rw [heq]
    exact ((rawVFSpace (M := M) 1).domain_definable.mono (Set.empty_subset _)).inter hcond

/-! ## Equality lemmas for `GammaGroundMeasuredVFData` and base change -/

private theorem gammaGroundDefSet_ext {hc : CanonicalStructure.IsCanonical (M := M)}
    {B : GammaParameters.Base (M := M)} {Q : Space LRV M}
    {A D : GammaGroundDefSet hc B Q} (h : A.carrier = D.carrier) : A = D := by
  cases A; cases D; cases h; rfl

private theorem objBaseChange_product {hc : CanonicalStructure.IsCanonical (M := M)}
    {S T : PaperBase M} (hST : S.base ≤ T.base) {k l : ℕ}
    (A : Obj hc S k) (B : Obj hc S l) :
    objBaseChange hc hST (A.product B) =
      (objBaseChange hc hST A).product (objBaseChange hc hST B) := by
  unfold objBaseChange GammaGroundMeasuredVFData.monoBase GammaGroundMeasuredVFData.product
  congr 1

private theorem bddObjBaseChange_product {hc : CanonicalStructure.IsCanonical (M := M)}
    {S T : PaperBase M} (hST : S.base ≤ T.base) {k l : ℕ}
    (A : BddObj hc S k) (B : BddObj hc S l) :
    bddObjBaseChange hc hST (bddProduct hc S A B) =
      bddProduct hc T (bddObjBaseChange hc hST A) (bddObjBaseChange hc hST B) :=
  Subtype.ext (objBaseChange_product hST A.1 B.1)

private theorem bddObjBaseChange_unit {hc : CanonicalStructure.IsCanonical (M := M)}
    {S T : PaperBase M} (hST : S.base ≤ T.base) :
    bddObjBaseChange hc hST (bddUnit hc S) = bddUnit hc T := by
  apply Subtype.ext
  unfold bddObjBaseChange bddUnit objBaseChange GammaGroundMeasuredVFData.monoBase
    GammaGroundMeasuredVFData.unit
  congr 1

private theorem bddObjBaseChange_M {hc : CanonicalStructure.IsCanonical (M := M)}
    {S T : PaperBase M} (hST : S.base ≤ T.base) :
    bddObjBaseChange hc hST (bddM hc S) = bddM hc T := by
  apply Subtype.ext
  unfold bddObjBaseChange bddM objBaseChange GammaGroundMeasuredVFData.monoBase objM
  congr 1

private theorem bddObjBaseChange_mPow {hc : CanonicalStructure.IsCanonical (M := M)}
    {S T : PaperBase M} (hST : S.base ≤ T.base) (j : ℕ) :
    bddObjBaseChange hc hST (mPow hc S j) = mPow hc T j := by
  induction j with
  | zero => exact bddObjBaseChange_unit hST
  | succ j ih =>
    change bddObjBaseChange hc hST (bddProduct hc S (mPow hc S j) (bddM hc S)) =
      bddProduct hc T (mPow hc T j) (bddM hc T)
    rw [bddObjBaseChange_product, ih, bddObjBaseChange_M]

private theorem isShift_unique {hc : CanonicalStructure.IsCanonical (M := M)}
    {S T : PaperBase M} {hST : S.base ≤ T.base} {k : ℕ} {E : ExpDatum hc S k}
    {c : VF M} {W₁ W₂ : Obj hc T k}
    (h₁ : IsShift hST E c W₁) (h₂ : IsShift hST E c W₂) : W₁ = W₂ := by
  obtain ⟨X₁, hX₁, hc₁, rfl⟩ := h₁
  obtain ⟨X₂, hX₂, hc₂, rfl⟩ := h₂
  have hX : X₁ = X₂ := gammaGroundDefSet_ext (hc₁.trans hc₂.symm)
  subst hX
  rfl

private theorem isShift_baseChange {hc : CanonicalStructure.IsCanonical (M := M)}
    {S T U : PaperBase M} {hST : S.base ≤ T.base} (hTU : T.base ≤ U.base)
    {k : ℕ} {E : ExpDatum hc S k} {c : VF M} {W : Obj hc T k}
    (hW : IsShift hST E c W) :
    IsShift (hST.trans hTU) E c (objBaseChange hc hTU W) := by
  obtain ⟨X, hX, hcX, rfl⟩ := hW
  refine ⟨X.monoBase hTU (baseChange_gamma hTU), hX, hcX, ?_⟩
  rw [objBaseChange, gammaMeasuredVF_monoBase_restrict]
  rfl

private theorem ext_mono {hc : CanonicalStructure.IsCanonical (M := M)}
    {S T : PaperBase M} (hST : S.base ≤ T.base) {n : ℕ} (a : Fin n → VF M) :
    (ext hc S a).base ≤ (ext hc T a).base := by
  intro x hx
  exact definableClosure_mono (Set.union_subset_union hST (Set.Subset.refl _)) hx

private theorem ext_le_of_mem {hc : CanonicalStructure.IsCanonical (M := M)}
    {S T : PaperBase M} (hST : S.base ≤ T.base) {n : ℕ} (a : Fin n → VF M)
    (ha : ∀ i, (a i).val ∈ (T.base : Set M)) :
    (ext hc S a).base ≤ T.base := by
  intro x hx
  apply T.isBase.dclClosed
  refine definableClosure_mono ?_ hx
  rintro y (hy | ⟨i, rfl⟩)
  · exact hST hy
  · exact ha i

private theorem productLeft_val {hc : CanonicalStructure.IsCanonical (M := M)}
    {B : GammaParameters.Base (M := M)} {k l : ℕ}
    (U : GammaGroundMeasuredVFData hc B k) (V : GammaGroundMeasuredVFData hc B l)
    (p : (U.product V).domain) :
    (gammaGroundMeasuredVFProductLeft U V p).val =
      (p.val.1 ∘ Fin.castAdd l, p.val.2 ∘ Fin.castAdd V.arity) := by
  let u := gammaGroundMixedUnpack U.domain V.domain p
  have hpack : (vfAppend u.val.1.1 u.val.2.1, rvAppend u.val.1.2 u.val.2.2) = p.val := by
    have h := (gammaGroundMixedPack U.domain V.domain).toImage.apply_inverse
      ((gammaGroundMixedPack U.domain V.domain).toImage_bijective
        (gammaGroundMixedPack_injective U.domain V.domain)) p
    exact congrArg Subtype.val h
  change u.val.1 = _
  rw [← hpack]
  exact Prod.ext
    (funext fun i => by simp only [Function.comp_apply, vfAppend, Fin.append_left])
    (funext fun i => by simp only [Function.comp_apply, rvAppend, Fin.append_left])

private theorem productRight_val {hc : CanonicalStructure.IsCanonical (M := M)}
    {B : GammaParameters.Base (M := M)} {k l : ℕ}
    (U : GammaGroundMeasuredVFData hc B k) (V : GammaGroundMeasuredVFData hc B l)
    (p : (U.product V).domain) :
    (gammaGroundMeasuredVFProductRight U V p).val =
      (p.val.1 ∘ Fin.natAdd k, p.val.2 ∘ Fin.natAdd U.arity) := by
  let u := gammaGroundMixedUnpack U.domain V.domain p
  have hpack : (vfAppend u.val.1.1 u.val.2.1, rvAppend u.val.1.2 u.val.2.2) = p.val := by
    have h := (gammaGroundMixedPack U.domain V.domain).toImage.apply_inverse
      ((gammaGroundMixedPack U.domain V.domain).toImage_bijective
        (gammaGroundMixedPack_injective U.domain V.domain)) p
    exact congrArg Subtype.val h
  change u.val.2 = _
  rw [← hpack]
  exact Prod.ext
    (funext fun i => by simp only [Function.comp_apply, vfAppend, Fin.append_right])
    (funext fun i => by simp only [Function.comp_apply, rvAppend, Fin.append_right])

private theorem bddKClass_eq_of_iso {hc : CanonicalStructure.IsCanonical (M := M)}
    [CharZero (VF M)] {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
    (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    (T : PaperBase M) {k : ℕ} {A B : BddObj hc T k} (h : BddIso hc hv T A B) :
    bddKClass hc hv T A = bddKClass hc hv T B :=
  congrArg Algebra.GrothendieckAddGroup.of (positiveClass_iso (bddPresentation hc hv T k) h)

private theorem bddIso_prod_left {hc : CanonicalStructure.IsCanonical (M := M)}
    [CharZero (VF M)] {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
    (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    (T : PaperBase M) {j k : ℕ} (Z : BddObj hc T j) {A B : BddObj hc T k}
    (h : BddIso hc hv T A B) :
    BddIso hc hv T (bddProduct hc T Z A) (bddProduct hc T Z B) := by
  obtain ⟨f⟩ := h
  let ctx := T.toGammaGroundContext
  let idZ : GammaGroundMeasuredVFHom ctx.uncountable.le ctx.saturated ctx.small_real hv Z.1 Z.1 :=
    (gammaGroundMeasuredVFGroupoid ctx.uncountable.le ctx.saturated ctx.small_real hv j).id Z.1
  exact ⟨gammaMeasuredVFProductHom ctx.uncountable.le ctx.saturated ctx.small_real hv idZ f⟩

end Helpers

/-! ## Definition 5.1: existence and boundedness of `𝐄[c]` -/

/-- **Definition 5.1, the object `𝐄[c]`**: for every base `𝕋 ⊇ 𝕊` and every `c ∈ VF(𝕋)`,
`𝐄[c]` exists as a bounded object over `𝕋`. -/
theorem def51Shift {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) : Def51Shift hc := by
  intro S T hST k E c hcT
  have hr : S.toGammaGroundContext.base.real ⊆ T.toGammaGroundContext.base.real := hST
  let phaseT : GammaGroundMap (objBaseChange hc hST E.obj.1).domain
      (GammaGroundDefSet.univ hc T.toGammaGroundContext.base (rawVFSpace (M := M) 1)) :=
    E.phase.monoBase hr (baseChange_gamma hST)
  let X := phaseT.preimage (shiftedMaxSet hc T c hcT)
  have hX : X.carrier ⊆ (objBaseChange hc hST E.obj.1).domain.carrier :=
    phaseT.preimage_subset (shiftedMaxSet hc T c hcT)
  have hXeq : X.carrier = E.shiftSet c := by
    ext x
    constructor
    · rintro ⟨a, rfl, ha⟩
      exact ⟨a.property, ha⟩
    · rintro ⟨hx, ha⟩
      exact ⟨⟨x, hx⟩, rfl, ha⟩
  exact ⟨⟨(objBaseChange hc hST E.obj.1).restrict X hX,
      isBounded_restrict hc T (isBounded_baseChange hc hST E.obj.2) X hX⟩,
    X, hX, hXeq, rfl⟩

/-! ## Base change of stable negligibility -/

/-- **After Definition 5.1**: a stably negligible combination over `𝕊` is stably negligible
over every larger base `𝕋 ⊇ 𝕊`. -/
theorem stableBaseChange {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M))
    [CharZero (VF M)] {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
    (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y) :
    StableBaseChange hc hv := by
  intro S r k E n hneg T hST c t ht
  obtain ⟨j, hcond⟩ := hneg c t ht
  refine ⟨j, fun WcT WctT hWcT hWctT => ?_⟩
  let Sct := ext hc S ![c, t]
  let Tct := ext hc T ![c, t]
  have hSTct : Sct.base ≤ Tct.base := ext_mono hST ![c, t]
  have hcS : c.val ∈ (Sct.base : Set M) := S.mem_extend hc (vfTup ![c, t]) (vfTup_iVF ![c, t]) 0
  have htS : t.val ∈ (Sct.base : Set M) := S.mem_extend hc (vfTup ![c, t]) (vfTup_iVF ![c, t]) 1
  have hctS : (c + t).val ∈ (Sct.base : Set M) := vf_add_mem_base Sct hcS htS
  have hExC (i : Fin r) : ∃ W : BddObj hc Sct k,
      IsShift ((le_refl S.base).trans (le_ext hc S ![c, t])) (E i) c W.1 :=
    def51Shift hc S Sct _ (E i) c hcS
  have hExCT (i : Fin r) : ∃ W : BddObj hc Sct k,
      IsShift ((le_refl S.base).trans (le_ext hc S ![c, t])) (E i) (c + t) W.1 :=
    def51Shift hc S Sct _ (E i) (c + t) hctS
  choose WcS hWcS using hExC
  choose WctS hWctS using hExCT
  have heq := congrArg (bddKBaseChange hc hSTct hv (j + k)) (hcond WcS WctS hWcS hWctS)
  simp only [map_sum, map_zsmul] at heq
  have hTermC (i : Fin r) :
      bddKBaseChange hc hSTct hv (j + k)
          (bddKClass hc hv Sct (bddProduct hc Sct (mPow hc Sct j) (WcS i))) =
        bddKClass hc hv Tct (bddProduct hc Tct (mPow hc Tct j) (WcT i)) := by
    rw [bddKBaseChange_class, bddObjBaseChange_product, bddObjBaseChange_mPow]
    congr 2
    exact Subtype.ext (isShift_unique (isShift_baseChange hSTct (hWcS i)) (hWcT i))
  have hTermCT (i : Fin r) :
      bddKBaseChange hc hSTct hv (j + k)
          (bddKClass hc hv Sct (bddProduct hc Sct (mPow hc Sct j) (WctS i))) =
        bddKClass hc hv Tct (bddProduct hc Tct (mPow hc Tct j) (WctT i)) := by
    rw [bddKBaseChange_class, bddObjBaseChange_product, bddObjBaseChange_mPow]
    congr 2
    exact Subtype.ext (isShift_unique (isShift_baseChange hSTct (hWctS i)) (hWctT i))
  calc
    ∑ i, n i • bddKClass hc hv Tct (bddProduct hc Tct (mPow hc Tct j) (WcT i))
        = ∑ i, n i • bddKBaseChange hc hSTct hv (j + k)
            (bddKClass hc hv Sct (bddProduct hc Sct (mPow hc Sct j) (WcS i))) :=
      Finset.sum_congr rfl fun i _ => by rw [hTermC i]
    _ = ∑ i, n i • bddKBaseChange hc hSTct hv (j + k)
          (bddKClass hc hv Sct (bddProduct hc Sct (mPow hc Sct j) (WctS i))) := heq
    _ = ∑ i, n i • bddKClass hc hv Tct (bddProduct hc Tct (mPow hc Tct j) (WctT i)) :=
      Finset.sum_congr rfl fun i _ => by rw [hTermCT i]

/-! ## Example 5.3 (2): `𝐄⁺ = (A × 𝒪, ω, ξ + z)` -/

section Exam53_2

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

private def vfAddPairMap (P : Set M) :
    Map (DefSet.univ ((rawVFSpace (M := M) 1).prod (rawVFSpace (M := M) 1)) P)
      (DefSet.univ (rawVFSpace (M := M) 1) P) :=
  Map.ofCodes (DefSet.univ ((rawVFSpace (M := M) 1).prod (rawVFSpace (M := M) 1)) P)
    (fun p _ => p.1 0 + p.2 0)
    (fun z _ => iVFAdd (z (Sum.inl 0)) (z (Sum.inr 0)))
    (fun _ => definableFun_vfAdd (Set.DefinableFun.proj LRV) (Set.DefinableFun.proj LRV))
    (fun c => by
      obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := c.property
      refine ⟨fun _ => x 0 + y 0, funext fun j => ?_⟩
      fin_cases j
      have hx0 : (x 0).val = c.val (Sum.inl 0) := congrFun hx 0
      have hy0 : (y 0).val = c.val (Sum.inr 0) := congrFun hy 0
      change (x 0 + y 0).val = iVFAdd (c.val (Sum.inl 0)) (c.val (Sum.inr 0))
      rw [← hx0, ← hy0]; rfl)
    (fun c => by
      apply vfValues_injective
      rw [vfValues_decode]
      funext j; fin_cases j
      have hx0 : (((rawVFSpace (M := M) 1).decode ⟨c.val ∘ Sum.inl, c.property.1⟩) 0).val =
          c.val (Sum.inl 0) := congrFun (vfValues_decode ⟨c.val ∘ Sum.inl, c.property.1⟩) 0
      have hy0 : (((rawVFSpace (M := M) 1).decode ⟨c.val ∘ Sum.inr, c.property.2⟩) 0).val =
          c.val (Sum.inr 0) := congrFun (vfValues_decode ⟨c.val ∘ Sum.inr, c.property.2⟩) 0
      change iVFAdd (c.val (Sum.inl 0)) (c.val (Sum.inr 0)) = _
      rw [← hx0, ← hy0]; rfl)

private def shiftLast {k : ℕ} (x : Fin (k + 1) → VF M) (t : VF M) : Fin (k + 1) → VF M :=
  x + (Pi.single (Fin.last k) t : Fin (k + 1) → VF M)

private theorem shiftLast_last {k : ℕ} (x : Fin (k + 1) → VF M) (t : VF M) :
    shiftLast x t (Fin.last k) = x (Fin.last k) + t := by
  simp only [shiftLast, Pi.add_apply, Pi.single_eq_same]

private theorem shiftLast_of_ne {k : ℕ} (x : Fin (k + 1) → VF M) (t : VF M)
    {i : Fin (k + 1)} (hi : i ≠ Fin.last k) :
    shiftLast x t i = x i := by
  simp only [shiftLast, Pi.add_apply, Pi.single_eq_of_ne hi, add_zero]

private theorem shiftLast_castAdd {k : ℕ} (x : Fin (k + 1) → VF M) (t : VF M) (i : Fin k) :
    shiftLast x t (Fin.castAdd 1 i) = x (Fin.castAdd 1 i) :=
  shiftLast_of_ne x t (by intro h; have := congrArg Fin.val h; simp at this; omega)

private theorem shiftLast_add {k : ℕ} (x : Fin (k + 1) → VF M) (t u : VF M) :
    shiftLast (shiftLast x t) u = shiftLast x (t + u) := by
  simp only [shiftLast, add_assoc, Pi.single_add]

private theorem shiftLast_zero {k : ℕ} (x : Fin (k + 1) → VF M) :
    shiftLast x 0 = x := by
  simp only [shiftLast, Pi.single_zero, add_zero]

private def shiftLastVFMap (P : Set M) (k r : ℕ) (t : VF M) (htP : t.val ∈ P) :
    Map (DefSet.univ (rawMixedSpace (M := M) (k + 1) r) P)
      (DefSet.univ (rawMixedSpace (M := M) (k + 1) r) P) :=
  Map.ofCodes (DefSet.univ (rawMixedSpace (M := M) (k + 1) r) P)
    (fun p => (shiftLast p.1 t, p.2))
    (fun z idx => match idx with
      | Sum.inl i => if i = Fin.last k then iVFAdd (z (Sum.inl i)) t.val else z (Sum.inl i)
      | Sum.inr j => z (Sum.inr j))
    (fun idx => by
      cases idx with
      | inl i =>
        by_cases hi : i = Fin.last k
        · simpa only [hi, ite_true] using
            definableFun_vfAdd (Set.DefinableFun.proj (L := LRV) (A := P) (i := Sum.inl i))
              (definableFun_const_mem htP)
        · simpa only [hi, ite_false] using
            Set.DefinableFun.proj (L := LRV) (A := P) (i := Sum.inl i)
      | inr j => exact Set.DefinableFun.proj LRV)
    (fun c => by
      obtain ⟨⟨x, hx⟩, ⟨s, hs⟩⟩ := c.property
      refine ⟨⟨shiftLast x t, funext fun i => ?_⟩, ⟨s, hs⟩⟩
      have hxi : (x i).val = c.val (Sum.inl i) := congrFun hx i
      by_cases hi : i = Fin.last k
      · subst hi
        change (shiftLast x t (Fin.last k)).val =
          if Fin.last k = Fin.last k then iVFAdd (c.val (Sum.inl (Fin.last k))) t.val
          else c.val (Sum.inl (Fin.last k))
        rw [shiftLast_last, ite_eq_left rfl]
        change iVFAdd (x (Fin.last k)).val t.val = iVFAdd (c.val (Sum.inl (Fin.last k))) t.val
        rw [hxi]
      · change (shiftLast x t i).val =
          if i = Fin.last k then iVFAdd (c.val (Sum.inl i)) t.val else c.val (Sum.inl i)
        rw [shiftLast_of_ne x t hi, ite_eq_right hi, hxi])
    (fun c => by
      apply mixedValues_injective
      rw [mixedValues_decode]
      funext idx
      cases idx with
      | inl i =>
        have hxi : (((rawMixedSpace (M := M) (k + 1) r).decode c).1 i).val = c.val (Sum.inl i) :=
          congrFun (mixedValues_decode c) (Sum.inl i)
        by_cases hi : i = Fin.last k
        · subst hi
          change (if Fin.last k = Fin.last k then iVFAdd (c.val (Sum.inl (Fin.last k))) t.val
              else c.val (Sum.inl (Fin.last k))) =
            (shiftLast ((rawMixedSpace (M := M) (k + 1) r).decode c).1 t (Fin.last k)).val
          rw [ite_eq_left rfl, shiftLast_last, ← hxi]
          rfl
        · change (if i = Fin.last k then iVFAdd (c.val (Sum.inl i)) t.val
              else c.val (Sum.inl i)) =
            (shiftLast ((rawMixedSpace (M := M) (k + 1) r).decode c).1 t i).val
          rw [ite_eq_right hi, shiftLast_of_ne _ t hi]
          exact hxi.symm
      | inr j =>
        exact (congrFun (mixedValues_decode c) (Sum.inr j)).symm)

/-- **Example 5.3 (2)** (the cancellation rule): for every exponential datum `𝐄`, the datum
`𝐄⁺ = (A × 𝒪, ω, ξ + z)` exists and is negligible. -/
theorem exam53_2 (hc : CanonicalStructure.IsCanonical (M := M))
    [CharZero (VF M)] {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
    (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y) :
    Exam53_2 hc hv := by
  intro S k E
  constructor
  · let O_bdd : BddObj hc S 1 := ⟨objO hc S, objO_bounded hc S⟩
    let prodObj : BddObj hc S (k + 1) := bddProduct hc S E.obj O_bdd
    let π₁ := gammaGroundMeasuredVFProductLeft E.obj.1 (objO hc S)
    let π₂ := gammaGroundMeasuredVFProductRight E.obj.1 (objO hc S)
    let f₁ : GammaGroundMap prodObj.1.domain
        (GammaGroundDefSet.univ hc S.toGammaGroundContext.base (rawVFSpace (M := M) 1)) :=
      E.phase.comp π₁
    let f₂ : GammaGroundMap prodObj.1.domain
        (GammaGroundDefSet.univ hc S.toGammaGroundContext.base (rawVFSpace (M := M) 1)) :=
      (GammaGroundMap.ofGlobal _ _
        (universalProductFst (rawVFSpace (M := M) 1) (rawRVSpace (M := M) 0) S.base)
        (fun _ => Set.mem_univ _)).comp π₂
    let addM : GammaGroundMap
        ((GammaGroundDefSet.univ hc S.toGammaGroundContext.base (rawVFSpace (M := M) 1)).prod
          (GammaGroundDefSet.univ hc S.toGammaGroundContext.base (rawVFSpace (M := M) 1)))
        (GammaGroundDefSet.univ hc S.toGammaGroundContext.base (rawVFSpace (M := M) 1)) :=
      GammaGroundMap.ofGlobal _ _ (vfAddPairMap (S.base : Set M)) (fun _ => Set.mem_univ _)
    let E' : ExpDatum hc S (k + 1) := ⟨prodObj, addM.comp (f₁.pair f₂)⟩
    refine ⟨E', rfl, rfl, fun p q h1 h2 => ?_⟩
    have hπ₁ : π₁ p = q := by
      apply Subtype.ext
      rw [productLeft_val]
      exact Prod.ext (funext fun i => (h1 i).symm) (funext fun i => (h2 i).symm)
    have hπ₂ : (π₂ p).val.1 0 = p.val.1 (Fin.last k) := by
      rw [productRight_val]
      change p.val.1 (Fin.natAdd k 0) = p.val.1 (Fin.last k)
      congr 1
    change E.ξ (π₁ p) + (π₂ p).val.1 0 = E.ξ q + p.val.1 (Fin.last k)
    rw [hπ₁, hπ₂]
  · intro E' hplus c t ht Wc Wct hWc hWct
    rcases E' with ⟨obj', phase'⟩
    obtain ⟨hobj, h_arity, hξ⟩ := hplus
    dsimp only at hobj
    subst hobj
    let T := ext hc S ![c, t]
    have hST : S.base ≤ T.base := (le_refl S.base).trans (le_ext hc S ![c, t])
    have htT : t.val ∈ (T.base : Set M) := S.mem_extend hc (vfTup ![c, t]) (vfTup_iVF ![c, t]) 1
    have hntT : (-t).val ∈ (T.base : Set M) := vf_neg_mem_base T htT
    obtain ⟨Xc, hXc, hcXc, hWceq⟩ := hWc 0
    obtain ⟨Xct, hXct, hcXct, hWcteq⟩ := hWct 0
    have hMemShift : ∀ (u : VF M) (hu : InO u) (c₁ c₂ : VF M) (hc12 : c₂ = c₁ + u)
        (p : (rawMixedSpace (M := M) (k + 1) (E.obj.1.product (objO hc S)).arity).Carrier),
        p ∈ (ExpDatum.mk (bddProduct hc S E.obj ⟨objO hc S, objO_bounded hc S⟩) phase').shiftSet c₁ →
        (shiftLast p.1 u, p.2) ∈
          (ExpDatum.mk (bddProduct hc S E.obj ⟨objO hc S, objO_bounded hc S⟩) phase').shiftSet c₂ := by
      intro u hu c₁ c₂ hc12 p ⟨hpdom, hpmax⟩
      have hdom' := (mem_gammaGroundMixedProductDomain E.obj.1.domain (objO hc S).domain p).mp hpdom
      have hlast : shiftLast p.1 u (Fin.last k) = p.1 (Fin.last k) + u := shiftLast_last p.1 u
      have hcast (i : Fin k) : shiftLast p.1 u (Fin.castAdd 1 i) = p.1 (Fin.castAdd 1 i) :=
        shiftLast_castAdd p.1 u i
      have hdom2 : (shiftLast p.1 u, p.2) ∈
          (bddProduct hc S E.obj ⟨objO hc S, objO_bounded hc S⟩).1.domain.carrier := by
        refine (mem_gammaGroundMixedProductDomain E.obj.1.domain (objO hc S).domain _).mpr ⟨?_, ?_⟩
        · convert hdom'.1 using 1
          exact Prod.ext (funext hcast) rfl
        · change InO (shiftLast p.1 u (Fin.natAdd k 0))
          have hna : Fin.natAdd k (0 : Fin 1) = Fin.last k := Fin.ext (Nat.add_zero k)
          rw [hna, hlast]
          have ho : InO (p.1 (Fin.last k)) := by
            have := hdom'.2
            change InO (p.1 (Fin.natAdd k 0)) at this
            rwa [hna] at this
          exact inO_add ho hu
      refine ⟨hdom2, ?_⟩
      let q : E.obj.1.domain := ⟨(p.1 ∘ Fin.castAdd 1, p.2 ∘ Fin.castAdd 0), hdom'.1⟩
      have hξ1 := hξ ⟨p, hpdom⟩ q (fun _ => rfl) (fun _ => rfl)
      have hξ2 := hξ ⟨(shiftLast p.1 u, p.2), hdom2⟩ q
        (fun i => (hcast i).symm) (fun _ => rfl)
      rw [hξ2]
      dsimp only
      rw [hlast, hc12]
      have hsub : ExpDatum.ξ E q + (p.1 (Fin.last k) + u) - (c₁ + u) =
          ExpDatum.ξ E q + p.1 (Fin.last k) - c₁ := by ring
      rw [hsub, ← hξ1]
      exact hpmax
    let A0 : Obj hc T (k + 1) := (objBaseChange hc hST (E.obj.1.product (objO hc S))).restrict Xc hXc
    let B0 : Obj hc T (k + 1) := (objBaseChange hc hST (E.obj.1.product (objO hc S))).restrict Xct hXct
    let τ0 : GammaGroundMap A0.domain B0.domain :=
      GammaGroundMap.ofGlobal A0.domain B0.domain
        (shiftLastVFMap (T.base : Set M) k (E.obj.1.product (objO hc S)).arity t htT)
        (fun a => hcXct.symm ▸ hMemShift t ht c (c + t) rfl a.val (hcXc ▸ a.property))
    let σ0 : GammaGroundMap B0.domain A0.domain :=
      GammaGroundMap.ofGlobal B0.domain A0.domain
        (shiftLastVFMap (T.base : Set M) k (E.obj.1.product (objO hc S)).arity (-t) hntT)
        (fun b => hcXc.symm ▸ hMemShift (-t) (inO_neg ht) (c + t) c (by ring) b.val (hcXct ▸ b.property))
    have hτ0_bij : Function.Bijective τ0 := by
      refine Function.bijective_iff_has_inverse.mpr ⟨σ0, fun a => ?_, fun b => ?_⟩
      · apply Subtype.ext
        change (shiftLast (shiftLast a.val.1 t) (-t), a.val.2) = a.val
        refine Prod.ext ?_ rfl
        rw [shiftLast_add, add_neg_cancel, shiftLast_zero]
      · apply Subtype.ext
        change (shiftLast (shiftLast b.val.1 (-t)) t, b.val.2) = b.val
        refine Prod.ext ?_ rfl
        rw [shiftLast_add, neg_add_cancel, shiftLast_zero]
    have hτ0_form (a : A0.domain) :
        gammaGroundFormValue A0.form a = gammaGroundFormValue B0.form (τ0 a) := by
      change gammaGroundFormValue (E.obj.1.product (objO hc S)).form ⟨a.val, hXc a.property⟩ =
        gammaGroundFormValue (E.obj.1.product (objO hc S)).form ⟨(τ0 a).val, hXct (τ0 a).property⟩
      rw [GammaGroundMeasuredVFData.product_form, GammaGroundMeasuredVFData.product_form,
        objO_form, objO_form, mul_one, mul_one]
      congr 1
      apply Subtype.ext
      rw [productLeft_val, productLeft_val]
      refine Prod.ext (funext fun i => ?_) rfl
      exact (shiftLast_castAdd a.val.1 t i).symm
    let ctx := T.toGammaGroundContext
    let e0 := gammaEssentialOfBijection (show GammaGroundBijection A0.domain B0.domain from ⟨τ0, hτ0_bij⟩)
    have hpres : e0.PreservesGeneric Values.vfValueHom
        (gammaGroundMeasuredVFWeight A0) (gammaGroundMeasuredVFWeight B0) := by
      intro p hp
      obtain ⟨_, _, ⟨ρ, hρ⟩, _⟩ := gammaGround_differentiable_of_independent
        ctx.uncountable.le ctx.saturated ctx.small_real hv (GammaGroundMap.id A0.domain) p hp
      let v : Fin (k + 1) → VF M := Pi.single (Fin.last k) t
      have hchart : IsVFChartAt τ0 p (fun x => x + v) := by
        refine ⟨ρ, fun x hx => ?_⟩
        obtain ⟨ha, _⟩ := hρ x hx
        exact ⟨ha, rfl⟩
      have hder : HasVFDerivativeAt (fun x : Fin (k + 1) → VF M => x + v) p.val.1 LinearMap.id :=
        hasVFDerivativeAt_affine
          (LinearMap.id : (Fin (k + 1) → VF M) →ₗ[VF M] (Fin (k + 1) → VF M)) v p.val.1
      refine ⟨1, ⟨_, hchart, ?_⟩, ?_⟩
      · simpa only [LinearMap.toMatrix'_id, Matrix.det_one] using hder.hasJacobianAt
      · simp only [map_one, mul_one]
        exact congrArg Subtype.val (hτ0_form p)
    have hiso0 : Nonempty (GammaGroundMeasuredVFHom ctx.uncountable.le ctx.saturated ctx.small_real hv A0 B0) :=
      ⟨gammaMeasuredHomOfGenericEssential ctx.uncountable.le ctx.saturated ctx.small_real hv e0 hpres⟩
    have hiso : BddIso hc hv T (Wc 0) (Wct 0) := by
      change Nonempty (GammaGroundMeasuredVFHom ctx.uncountable.le ctx.saturated ctx.small_real hv
        (Wc 0).1 (Wct 0).1)
      rw [hWceq, hWcteq]
      exact hiso0
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, one_zsmul]
    exact bddKClass_eq_of_iso hv T (bddIso_prod_left hv T (mPow hc T 0) hiso)

end Exam53_2

/-! ## The exponential data `𝐃_{a,γ}` -/

section BernDatum

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

private def rawPow (a : M) : ℕ → M
  | 0 => iVFOne
  | k + 1 => iVFMul (rawPow a k) a

private def rawProd : List M → M
  | [] => iVFOne
  | a :: l => iVFMul a (rawProd l)

private def rawSum : List M → M
  | [] => iVFZero
  | a :: l => iVFAdd a (rawSum l)

private theorem rawPow_val (a : VF M) (k : ℕ) : rawPow a.val k = (a ^ k).val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change iVFMul (rawPow a.val k) a.val = (a ^ k * a).val
    rw [ih]; rfl

private theorem rawProd_val (l : List (VF M)) : rawProd (l.map Subtype.val) = l.prod.val := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change iVFMul a.val (rawProd (l.map Subtype.val)) = (a * l.prod).val
    rw [ih]; rfl

private theorem rawSum_val (l : List (VF M)) : rawSum (l.map Subtype.val) = l.sum.val := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change iVFAdd a.val (rawSum (l.map Subtype.val)) = (a + l.sum).val
    rw [ih]; rfl

omit [M ⊨ Axioms.ACVF] in
private theorem definableFun_rawPow {α : Type} {P : Set M} {f : (α → M) → M}
    (hf : P.DefinableFun LRV f) (k : ℕ) :
    P.DefinableFun LRV (fun z => rawPow (f z) k) := by
  induction k with
  | zero => exact definableFun_vfOne P
  | succ k ih => exact definableFun_vfMul ih hf

omit [M ⊨ Axioms.ACVF] in
private theorem definableFun_rawProd {α ι : Type} {P : Set M} (l : List ι)
    (f : ι → (α → M) → M) (hf : ∀ i ∈ l, P.DefinableFun LRV (f i)) :
    P.DefinableFun LRV (fun z => rawProd (l.map fun i => f i z)) := by
  induction l with
  | nil => exact definableFun_vfOne P
  | cons a l ih =>
    exact definableFun_vfMul (hf a List.mem_cons_self)
      (ih (fun i hi => hf i (List.mem_cons_of_mem a hi)))

omit [M ⊨ Axioms.ACVF] in
private theorem definableFun_rawSum {α ι : Type} {P : Set M} (l : List ι)
    (f : ι → (α → M) → M) (hf : ∀ i ∈ l, P.DefinableFun LRV (f i)) :
    P.DefinableFun LRV (fun z => rawSum (l.map fun i => f i z)) := by
  induction l with
  | nil => exact definableFun_vfZero P
  | cons a l ih =>
    exact definableFun_vfAdd (hf a List.mem_cons_self)
      (ih (fun i hi => hf i (List.mem_cons_of_mem a hi)))

private theorem polyEval_raw_eq {n : ℕ} (G : MvPolynomial (Fin n) (VF M)) (y : Fin n → VF M) :
    rawSum (G.support.toList.map fun d =>
        iVFMul (G.coeff d).val (rawProd ((List.finRange n).map fun i => rawPow (y i).val (d i)))) =
      (MvPolynomial.eval y G).val := by
  have hterm (d : Fin n →₀ ℕ) :
      iVFMul (G.coeff d).val (rawProd ((List.finRange n).map fun i => rawPow (y i).val (d i))) =
        (G.coeff d * ∏ i : Fin n, y i ^ d i).val := by
    have hprod : rawProd ((List.finRange n).map fun i => rawPow (y i).val (d i)) =
        (∏ i : Fin n, y i ^ d i).val := by
      have hm : ((List.finRange n).map fun i => rawPow (y i).val (d i)) =
          ((List.finRange n).map fun i => y i ^ d i).map Subtype.val := by
        rw [List.map_map]
        exact List.map_congr_left fun i _ => rawPow_val (y i) (d i)
      rw [hm, rawProd_val]
      congr 1
    rw [hprod]; rfl
  have hm : (G.support.toList.map fun d =>
        iVFMul (G.coeff d).val (rawProd ((List.finRange n).map fun i => rawPow (y i).val (d i)))) =
      (G.support.toList.map fun d => G.coeff d * ∏ i : Fin n, y i ^ d i).map Subtype.val := by
    rw [List.map_map]
    exact List.map_congr_left fun d _ => hterm d
  rw [hm, rawSum_val]
  congr 1
  rw [MvPolynomial.eval_eq']
  have hsum : (G.support.toList.map fun d => G.coeff d * ∏ i : Fin n, y i ^ d i).sum =
      ∑ d ∈ G.support, G.coeff d * ∏ i : Fin n, y i ^ d i := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  exact hsum

private def polyEvalMap (hc : CanonicalStructure.IsCanonical (M := M))
    (T : PaperBase M) {n : ℕ} (G : MvPolynomial (Fin n) (VF M)) (hGT : CoeffsIn T G) :
    GammaGroundMap
      (GammaGroundDefSet.univ hc T.toGammaGroundContext.base (rawMixedSpace (M := M) n 0))
      (GammaGroundDefSet.univ hc T.toGammaGroundContext.base (rawVFSpace (M := M) 1)) :=
  GammaGroundMap.ofGlobal _ _
    (Map.ofCodes (DefSet.univ (rawMixedSpace (M := M) n 0) (T.base : Set M))
      (fun p _ => MvPolynomial.eval p.1 G)
      (fun z _ => rawSum (G.support.toList.map fun d =>
        iVFMul (G.coeff d).val
          (rawProd ((List.finRange n).map fun i => rawPow (z (Sum.inl i)) (d i)))))
      (fun _ => definableFun_rawSum G.support.toList _ (fun d _ =>
        definableFun_vfMul (definableFun_const_mem (hGT d))
          (definableFun_rawProd (List.finRange n) _ (fun i _ =>
            definableFun_rawPow (Set.DefinableFun.proj LRV) (d i)))))
      (fun c => by
        obtain ⟨⟨y, hy⟩, _⟩ := c.property
        refine ⟨fun _ => MvPolynomial.eval y G, funext fun j => ?_⟩
        fin_cases j
        change (MvPolynomial.eval y G).val = _
        rw [← polyEval_raw_eq G y]
        congr 1
        refine List.map_congr_left fun d _ => ?_
        congr 2
        refine List.map_congr_left fun i _ => ?_
        have hyi : (y i).val = c.val (Sum.inl i) := congrFun hy i
        rw [hyi])
      (fun c => by
        apply vfValues_injective
        rw [vfValues_decode]
        funext j; fin_cases j
        let y := ((rawMixedSpace (M := M) n 0).decode c).1
        have hy (i : Fin n) : (y i).val = c.val (Sum.inl i) :=
          congrFun (mixedValues_decode c) (Sum.inl i)
        change rawSum _ = (MvPolynomial.eval y G).val
        rw [← polyEval_raw_eq G y]
        congr 1
        refine List.map_congr_left fun d _ => ?_
        congr 2
        refine List.map_congr_left fun i _ => ?_
        rw [hy i]))
    (fun _ => Set.mem_univ _)

private theorem dotVF_raw_eq {n : ℕ} (a y : Fin n → VF M) :
    rawSum ((List.finRange n).map fun i => iVFMul (a i).val (y i).val) = (dotVF a y).val := by
  have hm : ((List.finRange n).map fun i => iVFMul (a i).val (y i).val) =
      ((List.finRange n).map fun i => a i * y i).map Subtype.val := by
    rw [List.map_map]
    exact List.map_congr_left fun _ _ => rfl
  rw [hm, rawSum_val]
  congr 1

private def dotMap (hc : CanonicalStructure.IsCanonical (M := M))
    (T : PaperBase M) {n : ℕ} (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (T.base : Set M)) :
    GammaGroundMap
      (GammaGroundDefSet.univ hc T.toGammaGroundContext.base (rawMixedSpace (M := M) n 0))
      (GammaGroundDefSet.univ hc T.toGammaGroundContext.base (rawVFSpace (M := M) 1)) :=
  GammaGroundMap.ofGlobal _ _
    (Map.ofCodes (DefSet.univ (rawMixedSpace (M := M) n 0) (T.base : Set M))
      (fun p _ => dotVF a p.1)
      (fun z _ => rawSum ((List.finRange n).map fun i => iVFMul (a i).val (z (Sum.inl i))))
      (fun _ => definableFun_rawSum (List.finRange n) _ (fun i _ =>
        definableFun_vfMul (definableFun_const_mem (ha i)) (Set.DefinableFun.proj LRV)))
      (fun c => by
        obtain ⟨⟨y, hy⟩, _⟩ := c.property
        refine ⟨fun _ => dotVF a y, funext fun j => ?_⟩
        fin_cases j
        change (dotVF a y).val = _
        rw [← dotVF_raw_eq a y]
        congr 1
        refine List.map_congr_left fun i _ => ?_
        have hyi : (y i).val = c.val (Sum.inl i) := congrFun hy i
        rw [hyi])
      (fun c => by
        apply vfValues_injective
        rw [vfValues_decode]
        funext j; fin_cases j
        let y := ((rawMixedSpace (M := M) n 0).decode c).1
        have hy (i : Fin n) : (y i).val = c.val (Sum.inl i) :=
          congrFun (mixedValues_decode c) (Sum.inl i)
        change rawSum _ = (dotVF a y).val
        rw [← dotVF_raw_eq a y]
        congr 1
        refine List.map_congr_left fun i _ => ?_
        rw [hy i]))
    (fun _ => Set.mem_univ _)

private def coordLowerBoundSet (hc : CanonicalStructure.IsCanonical (M := M))
    (T : PaperBase M) {n : ℕ} (γ : Section2.Γ M)
    (hγDef : GammaGroundDefinable hc T.toGammaGroundContext.base (volumeGammaSpace hc) {γ})
    (i : Fin n) :
    GammaGroundDefSet hc T.toGammaGroundContext.base (rawMixedSpace (M := M) n 0) := by
  let P := rawMixedSpace (M := M) n 0
  let Q := volumeGammaSpace hc
  let jQ : Q.Index := (0 : Fin 1)
  let R : Set (P.Carrier × Section2.Γ M) := {z | (z.2⁻¹).val ≤ vfValue (z.1.1 i)}
  have hR : GammaGroundDefinable hc T.toGammaGroundContext.base (P.prod Q) R := by
    refine (gammaGroundDefinable_iff_real T).mpr ?_
    change (T.base : Set M).Definable LRV ((P.prod Q).preimage R)
    have hle : (T.base : Set M).Definable LRV
        {z : (P.Index ⊕ Q.Index) → M |
          iLe (iRVInvFn (z (Sum.inr jQ))) (iRv (z (Sum.inl (Sum.inl i))))} :=
      definable_rvLe (definableFun_rvInv (Set.DefinableFun.proj LRV))
        (definableFun_rvMap (Set.DefinableFun.proj LRV))
    have heq : (P.prod Q).preimage R =
        (P.prod Q).domain ∩ {z : (P.Index ⊕ Q.Index) → M |
          iLe (iRVInvFn (z (Sum.inr jQ))) (iRv (z (Sum.inl (Sum.inl i))))} := by
      ext z
      constructor
      · rintro ⟨hz, hmem⟩
        refine ⟨hz, ?_⟩
        let w := (P.prod Q).decode ⟨z, hz⟩
        have hx : (w.1.1 i).val = z (Sum.inl (Sum.inl i)) :=
          congrFun (mixedValues_decode ⟨z ∘ Sum.inl, hz.1⟩) (Sum.inl i)
        let r : CanonicalRV.RVSort M := ⟨z (Sum.inr jQ), hz.2.1⟩
        let g : Section2.Γ M := w.2
        have hr : g.val = Values.vrv r := rfl
        have hinv : (g⁻¹).val = Values.vrv r⁻¹ := by
          rw [Values.gamma_val_inv, hr]
          exact (map_inv₀ RVOperations.vrvHom r).symm
        change (g⁻¹).val ≤ vfValue (w.1.1 i) at hmem
        rw [hinv] at hmem
        have hle' := (Values.vrv_le_iff r⁻¹ (DiamondIntegral.Section2.rv M (w.1.1 i))).mp hmem
        rw [RVOperations.inv_val] at hle'
        change iLe (iRVInvFn (z (Sum.inr jQ))) (iRv (w.1.1 i).val) at hle'
        rwa [hx] at hle'
      · rintro ⟨hz, hmem⟩
        refine ⟨hz, ?_⟩
        let w := (P.prod Q).decode ⟨z, hz⟩
        have hx : (w.1.1 i).val = z (Sum.inl (Sum.inl i)) :=
          congrFun (mixedValues_decode ⟨z ∘ Sum.inl, hz.1⟩) (Sum.inl i)
        let r : CanonicalRV.RVSort M := ⟨z (Sum.inr jQ), hz.2.1⟩
        let g : Section2.Γ M := w.2
        have hr : g.val = Values.vrv r := rfl
        have hinv : (g⁻¹).val = Values.vrv r⁻¹ := by
          rw [Values.gamma_val_inv, hr]
          exact (map_inv₀ RVOperations.vrvHom r).symm
        change (g⁻¹).val ≤ vfValue (w.1.1 i)
        rw [hinv]
        apply (Values.vrv_le_iff r⁻¹ (DiamondIntegral.Section2.rv M (w.1.1 i))).mpr
        rw [RVOperations.inv_val]
        change iLe (iRVInvFn (z (Sum.inr jQ))) (iRv (w.1.1 i).val)
        rwa [hx]
    rw [heq]
    exact ((P.prod Q).domain_definable.mono (Set.empty_subset _)).inter hle
  let gSing : GammaGroundDefSet hc T.toGammaGroundContext.base Q :=
    ⟨({γ} : Set (volumeGammaSpace hc).Carrier), hγDef⟩
  let Sprod : GammaGroundDefSet hc T.toGammaGroundContext.base (P.prod Q) :=
    ((GammaGroundDefSet.univ hc T.toGammaGroundContext.base P).prod gSing).inter ⟨R, hR⟩
  exact (GammaGroundMap.ofGlobal Sprod (GammaGroundDefSet.univ hc T.toGammaGroundContext.base P)
    (universalProductFst P Q T.base) (fun _ => Set.mem_univ _)).image

private theorem mem_coordLowerBoundSet (hc : CanonicalStructure.IsCanonical (M := M))
    (T : PaperBase M) {n : ℕ} (γ : Section2.Γ M)
    (hγDef : GammaGroundDefinable hc T.toGammaGroundContext.base (volumeGammaSpace hc) {γ})
    (i : Fin n) (p : (rawMixedSpace (M := M) n 0).Carrier) :
    p ∈ (coordLowerBoundSet hc T γ hγDef i).carrier ↔ (γ⁻¹).val ≤ vfValue (p.1 i) := by
  constructor
  · rintro ⟨⟨⟨p', δ⟩, ⟨⟨_, hδ⟩, hR⟩⟩, hp⟩
    have hδeq : δ = γ := hδ
    have hpeq : p' = p := hp
    rw [← hpeq, ← hδeq]
    exact hR
  · intro h
    exact ⟨⟨(p, γ), ⟨⟨Set.mem_univ p, Set.mem_singleton γ⟩, h⟩⟩, rfl⟩

private def interList {hc : CanonicalStructure.IsCanonical (M := M)}
    {B : GammaParameters.Base (M := M)} {Q : Space LRV M}
    (l : List (GammaGroundDefSet hc B Q)) : GammaGroundDefSet hc B Q :=
  l.foldr GammaGroundDefSet.inter (GammaGroundDefSet.univ hc B Q)

private theorem mem_interList {hc : CanonicalStructure.IsCanonical (M := M)}
    {B : GammaParameters.Base (M := M)} {Q : Space LRV M}
    (l : List (GammaGroundDefSet hc B Q)) (x : Q.Carrier) :
    x ∈ (interList l).carrier ↔ ∀ A ∈ l, x ∈ A.carrier := by
  induction l with
  | nil => simp [interList, GammaGroundDefSet.univ, GammaGroundDefSet.ofReal, DefSet.univ]
  | cons A l ih =>
    change x ∈ A.carrier ∩ (interList l).carrier ↔ _
    rw [Set.mem_inter_iff, ih, List.forall_mem_cons]

private theorem vfValue_finiteValue_mem_valueGroup (T : PaperBase M) {x : VF M} (hx : x ≠ 0)
    (hxT : x.val ∈ (T.base : Set M)) :
    DiamondIntegral.Section2.finiteValue x hx ∈ valueGroup (T.base : Set M) := by
  let r := DiamondIntegral.Section2.rv M x
  have hr0 : r ≠ DiamondIntegral.Section2.rvZero M := by
    intro h
    exact hx ((CanonicalRV.encodedRv_zero_iff x).mp (congrArg Subtype.val h))
  refine ⟨⟨r, hr0⟩, ?_, Subtype.ext ?_⟩
  · exact T.base.fun_mem Fn.rvMap ![x.val] (fun i => by fin_cases i; exact hxT)
  · rw [DiamondIntegral.Section2.rvFiniteValue_val]
    rfl

private theorem vfValue_sum_ge {ι : Type} (s : Finset ι) (f : ι → VF M) (α : Section2.Γ M)
    (h : ∀ d ∈ s, α.val ≤ vfValue (f d)) :
    α.val ≤ vfValue (∑ d ∈ s, f d) := by
  induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.sum_empty, (DiamondIntegral.Section2.vfValue_eq_infinity_iff 0).mpr rfl]
    exact Values.le_infinity _
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    refine (le_min (h a (Finset.mem_cons_self a s))
      (ih (fun d hd => h d (Finset.mem_cons_of_mem hd)))).trans (vfValue_add_ge_min _ _)

private theorem exists_bernDatum_of_gamma_definable
    (hc : CanonicalStructure.IsCanonical (M := M))
    (T : PaperBase M) {n : ℕ} (G : MvPolynomial (Fin n) (VF M))
    (hGT : CoeffsIn T G)
    (a : Fin n → VF M) (ha : ∀ i, (a i).val ∈ (T.base : Set M))
    (γ : Section2.Γ M)
    (hγDef : GammaGroundDefinable hc T.toGammaGroundContext.base (volumeGammaSpace hc) {γ})
    (hγHull : γ ∈ divisibleHull (T.base : Set M)) :
    ∃ E : ExpDatum hc T n, IsBernD hc G a γ E := by
  let evalG := polyEvalMap hc T G hGT
  let nonzeroSet : GammaGroundDefSet hc T.toGammaGroundContext.base (rawVFSpace (M := M) 1) :=
    { carrier := {u | u 0 ≠ 0}
      definable := by
        refine (gammaGroundDefinable_iff_real T).mpr ?_
        change (T.base : Set M).Definable LRV ((rawVFSpace (M := M) 1).preimage {u | u 0 ≠ 0})
        have hne : (T.base : Set M).Definable LRV {z : Fin 1 → M | z 0 ≠ iVFZero} :=
          ((Set.DefinableFun.proj (L := LRV) (A := (T.base : Set M)) (i := (0 : Fin 1))).ofPred_eq
            (definableFun_vfZero (T.base : Set M))).compl
        have heq : (rawVFSpace (M := M) 1).preimage {u | u 0 ≠ 0} =
            (rawVFSpace (M := M) 1).domain ∩ {z : Fin 1 → M | z 0 ≠ iVFZero} := by
          ext z
          constructor
          · rintro ⟨hz, hu⟩
            refine ⟨hz, fun h0 => hu (Subtype.ext ?_)⟩
            exact (congrFun (vfValues_decode ⟨z, hz⟩) 0).trans h0
          · rintro ⟨hz, hu⟩
            refine ⟨hz, fun h0 => hu ?_⟩
            exact (congrFun (vfValues_decode ⟨z, hz⟩) 0).symm.trans (congrArg Subtype.val h0)
        rw [heq]
        exact ((rawVFSpace (M := M) 1).domain_definable.mono (Set.empty_subset _)).inter hne }
  let nonZeroG := evalG.preimage nonzeroSet
  let boxY := interList ((List.finRange n).map fun i => coordLowerBoundSet hc T γ hγDef i)
  let Y := nonZeroG.inter boxY
  have hYmem (p : (rawMixedSpace (M := M) n 0).Carrier) :
      p ∈ Y.carrier ↔ (MvPolynomial.eval p.1 G ≠ 0 ∧ ∀ i, (γ⁻¹).val ≤ vfValue (p.1 i)) := by
    change (p ∈ nonZeroG.carrier ∧ p ∈ boxY.carrier) ↔ _
    constructor
    · rintro ⟨⟨q, hq, hnz⟩, hbox⟩
      refine ⟨hq ▸ hnz, fun i => ?_⟩
      have hmi := (mem_interList _ p).mp hbox (coordLowerBoundSet hc T γ hγDef i)
        (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
      exact (mem_coordLowerBoundSet hc T γ hγDef i p).mp hmi
    · rintro ⟨hnz, hbox⟩
      refine ⟨⟨⟨p, Set.mem_univ p⟩, rfl, hnz⟩, (mem_interList _ p).mpr ?_⟩
      rintro A hA
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hA
      exact (mem_coordLowerBoundSet hc T γ hγDef i p).mpr (hbox i)
  let evalG_Y := evalG.restrict (A' := Y) (fun _ _ => Set.mem_univ _)
  let rvG : GammaGroundMap Y
      (GammaGroundDefSet.univ hc T.toGammaGroundContext.base (rawRVSpace (M := M) 1)) :=
    (GammaGroundMap.ofGlobal _ _ (scalarEncodedRVMap (T.base : Set M))
      (fun _ => Set.mem_univ _)).comp evalG_Y
  let topG : GammaGroundTopForm hc T.toGammaGroundContext.base Y :=
    (GammaGroundMap.ofGlobal _ _ (rvGammaTopMap (T.base : Set M))
      (fun _ => Set.mem_univ _)).comp rvG
  have htopG_val (p : Y) : (topG p).val = vfValue (MvPolynomial.eval p.val.1 G) := by
    change Values.vrv (((scalarEncodedRVMap (T.base : Set M)) ⟨(evalG_Y p).val, Set.mem_univ _⟩).val 0) = _
    rw [scalar_encoded_rv_map_value]
    rfl
  have htopG_fin (p : Y) : (topG p).val ≠ Values.infinity (M := M) := by
    rw [htopG_val]
    exact (DiamondIntegral.Section2.vfValue_eq_infinity_iff _).not.mpr ((hYmem p.val).mp p.property).1
  let formG : GammaGroundVolumeForm hc T.toGammaGroundContext.base Y := topG.finite htopG_fin
  let objY : Obj hc T n := ⟨0, Y, fun _ => Set.toFinite _, formG⟩
  -- Boundedness of objY over T
  have hBdd : IsBounded hc T objY := by
    obtain ⟨m, hmpos, hm⟩ := hγHull
    have hδmem : max (1 : Section2.Γ M) (γ ^ m) ∈ T.valueSubgroup := by
      rcases le_total (1 : Section2.Γ M) (γ ^ m) with h | h
      · rw [max_eq_right h]; exact hm
      · rw [max_eq_left h]; exact T.valueSubgroup.one_mem
    let δ : Section2.Γ M := max 1 (γ ^ m)
    have hγδ : γ ≤ δ := by
      rcases le_total γ 1 with h | h
      · exact h.trans (le_max_left _ _)
      · have hpow : γ ≤ γ ^ m := by
          simpa only [pow_one] using pow_le_pow_right' h (Nat.succ_le_of_lt hmpos)
        exact hpow.trans (le_max_right _ _)
    let β : Section2.Γ M := δ⁻¹
    have hβmem : β ∈ T.valueSubgroup := T.valueSubgroup.inv_mem hδmem
    have hβle : β ≤ γ⁻¹ := inv_le_inv_iff.mpr hγδ
    have hmin_mem {u v : Section2.Γ M} (hu : u ∈ T.valueSubgroup) (hv : v ∈ T.valueSubgroup) :
        min u v ∈ T.valueSubgroup := by
      rcases le_total u v with h | h
      · rwa [min_eq_left h]
      · rwa [min_eq_right h]
    have hα_ex : ∀ s : Finset (Fin n →₀ ℕ), s ⊆ G.support →
        ∃ α ∈ T.valueSubgroup, α ≤ β ∧
          ∀ d ∈ s, ∀ hd : G.coeff d ≠ 0,
            α ≤ DiamondIntegral.Section2.finiteValue (G.coeff d) hd *
              ∏ i : Fin n, β ^ (d i) := by
      intro s
      induction s using Finset.cons_induction with
      | empty =>
        intro _
        exact ⟨β, hβmem, le_refl _, fun _ hd => False.elim (Finset.notMem_empty _ hd)⟩
      | cons d s hd_not ih =>
        intro hsub
        obtain ⟨α₀, hα₀mem, hα₀β, hα₀⟩ := ih ((Finset.subset_cons _).trans hsub)
        have hd_nz : G.coeff d ≠ 0 :=
          (MvPolynomial.mem_support_iff).mp (hsub (Finset.mem_cons_self d s))
        have hcd_mem : DiamondIntegral.Section2.finiteValue (G.coeff d) hd_nz ∈ T.valueSubgroup :=
          vfValue_finiteValue_mem_valueGroup T hd_nz (hGT d)
        have hprod_mem : (∏ i : Fin n, β ^ (d i)) ∈ T.valueSubgroup :=
          T.valueSubgroup.prod_mem (fun i _ => T.valueSubgroup.pow_mem hβmem (d i))
        let md := DiamondIntegral.Section2.finiteValue (G.coeff d) hd_nz * ∏ i : Fin n, β ^ (d i)
        refine ⟨min α₀ md, hmin_mem hα₀mem (T.valueSubgroup.mul_mem hcd_mem hprod_mem),
          (min_le_left _ _).trans hα₀β, fun e he hne => ?_⟩
        rcases Finset.mem_cons.mp he with rfl | hes
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (hα₀ e hes hne)
    obtain ⟨α, hαmem, hαβ, hαd⟩ := hα_ex G.support (Finset.Subset.refl _)
    refine ⟨α, hαmem, fun p => ⟨fun i => ?_, ?_⟩⟩
    · exact le_trans (show α.val ≤ (γ⁻¹).val from hαβ.trans hβle)
        (((hYmem p.val).mp p.property).2 i)
    · change α.val ≤ (gammaGroundFormValue formG p).val
      change α.val ≤ (topG p).val
      rw [htopG_val, MvPolynomial.eval_eq']
      apply vfValue_sum_ge G.support
      intro d hd
      have hdnz : G.coeff d ≠ 0 := (MvPolynomial.mem_support_iff).mp hd
      have hα_le : α.val ≤
          (DiamondIntegral.Section2.finiteValue (G.coeff d) hdnz * ∏ i : Fin n, β ^ (d i)).val :=
        hαd d hd hdnz
      refine hα_le.trans ?_
      have hcoeff : (DiamondIntegral.Section2.finiteValue (G.coeff d) hdnz).val =
          Values.vfValueHom (G.coeff d) := rfl
      have hprod_le : (∏ i : Fin n, β ^ (d i)).val ≤ Values.vfValueHom (∏ i : Fin n, p.val.1 i ^ d i) := by
        have hpow_val (x : VF M) (k : ℕ) : Values.vfValueHom (x ^ k) = (Values.vfValueHom x) ^ k := by
          induction k with
          | zero => simp only [pow_zero, map_one]
          | succ k ih => rw [pow_succ, pow_succ, map_mul, ih]
        have hpow_g (x : Section2.Γ M) (k : ℕ) : (x ^ k).val = x.val ^ k := by
          induction k with
          | zero => simp only [pow_zero, Values.gamma_val_one]
          | succ k ih => rw [pow_succ, pow_succ, Values.gamma_val_mul, ih]
        have hstep : ∀ s : Finset (Fin n),
            (∏ i ∈ s, β ^ (d i)).val ≤ Values.vfValueHom (∏ i ∈ s, p.val.1 i ^ d i) := by
          intro s
          induction s using Finset.cons_induction with
          | empty =>
            rw [Finset.prod_empty, Finset.prod_empty, Values.gamma_val_one, map_one]
          | cons i s hi ih =>
            rw [Finset.prod_cons, Finset.prod_cons, Values.gamma_val_mul, map_mul]
            refine mul_le_mul' ?_ ih
            rw [hpow_g, hpow_val]
            exact pow_le_pow_left'
              ((show β.val ≤ (γ⁻¹).val from hβle).trans (((hYmem p.val).mp p.property).2 i)) (d i)
        exact hstep Finset.univ
      change (DiamondIntegral.Section2.finiteValue (G.coeff d) hdnz * ∏ i : Fin n, β ^ (d i)).val ≤
        Values.vfValueHom (G.coeff d * ∏ i : Fin n, p.val.1 i ^ d i)
      rw [Values.gamma_val_mul, map_mul Values.vfValueHom, hcoeff]
      exact mul_le_mul' le_rfl hprod_le
  let phaseY := (dotMap hc T a ha).restrict (A' := Y) (fun _ _ => Set.mem_univ _)
  exact ⟨⟨⟨objY, hBdd⟩, phaseY⟩, rfl, hYmem, htopG_val, fun _ => rfl⟩

/-- **The text before (5.2)**: `𝐃_{a,γ}` is a bounded exponential datum over any base `𝕋 ⊇ 𝕊`
containing `a` and an element `r` of valuation `γ`, or over `𝕊⟨a⟩` when `γ = ρ(a)` for an
`𝕊`-definable `Γ`-valued function `ρ`. -/
theorem bernDatum (hc : CanonicalStructure.IsCanonical (M := M)) : BernDatum hc := by
  intro S n G _ hGS
  constructor
  · intro T hST a r hr ha hrT
    have hGT : CoeffsIn T G := fun d => hST (hGS d)
    let γ := DiamondIntegral.Section2.finiteValue r hr
    have hγmem : γ ∈ valueGroup (T.base : Set M) :=
      vfValue_finiteValue_mem_valueGroup T hr hrT
    have hγDef : GammaGroundDefinable hc T.toGammaGroundContext.base (volumeGammaSpace hc) {γ} := by
      refine (gammaGroundDefinable_iff_real T).mpr ?_
      change (T.base : Set M).Definable LRV ((volumeGammaSpace hc).preimage {γ})
      have hrvT : iRv r.val ∈ (T.base : Set M) :=
        T.base.fun_mem Fn.rvMap ![r.val] (fun i => by fin_cases i; exact hrT)
      let jQ : (volumeGammaSpace hc).Index := (0 : Fin 1)
      have hsame : (T.base : Set M).Definable LRV
          {z : (volumeGammaSpace hc).Index → M | iLe (z jQ) (iRv r.val) ∧ iLe (iRv r.val) (z jQ)} :=
        (definable_rvLe (Set.DefinableFun.proj LRV) (definableFun_const_mem hrvT)).inter
          (definable_rvLe (definableFun_const_mem hrvT) (Set.DefinableFun.proj LRV))
      have heq : (volumeGammaSpace hc).preimage {γ} =
          (volumeGammaSpace hc).domain ∩
            {z : (volumeGammaSpace hc).Index → M | iLe (z jQ) (iRv r.val) ∧ iLe (iRv r.val) (z jQ)} := by
        ext z
        constructor
        · rintro ⟨hz, hmem⟩
          refine ⟨hz, ?_⟩
          have he : (volumeGammaSpace hc).decode ⟨z, hz⟩ = γ := hmem
          have hv : Values.vrv (⟨z jQ, hz.1⟩ : CanonicalRV.RVSort M) =
              Values.vrv (DiamondIntegral.Section2.rv M r) := congrArg Subtype.val he
          exact (Values.vrv_eq_iff _ _).mp hv
        · rintro ⟨hz, hmem⟩
          refine ⟨hz, ?_⟩
          apply Subtype.ext
          exact (Values.vrv_eq_iff (⟨z jQ, hz.1⟩ : CanonicalRV.RVSort M)
            (DiamondIntegral.Section2.rv M r)).mpr hmem
      rw [heq]
      exact ((volumeGammaSpace hc).domain_definable.mono (Set.empty_subset _)).inter hsame
    exact exists_bernDatum_of_gamma_definable hc T G hGT a ha γ hγDef
      (valueGroup_subset_divisibleHull _ hγmem)
  · intro V ρ a
    let T := ext hc S a.val.1
    have hST : S.base ≤ T.base := le_ext hc S a.val.1
    have hGT : CoeffsIn T G := fun d => hST (hGS d)
    have haT : ∀ i, (a.val.1 i).val ∈ (T.base : Set M) :=
      fun i => S.mem_extend hc (vfTup a.val.1) (vfTup_iVF a.val.1) i
    let γ := gammaGroundFormValue ρ a
    have hγHull : γ ∈ divisibleHull (T.base : Set M) :=
      formValue_mem_divisibleHull hc S V ρ T.base hST a ⟨haT, fun j => j.elim0⟩
    have hγDef : GammaGroundDefinable hc T.toGammaGroundContext.base (volumeGammaSpace hc) {γ} := by
      let c : (rawMixedSpace (M := M) n 0).domain :=
        ⟨mixedValues a.val, mixedValues_mem_domain a.val⟩
      let B := S.toGammaGroundContext.base
      let P : Set M := (S.base : Set M) ∪ Set.range c.val
      have hPT : P ⊆ (T.base : Set M) := by
        rintro _ (hs | ⟨i, rfl⟩)
        · exact hST hs
        · cases i with
          | inl i => exact haT i
          | inr j => exact j.elim0
      have hgraph := (ρ.graph_definable.preimage
        (universalProductSwap (volumeGammaSpace hc) (rawMixedSpace n 0) B.real)).fibreRealPoint c
      have hsingle : GammaGroundDefinable hc ⟨P, B.gamma⟩ (volumeGammaSpace hc) {γ} := by
        apply hgraph.congr
        intro y
        change (∃ x : V, x.val = (rawMixedSpace n 0).decode c ∧ (ρ x).val = y) ↔ y ∈ {γ}
        rw [show (rawMixedSpace n 0).decode c = a.val from decode_mixedValues a.val,
          Set.mem_singleton_iff]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact congrArg (fun z : V => (ρ z).val) (Subtype.ext hx)
        · rintro rfl
          exact ⟨a, rfl, rfl⟩
      exact hsingle.monoBase hPT (baseChange_gamma hST)
    exact exists_bernDatum_of_gamma_definable hc T G hGT a.val.1 haT γ hγDef hγHull

end BernDatum

/-! ## Example 5.3 (1): essential morphisms preserving `ξ` modulo `𝔪` -/

section Exam53_1

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

private theorem exam53_1_iso
    (hc : CanonicalStructure.IsCanonical (M := M))
    [CharZero (VF M)] {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
    (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    (S : PaperBase M) {k : ℕ} (E E' : ExpDatum hc S k)
    (F : GammaGroundEssentialVFMap E.obj.1.domain E'.obj.1.domain)
    (hF : F.Preserves Values.vfValueHom (gammaGroundMeasuredVFWeight E.obj.1)
      (gammaGroundMeasuredVFWeight E'.obj.1))
    (Z : GammaGroundDefSet hc S.toGammaGroundContext.base
      (rawMixedSpace (M := M) k E.obj.1.arity))
    (hZdim : DiamondIntegral.Section2.vfDimension Z.carrier < (k : WithBot ℕ))
    (hZdiff : ∀ x : F.source, x.val ∉ Z.carrier →
      InMax (E'.ξ ⟨(F.map x).val, F.target_subset (F.map x).property⟩ -
        E.ξ ⟨x.val, F.source_subset x.property⟩))
    (c : VF M) (W W' : BddObj hc (ext hc S ![c]) k)
    (hW : IsShift (le_ext hc S ![c]) E c W.1)
    (hW' : IsShift (le_ext hc S ![c]) E' c W'.1) :
    BddIso hc hv (ext hc S ![c]) W W' := by
  let T := ext hc S ![c]
  have hST : S.base ≤ T.base := le_ext hc S ![c]
  have hr : S.toGammaGroundContext.base.real ⊆ T.toGammaGroundContext.base.real := hST
  let hg := baseChange_gamma hST
  let A := objBaseChange hc hST E.obj.1
  let A' := objBaseChange hc hST E'.obj.1
  let FT := F.monoBase hr hg
  have hFT : FT.Preserves Values.vfValueHom (gammaGroundMeasuredVFWeight A)
      (gammaGroundMeasuredVFWeight A') := F.preserves_monoBase hr hg hF
  let ZT := Z.monoBase hr hg
  obtain ⟨X, hX, hcX, hWeq⟩ := hW
  obtain ⟨X', hX', hcX', hW'eq⟩ := hW'
  let ctx := T.toGammaGroundContext
  change Nonempty (GammaGroundMeasuredVFHom ctx.uncountable.le ctx.saturated ctx.small_real hv
    W.1 W'.1)
  rw [hWeq, hW'eq]
  let W0 := A.restrict X hX
  let W0' := A'.restrict X' hX'
  have hdiff_iff (x : FT.source) (hxZ : x.val ∉ ZT.carrier) :
      InMax (E'.ξ ⟨(FT.map x).val, FT.target_subset (FT.map x).property⟩ - c) ↔
        InMax (E.ξ ⟨x.val, FT.source_subset x.property⟩ - c) := by
    have hd : InMax (E'.ξ ⟨(FT.map x).val, FT.target_subset (FT.map x).property⟩ -
        E.ξ ⟨x.val, FT.source_subset x.property⟩) := hZdiff x hxZ
    have hadd : E'.ξ ⟨(FT.map x).val, FT.target_subset (FT.map x).property⟩ - c =
        (E'.ξ ⟨(FT.map x).val, FT.target_subset (FT.map x).property⟩ -
          E.ξ ⟨x.val, FT.source_subset x.property⟩) +
        (E.ξ ⟨x.val, FT.source_subset x.property⟩ - c) := by ring
    rw [hadd]
    exact inMax_add_iff_right hd
  cases k with
  | zero =>
    have hSrcEq : FT.source.carrier = A.domain.carrier := Set.Subset.antisymm FT.source_subset
      (Set.sdiff_eq_empty.mp ((vf_small_zero_iff_empty _).mp FT.source_small))
    have hTarEq : FT.target.carrier = A'.domain.carrier := Set.Subset.antisymm FT.target_subset
      (Set.sdiff_eq_empty.mp ((vf_small_zero_iff_empty _).mp FT.target_small))
    have hZempty : ZT.carrier = ∅ := (vf_small_zero_iff_empty _).mp hZdim
    have hXsub : X.carrier ⊆ FT.source.carrier := hX.trans hSrcEq.symm.subset
    have hX'sub : X'.carrier ⊆ FT.target.carrier := hX'.trans hTarEq.symm.subset
    have hmaps (p : X) : (FT.map ⟨p.val, hXsub p.property⟩).val ∈ X'.carrier := by
      rw [hcX']
      have hp : p.val ∈ E.shiftSet c := hcX ▸ p.property
      obtain ⟨hdom, hmax⟩ := hp
      refine ⟨FT.target_subset (FT.map ⟨p.val, hXsub p.property⟩).property, ?_⟩
      have hnotZ : p.val ∉ ZT.carrier := by rw [hZempty]; exact Set.notMem_empty _
      exact (hdiff_iff ⟨p.val, hXsub p.property⟩ hnotZ).mpr hmax
    have hinv_maps (q : X') :
        (FT.symm.map ⟨q.val, hX'sub q.property⟩).val ∈ X.carrier := by
      rw [hcX]
      have hq : q.val ∈ E'.shiftSet c := hcX' ▸ q.property
      obtain ⟨_, hmax'⟩ := hq
      let x : FT.source := FT.symm.map ⟨q.val, hX'sub q.property⟩
      have hFx : FT.map x = ⟨q.val, hX'sub q.property⟩ := FT.map.apply_inverse FT.bijective _
      refine ⟨FT.source_subset x.property, ?_⟩
      have hnotZ : x.val ∉ ZT.carrier := by rw [hZempty]; exact Set.notMem_empty _
      apply (hdiff_iff x hnotZ).mp
      have hval : (FT.map x).val = q.val := congrArg Subtype.val hFx
      simpa only [hval] using hmax'
    let g : GammaGroundMap W0.domain W0'.domain :=
      (FT.map.restrict hXsub).corestrict hmaps
    let ginv : GammaGroundMap W0'.domain W0.domain :=
      (FT.symm.map.restrict hX'sub).corestrict hinv_maps
    have hgbij : Function.Bijective g := by
      refine Function.bijective_iff_has_inverse.mpr ⟨ginv, fun p => ?_, fun q => ?_⟩
      · apply Subtype.ext
        change ((FT.map.inverse FT.bijective) (FT.map ⟨p.val, hXsub p.property⟩)).val = p.val
        rw [FT.map.inverse_apply FT.bijective]
      · apply Subtype.ext
        change (FT.map ((FT.map.inverse FT.bijective) ⟨q.val, hX'sub q.property⟩)).val = q.val
        rw [FT.map.apply_inverse FT.bijective]
    change Nonempty (GammaGroundZeroMeasuredVFHom W0 W0')
    refine ⟨⟨⟨g, hgbij⟩, fun p => ?_⟩⟩
    obtain ⟨J, hJ, hw⟩ := hFT ⟨p.val, hXsub p.property⟩
    have hJ1 : J = 1 := hJ.unique (hasMixedVFJacobianAt_zero_arity FT.map ⟨p.val, hXsub p.property⟩)
    rw [hJ1, map_one, mul_one] at hw
    exact Subtype.ext hw
  | succ k =>
    let hk : 0 < k + 1 := Nat.succ_pos k
    let U := (W0.domain.inter FT.source).sdiff ZT
    have hUW : U.carrier ⊆ W0.domain.carrier := fun _ h => h.1.1
    have hUsrc : U.carrier ⊆ FT.source.carrier := fun _ h => h.1.2
    have hU_small : DiamondIntegral.Section2.vfDimension (W0.domain.sdiff U).carrier <
        ((k + 1 : ℕ) : WithBot ℕ) := by
      apply gammaGround_small_complement_of_generic W0.domain U
        ctx.uncountable.le ctx.saturated ctx.small_real hv hk
      intro a
      let aA : GammaGroundGeneric A.domain := ⟨⟨a.val.val, hX a.val.property⟩, a.property⟩
      exact ⟨⟨a.val.property,
        gammaGround_mem_of_small_complement FT.source
          ctx.uncountable.le ctx.saturated ctx.small_real hv hk FT.source_small aA⟩,
        gammaGround_independent_not_mem ZT
          ctx.uncountable.le ctx.saturated ctx.small_real hv hk hZdim a.val.val a.property⟩
    let Gmap : GammaGroundMap U FT.target := FT.map.restrict hUsrc
    have hGinj : Function.Injective Gmap := by
      intro p q hpq
      exact Subtype.ext (congrArg (fun x : FT.source => x.val) (FT.bijective.injective hpq))
    let V := Gmap.image
    have hVW' : V.carrier ⊆ W0'.domain.carrier := by
      rintro y ⟨u, rfl⟩
      change (FT.map ⟨u.val, hUsrc u.property⟩).val ∈ X'.carrier
      rw [hcX']
      have huW : u.val ∈ E.shiftSet c := hcX ▸ u.property.1.1
      obtain ⟨_, hmax⟩ := huW
      refine ⟨FT.target_subset (FT.map ⟨u.val, hUsrc u.property⟩).property, ?_⟩
      exact (hdiff_iff ⟨u.val, hUsrc u.property⟩ u.property.2).mpr hmax
    have hV_small : DiamondIntegral.Section2.vfDimension (W0'.domain.sdiff V).carrier <
        ((k + 1 : ℕ) : WithBot ℕ) := by
      apply gammaGround_small_complement_of_generic W0'.domain V
        ctx.uncountable.le ctx.saturated ctx.small_real hv hk
      intro b
      let bA' : GammaGroundGeneric A'.domain := ⟨⟨b.val.val, hX' b.val.property⟩, b.property⟩
      let aA : GammaGroundGeneric A.domain :=
        (FT.genericEquiv ctx.uncountable.le ctx.saturated ctx.small_real hv hk).symm bA'
      have ha_src : aA.val.val ∈ FT.source.carrier :=
        gammaGround_mem_of_small_complement FT.source
          ctx.uncountable.le ctx.saturated ctx.small_real hv hk FT.source_small aA
      have ha_notZ : aA.val.val ∉ ZT.carrier :=
        gammaGround_independent_not_mem ZT
          ctx.uncountable.le ctx.saturated ctx.small_real hv hk hZdim aA.val.val aA.property
      have hFab : (FT.map ⟨aA.val.val, ha_src⟩).val = b.val.val := by
        have he := (FT.genericEquiv ctx.uncountable.le ctx.saturated ctx.small_real hv hk).apply_symm_apply bA'
        exact congrArg (fun z : GammaGroundGeneric A'.domain => z.val.val) he
      have ha_W : aA.val.val ∈ W0.domain.carrier := by
        change aA.val.val ∈ X.carrier
        rw [hcX]
        refine ⟨aA.val.property, ?_⟩
        apply (hdiff_iff ⟨aA.val.val, ha_src⟩ ha_notZ).mp
        have hbW : b.val.val ∈ E'.shiftSet c := hcX' ▸ b.val.property
        obtain ⟨_, hmax'⟩ := hbW
        simpa only [hFab] using hmax'
      exact ⟨⟨aA.val.val, ⟨ha_W, ha_src⟩, ha_notZ⟩, hFab⟩
    let g : GammaGroundEssentialVFMap W0.domain W0'.domain :=
      ⟨U, V, hUW, hVW', hU_small, hV_small, Gmap.toImage, Gmap.toImage_bijective hGinj⟩
    have hg_pres : g.PreservesGeneric Values.vfValueHom
        (gammaGroundMeasuredVFWeight W0) (gammaGroundMeasuredVFWeight W0') := by
      intro p hp
      obtain ⟨J, hJ, hw⟩ := hFT ⟨p.val, hUsrc p.property⟩
      obtain ⟨_, _, ⟨δ, hδ⟩, _⟩ := gammaGround_differentiable_of_independent
        ctx.uncountable.le ctx.saturated ctx.small_real hv (GammaGroundMap.id U) p hp
      obtain ⟨ChartF, ⟨ρ, hρ⟩, hder⟩ := hJ
      have hchart : IsVFChartAt g.map p ChartF := by
        refine ⟨max ρ δ, fun x hx => ?_⟩
        obtain ⟨hxU, _⟩ := hδ x (vfBall_anti (le_max_right _ _) hx)
        obtain ⟨_, hFchart⟩ := hρ x (vfBall_anti (le_max_left _ _) hx)
        exact ⟨hxU, hFchart⟩
      exact ⟨J, ⟨ChartF, hchart, hder⟩, hw⟩
    exact ⟨gammaMeasuredHomOfGenericEssential ctx.uncountable.le ctx.saturated ctx.small_real hv
      g hg_pres⟩

/-- **Example 5.3 (1)**: a morphism `F : (A, ω) → (A', ω')` preserving `ξ` modulo `𝔪` outside a
set of `VF`-dimension `< k` restricts to an isomorphism `𝐄[c] ≅ 𝐄'[c]` over `𝕊⟨c⟩` and makes
`𝐄 - 𝐄'` negligible. -/
theorem exam53_1 (hc : CanonicalStructure.IsCanonical (M := M))
    [CharZero (VF M)] {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
    (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y) :
    Exam53_1 hc hv := by
  intro S k E E' F hF ⟨Z, hZdim, hZdiff⟩
  have hiso : ∀ (c : VF M) (W W' : BddObj hc (ext hc S ![c]) k),
      IsShift (le_ext hc S ![c]) E c W.1 →
      IsShift (le_ext hc S ![c]) E' c W'.1 →
      BddIso hc hv (ext hc S ![c]) W W' :=
    fun c W W' hW hW' => exam53_1_iso hc hv S E E' F hF Z hZdim hZdiff c W W' hW hW'
  refine ⟨hiso, fun c t _ Wc Wct hWc hWct => ?_⟩
  let T := ext hc S ![c, t]
  have hST : S.base ≤ T.base := (le_refl S.base).trans (le_ext hc S ![c, t])
  have hcT : c.val ∈ (T.base : Set M) := S.mem_extend hc (vfTup ![c, t]) (vfTup_iVF ![c, t]) 0
  have htT : t.val ∈ (T.base : Set M) := S.mem_extend hc (vfTup ![c, t]) (vfTup_iVF ![c, t]) 1
  have hctT : (c + t).val ∈ (T.base : Set M) := vf_add_mem_base T hcT htT
  have hEqualPair : ∀ (d : VF M) (hdT : d.val ∈ (T.base : Set M))
      (W : Fin 2 → BddObj hc T k),
      (∀ i, IsShift hST (![E, E'] i) d (W i).1) →
      bddKClass hc hv T (bddProduct hc T (mPow hc T 0) (W 0)) =
        bddKClass hc hv T (bddProduct hc T (mPow hc T 0) (W 1)) := by
    intro d hdT W hW
    let Sd := ext hc S ![d]
    have hSdT : Sd.base ≤ T.base := ext_le_of_mem hST ![d] (fun i => by fin_cases i; exact hdT)
    have hdSd : d.val ∈ (Sd.base : Set M) := S.mem_extend hc (vfTup ![d]) (vfTup_iVF ![d]) 0
    obtain ⟨W0, hW0⟩ := def51Shift hc S Sd (le_ext hc S ![d]) E d hdSd
    obtain ⟨W1, hW1⟩ := def51Shift hc S Sd (le_ext hc S ![d]) E' d hdSd
    have hiso_d : BddIso hc hv Sd W0 W1 := hiso d W0 W1 hW0 hW1
    have hiso_T : BddIso hc hv T (bddObjBaseChange hc hSdT W0) (bddObjBaseChange hc hSdT W1) :=
      objBaseChange_iso hc hSdT hv hiso_d
    have h0eq : bddObjBaseChange hc hSdT W0 = W 0 :=
      Subtype.ext (isShift_unique (isShift_baseChange hSdT hW0) (hW 0))
    have h1eq : bddObjBaseChange hc hSdT W1 = W 1 :=
      Subtype.ext (isShift_unique (isShift_baseChange hSdT hW1) (hW 1))
    rw [h0eq, h1eq] at hiso_T
    exact bddKClass_eq_of_iso hv T (bddIso_prod_left hv T (mPow hc T 0) hiso_T)
  have hL := hEqualPair c hcT Wc hWc
  have hR := hEqualPair (c + t) hctT Wct hWct
  change ∑ i : Fin 2, (![1, -1] i : ℤ) • bddKClass hc hv T (bddProduct hc T (mPow hc T 0) (Wc i)) =
    ∑ i : Fin 2, (![1, -1] i : ℤ) • bddKClass hc hv T (bddProduct hc T (mPow hc T 0) (Wct i))
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_zsmul, neg_smul]
  rw [hL, hR, add_neg_cancel, add_neg_cancel]

end Exam53_1

end SpecializingHK.PaperII.Section5
