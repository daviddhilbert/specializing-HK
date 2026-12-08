import SpecializingHK.PaperI.Section4.Extraction

/-!
# Paper I, Definition 4.3: definable families define unique objects over any base

* `RVCode.exists_realizesIn`, `VFCode.exists_realizesIn` (Definition 4.3, "`𝐔_b` is an object of
  `μRV[k]` over every base that contains `ϖ` and `b`"): over any `PaperBase` containing `ϖ` and
  `b ∈ B`, a definable family over `B` in the ambient model defines an object over that base.
  `RVCode.exists_realizes`, `VFCode.exists_realizes` are the specialization to a henselian
  realization `𝕄` and `b ∈ B(𝕄)`.
* `RVCode.RealizesIn.eq`, `VFCode.RealizesIn.eq` (and `RVCode.Realizes.eq`, `VFCode.Realizes.eq`,
  `RVCode.existsUnique_realizesIn`, `VFCode.existsUnique_realizesIn`): the realizing object is
  unique (two objects defined by the same code at the same parameters are equal), and hence
  (`RVCode.Realizes.class_eq`, `VFCode.Realizes.class_eq`) have the same class.

The hypotheses of Theorems 4.11, 4.13 and Corollary 4.15 ("there are objects defined by the codes
with …") are the paper's hypotheses about the classes `[𝐔_b]`, `[𝐀_b]`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section4
  (rawMixedSpace rawRVSpace mixedValues rvValues mixedValues_decode rvValues_decode
    rvValues_injective)
open DiamondIntegral.Section3
open DiamondIntegral.Section2 (RV rvZero rvFiniteValue)

namespace SpecializingHK.PaperI.Section4

open SpecializingHK.PaperI.Section2

/-- Freeze the parameter tuple and the named point in a formula over the real base. -/
private theorem pointedDefinable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (S : PaperBase M) (ϖ : M) (hϖ : ϖ ∈ S.base) {α β : Type}
    (s : α → M) (hs : ∀ i, s i ∈ S.base) (φ : LRVpt.Formula (α ⊕ β)) :
    (S.base : Set M).Definable LRV
      {v | Holds ϖ φ (Sum.elim s v)} := by
  let f : Unit ⊕ (α ⊕ β) → S.base ⊕ β :=
    Sum.elim (fun _ => Sum.inl ⟨ϖ, hϖ⟩) (Sum.map (fun i => ⟨s i, hs i⟩) id)
  let ψ : LRV.Formula (Unit ⊕ (α ⊕ β)) := BoundedFormula.constantsVarsEquiv φ
  refine Set.definable_iff_exists_formula_sum.mpr
    ⟨ψ.relabel f, ?_⟩
  ext v
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Formula.realize_relabel]
  have hf : Sum.elim (fun a : (S.base : Set M) => (a : M)) v ∘ f =
      Sum.elim (fun _ : Unit => ϖ) (Sum.elim s v) := by
    funext i
    rcases i with i | (i | i) <;> rfl
  rw [hf]
  exact (BoundedFormula.realize_constantsVarsEquiv
    (M := Pointed M ϖ) (φ := φ) (xs := Fin.elim0)).symm

private theorem familyParameters_sorted {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (S : PaperBase M) {p q : ℕ}
    (s : Fin p ⊕ Fin q → S.base) (hs : IsSorted s) : IsSorted (Subtype.val ∘ s) := by
  have hrel (r : LRV.Relations 1) (x : S.base) :
      Structure.RelMap r ![x.val] ↔ Structure.RelMap r ![x] := by
    have he : S.base.subtype ∘ ![x] = ![x.val] := by
      funext i
      rw [Fin.eq_zero i]
      rfl
    rw [← he]
    exact S.base.subtype.map_rel r ![x]
  exact ⟨fun i => (hrel Rel.memVF _).mpr (hs.1 i), fun i => (hrel Rel.memRV _).mpr (hs.2 i)⟩

/-- A formula on the real codes defines a set on the decoded carrier. -/
private theorem codedDefinable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M)
    (ϖ : M) (hϖ : ϖ ∈ S.base) {α : Type} (s : α → M) (hs : ∀ i, s i ∈ S.base)
    {Q : Space LRV M} {D : Set Q.Carrier} (φ : LRVpt.Formula (α ⊕ Q.Index))
    (h : ∀ z : Q.domain,
      Q.decode z ∈ D ↔ Holds ϖ φ (Sum.elim s z.val)) :
    GammaGroundDefinable hc S.toGammaGroundContext.base Q D := by
  apply (gammaGroundDefinable_iff_real S).mpr
  change (S.base : Set M).Definable LRV (Q.preimage D)
  convert (Q.definable_domain (S.base : Set M)).inter (pointedDefinable S ϖ hϖ s hs φ) using 1
  ext z
  exact ⟨fun ⟨hz, hd⟩ => ⟨hz, (h ⟨z, hz⟩).mp hd⟩,
    fun ⟨hz, hd⟩ => ⟨hz, (h ⟨z, hz⟩).mpr hd⟩⟩

/-- Restrict a coded graph to the domain on which it describes the function. -/
private def codedMap {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M)
    (ϖ : M) (hϖ : ϖ ∈ S.base) {α : Type} (s : α → M) (hs : ∀ i, s i ∈ S.base)
    {P Q : Space LRV M} (D : GammaGroundDefSet hc S.toGammaGroundContext.base P)
    (φ : LRVpt.Formula ((α ⊕ P.Index) ⊕ Q.Index))
    (encodeP : P.Carrier → P.Index → M) (encodeQ : Q.Carrier → Q.Index → M)
    (hp : ∀ z : P.domain, encodeP (P.decode z) = z.val)
    (hq : ∀ z : Q.domain, encodeQ (Q.decode z) = z.val)
    (f : D → Q.Carrier)
    (hf : ∀ (a : D) (b : Q.Carrier),
      Holds ϖ φ (Sum.elim (Sum.elim s (encodeP a.val)) (encodeQ b)) ↔
        f a = b) :
    GammaGroundMap D (GammaGroundDefSet.univ hc S.toGammaGroundContext.base Q) where
  toFun a := ⟨f a, Set.mem_univ _⟩
  graph_definable := by
    let C : Set (P.prod Q).Carrier := {z | Holds ϖ φ
      (Sum.elim (Sum.elim s (encodeP z.1)) (encodeQ z.2))}
    have hC : GammaGroundDefinable hc S.toGammaGroundContext.base (P.prod Q) C := by
      apply codedDefinable hc S ϖ hϖ s hs (φ.relabel (Equiv.sumAssoc α P.Index Q.Index))
      intro z
      have he :
          Sum.elim s z.val ∘ Equiv.sumAssoc α P.Index Q.Index =
            Sum.elim (Sum.elim s (z.val ∘ Sum.inl)) (z.val ∘ Sum.inr) := by
        funext i
        rcases i with (i | i) | i <;> rfl
      change Holds ϖ φ (Sum.elim (Sum.elim s
        (encodeP (P.decode ⟨z.val ∘ Sum.inl, z.property.1⟩)))
        (encodeQ (Q.decode ⟨z.val ∘ Sum.inr, z.property.2⟩))) ↔ _
      rw [hp, hq]
      simp only [Holds, Formula.realize_relabel, he]
    have hD := D.definable.preimage (universalProductFst P Q S.toGammaGroundContext.base.real)
    apply (hD.inter hC).congr
    intro z
    change (z.1 ∈ D.carrier ∧ z ∈ C) ↔ ∃ a : D, a.val = z.1 ∧ f a = z.2
    constructor
    · rintro ⟨hz, hφ⟩
      exact ⟨⟨z.1, hz⟩, rfl, (hf ⟨z.1, hz⟩ z.2).mp hφ⟩
    · rintro ⟨a, ha, hb⟩
      refine ⟨ha ▸ a.property, ?_⟩
      change Holds ϖ φ
        (Sum.elim (Sum.elim s (encodeP z.1)) (encodeQ z.2))
      rw [← ha]
      exact (hf a z.2).mpr hb

private def gammaPower {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M) (n : ℕ) :
    GammaGroundVolumeForm hc S.toGammaGroundContext.base
      (GammaGroundDefSet.univ hc S.toGammaGroundContext.base (volumeGammaSpace hc)) :=
  match n with
  | 0 => gammaGroundOneForm _
  | n + 1 => (gammaPower hc S n).mul (GammaGroundMap.id _)

private theorem gammaPower_value {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M) (n : ℕ)
    (x : GammaGroundDefSet.univ hc S.toGammaGroundContext.base (volumeGammaSpace hc)) :
    gammaGroundFormValue (gammaPower hc S n) x = (show Γ M from x.val) ^ n := by
  induction n with
  | zero => rw [gammaPower, gammaGroundOneForm_value, pow_zero]
  | succ n ih =>
    rw [gammaPower, GammaGroundVolumeForm.mul_value, ih, pow_succ]
    rfl

private theorem gammaPower_bijective {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M) {n : ℕ} (hn : 0 < n) :
    Function.Bijective (gammaPower hc S n) := by
  constructor
  · intro x y h
    apply Subtype.ext
    apply (pow_left_strictMono (M := Γ M) hn.ne').injective
    change (show Γ M from x.val) ^ n = (show Γ M from y.val) ^ n
    rw [← gammaPower_value hc S n x, ← gammaPower_value hc S n y]
    exact congrArg (fun z => cast (gammaCarrier hc) z.val) h
  · intro y
    obtain ⟨x, hx⟩ :=
      SpecialTransformations.Section3.Values.gamma_pow_surjective n hn.ne' y.val
    refine ⟨⟨x, Set.mem_univ _⟩, ?_⟩
    apply Subtype.ext
    exact (gammaPower_value hc S n ⟨x, Set.mem_univ _⟩).trans hx

private def productForm {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M) {P : Space LRV M}
    {D : GammaGroundDefSet hc S.toGammaGroundContext.base P} {r : ℕ}
    (ω : Fin r → GammaGroundVolumeForm hc S.toGammaGroundContext.base D) :
    GammaGroundVolumeForm hc S.toGammaGroundContext.base D :=
  match r with
  | 0 => gammaGroundOneForm D
  | _ + 1 => (ω 0).mul (productForm hc S (fun i => ω i.succ))

private theorem productForm_value {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M) {P : Space LRV M}
    {D : GammaGroundDefSet hc S.toGammaGroundContext.base P} {r : ℕ}
    (ω : Fin r → GammaGroundVolumeForm hc S.toGammaGroundContext.base D) (a : D) :
    gammaGroundFormValue (productForm hc S ω) a = ∏ j, gammaGroundFormValue (ω j) a := by
  induction r with
  | zero => rw [productForm, gammaGroundOneForm_value, Fin.prod_univ_zero]
  | succ r ih => rw [productForm, GammaGroundVolumeForm.mul_value, ih, Fin.prod_univ_succ]

private theorem exists_presentedForm {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M)
    (ϖ : M) (hϖ : ϖ ∈ S.base) {α : Type} (s : α → M) (hs : ∀ i, s i ∈ S.base)
    {P : Space LRV M} (D : GammaGroundDefSet hc S.toGammaGroundContext.base P)
    (encode : P.Carrier → P.Index → M) (he : ∀ z : P.domain, encode (P.decode z) = z.val)
    (F : FormCode (α ⊕ P.Index))
    (hF : ∀ (j : Fin F.r) (a : D),
      (∃! t : M, iRV t ∧ Holds ϖ (F.pres j).graph
        (Sum.elim (Sum.elim s (encode a.val)) (fun _ => t))) ∧
      ∀ t : M, iRV t → Holds ϖ (F.pres j).graph
        (Sum.elim (Sum.elim s (encode a.val)) (fun _ => t)) → t ≠ iRVZero) :
    ∃ ω : GammaGroundVolumeForm hc S.toGammaGroundContext.base D, ∀ a : D,
      ∃ γ : Fin F.r → Γ M,
        (∀ j, ∃ t : RV M,
          (∀ t' : M, iRV t' → (Holds ϖ (F.pres j).graph
            (Sum.elim (Sum.elim s (encode a.val)) (fun _ => t')) ↔
              t' = t.val.val)) ∧ γ j ^ (F.pres j).n = rvFiniteValue t) ∧
        gammaGroundFormValue ω a = ∏ j, γ j := by
  classical
  have hex (j : Fin F.r) (a : D) := (hF j a).1
  choose t ht huniq using hex
  let τ (j : Fin F.r) (a : D) : RV M :=
    ⟨⟨t j a, (ht j a).1⟩, fun h => (hF j a).2 _ (ht j a).1 (ht j a).2
      (congrArg Subtype.val h)⟩
  have hgraph (j : Fin F.r) (a : D) (y : M) (hy : iRV y) :
      Holds ϖ (F.pres j).graph
        (Sum.elim (Sum.elim s (encode a.val)) (fun _ => y)) ↔
          y = (τ j a).val.val := by
    refine ⟨fun h => huniq j a y ⟨hy, h⟩, ?_⟩
    change y = t j a → _
    rintro rfl
    exact (ht j a).2
  let unitMap (j : Fin F.r) := codedMap hc S ϖ hϖ s hs D (Q := rawRVUnitSpace 1) (F.pres j).graph
    encode rvUnitValues he rvUnitValues_decode
    (fun a _ => Units.mk0 (τ j a).val (fun h => (τ j a).property
      (h.trans (Subtype.ext SpecialTransformations.Section3.RVOperations.zero_val)))) (by
      intro a b
      have hb : rvUnitValues b = fun _ => rvUnitValues b 0 := by
        funext i
        rw [Fin.eq_zero i]
      rw [hb]
      change Holds ϖ (F.pres j).graph (Sum.elim
        (Sum.elim s (encode a.val)) (fun _ : Fin 1 => (b 0).val.val)) ↔ _
      rw [hgraph j a _ (b 0).val.property]
      constructor
      · intro h
        funext i
        rw [Fin.eq_zero i]
        exact Units.ext (Subtype.ext h.symm)
      · intro h
        exact (congrArg (fun v => rvUnitValues v 0) h).symm)
  let valueMap := GammaGroundMap.ofGlobal
    (GammaGroundDefSet.univ hc S.toGammaGroundContext.base (rawRVUnitSpace 1))
    (GammaGroundDefSet.univ hc S.toGammaGroundContext.base (volumeGammaSpace hc))
    ((universalPowerCoordinate (volumeGammaSpace hc) S.toGammaGroundContext.base.real
      (0 : Fin 1)).comp (rvUnitGammaMap hc S.toGammaGroundContext.base.real 1))
    (fun _ => Set.mem_univ _)
  let ω (j : Fin F.r) := ((gammaPower hc S (F.pres j).n).inverse
    (gammaPower_bijective hc S (F.pres j).pos)).comp (valueMap.comp (unitMap j))
  refine ⟨productForm hc S ω, fun a => ⟨fun j => gammaGroundFormValue (ω j) a, ?_,
    productForm_value hc S ω a⟩⟩
  intro j
  refine ⟨τ j a, fun y hy => hgraph j a y hy, ?_⟩
  let x := valueMap (unitMap j a)
  let root := (gammaPower hc S (F.pres j).n).inverse (gammaPower_bijective hc S (F.pres j).pos)
  change (show Γ M from (root x).val) ^ (F.pres j).n = _
  rw [← gammaPower_value]
  have hx := GammaGroundMap.apply_inverse (gammaPower hc S (F.pres j).n)
    (gammaPower_bijective hc S (F.pres j).pos) x
  change (gammaPower hc S (F.pres j).n (root x)).val = _
  rw [hx]
  apply Subtype.ext
  rfl

/-- **Definition 4.3**, second sentence: over any base `S` (`PaperBase`) containing `ϖ` and `b`,
the fibre `𝐔_b` of a definable family of objects of `μRV[k]` over `B` is an object of `μRV[k]`
over `S`. -/
theorem RVCode.exists_realizesIn {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M)
    (ϖ : M) (hϖ : ϖ ∈ S.base) {p q k : ℕ}
    (B : LRVpt.Formula (Fin p ⊕ Fin q)) (U : RVCode p q k)
    (hfam : U.IsFamily B ϖ) (s : Fin p ⊕ Fin q → M) (hs : IsSorted s)
    (hmem : ∀ i, s i ∈ S.base) (hB : Holds ϖ B s) :
    ∃ W : GammaGroundMeasuredRVObject hc S.toGammaGroundContext.base k,
      U.RealizesIn hc S.toGammaGroundContext.base ϖ s W := by
  classical
  obtain ⟨hgraph, hfinite, hform⟩ := (hfam s hs).2 hB
  let D : GammaGroundDefSet hc S.toGammaGroundContext.base (rawRVSpace U.m) :=
    ⟨{u | Holds ϖ U.dom (Sum.elim s (rvValues u))},
      codedDefinable hc S ϖ hϖ s hmem U.dom (fun z => by
        change Holds ϖ U.dom (Sum.elim s (rvValues ((rawRVSpace U.m).decode z))) ↔ _
        rw [rvValues_decode])⟩
  have hex (a : D) := (hgraph (rvValues a.val) (fun i => (a.val i).property) a.property).1
  choose t ht huniq using hex
  let f (a : D) : Fin k → CanonicalRV.RVSort M := fun i => ⟨t a i, (ht a).1 i⟩
  have hg (a : D) (y : Fin k → M) (hy : ∀ i, iRV (y i)) :
      Holds ϖ U.graph (Sum.elim (Sum.elim s (rvValues a.val)) y) ↔ y = rvValues (f a) := by
    change _ ↔ y = t a
    exact ⟨fun h => huniq a y ⟨hy, h⟩, fun h => h.symm ▸ (ht a).2⟩
  let volume := codedMap hc S ϖ hϖ s hmem D (Q := rawRVSpace k) U.graph
    rvValues rvValues rvValues_decode rvValues_decode f (fun a b =>
      (hg a (rvValues b) (fun i => (b i).property)).trans
        ⟨fun h => rvValues_injective h.symm, fun h => congrArg rvValues h.symm⟩)
  have hfin : volume.FiniteFibres := by
    intro b
    refine ((hfinite (rvValues b.val) (fun i => (b.val i).property)).preimage
      (rvValues_injective.comp Subtype.val_injective).injOn).subset ?_
    intro a ha
    refine ⟨fun i => (a.val i).property, a.property, ?_⟩
    exact (hg a (rvValues b.val) (fun i => (b.val i).property)).mpr
      (congrArg (fun z => rvValues z.val) ha.symm)
  have hnz (a : D) (i : Fin k) : ((volume a).val i).val ≠ iRVZero :=
    (hgraph (rvValues a.val) (fun j => (a.val j).property) a.property).2
      (t a) (ht a).1 (ht a).2 i
  obtain ⟨ω, hω⟩ := exists_presentedForm hc S ϖ hϖ s hmem D rvValues rvValues_decode U.form
    (fun j a => hform j (rvValues a.val) (fun i => (a.val i).property) a.property)
  exact ⟨⟨⟨U.m, D, volume, hfin, hnz⟩, ω⟩, rfl, fun _ => Iff.rfl, hg, hω⟩

/-- **Definition 4.3**, second sentence for `μVF[k]`: over any base `S` (`PaperBase`) containing
`ϖ` and `b`, the fibre `𝐀_b` of a definable family of objects of `μVF[k]` over `B` is an object of
`μVF[k]` over `S`. -/
theorem VFCode.exists_realizesIn {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M)
    (ϖ : M) (hϖ : ϖ ∈ S.base) {p q k : ℕ}
    (B : LRVpt.Formula (Fin p ⊕ Fin q)) (A : VFCode p q k)
    (hfam : A.IsFamily B ϖ) (s : Fin p ⊕ Fin q → M) (hs : IsSorted s)
    (hmem : ∀ i, s i ∈ S.base) (hB : Holds ϖ B s) :
    ∃ W : GammaGroundMeasuredVFData hc S.toGammaGroundContext.base k,
      A.RealizesIn hc S.toGammaGroundContext.base ϖ s W := by
  obtain ⟨hfinite, hform⟩ := (hfam s hs).2 hB
  let D : GammaGroundDefSet hc S.toGammaGroundContext.base (rawMixedSpace k A.m) :=
    ⟨{x | Holds ϖ A.dom (Sum.elim s (mixedValues x))},
      codedDefinable hc S ϖ hϖ s hmem A.dom (fun z => by
        change Holds ϖ A.dom (Sum.elim s (mixedValues ((rawMixedSpace k A.m).decode z))) ↔ _
        rw [mixedValues_decode])⟩
  have hfin (x : Fin k → DiamondIntegral.Section2.VF M) :
      {t | (x, t) ∈ D.carrier}.Finite := by
    refine ((hfinite (fun i => (x i).val) (fun i => (x i).property)).preimage
      rvValues_injective.injOn).subset ?_
    intro t ht
    exact ⟨fun j => (t j).property, ht⟩
  obtain ⟨ω, hω⟩ := exists_presentedForm hc S ϖ hϖ s hmem D mixedValues mixedValues_decode A.form
    (fun j a => hform j (mixedValues a.val)
      ⟨fun i => (a.val.1 i).property, fun i => (a.val.2 i).property⟩ a.property)
  exact ⟨⟨A.m, D, hfin, ω⟩, rfl, fun _ _ => Iff.rfl, hω⟩

-- The family clauses suffice for the construction even if the formulas contain quantifiers.
set_option linter.unusedVariables false in
theorem RVCode.exists_realizes (R : HenRealization) {p q k : ℕ}
    (B : LRVpt.Formula (Fin p ⊕ Fin q)) (U : RVCode p q k) (hU : U.IsQF)
    (hfam : U.IsFamily B R.ϖ) (s : Fin p ⊕ Fin q → R.base) (hs : IsSorted s)
    (hB : Holds R.ϖ B (Subtype.val ∘ s)) :
    ∃ W : RVCode.Obj R k, U.Realizes R (Subtype.val ∘ s) W :=
  U.exists_realizesIn R.hc R.S R.ϖ R.mem B hfam (Subtype.val ∘ s)
    (familyParameters_sorted R.S s hs) (fun i => (s i).property) hB

set_option linter.unusedVariables false in
theorem VFCode.exists_realizes (R : HenRealization) {p q k : ℕ}
    (B : LRVpt.Formula (Fin p ⊕ Fin q)) (A : VFCode p q k) (hA : A.IsQF)
    (hfam : A.IsFamily B R.ϖ) (s : Fin p ⊕ Fin q → R.base) (hs : IsSorted s)
    (hB : Holds R.ϖ B (Subtype.val ∘ s)) :
    ∃ W : VFCode.Obj R k, A.Realizes R (Subtype.val ∘ s) W :=
  A.exists_realizesIn R.hc R.S R.ϖ R.mem B hfam (Subtype.val ∘ s)
    (familyParameters_sorted R.S s hs) (fun i => (s i).property) hB

private theorem presentedForm_value_unique {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (ϖ : M) {α : Type}
    (F : FormCode α) (v : α → M) {g g' : Γ M}
    (h : ∃ γ : Fin F.r → Γ M,
      (∀ j, ∃ t : RV M,
        (∀ y : M, iRV y →
          (Holds ϖ (F.pres j).graph (Sum.elim v (fun _ => y)) ↔ y = t.val.val)) ∧
        γ j ^ (F.pres j).n = rvFiniteValue t) ∧ g = ∏ j, γ j)
    (h' : ∃ γ : Fin F.r → Γ M,
      (∀ j, ∃ t : RV M,
        (∀ y : M, iRV y →
          (Holds ϖ (F.pres j).graph (Sum.elim v (fun _ => y)) ↔ y = t.val.val)) ∧
        γ j ^ (F.pres j).n = rvFiniteValue t) ∧ g' = ∏ j, γ j) : g = g' := by
  obtain ⟨γ, hγ, rfl⟩ := h
  obtain ⟨γ', hγ', rfl⟩ := h'
  refine Finset.prod_congr rfl (fun j _ => ?_)
  obtain ⟨t, ht, hp⟩ := hγ j
  obtain ⟨t', ht', hp'⟩ := hγ' j
  have he : t = t' := Subtype.ext (Subtype.ext
    ((ht' t.val.val t.val.property).mp ((ht t.val.val t.val.property).mpr rfl)))
  apply (pow_left_strictMono (F.pres j).pos.ne').injective
  exact hp.trans (he ▸ hp'.symm)

private theorem groundSet_eq {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {hc : CanonicalStructure.IsCanonical (M := M)}
    {ground : SpecialTransformations.Section3.GammaParameters.Base (M := M)}
    {P : Space LRV M}
    {D D' : GammaGroundDefSet hc ground P}
    (h : D.carrier = D'.carrier) : D = D' := by
  cases D
  cases D'
  cases h
  rfl

/-- Two objects of `μRV[k]` over a ground `ground` realized by the same code at the same
parameters are equal. -/
theorem RVCode.RealizesIn.eq {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {hc : CanonicalStructure.IsCanonical (M := M)}
    {ground : SpecialTransformations.Section3.GammaParameters.Base (M := M)}
    {ϖ : M} {p q k : ℕ} {U : RVCode p q k} {s : Fin p ⊕ Fin q → M}
    {W W' : GammaGroundMeasuredRVObject hc ground k}
    (h : U.RealizesIn hc ground ϖ s W) (h' : U.RealizesIn hc ground ϖ s W') : W = W' := by
  rcases W with ⟨⟨m, D, f, hfin, hnz⟩, ω⟩
  rcases W' with ⟨⟨m', D', f', hfin', hnz'⟩, ω'⟩
  have hm : m = U.m := h.arity
  have hm' : m' = U.m := h'.arity
  subst m
  subst m'
  have hD : D = D' := groundSet_eq (Set.ext fun u => (h.dom u).trans (h'.dom u).symm)
  subst D'
  have hf : f = f' := by
    apply GammaGroundMap.ext
    intro a
    apply Subtype.ext
    apply rvValues_injective
    have ht : ∀ i, iRV (rvValues (f a).val i) := fun i => ((f a).val i).property
    exact (h'.graph a _ ht).mp ((h.graph a _ ht).mpr rfl)
  subst f'
  have hw : ω = ω' := by
    apply GammaGroundMap.ext
    intro a
    apply Subtype.ext
    exact presentedForm_value_unique ϖ U.form (Sum.elim s (rvValues a.val)) (h.form a) (h'.form a)
  subst ω'
  rfl

/-- Two objects of `μVF[k]` over a ground `ground` realized by the same code at the same
parameters are equal. -/
theorem VFCode.RealizesIn.eq {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {hc : CanonicalStructure.IsCanonical (M := M)}
    {ground : SpecialTransformations.Section3.GammaParameters.Base (M := M)}
    {ϖ : M} {p q k : ℕ} {A : VFCode p q k} {s : Fin p ⊕ Fin q → M}
    {W W' : GammaGroundMeasuredVFData hc ground k}
    (h : A.RealizesIn hc ground ϖ s W) (h' : A.RealizesIn hc ground ϖ s W') : W = W' := by
  rcases W with ⟨m, D, hfin, ω⟩
  rcases W' with ⟨m', D', hfin', ω'⟩
  have hm : m = A.m := h.arity
  have hm' : m' = A.m := h'.arity
  subst m
  subst m'
  have hD : D = D' := groundSet_eq
    (Set.ext fun x => (h.dom x.1 x.2).trans (h'.dom x.1 x.2).symm)
  subst D'
  have hw : ω = ω' := by
    apply GammaGroundMap.ext
    intro a
    apply Subtype.ext
    exact presentedForm_value_unique ϖ A.form (Sum.elim s (mixedValues a.val))
      (h.form a) (h'.form a)
  subst ω'
  rfl

/-- Two objects of `μRV[k]_𝕄` realized by the same code at the same parameters are equal. -/
theorem RVCode.Realizes.eq {R : HenRealization} {p q k : ℕ} {U : RVCode p q k}
    {s : Fin p ⊕ Fin q → R.M} {W W' : RVCode.Obj R k} (h : U.Realizes R s W)
    (h' : U.Realizes R s W') : W = W' :=
  RVCode.RealizesIn.eq h h'

/-- Two objects of `μVF[k]_𝕄` realized by the same code at the same parameters are equal. -/
theorem VFCode.Realizes.eq {R : HenRealization} {p q k : ℕ} {A : VFCode p q k}
    {s : Fin p ⊕ Fin q → R.M} {W W' : VFCode.Obj R k} (h : A.Realizes R s W)
    (h' : A.Realizes R s W') : W = W' :=
  VFCode.RealizesIn.eq h h'

/-- **Definition 4.3**, existence and uniqueness over any base `S` (`PaperBase`) containing `ϖ`
and `b` for `μRV[k]`. -/
theorem RVCode.existsUnique_realizesIn {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M)
    (ϖ : M) (hϖ : ϖ ∈ S.base) {p q k : ℕ}
    (B : LRVpt.Formula (Fin p ⊕ Fin q)) (U : RVCode p q k)
    (hfam : U.IsFamily B ϖ) (s : Fin p ⊕ Fin q → M) (hs : IsSorted s)
    (hmem : ∀ i, s i ∈ S.base) (hB : Holds ϖ B s) :
    ∃! W : GammaGroundMeasuredRVObject hc S.toGammaGroundContext.base k,
      U.RealizesIn hc S.toGammaGroundContext.base ϖ s W := by
  obtain ⟨W, hW⟩ := U.exists_realizesIn hc S ϖ hϖ B hfam s hs hmem hB
  exact ⟨W, hW, fun W' hW' => hW'.eq hW⟩

/-- **Definition 4.3**, existence and uniqueness over any base `S` (`PaperBase`) containing `ϖ`
and `b` for `μVF[k]`. -/
theorem VFCode.existsUnique_realizesIn {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M)
    (ϖ : M) (hϖ : ϖ ∈ S.base) {p q k : ℕ}
    (B : LRVpt.Formula (Fin p ⊕ Fin q)) (A : VFCode p q k)
    (hfam : A.IsFamily B ϖ) (s : Fin p ⊕ Fin q → M) (hs : IsSorted s)
    (hmem : ∀ i, s i ∈ S.base) (hB : Holds ϖ B s) :
    ∃! W : GammaGroundMeasuredVFData hc S.toGammaGroundContext.base k,
      A.RealizesIn hc S.toGammaGroundContext.base ϖ s W := by
  obtain ⟨W, hW⟩ := A.exists_realizesIn hc S ϖ hϖ B hfam s hs hmem hB
  exact ⟨W, hW, fun W' hW' => hW'.eq hW⟩

theorem RVCode.Realizes.class_eq {R : HenRealization} {p q k : ℕ} {U : RVCode p q k}
    {s : Fin p ⊕ Fin q → R.M} {W W' : RVCode.Obj R k} (h : U.Realizes R s W)
    (h' : U.Realizes R s W') : gammaGroundMeasuredRVClass W = gammaGroundMeasuredRVClass W' := by
  rw [h.eq h']

theorem VFCode.Realizes.class_eq {R : HenRealization} {p q k : ℕ} {A : VFCode p q k}
    {s : Fin p ⊕ Fin q → R.M} {W W' : VFCode.Obj R k} (h : A.Realizes R s W)
    (h' : A.Realizes R s W') :
    gammaGroundMeasuredVFSemiringClass R.S.toGammaGroundContext R.hc R.hv W =
      gammaGroundMeasuredVFSemiringClass R.S.toGammaGroundContext R.hc R.hv W' := by
  rw [h.eq h']

end SpecializingHK.PaperI.Section4
