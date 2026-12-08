import SpecializingHK.PaperI.Section4.Extraction

/-!
# Paper I, Definition 4.3: definable families define objects over `𝕄`

* `RVCode.exists_realizes`, `VFCode.exists_realizes` (Definition 4.3, "if `𝕄 ⊨ HEN₀` and
  `b ∈ B(𝕄)` then `𝐔_b` is an object of `μRV[k]_𝕄`"): over a henselian realization, a
  quantifier-free code that is a definable family over `B` in the ambient model defines an
  object over `𝕄` at every `b ∈ B(𝕄)`.
* `RVCode.Realizes.class_eq`, `VFCode.Realizes.class_eq`: such objects are unique up to isomorphism
  (two objects defined by the same code at the same parameters have the same class).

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
private theorem pointedDefinable (R : HenRealization) {α β : Type}
    (s : α → R.base) (φ : LRVpt.Formula (α ⊕ β)) :
    (R.S.base : Set R.M).Definable LRV
      {v | Holds R.ϖ φ (Sum.elim (Subtype.val ∘ s) v)} := by
  let f : Unit ⊕ (α ⊕ β) → R.base ⊕ β :=
    Sum.elim (fun _ => Sum.inl R.basePt) (Sum.map s id)
  let ψ : LRV.Formula (Unit ⊕ (α ⊕ β)) := BoundedFormula.constantsVarsEquiv φ
  refine Set.definable_iff_exists_formula_sum.mpr
    ⟨ψ.relabel f, ?_⟩
  ext v
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Formula.realize_relabel]
  have hf : Sum.elim (fun a : (R.S.base : Set R.M) => (a : R.M)) v ∘ f =
      Sum.elim (fun _ : Unit => R.ϖ) (Sum.elim (Subtype.val ∘ s) v) := by
    funext i
    rcases i with i | (i | i) <;> rfl
  rw [hf]
  exact (BoundedFormula.realize_constantsVarsEquiv
    (M := Pointed R.M R.ϖ) (φ := φ) (xs := Fin.elim0)).symm

private theorem familyParameters_sorted (R : HenRealization) {p q : ℕ}
    (s : Fin p ⊕ Fin q → R.base) (hs : IsSorted s) : IsSorted (Subtype.val ∘ s) := by
  have hrel (r : LRV.Relations 1) (x : R.base) :
      Structure.RelMap r ![x.val] ↔ Structure.RelMap r ![x] := by
    have he : R.S.base.subtype ∘ ![x] = ![x.val] := by
      funext i
      rw [Fin.eq_zero i]
      rfl
    rw [← he]
    exact R.S.base.subtype.map_rel r ![x]
  exact ⟨fun i => (hrel Rel.memVF _).mpr (hs.1 i), fun i => (hrel Rel.memRV _).mpr (hs.2 i)⟩

/-- A formula on the real codes defines a set on the decoded carrier. -/
private theorem codedDefinable (R : HenRealization) {α : Type} (s : α → R.base)
    {Q : Space LRV R.M} {D : Set Q.Carrier} (φ : LRVpt.Formula (α ⊕ Q.Index))
    (h : ∀ z : Q.domain,
      Q.decode z ∈ D ↔ Holds R.ϖ φ (Sum.elim (Subtype.val ∘ s) z.val)) :
    GammaGroundDefinable R.hc R.S.toGammaGroundContext.base Q D := by
  apply (gammaGroundDefinable_iff_real R.S).mpr
  change (R.S.base : Set R.M).Definable LRV (Q.preimage D)
  convert (Q.definable_domain (R.S.base : Set R.M)).inter (pointedDefinable R s φ) using 1
  ext z
  exact ⟨fun ⟨hz, hd⟩ => ⟨hz, (h ⟨z, hz⟩).mp hd⟩,
    fun ⟨hz, hd⟩ => ⟨hz, (h ⟨z, hz⟩).mpr hd⟩⟩

/-- Restrict a coded graph to the domain on which it describes the function. -/
private def codedMap (R : HenRealization) {α : Type} (s : α → R.base)
    {P Q : Space LRV R.M} (D : GammaGroundDefSet R.hc R.S.toGammaGroundContext.base P)
    (φ : LRVpt.Formula ((α ⊕ P.Index) ⊕ Q.Index))
    (encodeP : P.Carrier → P.Index → R.M) (encodeQ : Q.Carrier → Q.Index → R.M)
    (hp : ∀ z : P.domain, encodeP (P.decode z) = z.val)
    (hq : ∀ z : Q.domain, encodeQ (Q.decode z) = z.val)
    (f : D → Q.Carrier)
    (hf : ∀ (a : D) (b : Q.Carrier),
      Holds R.ϖ φ (Sum.elim (Sum.elim (Subtype.val ∘ s) (encodeP a.val)) (encodeQ b)) ↔
        f a = b) :
    GammaGroundMap D (GammaGroundDefSet.univ R.hc R.S.toGammaGroundContext.base Q) where
  toFun a := ⟨f a, Set.mem_univ _⟩
  graph_definable := by
    let C : Set (P.prod Q).Carrier := {z | Holds R.ϖ φ
      (Sum.elim (Sum.elim (Subtype.val ∘ s) (encodeP z.1)) (encodeQ z.2))}
    have hC : GammaGroundDefinable R.hc R.S.toGammaGroundContext.base (P.prod Q) C := by
      apply codedDefinable R s (φ.relabel (Equiv.sumAssoc α P.Index Q.Index))
      intro z
      have he :
          Sum.elim (Subtype.val ∘ s) z.val ∘ Equiv.sumAssoc α P.Index Q.Index =
            Sum.elim (Sum.elim (Subtype.val ∘ s) (z.val ∘ Sum.inl)) (z.val ∘ Sum.inr) := by
        funext i
        rcases i with (i | i) | i <;> rfl
      change Holds R.ϖ φ (Sum.elim (Sum.elim (Subtype.val ∘ s)
        (encodeP (P.decode ⟨z.val ∘ Sum.inl, z.property.1⟩)))
        (encodeQ (Q.decode ⟨z.val ∘ Sum.inr, z.property.2⟩))) ↔ _
      rw [hp, hq]
      simp only [Holds, Formula.realize_relabel, he]
    have hD := D.definable.preimage (universalProductFst P Q R.S.toGammaGroundContext.base.real)
    apply (hD.inter hC).congr
    intro z
    change (z.1 ∈ D.carrier ∧ z ∈ C) ↔ ∃ a : D, a.val = z.1 ∧ f a = z.2
    constructor
    · rintro ⟨hz, hφ⟩
      exact ⟨⟨z.1, hz⟩, rfl, (hf ⟨z.1, hz⟩ z.2).mp hφ⟩
    · rintro ⟨a, ha, hb⟩
      refine ⟨ha ▸ a.property, ?_⟩
      change Holds R.ϖ φ
        (Sum.elim (Sum.elim (Subtype.val ∘ s) (encodeP z.1)) (encodeQ z.2))
      rw [← ha]
      exact (hf a z.2).mpr hb

private def gammaPower (R : HenRealization) (n : ℕ) :
    GammaGroundVolumeForm R.hc R.S.toGammaGroundContext.base
      (GammaGroundDefSet.univ R.hc R.S.toGammaGroundContext.base (volumeGammaSpace R.hc)) :=
  match n with
  | 0 => gammaGroundOneForm _
  | n + 1 => (gammaPower R n).mul (GammaGroundMap.id _)

private theorem gammaPower_value (R : HenRealization) (n : ℕ)
    (x : GammaGroundDefSet.univ R.hc R.S.toGammaGroundContext.base (volumeGammaSpace R.hc)) :
    gammaGroundFormValue (gammaPower R n) x = (show Γ R.M from x.val) ^ n := by
  induction n with
  | zero => rw [gammaPower, gammaGroundOneForm_value, pow_zero]
  | succ n ih =>
    rw [gammaPower, GammaGroundVolumeForm.mul_value, ih, pow_succ]
    rfl

private theorem gammaPower_bijective (R : HenRealization) {n : ℕ} (hn : 0 < n) :
    Function.Bijective (gammaPower R n) := by
  constructor
  · intro x y h
    apply Subtype.ext
    apply (pow_left_strictMono (M := Γ R.M) hn.ne').injective
    change (show Γ R.M from x.val) ^ n = (show Γ R.M from y.val) ^ n
    rw [← gammaPower_value R n x, ← gammaPower_value R n y]
    exact congrArg (fun z => cast (gammaCarrier R.hc) z.val) h
  · intro y
    obtain ⟨x, hx⟩ :=
      SpecialTransformations.Section3.Values.gamma_pow_surjective n hn.ne' y.val
    refine ⟨⟨x, Set.mem_univ _⟩, ?_⟩
    apply Subtype.ext
    exact (gammaPower_value R n ⟨x, Set.mem_univ _⟩).trans hx

private def productForm (R : HenRealization) {P : Space LRV R.M}
    {D : GammaGroundDefSet R.hc R.S.toGammaGroundContext.base P} {r : ℕ}
    (ω : Fin r → GammaGroundVolumeForm R.hc R.S.toGammaGroundContext.base D) :
    GammaGroundVolumeForm R.hc R.S.toGammaGroundContext.base D :=
  match r with
  | 0 => gammaGroundOneForm D
  | _ + 1 => (ω 0).mul (productForm R (fun i => ω i.succ))

private theorem productForm_value (R : HenRealization) {P : Space LRV R.M}
    {D : GammaGroundDefSet R.hc R.S.toGammaGroundContext.base P} {r : ℕ}
    (ω : Fin r → GammaGroundVolumeForm R.hc R.S.toGammaGroundContext.base D) (a : D) :
    gammaGroundFormValue (productForm R ω) a = ∏ j, gammaGroundFormValue (ω j) a := by
  induction r with
  | zero => rw [productForm, gammaGroundOneForm_value, Fin.prod_univ_zero]
  | succ r ih => rw [productForm, GammaGroundVolumeForm.mul_value, ih, Fin.prod_univ_succ]

private theorem exists_presentedForm (R : HenRealization) {α : Type} (s : α → R.base)
    {P : Space LRV R.M} (D : GammaGroundDefSet R.hc R.S.toGammaGroundContext.base P)
    (encode : P.Carrier → P.Index → R.M) (he : ∀ z : P.domain, encode (P.decode z) = z.val)
    (F : FormCode (α ⊕ P.Index))
    (hF : ∀ (j : Fin F.r) (a : D),
      (∃! t : R.M, iRV t ∧ Holds R.ϖ (F.pres j).graph
        (Sum.elim (Sum.elim (Subtype.val ∘ s) (encode a.val)) (fun _ => t))) ∧
      ∀ t : R.M, iRV t → Holds R.ϖ (F.pres j).graph
        (Sum.elim (Sum.elim (Subtype.val ∘ s) (encode a.val)) (fun _ => t)) → t ≠ iRVZero) :
    ∃ ω : GammaGroundVolumeForm R.hc R.S.toGammaGroundContext.base D, ∀ a : D,
      ∃ γ : Fin F.r → Γ R.M,
        (∀ j, ∃ t : RV R.M,
          (∀ t' : R.M, iRV t' → (Holds R.ϖ (F.pres j).graph
            (Sum.elim (Sum.elim (Subtype.val ∘ s) (encode a.val)) (fun _ => t')) ↔
              t' = t.val.val)) ∧ γ j ^ (F.pres j).n = rvFiniteValue t) ∧
        gammaGroundFormValue ω a = ∏ j, γ j := by
  classical
  have hex (j : Fin F.r) (a : D) := (hF j a).1
  choose t ht huniq using hex
  let τ (j : Fin F.r) (a : D) : RV R.M :=
    ⟨⟨t j a, (ht j a).1⟩, fun h => (hF j a).2 _ (ht j a).1 (ht j a).2
      (congrArg Subtype.val h)⟩
  have hgraph (j : Fin F.r) (a : D) (y : R.M) (hy : iRV y) :
      Holds R.ϖ (F.pres j).graph
        (Sum.elim (Sum.elim (Subtype.val ∘ s) (encode a.val)) (fun _ => y)) ↔
          y = (τ j a).val.val := by
    refine ⟨fun h => huniq j a y ⟨hy, h⟩, ?_⟩
    change y = t j a → _
    rintro rfl
    exact (ht j a).2
  let unitMap (j : Fin F.r) := codedMap R s D (Q := rawRVUnitSpace 1) (F.pres j).graph
    encode rvUnitValues he rvUnitValues_decode
    (fun a _ => Units.mk0 (τ j a).val (fun h => (τ j a).property
      (h.trans (Subtype.ext SpecialTransformations.Section3.RVOperations.zero_val)))) (by
      intro a b
      have hb : rvUnitValues b = fun _ => rvUnitValues b 0 := by
        funext i
        rw [Fin.eq_zero i]
      rw [hb]
      change Holds R.ϖ (F.pres j).graph (Sum.elim
        (Sum.elim (Subtype.val ∘ s) (encode a.val)) (fun _ : Fin 1 => (b 0).val.val)) ↔ _
      rw [hgraph j a _ (b 0).val.property]
      constructor
      · intro h
        funext i
        rw [Fin.eq_zero i]
        exact Units.ext (Subtype.ext h.symm)
      · intro h
        exact (congrArg (fun v => rvUnitValues v 0) h).symm)
  let valueMap := GammaGroundMap.ofGlobal
    (GammaGroundDefSet.univ R.hc R.S.toGammaGroundContext.base (rawRVUnitSpace 1))
    (GammaGroundDefSet.univ R.hc R.S.toGammaGroundContext.base (volumeGammaSpace R.hc))
    ((universalPowerCoordinate (volumeGammaSpace R.hc) R.S.toGammaGroundContext.base.real
      (0 : Fin 1)).comp (rvUnitGammaMap R.hc R.S.toGammaGroundContext.base.real 1))
    (fun _ => Set.mem_univ _)
  let ω (j : Fin F.r) := ((gammaPower R (F.pres j).n).inverse
    (gammaPower_bijective R (F.pres j).pos)).comp (valueMap.comp (unitMap j))
  refine ⟨productForm R ω, fun a => ⟨fun j => gammaGroundFormValue (ω j) a, ?_,
    productForm_value R ω a⟩⟩
  intro j
  refine ⟨τ j a, fun y hy => hgraph j a y hy, ?_⟩
  let x := valueMap (unitMap j a)
  let root := (gammaPower R (F.pres j).n).inverse (gammaPower_bijective R (F.pres j).pos)
  change (show Γ R.M from (root x).val) ^ (F.pres j).n = _
  rw [← gammaPower_value]
  have hx := GammaGroundMap.apply_inverse (gammaPower R (F.pres j).n)
    (gammaPower_bijective R (F.pres j).pos) x
  change (gammaPower R (F.pres j).n (root x)).val = _
  rw [hx]
  apply Subtype.ext
  rfl

-- The family clauses suffice for the construction even if the formulas contain quantifiers.
set_option linter.unusedVariables false in
theorem RVCode.exists_realizes (R : HenRealization) {p q k : ℕ}
    (B : LRVpt.Formula (Fin p ⊕ Fin q)) (U : RVCode p q k) (hU : U.IsQF)
    (hfam : U.IsFamily B R.ϖ) (s : Fin p ⊕ Fin q → R.base) (hs : IsSorted s)
    (hB : Holds R.ϖ B (Subtype.val ∘ s)) :
    ∃ W : RVCode.Obj R k, U.Realizes R (Subtype.val ∘ s) W := by
  classical
  let v := Subtype.val ∘ s
  obtain ⟨hgraph, hfinite, hform⟩ := (hfam v (familyParameters_sorted R s hs)).2 hB
  let D : GammaGroundDefSet R.hc R.S.toGammaGroundContext.base (rawRVSpace U.m) :=
    ⟨{u | Holds R.ϖ U.dom (Sum.elim v (rvValues u))},
      codedDefinable R s U.dom (fun z => by
        change Holds R.ϖ U.dom (Sum.elim v (rvValues ((rawRVSpace U.m).decode z))) ↔ _
        rw [rvValues_decode])⟩
  have hex (a : D) := (hgraph (rvValues a.val) (fun i => (a.val i).property) a.property).1
  choose t ht huniq using hex
  let f (a : D) : Fin k → CanonicalRV.RVSort R.M := fun i => ⟨t a i, (ht a).1 i⟩
  have hg (a : D) (y : Fin k → R.M) (hy : ∀ i, iRV (y i)) :
      Holds R.ϖ U.graph (Sum.elim (Sum.elim v (rvValues a.val)) y) ↔ y = rvValues (f a) := by
    change _ ↔ y = t a
    exact ⟨fun h => huniq a y ⟨hy, h⟩, fun h => h.symm ▸ (ht a).2⟩
  let volume := codedMap R s D (Q := rawRVSpace k) U.graph
    rvValues rvValues rvValues_decode rvValues_decode f (fun a b =>
      (hg a (rvValues b) (fun i => (b i).property)).trans
        ⟨fun h => rvValues_injective h.symm, fun h => congrArg rvValues h.symm⟩)
  have hfin : volume.FiniteFibres := by
    intro b
    refine ((hfinite (rvValues b.val)).preimage
      (rvValues_injective.comp Subtype.val_injective).injOn).subset ?_
    intro a ha
    refine ⟨fun i => (a.val i).property, a.property, ?_⟩
    exact (hg a (rvValues b.val) (fun i => (b.val i).property)).mpr
      (congrArg (fun z => rvValues z.val) ha.symm)
  have hnz (a : D) (i : Fin k) : ((volume a).val i).val ≠ iRVZero :=
    (hgraph (rvValues a.val) (fun j => (a.val j).property) a.property).2
      (t a) (ht a).1 (ht a).2 i
  obtain ⟨ω, hω⟩ := exists_presentedForm R s D rvValues rvValues_decode U.form
    (fun j a => hform j (rvValues a.val) (fun i => (a.val i).property) a.property)
  exact ⟨⟨⟨U.m, D, volume, hfin, hnz⟩, ω⟩, rfl, fun _ => Iff.rfl, hg, hω⟩

set_option linter.unusedVariables false in
theorem VFCode.exists_realizes (R : HenRealization) {p q k : ℕ}
    (B : LRVpt.Formula (Fin p ⊕ Fin q)) (A : VFCode p q k) (hA : A.IsQF)
    (hfam : A.IsFamily B R.ϖ) (s : Fin p ⊕ Fin q → R.base) (hs : IsSorted s)
    (hB : Holds R.ϖ B (Subtype.val ∘ s)) :
    ∃ W : VFCode.Obj R k, A.Realizes R (Subtype.val ∘ s) W := by
  let v := Subtype.val ∘ s
  obtain ⟨hfinite, hform⟩ := (hfam v (familyParameters_sorted R s hs)).2 hB
  let D : GammaGroundDefSet R.hc R.S.toGammaGroundContext.base (rawMixedSpace k A.m) :=
    ⟨{x | Holds R.ϖ A.dom (Sum.elim v (mixedValues x))},
      codedDefinable R s A.dom (fun z => by
        change Holds R.ϖ A.dom (Sum.elim v (mixedValues ((rawMixedSpace k A.m).decode z))) ↔ _
        rw [mixedValues_decode])⟩
  have hfin (x : Fin k → DiamondIntegral.Section2.VF R.M) :
      {t | (x, t) ∈ D.carrier}.Finite := by
    refine ((hfinite (fun i => (x i).val) (fun i => (x i).property)).preimage
      rvValues_injective.injOn).subset ?_
    intro t ht
    exact ⟨fun j => (t j).property, ht⟩
  obtain ⟨ω, hω⟩ := exists_presentedForm R s D mixedValues mixedValues_decode A.form
    (fun j a => hform j (mixedValues a.val)
      ⟨fun i => (a.val.1 i).property, fun i => (a.val.2 i).property⟩ a.property)
  exact ⟨⟨A.m, D, hfin, ω⟩, rfl, fun _ _ => Iff.rfl, hω⟩

private theorem presentedForm_value_unique (R : HenRealization) {α : Type}
    (F : FormCode α) (v : α → R.M) {g g' : Γ R.M}
    (h : ∃ γ : Fin F.r → Γ R.M,
      (∀ j, ∃ t : RV R.M,
        (∀ y : R.M, iRV y →
          (Holds R.ϖ (F.pres j).graph (Sum.elim v (fun _ => y)) ↔ y = t.val.val)) ∧
        γ j ^ (F.pres j).n = rvFiniteValue t) ∧ g = ∏ j, γ j)
    (h' : ∃ γ : Fin F.r → Γ R.M,
      (∀ j, ∃ t : RV R.M,
        (∀ y : R.M, iRV y →
          (Holds R.ϖ (F.pres j).graph (Sum.elim v (fun _ => y)) ↔ y = t.val.val)) ∧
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

private theorem groundSet_eq (R : HenRealization) {P : Space LRV R.M}
    {D D' : GammaGroundDefSet R.hc R.S.toGammaGroundContext.base P}
    (h : D.carrier = D'.carrier) : D = D' := by
  cases D
  cases D'
  cases h
  rfl

theorem RVCode.Realizes.class_eq {R : HenRealization} {p q k : ℕ} {U : RVCode p q k}
    {s : Fin p ⊕ Fin q → R.M} {W W' : RVCode.Obj R k} (h : U.Realizes R s W)
    (h' : U.Realizes R s W') : gammaGroundMeasuredRVClass W = gammaGroundMeasuredRVClass W' := by
  suffices W = W' by rw [this]
  rcases W with ⟨⟨m, D, f, hfin, hnz⟩, ω⟩
  rcases W' with ⟨⟨m', D', f', hfin', hnz'⟩, ω'⟩
  have hm : m = U.m := h.arity
  have hm' : m' = U.m := h'.arity
  subst m
  subst m'
  have hD : D = D' := groundSet_eq R (Set.ext fun u => (h.dom u).trans (h'.dom u).symm)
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
    exact presentedForm_value_unique R U.form (Sum.elim s (rvValues a.val)) (h.form a) (h'.form a)
  subst ω'
  rfl

theorem VFCode.Realizes.class_eq {R : HenRealization} {p q k : ℕ} {A : VFCode p q k}
    {s : Fin p ⊕ Fin q → R.M} {W W' : VFCode.Obj R k} (h : A.Realizes R s W)
    (h' : A.Realizes R s W') :
    gammaGroundMeasuredVFSemiringClass R.S.toGammaGroundContext R.hc R.hv W =
      gammaGroundMeasuredVFSemiringClass R.S.toGammaGroundContext R.hc R.hv W' := by
  suffices W = W' by rw [this]
  rcases W with ⟨m, D, hfin, ω⟩
  rcases W' with ⟨m', D', hfin', ω'⟩
  have hm : m = A.m := h.arity
  have hm' : m' = A.m := h'.arity
  subst m
  subst m'
  have hD : D = D' := groundSet_eq R
    (Set.ext fun x => (h.dom x.1 x.2).trans (h'.dom x.1 x.2).symm)
  subst D'
  have hw : ω = ω' := by
    apply GammaGroundMap.ext
    intro a
    apply Subtype.ext
    exact presentedForm_value_unique R A.form (Sum.elim s (mixedValues a.val))
      (h.form a) (h'.form a)
  subst ω'
  rfl

end SpecializingHK.PaperI.Section4
