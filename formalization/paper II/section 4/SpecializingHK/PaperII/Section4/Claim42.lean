import SpecializingHK.PaperII.Section4.Statements

/-!
# Certificates for the Claim in Theorem 4.2

The local computation uses Paper I's general-weight resolution formula. An
indicator weight recovers a point of the original fibre for each nondegenerate
label. The residue-field count then converts the sums on the RV pieces into
the terms of the uniform formula.

The coded certificate proves the strong property `PD` and descends to henselian
substructures. The ambient augmented resolution and the value-group normal
forms are constructed separately. `Claim42RVDecomposition` states the
construction of the coded RV pieces over the generated base.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal ValuativeRel
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4

namespace SpecializingHK.PaperII.Section4

open Lean Elab Command in
local elab "open_claim_volume_lemmas" : command => do
  let names := [
    (mkPrivateNameCore `SpecializingHK.PaperI.Section4.Volumes
      `SpecializingHK.PaperI.Section4),
    (mkPrivateNameCore `SpecializingHK.PaperI.Section4.ResolutionCert
      `SpecializingHK.PaperI.Section4.ResolutionCode)]
  let pointed := mkPrivateNameCore `SpecializingHK.PaperII.Section3.Thm36Three
    `SpecializingHK.PaperII.Section3.Thm36Three.pointedQE
  modifyScope fun scope =>
    {scope with openDecls := .explicit `pointedQE pointed ::
      (names.map (fun n => .simple n []) ++ scope.openDecls)}

open_claim_volume_lemmas

/-- A tuple of orders in a local field is realized by a product of copies of the
multiplicative group of its residue field. -/
def rvOrderTupleEquiv (L : PointedLocalField) {n : ℕ} (γ : Fin n → ℤ) :
    (Fin n → (𝓀[L.carrier])ˣ) ≃
      {t : Fin n → RVLUnit L.carrier // (fun i => vrvZ L.carrier (t i)) = γ} where
  toFun a := ⟨fun i => (rvOrderFibreEquiv L (γ i) (a i)).val,
    funext fun i => (rvOrderFibreEquiv L (γ i) (a i)).property⟩
  invFun t i := (rvOrderFibreEquiv L (γ i)).symm ⟨t.val i, congrFun t.property i⟩
  left_inv a := funext fun i => (rvOrderFibreEquiv L (γ i)).symm_apply_apply (a i)
  right_inv t := Subtype.ext (funext fun i =>
    congrArg Subtype.val ((rvOrderFibreEquiv L (γ i)).apply_symm_apply
      ⟨t.val i, congrFun t.property i⟩))

private theorem residueTuple_card (L : PointedLocalField) (n : ℕ) :
    (Nat.card (Fin n → (𝓀[L.carrier])ˣ) : ℝ≥0∞) = ((L.q : ℝ≥0∞) - 1) ^ n := by
  let := Fintype.ofFinite (𝓀[L.carrier])ˣ
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    ← Nat.card_eq_fintype_card, Nat.card_units]
  change ((L.q - 1 : ℕ) : ℝ≥0∞) ^ n = ((L.q : ℝ≥0∞) - 1) ^ n
  rw [ENNReal.natCast_sub, Nat.cast_one]

/-- The RV tuples whose order lies in a given set of integer tuples. -/
abbrev RVOrderPreimage (L : PointedLocalField) {n : ℕ} (Δ : Set (Fin n → ℤ)) :=
  {t : Fin n → RVLUnit L.carrier // (fun i => vrvZ L.carrier (t i)) ∈ Δ}

/-- Grouping RV tuples by their orders gives one copy of the same finite residue
tuple space for every integer order tuple. -/
def rvOrderPreimageEquiv (L : PointedLocalField) {n : ℕ} (Δ : Set (Fin n → ℤ)) :
    (Δ × (Fin n → (𝓀[L.carrier])ˣ)) ≃ RVOrderPreimage L Δ := by
  let order (t : RVOrderPreimage L Δ) : Δ := ⟨fun i => vrvZ L.carrier (t.val i), t.property⟩
  let fibre (γ : Δ) :
      {t : Fin n → RVLUnit L.carrier // (fun i => vrvZ L.carrier (t i)) = γ.val} ≃
        {t : RVOrderPreimage L Δ // order t = γ} :=
    { toFun := fun t => ⟨⟨t.val, t.property.symm ▸ γ.property⟩, Subtype.ext t.property⟩
      invFun := fun t => ⟨t.val.val, congrArg Subtype.val t.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Equiv.sigmaEquivProd _ _).symm.trans
    ((Equiv.sigmaCongrRight fun γ => (rvOrderTupleEquiv L γ.val).trans (fibre γ)).trans
      (Equiv.sigmaFiberEquiv order))

/-- Summation over an RV product with an order-dependent summand, including when the
residue factor is empty or the order sum is infinite. -/
theorem tsum_rvOrderPreimage (L : PointedLocalField) {n : ℕ}
    (V : Set (Fin n → L.RV)) {d : ℕ} (Δ : Set (Fin d → ℤ)) (f : Δ → ℝ≥0∞) :
    (∑' a : V × RVOrderPreimage L Δ, f ⟨_, a.2.property⟩) =
      (V.encard : ℝ≥0∞) * ((L.q : ℝ≥0∞) - 1) ^ d * ∑' γ : Δ, f γ := by
  let e := (Equiv.refl V).prodCongr (rvOrderPreimageEquiv L Δ)
  rw [← e.tsum_eq, ENNReal.tsum_prod']
  have he (a : V) (z : Δ × (Fin d → (𝓀[L.carrier])ˣ)) :
      (⟨_, (e (a, z)).2.property⟩ : Δ) = z.1 :=
    Subtype.ext (rvOrderTupleEquiv L z.1.val z.2).property
  simp only [he]
  have hcard : (ENat.card (Fin d → (𝓀[L.carrier])ˣ) : ℝ≥0∞) =
      ((L.q : ℝ≥0∞) - 1) ^ d := by
    rw [ENat.card_eq_coe_natCard]
    exact residueTuple_card L d
  simp only [ENNReal.tsum_prod', ENNReal.tsum_const (α := Fin d → (𝓀[L.carrier])ˣ),
    hcard, ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_const, ENat.card_coe_set_eq, mul_left_comm, mul_assoc]

section LocalResolution

variable {p k l : ℕ} {A : VFCode p 0 k}
  {G : Fin l → LRVpt.Formula (((Fin p ⊕ Fin 0) ⊕ (Fin k ⊕ Fin A.m)) ⊕ (Fin 1 ⊕ Fin 0))}
  {T : ResolutionCode p 0 k} {L : PointedLocalField} {b : Fin p → L.carrier}

private theorem vfTupleL_eq_some {α : Type} {n : ℕ}
    {φ : LRVpt.Formula (α ⊕ (Fin n ⊕ Fin 0))} {s : α → L.K}
    {z : Fin n → L.carrier} (hz : Holds L.pt φ (Sum.elim s (L.assign z Fin.elim0)))
    (hu : ∀ z', Holds L.pt φ (Sum.elim s (L.assign z' Fin.elim0)) → z' = z) :
    vfTupleL φ L s = some z := by
  have h : ∃! z, Holds L.pt φ (Sum.elim s (L.assign z Fin.elim0)) := ⟨z, hz, hu⟩
  rw [vfTupleL, dite_eq_left h, hu _ h.choose_spec.1]

/-- Chosen values of the graphs of the functions in the integrand. -/
def graphValuesL (A : VFCode p 0 k)
    (G : Fin l → LRVpt.Formula (((Fin p ⊕ Fin 0) ⊕ (Fin k ⊕ Fin A.m)) ⊕ (Fin 1 ⊕ Fin 0)))
    (L : PointedLocalField) (b : Fin p → L.carrier) (x : Fin k → L.carrier)
    (t : Fin A.m → L.RV) (j : Fin l) : L.carrier :=
  ((vfTupleL (G j) L (A.assignL L b Fin.elim0 x t)).getD 0) 0

/-- The old RV coordinates followed by the RV images of the functions. -/
def augmentedRVEquiv (hm : T.m = A.m + l) (L : PointedLocalField) :
    ((Fin A.m → L.RV) × (Fin l → L.RV)) ≃ (Fin T.m → L.RV) :=
  (Fin.appendEquiv A.m l).trans ((finCongr hm.symm).arrowCongr (Equiv.refl L.RV))

/-- Local interpretation of the augmented domain and its weight. -/
structure AugmentedResolutionLaws (A : VFCode p 0 k)
    (G : Fin l → LRVpt.Formula (((Fin p ⊕ Fin 0) ⊕ (Fin k ⊕ Fin A.m)) ⊕ (Fin 1 ⊕ Fin 0)))
    (T : ResolutionCode p 0 k) (hm : T.m = A.m + l)
    (L : PointedLocalField) (b : Fin p → L.carrier) : Prop where
  functions : ∀ t x, x ∈ A.fibreL L b Fin.elim0 t →
    ∀ j, DefinesNonzeroVFL (G j) L (A.assignL L b Fin.elim0 x t)
  domain : ∀ t r x, x ∈ T.vfCode.fibreL L b Fin.elim0 (augmentedRVEquiv hm L (t, r)) ↔
    x ∈ A.fibreL L b Fin.elim0 t ∧ r = fun j => rvL L.carrier (graphValuesL A G L b x t j)
  form : ∀ t r x, x ∈ T.vfCode.fibreL L b Fin.elim0 (augmentedRVEquiv hm L (t, r)) →
    T.vfCode.formL L b Fin.elim0 x (augmentedRVEquiv hm L (t, r)) =
      A.formL L b Fin.elim0 x t

/-- The nondegenerate labels of the resolution. -/
abbrev ResolutionLabelsL (T : ResolutionCode p 0 k) (L : PointedLocalField)
    (b : Fin p → L.carrier) :=
  {u : Fin (k + T.l) → L.RV //
    Holds L.pt T.labels (Sum.elim (L.assign b Fin.elim0) (L.rvAssign u)) ∧
      ∀ i : Fin k, u (Fin.castAdd T.l i) ≠ none}

/-- The sum of the orders of the first (k) coordinates of a nondegenerate label. -/
def labelOrderL (u : ResolutionLabelsL T L b) : ℤ :=
  ∑ i : Fin k, (vrv L.carrier (u.val (Fin.castAdd T.l i))).untopD 0

private theorem labelOrderL_cast (u : ResolutionLabelsL T L b) :
    (∑ i : Fin k, vrv L.carrier (u.val (Fin.castAdd T.l i))) =
      (labelOrderL u : WithTop ℤ) := by
  rw [labelOrderL, WithTop.coe_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := u.property.2 i
  cases h : u.val (Fin.castAdd T.l i) with
  | none => exact (hi h).elim
  | some t => rfl

/-- The coordinates inherited from the augmented domain, followed by the presentation
coordinate, occur on a point of the initial domain for every nondegenerate label. -/
theorem exists_point_of_label (hT : T.IsQF) (hcert : L.HoldsAt T.cert b Fin.elim0)
    (u : ResolutionLabelsL T L b) :
    ∃ t x, x ∈ T.vfCode.fibreL L b Fin.elim0 t ∧
      Fin.snoc t (T.tauL L b Fin.elim0 x t) = u.val ∘ T.keptIndex := by
  classical
  by_contra! hn
  let W (v : Fin (T.m + 1) → L.RV) : ℝ≥0∞ := if v = u.val ∘ T.keptIndex then 1 else 0
  have hvol := T.volume_eq hT L b Fin.elim0 hcert W
  have hzero (t : Fin T.m → L.RV) :
      (∫⁻ x in T.vfCode.fibreL L b Fin.elim0 t,
        W (Fin.snoc t (T.tauL L b Fin.elim0 x t)) ∂haarPi L.carrier k) = 0 := by
    have hm : MeasurableSet (T.vfCode.fibreL L b Fin.elim0 t) := borel L T.dom hT.1 b Fin.elim0 t
    calc
      _ = ∫⁻ _ in T.vfCode.fibreL L b Fin.elim0 t, (0 : ℝ≥0∞) ∂haarPi L.carrier k :=
        setLIntegral_congr_fun hm (fun x hx => ite_eq_right (hn t x hx))
      _ = 0 := lintegral_zero
  simp only [hzero, tsum_zero] at hvol
  have hterm := ENNReal.le_tsum
    (f := fun v : ResolutionLabelsL T L b => W (v.val ∘ T.keptIndex) *
      qpow L.carrier (∑ i : Fin k, vrv L.carrier (v.val (Fin.castAdd T.l i)))) u
  rw [← hvol, show W (u.val ∘ T.keptIndex) = 1 by simp [W], one_mul,
    labelOrderL_cast, qpow_coe] at hterm
  have hq : (L.q : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans (one_lt_q L.carrier)).ne'
  exact (not_le_of_gt (ENNReal.zpow_pos hq (ENNReal.natCast_ne_top _) _)) hterm

/-- The (G) coordinates among the nondegenerate labels. -/
def labelGraphsL (hm : T.m = A.m + l) (u : ResolutionLabelsL T L b) : Fin l → L.RV :=
  ((augmentedRVEquiv hm L).symm (u.val ∘ T.keptIndex ∘ Fin.castSucc)).2

/-- Shared pointwise calculation for the summand and the exponent witness. -/
theorem label_lifts_to_A (hm : T.m = A.m + l)
    (hT : T.IsQF) (hcert : L.HoldsAt T.cert b Fin.elim0)
    (hA : AugmentedResolutionLaws A G T hm L b) (u : ResolutionLabelsL T L b) :
    ∃ t x, x ∈ A.fibreL L b Fin.elim0 t ∧
      A.formL L b Fin.elim0 x t = dividedOrder L T.pres.n (u.val T.tauIndex) ∧
      ∀ j, graphValuesL A G L b x t j ≠ 0 ∧
        Holds L.pt (G j) (Sum.elim (A.assignL L b Fin.elim0 x t)
          (L.assign ![graphValuesL A G L b x t j] Fin.elim0)) ∧
        labelGraphsL hm u j = rvL L.carrier (graphValuesL A G L b x t j) := by
  obtain ⟨v, x, hx, hv⟩ := exists_point_of_label hT hcert u
  let a := (augmentedRVEquiv hm L).symm v
  have ha : augmentedRVEquiv hm L a = v := (augmentedRVEquiv hm L).apply_symm_apply v
  have hx' : x ∈ T.vfCode.fibreL L b Fin.elim0 (augmentedRVEquiv hm L (a.1, a.2)) :=
    ha.symm ▸ hx
  obtain ⟨hdom, hr⟩ := (hA.domain _ _ _).mp hx'
  have hkeep : u.val ∘ T.keptIndex ∘ Fin.castSucc = v :=
    calc
      _ = Fin.snoc v (T.tauL L b Fin.elim0 x v) ∘ Fin.castSucc :=
        congrArg (fun z => z ∘ Fin.castSucc) hv.symm
      _ = v := Fin.snoc_comp_castSucc
  have htau : T.tauL L b Fin.elim0 x v = u.val T.tauIndex := by
    simpa only [Fin.snoc_last, ResolutionCode.tauIndex, Function.comp_apply] using
      congrFun hv (Fin.last T.m)
  refine ⟨a.1, x, hdom, ?_, fun j => ?_⟩
  · rw [← hA.form _ _ _ hx', show augmentedRVEquiv hm L (a.1, a.2) = v from ha,
      formL_eq_dividedOrder T L b Fin.elim0 hcert x v hx, htau]
  · obtain ⟨z, hz, hzG, hzUnique⟩ := hA.functions _ _ hdom j
    have hs := vfTupleL_eq_some hzG hzUnique
    have hval : graphValuesL A G L b x a.1 j = z 0 := by simp [graphValuesL, hs]
    refine ⟨hval.symm ▸ hz 0, ?_, ?_⟩
    · rw [hval, show (![z 0] : Fin 1 → L.carrier) = z from
        funext fun i => by rw [Fin.eq_zero i]; rfl]
      exact hzG
    · exact (congrArg (fun v' => ((augmentedRVEquiv hm L).symm v').2 j) hkeep).trans
        (congrFun hr j)

/-- The weight on the RV coordinates retained by the resolution. -/
def augmentedWeightL (hm : T.m = A.m + l) (s : Fin l → ℝ)
    (v : Fin (T.m + 1) → L.RV) : ℝ≥0∞ :=
  qpowQ L.carrier (dividedOrder L T.pres.n (v (Fin.last T.m))) *
    ∏ j, (qpow L.carrier (vrv L.carrier
      (((augmentedRVEquiv hm L).symm (v ∘ Fin.castSucc)).2 j))) ^ s j

/-- Equation (4.3) with the label summand given by the coordinates of the resolution. -/
theorem unifLHS_eq_resolution_sum (hm : T.m = A.m + l)
    (hT : T.IsQF) (hcert : L.HoldsAt T.cert b Fin.elim0)
    (hA : AugmentedResolutionLaws A G T hm L b) (s : Fin l → ℝ) :
    unifLHS A G L b s =
      ∑' u : ResolutionLabelsL T L b, augmentedWeightL (L := L) hm s (u.val ∘ T.keptIndex) *
        qpow L.carrier (labelOrderL u) := by
  let := countableRV L
  let W := augmentedWeightL (L := L) hm s
  have hf := T.volume_eq hT L b Fin.elim0 hcert W
  simp only [labelOrderL_cast] at hf
  rw [← hf, unifLHS, ← (augmentedRVEquiv hm L).tsum_eq, ENNReal.tsum_prod']
  apply tsum_congr
  intro t
  let F (r : Fin l → L.RV) := T.vfCode.fibreL L b Fin.elim0 (augmentedRVEquiv hm L (t, r))
  have hmeas (r : Fin l → L.RV) : MeasurableSet (F r) := borel L T.dom hT.1 b Fin.elim0 _
  have hcover : A.fibreL L b Fin.elim0 t = ⋃ r, F r := Set.ext fun x => by
    simp only [Set.mem_iUnion, F, hA.domain]
    exact ⟨fun hx => ⟨_, hx, rfl⟩, fun ⟨_, hx, _⟩ => hx⟩
  have hdis : Pairwise (fun r r' => Disjoint (F r) (F r')) := by
    intro r r' hne
    exact Set.disjoint_left.mpr fun x hx hy =>
      hne (((hA.domain _ _ _).mp hx).2.trans ((hA.domain _ _ _).mp hy).2.symm)
  rw [hcover, lintegral_iUnion hmeas hdis]
  apply tsum_congr
  intro r
  apply setLIntegral_congr_fun (hmeas r)
  intro x hx
  have ⟨hdom, hr⟩ := (hA.domain _ _ _).mp hx
  have htail :
      (Fin.snoc (augmentedRVEquiv hm L (t, r))
        (T.tauL L b Fin.elim0 x (augmentedRVEquiv hm L (t, r)))) ∘ Fin.castSucc =
        augmentedRVEquiv hm L (t, r) := funext fun i => Fin.snoc_castSucc _ _ i
  have hq (j : Fin l) :
      absGraphL (G j) L (A.assignL L b Fin.elim0 x t) = qpow L.carrier (vrv L.carrier (r j)) := by
    obtain ⟨z, _, hz, hu⟩ := hA.functions t x hdom j
    have hs := vfTupleL_eq_some hz hu
    simp only [absGraphL, hs, absL, hr, graphValuesL, Option.getD_some, vrv_rv]
  simp only [W, augmentedWeightL, Fin.snoc_last, htail, Equiv.symm_apply_apply, integrandL, hq]
  rw [← formL_eq_dividedOrder T L b Fin.elim0 hcert _ _ hx, hA.form t r x hx]

end LocalResolution

section LocalDecomposition

variable {p k l r : ℕ} {A : VFCode p 0 k}
  {G : Fin l → LRVpt.Formula (((Fin p ⊕ Fin 0) ⊕ (Fin k ⊕ Fin A.m)) ⊕ (Fin 1 ⊕ Fin 0))}
  {T : ResolutionCode p 0 k} {L : PointedLocalField} {b : Fin p → L.carrier}
  {D : Fin r → UnifTerm p l}

/-- The pairs `(v, t)` in the image of a piece of the decomposition. -/
abbrev UnifPieceL (D : UnifTerm p l) (L : PointedLocalField) (b : Fin p → L.carrier) :=
  fibreRVL D.V L b × RVOrderPreimage L (D.deltaL L b)

private abbrev pieceOrder {D : UnifTerm p l} (a : UnifPieceL D L b) : Fin D.ℓ → ℤ :=
  fun i => vrvZ L.carrier (a.2.val i)

/-- The partition and bijections in the certificate, with their order identities. -/
structure LabelDecompositionL (T : ResolutionCode p 0 k) (hm : T.m = A.m + l)
    (D : Fin r → UnifTerm p l) (L : PointedLocalField) (b : Fin p → L.carrier) where
  equiv : (Σ i, UnifPieceL (D i) L b) ≃ ResolutionLabelsL T L b
  weight : ∀ i a, let u := equiv ⟨i, a⟩
    dividedOrder L T.pres.n (u.val T.tauIndex) + (((labelOrderL u : ℤ) : ℚ) : WithTop ℚ) =
      (linForm (D i).h (Fin.append (pieceOrder a) ((D i).expL L b)) : WithTop ℚ)
  graphs : ∀ i a j, let u := equiv ⟨i, a⟩
    (vrv L.carrier (labelGraphsL hm u j)).map (fun n : ℤ => (n : ℚ)) =
      (linForm ((D i).g j) (Fin.append (pieceOrder a) ((D i).expL L b)) : WithTop ℚ)

private theorem rpow_neg_sum (L : PointedLocalField) {ι : Type} [Fintype ι] (f : ι → ℝ) :
    (L.q : ℝ≥0∞) ^ (-(∑ i, f i)) = ∏ i, (L.q : ℝ≥0∞) ^ (-f i) := by
  classical
  have hq : (L.q : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans (one_lt_q L.carrier)).ne'
  rw [← Finset.sum_neg_distrib]
  suffices ∀ S : Finset ι, (L.q : ℝ≥0∞) ^ (∑ i ∈ S, -f i) =
      ∏ i ∈ S, (L.q : ℝ≥0∞) ^ (-f i) from this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha,
      ENNReal.rpow_add _ _ hq (ENNReal.natCast_ne_top _), ih]

private theorem LabelDecompositionL.summand {hm : T.m = A.m + l}
    (C : LabelDecompositionL T hm D L b) (s : Fin l → ℝ)
    (i : Fin r) (a : UnifPieceL (D i) L b) :
    let u := C.equiv ⟨i, a⟩
    augmentedWeightL (L := L) hm s (u.val ∘ T.keptIndex) * qpow L.carrier (labelOrderL u) =
      (L.q : ℝ≥0∞) ^ (-((D i).expo L b s (pieceOrder a))) := by
  let u := C.equiv ⟨i, a⟩
  let Q : ℝ≥0∞ := L.q
  let e := Fin.append (pieceOrder a) ((D i).expL L b)
  have hQ : Q ≠ 0 := by
    change (L.q : ℝ≥0∞) ≠ 0
    exact_mod_cast (zero_lt_one.trans (one_lt_q L.carrier)).ne'
  have hgraph (j : Fin l) :
      qpow L.carrier (vrv L.carrier (labelGraphsL hm u j)) =
        Q ^ (-(linForm ((D i).g j) e : ℝ)) := by
    have h := C.graphs i a j
    change (vrv L.carrier (labelGraphsL hm u j)).map (fun n : ℤ => (n : ℚ)) = _ at h
    cases he : vrv L.carrier (labelGraphsL hm u j) using WithTop.recTopCoe with
    | top => rw [he] at h; exact (WithTop.top_ne_coe h).elim
    | coe n =>
      rw [he] at h
      have hn : (n : ℚ) = linForm ((D i).g j) e := WithTop.coe_inj.mp h
      rw [← hn, ← qpowQ_coe_int]
      rfl
  have hp (j : Fin l) :
      (Q ^ (-(linForm ((D i).g j) e : ℝ))) ^ (s j) =
        Q ^ (-(s j * (linForm ((D i).g j) e : ℝ))) := by
    rw [← ENNReal.rpow_mul, neg_mul, mul_comm (linForm ((D i).g j) e : ℝ)]
  change (qpowQ L.carrier (dividedOrder L T.pres.n (u.val T.tauIndex)) *
    ∏ j, (qpow L.carrier (vrv L.carrier (labelGraphsL hm u j))) ^ s j) *
    qpow L.carrier (labelOrderL u) = _
  rw [mul_right_comm, ← qpowQ_coe_int, ← qpowQ_add_local, C.weight i a]
  simp only [hgraph, hp, UnifTerm.expo]
  change Q ^ (-(linForm (D i).h e : ℝ)) *
    (∏ j, Q ^ (-(s j * (linForm ((D i).g j) e : ℝ)))) =
      Q ^ (-(linForm (D i).h e + ∑ j, s j * (linForm ((D i).g j) e : ℝ)))
  dsimp only [Q]
  rw [← rpow_neg_sum, ← ENNReal.rpow_add _ _ hQ (ENNReal.natCast_ne_top _), ← neg_add]

set_option maxHeartbeats 800000 in
/-- The local implication of clauses (a)–(d), including the exponent witness. -/
theorem pd_of_resolution_decomposition {hm : T.m = A.m + l}
    (hT : T.IsQF) (hcert : L.HoldsAt T.cert b Fin.elim0)
    (hA : AugmentedResolutionLaws A G T hm L b)
    (hc : ∀ i, DefinesNonzeroVFL (D i).c L (L.assign b Fin.elim0))
    (hV : ∀ i, VrvConstL (D i).V L b)
    (C : LabelDecompositionL T hm D L b) : PD A G D L b Fin.elim0 := by
  refine ⟨hc, hV, hA.functions, ?_, ?_⟩
  · intro i hv γ hγ
    obtain ⟨v, hv⟩ := hv
    let t := rvOrderTupleEquiv L γ (fun _ => 1)
    let a : UnifPieceL (D i) L b := (⟨v, hv⟩, ⟨t.val, t.property.symm ▸ hγ⟩)
    let u := C.equiv ⟨i, a⟩
    have he : pieceOrder a = γ := t.property
    obtain ⟨t', x, hx, hw, hg⟩ := label_lifts_to_A hm hT hcert hA u
    refine ⟨t', x, labelOrderL u, hx, ?_, fun j => ?_⟩
    · have hh := C.weight i a
      rw [he] at hh
      exact (congrArg (fun w => w + (((labelOrderL u : ℤ) : ℚ) : WithTop ℚ)) hw).trans hh
    · obtain ⟨hz, hzG, hzrv⟩ := hg j
      refine ⟨_, hz, hzG, ?_⟩
      have hh := C.graphs i a j
      change (vrv L.carrier (labelGraphsL hm u j)).map (fun n : ℤ => (n : ℚ)) = _ at hh
      rw [he, hzrv, vrv_rv, ord_of_ne_zero hz] at hh
      exact (WithTop.coe_inj.mp hh).symm
  · intro s _
    rw [unifLHS_eq_resolution_sum hm hT hcert hA, ← C.equiv.tsum_eq, ENNReal.tsum_sigma']
    simp only [C.summand, tsum_fintype]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold UnifTerm.valueL
    exact tsum_rvOrderPreimage L (fibreRVL (D i).V L b) ((D i).deltaL L b)
      (fun γ => (L.q : ℝ≥0∞) ^ (-((D i).expo L b s γ)))

end LocalDecomposition

/-- Quantifier elimination transfers ambient truth at a fixed quantifier-free type.
A downward formula then holds at every realization of that type in HEN₀. -/
theorem holds_HEN0_of_same_qf_type {α K M : Type} [LRV.Structure K] [LRV.Structure M]
    {ϖ : K} {ϖM : M} {b : α → K} {b' : α → M}
    {Θ : LRVpt.Formula α} (hΘ : Downward Θ)
    (hK : ModelsTheory ϖ ACVFpt) (hM : ModelsTheory ϖM HEN0)
    (hType : ∀ φ : LRVpt.Formula α, φ.IsQF → (Holds ϖ φ b ↔ Holds ϖM φ b'))
    (h : Holds ϖ Θ b) : Holds ϖM Θ b' := by
  obtain ⟨R, e, he⟩ := exists_henRealization ϖM hM
  obtain ⟨φ, hφ, hqe⟩ := pointedQE Θ
  have hb : Holds ϖ φ b := (hqe K ϖ hK b).mpr h
  have hb' : Holds R.basePt φ (e ∘ b') := he ▸ (holds_equiv e φ b').mpr ((hType φ hφ).mp hb)
  have hR := (holds_substructure_iff_of_isQF R.S.base R.mem hφ (e ∘ b')).mp hb'
  have hAmb := (hqe R.M R.ϖ R.models_ACVFpt (Subtype.val ∘ (e ∘ b'))).mp hR
  exact (holds_equiv e Θ b').mp (he.symm ▸ R.holds_base_of_downward hΘ (e ∘ b') hAmb)

section GammaFormula

variable {α : Type} {n : ℕ}

/-- A product of natural powers for one side of a linear comparison in the value group. -/
private def orderProduct (a : Fin n → ℕ) (t : Fin n → LRVpt.Term α) : LRVpt.Term α :=
  rvProdTerm fun i => rvPowTerm (t i) (a i)

private def orderAtom (t : Fin n → LRVpt.Term α) : GammaHomogeneousAtom n → LRVpt.Formula α
  | .eqOne a => vrvEqF (orderProduct (fun i => (a i).toNat) t)
      (orderProduct (fun i => (-a i).toNat) t)
  | .oneLt a => ∼(PtTerm.le (orderProduct (fun i => (a i).toNat) t)
      (orderProduct (fun i => (-a i).toNat) t))

/-- A homogeneous normal form lifted to nonzero RV coordinates. Negative coefficients
are moved to the other side of each comparison. -/
def gammaNormalFormFormula (Δ : GammaNormalForm n) (t : Fin n → LRVpt.Term α) : LRVpt.Formula α :=
  (Δ.map fun S => (S.map (orderAtom t)).foldr (· ⊓ ·) ⊤).foldr (· ⊔ ·) ⊥

theorem gammaNormalFormFormula_isQF (Δ : GammaNormalForm n) (t : Fin n → LRVpt.Term α) :
    (gammaNormalFormFormula Δ t).IsQF := by
  have hle (s t : LRVpt.Term α) : (PtTerm.le s t).IsQF :=
    (BoundedFormula.IsAtomic.rel _ _).isQF
  have ha (a : GammaHomogeneousAtom n) : (orderAtom t a).IsQF := by
    cases a with
    | eqOne a => exact (hle _ _).inf (hle _ _)
    | oneLt a => exact (hle _ _).not
  have hsys (S : GammaHomogeneousSystem n) : ((S.map (orderAtom t)).foldr (· ⊓ ·) ⊤).IsQF := by
    induction S with
    | nil => exact BoundedFormula.IsQF.top
    | cons a S ih => exact (ha a).inf ih
  induction Δ with
  | nil => exact BoundedFormula.isQF_bot
  | cons S Δ ih => exact (hsys S).sup ih

private theorem realize_orderProduct (L : PointedLocalField) (a : α → L.K)
    (e : Fin n → ℕ) (t : Fin n → LRVpt.Term α) (u : Fin n → RVLUnit L.carrier)
    (hu : ∀ i, (t i).realize (M := Pointed L.K L.pt) a = Sum.inr (some (u i))) :
    ∃ v : RVLUnit L.carrier, (orderProduct e t).realize (M := Pointed L.K L.pt) a = Sum.inr (some v) ∧
      vrvZ L.carrier v = ∑ i, (e i : ℤ) * vrvZ L.carrier (u i) := by
  choose s hs horders using fun i => realizeRvPow L a (t i) (some (u i)) (hu i) (e i)
  obtain ⟨v, hv, hvorder⟩ := realizeRvProd L a (fun i => rvPowTerm (t i) (e i)) s hs
  have hord : vrv L.carrier v = ((∑ i, (e i : ℤ) * vrvZ L.carrier (u i)) : ℤ) := by
    rw [hvorder, WithTop.coe_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [horders i]
    change e i • ((vrvZ L.carrier (u i) : ℤ) : WithTop ℤ) = _
    rw [← WithTop.coe_nsmul, nsmul_eq_mul]
  cases v with
  | none => exact (WithTop.top_ne_coe hord).elim
  | some v => exact ⟨v, hv, WithTop.coe_inj.mp hord⟩

private theorem holds_le_of_rv_orders (L : PointedLocalField) (a : α → L.K)
    (s t : LRVpt.Term α) (u v : RVLUnit L.carrier)
    (hu : s.realize (M := Pointed L.K L.pt) a = Sum.inr (some u))
    (hv : t.realize (M := Pointed L.K L.pt) a = Sum.inr (some v)) :
    Holds L.pt (PtTerm.le s t) a ↔ vrvZ L.carrier u ≤ vrvZ L.carrier v := by
  obtain ⟨x, hx, hxu⟩ := RVCalc.rv_surjective (vL L.carrier) u
  obtain ⟨y, hy, hyv⟩ := RVCalc.rv_surjective (vL L.carrier) v
  rw [holdsLe L a s t _ _ hu hv, ← hxu, ← hyv, RVCalc.vrv_rv, RVCalc.vrv_rv,
    vrvZ_rv hx hxu, vrvZ_rv hy hyv]
  exact vL_le_iff hy hx

private theorem orderProduct_compare (L : PointedLocalField) (a : α → L.K)
    (e : Fin n → ℤ) (t : Fin n → LRVpt.Term α) (u : Fin n → RVLUnit L.carrier)
    (hu : ∀ i, (t i).realize (M := Pointed L.K L.pt) a = Sum.inr (some (u i))) :
    let s := orderProduct (fun i => (e i).toNat) t
    let r := orderProduct (fun i => (-e i).toNat) t
    (Holds L.pt (vrvEqF s r) a ↔ (∑ i, e i * vrvZ L.carrier (u i)) = 0) ∧
    (Holds L.pt (∼(PtTerm.le s r)) a ↔ 0 < ∑ i, e i * vrvZ L.carrier (u i)) := by
  obtain ⟨v, hv, hvo⟩ := realize_orderProduct L a (fun i => (e i).toNat) t u hu
  obtain ⟨w, hw, hwo⟩ := realize_orderProduct L a (fun i => (-e i).toNat) t u hu
  have hd : (∑ i, e i * vrvZ L.carrier (u i)) = vrvZ L.carrier v - vrvZ L.carrier w := by
    rw [hvo, hwo, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← sub_mul]
    congr 1
    omega
  have h₁ := holds_le_of_rv_orders L a _ _ v w hv hw
  have h₂ := holds_le_of_rv_orders L a _ _ w v hw hv
  exact ⟨by
    rw [vrvEqF, holdsInf, h₁, h₂, hd, sub_eq_zero, le_antisymm_iff],
    by simp only [holdsNot, h₁, hd, sub_pos, not_le]⟩

/-- The RV normal-form formula tests the rational normal form on the integer orders
of nonzero RV tuples in a local field. -/
theorem holds_gammaNormalFormFormula_L (L : PointedLocalField) (a : α → L.K)
    (Δ : GammaNormalForm n) (t : Fin n → LRVpt.Term α) (u : Fin n → RVLUnit L.carrier)
    (hu : ∀ i, (t i).realize (M := Pointed L.K L.pt) a = Sum.inr (some (u i))) :
    Holds L.pt (gammaNormalFormFormula Δ t) a ↔
      (fun i => (vrvZ L.carrier (u i) : ℚ)) ∈ Δ.eval ℚ := by
  have ha (e : Fin n → ℤ) :
      (∑ i, e i • (vrvZ L.carrier (u i) : ℚ)) =
        ((∑ i, e i * vrvZ L.carrier (u i) : ℤ) : ℚ) := by
    simp only [Int.cast_sum, Int.cast_mul, zsmul_eq_mul]
  have hAtom (A : GammaHomogeneousAtom n) : Holds L.pt (orderAtom t A) a ↔
      A.HoldsIn (fun i => (vrvZ L.carrier (u i) : ℚ)) := by
    cases A with
    | eqOne e =>
      rw [orderAtom, (orderProduct_compare L a e t u hu).1, GammaHomogeneousAtom.HoldsIn, ha]
      exact Int.cast_eq_zero.symm
    | oneLt e =>
      rw [orderAtom, (orderProduct_compare L a e t u hu).2, GammaHomogeneousAtom.HoldsIn, ha]
      exact Int.cast_pos.symm
  have hSystem (S : GammaHomogeneousSystem n) :
      Holds L.pt ((S.map (orderAtom t)).foldr (· ⊓ ·) ⊤) a ↔
        GammaHomogeneousSystem.HoldsIn (fun i => (vrvZ L.carrier (u i) : ℚ)) S := by
    induction S with
    | nil => simp [Holds, GammaHomogeneousSystem.HoldsIn]
    | cons e S ih =>
      simp only [List.map_cons, List.foldr_cons, holdsInf, hAtom, ih,
        GammaHomogeneousSystem.HoldsIn, List.forall_mem_cons]
  induction Δ with
  | nil => simp [gammaNormalFormFormula, Holds, GammaNormalForm.eval]
  | cons S Δ ih =>
    simp only [gammaNormalFormFormula, GammaNormalForm.eval, Set.mem_ofPred_eq,
      List.map_cons, List.foldr_cons, holdsSup, hSystem, List.exists_mem_cons_iff] at ih ⊢
    exact or_congr Iff.rfl ih

end GammaFormula

section GraphFormula

variable {α : Type} {n : ℕ}

private def outputsNonzero (φ : LRVpt.Formula (α ⊕ (Fin n ⊕ Fin 0))) :
    LRVpt.Formula (α ⊕ (Fin n ⊕ Fin 0)) :=
  φ.imp (Formula.iInf fun i : Fin n =>
    ∼((Term.var (Sum.inr (Sum.inl i))).equal (Term.func (Sum.inl Fn.vfZero) Fin.elim0)))

/-- The function clause for a VF-valued graph with nonzero coordinates. -/
def definesNonzeroVFFormula (φ : LRVpt.Formula (α ⊕ (Fin n ⊕ Fin 0))) : LRVpt.Formula α :=
  exUniqueT φ ⊓ allT (outputsNonzero φ)

theorem definesNonzeroVFFormula_downward {φ : LRVpt.Formula (α ⊕ (Fin n ⊕ Fin 0))}
    (hφ : φ.IsQF) : Downward (definesNonzeroVFFormula φ) :=
  (downward_exUniqueT hφ).inf
    ((downward_of_isQF (hφ.imp (qfInf _ fun _ => (qfEq _ _).not))).allT)

theorem holds_definesNonzeroVFFormula {K : Type} [LRV.Structure K] (pt : K)
    (φ : LRVpt.Formula (α ⊕ (Fin n ⊕ Fin 0))) (a : α → K) :
    Holds pt (definesNonzeroVFFormula φ) a ↔ DefinesNonzeroVF pt φ a := by
  have hn (z : Fin n ⊕ Fin 0 → K) :
      Holds pt (outputsNonzero φ) (Sum.elim a z) ↔
        (Holds pt φ (Sum.elim a z) → ∀ i, z (Sum.inl i) ≠ iVFZero) := by
    change (outputsNonzero φ).Realize (M := Pointed K pt) (Sum.elim a z) ↔ _
    simp only [outputsNonzero, Formula.realize_imp, Formula.realize_iInf, Formula.realize_not,
      Formula.realize_equal, Term.realize_var, Sum.elim_inr]
    have hzero :
        (Term.func (Sum.inl Fn.vfZero) Fin.elim0 : LRVpt.Term _).realize
          (M := Pointed K pt) (Sum.elim a z) = iVFZero := by
      change Structure.funMap (L := LRV) Fn.vfZero _ = Structure.funMap (L := LRV) Fn.vfZero _
      exact congrArg (Structure.funMap (L := LRV) (M := K) Fn.vfZero) (Subsingleton.elim _ _)
    rw [hzero]
    rfl
  have hsort (z : Fin n → K) : IsSorted (Sum.elim z (Fin.elim0 : Fin 0 → K)) ↔
      ∀ i, iVF (z i) :=
    ⟨fun h => h.1, fun h => ⟨h, fun i => i.elim0⟩⟩
  have hpack (z : Fin n ⊕ Fin 0 → K) :
      Sum.elim (z ∘ Sum.inl) (Fin.elim0 : Fin 0 → K) = z := by
    funext i
    rcases i with i | i
    · rfl
    · exact i.elim0
  have hm (φ ψ : LRVpt.Formula α) : Holds pt (φ ⊓ ψ) a ↔ Holds pt φ a ∧ Holds pt ψ a :=
    Formula.realize_inf
  simp only [definesNonzeroVFFormula, hm, holds_allT, holds_exUniqueT, hn]
  constructor
  · rintro ⟨⟨z, hz, hu⟩, hnon⟩
    refine ⟨z.val ∘ Sum.inl, fun i => ⟨z.property.1 i, hnon _ z.property hz i⟩, ?_, ?_⟩
    · rwa [hpack]
    · intro z' hz' hφ'
      exact congrArg (fun z : {x : Fin n ⊕ Fin 0 → K // IsSorted x} => z.val ∘ Sum.inl)
        (hu ⟨Sum.elim z' Fin.elim0, (hsort z').mpr hz'⟩ hφ')
  · rintro ⟨z, hz, hφ, hu⟩
    let sz : {x : Fin n ⊕ Fin 0 → K // IsSorted x} :=
      ⟨Sum.elim z Fin.elim0, (hsort z).mpr fun i => (hz i).1⟩
    have huniq (z' : Fin n ⊕ Fin 0 → K) (hs : IsSorted z')
        (h : Holds pt φ (Sum.elim a z')) : z' ∘ Sum.inl = z :=
      hu _ hs.1 (by rwa [hpack])
    refine ⟨⟨sz, hφ, fun z' hz' => Subtype.ext ?_⟩, fun z' hs h i => ?_⟩
    · calc
        z'.val = Sum.elim (z'.val ∘ Sum.inl) Fin.elim0 := (hpack _).symm
        _ = sz.val := congrArg (fun v => Sum.elim v Fin.elim0) (huniq _ z'.property hz')
    · change (z' ∘ Sum.inl) i ≠ iVFZero
      rw [huniq _ hs h]
      exact (hz i).2

theorem holds_definesNonzeroVFFormula_L (L : PointedLocalField)
    (φ : LRVpt.Formula (α ⊕ (Fin n ⊕ Fin 0))) (a : α → L.K) :
    Holds L.pt (definesNonzeroVFFormula φ) a ↔ DefinesNonzeroVFL φ L a := by
  rw [holds_definesNonzeroVFFormula]
  have hassign (z : Fin n → L.carrier) :
      Sum.elim (Sum.inl ∘ z : Fin n → L.K) (Fin.elim0 : Fin 0 → L.K) =
        L.assign z Fin.elim0 := by
    funext i
    rcases i with i | i
    · rfl
    · exact i.elim0
  have embed (z : Fin n → L.carrier) :
      (∀ i, iVF (Sum.inl (z i) : L.K) ∧ (Sum.inl (z i) : L.K) ≠ iVFZero) ↔ ∀ i, z i ≠ 0 := by
    rw [ACVFQE.Models.ConcreteValued.vfZero_eq (vL L.carrier)]
    simp only [ne_eq, Sum.inl.injEq, ACVFQE.Models.ConcreteValued.vf_inl, true_and]
  constructor
  · rintro ⟨z, hz, hg, hu⟩
    choose w hw using fun i => ACVFQE.Models.ConcreteValued.of_vf (vL L.carrier) _ (hz i).1
    have hzw : z = Sum.inl ∘ w := funext hw
    subst z
    exact ⟨w, (embed w).mp hz, by rwa [hassign] at hg, fun w' h =>
      funext fun i => Sum.inl.inj (congrFun
        (hu (Sum.inl ∘ w') (fun i => ACVFQE.Models.ConcreteValued.vf_inl (vL L.carrier) _)
          (by rwa [hassign])) i)⟩
  · rintro ⟨z, hz, hg, hu⟩
    refine ⟨Sum.inl ∘ z, (embed z).mpr hz, by rwa [hassign], ?_⟩
    intro z' hs h
    choose w hw using fun i => ACVFQE.Models.ConcreteValued.of_vf (vL L.carrier) _ (hs i)
    have hzw : z' = Sum.inl ∘ w := funext hw
    subst z'
    exact congrArg (fun v => Sum.inl ∘ v) (hu w (by rwa [hassign] at h))

end GraphFormula

section AugmentedDomain

private abbrev VFVars (p k m : ℕ) := (Fin p ⊕ Fin 0) ⊕ (Fin k ⊕ Fin m)
private abbrev VFGraphs {p k : ℕ} (A : VFCode p 0 k) (l : ℕ) :=
  Fin l → LRVpt.Formula (VFVars p k A.m ⊕ (Fin 1 ⊕ Fin 0))

variable {α : Type} {p k l : ℕ} (A : VFCode p 0 k) (G : VFGraphs A l)

private def oldVars : VFVars p k A.m → VFVars p k (A.m + l) :=
  Sum.map id (Sum.map id (Fin.castAdd l))

private def graphAtExtra {m : ℕ} (F : LRVpt.Formula (VFVars p k m ⊕ (Fin 1 ⊕ Fin 0)))
    (f : VFVars p k m → α) (i : α) : LRVpt.Formula α :=
  F.relabel (Sum.elim f (Sum.elim (fun _ => i) Fin.elim0))

private def extraGraphs :
    LRVpt.Formula (VFVars p k (A.m + l) ⊕ (Fin l ⊕ Fin 0)) :=
  Formula.iInf fun j =>
    graphAtExtra (G j) (Sum.inl ∘ oldVars (l := l) A) (Sum.inr (Sum.inl j))

private def extraRVs (A : VFCode p 0 k) (l : ℕ) :
    LRVpt.Formula (VFVars p k (A.m + l) ⊕ (Fin l ⊕ Fin 0)) :=
  Formula.iInf fun j : Fin l =>
    (Term.var (Sum.inl (Sum.inr (Sum.inr (Fin.natAdd A.m j))))).equal
      (PtTerm.rv (Term.var (Sum.inr (Sum.inl j))))

/-- The projection to the augmented RV graph, before quantifier elimination. -/
def augmentedDomainRaw : LRVpt.Formula (VFVars p k (A.m + l)) :=
  A.dom.relabel (oldVars (l := l) A) ⊓ exT (extraGraphs A G ⊓ extraRVs A l)

/-- The VF code with the extra RV coordinates and the pullback of the original form. -/
def augmentedVFCode (ψ : LRVpt.Formula (VFVars p k (A.m + l))) : VFCode p 0 k :=
  ⟨A.m + l, ψ, A.form.relabel (oldVars A)⟩

/-- Quantifier elimination in Step 1 gives a code for the decorated domain. -/
theorem exists_augmentedVFCode (hA : A.IsQF) :
    ∃ ψ : LRVpt.Formula (VFVars p k (A.m + l)), (augmentedVFCode A ψ).IsQF ∧
      ∀ (K : Type) [LRV.Structure K] (pt : K), ModelsTheory pt ACVFpt →
        ∀ v, Holds pt ψ v ↔ Holds pt (augmentedDomainRaw A G) v := by
  obtain ⟨ψ, hψ, hqe⟩ := pointedQE (augmentedDomainRaw A G)
  exact ⟨ψ, ⟨hψ, fun j => isQF_relabel (hA.2 j) _⟩, hqe⟩

/-- Clause (a) for the graphs of the (G_j). -/
def functionGraphsCert : LRVpt.Formula (Fin p ⊕ Fin 0) :=
  allT (A.dom.imp (Formula.iInf fun j => definesNonzeroVFFormula (G j)))

theorem functionGraphsCert_downward (hA : A.IsQF) (hG : ∀ j, (G j).IsQF) :
    Downward (functionGraphsCert A G) :=
  (Downward.imp_of_isQF hA.1 (downInf _ fun j =>
    definesNonzeroVFFormula_downward (hG j))).allT

theorem holds_functionGraphsCert {K : Type} [LRV.Structure K] (pt : K) (b : Fin p ⊕ Fin 0 → K) :
    Holds pt (functionGraphsCert A G) b ↔
      ∀ x : Fin k ⊕ Fin A.m → K, IsSorted x → Holds pt A.dom (Sum.elim b x) →
        ∀ j, DefinesNonzeroVF pt (G j) (Sum.elim b x) := by
  rw [functionGraphsCert, holds_allT]
  refine forall_congr' fun x => imp_congr_right fun _ => ?_
  have h : Holds pt (A.dom.imp (Formula.iInf fun j => definesNonzeroVFFormula (G j)))
      (Sum.elim b x) ↔ (Holds pt A.dom (Sum.elim b x) →
      ∀ j, Holds pt (definesNonzeroVFFormula (G j)) (Sum.elim b x)) :=
    Formula.realize_imp.trans (imp_congr_right fun _ => Formula.realize_iInf)
  simp only [h, holds_definesNonzeroVFFormula]

/-- Universal checks for the augmented domain. With clause (a), the checks say that
the new domain is exactly the graph of the RV images of the given functions. -/
def augmentedDomainCert (ψ : LRVpt.Formula (VFVars p k (A.m + l))) :
    LRVpt.Formula (Fin p ⊕ Fin 0) :=
  allT (ψ.imp (A.dom.relabel (oldVars (l := l) A))) ⊓
    allT (allT ((extraGraphs A G).imp ((ψ.relabel Sum.inl).iff
      ((A.dom.relabel (Sum.inl ∘ oldVars (l := l) A)) ⊓ extraRVs A l))))

theorem augmentedDomainCert_downward {ψ : LRVpt.Formula (VFVars p k (A.m + l))}
    (hψ : ψ.IsQF) (hA : A.IsQF) (hG : ∀ j, (G j).IsQF) :
    Downward (augmentedDomainCert A G ψ) := by
  have he : (extraRVs A l).IsQF := qfInf _ fun _ => qfEq _ _
  have hg : (extraGraphs A G).IsQF := qfInf _ fun j => isQF_relabel (hG j) _
  exact (downward_of_isQF (hψ.imp (isQF_relabel hA.1 _))).allT.inf
    (downward_of_isQF (hg.imp
      (qfIff (isQF_relabel hψ _) ((isQF_relabel hA.1 _).inf he)))).allT.allT

private theorem augmented_assignment (L : PointedLocalField) (b : Fin p → L.carrier)
    (x : Fin k → L.carrier) (t : Fin A.m → L.RV) (r : Fin l → L.RV) :
    Sum.elim (L.assign b Fin.elim0) (L.assign x (Fin.append t r)) ∘ oldVars A =
      A.assignL L b Fin.elim0 x t := by
  funext i
  rcases i with i | (i | i)
  · rfl
  · rfl
  · exact congrArg Sum.inr (Fin.append_left t r i)

private theorem valueL_relabel {β : Type} (L : PointedLocalField)
    (form : FormCode α) (f : α → β) (v : β → L.K) :
    (form.relabel f).valueL L v = form.valueL L (v ∘ f) := by
  classical
  unfold FormCode.valueL
  apply Finset.sum_congr rfl
  intro j _
  have hf (z : RVLUnit L.carrier) :
      ((form.pres j).relabel f).HoldsL L v z ↔ (form.pres j).HoldsL L (v ∘ f) z := by
    rw [PresCode.HoldsL, PresCode.HoldsL, PresCode.relabel, holdsRelabel, Sum.elim_comp_map]
    rfl
  change ((form.pres j).relabel f).valueL L v = (form.pres j).valueL L (v ∘ f)
  by_cases h : ∃! z, (form.pres j).HoldsL L (v ∘ f) z
  · obtain ⟨z, hz, hu⟩ := h
    rw [presValue_of_witness _ L v z ((hf z).mpr hz) (fun y hy => hu y ((hf y).mp hy)),
      presValue_of_witness _ L (v ∘ f) z hz hu]
    rfl
  · have h' : ¬ ∃! z, ((form.pres j).relabel f).HoldsL L v z :=
      mt (existsUnique_congr hf).mp h
    rw [PresCode.valueL, dite_eq_right h', PresCode.valueL, dite_eq_right h]

/-- The two first-order clauses for the augmented domain imply its local graph law. -/
theorem augmented_laws_of_cert {L : PointedLocalField} {b : Fin p → L.carrier}
    {T : ResolutionCode p 0 k} (hm : T.m = A.m + l)
    (hform : T.form = (A.form.relabel
      (Sum.map id (Sum.map id (Fin.cast hm.symm ∘ Fin.castAdd l)))))
    (hG : L.HoldsAt (functionGraphsCert A G) b Fin.elim0)
    (hdom : L.HoldsAt (augmentedDomainCert A G
      (T.dom.relabel (Sum.map id (Sum.map id (Fin.cast hm))))) b Fin.elim0) :
    AugmentedResolutionLaws A G T hm L b := by
  have hG' : ∀ t x, x ∈ A.fibreL L b Fin.elim0 t →
      ∀ j, DefinesNonzeroVFL (G j) L (A.assignL L b Fin.elim0 x t) := by
    change Holds L.pt (functionGraphsCert A G) (L.assign b Fin.elim0) at hG
    simpa only [VFCode.fibreL, VFCode.assignL, Set.mem_ofPred_eq, functionGraphsCert,
      PointedLocalField.holds_allT, holdsImp, holdsBigInf, holds_definesNonzeroVFFormula_L,
      forall_comm (α := Fin k → L.carrier) (β := Fin A.m → L.RV)] using hG
  let ψ := T.dom.relabel (Sum.map id (Sum.map id (Fin.cast hm)))
  have hψ (x : Fin k → L.carrier) (t : Fin A.m → L.RV) (r : Fin l → L.RV) :
      Holds L.pt ψ (Sum.elim (L.assign b Fin.elim0) (L.assign x (Fin.append t r))) ↔
        x ∈ T.vfCode.fibreL L b Fin.elim0 (augmentedRVEquiv hm L (t, r)) := by
    change Holds L.pt (T.dom.relabel _) _ ↔
      Holds L.pt T.dom (T.vfCode.assignL L b Fin.elim0 x (augmentedRVEquiv hm L (t, r)))
    rw [holdsRelabel]
    apply Iff.of_eq
    apply congrArg (Holds L.pt T.dom)
    funext i
    rcases i with i | (i | i) <;> rfl
  refine ⟨hG', ?_, ?_⟩
  · intro t r x
    let a := Sum.elim (L.assign b Fin.elim0) (L.assign x (Fin.append t r))
    have ha : a ∘ oldVars A = A.assignL L b Fin.elim0 x t := augmented_assignment A L b x t r
    have hdom' : Holds L.pt (augmentedDomainCert A G ψ) (L.assign b Fin.elim0) := hdom
    simp only [augmentedDomainCert, holdsInf, PointedLocalField.holds_allT,
      holdsImp, holdsIff, holdsRelabel, Sum.elim_comp_inl] at hdom'
    have h₁ : Holds L.pt ψ a → x ∈ A.fibreL L b Fin.elim0 t := by
      simpa only [VFCode.fibreL, Set.mem_ofPred_eq, ← ha] using hdom'.1 x (Fin.append t r)
    have h₂ (z : Fin l → L.carrier) :
        (∀ j, Holds L.pt (G j) (Sum.elim (A.assignL L b Fin.elim0 x t)
          (L.assign ![z j] Fin.elim0))) →
        (Holds L.pt ψ a ↔ x ∈ A.fibreL L b Fin.elim0 t ∧
          r = fun j => rvL L.carrier (z j)) := by
      intro hg
      let az := Sum.elim a (L.assign z (Fin.elim0 : Fin 0 → L.RV))
      have hg' : Holds L.pt (extraGraphs A G) az := by
        rw [extraGraphs, holdsBigInf]
        intro j
        rw [graphAtExtra, holdsRelabel]
        convert hg j using 1
        funext i
        rcases i with i | (i | i)
        · exact congrFun ha i
        · rw [Fin.eq_zero i]
          rfl
        · exact i.elim0
      have hr : Holds L.pt (extraRVs A l) az ↔ r = fun j => rvL L.carrier (z j) := by
        rw [extraRVs, holdsBigInf, funext_iff]
        apply forall_congr'
        intro j
        rw [holdsEq, rvTermVal L az _ (z j) rfl]
        change Sum.inr (Fin.append t r (Fin.natAdd A.m j)) = Sum.inr (rvL L.carrier (z j)) ↔ _
        rw [Fin.append_right, Sum.inr.injEq]
      have hh := hdom'.2 x (Fin.append t r) z Fin.elim0 hg'
      change (Holds L.pt ψ a ↔
        Holds L.pt A.dom (a ∘ oldVars A) ∧ Holds L.pt (extraRVs A l) az) at hh
      rw [ha, hr] at hh
      exact hh
    rw [← hψ]
    by_cases hx : x ∈ A.fibreL L b Fin.elim0 t
    · have hg (j : Fin l) :
          Holds L.pt (G j) (Sum.elim (A.assignL L b Fin.elim0 x t)
            (L.assign ![graphValuesL A G L b x t j] Fin.elim0)) := by
        obtain ⟨z, _, hz, hu⟩ := hG' t x hx j
        have hs := vfTupleL_eq_some hz hu
        have hz' : (![z 0] : Fin 1 → L.carrier) = z := funext fun i => by rw [Fin.eq_zero i]; rfl
        simpa only [graphValuesL, hs, Option.getD_some, hz'] using hz
      exact h₂ _ hg
    · exact ⟨fun h => (hx (h₁ h)).elim, fun h => (hx h.1).elim⟩
  · intro t r x _
    change T.form.valueL L _ = _
    rw [hform, valueL_relabel]
    apply congrArg (A.form.valueL L)
    funext i
    rcases i with i | (i | i)
    · rfl
    · rfl
    · change Sum.inr (Fin.append t r (Fin.cast hm (Fin.cast hm.symm (Fin.castAdd l i)))) =
        Sum.inr (t i)
      simp only [Fin.cast_cast, Fin.cast_eq_self, Fin.append_left]

end AugmentedDomain

section ResidueData

variable {p m : ℕ}

private abbrev RVVars (p m : ℕ) := (Fin p ⊕ Fin 0) ⊕ (Fin 0 ⊕ Fin m)

/-- The universal certificate that a residue factor lies in nonzero RV and has
constant coordinate orders. -/
def residueFibreCert (V : LRVpt.Formula (RVVars p m)) : LRVpt.Formula (Fin p ⊕ Fin 0) :=
  allT (V.imp (Formula.iInf fun j : Fin m => nonzero (Sum.inr (Sum.inr j)))) ⊓
    allT (allT (((V.relabel Sum.inl) ⊓
      V.relabel (Sum.map Sum.inl id)).imp (Formula.iInf fun j : Fin m =>
        vrvEqF (Term.var (Sum.inl (Sum.inr (Sum.inr j)))) (Term.var (Sum.inr (Sum.inr j))))))

theorem residueFibreCert_downward {V : LRVpt.Formula (RVVars p m)} (hV : V.IsQF) :
    Downward (residueFibreCert V) := by
  have hle {α : Type} (s t : LRVpt.Term α) : (PtTerm.le s t).IsQF :=
    (BoundedFormula.IsAtomic.rel _ _).isQF
  exact (downward_of_isQF (hV.imp (qfInf _ fun _ => (qfEq _ _).not))).allT.inf
    ((downward_of_isQF (((isQF_relabel hV _).inf (isQF_relabel hV _)).imp
      (qfInf _ fun _ => (hle _ _).inf (hle _ _)))).allT.allT)

theorem holds_residueFibreCert_L {L : PointedLocalField} {b : Fin p → L.carrier}
    (V : LRVpt.Formula (RVVars p m)) :
    L.HoldsAt (residueFibreCert V) b Fin.elim0 ↔ VrvConstL V L b := by
  let a := L.assign b Fin.elim0
  let has (u : Fin m → L.RV) := L.HoldsAt₂ V b Fin.elim0 Fin.elim0 u
  let nz (u : Fin m → L.RV) := ∀ j, u j ≠ none
  let P (u u' : Fin m → L.RV) : Prop :=
    ∀ j, RVCalc.vrv (vL L.carrier) (u j) = RVCalc.vrv (vL L.carrier) (u' j)
  have hn (u : Fin m → L.RV) :
      Holds L.pt (Formula.iInf fun j : Fin m => nonzero (Sum.inr (Sum.inr j)))
        (Sum.elim a (L.assign Fin.elim0 u)) ↔ nz u := by
    rw [holdsBigInf]
    exact forall_congr' fun j => holdsNonzero L _ _ _ rfl
  have hp (u u' : Fin m → L.RV) :
      Holds L.pt (Formula.iInf fun j : Fin m =>
        vrvEqF (Term.var (Sum.inl (Sum.inr (Sum.inr j)))) (Term.var (Sum.inr (Sum.inr j))))
        (Sum.elim (Sum.elim a (L.assign (Fin.elim0 : Fin 0 → L.carrier) u))
          (L.assign (Fin.elim0 : Fin 0 → L.carrier) u')) ↔ P u u' := by
    simp only [holdsBigInf, vrvEqF, holdsInf, P]
    apply forall_congr'
    intro j
    rw [holdsLe L _ _ _ (u j) (u' j) rfl rfl, holdsLe L _ _ _ (u' j) (u j) rfl rfl,
      and_comm, le_antisymm_iff]
  have htab :
      L.HoldsAt (residueFibreCert V) b Fin.elim0 ↔
        (∀ u, has u → nz u) ∧ ∀ u u', has u → has u' → P u u' := by
    change Holds L.pt (residueFibreCert V) a ↔ _
    simp only [residueFibreCert, holdsInf, PointedLocalField.holds_allT, holdsImp,
      holdsRelabel, Sum.elim_comp_inl, Sum.elim_comp_map, Function.comp_id]
    have he (z : Fin 0 → L.carrier) : z = Fin.elim0 := Subsingleton.elim _ _
    simp only [he, forall_const, and_imp, hp, hn, has, PointedLocalField.HoldsAt₂, a]
  rw [htab]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨h₁, fun u hu u' hu' j => vrvOfValEq L _ _ (h₂ u u' hu hu' j)⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨h₁, fun u u' hu hu' j => ?_⟩
    have hn₁ := h₁ u hu j
    have hn₂ := h₁ u' hu' j
    cases huj : u j with
    | none => exact (hn₁ huj).elim
    | some r =>
      cases huj' : u' j with
      | none => exact (hn₂ huj').elim
      | some s =>
        have hv : vrv L.carrier (some r) = vrv L.carrier (some s) := by
          simpa only [huj, huj'] using h₂ u hu u' hu' j
        obtain ⟨x, hx, hr⟩ := RVCalc.rv_surjective (vL L.carrier) r
        obtain ⟨y, hy, hs⟩ := RVCalc.rv_surjective (vL L.carrier) s
        rw [← hr, ← hs, RVCalc.vrv_rv, RVCalc.vrv_rv, vL_eq_iff hx hy,
          ← vrvZ_rv hx hr, ← vrvZ_rv hy hs]
        exact WithTop.coe_inj.mp hv

end ResidueData

section LinearForm

variable {α : Type} {n : ℕ}

private def linearDenominator (h : Fin n → ℚ) : ℕ := ∏ i, (h i).den

private theorem linearDenominator_pos (h : Fin n → ℚ) : 0 < linearDenominator h :=
  Finset.prod_pos fun j _ => (h j).den_pos

private def integerCoefficients (h : Fin n → ℚ) (i : Fin n) : ℤ :=
  (h i).num * (linearDenominator h / (h i).den : ℕ)

private theorem intCoefficients_eq (h : Fin n → ℚ) (i : Fin n) :
    (integerCoefficients h i : ℚ) = (linearDenominator h : ℚ) * h i := by
  have hd : (h i).den ∣ linearDenominator h :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hn : ((h i).den : ℚ) ≠ 0 := by exact_mod_cast (h i).den_pos.ne'
  have hi : ((linearDenominator h / (h i).den : ℕ) : ℚ) =
      (linearDenominator h : ℚ) / ((h i).den : ℚ) := by
    apply (eq_div_iff hn).mpr
    exact_mod_cast Nat.div_mul_cancel hd
  rw [integerCoefficients, Int.cast_mul, Int.cast_natCast, hi, ← mul_div_assoc,
    mul_comm ((h i).num : ℚ), mul_div_assoc, Rat.num_div_den]

/-- The quantifier-free equation asserting that a rational linear form in RV
orders vanishes. -/
def linearOrderZeroFormula (h : Fin n → ℚ) (t : Fin n → LRVpt.Term α) : LRVpt.Formula α :=
  orderAtom t (.eqOne (integerCoefficients h))

theorem linearOrderZeroFormula_isQF (h : Fin n → ℚ) (t : Fin n → LRVpt.Term α) :
    (linearOrderZeroFormula h t).IsQF :=
  (BoundedFormula.IsAtomic.rel _ _).isQF.inf (BoundedFormula.IsAtomic.rel _ _).isQF

/-- The local interpretation of a cleared-denominator weight equation. -/
theorem holds_linearOrderZeroFormula_L (L : PointedLocalField) (a : α → L.K)
    (h : Fin n → ℚ) (t : Fin n → LRVpt.Term α) (u : Fin n → RVLUnit L.carrier)
    (hu : ∀ i, (t i).realize (M := Pointed L.K L.pt) a = Sum.inr (some (u i))) :
    Holds L.pt (linearOrderZeroFormula h t) a ↔ linForm h (fun i => vrvZ L.carrier (u i)) = 0 := by
  rw [linearOrderZeroFormula, orderAtom, (orderProduct_compare L a (integerCoefficients h) t u hu).1]
  have hn :
      ((∑ i, integerCoefficients h i * vrvZ L.carrier (u i) : ℤ) : ℚ) =
        (linearDenominator h : ℚ) * linForm h (fun i => vrvZ L.carrier (u i)) := by
    simp only [linForm, Int.cast_sum, Int.cast_mul, intCoefficients_eq, Finset.mul_sum, mul_assoc]
  rw [← Int.cast_eq_zero (α := ℚ), hn, mul_eq_zero]
  have hd : (linearDenominator h : ℚ) ≠ 0 := by exact_mod_cast (linearDenominator_pos h).ne'
  exact or_iff_right hd

end LinearForm

section RVBijection

variable {α : Type} {n m : ℕ}

private abbrev RVBlock (n : ℕ) := Fin 0 ⊕ Fin n

private def swapRVBlocks :
    (α ⊕ RVBlock n) ⊕ RVBlock m → (α ⊕ RVBlock m) ⊕ RVBlock n :=
  Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) (Sum.inl ∘ Sum.inr)

/-- A quantifier-free graph defines a bijection between the two sorted RV domains. -/
def rvBijectionCert (X : LRVpt.Formula (α ⊕ RVBlock n)) (Y : LRVpt.Formula (α ⊕ RVBlock m))
    (F : LRVpt.Formula ((α ⊕ RVBlock n) ⊕ RVBlock m)) : LRVpt.Formula α :=
  allT (allT (F.imp (X.relabel Sum.inl ⊓ Y.relabel (Sum.map Sum.inl id)))) ⊓
    allT (X.imp (exUniqueT F)) ⊓ allT (Y.imp (exUniqueT (F.relabel swapRVBlocks)))

theorem rvBijectionCert_downward {X : LRVpt.Formula (α ⊕ RVBlock n)}
    {Y : LRVpt.Formula (α ⊕ RVBlock m)} {F : LRVpt.Formula ((α ⊕ RVBlock n) ⊕ RVBlock m)}
    (hX : X.IsQF) (hY : Y.IsQF) (hF : F.IsQF) : Downward (rvBijectionCert X Y F) :=
  ((downward_of_isQF (hF.imp ((isQF_relabel hX _).inf (isQF_relabel hY _)))).allT.allT.inf
    (Downward.imp_of_isQF hX (downward_exUniqueT hF)).allT).inf
      (Downward.imp_of_isQF hY (downward_exUniqueT (isQF_relabel hF _))).allT

private theorem sortedRV_existsUnique {L : PointedLocalField} (P : (Fin n → L.RV) → Prop) :
    (∃! xt : (Fin 0 → L.carrier) × (Fin n → L.RV), P xt.2) ↔ ∃! t, P t := by
  constructor
  · rintro ⟨⟨x,t⟩, ht, hu⟩
    exact ⟨t, ht, fun t' ht' => congrArg Prod.snd (hu (x,t') ht')⟩
  · rintro ⟨t, ht, hu⟩
    exact ⟨(Fin.elim0, t), ht, fun xt h => Prod.ext (Subsingleton.elim _ _) (hu _ h)⟩

/-- The graph specified by the certificate induces an equivalence of its points in a local field. -/
theorem rvBijection_of_cert_L (L : PointedLocalField) (a : α → L.K)
    (X : LRVpt.Formula (α ⊕ RVBlock n)) (Y : LRVpt.Formula (α ⊕ RVBlock m))
    (F : LRVpt.Formula ((α ⊕ RVBlock n) ⊕ RVBlock m))
    (h : Holds L.pt (rvBijectionCert X Y F) a) :
    ∃ e : {x : Fin n → L.RV // Holds L.pt X (Sum.elim a (L.assign Fin.elim0 x))} ≃
      {y : Fin m → L.RV // Holds L.pt Y (Sum.elim a (L.assign Fin.elim0 y))},
      ∀ x, Holds L.pt F (Sum.elim (Sum.elim a (L.assign Fin.elim0 x.val))
        (L.assign Fin.elim0 (e x).val)) := by
  classical
  let xIn (x : Fin n → L.RV) := Holds L.pt X (Sum.elim a (L.assign Fin.elim0 x))
  let yIn (y : Fin m → L.RV) := Holds L.pt Y (Sum.elim a (L.assign Fin.elim0 y))
  let Gr (x : Fin n → L.RV) (y : Fin m → L.RV) :=
    Holds L.pt F (Sum.elim (Sum.elim a (L.assign Fin.elim0 x)) (L.assign Fin.elim0 y))
  have hswap (x : RVBlock n → L.K) (y : RVBlock m → L.K) :
      Sum.elim (Sum.elim a y) x ∘ swapRVBlocks = Sum.elim (Sum.elim a x) y := by
    funext i
    rcases i with (i | i) | i <;> rfl
  have he (z : Fin 0 → L.carrier) : z = Fin.elim0 := Subsingleton.elim _ _
  have h' :
      ((∀ x y, Gr x y → xIn x ∧ yIn y) ∧
        ∀ x, xIn x → ∃! y : (Fin 0 → L.carrier) × (Fin m → L.RV), Gr x y.2) ∧
      ∀ y, yIn y → ∃! x : (Fin 0 → L.carrier) × (Fin n → L.RV), Gr x.2 y := by
    simpa only [rvBijectionCert, holdsInf, PointedLocalField.holds_allT,
      PointedLocalField.holds_exUniqueT, holdsImp, holdsRelabel, hswap, Sum.elim_comp_inl,
      Sum.elim_comp_map, Function.comp_id, he, forall_const, Gr, xIn, yIn] using h
  have hl :
      ((∀ x y, Gr x y → xIn x ∧ yIn y) ∧
        ∀ x, xIn x → ∃! y, Gr x y) ∧ ∀ y, yIn y → ∃! x, Gr x y :=
    ⟨⟨h'.1.1, fun x hx => (sortedRV_existsUnique (Gr x)).mp (h'.1.2 x hx)⟩,
      fun y hy => (sortedRV_existsUnique (fun x => Gr x y)).mp (h'.2 y hy)⟩
  let f (x : Subtype xIn) : Subtype yIn :=
    ⟨(hl.1.2 x.val x.property).choose, (hl.1.1 _ _ (hl.1.2 _ x.property).choose_spec.1).2⟩
  have hGr (x : Subtype xIn) : Gr x.val (f x).val := (hl.1.2 _ x.property).choose_spec.1
  have hf : Function.Bijective f := by
    constructor
    · intro x x' hx
      have hc := (hl.2 _ (f x').property).choose_spec.2
      have hxx' : Gr x.val (f x').val := congrArg Subtype.val hx ▸ hGr x
      exact Subtype.ext ((hc _ hxx').trans (hc _ (hGr x')).symm)
    · intro y
      let x := (hl.2 y.val y.property).choose
      have hxy : Gr x y.val := (hl.2 _ y.property).choose_spec.1
      let x' : Subtype xIn := ⟨x, (hl.1.1 _ _ hxy).1⟩
      exact ⟨x', Subtype.ext (((hl.1.2 _ x'.property).choose_spec.2 _ hxy).symm)⟩
  exact ⟨Equiv.ofBijective f hf, hGr⟩

end RVBijection

section RVPartition

variable {α : Type} {n r : ℕ}

/-- The finitely many sorted RV domains form a disjoint partition of `X`. -/
def rvPartitionCert (X : LRVpt.Formula (α ⊕ RVBlock n))
    (Y : Fin r → LRVpt.Formula (α ⊕ RVBlock n)) : LRVpt.Formula α :=
  allT (X.iff (Formula.iSup Y)) ⊓
    allT (Formula.iInf fun ij : {ij : Fin r × Fin r // ij.1 ≠ ij.2} =>
      (Y ij.val.1).imp (∼(Y ij.val.2)))

private theorem qfSup {β : Type} [Finite β] (f : β → LRVpt.Formula α) (h : ∀ i, (f i).IsQF) :
    (Formula.iSup f).IsQF := by
  have fold (xs : List β) : ((xs.map f).foldr (· ⊔ ·) ⊥).IsQF := by
    induction xs with
    | nil => exact BoundedFormula.isQF_bot
    | cons i xs ih => exact (h i).sup ih
  exact fold _

theorem rvPartitionCert_downward {X : LRVpt.Formula (α ⊕ RVBlock n)}
    {Y : Fin r → LRVpt.Formula (α ⊕ RVBlock n)} (hX : X.IsQF) (hY : ∀ i, (Y i).IsQF) :
    Downward (rvPartitionCert X Y) :=
  (downward_of_isQF (qfIff hX (qfSup Y hY))).allT.inf
    (downward_of_isQF (qfInf _ fun ij : {ij : Fin r × Fin r // ij.1 ≠ ij.2} => (hY ij.val.1).imp (hY ij.val.2).not)).allT

/-- Reindexing along the certified partition preserves the underlying RV tuple. -/
theorem rvPartition_of_cert_L (L : PointedLocalField) (a : α → L.K)
    (X : LRVpt.Formula (α ⊕ RVBlock n)) (Y : Fin r → LRVpt.Formula (α ⊕ RVBlock n))
    (h : Holds L.pt (rvPartitionCert X Y) a) :
    ∃ e : (Σ i, {u : Fin n → L.RV // Holds L.pt (Y i) (Sum.elim a (L.assign Fin.elim0 u))}) ≃
      {u : Fin n → L.RV // Holds L.pt X (Sum.elim a (L.assign Fin.elim0 u))},
      ∀ a, (e a).val = a.2.val := by
  classical
  let X' (u : Fin n → L.RV) := Holds L.pt X (Sum.elim a (L.assign Fin.elim0 u))
  let Y' (i : Fin r) (u : Fin n → L.RV) := Holds L.pt (Y i) (Sum.elim a (L.assign Fin.elim0 u))
  have hsup (u : α ⊕ RVBlock n → L.K) :
      Holds L.pt (Formula.iSup Y) u ↔ ∃ i, Holds L.pt (Y i) u := Formula.realize_iSup
  have he (z : Fin 0 → L.carrier) : z = Fin.elim0 := Subsingleton.elim _ _
  have h' : (∀ u, X' u ↔ ∃ i, Y' i u) ∧
      ∀ u (ij : {ij : Fin r × Fin r // ij.1 ≠ ij.2}), Y' ij.val.1 u → ¬ Y' ij.val.2 u := by
    simpa only [rvPartitionCert, holdsInf, PointedLocalField.holds_allT, holdsIff, hsup,
      holdsBigInf, holdsImp, holdsNot, he, forall_const, X', Y'] using h
  let f (z : Σ i, Subtype (Y' i)) : Subtype X' :=
    ⟨z.2.val, (h'.1 _).mpr ⟨z.1, z.2.property⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨i, u⟩ ⟨j, v⟩ huv
      have h'uv : u.val = v.val := congrArg Subtype.val huv
      have hij : i = j := by
        by_contra hn
        exact h'.2 u.val ⟨(i,j), hn⟩ u.property (h'uv.symm ▸ v.property)
      subst j
      exact congrArg (Sigma.mk i) (Subtype.ext h'uv)
    · intro u
      obtain ⟨i, hi⟩ := (h'.1 _).mp u.property
      exact ⟨⟨i, ⟨u.val, hi⟩⟩, rfl⟩
  exact ⟨Equiv.ofBijective f hf, fun _ => rfl⟩

end RVPartition

section PieceCertificate

variable {p k l r : ℕ} {A : VFCode p 0 k}

private abbrev Params (p : ℕ) := Fin p ⊕ Fin 0
private abbrev WithCoeff (p : ℕ) (D : UnifTerm p l) := Params p ⊕ (Fin D.r ⊕ Fin 0)

private def extraIndex {T : ResolutionCode p 0 k} (hm : T.m = A.m + l) (j : Fin l) :
    Fin (k + T.l) :=
  T.keptIndex ((Fin.cast hm.symm (Fin.natAdd A.m j)).castSucc)

private theorem labelGraphsL_eq {T : ResolutionCode p 0 k} (hm : T.m = A.m + l)
    {L : PointedLocalField} {b : Fin p → L.carrier} (u : ResolutionLabelsL T L b)
    (j : Fin l) : labelGraphsL hm u j = u.val (extraIndex hm j) := rfl

private def withCoeffTerm {D : UnifTerm p l} {α : Type} (f : WithCoeff p D → α)
    (j : Fin D.r) : LRVpt.Term α :=
  PtTerm.rv (Term.var (f (Sum.inr (Sum.inl j))))

private def pieceTarget (D : UnifTerm p l) :
    LRVpt.Formula (WithCoeff p D ⊕ RVBlock (D.m + D.ℓ)) :=
  D.V.relabel (Sum.map Sum.inl (Sum.map id (Fin.castAdd D.ℓ))) ⊓
    (Formula.iInf fun j : Fin D.ℓ => nonzero (Sum.inr (Sum.inr (Fin.natAdd D.m j)))) ⊓
    gammaNormalFormFormula D.Δ
      (Fin.append (fun j => Term.var (Sum.inr (Sum.inr (Fin.natAdd D.m j))))
        (withCoeffTerm Sum.inl))

private theorem pieceTarget_isQF (D : UnifTerm p l) (hV : D.V.IsQF) :
    (pieceTarget D).IsQF :=
  ((isQF_relabel hV _).inf (qfInf _ fun _ => (qfEq _ _).not)).inf
    (gammaNormalFormFormula_isQF _ _)

private theorem target_equiv_L (D : UnifTerm p l) (L : PointedLocalField)
    (b : Fin p → L.carrier) (z : Fin D.r → L.carrier)
    (hz : ∀ i, z i ≠ 0) (hz' : vfTupleL D.c L (L.assign b Fin.elim0) = some z) :
    ∃ e : UnifPieceL D L b ≃
      {w : Fin (D.m + D.ℓ) → L.RV //
        Holds L.pt (pieceTarget D) (Sum.elim (Sum.elim (L.assign b Fin.elim0) (L.assign z Fin.elim0))
          (L.assign Fin.elim0 w))},
      ∀ a, (e a).val = Fin.append a.1.val (fun j => some (a.2.val j)) := by
  classical
  have hrv (j : Fin D.r) : rvL L.carrier (z j) ≠ none := by
    rw [rvL, RVCalc.rv_of_ne (hz j)]
    exact Option.some_ne_none _
  let rv (j : Fin D.r) : RVLUnit L.carrier := (rvL L.carrier (z j)).get (Option.isSome_iff_ne_none.mpr (hrv j))
  have hget (j : Fin D.r) : some (rv j) = rvL L.carrier (z j) := Option.some_get _
  have hord (j : Fin D.r) : vrvZ L.carrier (rv j) = ordZ L.carrier (z j) := vrvZ_rv (hz j) (hget j).symm
  let a := Sum.elim (L.assign b Fin.elim0) (L.assign z Fin.elim0)
  let target (w : Fin (D.m + D.ℓ) → L.RV) :=
    Holds L.pt (pieceTarget D) (Sum.elim a (L.assign Fin.elim0 w))
  have hvar (v : Fin D.m → L.RV) (t : Fin D.ℓ → RVLUnit L.carrier) (i : Fin (D.ℓ + D.r)) :
      (Fin.append (fun j => Term.var (Sum.inr (Sum.inr (Fin.natAdd D.m j))))
        (withCoeffTerm Sum.inl) i :
          LRVpt.Term (WithCoeff p D ⊕ RVBlock (D.m + D.ℓ))).realize (M := Pointed L.K L.pt)
        (Sum.elim a (L.assign Fin.elim0 (Fin.append v (fun j => some (t j))))) =
          Sum.inr (some (Fin.append t rv i)) := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left, Term.realize_var, Sum.elim_inr]
      change Sum.inr (Fin.append v (fun j => some (t j)) (Fin.natAdd D.m j)) = _
      rw [Fin.append_right]
    · simp only [Fin.append_right, withCoeffTerm]
      rw [rvTermVal L _ _ (z j) rfl, hget]
  have hV (w : Fin (D.m + D.ℓ) → L.RV) :
      Holds L.pt (D.V.relabel (Sum.map Sum.inl (Sum.map id (Fin.castAdd D.ℓ))))
        (Sum.elim a (L.assign Fin.elim0 w)) ↔
      (w ∘ Fin.castAdd D.ℓ) ∈ fibreRVL D.V L b := by
    rw [holdsRelabel]
    apply Iff.of_eq
    apply congrArg (Holds L.pt D.V)
    funext i
    rcases i with i | (i | i)
    · rfl
    · exact i.elim0
    · rfl
  have hn (w : Fin (D.m + D.ℓ) → L.RV) :
      Holds L.pt (Formula.iInf fun j : Fin D.ℓ => nonzero (Sum.inr (Sum.inr (Fin.natAdd D.m j))))
        (Sum.elim a (L.assign Fin.elim0 w)) ↔ ∀ j, w (Fin.natAdd D.m j) ≠ none := by
    rw [holdsBigInf]
    exact forall_congr' fun j => holdsNonzero L _ _ _ rfl
  have ht (v : Fin D.m → L.RV) (t : Fin D.ℓ → RVLUnit L.carrier) :
      target (Fin.append v (fun j => some (t j))) ↔
        v ∈ fibreRVL D.V L b ∧ (fun j => vrvZ L.carrier (t j)) ∈ D.deltaL L b := by
    have hleft : Fin.append v (fun j : Fin D.ℓ => some (t j)) ∘ Fin.castAdd D.ℓ = v :=
      funext fun i => Fin.append_left _ _ i
    simp only [target, pieceTarget, holdsInf, hV, hn, hleft,
      Fin.append_right]
    rw [holds_gammaNormalFormFormula_L _ _ _ _ (Fin.append t rv) (hvar v t)]
    have hv : (fun i => (vrvZ L.carrier (Fin.append t rv i) : ℚ)) =
        (fun i => ((Fin.append (fun j => vrvZ L.carrier (t j)) (D.expL L b) i : ℤ) : ℚ)) := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [Fin.append_left]
      · simp only [Fin.append_right, hord, UnifTerm.expL, hz']
    rw [hv]
    have hunit : ∀ j : Fin D.ℓ, some (t j) ≠ none := fun j => Option.some_ne_none (t j)
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hunit⟩, h.2⟩⟩
  let f (u : UnifPieceL D L b) : Subtype target :=
    ⟨Fin.append u.1.val (fun j => some (u.2.val j)), (ht _ _).mpr ⟨u.1.property, u.2.property⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      have h := congrArg Subtype.val hxy
      exact Prod.ext (Subtype.ext (funext fun i => by
        simpa only [f, Fin.append_left] using congrFun h (Fin.castAdd D.ℓ i)))
        (Subtype.ext (funext fun j => Option.some.inj (by
          simpa only [f, Fin.append_right] using congrFun h (Fin.natAdd D.m j))))
    · intro w
      have hnon := (hn w.val).mp ((holdsInf L _ _ _).mp ((holdsInf L _ _ _).mp w.property).1).2
      let t (j : Fin D.ℓ) := (w.val (Fin.natAdd D.m j)).get (Option.isSome_iff_ne_none.mpr (hnon j))
      let v := w.val ∘ Fin.castAdd D.ℓ
      have hw : Fin.append v (fun j => some (t j)) = w.val := by
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · rw [Fin.append_left]; rfl
        · rw [Fin.append_right]; exact Option.some_get _
      obtain ⟨hv, ht'⟩ := (ht v t).mp (hw.symm ▸ w.property)
      exact ⟨(⟨v,hv⟩,⟨t,ht'⟩), Subtype.ext hw⟩
  exact ⟨Equiv.ofBijective f hf, fun _ => rfl⟩

private abbrev PieceVars (T : ResolutionCode p 0 k) (D : UnifTerm p l) :=
  (WithCoeff p D ⊕ RVBlock (k + T.l)) ⊕ RVBlock (D.m + D.ℓ)

private def srcVar {T : ResolutionCode p 0 k} {D : UnifTerm p l}
    (i : Fin (k + T.l)) : PieceVars T D :=
  Sum.inl (Sum.inr (Sum.inr i))

private def tgtOrderTerms (T : ResolutionCode p 0 k) (D : UnifTerm p l) :
    Fin (D.ℓ + D.r) → LRVpt.Term (PieceVars T D) :=
  Fin.append (fun j => Term.var (Sum.inr (Sum.inr (Fin.natAdd D.m j))))
    (withCoeffTerm (Sum.inl ∘ Sum.inl))

private def weightCoeffs (T : ResolutionCode p 0 k) (D : UnifTerm p l) :
    Fin (k + (D.ℓ + D.r) + 1) → ℚ :=
  Fin.cons (1 / (T.pres.n : ℚ)) (Fin.append (fun _ => 1) (fun i => -D.h i))

private def weightTerms (T : ResolutionCode p 0 k) (D : UnifTerm p l) :
    Fin (k + (D.ℓ + D.r) + 1) → LRVpt.Term (PieceVars T D) :=
  Fin.cons (Term.var (srcVar T.tauIndex))
    (Fin.append (fun i => Term.var (srcVar (Fin.castAdd T.l i))) (tgtOrderTerms T D))

private def graphCoeffs (D : UnifTerm p l) (j : Fin l) : Fin (D.ℓ + D.r + 1) → ℚ :=
  Fin.cons 1 (fun i => -D.g j i)

private def graphTerms {T : ResolutionCode p 0 k} (hm : T.m = A.m + l) (D : UnifTerm p l)
    (j : Fin l) : Fin (D.ℓ + D.r + 1) → LRVpt.Term (PieceVars T D) :=
  Fin.cons (Term.var (srcVar (extraIndex hm j))) (tgtOrderTerms T D)

/-- The cleared-denominator equations in clause (d). -/
private def pieceWeightFormula {T : ResolutionCode p 0 k} (hm : T.m = A.m + l)
    (D : UnifTerm p l) : LRVpt.Formula (PieceVars T D) :=
  nonzero (srcVar T.tauIndex) ⊓
    (Formula.iInf fun j : Fin l => nonzero (srcVar (extraIndex hm j))) ⊓
    linearOrderZeroFormula (weightCoeffs T D) (weightTerms T D) ⊓
    (Formula.iInf fun j => linearOrderZeroFormula (graphCoeffs D j) (graphTerms hm D j))

private theorem pieceWeightFormula_isQF {T : ResolutionCode p 0 k} (hm : T.m = A.m + l)
    (D : UnifTerm p l) : (pieceWeightFormula hm D).IsQF :=
  (((qfEq _ _).not.inf (qfInf _ fun _ => (qfEq _ _).not)).inf
    (linearOrderZeroFormula_isQF _ _)).inf (qfInf _ fun _ => linearOrderZeroFormula_isQF _ _)

private theorem holds_pieceWeightFormula_L {T : ResolutionCode p 0 k} (hm : T.m = A.m + l)
    (D : UnifTerm p l) (L : PointedLocalField) (b : Fin p → L.carrier)
    (u : ResolutionLabelsL T L b) (z : Fin D.r → L.carrier) (hz : ∀ i, z i ≠ 0)
    (hz' : vfTupleL D.c L (L.assign b Fin.elim0) = some z) (w : UnifPieceL D L b)
    (h : Holds L.pt (pieceWeightFormula hm D)
      (Sum.elim (Sum.elim (Sum.elim (L.assign b Fin.elim0) (L.assign z Fin.elim0))
        (L.assign Fin.elim0 u.val))
        (L.assign Fin.elim0 (Fin.append w.1.val (fun i => some (w.2.val i)))))) :
    (dividedOrder L T.pres.n (u.val T.tauIndex) + (((labelOrderL u : ℤ) : ℚ) : WithTop ℚ) =
      (linForm D.h (Fin.append (pieceOrder w) (D.expL L b)) : WithTop ℚ)) ∧
    ∀ j, (vrv L.carrier (labelGraphsL hm u j)).map (fun n : ℤ => (n : ℚ)) =
      (linForm (D.g j) (Fin.append (pieceOrder w) (D.expL L b)) : WithTop ℚ) := by
  let a := Sum.elim (Sum.elim (Sum.elim (L.assign b Fin.elim0) (L.assign z Fin.elim0))
        (L.assign Fin.elim0 u.val))
        (L.assign Fin.elim0 (Fin.append w.1.val (fun i => some (w.2.val i))))
  change Holds L.pt (pieceWeightFormula hm D) a at h
  simp only [pieceWeightFormula, holdsInf, holdsBigInf] at h
  have ht := (holdsNonzero L a _ (u.val T.tauIndex) rfl).mp h.1.1.1
  have hg (j : Fin l) := (holdsNonzero L a _ (u.val (extraIndex hm j)) rfl).mp (h.1.1.2 j)
  let τ := (u.val T.tauIndex).get (Option.isSome_iff_ne_none.mpr ht)
  let ys (j : Fin l) := (u.val (extraIndex hm j)).get (Option.isSome_iff_ne_none.mpr (hg j))
  let xs (i : Fin k) := (u.val (Fin.castAdd T.l i)).get
    (Option.isSome_iff_ne_none.mpr (u.property.2 i))
  have hrv (j : Fin D.r) : rvL L.carrier (z j) ≠ none := by
    rw [rvL, RVCalc.rv_of_ne (hz j)]
    exact Option.some_ne_none _
  let rz (j : Fin D.r) := (rvL L.carrier (z j)).get (Option.isSome_iff_ne_none.mpr (hrv j))
  let wz := Fin.append w.2.val rz
  have hτ : some τ = u.val T.tauIndex := Option.some_get _
  have hys (j : Fin l) : some (ys j) = u.val (extraIndex hm j) := Option.some_get _
  have hxs (i : Fin k) : some (xs i) = u.val (Fin.castAdd T.l i) := Option.some_get _
  have hrz (j : Fin D.r) : some (rz j) = rvL L.carrier (z j) := Option.some_get _
  have hwz (i : Fin (D.ℓ + D.r)) :
      (tgtOrderTerms T D i).realize (M := Pointed L.K L.pt) a = Sum.inr (some (wz i)) := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [tgtOrderTerms, wz, Fin.append_left, Term.realize_var]
      change Sum.inr (Fin.append w.1.val (fun i => some (w.2.val i)) (Fin.natAdd D.m j)) = _
      rw [Fin.append_right]
    · simp only [tgtOrderTerms, wz, Fin.append_right, withCoeffTerm]
      rw [rvTermVal L _ _ (z j) rfl, hrz]
  have hwt (i : Fin (k + (D.ℓ + D.r) + 1)) :
      (weightTerms T D i).realize (M := Pointed L.K L.pt) a =
        (Sum.inr (some ((Fin.cons τ (Fin.append xs wz) : _ → RVLUnit L.carrier) i)) : L.K) := by
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [weightTerms, Fin.cons_zero]
      exact congrArg Sum.inr hτ.symm
    · simp only [weightTerms, Fin.cons_succ]
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [Fin.append_left]
        exact congrArg Sum.inr (hxs j).symm
      · simpa only [Fin.append_right] using hwz j
  have hgt (j : Fin l) (i : Fin (D.ℓ + D.r + 1)) :
      (graphTerms hm D j i).realize (M := Pointed L.K L.pt) a =
        (Sum.inr (some ((Fin.cons (ys j) wz : _ → RVLUnit L.carrier) i)) : L.K) := by
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [graphTerms, Fin.cons_zero]
      exact congrArg Sum.inr (hys j).symm
    · simpa only [graphTerms, Fin.cons_succ] using hwz i
  have he : (fun i => vrvZ L.carrier (wz i)) = Fin.append (pieceOrder w) (D.expL L b) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [wz, Fin.append_left]
    · simp only [wz, Fin.append_right, UnifTerm.expL, hz']
      exact vrvZ_rv (hz j) (hrz j).symm
  have hx : labelOrderL u = ∑ i, vrvZ L.carrier (xs i) := by
    unfold labelOrderL
    exact Finset.sum_congr rfl fun i _ => by rw [← hxs i]; rfl
  have hs (f : Fin (D.ℓ + D.r) → ℚ) :
      (∑ i, -f i * (vrvZ L.carrier (wz i) : ℚ)) =
        -linForm f (Fin.append (pieceOrder w) (D.expL L b)) := by
    simp only [linForm, ← he, Finset.sum_neg_distrib, neg_mul]
  refine ⟨?_, fun j => ?_⟩
  · have hw := (holds_linearOrderZeroFormula_L _ _ _ _ _ hwt).mp h.1.2
    simp only [linForm, weightCoeffs, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Fin.sum_univ_add, Fin.append_left, Fin.append_right, one_mul,
      ← Int.cast_sum, ← hx, hs] at hw
    rw [← hτ, dividedOrder, ← WithTop.coe_add, WithTop.coe_inj]
    simp only [linForm, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
      div_eq_mul_inv, one_mul] at hw ⊢
    rw [mul_comm ((T.pres.n : ℚ)⁻¹)] at hw
    linarith
  · have hw := (holds_linearOrderZeroFormula_L _ _ _ _ _ (hgt j)).mp (h.2 j)
    simp only [linForm, graphCoeffs, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      one_mul, hs] at hw
    rw [labelGraphsL_eq, ← hys j]
    change ((vrvZ L.carrier (ys j) : ℚ) : WithTop ℚ) = _
    rw [WithTop.coe_inj]
    unfold linForm
    linarith

/-- A coded resolution and the graphs of the bijections of its finitely many pieces.
The coefficient tuple is an explicit parameter of each graph. -/
structure ClaimCertificateData (A : VFCode p 0 k) (D : Fin r → UnifTerm p l) where
  resolution : ResolutionCode p 0 k
  arity : resolution.m = A.m + l
  form : resolution.form = A.form.relabel
    (Sum.map id (Sum.map id (Fin.cast arity.symm ∘ Fin.castAdd l)))
  source : Fin r → LRVpt.Formula (Params p ⊕ RVBlock (k + resolution.l))
  graph : (i : Fin r) → LRVpt.Formula (PieceVars resolution (D i))

namespace ClaimCertificateData

variable {D : Fin r → UnifTerm p l} (C : ClaimCertificateData A D)

private def labelFormula : LRVpt.Formula (Params p ⊕ RVBlock (k + C.resolution.l)) :=
  C.resolution.contraction.dom.relabel (Sum.map id Sum.inr)

private def domainFormula : LRVpt.Formula (VFVars p k (A.m + l)) :=
  C.resolution.dom.relabel (Sum.map id (Sum.map id (Fin.cast C.arity)))

private def coefficientSource (i : Fin r) :
    LRVpt.Formula (WithCoeff p (D i) ⊕ RVBlock (k + C.resolution.l)) :=
  (C.source i).relabel (Sum.map Sum.inl id)

private def pieceCert (i : Fin r) : LRVpt.Formula (Params p) :=
  definesNonzeroVFFormula (D i).c ⊓ residueFibreCert (D i).V ⊓
    allT ((D i).c.imp (rvBijectionCert (C.coefficientSource i) (pieceTarget (D i)) (C.graph i) ⊓
      allT (allT ((C.graph i).imp (pieceWeightFormula C.arity (D i))))))

/-- The first-order certificate built from the resolution and the coded pieces. -/
def formula (G : VFGraphs A l) : LRVpt.Formula (Params p) :=
  C.resolution.cert ⊓ functionGraphsCert A G ⊓ augmentedDomainCert A G C.domainFormula ⊓
    rvPartitionCert C.labelFormula C.source ⊓ Formula.iInf C.pieceCert

/-- Every clause descends to the henselian base. -/
theorem formula_downward (G : VFGraphs A l) (hA : A.IsQF) (hG : ∀ j, (G j).IsQF)
    (hT : C.resolution.IsQF) (hD : ∀ i, (D i).V.IsQF ∧ (D i).c.IsQF)
    (hU : ∀ i, (C.source i).IsQF) (hF : ∀ i, (C.graph i).IsQF) :
    Downward (C.formula G) := by
  have hlabel : C.labelFormula.IsQF :=
    isQF_relabel (hT.2.2.2.2.inf (qfInf _ fun _ => (qfEq _ _).not)) _
  refine ((((C.resolution.downward_cert hT).inf (functionGraphsCert_downward A G hA hG)).inf
    (augmentedDomainCert_downward A G (isQF_relabel hT.1 _) hA hG)).inf
    (rvPartitionCert_downward hlabel hU)).inf (downInf _ fun i => ?_)
  have hW := (downward_of_isQF ((hF i).imp (pieceWeightFormula_isQF C.arity (D i)))).allT.allT
  have hsrc : (C.coefficientSource i).IsQF := isQF_relabel (hU i) _
  have hB := rvBijectionCert_downward hsrc (pieceTarget_isQF (D i) (hD i).1) (hF i)
  exact ((definesNonzeroVFFormula_downward (hD i).2).inf
    (residueFibreCert_downward (hD i).1)).inf
      (Downward.imp_of_isQF (hD i).2 (hB.inf hW)).allT

private theorem labelFormula_iff_L (L : PointedLocalField) (b : Fin p → L.carrier)
    (u : Fin (k + C.resolution.l) → L.RV) :
    Holds L.pt C.labelFormula (Sum.elim (L.assign b Fin.elim0) (L.assign Fin.elim0 u)) ↔
      Holds L.pt C.resolution.labels (Sum.elim (L.assign b Fin.elim0) (L.rvAssign u)) ∧
        ∀ i : Fin k, u (Fin.castAdd C.resolution.l i) ≠ none := by
  rw [labelFormula, holdsRelabel, Sum.elim_comp_map, Function.comp_id]
  exact contraction_mem C.resolution L b Fin.elim0 u

/-- Soundness of the assembled first-order certificate for the strong property `PD`. -/
theorem isCertificate (G : VFGraphs A l) (hT : C.resolution.IsQF) :
    IsCertificate (PD A G D) (C.formula G) := by
  classical
  intro L b c h
  have hc0 : c = Fin.elim0 := Subsingleton.elim _ _
  subst c
  let q := L.assign b (Fin.elim0 : Fin 0 → L.RV)
  change Holds L.pt (C.formula G) q at h
  simp only [formula, holdsInf, holdsBigInf] at h
  obtain ⟨⟨⟨⟨hres, hfun⟩, hdom⟩, hpart⟩, hpieces⟩ := h
  have hp₁ (i : Fin r) : DefinesNonzeroVFL (D i).c L q :=
    (holds_definesNonzeroVFFormula_L L _ _).mp ((holdsInf L _ _ _).mp
      ((holdsInf L _ _ _).mp (hpieces i)).1).1
  have hp₂ (i : Fin r) : VrvConstL (D i).V L b :=
    (holds_residueFibreCert_L _).mp ((holdsInf L _ _ _).mp
      ((holdsInf L _ _ _).mp (hpieces i)).1).2
  refine pd_of_resolution_decomposition (hm := C.arity) hT hres
    (augmented_laws_of_cert A G C.arity C.form hfun hdom) hp₁ hp₂ (Classical.choice ?_)
  let source (i : Fin r) :=
    {u : Fin (k + C.resolution.l) → L.RV //
      Holds L.pt (C.source i) (Sum.elim q (L.assign Fin.elim0 u))}
  obtain ⟨part, hpart⟩ := rvPartition_of_cert_L L q C.labelFormula C.source hpart
  let labels : (Σ i, source i) ≃ ResolutionLabelsL C.resolution L b :=
    part.trans (Equiv.subtypeEquivRight (C.labelFormula_iff_L L b))
  have hlabels (i : Fin r) (u : source i) : (labels ⟨i,u⟩).val = u.val := hpart ⟨i,u⟩
  have hpieces' (i : Fin r) :
      ∃ e : UnifPieceL (D i) L b ≃ source i,
        ∀ w : UnifPieceL (D i) L b,
          let u := labels ⟨i,e w⟩
          (dividedOrder L C.resolution.pres.n (u.val C.resolution.tauIndex) +
            (((labelOrderL u : ℤ) : ℚ) : WithTop ℚ) =
            (linForm (D i).h (Fin.append (pieceOrder w) ((D i).expL L b)) : WithTop ℚ)) ∧
          ∀ j, (vrv L.carrier (labelGraphsL C.arity u j)).map (fun n : ℤ => (n : ℚ)) =
            (linForm ((D i).g j) (Fin.append (pieceOrder w) ((D i).expL L b)) : WithTop ℚ) := by
    obtain ⟨z, hnz, hcz, hcu⟩ := hp₁ i
    have hz := vfTupleL_eq_some hcz hcu
    let a := Sum.elim q (L.assign z (Fin.elim0 : Fin 0 → L.RV))
    have h := ((holdsInf L _ _ _).mp (hpieces i)).2
    have hb := (holdsImp L _ _ _).mp ((PointedLocalField.holds_allT L _ q).mp h z Fin.elim0) hcz
    obtain ⟨hbij, hweight⟩ := (holdsInf L _ _ _).mp hb
    obtain ⟨e, he⟩ := rvBijection_of_cert_L L a _ _ (C.graph i) hbij
    obtain ⟨f, hf⟩ := target_equiv_L (D i) L b z hnz hz
    let left := Equiv.subtypeEquivRight (p := fun u =>
      Holds L.pt (C.coefficientSource i) (Sum.elim a (L.assign Fin.elim0 u)))
      (q := fun u => Holds L.pt (C.source i) (Sum.elim q (L.assign Fin.elim0 u)))
      (fun u => by simp only [coefficientSource, holdsRelabel, Sum.elim_comp_map,
        Sum.elim_comp_inl, Function.comp_id, a])
    let e' : UnifPieceL (D i) L b ≃ source i := (f.trans e.symm).trans left
    refine ⟨e', fun w => ?_⟩
    let u := labels ⟨i,e' w⟩
    have hu : (e.symm (f w)).val = u.val := (hlabels i (e' w)).symm
    have hg := he (e.symm (f w))
    rw [Equiv.apply_symm_apply, hu, hf] at hg
    have hh := (PointedLocalField.holds_allT L _ a).mp hweight Fin.elim0 u.val
    have hh' := (PointedLocalField.holds_allT L _ _).mp hh Fin.elim0
      (Fin.append w.1.val (fun j => some (w.2.val j)))
    exact holds_pieceWeightFormula_L C.arity (D i) L b u z hnz hz w
      ((holdsImp L _ _ _).mp hh' hg)
  choose e he using hpieces'
  exact ⟨⟨(Equiv.sigmaCongrRight e).trans labels, fun i a => (he i a).1, fun i a => (he i a).2⟩⟩

end ClaimCertificateData

end PieceCertificate

/-- The ambient construction needed for the Claim. It specifies the quantifier-free
codes of the resolution and pieces, and their properties at the chosen parameter. -/
def Claim42AmbientData : Prop :=
  ∀ {p k l : ℕ} (B : LRVpt.Formula (Fin p ⊕ Fin 0)) (A : VFCode p 0 k)
    (G : VFGraphs A l), UnifHyp B A G →
    ∀ (K : Type) [LRV.Structure K] (pt : K), ModelsTheory pt ACVFpt →
      ∀ b : Fin p ⊕ Fin 0 → K, IsSorted b → Holds pt B b →
        ∃ (r : ℕ) (D : Fin r → UnifTerm p l) (C : ClaimCertificateData A D),
          (∀ i, (D i).Valid B) ∧ C.resolution.IsQF ∧
          (∀ i, (C.source i).IsQF) ∧ (∀ i, (C.graph i).IsQF) ∧ Holds pt (C.formula G) b

/-- Coded ambient data at the chosen parameter suffice for the Claim, by the
certificate soundness theorem and quantifier elimination at that parameter. -/
theorem claim42_of_ambient_data (h : Claim42AmbientData) : Claim42 := by
  intro p k l B A G hHyp K inst pt hPt b hb hbB
  obtain ⟨r, D, C, hD, hT, hU, hF, hC⟩ := h B A G hHyp K pt hPt b hb hbB
  refine ⟨r, D, C.formula G, hD, C.isCertificate G hT, ?_⟩
  intro M _ ptM hM b' _ hType
  exact holds_HEN0_of_same_qf_type
    (C.formula_downward G hHyp.2.1 hHyp.2.2.1 hT (fun i => ⟨(hD i).1, (hD i).2.1⟩) hU hF)
    hPt hM hType hC

section AmbientDomain

variable {p k l : ℕ} {A : VFCode p 0 k} {G : VFGraphs A l}
variable {K : Type} [LRV.Structure K] {pt : K}

private theorem holds_extraGraphs {a : VFVars p k (A.m + l) → K}
    {z : Fin l ⊕ Fin 0 → K} :
    Holds pt (extraGraphs A G) (Sum.elim a z) ↔ ∀ j, Holds pt (G j)
      (Sum.elim (a ∘ oldVars A) (Sum.elim (fun _ => z (Sum.inl j)) Fin.elim0)) := by
  have h : Holds pt (extraGraphs A G) (Sum.elim a z) ↔
      ∀ j, Holds pt (graphAtExtra (G j) (Sum.inl ∘ oldVars (l := l) A) (Sum.inr (Sum.inl j)))
        (Sum.elim a z) := Formula.realize_iInf
  rw [h]
  refine forall_congr' fun j => ?_
  have h' : Holds pt (graphAtExtra (G j) (Sum.inl ∘ oldVars (l := l) A) (Sum.inr (Sum.inl j)))
      (Sum.elim a z) ↔ Holds pt (G j) ((Sum.elim a z) ∘
        Sum.elim (Sum.inl ∘ oldVars (l := l) A) (Sum.elim (fun _ => Sum.inr (Sum.inl j)) Fin.elim0)) :=
    Formula.realize_relabel
  rw [h']
  apply Iff.of_eq
  apply congrArg (Holds pt (G j))
  funext i
  rcases i with i | (i | i)
  · rfl
  · rfl
  · exact i.elim0

private theorem holds_extraRVs {a : VFVars p k (A.m + l) → K}
    {z : Fin l ⊕ Fin 0 → K} :
    Holds pt (extraRVs A l) (Sum.elim a z) ↔
      ∀ j, a (Sum.inr (Sum.inr (Fin.natAdd A.m j))) = iRv (z (Sum.inl j)) := by
  change (extraRVs A l).Realize (M := Pointed K pt) (Sum.elim a z) ↔ _
  simp only [extraRVs, Formula.realize_iInf, Formula.realize_equal, Term.realize_var, Sum.elim_inl]
  refine forall_congr' fun j => ?_
  have hr := Term.realize_functions_apply₁ (L := LRVpt) (M := Pointed K pt)
    (f := Sum.inl Fn.rvMap) (t := Term.var (Sum.inr (Sum.inl j))) (v := Sum.elim a z)
  change (PtTerm.rv (Term.var (Sum.inr (Sum.inl j)))).realize (M := Pointed K pt)
    (Sum.elim a z) = iRv (z (Sum.inl j)) at hr
  rw [hr]

/-- The quantified decorated-domain formula requires the old point and a tuple of
values of the graphs whose RV images are the additional coordinates. -/
theorem holds_augmentedDomainRaw {a : VFVars p k (A.m + l) → K} :
    Holds pt (augmentedDomainRaw A G) a ↔
      Holds pt A.dom (a ∘ oldVars A) ∧
        ∃ z : Fin l ⊕ Fin 0 → K, IsSorted z ∧
          (∀ j, Holds pt (G j)
            (Sum.elim (a ∘ oldVars A) (Sum.elim (fun _ => z (Sum.inl j)) Fin.elim0))) ∧
          ∀ j, a (Sum.inr (Sum.inr (Fin.natAdd A.m j))) = iRv (z (Sum.inl j)) := by
  have h : Holds pt (augmentedDomainRaw A G) a ↔
      Holds pt (A.dom.relabel (oldVars (l := l) A)) a ∧
      Holds pt (exT (extraGraphs A G ⊓ extraRVs A l)) a := Formula.realize_inf
  rw [h, holds_exT]
  refine and_congr Formula.realize_relabel (exists_congr fun z => and_congr_right fun _ => ?_)
  have h' : Holds pt (extraGraphs A G ⊓ extraRVs A l) (Sum.elim a z) ↔
      Holds pt (extraGraphs A G) (Sum.elim a z) ∧ Holds pt (extraRVs A l) (Sum.elim a z) :=
    Formula.realize_inf
  rw [h', holds_extraGraphs, holds_extraRVs]

/-- The augmented-domain certificate follows from the ambient graph relation. -/
theorem holds_augmentedDomainCert_of_qe {ψ : LRVpt.Formula (VFVars p k (A.m + l))}
    (b : Fin p ⊕ Fin 0 → K)
    (hG : Holds pt (functionGraphsCert A G) b)
    (hψ : ∀ a, Holds pt ψ a ↔ Holds pt (augmentedDomainRaw A G) a) :
    Holds pt (augmentedDomainCert A G ψ) b := by
  have hG' := (holds_functionGraphsCert A G pt b).mp hG
  have hproj (x : Fin k ⊕ Fin (A.m + l) → K) :
      Sum.elim b x ∘ oldVars A = Sum.elim b (x ∘ Sum.map id (Fin.castAdd l)) := by
    rw [oldVars, Sum.elim_comp_map, Function.comp_id]
  refine Formula.realize_inf.mpr ⟨(holds_allT pt _ b).mpr ?_, (holds_allT pt _ b).mpr ?_⟩
  · intro x _
    apply Formula.realize_imp.mpr
    intro hx
    exact Formula.realize_relabel.mpr (holds_augmentedDomainRaw.mp ((hψ _).mp hx)).1
  · intro x hx
    let a := Sum.elim b x
    apply (holds_allT pt _ a).mpr
    intro z hz
    apply Formula.realize_imp.mpr
    intro hg
    have hg' := holds_extraGraphs.mp hg
    have hlin : Holds pt (ψ.relabel Sum.inl) (Sum.elim a z) ↔ Holds pt ψ a :=
      Formula.realize_relabel
    have hold : Holds pt (A.dom.relabel (Sum.inl ∘ oldVars (l := l) A)) (Sum.elim a z) ↔
        Holds pt A.dom (a ∘ oldVars A) := Formula.realize_relabel
    apply Formula.realize_iff.mpr
    change Holds pt (ψ.relabel Sum.inl) (Sum.elim a z) ↔
      Holds pt (A.dom.relabel (Sum.inl ∘ oldVars (l := l) A) ⊓ extraRVs A l) (Sum.elim a z)
    rw [hlin, hψ, holds_augmentedDomainRaw]
    refine ⟨?_, fun h => ?_⟩
    · rintro ⟨hdom, w, hw, hgw, hrw⟩
      refine Formula.realize_inf.mpr ⟨hold.mpr hdom, holds_extraRVs.mpr (fun j => ?_)⟩
      have hsort : IsSorted (x ∘ Sum.map id (Fin.castAdd l)) := ⟨hx.1, fun i => hx.2 _⟩
      obtain ⟨v, _, _, huniq⟩ := hG' _ hsort (by simpa only [a, hproj] using hdom) j
      have hsame (u : Fin l ⊕ Fin 0 → K) (hu : IsSorted u)
          (hh : Holds pt (G j) (Sum.elim (a ∘ oldVars A)
            (Sum.elim (fun _ => u (Sum.inl j)) Fin.elim0))) : u (Sum.inl j) = v 0 :=
        congrFun (huniq _ (fun _ => hu.1 j) (by simpa only [a, hproj] using hh)) 0
      exact (hrw j).trans (congrArg iRv ((hsame w hw (hgw j)).trans (hsame z hz (hg' j)).symm))
    · obtain ⟨hd, hv⟩ := Formula.realize_inf.mp h
      exact ⟨hold.mp hd, z, hz, hg', holds_extraRVs.mp hv⟩

/-- Adding the `G` coordinates preserves the finite RV fibres and the form presentations. -/
theorem augmentedVFCode_isFamily {B : LRVpt.Formula (Fin p ⊕ Fin 0)}
    {ψ : LRVpt.Formula (VFVars p k (A.m + l))}
    (hA : A.IsFamily B pt)
    (hG : ∀ s : Fin p ⊕ Fin 0 → K, IsSorted s → Holds pt B s →
      ∀ x : Fin k ⊕ Fin A.m → K, IsSorted x → Holds pt A.dom (Sum.elim s x) →
        ∀ j, DefinesNonzeroVF pt (G j) (Sum.elim s x))
    (hψ : ∀ a, Holds pt ψ a ↔ Holds pt (augmentedDomainRaw A G) a) :
    (augmentedVFCode A ψ).IsFamily B pt := by
  let π : (Fin k ⊕ Fin (A.m + l) → K) → (Fin k ⊕ Fin A.m → K) :=
    fun x => x ∘ Sum.map id (Fin.castAdd l)
  have hπ (x : Fin k → K) (v : Fin (A.m + l) → K) :
      π (Sum.elim x v) = Sum.elim x (v ∘ Fin.castAdd l) := by
    funext i
    cases i <;> rfl
  have hsπ (x : Fin k ⊕ Fin (A.m + l) → K) (hs : IsSorted x) : IsSorted (π x) :=
    ⟨hs.1, fun j => hs.2 _⟩
  intro s hs
  have law (x : Fin k ⊕ Fin (A.m + l) → K) :
      Holds pt ψ (Sum.elim s x) ↔ Holds pt A.dom (Sum.elim s (π x)) ∧
        ∃ z : Fin l ⊕ Fin 0 → K, IsSorted z ∧
          (∀ j, Holds pt (G j)
            (Sum.elim (Sum.elim s (π x)) (Sum.elim (fun _ => z (Sum.inl j)) Fin.elim0))) ∧
          ∀ j, x (Sum.inr (Fin.natAdd A.m j)) = iRv (z (Sum.inl j)) := by
    rw [hψ, holds_augmentedDomainRaw, oldVars, Sum.elim_comp_map, Function.comp_id]
    rfl
  refine ⟨fun x hx hd => (hA s hs).1 _ (hsπ x hx) ((law x).mp hd).1, fun hb => ⟨?_, ?_⟩⟩
  · intro x hx
    let S : Set (Fin (A.m + l) → K) := {v | (∀ j, iRV (v j)) ∧ Holds pt ψ (Sum.elim s (Sum.elim x v))}
    change S.Finite
    apply Set.Finite.of_injOn (f := fun v : Fin (A.m + l) → K => v ∘ Fin.castAdd l)
      (t := {v | (∀ j, iRV (v j)) ∧ Holds pt A.dom (Sum.elim s (Sum.elim x v))}) ?_ ?_
      (((hA s hs).2 hb).1 x hx)
    · intro v hv
      exact ⟨fun j => hv.1 _, by simpa only [hπ] using ((law _).mp hv.2).1⟩
    · intro v hv v' hv' he
      obtain ⟨hvdom, z, hz, hgz, hvz⟩ := (law _).mp hv.2
      obtain ⟨_, z', hz', hgz', hvz'⟩ := (law _).mp hv'.2
      have hvπ : π (Sum.elim x v) = π (Sum.elim x v') := by
        rw [hπ, hπ]
        exact congrArg (Sum.elim x) he
      funext i
      refine Fin.addCases (congrFun he) (fun j => ?_) i
      have hFun := hG s hs hb (π (Sum.elim x v)) (hsπ _ ⟨hx, hv.1⟩) hvdom j
      obtain ⟨w, _, _, hu⟩ := hFun
      have h1 := hu (fun _ => z (Sum.inl j)) (fun _ => hz.1 j) (hgz j)
      have h2 := hu (fun _ => z' (Sum.inl j)) (fun _ => hz'.1 j) (by rw [hvπ]; exact hgz' j)
      exact (hvz j).trans ((congrArg iRv (congrFun (h1.trans h2.symm) 0)).trans (hvz' j).symm)
  · intro j x hx hd
    have h := ((hA s hs).2 hb).2 j _ (hsπ x hx) ((law x).mp hd).1
    have hrel (u : K) : Holds pt (((A.form.pres j).relabel (oldVars (l := l) A)).graph)
        (Sum.elim (Sum.elim s x) (fun _ => u)) ↔
        Holds pt (A.form.pres j).graph (Sum.elim (Sum.elim s (π x)) (fun _ => u)) := by
      refine (Formula.realize_relabel (M := Pointed K pt) ..).trans ?_
      rw [Sum.elim_comp_map, oldVars, Sum.elim_comp_map, Function.comp_id, Function.comp_id]
      rfl
    simpa only [augmentedVFCode, FormCode.relabel, hrel] using h

end AmbientDomain

section AmbientResolution

open DiamondIntegral.Section3 SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section5 (canonical canonicalImage)
open SpecialTransformations.Section4 (mixedValues)
open SpecializingHK.PaperI.Section2 (graphTau)

open Lean Elab Command in
local elab "open_claim_resolution_extraction" : command => do
  let ns := mkPrivateNameCore `SpecializingHK.PaperI.Section4.ResolutionExists
    `SpecializingHK.PaperI.Section4
  let names := [`Request, `Extracted, `presentationRequest, `labelsRequest, `chainRequests,
    `extract_chain, `PresAt, `presentation_spec, `StageDefines, `holds_initial, `canonical_mem_iff,
    `graph_tau_mem, `pres_cert, `form_agreement_cert, `holds_all_point, `last_stage_labels,
    `subst_labels, `labels_spec, `realizes_contraction]
  let access := [(`requestSpace, `Request.space), (`requestSet, `Request.set),
    (`extractedMk, `Extracted.mk), (`extractedFormula, `Extracted.formula), (`extractedQF, `Extracted.qf)]
  modifyScope fun scope =>
    {scope with openDecls := (names.map (fun n => .explicit n (ns ++ n)) ++
      access.map (fun (a, n) => .explicit a (ns ++ n))) ++ scope.openDecls}

open_claim_resolution_extraction

/-- The retained coordinates of an ambient label come from a point of the original VF code.
Its presentation coordinate is a nonzero RV element. -/
def ResolutionLabelLift (R : HenRealization) {p q k : ℕ}
    (T : ResolutionCode p q k) (b : Fin p ⊕ Fin q → R.M) : Prop :=
  ∀ u : Fin (k + T.l) → CanonicalRV.RVSort R.M,
    Holds R.ϖ T.labels (Sum.elim b (fun j => (u j).val)) →
      ∃ (x : Fin k → VFType (M := R.M)) (v : Fin T.m → CanonicalRV.RVSort R.M),
        Holds R.ϖ T.dom (Sum.elim b (mixedValues (x, v))) ∧
        (∀ j, u (T.keptIndex j.castSucc) = v j) ∧ (u T.tauIndex).val ≠ iRVZero

/-- Extract a resolution at the original parameter tuple, when every ground-definable set
can be coded at that tuple. The resolution retains the original domain and form, and its
certificate holds in the ambient model. -/
theorem exists_resolutionCode_at_parameters (R : HenRealization) {p q k : ℕ}
    (A : VFCode p q k) (hA : A.IsQF) (s : Fin p ⊕ Fin q → R.M) (W : VFCode.Obj R k)
    (hW : A.Realizes R s W)
    (hCode : ∀ (Q : Space LRV R.M)
      (D : GammaGroundDefSet R.hc R.S.toGammaGroundContext.base Q),
      ∃ φ : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ Q.Index), φ.IsQF ∧
        ∀ z : Q.domain, Q.decode z ∈ D.carrier ↔ Holds R.ϖ φ (Sum.elim s z.val)) :
    ∃ T : ResolutionCode p q k, T.vfCode = A ∧ T.IsQF ∧ Holds R.ϖ T.cert s ∧
      ResolutionLabelLift R T s ∧ ∃ U : RVCode.Obj R k, T.contraction.Realizes R s U := by
  classical
  rcases A with ⟨m, dom, form⟩
  have hm : W.arity = m := hW.arity
  subst m
  let A : VFCode p q k := ⟨W.arity, dom, form⟩
  obtain ⟨P, ⟨D⟩⟩ := exists_measured_resolution W
  have hReq (J : Request R) : Nonempty (Extracted R s J) := by
    obtain ⟨φ, hφ, h⟩ := hCode (requestSpace J) (requestSet J)
    exact ⟨extractedMk φ hφ h⟩
  obtain ⟨f⟩ := hReq (presentationRequest R W P)
  obtain ⟨U⟩ := hReq (labelsRequest R D)
  obtain ⟨chain, hChainQF, hIndex, hChain⟩ := extract_chain R D.chain.chain
    (fun J _ => hReq J)
  let T : ResolutionCode p q k :=
    ⟨A.m, A.dom, A.form, ⟨P.exponent, P.exponent_pos,
      (extractedFormula f).relabel (Equiv.sumAssoc _ _ _).symm⟩, D.l, chain, extractedFormula U⟩
  have hDom (x : SpecialTransformations.Section5.Point (M := R.M) k W.arity) :
      Holds R.ϖ T.dom (Sum.elim s (mixedValues x)) ↔ x ∈ W.domain.carrier :=
    (hW.dom x.1 x.2).symm
  have hPres (w : W.domain) (v : CanonicalRV.RVSort R.M) :
      PresAt T.pres (Sum.elim s (mixedValues w.val)) v ↔ v = (P.map w).val 0 :=
    presentation_spec f w v
  have hInitial : StageDefines s (A0 T) (canonicalImage (graphTau W P)) := by
    intro x
    rw [show _ ↔ _ from holds_initial T s x]
    rw [canonical_mem_iff, graph_tau_mem]
    let y : SpecialTransformations.Section5.Point (M := R.M) k W.arity :=
      (x.1, x.2 ∘ Fin.natAdd k ∘ Fin.castSucc)
    constructor
    · rintro ⟨⟨hx, hrv⟩, hp⟩
      let w : W.domain := ⟨y, (hDom y).mp hx⟩
      exact ⟨hrv, w.property, (hPres w _).mp hp⟩
    · rintro ⟨hrv, hx, hp⟩
      let w : W.domain := ⟨y, hx⟩
      exact ⟨⟨(hDom y).mpr hx, hrv⟩, (hPres w _).mpr hp⟩
  obtain ⟨hChainCert, hLast⟩ := hChain (A0 T) hInitial
  have hT : T.IsQF := ⟨hA.1, hA.2, isQF_relabel (extractedQF f) _, hChainQF, extractedQF U⟩
  have hCert : Holds R.ϖ T.cert s := by
    have hi {α ι : Type} [Finite ι] (f : ι → LRVpt.Formula α) (a : α → R.M) :
        Holds R.ϖ (Formula.iInf f) a ↔ ∀ i, Holds R.ϖ (f i) a := Formula.realize_iInf
    have hinf {α : Type} (φ ψ : LRVpt.Formula α) (a : α → R.M) :
        Holds R.ϖ (φ ⊓ ψ) a ↔ Holds R.ϖ φ a ∧ Holds R.ϖ ψ a := Formula.realize_inf
    simp only [ResolutionCode.cert, hinf, hi]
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
    · have hiff {α : Type} (φ ψ : LRVpt.Formula α) (a : α → R.M) :
          Holds R.ϖ (φ.iff ψ) a ↔ (Holds R.ϖ φ a ↔ Holds R.ϖ ψ a) := Formula.realize_iff
      simp only [labelsCert, holds_all_point, hiff]
      intro x
      exact (hLast x).trans ((last_stage_labels D x).trans
        (((subst_labels s (extractedFormula U) x).trans (labels_spec U (canonical x).2)).symm))
  have hkeep (j : Fin (W.arity + 1)) : T.keptIndex j = D.tauIndex j := by
    change Fin.natAdd k (chainIndex chain (Fin.natAdd k j)) =
      Fin.natAdd k (chainRvIndex D.chain.chain (Fin.natAdd k j))
    rw [hIndex]
  refine ⟨T, rfl, hT, hCert, ?_, D.contraction, ?_⟩
  · intro u hu
    obtain ⟨w, hw, he⟩ := (labels_spec U u).mp hu
    obtain ⟨z, hz⟩ := D.toMap_bijective.2 ⟨w, hw⟩
    have hz0 := (hInitial z.val).mpr z.property
    let v : Fin W.arity → CanonicalRV.RVSort R.M := z.val.2 ∘ Fin.natAdd k ∘ Fin.castSucc
    have hN (j : Fin (W.arity + 1)) :
        u (T.keptIndex j) = z.val.2 (Fin.natAdd k j) := by
      have he' := congrArg (fun a : ↥(canonicalImage D.B) => a.val.2 (D.tauIndex j)) hz
      change (D.toMap z).val.2 (D.tauIndex j) = w.2 (D.tauIndex j) at he'
      rw [hkeep, ← he, ← he']
      exact D.toMap_rv z j
    refine ⟨z.val.1, v, ((holds_initial T s z.val).mp hz0).1.1, fun j => hN j.castSucc, ?_⟩
    let a : W.domain := ⟨(z.val.1, v), (hDom _).mp ((holds_initial T s z.val).mp hz0).1.1⟩
    have hp := (hPres a _).mp ((holds_initial T s z.val).mp hz0).2
    change (u (T.keptIndex (Fin.last W.arity))).val ≠ iRVZero
    rw [hN, hp]
    intro h
    exact P.ne_infinity a (Subtype.ext h)
  · exact realizes_contraction D T s rfl rfl (hkeep _) (labels_spec U)

/-- Ground-definable sets over `dcl(ϖ, b)` have quantifier-free codes in `b` alone.
The extra generator in the fixed-root coding lemma is specialized to the named point. -/
theorem exists_qfFormula_at_generated_parameters (R : HenRealization) {p q : ℕ}
    (b : Fin p ⊕ Fin q → R.M)
    (hbase : (R.S.base : Set R.M) = SpecialTransformations.Section3.definableClosure
      (insert R.ϖ (Set.range b)))
    (Q : Space LRV R.M) (D : GammaGroundDefSet R.hc R.S.toGammaGroundContext.base Q) :
    ∃ φ : LRVpt.Formula ((Fin p ⊕ Fin q) ⊕ Q.Index), φ.IsQF ∧
      ∀ z : Q.domain, Q.decode z ∈ D.carrier ↔ Holds R.ϖ φ (Sum.elim b z.val) := by
  let b' := SpecializingHK.PaperI.Section6.pack R.ϖ b
  have hr : insert R.ϖ (Set.range b') = insert R.ϖ (Set.range b) := by
    ext x
    constructor
    · rintro (rfl | ⟨i, rfl⟩)
      · exact Or.inl rfl
      · rcases i with i | j
        · exact Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨Sum.inl j, rfl⟩) i
        · exact Or.inr ⟨Sum.inr j, rfl⟩
    · rintro (rfl | ⟨i, rfl⟩)
      · exact Or.inl rfl
      · rcases i with i | j
        · exact Or.inr ⟨Sum.inl i.succ, rfl⟩
        · exact Or.inr ⟨Sum.inr j, rfl⟩
  obtain ⟨φ, hφ, hspec⟩ := SpecializingHK.PaperI.Section6.exists_qfFormula_of_gammaGroundDefSet
    R.hc R.ϖ R.S b' (hr.symm ▸ hbase) D
  let f : (Fin (p + 1) ⊕ Fin q) ⊕ Q.Index → LRVpt.Term ((Fin p ⊕ Fin q) ⊕ Q.Index) :=
    Sum.elim (Sum.elim (Fin.cons tPt (Term.var ∘ Sum.inl ∘ Sum.inl))
      (Term.var ∘ Sum.inl ∘ Sum.inr)) (Term.var ∘ Sum.inr)
  refine ⟨φ.subst f, qfSubst hφ f, fun z => (hspec z).trans ?_⟩
  have h : (fun i => (f i).realize (M := Pointed R.M R.ϖ) (Sum.elim b z.val)) =
      Sum.elim b' z.val := by
    funext i
    rcases i with (i | i) | i
    · exact Fin.cases rfl (fun j => by simp only [f, b', SpecializingHK.PaperI.Section6.pack,
          Fin.cons_succ, Term.realize_var, Sum.elim_inl, Function.comp_apply]) i
    · rfl
    · rfl
  change BoundedFormula.Realize (M := Pointed R.M R.ϖ) φ _ default ↔
    BoundedFormula.Realize (M := Pointed R.M R.ϖ) (φ.subst f) _ default
  rw [BoundedFormula.realize_subst, h]

/-- The augmented VF family admits a coded resolution over the generated base, with
the original parameter tuple and the original weight pulled back to the decorated domain. -/
theorem exists_augmented_resolution_at_generated_parameters (R : HenRealization) {p k l : ℕ}
    (B : LRVpt.Formula (Fin p ⊕ Fin 0)) (A : VFCode p 0 k) (G : VFGraphs A l)
    (hU : UnifHyp B A G) (b : Fin p ⊕ Fin 0 → R.M) (hb : IsSorted b) (hbB : Holds R.ϖ B b)
    (hbase : (R.S.base : Set R.M) = SpecialTransformations.Section3.definableClosure
      (insert R.ϖ (Set.range b))) :
    ∃ (ψ : LRVpt.Formula (VFVars p k (A.m + l))) (T : ResolutionCode p 0 k),
      T.vfCode = augmentedVFCode A ψ ∧ T.IsQF ∧ Holds R.ϖ T.cert b ∧
      (∀ v, Holds R.ϖ ψ v ↔ Holds R.ϖ (augmentedDomainRaw A G) v) ∧
      ResolutionLabelLift R T b ∧ ∃ U : RVCode.Obj R k, T.contraction.Realizes R b U := by
  obtain ⟨ψ, hψ, hqe⟩ := exists_augmentedVFCode A G hU.2.1
  have hψ' := hqe R.M R.ϖ R.models_ACVFpt
  obtain ⟨hA, hG⟩ := hU.2.2.2 R.M R.ϖ R.models_ACVFpt
  have hfamily := augmentedVFCode_isFamily hA hG hψ'
  have hmem (i : Fin p ⊕ Fin 0) : b i ∈ R.S.base := by
    change b i ∈ (R.S.base : Set R.M)
    rw [hbase]
    exact SpecialTransformations.Section3.subset_definableClosure _ (Or.inr ⟨i, rfl⟩)
  obtain ⟨W, hW⟩ := (augmentedVFCode A ψ).exists_realizesIn R.hc R.S R.ϖ R.mem B hfamily b hb hmem hbB
  obtain ⟨T, hTA, hT, hcert, hLift, hcontr⟩ := exists_resolutionCode_at_parameters R _ hψ b W hW
    (exists_qfFormula_at_generated_parameters R b hbase)
  exact ⟨ψ, T, hTA, hT, hcert, hψ', hLift, hcontr⟩

end AmbientResolution

section GammaDecomposition

open DiamondIntegral.Section2.GammaStable

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

private theorem halfspaceBoolean_mono' {n : ℕ} {Δ E : Set (Γ M)}
    {X : Set (Fin n → Γ M)} (h : HalfspaceBoolean Δ X) (he : Δ ⊆ E) :
    HalfspaceBoolean E X := by
  induction h with
  | halfspace a δ hδ => exact .halfspace a δ (he hδ)
  | compl _ ih => exact ih.compl
  | inter _ _ ih₁ ih₂ => exact ih₁.inter ih₂
  | univ => exact .univ

private theorem halfspace_finite_parameters {n : ℕ} {Δ : Set (Γ M)}
    {X : Set (Fin n → Γ M)} (h : HalfspaceBoolean Δ X) :
    ∃ F : Finset (Γ M), (↑F : Set (Γ M)) ⊆ Δ ∧ HalfspaceBoolean (F : Set (Γ M)) X := by
  classical
  induction h with
  | halfspace a δ hδ => exact ⟨{δ}, by simpa, .halfspace a δ (by simp)⟩
  | compl _ ih =>
    obtain ⟨F, hF, h⟩ := ih
    exact ⟨F, hF, h.compl⟩
  | inter _ _ ih₁ ih₂ =>
    obtain ⟨F, hF, h₁⟩ := ih₁
    obtain ⟨G, hG, h₂⟩ := ih₂
    exact ⟨F ∪ G, fun x hx => (Finset.mem_union.mp hx).elim (fun hf => hF hf) (fun hg => hG hg),
      (halfspaceBoolean_mono' h₁ (fun x hx => Finset.mem_union_left _ hx)).inter
        (halfspaceBoolean_mono' h₂ (fun x hx => Finset.mem_union_right _ hx))⟩
  | univ => exact ⟨∅, by simp, .univ⟩

private theorem halfspace_homogenize {n d : ℕ} {Δ : Set (Γ M)} {X : Set (Fin n → Γ M)}
    (hX : HalfspaceBoolean Δ X) (c : Fin d → Γ M) (hc : Δ ⊆ Set.range c) :
    ∃ Y : Set (Fin (n + d) → Γ M), HalfspaceBoolean {1} Y ∧
      X = (fun x => Fin.append x c) ⁻¹' Y := by
  classical
  induction hX with
  | halfspace a δ hδ =>
    obtain ⟨j, hj⟩ := hc hδ
    let b : Fin d → ℤ := fun i => if i = j then -1 else 0
    refine ⟨_, .halfspace (Fin.append a b) 1 (Set.mem_singleton _), ?_⟩
    ext x
    change (∏ i, x i ^ a i) ≤ δ ↔ (∏ i, Fin.append x c i ^ Fin.append a b i) ≤ 1
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    have hp : (∏ i, c i ^ b i) = (c j)⁻¹ := by
      simp [b]
    rw [hp, hj, ← div_eq_mul_inv, div_le_one']
  | compl _ ih =>
    obtain ⟨Y, hY, rfl⟩ := ih
    exact ⟨Yᶜ, hY.compl, rfl⟩
  | inter _ _ ih₁ ih₂ =>
    obtain ⟨Y, hY, rfl⟩ := ih₁
    obtain ⟨Z, hZ, rfl⟩ := ih₂
    exact ⟨Y ∩ Z, hY.inter hZ, rfl⟩
  | univ => exact ⟨Set.univ, .univ, rfl⟩

/-- A value-group set defined using constants from `Δ` is a fibre of a parameter-free
homogeneous normal form over a finite tuple of constants from `Δ`. -/
theorem halfspace_fibre_normalForm {n : ℕ} {Δ : Set (Γ M)} {X : Set (Fin n → Γ M)}
    (hX : HalfspaceBoolean Δ X) :
    ∃ (d : ℕ) (c : Fin d → Γ M) (nf : GammaNormalForm (n + d)),
      (∀ i, c i ∈ Δ) ∧ ∀ x, x ∈ X ↔ Fin.append x c ∈ nf.evalGamma := by
  classical
  obtain ⟨F, hF, hXF⟩ := halfspace_finite_parameters hX
  let e := Fintype.equivFin {v : Γ M // v ∈ F}
  let c (i : Fin (Fintype.card {v : Γ M // v ∈ F})) := (e.symm i).val
  have hc : (↑F : Set (Γ M)) ⊆ Set.range c :=
    fun u hu => ⟨e ⟨u, hu⟩, congrArg Subtype.val (e.symm_apply_apply ⟨u, hu⟩)⟩
  obtain ⟨Y, hY, hXY⟩ := halfspace_homogenize hXF c hc
  obtain ⟨nf, hnf⟩ := halfspaceBoolean_one_normalForm hY
  refine ⟨_, c, nf, fun i => hF (e.symm i).property, fun x => ?_⟩
  rw [hXY, hnf]
  rfl


/-- The rational-affine pieces of a tuple-valued value-group map may be taken disjoint,
with each piece expressed as a fibre of a homogeneous normal form. -/
theorem gamma_affine_partition_normal_forms
    (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M) (N : LRV.Substructure M)
    {m l : ℕ} (X : Set (Fin m → Γ M)) (f : (Fin m → Γ M) → Fin l → Γ M)
    (hX : HalfspaceBoolean (valueGroup (N : Set M)) X)
    (hf : (N : Set M).Definable LRV
      (codeSet {z : Fin (m + l) → Γ M | z ∘ Fin.castAdd l ∈ X ∧
        f (z ∘ Fin.castAdd l) = z ∘ Fin.natAdd m})) :
    ∃ (r : ℕ) (d : Fin r → ℕ) (c : ∀ i, Fin (d i) → Γ M)
      (nf : ∀ i, GammaNormalForm (m + d i))
      (a : Fin r → Fin l → Fin m → ℤ) (q : Fin r → Fin l → ℕ)
      (v : Fin r → Fin l → Γ M),
      (∀ i j, c i j ∈ valueGroup (N : Set M)) ∧
      (∀ i j, v i j ∈ valueGroup (N : Set M)) ∧ (∀ i j, 0 < q i j) ∧
      (∀ x, x ∈ X ↔ ∃! i, Fin.append x (c i) ∈ (nf i).evalGamma) ∧
      (∀ i x, Fin.append x (c i) ∈ (nf i).evalGamma → x ∈ X) ∧
      ∀ i x, Fin.append x (c i) ∈ (nf i).evalGamma →
        ∀ j, f x j ^ q i j = v i j * ∏ k, x k ^ a i j k := by
  classical
  obtain ⟨r, a, q, v, Y, hq, hv, hY, hcover, ha⟩ :=
    gamma_piecewise_rational_linear_tuple hc S N X f hf
  let Z (i : Fin r) := (X ∩ Y i) ∩ (⋃ j ∈ {j : Fin r | j < i}, Y j)ᶜ
  have hZ (i : Fin r) : HalfspaceBoolean (valueGroup (N : Set M)) (Z i) :=
    (hX.inter (hY i)).inter (HalfspaceBoolean.biUnion (Set.toFinite _) Y (fun j _ => hY j)).compl
  have hzmem (i : Fin r) (x : Fin m → Γ M) :
      x ∈ Z i ↔ x ∈ X ∧ x ∈ Y i ∧ ∀ j, j < i → x ∉ Y j := by
    simp only [Z, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
      not_exists, and_assoc]
  have hpart (x : Fin m → Γ M) : x ∈ X ↔ ∃! i, x ∈ Z i := by
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover hx)
      have he : ∃ n : ℕ, ∃ hn : n < r, x ∈ Y ⟨n, hn⟩ := ⟨i, i.isLt, hi⟩
      obtain ⟨hn, hy⟩ := Nat.find_spec he
      let j : Fin r := ⟨Nat.find he, hn⟩
      have hmin (k : Fin r) (hk : k < j) : x ∉ Y k :=
        fun h => Nat.find_min he hk ⟨k.isLt, h⟩
      refine ⟨j, (hzmem j x).mpr ⟨hx, hy, hmin⟩, fun i hi => ?_⟩
      obtain ⟨_, hiY, hmin'⟩ := (hzmem i x).mp hi
      exact le_antisymm (le_of_not_gt (fun hj => hmin' j hj hy))
        (le_of_not_gt (fun hj => hmin i hj hiY))
    · rintro ⟨i, hi, _⟩
      exact ((hzmem i x).mp hi).1
  choose d c nf hc' hnf using fun i => halfspace_fibre_normalForm (hZ i)
  refine ⟨r, d, c, nf, a, q, v, hc', hv, hq,
    fun x => (hpart x).trans (existsUnique_congr fun i => hnf i x), ?_, ?_⟩
  · intro i x hx
    exact ((hzmem i x).mp ((hnf i x).mpr hx)).1
  · intro i x hx
    have h := (hzmem i x).mp ((hnf i x).mpr hx)
    exact ha i x ⟨h.1, h.2.1⟩

end GammaDecomposition

section GeneratedRealization

open SpecializingHK.PaperI.Section6 (PointedAmbient ambientGeneratedPaperBase
  ambientParamBase mem_ambientParamBase_point)

open Lean Elab Command in
local elab "open_claim_realization_lemmas" : command => do
  let names := [
    (`ambient_point_vf_nontrivial, mkPrivateNameCore `SpecializingHK.PaperI.Section6.FixedRootAmbient
      `SpecializingHK.PaperI.Section6.ambient_point_vf_nontrivial),
    (`models_qf_embedding, mkPrivateNameCore `SpecializingHK.PaperI.Section4.Models
      `SpecializingHK.PaperI.Section4.models_qf_embedding),
    (`pointedEmbedding, mkPrivateNameCore `SpecializingHK.PaperI.Section4.Models
      `SpecializingHK.PaperI.Section4.pointedEmbedding),
    (`isSorted_embedding_iff, mkPrivateNameCore `SpecializingHK.PaperI.Section4.FormulaKit
      `SpecializingHK.PaperI.Section4.isSorted_embedding_iff)]
  modifyScope fun scope =>
    {scope with openDecls := names.map (fun (a, n) => .explicit a n) ++ scope.openDecls}

open_claim_realization_lemmas

private def realizeGeneratedBase (U : PointedAmbient) {p : ℕ}
    (b : Fin p ⊕ Fin 0 → U.M) (hb : IsSorted b) : HenRealization := by
  let S := ambientGeneratedPaperBase U U.ϖ b U.point_isVF hb
  let B := SpecialTransformations.Section3.definableClosureSubstructure U.hc
    (insert U.ϖ (Set.range b))
  have hSB : S.base = B := by
    change ambientParamBase U U.ϖ b = B
    apply SetLike.coe_injective
    change SpecialTransformations.Section3.definableClosure ({U.ϖ, U.ϖ} ∪ Set.range b) =
      SpecialTransformations.Section3.definableClosure (insert U.ϖ (Set.range b))
    simp
  have hϖ : U.ϖ ∈ S.base := mem_ambientParamBase_point U U.ϖ b
  have hF : SpecializingHK.PaperI.Section3.IsVFField S.base := by
    rw [hSB]
    exact definableClosureSubstructure_isVFField U.hc _
  have hhens : SpecializingHK.PaperI.Section3.IsHenselian S.base := by
    refine ⟨S.isBase.vfGenerated, hF, ?_, ?_⟩
    · change HenselianLocalRing ((SpecializingHK.PaperI.Section3.ambientValuation (M := U.M)).comap
        (SpecializingHK.PaperI.Section3.vfSubfield S.base hF).subtype).valuationSubring
      apply DiamondIntegral.Section2.henselian_of_definableClosure_eq
        SpecializingHK.PaperI.Section3.ambientValuation
        SpecialTransformations.Section3.Values.presentation_compatible (S.base : Set U.M)
          ⟨SpecializingHK.PaperI.Section3.vfSubfield S.base hF, fun _ => Iff.rfl⟩
      rw [hSB]
      exact SpecialTransformations.Section3.definableClosure_idempotent _
    · obtain ⟨x, hx, hx0, hx1⟩ := ambient_point_vf_nontrivial U
      exact ⟨x, hx.symm ▸ hϖ, hx0, ne_of_lt hx1⟩
  exact
    { M := U.M
      hc := U.hc
      S := S
      hens := hhens
      ϖ := U.ϖ
      mem := hϖ
      point := U.point
      G := U.G
      hv := U.hv }

/-- Move the parameter to a saturated ambient model with the same quantifier-free type
and use `dcl(ϖ, b)` as the henselian base. -/
theorem exists_realization_over_generated_parameters {K : Type} [LRV.Structure K] {p : ℕ}
    (pt : K) (hK : ModelsTheory pt ACVFpt) (b : Fin p ⊕ Fin 0 → K) (hb : IsSorted b) :
    ∃ (R : HenRealization) (b' : Fin p ⊕ Fin 0 → R.M), IsSorted b' ∧
      (R.S.base : Set R.M) = SpecialTransformations.Section3.definableClosure
        (insert R.ϖ (Set.range b')) ∧
      ∀ φ : LRVpt.Formula (Fin p ⊕ Fin 0), φ.IsQF →
        (Holds pt φ b ↔ Holds R.ϖ φ b') := by
  have : Nonempty K := ⟨pt⟩
  let κ : Cardinal := Order.succ (max Cardinal.aleph0 (Cardinal.mk K))
  have hreg : κ.IsRegular := Cardinal.isRegular_succ (le_max_left _ _)
  have hκ : Cardinal.aleph0 < κ := (le_max_left _ _).trans_lt (Order.lt_succ _)
  obtain ⟨N, sN, e, hsat, hhom⟩ :=
    DiamondIntegral.Section5.MonsterModels.exists_saturated_homogeneous_extension (L := LRV) K κ hreg
  obtain ⟨h00, hcan, hpt⟩ := (modelsTheory_ACVFpt_iff pt).mp hK
  have hN00 := (e.theory_model_iff Axioms.ACVF00).mp h00
  have hNc := canonical_of_native ((e.theory_model_iff ACVFQE.Models.HenselianTheory.canonicalNative).mp hcan)
  have hNpt := (models_qf_embedding e.toEmbedding pt pointAxiom_isQF).mpr hpt
  let U := PointedAmbient.ofModel00 hNc hN00 hκ hsat hhom (e pt) hNpt
  have hb' := (isSorted_embedding_iff e.toEmbedding b).mpr hb
  let R := realizeGeneratedBase U (e ∘ b) hb'
  refine ⟨R, e ∘ b, hb', ?_, fun φ hφ => ?_⟩
  · change (ambientParamBase U U.ϖ (e ∘ b) : Set U.M) = _
    change SpecialTransformations.Section3.definableClosure ({U.ϖ, U.ϖ} ∪ Set.range (e ∘ b)) =
      SpecialTransformations.Section3.definableClosure (insert U.ϖ (Set.range (e ∘ b)))
    simp
  · let j := pointedEmbedding e.toEmbedding pt
    have h := hφ.realize_embedding (M := Pointed K pt) (N := Pointed N (e pt)) j
      (v := b) (xs := (default : Fin 0 → Pointed K pt))
    change BoundedFormula.Realize (M := Pointed N (e pt)) φ (e ∘ b)
        (j ∘ (default : Fin 0 → Pointed K pt)) ↔
      BoundedFormula.Realize (M := Pointed K pt) φ b default at h
    rw [Unique.eq_default (j ∘ (default : Fin 0 → Pointed K pt))] at h
    exact h.symm

end GeneratedRealization

/-- It suffices to construct the certificate data over a henselian realization
whose base is generated by the distinguished point and the VF parameters. -/
def Claim42GeneratedData : Prop :=
  ∀ {p k l : ℕ} (B : LRVpt.Formula (Fin p ⊕ Fin 0)) (A : VFCode p 0 k)
    (G : VFGraphs A l), UnifHyp B A G →
    ∀ (R : HenRealization) (b : Fin p ⊕ Fin 0 → R.M), IsSorted b → Holds R.ϖ B b →
      (R.S.base : Set R.M) = SpecialTransformations.Section3.definableClosure
        (insert R.ϖ (Set.range b)) →
      ∃ (r : ℕ) (D : Fin r → UnifTerm p l) (C : ClaimCertificateData A D),
        (∀ i, (D i).Valid B) ∧ C.resolution.IsQF ∧
        (∀ i, (C.source i).IsQF) ∧ (∀ i, (C.graph i).IsQF) ∧ Holds R.ϖ (C.formula G) b

theorem claim42_of_generated_data (h : Claim42GeneratedData) : Claim42 := by
  apply claim42_of_ambient_data
  intro p k l B A G hHyp K inst pt hPt b hb hB
  obtain ⟨R, b', hb', hbase, hType⟩ := exists_realization_over_generated_parameters pt hPt b hb
  obtain ⟨r, D, C, hD, hT, hU, hF, hC⟩ :=
    h B A G hHyp R b' hb' ((hType B hHyp.1).mp hB) hbase
  obtain ⟨ψ, hψ, hqe⟩ := pointedQE (C.formula G)
  exact ⟨r, D, C, hD, hT, hU, hF,
    (hqe K pt hPt b).mp ((hType ψ hψ).mpr ((hqe R.M R.ϖ R.models_ACVFpt b').mpr hC))⟩

/-- The remaining geometric construction. Starting with a coded resolution of the
augmented family, construct the finite RV pieces and verify their partition,
product description, and weight equations in the ambient model. -/
def Claim42RVDecomposition : Prop :=
  ∀ {p k l : ℕ} (B : LRVpt.Formula (Fin p ⊕ Fin 0)) (A : VFCode p 0 k)
    (G : VFGraphs A l), UnifHyp B A G →
    ∀ (R : HenRealization) (b : Fin p ⊕ Fin 0 → R.M), IsSorted b → Holds R.ϖ B b →
      (R.S.base : Set R.M) = SpecialTransformations.Section3.definableClosure
        (insert R.ϖ (Set.range b)) →
      ∀ (ψ : LRVpt.Formula (VFVars p k (A.m + l))) (T : ResolutionCode p 0 k),
        T.vfCode = augmentedVFCode A ψ → T.IsQF → Holds R.ϖ T.cert b →
        (∀ v, Holds R.ϖ ψ v ↔ Holds R.ϖ (augmentedDomainRaw A G) v) →
        ResolutionLabelLift R T b →
        (∃ U : RVCode.Obj R k, T.contraction.Realizes R b U) →
        ∃ (r : ℕ) (D : Fin r → UnifTerm p l) (C : ClaimCertificateData A D),
          C.resolution = T ∧ (∀ i, (D i).Valid B) ∧
          (∀ i, (C.source i).IsQF) ∧ (∀ i, (C.graph i).IsQF) ∧
          Holds R.ϖ (rvPartitionCert C.labelFormula C.source) b ∧
          (∀ i, Holds R.ϖ (C.pieceCert i) b)

private theorem resolution_dom_of_augmentedCode {p k l : ℕ} {A : VFCode p 0 k}
    {ψ : LRVpt.Formula (VFVars p k (A.m + l))} {T : ResolutionCode p 0 k}
    (he : T.vfCode = augmentedVFCode A ψ) (hm : T.m = A.m + l)
    {K : Type} [LRV.Structure K] (pt : K) (v : VFVars p k (A.m + l) → K) :
    Holds pt (T.dom.relabel (Sum.map id (Sum.map id (Fin.cast hm)))) v ↔ Holds pt ψ v := by
  rcases T with ⟨m, dom, form, pres, n, chain, labels⟩
  change VFCode.mk m dom form = VFCode.mk (A.m + l) ψ (A.form.relabel (oldVars A)) at he
  cases he
  have hb :
      v ∘ Sum.map id (Sum.map id (Fin.cast hm)) = v := by
    funext i
    rcases i with i | (i | i) <;> rfl
  change Holds pt (ψ.relabel _) v ↔ Holds pt ψ v
  exact Formula.realize_relabel.trans (Iff.of_eq (congrArg (Holds pt ψ) hb))

/-- Steps 1 and 5, with type transfer, reduce the Claim to the RV decomposition. -/
theorem claim42_of_rv_decomposition (h : Claim42RVDecomposition) : Claim42 := by
  apply claim42_of_generated_data
  intro p k l B A G hU R b hb hB hbase
  obtain ⟨ψ, T, he, hT, hCert, hψ, hLift, hContr⟩ :=
    exists_augmented_resolution_at_generated_parameters R B A G hU b hb hB hbase
  obtain ⟨r, D, C, hCT, hD, hU', hF, hP, hPieces⟩ :=
    h B A G hU R b hb hB hbase ψ T he hT hCert hψ hLift hContr
  have hG := (holds_functionGraphsCert A G R.ϖ b).mpr
    ((hU.2.2.2 R.M R.ϖ R.models_ACVFpt).2 b hb hB)
  have hr : Holds R.ϖ C.resolution.cert b := by rwa [hCT]
  have ha : Holds R.ϖ (augmentedDomainCert A G C.domainFormula) b :=
    holds_augmentedDomainCert_of_qe b hG (fun v =>
      (resolution_dom_of_augmentedCode (hCT.symm ▸ he) C.arity R.ϖ v).trans (hψ v))
  refine ⟨r, D, C, hD, hCT.symm ▸ hT, hU', hF, ?_⟩
  exact Formula.realize_inf.mpr
    ⟨Formula.realize_inf.mpr ⟨Formula.realize_inf.mpr ⟨Formula.realize_inf.mpr ⟨hr, hG⟩, ha⟩, hP⟩,
      Formula.realize_iInf.mpr hPieces⟩

section GuardedData

variable {K : Type} [LRV.Structure K] {p m r : ℕ}

private theorem holds_inf' (pt : K) {α : Type}
    (φ ψ : LRVpt.Formula α) (x : α → K) :
    Holds pt (φ ⊓ ψ) x ↔ Holds pt φ x ∧ Holds pt ψ x := Formula.realize_inf

private theorem holds_imp' (pt : K) {α : Type}
    (φ ψ : LRVpt.Formula α) (x : α → K) :
    Holds pt (φ.imp ψ) x ↔ (Holds pt φ x → Holds pt ψ x) := Formula.realize_imp

private theorem holds_relabel' (pt : K) {α β : Type} (φ : LRVpt.Formula α)
    (f : α → β) (x : β → K) :
    Holds pt (φ.relabel f) x ↔ Holds pt φ (x ∘ f) := Formula.realize_relabel

private theorem holds_iInf' (pt : K) {α ι : Type} [Finite ι]
    (φ : ι → LRVpt.Formula α) (x : α → K) :
    Holds pt (Formula.iInf φ) x ↔ ∀ i, Holds pt (φ i) x := Formula.realize_iInf

private theorem holds_nonzero' (pt : K) {α : Type} (i : α) (a : α → K) :
    Holds pt (nonzero i) a ↔ a i ≠ iRVZero := by
  change (nonzero i).Realize (M := Pointed K pt) a ↔ _
  simp only [nonzero, Formula.realize_not, Formula.realize_equal, Term.realize_var, PtTerm.rvZero]
  have hzero : (Term.func (Sum.inl Fn.rvZero) Fin.elim0 : LRVpt.Term α).realize
      (M := Pointed K pt) a = iRVZero := by
    change Structure.funMap (L := LRV) Fn.rvZero _ = Structure.funMap (L := LRV) Fn.rvZero _
    exact congrArg (Structure.funMap (L := LRV) (M := K) Fn.rvZero) (Subsingleton.elim _ _)
  rw [hzero]

private theorem holds_residueFibreCert_iff (pt : K) (V : LRVpt.Formula (RVVars p m))
    (b : Params p → K) :
    Holds pt (residueFibreCert V) b ↔
      (∀ u : RVBlock m → K, IsSorted u → Holds pt V (Sum.elim b u) →
        ∀ j, u (Sum.inr j) ≠ iRVZero) ∧
      ∀ u v : RVBlock m → K, IsSorted u → IsSorted v →
        Holds pt V (Sum.elim b u) → Holds pt V (Sum.elim b v) →
        ∀ j, Holds pt (vrvEqF (Term.var (0 : Fin 2)) (Term.var 1))
          ![u (Sum.inr j), v (Sum.inr j)] := by
  simp only [residueFibreCert, holds_inf', holds_allT, holds_imp', holds_iInf',
    holds_nonzero', Sum.elim_inr, holds_relabel', Sum.elim_comp_inl,
    Sum.elim_comp_map, Function.comp_id, and_imp]
  have hcompare (u v : RVBlock m → K) (j : Fin m) :
      Holds pt (vrvEqF (Term.var (Sum.inl (Sum.inr (Sum.inr j))))
        (Term.var (Sum.inr (Sum.inr j)))) (Sum.elim (Sum.elim b u) v) ↔
      Holds pt (vrvEqF (Term.var (0 : Fin 2)) (Term.var 1)) ![u (Sum.inr j), v (Sum.inr j)] := by
    change (_ : LRVpt.Formula _).Realize (M := Pointed K pt) _ ↔
      (_ : LRVpt.Formula _).Realize (M := Pointed K pt) _
    simp only [vrvEqF, PtTerm.le, Formula.realize_inf, Formula.realize_rel₂, Term.realize_var,
      Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact and_congr_right fun _ =>
    ⟨fun h u v hu hv hU hV j => (hcompare u v j).mp (h u hu v hv hU hV j),
      fun h u hu v hv hU hV j => (hcompare u v j).mpr (h u v hu hv hU hV j)⟩

/-- Intersect a residue family with the base and the locus where its fibres have constant value. -/
private theorem exists_guarded_residue (B : LRVpt.Formula (Params p))
    (V : LRVpt.Formula (RVVars p m)) :
    ∃ V' : LRVpt.Formula (RVVars p m), V'.IsQF ∧
      ∀ (K : Type) [LRV.Structure K] (pt : K), ModelsTheory pt ACVFpt →
        VrvConstFibres pt B V' ∧
        ∀ b : Params p → K, Holds pt B b → Holds pt (residueFibreCert V) b →
          ∀ u : RVBlock m → K,
            Holds pt V' (Sum.elim b u) ↔ Holds pt V (Sum.elim b u) := by
  let raw := V ⊓ (B ⊓ residueFibreCert V).relabel Sum.inl
  obtain ⟨V', hQF, hqe⟩ := pointedQE raw
  refine ⟨V', hQF, fun K _ pt hK => ?_⟩
  have hs (b : Params p → K) (u : RVBlock m → K) :
      Holds pt V' (Sum.elim b u) ↔
        Holds pt V (Sum.elim b u) ∧ Holds pt B b ∧ Holds pt (residueFibreCert V) b := by
    rw [hqe K pt hK]
    dsimp only [raw]
    rw [holds_inf', holds_relabel', Sum.elim_comp_inl, holds_inf']
  refine ⟨?_, fun b hB hV u => (hs b u).trans ⟨And.left, fun h => ⟨h, hB, hV⟩⟩⟩
  intro b _
  constructor
  · intro u hu hv
    have h := (hs b (Sum.elim Fin.elim0 u)).mp hv
    exact ⟨h.2.1, (holds_residueFibreCert_iff pt V b).mp h.2.2 |>.1 _
      ⟨fun i => i.elim0, hu⟩ h.1⟩
  · intro u v hu hv hU hV j
    have h₁ := (hs b (Sum.elim Fin.elim0 u)).mp hU
    have h₂ := (hs b (Sum.elim Fin.elim0 v)).mp hV
    exact ((holds_residueFibreCert_iff pt V b).mp h₁.2.2).2 _ _
      ⟨fun i => i.elim0, hu⟩ ⟨fun i => i.elim0, hv⟩ h₁.1 h₂.1 j

/-- Extend a coefficient graph by the tuple of ones outside its locus of unique nonzero values. -/
private theorem exists_total_coefficient (c : LRVpt.Formula (Params p ⊕ (Fin r ⊕ Fin 0))) :
    ∃ c' : LRVpt.Formula (Params p ⊕ (Fin r ⊕ Fin 0)), c'.IsQF ∧
      ∀ (K : Type) [LRV.Structure K] (pt : K), ModelsTheory pt ACVFpt →
        ∀ b : Params p → K, DefinesNonzeroVF pt c' b ∧
          (DefinesNonzeroVF pt c b → ∀ z : Fin r ⊕ Fin 0 → K,
            Holds pt c' (Sum.elim b z) ↔ Holds pt c (Sum.elim b z)) := by
  let guard : LRVpt.Formula (Params p ⊕ (Fin r ⊕ Fin 0)) :=
    (definesNonzeroVFFormula c).relabel Sum.inl
  let one : LRVpt.Term (Params p ⊕ (Fin r ⊕ Fin 0)) :=
    Term.func (Sum.inl Fn.vfOne) Fin.elim0
  let fallback := Formula.iInf fun i : Fin r => (Term.var (Sum.inr (Sum.inl i))).equal one
  obtain ⟨c', hQF, hqe⟩ := pointedQE ((guard ⊓ c) ⊔ (∼guard ⊓ fallback))
  refine ⟨c', hQF, fun K _ pt hK b => ?_⟩
  have hA := model_acvf_of_model00 ((modelsTheory_ACVFpt_iff pt).mp hK).1
  have hs (z : Fin r ⊕ Fin 0 → K) :
      Holds pt c' (Sum.elim b z) ↔
        (DefinesNonzeroVF pt c b ∧ Holds pt c (Sum.elim b z)) ∨
        (¬ DefinesNonzeroVF pt c b ∧ ∀ i, z (Sum.inl i) = iVFOne) := by
    rw [hqe K pt hK]
    have h₁ : Holds pt guard (Sum.elim b z) ↔ DefinesNonzeroVF pt c b := by
      dsimp only [guard]
      rw [holds_relabel', Sum.elim_comp_inl, holds_definesNonzeroVFFormula]
    have h₂ : Holds pt fallback (Sum.elim b z) ↔ ∀ i, z (Sum.inl i) = iVFOne := by
      dsimp only [fallback]
      rw [holds_iInf']
      apply forall_congr'
      intro i
      change ((Term.var (Sum.inr (Sum.inl i))).equal one).Realize
        (M := Pointed K pt) (Sum.elim b z) ↔ _
      simp only [Formula.realize_equal, Term.realize_var, Sum.elim_inr, one]
      have hone : (Term.func (Sum.inl Fn.vfOne) Fin.elim0 : LRVpt.Term
          (Params p ⊕ (Fin r ⊕ Fin 0))).realize (M := Pointed K pt) (Sum.elim b z) =
          (iVFOne : K) := by
        change Structure.funMap (L := LRV) Fn.vfOne _ = Structure.funMap (L := LRV) Fn.vfOne _
        exact congrArg (Structure.funMap (L := LRV) (M := K) Fn.vfOne) (Subsingleton.elim _ _)
      rw [hone]
    exact Formula.realize_sup.trans (or_congr
      ((holds_inf' _ _ _ _).trans (and_congr_left' h₁))
      ((holds_inf' _ _ _ _).trans (and_congr (Formula.realize_not.trans (not_congr h₁)) h₂)))
  by_cases h : DefinesNonzeroVF pt c b
  · have he (z : Fin r ⊕ Fin 0 → K) :
        Holds pt c' (Sum.elim b z) ↔ Holds pt c (Sum.elim b z) := by
      simpa only [h, true_and, not_true_eq_false, false_and, or_false] using hs z
    obtain ⟨z, hz, hc, hu⟩ := h
    exact ⟨⟨z, hz, (he _).mpr hc, fun z' hz' hc' => hu z' hz' ((he _).mp hc')⟩, fun _ => he⟩
  · have he (z : Fin r ⊕ Fin 0 → K) :
        Holds pt c' (Sum.elim b z) ↔ ∀ i, z (Sum.inl i) = iVFOne := by
      simpa only [h, false_and, not_false_eq_true, true_and, false_or] using hs z
    refine ⟨⟨fun _ => iVFOne, fun _ => ⟨vf_one_mem hA, (vf_zero_ne_one hA).symm⟩,
      (he _).mpr (fun _ => rfl), fun z _ hz => funext ((he _).mp hz)⟩, fun hh => (h hh).elim⟩

end GuardedData

section GroundGammaPieces

open DiamondIntegral.Section3 DiamondIntegral.Section2.GammaStable
open SpecialTransformations.DefinableGeometry SpecialTransformations.Section3
open SpecialTransformations.Section4

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {hc : CanonicalStructure.IsCanonical (M := M)} {m n : ℕ}

private abbrev GammaTupleSpace (hc : CanonicalStructure.IsCanonical (M := M)) (n : ℕ) :=
  (volumeGammaSpace hc).power (Fin n)

private def gammaCodeCoords (a : Fin n → M) : Fin n × Fin 1 → M := a ∘ Prod.fst

private theorem gammaCodeCoords_dom (a : Fin n → M) :
    gammaCodeCoords a ∈ (GammaTupleSpace hc n).domain ↔ GammaSyntax.Proper a := Iff.rfl

private theorem gammaCodeCoords_decode (a : Fin n → M) (ha : GammaSyntax.Proper a) :
    (GammaTupleSpace hc n).decode ⟨gammaCodeCoords a, (gammaCodeCoords_dom a).mpr ha⟩ =
      GammaSyntax.decode a := by
  funext i
  apply Subtype.ext
  exact (decode_val ha i).symm

/-- The set of all RV representatives of a ground-definable value-group set is definable over
the real base. -/
private theorem gamma_codeSet_definable (S : PaperBase M)
    (X : GammaGroundDefSet hc S.toGammaGroundContext.base (GammaTupleSpace hc n)) :
    (S.base : Set M).Definable LRV (codeSet X.carrier) := by
  have hd := (gammaGroundDefinable_iff_real S).mp X.definable
  have h := hd.preimage_comp (Prod.fst : Fin n × Fin 1 → Fin n)
  convert h using 1
  ext a
  change (GammaSyntax.Proper a ∧ GammaSyntax.decode a ∈ X.carrier) ↔
    gammaCodeCoords a ∈ (GammaTupleSpace hc n).preimage X.carrier
  constructor
  · rintro ⟨ha, hx⟩
    exact ⟨(gammaCodeCoords_dom a).mpr ha, by rwa [gammaCodeCoords_decode a ha]⟩
  · rintro ⟨ha, hx⟩
    let hp := (gammaCodeCoords_dom a).mp ha
    exact ⟨hp, (gammaCodeCoords_decode a hp ▸ hx)⟩

private theorem gamma_graph_codeSet_definable (S : PaperBase M)
    (X : GammaGroundDefSet hc S.toGammaGroundContext.base (GammaTupleSpace hc m))
    (f : GammaGroundMap X (GammaGroundDefSet.univ hc S.toGammaGroundContext.base
      (GammaTupleSpace hc n))) (g : (Fin m → Γ M) → Fin n → Γ M)
    (hg : ∀ x : X, g x.val = (f x).val) :
    (S.base : Set M).Definable LRV (codeSet {z : Fin (m + n) → Γ M |
      z ∘ Fin.castAdd n ∈ X.carrier ∧ g (z ∘ Fin.castAdd n) = z ∘ Fin.natAdd m}) := by
  have hd := (gammaGroundDefinable_iff_real S).mp f.graph_definable
  let idx : (Fin m × Fin 1) ⊕ (Fin n × Fin 1) → Fin (m + n) :=
    Sum.elim (Fin.castAdd n ∘ Prod.fst) (Fin.natAdd m ∘ Prod.fst)
  have h := hd.preimage_comp idx
  convert h using 1
  ext z
  let a := z ∘ Fin.castAdd n
  let b := z ∘ Fin.natAdd m
  have hsort : GammaSyntax.Proper z ↔ GammaSyntax.Proper a ∧ GammaSyntax.Proper b := by
    exact ⟨fun hz => ⟨fun i => hz _, fun i => hz _⟩,
      fun ⟨ha, hb⟩ => Fin.addCases ha hb⟩
  have hleft : GammaSyntax.decode z ∘ Fin.castAdd n = GammaSyntax.decode a := rfl
  have hright : GammaSyntax.decode z ∘ Fin.natAdd m = GammaSyntax.decode b := rfl
  let Q := (GammaTupleSpace hc m).prod (GammaTupleSpace hc n)
  have hdom : z ∘ idx ∈ Q.domain ↔ GammaSyntax.Proper a ∧ GammaSyntax.Proper b := Iff.rfl
  have hdecode (hz : z ∘ idx ∈ Q.domain) :
      Q.decode ⟨z ∘ idx, hz⟩ = (GammaSyntax.decode a, GammaSyntax.decode b) :=
    Prod.ext (gammaCodeCoords_decode a ((hdom.mp hz).1))
      (gammaCodeCoords_decode b ((hdom.mp hz).2))
  change (GammaSyntax.Proper z ∧ (GammaSyntax.decode z ∘ Fin.castAdd n ∈ X.carrier ∧
    g (GammaSyntax.decode z ∘ Fin.castAdd n) = GammaSyntax.decode z ∘ Fin.natAdd m)) ↔
    ∃ hz : z ∘ idx ∈ Q.domain, Q.decode ⟨z ∘ idx, hz⟩ ∈ f.graphSet.carrier
  rw [hleft, hright]
  constructor
  · rintro ⟨hz, hX, hval⟩
    let hs := hdom.mpr (hsort.mp hz)
    refine ⟨hs, ?_⟩
    rw [hdecode hs]
    exact ⟨⟨_, hX⟩, rfl, (hg ⟨_, hX⟩).symm.trans hval⟩
  · rintro ⟨hs, h⟩
    rw [hdecode hs] at h
    obtain ⟨x, hx, hy⟩ := h
    change x.val = GammaSyntax.decode a at hx
    refine ⟨hsort.mpr (hdom.mp hs), hx ▸ x.property, ?_⟩
    rw [← hx, hg x]
    exact hy

/-- A finite tuple of values from the real base has a tuple of nonzero VF representatives in
the same base. -/
private theorem exists_vf_value_representatives (S : PaperBase M)
    (e : Fin n → Γ M) (he : ∀ i, e i ∈ valueGroup (S.base : Set M)) :
    ∃ c : Fin n → M, (∀ i, c i ∈ S.base ∧ iVF (c i) ∧ c i ≠ iVFZero) ∧
      ∃ t : Fin n → DiamondIntegral.Section2.RV M,
        (∀ i, iRv (c i) = (t i).val.val) ∧
          ∀ i, DiamondIntegral.Section2.rvFiniteValue (t i) = e i := by
  choose t ht hv using he
  have hl (i : Fin n) : ∃ x ∈ S.base, iVF x ∧ iRv x = (t i).val.val :=
    S.isBase.vfGenerated _ (ht i) (t i).val.property
  choose c hc' hVF hRV using hl
  refine ⟨c, fun i => ⟨hc' i, hVF i, ?_⟩, t, hRV, hv⟩
  intro h
  apply (t i).property
  apply Subtype.ext
  change (t i).val.val = iRVZero
  rw [← hRV i]
  exact (CanonicalRV.encodedRv_zero_iff (⟨c i, hVF i⟩ : VFType (M := M))).mpr
    (Subtype.ext h)

/-- Apply value-group refinement to a ground-definable map on a monomial product's value factor.
The resulting parameters and affine constants belong to the ordinary value group of the base. -/
private theorem gammaGround_map_partition_normal_forms (S : PaperBase M)
    (X : GammaGroundDefSet hc S.toGammaGroundContext.base (GammaTupleSpace hc m))
    (f : GammaGroundMap X (GammaGroundDefSet.univ hc S.toGammaGroundContext.base
      (GammaTupleSpace hc n))) :
    ∃ (r : ℕ) (d : Fin r → ℕ) (c : ∀ i, Fin (d i) → Γ M)
      (nf : ∀ i, GammaNormalForm (m + d i))
      (a : Fin r → Fin n → Fin m → ℤ) (q : Fin r → Fin n → ℕ)
      (v : Fin r → Fin n → Γ M),
      (∀ i j, c i j ∈ valueGroup (S.base : Set M)) ∧
      (∀ i j, v i j ∈ valueGroup (S.base : Set M)) ∧ (∀ i j, 0 < q i j) ∧
      (∀ x, x ∈ X.carrier ↔ ∃! i, Fin.append x (c i) ∈ (nf i).evalGamma) ∧
      (∀ i x, Fin.append x (c i) ∈ (nf i).evalGamma → x ∈ X.carrier) ∧
      ∀ (i : Fin r) (x : X), Fin.append x.val (c i) ∈ (nf i).evalGamma →
        let y : Fin n → Γ M := (f x).val
        let z : Fin m → Γ M := x.val
        ∀ j, y j ^ q i j = v i j * ∏ k, z k ^ a i j k := by
  classical
  let g (x : Fin m → Γ M) : Fin n → Γ M :=
    if h : x ∈ X.carrier then (f ⟨x, h⟩).val else fun _ => 1
  have hg (x : X) : g x.val = (f x).val := dite_eq_left x.property
  have hX := halfspaceBoolean_of_definable hc S S.base X.carrier (gamma_codeSet_definable S X)
  obtain ⟨r, d, c, nf, a, q, v, hc', hv, hq, hpart, hsub, he⟩ :=
    gamma_affine_partition_normal_forms hc S S.base X.carrier g hX
      (gamma_graph_codeSet_definable S X f g hg)
  exact ⟨r, d, c, nf, a, q, v, hc', hv, hq, hpart, hsub, fun i x hx j =>
    (congrArg (fun z : Fin n → Γ M => z j ^ q i j) (hg x)).symm.trans (he i x.val hx j)⟩

/-- Refine the value factor into homogeneous normal-form fibres, with VF representatives
for the parameters of the normal form and the offsets in the affine equations. -/
private theorem gammaGround_map_partition_vf_parameters (S : PaperBase M)
    (X : GammaGroundDefSet hc S.toGammaGroundContext.base (GammaTupleSpace hc m))
    (f : GammaGroundMap X (GammaGroundDefSet.univ hc S.toGammaGroundContext.base
      (GammaTupleSpace hc n))) :
    ∃ (r : ℕ) (d : Fin r → ℕ) (nf : ∀ i, GammaNormalForm (m + d i))
      (c : ∀ i, Fin (d i + n) → M) (t : ∀ i, Fin (d i + n) → DiamondIntegral.Section2.RV M)
      (a : Fin r → Fin n → Fin m → ℤ) (q : Fin r → Fin n → ℕ),
      (∀ i j, c i j ∈ S.base ∧ iVF (c i j) ∧ c i j ≠ iVFZero) ∧
      (∀ i j, iRv (c i j) = (t i j).val.val) ∧ (∀ i j, 0 < q i j) ∧
      let e (i : Fin r) (j : Fin (d i + n)) := DiamondIntegral.Section2.rvFiniteValue (t i j)
      (∀ x, x ∈ X.carrier ↔
        ∃! i, Fin.append x (e i ∘ Fin.castAdd n) ∈ (nf i).evalGamma) ∧
      (∀ i x, Fin.append x (e i ∘ Fin.castAdd n) ∈ (nf i).evalGamma → x ∈ X.carrier) ∧
      ∀ (i : Fin r) (x : X), Fin.append x.val (e i ∘ Fin.castAdd n) ∈ (nf i).evalGamma →
        let y : Fin n → Γ M := (f x).val
        let z : Fin m → Γ M := x.val
        ∀ j, y j ^ q i j = e i (Fin.natAdd (d i) j) * ∏ k, z k ^ a i j k := by
  classical
  obtain ⟨r, d, δ, nf, a, q, v, hδ, hv, hq, hpart, hsub, hform⟩ :=
    gammaGround_map_partition_normal_forms S X f
  have hbase (i : Fin r) (j : Fin (d i + n)) :
      Fin.append (δ i) (v i) j ∈ valueGroup (S.base : Set M) := by
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · rw [Fin.append_left]
      exact hδ i k
    · rw [Fin.append_right]
      exact hv i k
  choose c hc' t ht hval using fun i => exists_vf_value_representatives S _ (hbase i)
  have hleft (i : Fin r) :
      (fun j => DiamondIntegral.Section2.rvFiniteValue (t i (Fin.castAdd n j))) = δ i := by
    funext j
    rw [hval, Fin.append_left]
  have hright (i : Fin r) (j : Fin n) :
      DiamondIntegral.Section2.rvFiniteValue (t i (Fin.natAdd (d i) j)) = v i j := by
    rw [hval, Fin.append_right]
  refine ⟨r, d, nf, c, t, a, q, hc', ht, hq, ?_, ?_, ?_⟩
  · intro x
    exact (hpart x).trans (existsUnique_congr fun i => by rw [← hleft i]; rfl)
  · intro i x
    change Fin.append x (fun j => DiamondIntegral.Section2.rvFiniteValue (t i (Fin.castAdd n j)))
      ∈ (nf i).evalGamma → _
    rw [hleft]
    exact hsub i x
  · intro i x hx
    dsimp only
    intro j
    change Fin.append x.val (fun j => DiamondIntegral.Section2.rvFiniteValue (t i (Fin.castAdd n j)))
      ∈ (nf i).evalGamma at hx
    rw [hleft] at hx
    rw [hright]
    exact hform i x hx j

end GroundGammaPieces

section LabelProducts

open DiamondIntegral.Section3
open SpecialTransformations.DefinableGeometry SpecialTransformations.Section3
open SpecialTransformations.Section4

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {hc : CanonicalStructure.IsCanonical (M := M)} {n : ℕ}

private theorem ground_bijection_preimage
    {P Q : Space LRV M} {S : PaperBase M}
    {X : GammaGroundDefSet hc S.toGammaGroundContext.base P}
    {Y Z : GammaGroundDefSet hc S.toGammaGroundContext.base Q}
    (e : GammaGroundBijection X Y) (hZ : Z.carrier ⊆ Y.carrier) :
    ∃ f : GammaGroundBijection (e.map.preimage Z) Z,
      ∀ x : X, (hx : (e.map x).val ∈ Z.carrier) →
        (f.map ⟨x.val, ⟨x, rfl, hx⟩⟩).val = (e.map x).val := by
  let A := e.map.preimage Z
  let sub := e.map.preimage_subset Z
  have hmem (x : A) : (e.map ⟨x.val, sub x.property⟩).val ∈ Z.carrier := by
    obtain ⟨y, hy, h⟩ := x.property
    have he : (⟨x.val, sub x.property⟩ : X) = y := Subtype.ext hy.symm
    exact he.symm ▸ h
  let f := (e.map.restrict sub).corestrict hmem
  refine ⟨⟨f, ?_⟩, fun _ _ => rfl⟩
  constructor
  · intro x y h
    apply Subtype.ext
    have hh := congrArg (fun u : Z => u.val) h
    exact congrArg (fun u : X => u.val) (e.bijective.1
      (Subtype.ext hh : e.map ⟨x.val, sub x.property⟩ = e.map ⟨y.val, sub y.property⟩))
  · intro z
    obtain ⟨x, hx⟩ := e.bijective.2 ⟨z.val, hZ z.property⟩
    have hv := congrArg Subtype.val hx
    exact ⟨⟨x.val, x, rfl, hv.symm ▸ z.property⟩, Subtype.ext hv⟩

/-- A definable monomial product chart on a subset of the original RV labels. The chart also
recovers the value of every coordinate of the nonzero code of those labels. -/
private structure LabelProduct (hc : CanonicalStructure.IsCanonical (M := M))
    (S : PaperBase M) (n : ℕ) where
  source : GammaGroundDefSet hc S.toGammaGroundContext.base (rawRVSpace (M := M) n)
  m : ℕ
  ℓ : ℕ
  residue : GammaGroundDefSet hc S.toGammaGroundContext.base (rawRVUnitSpace (M := M) m)
  free : GammaGroundDefSet hc S.toGammaGroundContext.base (GammaTupleSpace hc ℓ)
  bijection : GammaGroundBijection source (residue.prod (gammaGroundRVUnitGammaPreimage free))
  residueValues : ∃ β, rvUnitTupleValues '' residue.carrier = {β}
  valueMap : GammaGroundMap free
    (GammaGroundDefSet.univ hc S.toGammaGroundContext.base (GammaTupleSpace hc (n * 2)))
  values_eq (x : source) :
    rvUnitTupleValues (rvNonzeroTupleCode x.val) =
      (valueMap ⟨rvUnitTupleValues (bijection.map x).val.2, (bijection.map x).property.2⟩).val

/-- Apply Paper I, Lemma 2.15 to the nonzero codes of RV labels and pull its product charts
back to the original label set. -/
private theorem exists_label_products (S : PaperBase M)
    (X : GammaGroundDefSet hc S.toGammaGroundContext.base (rawRVSpace (M := M) n)) :
    ∃ (r : ℕ) (P : Fin r → LabelProduct hc S n),
      (∀ i, (P i).source.carrier ⊆ X.carrier) ∧
      ∀ x, x ∈ X.carrier ↔ ∃! i, x ∈ (P i).source.carrier := by
  classical
  let E := gammaGroundRVNonzeroTupleCodeBijection S.model00 X
  let Y := (gammaGroundRVNonzeroTupleCodeMap X).image
  let valMap := GammaGroundMap.ofGlobal Y
    (GammaGroundDefSet.univ hc S.toGammaGroundContext.base (GammaTupleSpace hc (n * 2)))
    (rvUnitGammaMap hc (S.base : Set M) (n * 2)) (fun _ => Set.mem_univ _)
  obtain ⟨K, W, hWdisj, hWcover, hW⟩ := SpecializingHK.PaperI.lemma_2_15 hc S Y valMap
  choose N C hCdisj hCcover _ hg using hW
  choose g hg' using hg
  let J := Σ j : Fin K, Fin (N j)
  have hsub (i : J) : (C i.1 i.2).source.carrier ⊆ Y.carrier := by
    intro y hy
    rw [← hWcover]
    exact Set.mem_iUnion.mpr ⟨i.1, by rw [← hCcover i.1]; exact Set.mem_iUnion.mpr ⟨i.2, hy⟩⟩
  choose F hF using fun i : J => ground_bijection_preimage E (hsub i)
  let chart (i : J) : LabelProduct hc S n := by
    let D := C i.1 i.2
    let e' : GammaGroundBijection (E.map.preimage D.source)
        (D.residue.prod (gammaGroundRVUnitGammaPreimage D.gamma)) :=
      ⟨D.bijection.map.comp (F i).map, D.bijection.bijective.comp (F i).bijective⟩
    refine ⟨E.map.preimage D.source, D.split.zeroArity, D.split.freeArity, D.residue, D.gamma,
      e', ⟨D.beta, D.residue_values⟩, g i.1 i.2, ?_⟩
    intro x
    obtain ⟨a, ha, hmem⟩ := x.property
    have he := hF i a hmem
    have hx : (⟨a.val, ⟨a, rfl, hmem⟩⟩ : E.map.preimage D.source) = x := Subtype.ext ha
    rw [hx] at he
    have hw := congrArg Subtype.val (hg' i.1 i.2 ((F i).map x))
    change rvUnitTupleValues ((F i).map x).val =
      (g i.1 i.2 ⟨rvUnitTupleValues (e'.map x).val.2, (e'.map x).property.2⟩).val at hw
    rw [he] at hw
    change rvUnitTupleValues (rvNonzeroTupleCode a.val) = _ at hw
    exact (congrArg (fun v => rvUnitTupleValues (rvNonzeroTupleCode v)) ha).symm.trans hw
  have hchart (i : J) : (chart i).source = E.map.preimage (C i.1 i.2).source := rfl
  let e := (Fintype.equivFin J).symm
  refine ⟨_, chart ∘ e, ?_, fun x => ?_⟩
  · intro i
    change (chart (e i)).source.carrier ⊆ X.carrier
    rw [hchart]
    exact E.map.preimage_subset _
  constructor
  · intro hx
    let a : X := ⟨x, hx⟩
    let y := (E.map a).val
    have hy : y ∈ Y.carrier := (E.map a).property
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hWcover.symm ▸ hy)
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp ((hCcover j).symm ▸ hj)
    let i : J := ⟨j, k⟩
    refine ⟨e.symm i, ?_, ?_⟩
    · change x ∈ (chart (e (e.symm i))).source.carrier
      rw [e.apply_symm_apply, hchart]
      exact ⟨a, rfl, hk⟩
    · intro b hb
      change x ∈ (chart (e b)).source.carrier at hb
      rw [hchart] at hb
      obtain ⟨a', ha', hb⟩ := hb
      have hEq : a' = a := Subtype.ext ha'
      subst a'
      have hb' : y ∈ (W (e b).1).carrier :=
        hCcover (e b).1 ▸ Set.mem_iUnion.mpr ⟨(e b).2, hb⟩
      have hj' : (e b).1 = j := by
        by_contra hne
        exact Set.disjoint_left.mp (hWdisj _ _ hne) hb' hj
      have heq : e b = i := by
        revert hb hj'
        rcases e b with ⟨j', k'⟩
        intro hb hj'
        change j' = j at hj'
        subst j'
        have hk' : k' = k := by
          by_contra hne
          exact Set.disjoint_left.mp (hCdisj j _ _ hne) hb hk
        exact congrArg (Sigma.mk j) hk'
      exact e.injective (heq.trans (e.apply_symm_apply i).symm)
  · rintro ⟨i, hi, _⟩
    change x ∈ (chart (e i)).source.carrier at hi
    rw [hchart] at hi
    exact E.map.preimage_subset _ hi

end LabelProducts

section AmbientRVCertificates

variable {K : Type} [LRV.Structure K] {α : Type} {m n r : ℕ}

private abbrev SortedRV (K : Type) [LRV.Structure K] (n : ℕ) :=
  {u : RVBlock n → K // IsSorted u}

/-- A partition of the sorted RV points realizes the partition certificate. -/
private theorem holds_rvPartitionCert_of_partition (pt : K) (a : α → K)
    (X : LRVpt.Formula (α ⊕ RVBlock n)) (Y : Fin r → LRVpt.Formula (α ⊕ RVBlock n))
    (h : ∀ u : SortedRV K n, Holds pt X (Sum.elim a u.val) ↔
      ∃! i, Holds pt (Y i) (Sum.elim a u.val))
    (hsub : ∀ u : SortedRV K n, ∀ i, Holds pt (Y i) (Sum.elim a u.val) →
      Holds pt X (Sum.elim a u.val)) :
    Holds pt (rvPartitionCert X Y) a := by
  have hiff (φ ψ : LRVpt.Formula (α ⊕ RVBlock n)) (z : α ⊕ RVBlock n → K) :
      Holds pt (φ.iff ψ) z ↔ (Holds pt φ z ↔ Holds pt ψ z) := Formula.realize_iff
  have hsup (z : α ⊕ RVBlock n → K) :
      Holds pt (Formula.iSup Y) z ↔ ∃ i, Holds pt (Y i) z := Formula.realize_iSup
  have hnot (φ : LRVpt.Formula (α ⊕ RVBlock n)) (z : α ⊕ RVBlock n → K) :
      Holds pt (∼φ) z ↔ ¬ Holds pt φ z := Formula.realize_not
  simp only [rvPartitionCert, holds_inf', holds_allT, hiff, hsup, holds_iInf', holds_imp', hnot]
  have hDisj (u : SortedRV K n) (i j : Fin r) (hi : Holds pt (Y i) (Sum.elim a u.val))
      (hj : Holds pt (Y j) (Sum.elim a u.val)) : i = j := by
    exact ((h u).mp (hsub u i hi)).unique hi hj
  refine ⟨fun u hu => ⟨fun hx => ((h ⟨u, hu⟩).mp hx).exists, ?_⟩,
    fun u hu ij hi hj => ij.property (hDisj ⟨u, hu⟩ _ _ hi hj)⟩
  rintro ⟨i, hi⟩
  exact hsub ⟨u, hu⟩ i hi

/-- An exact graph of an equivalence of sorted RV points realizes the bijection certificate. -/
private theorem holds_rvBijectionCert_of_equiv (pt : K) (a : α → K)
    (X : LRVpt.Formula (α ⊕ RVBlock n)) (Y : LRVpt.Formula (α ⊕ RVBlock m))
    (F : LRVpt.Formula ((α ⊕ RVBlock n) ⊕ RVBlock m))
    (e : {x : SortedRV K n // Holds pt X (Sum.elim a x.val)} ≃
      {y : SortedRV K m // Holds pt Y (Sum.elim a y.val)})
    (hF : ∀ (x : SortedRV K n) (y : SortedRV K m),
      Holds pt F (Sum.elim (Sum.elim a x.val) y.val) ↔
        ∃ hx : Holds pt X (Sum.elim a x.val), (e ⟨x, hx⟩).val = y) :
    Holds pt (rvBijectionCert X Y F) a := by
  have hswap (x : RVBlock n → K) (y : RVBlock m → K) :
      Sum.elim (Sum.elim a y) x ∘ swapRVBlocks = Sum.elim (Sum.elim a x) y := by
    funext i
    rcases i with (i | i) | i <;> rfl
  simp only [rvBijectionCert, holds_inf', holds_allT, holds_exUniqueT, holds_imp', holds_relabel',
    hswap, Sum.elim_comp_inl, Sum.elim_comp_map, Function.comp_id]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x hx y hy h
    obtain ⟨hX, he⟩ := (hF ⟨x, hx⟩ ⟨y, hy⟩).mp h
    have hY := (e ⟨⟨x, hx⟩, hX⟩).property
    change Holds pt Y (Sum.elim a (e ⟨⟨x, hx⟩, hX⟩).val.val) at hY
    rw [he] at hY
    exact ⟨hX, hY⟩
  · intro x hx hX
    let u := e ⟨⟨x, hx⟩, hX⟩
    refine ⟨u.val, (hF ⟨x, hx⟩ u.val).mpr ⟨hX, rfl⟩, fun y hy => ?_⟩
    exact ((hF ⟨x, hx⟩ y).mp hy).choose_spec.symm
  · intro y hy hY
    let v : {y : SortedRV K m // Holds pt Y (Sum.elim a y.val)} := ⟨⟨y, hy⟩, hY⟩
    let u := e.symm v
    have hu : e u = v := e.apply_symm_apply v
    refine ⟨u.val, (hF _ _).mpr ⟨u.property, congrArg Subtype.val hu⟩, fun x hx => ?_⟩
    obtain ⟨hX, h⟩ := (hF x v.val).mp hx
    have he : e ⟨x, hX⟩ = e u := (Subtype.ext h).trans hu.symm
    exact congrArg Subtype.val (e.injective he)

end AmbientRVCertificates

section AmbientNormalForm

open DiamondIntegral.Section3
open SpecialTransformations.Section3

open Lean Elab Command in
local elab "open_claim_ambient_term_lemmas" : command => do
  let ns := mkPrivateNameCore `SpecializingHK.PaperI.Section4.ResolutionExists
    `SpecializingHK.PaperI.Section4
  let names := [(`ambientTerm, `termValue), (`ambientPow, `term_rv_pow),
    (`ambientProd, `term_rv_prod), (`ambientLE, `holds_le)]
  modifyScope fun scope =>
    {scope with openDecls := (names.map (fun (a, n) => .explicit a (ns ++ n))) ++ scope.openDecls}

open_claim_ambient_term_lemmas

variable {α : Type} {n : ℕ}

private theorem ambientTerm_orderProduct (R : HenRealization) (a : α → R.M)
    (e : Fin n → ℕ) (t : Fin n → LRVpt.Term α) (u : Fin n → (CanonicalRV.RVSort R.M)ˣ)
    (ht : ∀ i, ambientTerm R a (t i) = (u i).val.val) :
    ambientTerm R a (orderProduct e t) =
      ((∏ i, u i ^ e i : (CanonicalRV.RVSort R.M)ˣ) : CanonicalRV.RVSort R.M).val := by
  rw [orderProduct, Units.coe_prod]
  exact ambientProd a _ (fun i => (u i).val ^ e i) fun i =>
    ambientPow a _ (u i).val (ht i) (e i)

private theorem ambient_orderProduct_compare (R : HenRealization) (a : α → R.M)
    (e : Fin n → ℤ) (t : Fin n → LRVpt.Term α) (u : Fin n → (CanonicalRV.RVSort R.M)ˣ)
    (ht : ∀ i, ambientTerm R a (t i) = (u i).val.val) :
    let s := orderProduct (fun i => (e i).toNat) t
    let r := orderProduct (fun i => (-e i).toNat) t
    (Holds R.ϖ (vrvEqF s r) a ↔ (∏ i, rvUnitValueHom (u i) ^ e i) = 1) ∧
    (Holds R.ϖ (∼(PtTerm.le s r)) a ↔ 1 < ∏ i, rvUnitValueHom (u i) ^ e i) := by
  let v : (CanonicalRV.RVSort R.M)ˣ := ∏ i, u i ^ (e i).toNat
  let w : (CanonicalRV.RVSort R.M)ˣ := ∏ i, u i ^ (-e i).toNat
  have hv := ambientTerm_orderProduct R a (fun i => (e i).toNat) t u ht
  have hw := ambientTerm_orderProduct R a (fun i => (-e i).toNat) t u ht
  have hd : (∏ i, rvUnitValueHom (u i) ^ e i) = rvUnitValueHom v / rvUnitValueHom w := by
    simp only [v, w, map_prod, map_pow, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [← zpow_natCast, ← zpow_natCast, div_eq_mul_inv, ← zpow_sub]
    congr 1
    omega
  have h₁ := ambientLE a _ _ v.val w.val hv hw
  have h₂ := ambientLE a _ _ w.val v.val hw hv
  change (Holds R.ϖ (PtTerm.le _ _) a ↔ rvUnitValueHom v ≤ rvUnitValueHom w) at h₁
  change (Holds R.ϖ (PtTerm.le _ _) a ↔ rvUnitValueHom w ≤ rvUnitValueHom v) at h₂
  dsimp only
  exact ⟨by rw [vrvEqF, holds_inf', h₁, h₂, hd, div_eq_one, le_antisymm_iff],
    by
      let φ := PtTerm.le (orderProduct (fun i => (e i).toNat) t)
        (orderProduct (fun i => (-e i).toNat) t)
      have hn : Holds R.ϖ (∼φ) a ↔ ¬ Holds R.ϖ φ a := Formula.realize_not
      exact hn.trans ((not_congr h₁).trans (by rw [not_le, hd, one_lt_div']))⟩

/-- In the ambient model, the formula for a homogeneous normal form tests the
actual value-group normal form on the values of the given nonzero RV terms. -/
private theorem holds_gammaNormalFormFormula_ambient (R : HenRealization) (a : α → R.M)
    (Δ : GammaNormalForm n) (t : Fin n → LRVpt.Term α) (u : Fin n → (CanonicalRV.RVSort R.M)ˣ)
    (ht : ∀ i, ambientTerm R a (t i) = (u i).val.val) :
    Holds R.ϖ (gammaNormalFormFormula Δ t) a ↔ rvUnitTupleValues u ∈ Δ.evalGamma := by
  have hAtom (A : GammaHomogeneousAtom n) : Holds R.ϖ (orderAtom t A) a ↔
      A.Holds (rvUnitTupleValues u) := by
    cases A with
    | eqOne e => exact (ambient_orderProduct_compare R a e t u ht).1
    | oneLt e => exact (ambient_orderProduct_compare R a e t u ht).2
  have hSystem (S : GammaHomogeneousSystem n) :
      Holds R.ϖ ((S.map (orderAtom t)).foldr (· ⊓ ·) ⊤) a ↔
        GammaHomogeneousSystem.Holds (rvUnitTupleValues u) S := by
    induction S with
    | nil => simp [Holds, GammaHomogeneousSystem.Holds]
    | cons e S ih =>
      simp only [List.map_cons, List.foldr_cons, holds_inf', hAtom, ih,
        GammaHomogeneousSystem.Holds, List.forall_mem_cons]
  have hsup (φ ψ : LRVpt.Formula α) :
      Holds R.ϖ (φ ⊔ ψ) a ↔ Holds R.ϖ φ a ∨ Holds R.ϖ ψ a := Formula.realize_sup
  induction Δ with
  | nil => simp [gammaNormalFormFormula, Holds, GammaNormalForm.evalGamma]
  | cons S Δ ih =>
    simp only [gammaNormalFormFormula, GammaNormalForm.evalGamma, Set.mem_ofPred_eq,
      List.map_cons, List.foldr_cons, hsup, hSystem, List.exists_mem_cons_iff] at ih ⊢
    exact or_congr Iff.rfl ih

private theorem holds_vrvEqF_units (R : HenRealization) (u v : (CanonicalRV.RVSort R.M)ˣ) :
    Holds R.ϖ (vrvEqF (Term.var (0 : Fin 2)) (Term.var 1)) ![u.val.val, v.val.val] ↔
      rvUnitValueHom u = rvUnitValueHom v := by
  let a : Fin 2 → R.M := ![u.val.val, v.val.val]
  have h₁ := ambientLE (R := R) a (Term.var 0) (Term.var 1) u.val v.val rfl rfl
  have h₂ := ambientLE (R := R) a (Term.var 1) (Term.var 0) v.val u.val rfl rfl
  change Holds R.ϖ (PtTerm.le (Term.var 0) (Term.var 1)) a ↔
    rvUnitValueHom u ≤ rvUnitValueHom v at h₁
  change Holds R.ϖ (PtTerm.le (Term.var 1) (Term.var 0)) a ↔
    rvUnitValueHom v ≤ rvUnitValueHom u at h₂
  rw [vrvEqF, holds_inf', h₁, h₂, le_antisymm_iff]

end AmbientNormalForm

section ResidueCoding

open DiamondIntegral.Section3
open SpecialTransformations.DefinableGeometry SpecialTransformations.Section3
open SpecialTransformations.Section4

variable {p m : ℕ}

private def rvPoint (R : HenRealization) (u : SortedRV R.M m) :
    Fin m → CanonicalRV.RVSort R.M := fun i => ⟨u.val (Sum.inr i), u.property.2 i⟩

private def rvPointUnits (R : HenRealization) (u : SortedRV R.M m)
    (h : ∀ i, u.val (Sum.inr i) ≠ iRVZero) : Fin m → (CanonicalRV.RVSort R.M)ˣ :=
  fun i => Units.mk0 (rvPoint R u i) (fun he => h i
    ((congrArg Subtype.val he).trans RVOperations.zero_val))

/-- The residue factor of a product chart has a uniformly valid quantifier-free formula
with the prescribed fibre at the generated parameters. -/
private theorem exists_residue_formula (R : HenRealization) (B : LRVpt.Formula (Params p))
    (b : Params p → R.M) (hb : Holds R.ϖ B b)
    (hbase : (R.S.base : Set R.M) = definableClosure (insert R.ϖ (Set.range b)))
    (V : GammaGroundDefSet R.hc R.S.toGammaGroundContext.base (rawRVUnitSpace (M := R.M) m))
    (hV : ∃ β, rvUnitTupleValues '' V.carrier = {β}) :
    ∃ φ : LRVpt.Formula (RVVars p m), φ.IsQF ∧
      (∀ (K : Type) [LRV.Structure K] (pt : K), ModelsTheory pt ACVFpt →
        VrvConstFibres pt B φ) ∧
      ∀ u : SortedRV R.M m, Holds R.ϖ φ (Sum.elim b u.val) ↔
        ∃ h : ∀ i, u.val (Sum.inr i) ≠ iRVZero, rvPointUnits R u h ∈ V.carrier := by
  obtain ⟨ρ, _, hρ⟩ :=
    exists_qfFormula_at_generated_parameters R b hbase (rawRVUnitSpace m) V
  let raw : LRVpt.Formula (RVVars p m) :=
    (Formula.iInf fun j : Fin m => nonzero (Sum.inr (Sum.inr j))) ⊓
      ρ.relabel (Sum.map id Sum.inr)
  have hraw (u : SortedRV R.M m) : Holds R.ϖ raw (Sum.elim b u.val) ↔
      ∃ h : ∀ i, u.val (Sum.inr i) ≠ iRVZero, rvPointUnits R u h ∈ V.carrier := by
    have hr (h : ∀ i, u.val (Sum.inr i) ≠ iRVZero) :
        Holds R.ϖ ρ (Sum.elim b (u.val ∘ Sum.inr)) ↔ rvPointUnits R u h ∈ V.carrier := by
      let v := rvPointUnits R u h
      have hm := hρ ⟨rvUnitValues v, Set.mem_range_self v⟩
      rw [decode_rvUnitValues] at hm
      exact hm.symm
    change Holds R.ϖ (_ ⊓ _) (Sum.elim b u.val) ↔ _
    rw [holds_inf', holds_iInf', holds_relabel', Sum.elim_comp_map, Function.comp_id]
    simp only [holds_nonzero', Sum.elim_inr]
    exact ⟨fun ⟨h, hv⟩ => ⟨h, (hr h).mp hv⟩, fun ⟨h, hv⟩ => ⟨h, (hr h).mpr hv⟩⟩
  have hcert : Holds R.ϖ (residueFibreCert raw) b := by
    obtain ⟨β, hβ⟩ := hV
    have hval (v : Fin m → (CanonicalRV.RVSort R.M)ˣ) (hv : v ∈ V.carrier) :
        rvUnitTupleValues v = β := by
      have hm : rvUnitTupleValues v ∈ rvUnitTupleValues '' V.carrier := ⟨v, hv, rfl⟩
      rwa [hβ, Set.mem_singleton_iff] at hm
    apply (holds_residueFibreCert_iff R.ϖ raw b).mpr
    refine ⟨fun u hu h => ((hraw ⟨u, hu⟩).mp h).choose, fun u v hu hv hU hV' j => ?_⟩
    obtain ⟨h₁, hu'⟩ := (hraw ⟨u, hu⟩).mp hU
    obtain ⟨h₂, hv'⟩ := (hraw ⟨v, hv⟩).mp hV'
    exact (holds_vrvEqF_units R (rvPointUnits R ⟨u, hu⟩ h₁ j)
      (rvPointUnits R ⟨v, hv⟩ h₂ j)).mpr
      (congrFun ((hval _ hu').trans (hval _ hv').symm) j)
  obtain ⟨φ, hqf, hφ⟩ := exists_guarded_residue B raw
  have h := hφ R.M R.ϖ R.models_ACVFpt
  exact ⟨φ, hqf, fun K _ pt hK => (hφ K pt hK).1,
    fun u => (h.2 b hb hcert u.val).trans (hraw u)⟩

end ResidueCoding

section CoefficientCoding

open DiamondIntegral.Section3
open SpecialTransformations.DefinableGeometry

variable {p r : ℕ}

/-- A tuple of nonzero VF elements in the generated base has a quantifier-free graph at the
given parameter tuple. Its graph extends to a total nonzero VF tuple in every model. -/
private theorem exists_coefficient_formula (R : HenRealization)
    (b : Params p → R.M)
    (hbase : (R.S.base : Set R.M) = SpecialTransformations.Section3.definableClosure
      (insert R.ϖ (Set.range b)))
    (c : Fin r → R.M)
    (hc : ∀ i, c i ∈ R.S.base ∧ iVF (c i) ∧ c i ≠ iVFZero) :
    ∃ φ : LRVpt.Formula (Params p ⊕ (Fin r ⊕ Fin 0)), φ.IsQF ∧
      (∀ (K : Type) [LRV.Structure K] (pt : K), ModelsTheory pt ACVFpt →
        ∀ a : Params p → K, DefinesNonzeroVF pt φ a) ∧
      ∀ z : Fin r ⊕ Fin 0 → R.M, Holds R.ϖ φ (Sum.elim b z) ↔ z ∘ Sum.inl = c := by
  let Q := rawTupleSpace LRV R.M (Fin r)
  have hdef : (R.S.base : Set R.M).Definable LRV ({c} : Set (Fin r → R.M)) := by
    rw [Set.definable_iff_exists_formula_sum]
    let f (i : Fin r) : LRV.Formula ((R.S.base : Set R.M) ⊕ Fin r) :=
      (Term.var (Sum.inr i)).equal (Term.var (Sum.inl ⟨c i, (hc i).1⟩))
    refine ⟨Formula.iInf f, ?_⟩
    ext z
    change (z = c) ↔ (Formula.iInf f).Realize (Sum.elim Subtype.val z)
    simp only [Formula.realize_iInf, f, Formula.realize_equal, Term.realize_var,
      Sum.elim_inl, Sum.elim_inr, funext_iff]
  let D : GammaGroundDefSet R.hc R.S.toGammaGroundContext.base Q :=
    GammaGroundDefSet.ofReal ⟨{c}, rawTupleSpace_definable_iff.mpr hdef⟩
  obtain ⟨φ, _, hφ⟩ := exists_qfFormula_at_generated_parameters R b hbase Q D
  let raw := φ.relabel (Sum.map id (Sum.inl : Fin r → Fin r ⊕ Fin 0))
  have hr (z : Fin r ⊕ Fin 0 → R.M) :
      Holds R.ϖ raw (Sum.elim b z) ↔ z ∘ Sum.inl = c := by
    have h := hφ ⟨z ∘ Sum.inl, Set.mem_univ _⟩
    change z ∘ Sum.inl = c ↔ Holds R.ϖ φ (Sum.elim b (z ∘ Sum.inl)) at h
    change Holds R.ϖ (φ.relabel _) (Sum.elim b z) ↔ _
    rw [holds_relabel', Sum.elim_comp_map, Function.comp_id]
    exact h.symm
  have hn : DefinesNonzeroVF R.ϖ raw b := by
    refine ⟨c, fun i => (hc i).2, (hr _).mpr rfl, fun z _ hz => ?_⟩
    exact (hr _).mp hz
  obtain ⟨φ', hqf, he⟩ := exists_total_coefficient raw
  refine ⟨φ', hqf, fun K _ pt hK a => (he K pt hK a).1, fun z => ?_⟩
  exact ((he R.M R.ϖ R.models_ACVFpt b).2 hn z).trans (hr z)

end CoefficientCoding

section ProductGraphCoding

open DiamondIntegral.Section3
open SpecialTransformations.DefinableGeometry SpecialTransformations.Section3
open SpecialTransformations.Section4

variable {p n m ℓ : ℕ}

private def rvUnitBlock (R : HenRealization) (t : Fin n → (CanonicalRV.RVSort R.M)ˣ) :
    SortedRV R.M n :=
  ⟨Sum.elim Fin.elim0 (rvUnitValues t), fun i => i.elim0, fun i => (t i).val.property⟩

/-- The graph of a ground-definable map into a product of nonzero RV spaces has a
quantifier-free formula at the original parameters, including the nonzero guards. -/
private theorem exists_product_graph_formula (R : HenRealization) (b : Params p → R.M)
    (hbase : (R.S.base : Set R.M) = definableClosure (insert R.ϖ (Set.range b)))
    {X : GammaGroundDefSet R.hc R.S.toGammaGroundContext.base (rawRVSpace (M := R.M) n)}
    {Y : GammaGroundDefSet R.hc R.S.toGammaGroundContext.base
      ((rawRVUnitSpace (M := R.M) m).prod (rawRVUnitSpace (M := R.M) ℓ))}
    (f : GammaGroundMap X Y) :
    ∃ F : LRVpt.Formula ((Params p ⊕ RVBlock n) ⊕ RVBlock (m + ℓ)), F.IsQF ∧
      ∀ (u : SortedRV R.M n) (v : SortedRV R.M (m + ℓ)),
        Holds R.ϖ F (Sum.elim (Sum.elim b u.val) v.val) ↔
          ∃ hx : rvPoint R u ∈ X.carrier,
            let t := (f ⟨rvPoint R u, hx⟩).val
            (rvUnitBlock R (Fin.append t.1 t.2)) = v := by
  let Q := (rawRVSpace (M := R.M) n).prod
    ((rawRVUnitSpace (M := R.M) m).prod (rawRVUnitSpace (M := R.M) ℓ))
  obtain ⟨φ, hqf, hφ⟩ := exists_qfFormula_at_generated_parameters R b hbase Q f.graphSet
  let idx : (Params p ⊕ (Fin n ⊕ (Fin m ⊕ Fin ℓ))) →
      ((Params p ⊕ RVBlock n) ⊕ RVBlock (m + ℓ)) :=
    Sum.elim (Sum.inl ∘ Sum.inl) (Sum.elim (Sum.inl ∘ Sum.inr ∘ Sum.inr)
      (Sum.inr ∘ Sum.inr ∘ finSumFinEquiv))
  let guard : LRVpt.Formula ((Params p ⊕ RVBlock n) ⊕ RVBlock (m + ℓ)) :=
    Formula.iInf fun i : Fin (m + ℓ) => nonzero (Sum.inr (Sum.inr i))
  refine ⟨guard ⊓ φ.relabel idx, (qfInf _ fun _ => (qfEq _ _).not).inf (isQF_relabel hqf _),
    fun u v => ?_⟩
  have hguard : Holds R.ϖ guard (Sum.elim (Sum.elim b u.val) v.val) ↔
      ∀ i, v.val (Sum.inr i) ≠ iRVZero := by
    dsimp only [guard]
    simp only [holds_iInf', holds_nonzero', Sum.elim_inr]
  have hraw (h : ∀ i, v.val (Sum.inr i) ≠ iRVZero) :
      Holds R.ϖ (φ.relabel idx) (Sum.elim (Sum.elim b u.val) v.val) ↔
        ∃ hx : rvPoint R u ∈ X.carrier, (f ⟨rvPoint R u, hx⟩).val =
          (rvPointUnits R v h ∘ Fin.castAdd ℓ, rvPointUnits R v h ∘ Fin.natAdd m) := by
    let x := rvPoint R u
    let t := rvPointUnits R v h ∘ Fin.castAdd ℓ
    let w := rvPointUnits R v h ∘ Fin.natAdd m
    let z : Q.domain := ⟨Sum.elim (rvValues x) (Sum.elim (rvUnitValues t) (rvUnitValues w)),
      Set.mem_range_self x, Set.mem_range_self t, Set.mem_range_self w⟩
    have he : Q.decode z = (x, t, w) := by
      change ((rawRVSpace n).decode ⟨rvValues x, Set.mem_range_self x⟩,
        (rawRVUnitSpace m).decode ⟨rvUnitValues t, Set.mem_range_self t⟩,
        (rawRVUnitSpace ℓ).decode ⟨rvUnitValues w, Set.mem_range_self w⟩) = _
      rw [decode_rvValues, decode_rvUnitValues, decode_rvUnitValues]
    have hx : Sum.elim (Sum.elim b u.val) v.val ∘ idx = Sum.elim b z.val := by
      funext i
      rcases i with i | i | i | i <;> rfl
    rw [holds_relabel', hx, ← hφ z, he]
    constructor
    · rintro ⟨x', h, hf⟩
      change x'.val = x at h
      have hx : x ∈ X.carrier := h ▸ x'.property
      have he' : x' = ⟨x, hx⟩ := Subtype.ext h
      exact ⟨hx, he' ▸ hf⟩
    · rintro ⟨hx, hf⟩
      exact ⟨⟨x, hx⟩, rfl, hf⟩
  have hu (t : Fin m → (CanonicalRV.RVSort R.M)ˣ)
      (w : Fin ℓ → (CanonicalRV.RVSort R.M)ˣ)
      (h : ∀ i, v.val (Sum.inr i) ≠ iRVZero) :
      rvUnitBlock R (Fin.append t w) = v ↔
        (t, w) = (rvPointUnits R v h ∘ Fin.castAdd ℓ, rvPointUnits R v h ∘ Fin.natAdd m) := by
    constructor
    · intro he
      apply Prod.ext <;> funext i <;> apply Units.ext <;> apply Subtype.ext
      · simpa only [rvUnitBlock, rvUnitValues, rvPointUnits, rvPoint, Fin.append_left,
          Function.comp_apply, Sum.elim_inr, Units.val_mk0] using
          congrArg (fun z : SortedRV R.M (m + ℓ) => z.val (Sum.inr (Fin.castAdd ℓ i))) he
      · simpa only [rvUnitBlock, rvUnitValues, rvPointUnits, rvPoint, Fin.append_right,
          Function.comp_apply, Sum.elim_inr, Units.val_mk0] using
          congrArg (fun z : SortedRV R.M (m + ℓ) => z.val (Sum.inr (Fin.natAdd m i))) he
    · intro he
      have hleft : t = rvPointUnits R v h ∘ Fin.castAdd ℓ := congrArg Prod.fst he
      have hright : w = rvPointUnits R v h ∘ Fin.natAdd m := congrArg Prod.snd he
      rw [hleft, hright]
      apply Subtype.ext
      funext i
      rcases i with i | i
      · exact i.elim0
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simp only [rvUnitBlock, rvUnitValues, Fin.append_left, Function.comp_apply,
            Sum.elim_inr, rvPointUnits, Units.val_mk0, rvPoint]
        · simp only [rvUnitBlock, rvUnitValues, Fin.append_right, Function.comp_apply,
            Sum.elim_inr, rvPointUnits, Units.val_mk0, rvPoint]
  rw [holds_inf', hguard]
  constructor
  · rintro ⟨h, hφ'⟩
    obtain ⟨hx, ht⟩ := (hraw h).mp hφ'
    exact ⟨hx, (hu _ _ h).mpr ht⟩
  · rintro ⟨hx, ht⟩
    have h (i : Fin (m + ℓ)) : v.val (Sum.inr i) ≠ iRVZero := by
      rw [← ht]
      intro hz
      exact Units.ne_zero (Fin.append (f ⟨rvPoint R u, hx⟩).val.1
        (f ⟨rvPoint R u, hx⟩).val.2 i) (Subtype.ext (hz.trans RVOperations.zero_val.symm))
    exact ⟨h, (hraw h).mpr ⟨hx, (hu _ _ h).mp ht⟩⟩

end ProductGraphCoding

section ValueLinearForms

variable {G : Type} [CommGroup G] [LinearOrder G] [IsOrderedMonoid G] [RootableBy G ℕ]
variable {n m : ℕ}

private theorem gammaRatPow_nat_mul (x : G) (q : ℚ) (d : ℕ) :
    gammaRatPow x ((d : ℚ) * q) = gammaRatPow x q ^ d := by
  have h := (gammaRatPowAddHom x).map_nsmul d q
  rw [nsmul_eq_mul] at h
  exact congrArg Additive.toMul h

private theorem gammaRatPow_mul_base (x y : G) (q : ℚ) :
    gammaRatPow (x * y) q = gammaRatPow x q * gammaRatPow y q := by
  apply (pow_left_strictMono q.den_ne_zero).injective
  simp only [mul_pow, gammaRatPow_pow_den, mul_zpow]

private theorem gammaRatPow_pow_mul (x : G) (q r : ℚ) :
    gammaRatPow (gammaRatPow x q) r = gammaRatPow x (r * q) := by
  apply (pow_left_strictMono (mul_ne_zero r.den_ne_zero q.den_ne_zero)).injective
  have hp : (((r.den * q.den : ℕ) : ℚ) * (r * q)) = ((r.num * q.num : ℤ) : ℚ) := by
    push_cast
    calc
      (r.den : ℚ) * (q.den : ℚ) * (r * q) = (r * r.den) * (q * q.den) := by ring
      _ = (r.num : ℚ) * (q.num : ℚ) := by rw [Rat.mul_den_eq_num, Rat.mul_den_eq_num]
  change gammaRatPow (gammaRatPow x q) r ^ (r.den * q.den) =
    gammaRatPow x (r * q) ^ (r.den * q.den)
  rw [← gammaRatPow_nat_mul x (r * q), hp, gammaRatPow_intCast,
    pow_mul, gammaRatPow_pow_den]
  calc
    (gammaRatPow x q ^ r.num) ^ q.den = (gammaRatPow x q ^ q.den) ^ r.num := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, mul_comm r.num, zpow_mul]
    _ = x ^ (r.num * q.num) := by rw [gammaRatPow_pow_den, ← zpow_mul, mul_comm]

private theorem gammaRatPow_prod (x : Fin n → G) (q : ℚ) :
    gammaRatPow (∏ i, x i) q = ∏ i, gammaRatPow (x i) q := by
  let f : G →* G :=
    { toFun := fun g => gammaRatPow g q
      map_one' := by
        apply (pow_left_strictMono q.den_ne_zero).injective
        change gammaRatPow (1 : G) q ^ q.den = 1 ^ q.den
        rw [gammaRatPow_pow_den, one_pow, one_zpow]
      map_mul' := fun g h => gammaRatPow_mul_base g h q }
  exact map_prod f x Finset.univ

/-- Evaluation of a rational linear form in the multiplicative notation of the value group. -/
private def gammaLinearForm (x : Fin n → G) : (Fin n → ℚ) →+ Additive G where
  toFun h := Additive.ofMul (∏ i, gammaRatPow (x i) (h i))
  map_zero' := by simp [gammaRatPow_zero]
  map_add' h g := by
    change Additive.ofMul (∏ i, gammaRatPow (x i) (h i + g i)) =
      Additive.ofMul ((∏ i, gammaRatPow (x i) (h i)) * ∏ i, gammaRatPow (x i) (g i))
    simp only [gammaRatPow_add, Finset.prod_mul_distrib]

private theorem gammaLinearForm_smul (x : Fin n → G) (r : ℚ) (h : Fin n → ℚ) :
    (gammaLinearForm x (r • h)).toMul = gammaRatPow (gammaLinearForm x h).toMul r := by
  change (∏ i, gammaRatPow (x i) (r * h i)) =
    gammaRatPow (∏ i, gammaRatPow (x i) (h i)) r
  simp only [gammaRatPow_prod, gammaRatPow_pow_mul]

/-- Composing the rational linear forms for the labels with a weight form amounts
to the usual linear combination of their coefficient vectors. -/
private theorem gammaLinearForm_comp (x : Fin n → G) (rows : Fin m → Fin n → ℚ)
    (h : Fin m → ℚ) :
    gammaLinearForm x (∑ j, h j • rows j) =
      gammaLinearForm (fun j => (gammaLinearForm x (rows j)).toMul) h := by
  rw [map_sum]
  apply Additive.toMul.injective
  rw [toMul_sum]
  change (∏ j, (gammaLinearForm x (h j • rows j)).toMul) =
    ∏ j, gammaRatPow (gammaLinearForm x (rows j)).toMul (h j)
  simp only [gammaLinearForm_smul]

private theorem gammaLinearForm_eq_one_iff (h : Fin n → ℚ) (x : Fin n → G) :
    (gammaLinearForm x h).toMul = 1 ↔ ∏ i, x i ^ integerCoefficients h i = 1 := by
  let d := linearDenominator h
  have hp : (gammaLinearForm x h).toMul ^ d = ∏ i, x i ^ integerCoefficients h i := by
    change (∏ i, gammaRatPow (x i) (h i)) ^ d = _
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    rw [← gammaRatPow_nat_mul, ← intCoefficients_eq, gammaRatPow_intCast]
  rw [← hp]
  exact ⟨fun h => by rw [h, one_pow], fun h =>
    (pow_left_strictMono (linearDenominator_pos _).ne').injective (h.trans (one_pow d).symm)⟩

private def gammaAffineRow {d : ℕ} (a : Fin m → ℤ) (q : ℕ) (j : Fin n) :
    Fin (m + (d + n)) → ℚ :=
  (q : ℚ)⁻¹ • Fin.append (fun k => (a k : ℚ))
    (Fin.append (fun _ : Fin d => 0) (fun k => if k = j then 1 else 0))

/-- A cleared affine equation with a positive denominator gives a rational linear form
after appending the offset to the coefficient parameters. -/
private theorem gammaAffineRow_eq {d : ℕ}
    (a : Fin m → ℤ) (q : ℕ) (hq : 0 < q) (j : Fin n)
    (x : Fin m → G) (δ : Fin d → G) (v : Fin n → G) (y : G)
    (hy : y ^ q = v j * ∏ k, x k ^ a k) :
    (gammaLinearForm (Fin.append x (Fin.append δ v)) (gammaAffineRow a q j)).toMul = y := by
  let z := Fin.append x (Fin.append δ v)
  let H := Fin.append (fun k => (a k : ℚ))
    (Fin.append (fun _ : Fin d => 0) (fun k => if k = j then 1 else 0))
  have he : (q : ℚ) • gammaAffineRow (d := d) a q j = H := by
    dsimp only [gammaAffineRow, H]
    rw [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hq.ne'), one_smul]
  have hpow :
      (gammaLinearForm z (gammaAffineRow a q j)).toMul ^ q = (gammaLinearForm z H).toMul := by
    have hn := gammaRatPow_nat_mul (gammaLinearForm z (gammaAffineRow a q j)).toMul 1 q
    rw [gammaRatPow_one, mul_one] at hn
    exact hn.symm.trans ((gammaLinearForm_smul z (q : ℚ) _).symm.trans
      (congrArg (fun c => (gammaLinearForm z c).toMul) he))
  have hlin : (gammaLinearForm z H).toMul = v j * ∏ k, x k ^ a k := by
    change (∏ k, gammaRatPow (z k) (H k)) = _
    simp only [z, H, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
      gammaRatPow_zero, gammaRatPow_intCast, Finset.prod_const_one, one_mul]
    have hp (k : Fin n) :
        gammaRatPow (v k) (if k = j then 1 else 0) = if k = j then v j else 1 := by
      split_ifs with hk
      · rw [hk, gammaRatPow_one]
      · exact gammaRatPow_zero _
    simp only [hp, Finset.prod_ite_eq', Finset.mem_univ, ite_true, mul_comm]
  exact (pow_left_strictMono hq.ne').injective (hpow.trans (hlin.trans hy.symm))

end ValueLinearForms

section PieceAssembly

variable {p k l n r : ℕ} {A : VFCode p 0 k}

private theorem residueFibreCert_of_valid (R : HenRealization) (b : Params p → R.M)
    (hb : IsSorted b) (B : LRVpt.Formula (Params p)) (D : UnifTerm p l)
    (hD : D.Valid B) : Holds R.ϖ (residueFibreCert D.V) b := by
  have h := (hD.2.2 R.M R.ϖ R.models_ACVFpt).1 b hb
  apply (holds_residueFibreCert_iff R.ϖ D.V b).mpr
  have hr (u : RVBlock D.m → R.M) :
      Sum.elim Fin.elim0 (u ∘ Sum.inr) = u := by
    funext i
    rcases i with i | i
    · exact i.elim0
    · rfl
  constructor
  · intro u hu hU
    exact (h.1 (u ∘ Sum.inr) hu.2 (by rwa [hr])).2
  · intro u v hu hv hU hV
    exact h.2 (u ∘ Sum.inr) (v ∘ Sum.inr) hu.2 hv.2 (by rwa [hr]) (by rwa [hr])

/-- The ambient piece certificate follows from an exact bijection at the uniquely defined
coefficient tuple and the weight equations on its graph. -/
private theorem holds_pieceCert_of_equiv
    {D : Fin r → UnifTerm p l} (C : ClaimCertificateData A D) (i : Fin r)
    (R : HenRealization) (b : Params p → R.M)
    (z : Fin (D i).r ⊕ Fin 0 → R.M) (hz : IsSorted z)
    (hcoeff : DefinesNonzeroVF R.ϖ (D i).c b)
    (hz' : Holds R.ϖ (D i).c (Sum.elim b z))
    (hres : Holds R.ϖ (residueFibreCert (D i).V) b)
    (e : {x : SortedRV R.M (k + C.resolution.l) //
        Holds R.ϖ (C.coefficientSource i) (Sum.elim (Sum.elim b z) x.val)} ≃
      {y : SortedRV R.M ((D i).m + (D i).ℓ) //
        Holds R.ϖ (pieceTarget (D i)) (Sum.elim (Sum.elim b z) y.val)})
    (hgraph : ∀ (x : SortedRV R.M (k + C.resolution.l))
        (y : SortedRV R.M ((D i).m + (D i).ℓ)),
      Holds R.ϖ (C.graph i) (Sum.elim (Sum.elim (Sum.elim b z) x.val) y.val) ↔
        ∃ hx : Holds R.ϖ (C.coefficientSource i) (Sum.elim (Sum.elim b z) x.val),
          (e ⟨x, hx⟩).val = y)
    (hweight : ∀ (x : SortedRV R.M (k + C.resolution.l))
        (y : SortedRV R.M ((D i).m + (D i).ℓ)),
      Holds R.ϖ (C.graph i) (Sum.elim (Sum.elim (Sum.elim b z) x.val) y.val) →
      Holds R.ϖ (pieceWeightFormula C.arity (D i))
        (Sum.elim (Sum.elim (Sum.elim b z) x.val) y.val)) :
    Holds R.ϖ (C.pieceCert i) b := by
  have hunique (z' : Fin (D i).r ⊕ Fin 0 → R.M) (hs : IsSorted z')
      (hh : Holds R.ϖ (D i).c (Sum.elim b z')) : z' = z := by
    obtain ⟨v, _, _, hv⟩ := hcoeff
    have he (u : Fin (D i).r ⊕ Fin 0 → R.M) :
        Sum.elim (u ∘ Sum.inl) Fin.elim0 = u := by
      funext j
      rcases j with j | j
      · rfl
      · exact j.elim0
    have hleft := hv (z' ∘ Sum.inl) hs.1 (by rwa [he])
    have hright := hv (z ∘ Sum.inl) hz.1 (by rwa [he])
    rw [← he z', ← he z, hleft, hright]
  simp only [ClaimCertificateData.pieceCert, holds_inf', holds_allT, holds_imp',
    holds_definesNonzeroVFFormula]
  refine ⟨⟨hcoeff, hres⟩, fun z' hz'' h => ?_⟩
  have he := hunique z' hz'' h
  subst z'
  exact ⟨holds_rvBijectionCert_of_equiv R.ϖ (Sum.elim b z) _ _ _ e hgraph,
    fun x hx y hy hxy => hweight ⟨x, hx⟩ ⟨y, hy⟩ hxy⟩

end PieceAssembly

section NormalFormOffsets

private def appendZeroNormalForm {m d : ℕ} (n : ℕ) (Δ : GammaNormalForm (m + d)) :
    GammaNormalForm (m + (d + n)) :=
  Δ.map fun s => s.map fun a =>
    let extend (e : Fin (m + d) → ℤ) :
        Fin (m + (d + n)) → ℤ :=
      Fin.append e (fun _ : Fin n => 0) ∘ Fin.cast (Nat.add_assoc m d n).symm
    match a with
    | .eqOne e => .eqOne (extend e)
    | .oneLt e => .oneLt (extend e)

/-- The domain constraints are independent of the newly appended affine offsets. -/
private theorem mem_appendZeroNormalForm
    {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {m d n : ℕ}
    (Δ : GammaNormalForm (m + d)) (x : Fin m → Γ M) (c : Fin d → Γ M) (v : Fin n → Γ M) :
    Fin.append x (Fin.append c v) ∈ (appendZeroNormalForm n Δ).evalGamma ↔
      Fin.append x c ∈ Δ.evalGamma := by
  have he (a : Fin (m + d) → ℤ) :
      (∏ i, Fin.append x (Fin.append c v) i ^
        (Fin.append a (fun _ : Fin n => (0 : ℤ)) ∘ Fin.cast (Nat.add_assoc m d n).symm) i) =
      ∏ i, Fin.append x c i ^ a i := by
    let e : Fin ((m + d) + n) ≃ Fin (m + (d + n)) := finCongr (Nat.add_assoc m d n)
    rw [← e.prod_comp]
    have h (i : Fin ((m + d) + n)) :
        Fin.append x (Fin.append c v) (e i) = Fin.append (Fin.append x c) v i :=
      (congrFun (Fin.append_assoc x c v) i).symm
    have hh (i : Fin ((m + d) + n)) : Fin.cast (Nat.add_assoc m d n).symm (e i) = i :=
      e.symm_apply_apply i
    simp only [Function.comp_apply, h, hh]
    rw [Fin.prod_univ_add]
    simp
  let extend (a : GammaHomogeneousAtom (m + d)) : GammaHomogeneousAtom (m + (d + n)) :=
    match a with
    | .eqOne e => .eqOne (Fin.append e (fun _ => 0) ∘ Fin.cast (Nat.add_assoc m d n).symm)
    | .oneLt e => .oneLt (Fin.append e (fun _ => 0) ∘ Fin.cast (Nat.add_assoc m d n).symm)
  have ha (a : GammaHomogeneousAtom (m + d)) :
      (extend a).Holds (Fin.append x (Fin.append c v)) ↔ a.Holds (Fin.append x c) := by
    cases a <;> simp only [extend, GammaHomogeneousAtom.Holds, he]
  have hs (s : GammaHomogeneousSystem (m + d)) :
      GammaHomogeneousSystem.Holds (Fin.append x (Fin.append c v)) (s.map extend) ↔
        s.Holds (Fin.append x c) := by
    constructor
    · intro h a hx
      exact (ha a).mp (h _ (List.mem_map.mpr ⟨a, hx, rfl⟩))
    · intro h a hx
      obtain ⟨a', hx', rfl⟩ := List.mem_map.mp hx
      exact (ha a').mpr (h a' hx')
  change (∃ s ∈ Δ.map (List.map extend),
      GammaHomogeneousSystem.Holds (Fin.append x (Fin.append c v)) s) ↔
    (∃ s ∈ Δ, GammaHomogeneousSystem.Holds (Fin.append x c) s)
  constructor
  · rintro ⟨s, hs', h⟩
    obtain ⟨s', hd, rfl⟩ := List.mem_map.mp hs'
    exact ⟨s', hd, (hs s').mp h⟩
  · rintro ⟨s, hd, h⟩
    exact ⟨s.map extend, List.mem_map.mpr ⟨s, hd, rfl⟩, (hs s).mpr h⟩

end NormalFormOffsets

section PieceProjection

variable {p k l n : ℕ}

private def restrictProductGraph (D : UnifTerm p l)
    (F : LRVpt.Formula ((Params p ⊕ RVBlock n) ⊕ RVBlock (D.m + D.ℓ))) :
    LRVpt.Formula ((WithCoeff p D ⊕ RVBlock n) ⊕ RVBlock (D.m + D.ℓ)) :=
  F.relabel (Sum.map (Sum.map Sum.inl id) id) ⊓
    (pieceTarget D).relabel (Sum.map Sum.inl id)

private theorem holds_restrictProductGraph {K : Type} [LRV.Structure K]
    (pt : K) (D : UnifTerm p l)
    (F : LRVpt.Formula ((Params p ⊕ RVBlock n) ⊕ RVBlock (D.m + D.ℓ)))
    (a : WithCoeff p D → K) (u : RVBlock n → K) (v : RVBlock (D.m + D.ℓ) → K) :
    Holds pt (restrictProductGraph D F) (Sum.elim (Sum.elim a u) v) ↔
      Holds pt F (Sum.elim (Sum.elim (a ∘ Sum.inl) u) v) ∧
      Holds pt (pieceTarget D) (Sum.elim a v) := by
  simp only [restrictProductGraph, holds_inf', holds_relabel', Sum.elim_comp_map,
    Sum.elim_comp_inl, Function.comp_id]

/-- Project away the target and the unique coefficient tuple of a piece graph. -/
private theorem exists_piece_source (R : HenRealization) (D : UnifTerm p l)
    (F : LRVpt.Formula ((WithCoeff p D ⊕ RVBlock n) ⊕ RVBlock (D.m + D.ℓ)))
    (b : Params p → R.M)
    (z : Fin D.r ⊕ Fin 0 → R.M) (hz : IsSorted z)
    (hcoeff : DefinesNonzeroVF R.ϖ D.c b) (hc : Holds R.ϖ D.c (Sum.elim b z)) :
    ∃ source : LRVpt.Formula (Params p ⊕ RVBlock n), source.IsQF ∧
      ∀ u : RVBlock n → R.M, Holds R.ϖ source (Sum.elim b u) ↔
        ∃ v : SortedRV R.M (D.m + D.ℓ),
          Holds R.ϖ F (Sum.elim (Sum.elim (Sum.elim b z) u) v.val) := by
  let idx : WithCoeff p D ⊕ RVBlock n → (Params p ⊕ RVBlock n) ⊕ (Fin D.r ⊕ Fin 0) :=
    Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) (Sum.inl ∘ Sum.inr)
  let raw := exT (D.c.relabel (Sum.map Sum.inl id) ⊓ (exT F).relabel idx)
  obtain ⟨source, hs, hqe⟩ := pointedQE raw
  refine ⟨source, hs, fun u => ?_⟩
  have hidx (w : Fin D.r ⊕ Fin 0 → R.M) : Sum.elim (Sum.elim b u) w ∘ idx =
      Sum.elim (Sum.elim b w) u := by
    funext i
    rcases i with (i | i) | i <;> rfl
  rw [hqe R.M R.ϖ R.models_ACVFpt]
  simp only [raw, holds_exT, holds_inf', holds_relabel', Sum.elim_comp_map,
    Sum.elim_comp_inl, Function.comp_id, hidx]
  constructor
  · rintro ⟨w, hw, hW, v, hv, hF⟩
    have he (u : Fin D.r ⊕ Fin 0 → R.M) :
        Sum.elim (u ∘ Sum.inl) Fin.elim0 = u := by
      funext j
      rcases j with j | j
      · rfl
      · exact j.elim0
    obtain ⟨c, _, _, hu⟩ := hcoeff
    have hleft := hu (w ∘ Sum.inl) hw.1 (by rwa [he])
    have hright := hu (z ∘ Sum.inl) hz.1 (by rwa [he])
    have hwz : w = z := by rw [← he w, ← he z, hleft, hright]
    exact ⟨⟨v, hv⟩, hwz ▸ hF⟩
  · rintro ⟨v, hF⟩
    exact ⟨z, hz, hc, v.val, v.property, hF⟩

end PieceProjection

section RefinedValueCharts

open DiamondIntegral.Section3

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {hc : CanonicalStructure.IsCanonical (M := M)} {m n : ℕ}

/-- The value-group map on a product chart admits a finite disjoint refinement by homogeneous
normal forms. Each refined map is given by rational linear forms in the free values and the
values of the nonzero VF parameters used by that piece. -/
private theorem gammaGround_map_rational_forms (S : PaperBase M)
    (X : GammaGroundDefSet hc S.toGammaGroundContext.base (GammaTupleSpace hc m))
    (f : GammaGroundMap X (GammaGroundDefSet.univ hc S.toGammaGroundContext.base
      (GammaTupleSpace hc n))) :
    ∃ (r : ℕ) (d : Fin r → ℕ) (nf : ∀ i, GammaNormalForm (m + d i))
      (c : ∀ i, Fin (d i) → M) (t : ∀ i, Fin (d i) → DiamondIntegral.Section2.RV M)
      (h : ∀ i, Fin n → Fin (m + d i) → ℚ),
      (∀ i j, c i j ∈ S.base ∧ iVF (c i j) ∧ c i j ≠ iVFZero) ∧
      (∀ i j, iRv (c i j) = (t i j).val.val) ∧
      let e (i : Fin r) (j : Fin (d i)) := DiamondIntegral.Section2.rvFiniteValue (t i j)
      (∀ x, x ∈ X.carrier ↔ ∃! i, Fin.append x (e i) ∈ (nf i).evalGamma) ∧
      (∀ i x, Fin.append x (e i) ∈ (nf i).evalGamma → x ∈ X.carrier) ∧
      ∀ (i : Fin r) (x : X), Fin.append x.val (e i) ∈ (nf i).evalGamma →
        (f x).val = fun j => (gammaLinearForm (G := Γ M) (Fin.append x.val (e i)) (h i j)).toMul := by
  obtain ⟨r, d, nf, c, t, a, q, hc', ht, hq, hpart, hsub, he⟩ :=
    gammaGround_map_partition_vf_parameters S X f
  let e (i : Fin r) (j : Fin (d i + n)) := DiamondIntegral.Section2.rvFiniteValue (t i j)
  have heq (i : Fin r) : Fin.append (e i ∘ Fin.castAdd n) (e i ∘ Fin.natAdd (d i)) = e i :=
    Fin.append_castAdd_natAdd
  have hs (i : Fin r) (x : Fin m → Γ M) :
      Fin.append x (e i) ∈ (appendZeroNormalForm n (nf i)).evalGamma ↔
        Fin.append x (e i ∘ Fin.castAdd n) ∈ (nf i).evalGamma := by
    conv_lhs => rw [← heq i]
    exact mem_appendZeroNormalForm _ _ _ _
  refine ⟨r, fun i => d i + n, fun i => appendZeroNormalForm n (nf i), c, t,
    fun i j => gammaAffineRow (a i j) (q i j) j, hc', ht, ?_, ?_, ?_⟩
  · intro x
    exact (hpart x).trans (existsUnique_congr fun i => (hs i x).symm)
  · intro i x hx
    exact hsub i x ((hs i x).mp hx)
  · intro i x hx
    funext j
    have h' := he i x ((hs i x.val).mp hx) j
    have hEq := gammaAffineRow_eq (G := Γ M) (a i j) (q i j) (hq i j) j (x.val : Fin m → Γ M)
      (e i ∘ Fin.castAdd n) (e i ∘ Fin.natAdd (d i)) ((f x).val j) h'
    rw [heq i] at hEq
    exact hEq.symm

end RefinedValueCharts

section PieceSemantics

open DiamondIntegral.Section3 SpecialTransformations.Section3

variable {p k l : ℕ} {A : VFCode p 0 k}

open Lean Elab Command in
local elab "open_claim_piece_term_lemmas" : command => do
  let ns := mkPrivateNameCore `SpecializingHK.PaperI.Section4.ResolutionExists
    `SpecializingHK.PaperI.Section4
  let names := [(`pieceTerm, `termValue), (`pieceTermRV, `term_rv)]
  modifyScope fun scope =>
    {scope with openDecls := (names.map (fun (a, n) => .explicit a (ns ++ n))) ++ scope.openDecls}

open_claim_piece_term_lemmas

private def finiteRVUnit (R : HenRealization) (t : DiamondIntegral.Section2.RV R.M) :
    (CanonicalRV.RVSort R.M)ˣ :=
  Units.mk0 t.val (fun h => t.property (h.trans (Subtype.ext RVOperations.zero_val)))

private theorem finiteRVUnit_value (R : HenRealization) (t : DiamondIntegral.Section2.RV R.M) :
    rvUnitValueHom (finiteRVUnit R t) = DiamondIntegral.Section2.rvFiniteValue t := by
  apply Subtype.ext
  exact (DiamondIntegral.Section2.rvFiniteValue_val t).symm

private theorem holds_linearOrderZeroFormula_ambient (R : HenRealization) {α : Type} {n : ℕ}
    (a : α → R.M) (h : Fin n → ℚ) (t : Fin n → LRVpt.Term α)
    (u : Fin n → (CanonicalRV.RVSort R.M)ˣ) (hu : ∀ i, pieceTerm R a (t i) = (u i).val.val) :
    Holds R.ϖ (linearOrderZeroFormula h t) a ↔
      (gammaLinearForm (rvUnitTupleValues u) h).toMul = 1 :=
  (ambient_orderProduct_compare R a _ t u hu).1.trans (gammaLinearForm_eq_one_iff _ _).symm

private theorem holds_pieceTarget_units (R : HenRealization) (D : UnifTerm p l)
    (b : Params p → R.M) (z : Fin D.r ⊕ Fin 0 → R.M)
    (c : Fin D.r → DiamondIntegral.Section2.RV R.M)
    (hc : ∀ i, iRv (z (Sum.inl i)) = (c i).val.val)
    (v : Fin D.m → (CanonicalRV.RVSort R.M)ˣ) (t : Fin D.ℓ → (CanonicalRV.RVSort R.M)ˣ) :
    Holds R.ϖ (pieceTarget D) (Sum.elim (Sum.elim b z) (rvUnitBlock R (Fin.append v t)).val) ↔
      Holds R.ϖ D.V (Sum.elim b (rvUnitBlock R v).val) ∧
        Fin.append (rvUnitTupleValues t) (fun i => DiamondIntegral.Section2.rvFiniteValue (c i))
          ∈ D.Δ.evalGamma := by
  let u := (rvUnitBlock R (Fin.append v t)).val
  let a := Sum.elim (Sum.elim b z) u
  have he : a ∘ (Sum.map Sum.inl (Sum.map id (Fin.castAdd D.ℓ))) =
      Sum.elim b (rvUnitBlock R v).val := by
    funext i
    rcases i with i | (i | i)
    · rfl
    · exact i.elim0
    · simp only [a, u, rvUnitBlock, rvUnitValues, Function.comp_apply, Sum.map_inr,
        Sum.elim_inr, Fin.append_left]
  have hn (i : Fin D.ℓ) : u (Sum.inr (Fin.natAdd D.m i)) ≠ iRVZero := by
    simp only [u, rvUnitBlock, rvUnitValues, Sum.elim_inr, Fin.append_right]
    exact fun h => Units.ne_zero (t i) (Subtype.ext (h.trans RVOperations.zero_val.symm))
  let ts : Fin (D.ℓ + D.r) → LRVpt.Term (WithCoeff p D ⊕ RVBlock (D.m + D.ℓ)) :=
    Fin.append (fun j => Term.var (Sum.inr (Sum.inr (Fin.natAdd D.m j)))) (withCoeffTerm Sum.inl)
  let vs := Fin.append t (fun i => finiteRVUnit R (c i))
  have hv (i : Fin (D.ℓ + D.r)) : pieceTerm R a (ts i) = (vs i).val.val := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · dsimp only [ts, vs]
      rw [Fin.append_left, Fin.append_left]
      change u (Sum.inr (Fin.natAdd D.m j)) = _
      simp only [u, rvUnitBlock, rvUnitValues, Sum.elim_inr, Fin.append_right]
    · dsimp only [ts, vs]
      rw [Fin.append_right, Fin.append_right, withCoeffTerm, pieceTermRV]
      exact hc j
  have hΓ : rvUnitTupleValues vs =
      Fin.append (rvUnitTupleValues t) (fun i => DiamondIntegral.Section2.rvFiniteValue (c i)) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [vs, rvUnitTupleValues, Fin.append_left]
    · simp only [vs, rvUnitTupleValues, Fin.append_right, finiteRVUnit_value]
  change Holds R.ϖ (pieceTarget D) a ↔ _
  simp only [pieceTarget, holds_inf', holds_relabel', he, holds_iInf', holds_nonzero',
    a, Sum.elim_inr, and_iff_left hn]
  change (_ ∧ Holds R.ϖ (gammaNormalFormFormula D.Δ ts) a) ↔ _
  rw [holds_gammaNormalFormFormula_ambient R a D.Δ ts vs hv, hΓ]

/-- The ambient value equations imply the cleared-denominator weight clauses of the
piece certificate. -/
private theorem holds_pieceWeight_of_values (R : HenRealization)
    {T : ResolutionCode p 0 k} (hm : T.m = A.m + l) (D : UnifTerm p l)
    (b : Params p → R.M) (z : Fin D.r ⊕ Fin 0 → R.M)
    (source : SortedRV R.M (k + T.l))
    (v : Fin D.m → (CanonicalRV.RVSort R.M)ˣ) (t : Fin D.ℓ → (CanonicalRV.RVSort R.M)ˣ)
    (c : Fin D.r → DiamondIntegral.Section2.RV R.M)
    (hc : ∀ i, iRv (z (Sum.inl i)) = (c i).val.val)
    (τ : (CanonicalRV.RVSort R.M)ˣ) (x : Fin k → (CanonicalRV.RVSort R.M)ˣ)
    (g : Fin l → (CanonicalRV.RVSort R.M)ˣ)
    (hτ : source.val (Sum.inr T.tauIndex) = τ.val.val)
    (hx : ∀ i, source.val (Sum.inr (Fin.castAdd T.l i)) = (x i).val.val)
    (hg : ∀ j, source.val (Sum.inr (extraIndex hm j)) = (g j).val.val)
    (hH : (gammaLinearForm (Fin.append (rvUnitTupleValues t)
        (fun i => DiamondIntegral.Section2.rvFiniteValue (c i))) D.h).toMul =
      gammaRatPow (rvUnitValueHom τ) (1 / (T.pres.n : ℚ)) * ∏ i, rvUnitValueHom (x i))
    (hG : ∀ j, (gammaLinearForm (Fin.append (rvUnitTupleValues t)
        (fun i => DiamondIntegral.Section2.rvFiniteValue (c i))) (D.g j)).toMul =
      rvUnitValueHom (g j)) :
    Holds R.ϖ (pieceWeightFormula hm D)
      (Sum.elim (Sum.elim (Sum.elim b z) source.val) (rvUnitBlock R (Fin.append v t)).val) := by
  let u := (rvUnitBlock R (Fin.append v t)).val
  let assignment : PieceVars T D → R.M := Sum.elim (Sum.elim (Sum.elim b z) source.val) u
  let coeff := Fin.append t (fun i => finiteRVUnit R (c i))
  have hval : rvUnitTupleValues coeff =
      Fin.append (rvUnitTupleValues t) (fun i => DiamondIntegral.Section2.rvFiniteValue (c i)) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [coeff, rvUnitTupleValues, Fin.append_left]
    · simp only [coeff, rvUnitTupleValues, Fin.append_right, finiteRVUnit_value]
  have ht (i : Fin (D.ℓ + D.r)) : pieceTerm R assignment (tgtOrderTerms T D i) =
      (coeff i).val.val := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · dsimp only [tgtOrderTerms, coeff]
      rw [Fin.append_left, Fin.append_left]
      change u (Sum.inr (Fin.natAdd D.m j)) = _
      simp only [u, rvUnitBlock, rvUnitValues, Sum.elim_inr, Fin.append_right]
    · dsimp only [tgtOrderTerms, coeff]
      rw [Fin.append_right, Fin.append_right, withCoeffTerm, pieceTermRV]
      exact hc j
  have hτ' : assignment (srcVar T.tauIndex) = τ.val.val := hτ
  have hg' (j : Fin l) : assignment (srcVar (extraIndex hm j)) = (g j).val.val := hg j
  have hnon (w : (CanonicalRV.RVSort R.M)ˣ) : w.val.val ≠ iRVZero :=
    fun h => Units.ne_zero w (Subtype.ext (h.trans SpecialTransformations.Section3.RVOperations.zero_val.symm))
  have hW (i : Fin (k + (D.ℓ + D.r) + 1)) :
      pieceTerm R assignment (weightTerms T D i) =
        (Fin.cons (α := fun _ => (CanonicalRV.RVSort R.M)ˣ) τ (Fin.append x coeff) i).val.val := by
    refine Fin.cases hτ' (fun j => ?_) i
    dsimp only [weightTerms]
    rw [Fin.cons_succ, Fin.cons_succ]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [Fin.append_left, Fin.append_left]
      exact hx j
    · rw [Fin.append_right, Fin.append_right]
      exact ht j
  have hgraph (j : Fin l) (i : Fin (D.ℓ + D.r + 1)) :
      pieceTerm R assignment (graphTerms hm D j i) = (Fin.cons (α := fun _ => (CanonicalRV.RVSort R.M)ˣ) (g j) coeff i).val.val :=
    Fin.cases (hg' j) (ht ·) i
  have he (h : Fin (D.ℓ + D.r) → ℚ) :
      (∏ i, gammaRatPow (rvUnitValueHom (coeff i)) (-h i)) =
        (gammaLinearForm (rvUnitTupleValues coeff) h).toMul⁻¹ := by
    change (gammaLinearForm (rvUnitTupleValues coeff) (-h)).toMul = _
    rw [map_neg]
    rfl
  change Holds R.ϖ (pieceWeightFormula hm D) assignment
  simp only [pieceWeightFormula, holds_inf', holds_iInf', holds_nonzero', hτ', hg']
  refine ⟨⟨⟨hnon τ, fun j => hnon (g j)⟩, ?_⟩, fun j => ?_⟩
  · apply (holds_linearOrderZeroFormula_ambient R _ _ _ _ hW).mpr
    change (∏ i, gammaRatPow
      (rvUnitValueHom (Fin.cons (α := fun _ => (CanonicalRV.RVSort R.M)ˣ) τ (Fin.append x coeff) i))
      (weightCoeffs T D i)) = 1
    rw [Fin.prod_univ_succ]
    simp only [weightCoeffs, Fin.cons_zero, Fin.cons_succ]
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right, gammaRatPow_one]
    rw [he, hval, hH, ← mul_assoc, mul_inv_cancel]
  · apply (holds_linearOrderZeroFormula_ambient R _ _ _ _ (hgraph j)).mpr
    change (∏ i, gammaRatPow
      (rvUnitValueHom (Fin.cons (α := fun _ => (CanonicalRV.RVSort R.M)ˣ) (g j) coeff i))
      (graphCoeffs D j i)) = 1
    rw [Fin.prod_univ_succ]
    simp only [graphCoeffs, Fin.cons_zero, Fin.cons_succ, gammaRatPow_one]
    rw [he, hval, hG, mul_inv_cancel]

end PieceSemantics

section ContractionCoordinates

open DiamondIntegral.Section3
open SpecialTransformations.DefinableGeometry SpecialTransformations.Section3
open SpecialTransformations.Section4

variable {p k l : ℕ} {A : VFCode p 0 k} {T : ResolutionCode p 0 k}

/-- The volume, presentation, and decorated coordinates of the ambient contraction
all have finite values. -/
private theorem contraction_selected_nonzero (R : HenRealization) (b : Params p → R.M)
    (hm : T.m = A.m + l) (G : VFGraphs A l)
    (hLift : ResolutionLabelLift R T b)
    (hD : ∀ v : VFVars p k (A.m + l) → R.M,
      Holds R.ϖ (T.dom.relabel (Sum.map id (Sum.map id (Fin.cast hm)))) v ↔
        Holds R.ϖ (augmentedDomainRaw A G) v)
    (hG : ∀ x : Fin k ⊕ Fin A.m → R.M, IsSorted x →
      Holds R.ϖ A.dom (Sum.elim b x) → ∀ j, DefinesNonzeroVF R.ϖ (G j) (Sum.elim b x))
    (u : Fin (k + T.l) → CanonicalRV.RVSort R.M)
    (hu : Holds R.ϖ T.contraction.dom (Sum.elim b (rvValues u))) :
    (∀ i, (u (Fin.castAdd T.l i)).val ≠ iRVZero) ∧
    (u T.tauIndex).val ≠ iRVZero ∧ ∀ j, (u (extraIndex hm j)).val ≠ iRVZero := by
  change Holds R.ϖ (T.labels ⊓ _) (Sum.elim b (rvValues u)) at hu
  rw [holds_inf', holds_iInf'] at hu
  obtain ⟨x, v, hv, hkeep, hTau⟩ := hLift u hu.1
  refine ⟨fun i => (holds_nonzero' R.ϖ (Sum.inr (Fin.castAdd T.l i)) (Sum.elim b (rvValues u))).mp (hu.2 i), hTau, fun j => ?_⟩
  let t : Fin (A.m + l) → CanonicalRV.RVSort R.M := v ∘ Fin.cast hm.symm
  have he : (Sum.elim b (mixedValues (x,t))) ∘ Sum.map id (Sum.map id (Fin.cast hm)) =
      Sum.elim b (mixedValues (x,v)) := by
    funext i
    rcases i with i | (i | i)
    · rfl
    · rfl
    · simp [t, mixedValues, rvValues]
  have h := (hD (Sum.elim b (mixedValues (x, t)))).mp
    ((holds_relabel' _ _ _ _).mpr (he.symm ▸ hv))
  obtain ⟨hdom, z, hz, hgraph, hvalue⟩ := holds_augmentedDomainRaw.mp h
  let original : Fin k ⊕ Fin A.m → R.M :=
    mixedValues (x, t ∘ Fin.castAdd l)
  have hpar : (Sum.elim b (mixedValues (x, t))) ∘ oldVars A = Sum.elim b original := by
    funext i
    rcases i with i | (i | i) <;> rfl
  rw [hpar] at hdom hgraph
  have hSort : IsSorted original := ⟨fun i => (x i).property, fun i => (t (Fin.castAdd l i)).property⟩
  obtain ⟨z', hz', _, huniq⟩ := hG original hSort hdom j
  have hne : z (Sum.inl j) ≠ iVFZero := by
    have hsame := huniq (fun _ => z (Sum.inl j)) (fun _ => hz.1 j) (hgraph j)
    rw [congrFun hsame 0]
    exact (hz' 0).2
  have hr : iRv (z (Sum.inl j)) ≠ iRVZero := fun he =>
    hne ((CanonicalRV.encodedRv_zero_iff (⟨z (Sum.inl j), hz.1 j⟩ : VFType (M := R.M))).mp he
      |> congrArg Subtype.val)
  rw [extraIndex, hkeep]
  change (t (Fin.natAdd A.m j)).val ≠ iRVZero
  rw [show (t (Fin.natAdd A.m j)).val = iRv (z (Sum.inl j)) from hvalue j]
  exact hr

end ContractionCoordinates

section ProductTarget

open DiamondIntegral.Section3
open SpecialTransformations.Section3

variable {p l : ℕ}

/-- Every point of the ambient target has a nonzero residue block and a nonzero free block. -/
private theorem pieceTarget_exists_units (R : HenRealization) (D : UnifTerm p l)
    (B : LRVpt.Formula (Params p)) (hD : D.Valid B) (b : Params p → R.M) (hb : IsSorted b)
    (z : Fin D.r ⊕ Fin 0 → R.M) (w : SortedRV R.M (D.m + D.ℓ))
    (hw : Holds R.ϖ (pieceTarget D) (Sum.elim (Sum.elim b z) w.val)) :
    ∃ (v : Fin D.m → (CanonicalRV.RVSort R.M)ˣ) (t : Fin D.ℓ → (CanonicalRV.RVSort R.M)ˣ),
      w = rvUnitBlock R (Fin.append v t) := by
  let a := Sum.elim (Sum.elim b z) w.val
  let r : Fin D.m → R.M := w.val ∘ Sum.inr ∘ Fin.castAdd D.ℓ
  have hr : a ∘ Sum.map Sum.inl (Sum.map id (Fin.castAdd D.ℓ)) =
      Sum.elim b (Sum.elim Fin.elim0 r) := by
    funext i
    rcases i with i | (i | i)
    · rfl
    · exact i.elim0
    · rfl
  change Holds R.ϖ (pieceTarget D) a at hw
  simp only [pieceTarget, holds_inf', holds_relabel', hr, holds_iInf', holds_nonzero'] at hw
  have hn (i : Fin (D.m + D.ℓ)) : w.val (Sum.inr i) ≠ iRVZero := by
    refine Fin.addCases (fun j => ?_) (fun j => hw.1.2 j) i
    exact ((hD.2.2 R.M R.ϖ R.models_ACVFpt).1 b hb).1 r
      (fun _ => w.property.2 _) hw.1.1 |>.2 j
  let y := rvPointUnits R w hn
  refine ⟨y ∘ Fin.castAdd D.ℓ, y ∘ Fin.natAdd D.m, ?_⟩
  rw [show Fin.append (y ∘ Fin.castAdd D.ℓ) (y ∘ Fin.natAdd D.m) = y from
    Fin.append_castAdd_natAdd]
  apply Subtype.ext
  funext i
  rcases i with i | i
  · exact i.elim0
  · rfl

private theorem rvUnitBlock_injective (R : HenRealization) {n : ℕ} :
    Function.Injective (rvUnitBlock R (n := n)) := by
  intro u v h
  funext i
  apply Units.ext
  apply Subtype.ext
  exact congrArg (fun z : SortedRV R.M n => z.val (Sum.inr i)) h

end ProductTarget

section ProductEquivalence

open DiamondIntegral.Section3
open SpecialTransformations.Section3 SpecialTransformations.Section4

variable {p l n : ℕ}

private theorem rvPoint_bijective (R : HenRealization) :
    Function.Bijective (rvPoint R (m := n)) := by
  constructor
  · intro u v h
    apply Subtype.ext
    funext i
    rcases i with i | i
    · exact i.elim0
    · exact congrArg (fun x : Fin n → CanonicalRV.RVSort R.M => (x i).val) h
  · intro t
    exact ⟨⟨Sum.elim Fin.elim0 (rvValues t), fun i => i.elim0, fun i => (t i).property⟩, rfl⟩

/-- A chart maps the restriction of its source by a target condition bijectively onto that
target, provided the condition implies membership in the chart's original image. -/
private theorem exists_piece_equivalence (R : HenRealization) (D : UnifTerm p l)
    (b : Params p → R.M) (z : Fin D.r ⊕ Fin 0 → R.M)
    {X : GammaGroundDefSet R.hc R.S.toGammaGroundContext.base (rawRVSpace (M := R.M) n)}
    {Y : GammaGroundDefSet R.hc R.S.toGammaGroundContext.base
      ((rawRVUnitSpace (M := R.M) D.m).prod (rawRVUnitSpace (M := R.M) D.ℓ))}
    (f : GammaGroundBijection X Y)
    (F : LRVpt.Formula ((WithCoeff p D ⊕ RVBlock n) ⊕ RVBlock (D.m + D.ℓ)))
    (source : LRVpt.Formula (Params p ⊕ RVBlock n))
    (hF : ∀ (u : SortedRV R.M n) (v : SortedRV R.M (D.m + D.ℓ)),
      Holds R.ϖ F (Sum.elim (Sum.elim (Sum.elim b z) u.val) v.val) ↔
        (∃ hx : rvPoint R u ∈ X.carrier,
          let t := (f.map ⟨rvPoint R u, hx⟩).val
          rvUnitBlock R (Fin.append t.1 t.2) = v) ∧
        Holds R.ϖ (pieceTarget D) (Sum.elim (Sum.elim b z) v.val))
    (hs : ∀ u, Holds R.ϖ source (Sum.elim b u) ↔
      ∃ v : SortedRV R.M (D.m + D.ℓ),
        Holds R.ϖ F (Sum.elim (Sum.elim (Sum.elim b z) u) v.val))
    (hY : ∀ v : SortedRV R.M (D.m + D.ℓ),
      Holds R.ϖ (pieceTarget D) (Sum.elim (Sum.elim b z) v.val) →
        ∃ t : Y, rvUnitBlock R (Fin.append t.val.1 t.val.2) = v) :
    ∃ e : {u : SortedRV R.M n // Holds R.ϖ source (Sum.elim b u.val)} ≃
      {v : SortedRV R.M (D.m + D.ℓ) // Holds R.ϖ (pieceTarget D) (Sum.elim (Sum.elim b z) v.val)},
      ∀ (u : SortedRV R.M n) (v : SortedRV R.M (D.m + D.ℓ)),
        Holds R.ϖ F (Sum.elim (Sum.elim (Sum.elim b z) u.val) v.val) ↔
          ∃ hx : Holds R.ϖ source (Sum.elim b u.val), (e ⟨u, hx⟩).val = v := by
  classical
  let RichSource := {u : SortedRV R.M n // Holds R.ϖ source (Sum.elim b u.val)}
  let RichTarget := {v : SortedRV R.M (D.m + D.ℓ) //
    Holds R.ϖ (pieceTarget D) (Sum.elim (Sum.elim b z) v.val)}
  let out (u : RichSource) : RichTarget :=
    let h := (hs u.val.val).mp u.property
    ⟨h.choose, ((hF u.val h.choose).mp h.choose_spec).2⟩
  have hout (u : RichSource) :
      Holds R.ϖ F (Sum.elim (Sum.elim (Sum.elim b z) u.val.val) (out u).val.val) :=
    ((hs u.val.val).mp u.property).choose_spec
  have huniq (u : RichSource) (v : SortedRV R.M (D.m + D.ℓ))
      (h : Holds R.ϖ F (Sum.elim (Sum.elim (Sum.elim b z) u.val.val) v.val)) : (out u).val = v := by
    obtain ⟨⟨h₁, he₁⟩, _⟩ := (hF u.val (out u).val).mp (hout u)
    obtain ⟨⟨h₂, he₂⟩, _⟩ := (hF u.val v).mp h
    exact he₁.symm.trans he₂
  have ho : Function.Bijective out := by
    constructor
    · intro u v he
      obtain ⟨⟨hu, h₁⟩, _⟩ := (hF u.val (out u).val).mp (hout u)
      obtain ⟨⟨hv, h₂⟩, _⟩ := (hF v.val (out v).val).mp (hout v)
      have h := rvUnitBlock_injective R (h₁.trans ((congrArg Subtype.val he).trans h₂.symm))
      apply Subtype.ext
      apply (rvPoint_bijective R).1
      have hh : (⟨rvPoint R u.val, hu⟩ : X) = ⟨rvPoint R v.val, hv⟩ := by
        apply f.bijective.1
        apply Subtype.ext
        apply Prod.ext <;> funext i
        · simpa only [Fin.append_left] using congrFun h (Fin.castAdd D.ℓ i)
        · simpa only [Fin.append_right] using congrFun h (Fin.natAdd D.m i)
      exact congrArg (fun a : X => a.val) hh
    · intro v
      obtain ⟨t, ht⟩ := hY v.val v.property
      obtain ⟨x, hx⟩ := f.bijective.2 t
      obtain ⟨u, hu⟩ := (rvPoint_bijective R).2 x.val
      have hX : rvPoint R u ∈ X.carrier := hu.symm ▸ x.property
      have hneq : (⟨rvPoint R u, hX⟩ : X) = x := Subtype.ext hu
      have hF' : Holds R.ϖ F (Sum.elim (Sum.elim (Sum.elim b z) u.val) v.val) :=
        (hF u v.val).mpr ⟨⟨hX, by rw [hneq, hx]; exact ht⟩, v.property⟩
      let w : RichSource := ⟨u, (hs u.val).mpr ⟨v.val, hF'⟩⟩
      exact ⟨w, Subtype.ext (huniq w v.val hF')⟩
  refine ⟨Equiv.ofBijective out ho, fun u v => ?_⟩
  constructor
  · intro h
    let w : RichSource := ⟨u, (hs u.val).mpr ⟨v, h⟩⟩
    exact ⟨w.property, huniq w v h⟩
  · rintro ⟨hx, h⟩
    change (out ⟨u, hx⟩).val = v at h
    rw [← h]
    exact hout ⟨u, hx⟩

end ProductEquivalence

section LabelWeightRows

open DiamondIntegral.Section3
open SpecialTransformations.Section3

variable {p k l : ℕ} {A : VFCode p 0 k} {T : ResolutionCode p 0 k}

private def rvCodeIndex {n : ℕ} (i : Fin n) : Fin (n * 2) := finProdFinEquiv (i, 0)

private theorem rvNonzeroTupleCode_coord (R : HenRealization) {n : ℕ}
    (u : Fin n → CanonicalRV.RVSort R.M) (i : Fin n)
    (v : (CanonicalRV.RVSort R.M)ˣ) (hv : (u i).val = v.val.val) :
    rvNonzeroTupleCode u (rvCodeIndex i) = v := by
  apply Units.ext
  apply Subtype.ext
  have hne : v.val.val ≠ iRVZero :=
    fun h => Units.ne_zero v (Subtype.ext (h.trans RVOperations.zero_val.symm))
  simp only [rvNonzeroTupleCode, rvCodeIndex, Equiv.symm_apply_apply, Units.val_mk0, hv,
    DiamondIntegral.Section2.nonzeroRVCode, hne, ite_false, ite_true]

private def resolutionWeightRow {d : ℕ} (T : ResolutionCode p 0 k)
    (rows : Fin ((k + T.l) * 2) → Fin d → ℚ) : Fin d → ℚ :=
  ∑ j : Fin (k + 1), Fin.cons (α := fun _ => ℚ) (1 / (T.pres.n : ℚ)) (fun _ : Fin k => 1) j •
    rows (rvCodeIndex (Fin.cons (α := fun _ => Fin (k + T.l)) T.tauIndex (Fin.castAdd T.l) j))

private theorem resolutionWeightRow_eq (R : HenRealization) {d : ℕ}
    (rows : Fin ((k + T.l) * 2) → Fin d → ℚ) (e : Fin d → Γ R.M)
    (source : SortedRV R.M (k + T.l))
    (τ : (CanonicalRV.RVSort R.M)ˣ) (x : Fin k → (CanonicalRV.RVSort R.M)ˣ)
    (hτ : source.val (Sum.inr T.tauIndex) = τ.val.val)
    (hx : ∀ i, source.val (Sum.inr (Fin.castAdd T.l i)) = (x i).val.val)
    (he : rvUnitTupleValues (rvNonzeroTupleCode (rvPoint R source)) =
      fun j => (gammaLinearForm e (rows j)).toMul) :
    (gammaLinearForm e (resolutionWeightRow T rows)).toMul =
      gammaRatPow (rvUnitValueHom τ) (1 / (T.pres.n : ℚ)) * ∏ i, rvUnitValueHom (x i) := by
  rw [resolutionWeightRow, gammaLinearForm_comp]
  change (∏ j, gammaRatPow ((gammaLinearForm e
    (rows (rvCodeIndex (Fin.cons (α := fun _ => Fin (k + T.l)) T.tauIndex (Fin.castAdd T.l) j)))).toMul)
    (Fin.cons (α := fun _ => ℚ) (1 / (T.pres.n : ℚ)) (fun _ : Fin k => 1) j)) = _
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, gammaRatPow_one]
  have h (i : Fin (k + T.l)) (u : (CanonicalRV.RVSort R.M)ˣ)
      (hu : source.val (Sum.inr i) = u.val.val) :
      (gammaLinearForm e (rows (rvCodeIndex i))).toMul = rvUnitValueHom u := by
    rw [← congrFun he (rvCodeIndex i), rvUnitTupleValues, rvNonzeroTupleCode_coord R _ i u hu]
  rw [h _ τ hτ]
  congr 1
  exact Finset.prod_congr rfl fun i _ => h _ _ (hx i)

end LabelWeightRows

section CodedCharts

open DiamondIntegral.Section3
open SpecialTransformations.DefinableGeometry SpecialTransformations.Section3 SpecialTransformations.Section4

variable {p k l : ℕ} {A : VFCode p 0 k} {T : ResolutionCode p 0 k}

private structure CodedLabelPiece (A : VFCode p 0 k) (T : ResolutionCode p 0 k)
    (hm : T.m = A.m + l) (hf : T.form = A.form.relabel
      (Sum.map id (Sum.map id (Fin.cast hm.symm ∘ Fin.castAdd l))))
    (R : HenRealization) (B : LRVpt.Formula (Params p)) (b : Params p → R.M) where
  D : UnifTerm p l
  source : LRVpt.Formula (Params p ⊕ RVBlock (k + T.l))
  graph : LRVpt.Formula (PieceVars T D)
  valid : D.Valid B
  source_qf : source.IsQF
  graph_qf : graph.IsQF
  certificate :
    let C : ClaimCertificateData A (fun _ : Fin 1 => D) :=
      ⟨T, hm, hf, fun _ => source, fun _ => graph⟩
    Holds R.ϖ (C.pieceCert 0) b

private theorem codeLabelProduct
    (hm : T.m = A.m + l) (hf : T.form = A.form.relabel
      (Sum.map id (Sum.map id (Fin.cast hm.symm ∘ Fin.castAdd l))))
    (R : HenRealization) (B : LRVpt.Formula (Params p))
    (b : Params p → R.M) (hb : IsSorted b) (hbB : Holds R.ϖ B b)
    (hbase : (R.S.base : Set R.M) = definableClosure (insert R.ϖ (Set.range b)))
    (P : LabelProduct R.hc R.S (k + T.l))
    (hn : ∀ u : SortedRV R.M (k + T.l), rvPoint R u ∈ P.source.carrier →
      (∀ i, u.val (Sum.inr (Fin.castAdd T.l i)) ≠ iRVZero) ∧
      u.val (Sum.inr T.tauIndex) ≠ iRVZero ∧
      ∀ j, u.val (Sum.inr (extraIndex hm j)) ≠ iRVZero) :
    ∃ (r : ℕ) (C : Fin r → CodedLabelPiece A T hm hf R B b),
      (∀ u : SortedRV R.M (k + T.l), ∀ i, Holds R.ϖ (C i).source (Sum.elim b u.val) →
        rvPoint R u ∈ P.source.carrier) ∧
      ∀ u : SortedRV R.M (k + T.l), rvPoint R u ∈ P.source.carrier ↔
        ∃! i, Holds R.ϖ (C i).source (Sum.elim b u.val) := by
  classical
  obtain ⟨r, d, nf, c, t, rows, hc, ht, hpart, hsub, hrows⟩ :=
    gammaGround_map_rational_forms R.S P.free P.valueMap
  obtain ⟨V, hVq, hVvalid, hV⟩ := exists_residue_formula R B b hbB hbase P.residue P.residueValues
  choose C hCq hCvalid hC using fun i => exists_coefficient_formula R b hbase (c i) (hc i)
  obtain ⟨F, hFq, hF⟩ := exists_product_graph_formula R b hbase P.bijection.map
  let D (i : Fin r) : UnifTerm p l :=
    ⟨P.m, V, P.ℓ, d i, C i, nf i, resolutionWeightRow T (rows i),
      fun j => rows i (rvCodeIndex (extraIndex hm j))⟩
  let z (i : Fin r) : Fin (D i).r ⊕ Fin 0 → R.M := Sum.elim (c i) Fin.elim0
  have hz (i : Fin r) : IsSorted (z i) := ⟨fun j => (hc i j).2.1, fun j => j.elim0⟩
  have hz' (i : Fin r) : Holds R.ϖ (D i).c (Sum.elim b (z i)) := (hC i _).mpr rfl
  have hc' (i : Fin r) : DefinesNonzeroVF R.ϖ (D i).c b := hCvalid i R.M R.ϖ R.models_ACVFpt b
  have hD (i : Fin r) : (D i).Valid B :=
    ⟨hVq, hCq i, fun K _ pt hK => ⟨hVvalid K pt hK, fun a _ _ => hCvalid i K pt hK a⟩⟩
  let graph (i : Fin r) := restrictProductGraph (D i) F
  choose source hSq hS using fun i =>
    exists_piece_source R (D i) (graph i) b (z i) (hz i) (hc' i) (hz' i)
  let e (i : Fin r) (j : Fin (d i)) := DiamondIntegral.Section2.rvFiniteValue (t i j)
  have hVal (v : Fin P.m → (CanonicalRV.RVSort R.M)ˣ) :
      Holds R.ϖ V (Sum.elim b (rvUnitBlock R v).val) ↔ v ∈ P.residue.carrier := by
    rw [hV]
    have hne (j : Fin P.m) : (rvUnitBlock R v).val (Sum.inr j) ≠ iRVZero :=
      fun h => Units.ne_zero (v j) (Subtype.ext (h.trans RVOperations.zero_val.symm))
    have he (h : ∀ j, (rvUnitBlock R v).val (Sum.inr j) ≠ iRVZero) :
        rvPointUnits R (rvUnitBlock R v) h = v := by
      funext j
      exact Units.ext rfl
    exact ⟨fun ⟨h, hv⟩ => he h ▸ hv, fun hv => ⟨hne, (he hne).symm ▸ hv⟩⟩
  let inFree (i : Fin r) (t : Fin P.ℓ → (CanonicalRV.RVSort R.M)ˣ) : Prop :=
    Fin.append (rvUnitTupleValues t) (e i) ∈ (nf i).evalGamma
  have htarget (i : Fin r) (v : Fin P.m → (CanonicalRV.RVSort R.M)ˣ)
      (w : Fin P.ℓ → (CanonicalRV.RVSort R.M)ˣ) :
      Holds R.ϖ (pieceTarget (D i)) (Sum.elim (Sum.elim b (z i)) (rvUnitBlock R (Fin.append v w)).val) ↔
        v ∈ P.residue.carrier ∧ inFree i w :=
    (holds_pieceTarget_units R (D i) b (z i) (t i) (ht i) v w).trans (and_congr_left' (hVal v))
  have hGraph (i : Fin r) (a : SortedRV R.M (k + T.l)) (w : SortedRV R.M (P.m + P.ℓ)) :
      Holds R.ϖ (graph i) (Sum.elim (Sum.elim (Sum.elim b (z i)) a.val) w.val) ↔
        (∃ ha : rvPoint R a ∈ P.source.carrier,
          let v := (P.bijection.map ⟨rvPoint R a, ha⟩).val
          rvUnitBlock R (Fin.append v.1 v.2) = w) ∧
        Holds R.ϖ (pieceTarget (D i)) (Sum.elim (Sum.elim b (z i)) w.val) :=
    (holds_restrictProductGraph R.ϖ (D i) F _ _ _).trans (and_congr_left' (hF a w))
  have hSource (i : Fin r) (a : SortedRV R.M (k + T.l)) :
      Holds R.ϖ (source i) (Sum.elim b a.val) ↔
        ∃ ha : rvPoint R a ∈ P.source.carrier, inFree i (P.bijection.map ⟨rvPoint R a, ha⟩).val.2 := by
    rw [hS]
    constructor
    · rintro ⟨w, hw⟩
      obtain ⟨⟨ha, he⟩, ht'⟩ := (hGraph i a w).mp hw
      exact ⟨ha, ((htarget i _ _).mp (he.symm ▸ ht')).2⟩
    · rintro ⟨ha, ht'⟩
      let w := P.bijection.map ⟨rvPoint R a, ha⟩
      exact ⟨rvUnitBlock R (Fin.append w.val.1 w.val.2), (hGraph i _ _).mpr
        ⟨⟨ha, rfl⟩, (htarget i _ _).mpr ⟨w.property.1, ht'⟩⟩⟩
  have hcert (i : Fin r) :
      let C' : ClaimCertificateData A (fun _ : Fin 1 => D i) :=
        ⟨T, hm, hf, fun _ => source i, fun _ => graph i⟩
      Holds R.ϖ (C'.pieceCert 0) b := by
    let C' : ClaimCertificateData A (fun _ : Fin 1 => D i) :=
      ⟨T, hm, hf, fun _ => source i, fun _ => graph i⟩
    obtain ⟨equiv, hequiv⟩ := exists_piece_equivalence R (D i) b (z i)
      P.bijection (graph i) (source i) (hGraph i) (hS i) (by
        intro w hw
        obtain ⟨v, t', hw'⟩ := pieceTarget_exists_units R (D i) B (hD i) b hb (z i) w hw
        obtain ⟨hres, hΓ⟩ := (htarget i v t').mp (hw' ▸ hw)
        exact ⟨⟨(v, t'), hres, hsub i _ hΓ⟩, hw'.symm⟩)
    have hrelabel (u : SortedRV R.M (k + T.l)) :
        Holds R.ϖ (C'.coefficientSource 0) (Sum.elim (Sum.elim b (z i)) u.val) ↔
          Holds R.ϖ (source i) (Sum.elim b u.val) := by
      simp only [ClaimCertificateData.coefficientSource, C', holds_relabel',
        Sum.elim_comp_map, Sum.elim_comp_inl, Function.comp_id]
    let equiv' := (Equiv.subtypeEquivProp (funext fun u => propext (hrelabel u))).trans equiv
    apply holds_pieceCert_of_equiv C' 0 R b (z i) (hz i) (hc' i) (hz' i)
      (residueFibreCert_of_valid R b hb B (D i) (hD i)) equiv'
    · intro u v
      exact (hequiv u v).trans ⟨fun ⟨h, he⟩ => ⟨(hrelabel u).mpr h, he⟩,
        fun ⟨h, he⟩ => ⟨(hrelabel u).mp h, he⟩⟩
    · intro u v h
      obtain ⟨⟨hu, hv⟩, ht'⟩ := (hGraph i u v).mp h
      let w := P.bijection.map ⟨rvPoint R u, hu⟩
      have hfr := ((htarget i _ _).mp (hv.symm ▸ ht')).2
      have hvals := (P.values_eq ⟨rvPoint R u, hu⟩).trans
        (hrows i ⟨rvUnitTupleValues w.val.2, w.property.2⟩ hfr)
      obtain ⟨hX, hTau, hG⟩ := hn u hu
      let unit (j : Fin (k + T.l)) (hj : u.val (Sum.inr j) ≠ iRVZero) :
          (CanonicalRV.RVSort R.M)ˣ := Units.mk0 (rvPoint R u j)
        (fun h => hj ((congrArg Subtype.val h).trans RVOperations.zero_val))
      have hweight := holds_pieceWeight_of_values R hm (D i) b (z i) u w.val.1 w.val.2
        (t i) (ht i) (unit _ hTau) (fun j => unit _ (hX j)) (fun j => unit _ (hG j))
        rfl (fun _ => rfl) (fun _ => rfl)
        (resolutionWeightRow_eq R (rows i) _ u _ _ rfl (fun _ => rfl) hvals) (by
          intro j
          change (gammaLinearForm _ (rows i (rvCodeIndex (extraIndex hm j)))).toMul = _
          rw [← congrFun hvals (rvCodeIndex (extraIndex hm j)), rvUnitTupleValues,
            rvNonzeroTupleCode_coord R _ _ (unit _ (hG j)) rfl])
      exact hv ▸ hweight
  let out (i : Fin r) : CodedLabelPiece A T hm hf R B b :=
    ⟨D i, source i, graph i, hD i, hSq i,
      (isQF_relabel hFq _).inf (isQF_relabel (pieceTarget_isQF _ hVq) _), hcert i⟩
  refine ⟨r, out, fun u i hu => ((hSource i u).mp hu).choose, fun u => ?_⟩
  constructor
  · intro hu
    let w := P.bijection.map ⟨rvPoint R u, hu⟩
    obtain ⟨i, hi, huni⟩ := (hpart (rvUnitTupleValues w.val.2)).mp w.property.2
    refine ⟨i, (hSource i u).mpr ⟨hu, hi⟩, fun j hj => ?_⟩
    exact huni j ((hSource j u).mp hj).choose_spec
  · rintro ⟨i, hi, _⟩
    exact ((hSource i u).mp hi).choose

end CodedCharts

section ClaimProof

open DiamondIntegral.Section3
open SpecialTransformations.DefinableGeometry SpecialTransformations.Section3 SpecialTransformations.Section4

private theorem resolution_form_of_augmentedCode {p k l : ℕ} {A : VFCode p 0 k}
    {ψ : LRVpt.Formula (VFVars p k (A.m + l))} {T : ResolutionCode p 0 k}
    (he : T.vfCode = augmentedVFCode A ψ) (hm : T.m = A.m + l) :
    T.form = A.form.relabel (Sum.map id (Sum.map id (Fin.cast hm.symm ∘ Fin.castAdd l))) := by
  rcases T with ⟨m, dom, form, pres, n, chain, labels⟩
  change VFCode.mk m dom form = VFCode.mk (A.m + l) ψ (A.form.relabel (oldVars A)) at he
  cases he
  rfl

/-- The coded ambient partition, product bijections, and weight equations for the Claim. -/
theorem claim42RVDecomposition : Claim42RVDecomposition := by
  intro p k l B A G hU R b hb hbB hbase ψ T he _ _ hψ hLift hContr
  obtain ⟨U, hU'⟩ := hContr
  have hm : T.m = A.m + l := congrArg VFCode.m he
  have hf := resolution_form_of_augmentedCode he hm
  have hdom (v : VFVars p k (A.m + l) → R.M) :=
    (resolution_dom_of_augmentedCode he hm R.ϖ v).trans (hψ v)
  have hG := (hU.2.2.2 R.M R.ϖ R.models_ACVFpt).2 b hb hbB
  let Γbase := R.S.toGammaGroundContext.base
  let allRV := GammaGroundDefSet.univ R.hc Γbase (rawRVSpace (M := R.M) (k + T.l))
  let pull := gammaGroundRVSelectCoordinates (Fin.cast hU'.arity) allRV
  let X := pull.preimage U.underlying.domain
  have hX (u : Fin (k + T.l) → CanonicalRV.RVSort R.M) :
      u ∈ X.carrier ↔ Holds R.ϖ T.contraction.dom (Sum.elim b (rvValues u)) := by
    have he' (a : allRV) : (pull a).val = a.val ∘ Fin.cast hU'.arity := rfl
    refine Iff.trans ?_ (hU'.dom u)
    constructor
    · rintro ⟨a, ha, hd⟩
      rw [he', ha] at hd
      exact hd
    · intro hd
      exact ⟨⟨u, Set.mem_univ _⟩, rfl, hd⟩
  obtain ⟨r, P, hsub, hP⟩ := exists_label_products R.S X
  choose q C hCsub hC using fun i => codeLabelProduct (A := A) hm hf R B b hb hbB hbase (P i)
    (fun u hu => contraction_selected_nonzero R b hm G hLift hdom hG (rvPoint R u)
      ((hX _).mp (hsub i hu)))
  let J := Σ i : Fin r, Fin (q i)
  let e := (Fintype.equivFin J).symm
  let piece (j : Fin (Fintype.card J)) := C (e j).1 (e j).2
  let D (j : Fin (Fintype.card J)) := (piece j).D
  let cert : ClaimCertificateData A D :=
    ⟨T, hm, hf, fun j => (piece j).source, fun j => (piece j).graph⟩
  have hlabel (u : SortedRV R.M (k + T.l)) :
      Holds R.ϖ cert.labelFormula (Sum.elim b u.val) ↔ rvPoint R u ∈ X.carrier := by
    rw [hX]
    change Holds R.ϖ (T.contraction.dom.relabel (Sum.map id Sum.inr)) _ ↔ _
    rw [holds_relabel', Sum.elim_comp_map, Function.comp_id]
    rfl
  have hpartition : Holds R.ϖ (rvPartitionCert cert.labelFormula cert.source) b := by
    apply holds_rvPartitionCert_of_partition
    · intro u
      rw [hlabel]
      constructor
      · intro hu
        obtain ⟨i, hi, hui⟩ := (hP _).mp hu
        obtain ⟨j, hj, huj⟩ := (hC i u).mp hi
        let a : J := ⟨i, j⟩
        refine ⟨e.symm a, ?_, ?_⟩
        · change Holds R.ϖ (C (e (e.symm a)).1 (e (e.symm a)).2).source _
          rw [e.apply_symm_apply]
          exact hj
        · intro b' hb'
          change Holds R.ϖ (C (e b').1 (e b').2).source (Sum.elim b u.val) at hb'
          have hfirst : (e b').1 = i := hui _ (hCsub _ u _ hb')
          have hEq : e b' = a := by
            revert hb' hfirst
            rcases e b' with ⟨i', j'⟩
            intro h hfirst
            change i' = i at hfirst
            subst i'
            exact congrArg (Sigma.mk i) (huj j' h)
          exact e.injective (hEq.trans (e.apply_symm_apply a).symm)
      · rintro ⟨i, hi, _⟩
        exact hsub (e i).1 (hCsub (e i).1 u (e i).2 hi)
    · intro u i hi
      exact (hlabel u).mpr (hsub (e i).1 (hCsub (e i).1 u (e i).2 hi))
  have hParts (i : Fin (Fintype.card J)) : Holds R.ϖ (cert.pieceCert i) b :=
    (piece i).certificate
  exact ⟨_, D, cert, rfl, fun i => (piece i).valid, fun i => (piece i).source_qf,
    fun i => (piece i).graph_qf, hpartition, hParts⟩

/-- The Claim in the proof of Theorem 4.2. -/
theorem claim42 : Claim42 := claim42_of_rv_decomposition claim42RVDecomposition

end ClaimProof

end SpecializingHK.PaperII.Section4
