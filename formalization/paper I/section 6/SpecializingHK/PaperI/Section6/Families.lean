import SpecializingHK.PaperI.Section6.LocalFields
import SpecializingHK.PaperI.Section6.RootBridge
import SpecializingHK.PaperI.Section6.Base
import SpecializingHK.PaperI.Section4.Jacobian
import SpecializingHK.PaperI.Section4.PointedBase
import SpecializingHK.PaperI.Section2.BaseExtension

/-!
# Paper I, §6: families over a number-field base

The root is the first VF parameter. Theorems for the family over the root formula conjoined
with `C` give the corresponding specialization theorems over `C` in rooted local fields.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language MeasureTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section4
open DiamondIntegral.Section2 (VF Mixed vfDimension)
open DiamondIntegral.Section3

namespace SpecializingHK.PaperI.Section6

open Section2 Section4

variable {p q k : ℕ}

/-- One cutoff `N` serves every member of `𝔏_E` with residue characteristic greater than `N`,
including all choices of distinguished point and root. In characteristic zero this includes all
embeddings of the number field given by the chosen roots. -/
def EventuallyOnRoots (P : Polynomial ℤ) (C : LRVpt.Formula (Params (p + 1) q))
    (Q : LocalProperty (p + 1) q) : Prop :=
  ∃ N : ℕ, ∀ T : RootedLocalField P, N < T.toPointedLocalField.p →
    ∀ (b : Fin p → T.toPointedLocalField.carrier) (t : Fin q → T.toPointedLocalField.RV),
      let L := T.toPointedLocalField
      let u := Fin.cons T.theta b
      L.HoldsAt C u t → Q L u t

/-- The Section 4 cutoff over `B_C` is equivalent to the cutoff over `C` on rooted fields,
with the same witness in each direction. -/
theorem eventuallyOnRoots_iff {P : Polynomial ℤ} {C : LRVpt.Formula (Params (p + 1) q)}
    {Q : LocalProperty (p + 1) q} :
    EventuallyOnRoots P C Q ↔
      ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p →
        ∀ (u : Fin (p + 1) → L.carrier) (t : Fin q → L.RV),
          L.HoldsAt (familyBaseE P C) u t → Q L u t := by
  constructor
  · rintro ⟨N, h⟩
    refine ⟨N, fun L hp u t hu => ?_⟩
    rw [← Fin.cons_self_tail u] at hu ⊢
    obtain ⟨hy, hC⟩ := (holdsAt_familyBaseE_iff L P C (u 0) (Fin.tail u) t).mp hu
    exact h ⟨L, u 0, hy⟩ hp (Fin.tail u) t hC
  · rintro ⟨N, h⟩
    exact ⟨N, fun T hp b t hC => h T.toPointedLocalField hp _ t
      ((holdsAt_familyBaseE_iff _ P C T.theta b t).mpr ⟨T.root_eq, hC⟩)⟩

/-- The property `Q` holds on every sorted fibre of `C` at every root in the pointed structure. -/
def OnRootFibres {M : Type} [LRV.Structure M] (ϖ : M) (P : Polynomial ℤ)
    (C : LRVpt.Formula (Params (p + 1) q)) (Q : (Params (p + 1) q → M) → Prop) : Prop :=
  ∀ (y : M), IsRootAt ϖ P y → ∀ s : Params p q → M, IsSorted s →
    Holds ϖ C (pack y s) → Q (pack y s)

/-- Any root of `P` in the pointed structure belongs to the `VF` sort. -/
theorem isVF_of_isRootAt {M : Type} [LRV.Structure M] {ϖ : M} {P : Polynomial ℤ}
    {y : M} (hy : IsRootAt ϖ P y) : iVF y := by
  rw [IsRootAt, Holds, rootFormula, Formula.realize_relabel] at hy
  change (_ ⊓ _ : LRVpt.Formula (Fin 1)).Realize (M := Pointed M ϖ) _ at hy
  have hv := (Formula.realize_inf.mp hy).1
  exact (Formula.realize_rel₁ (L := LRVpt) (M := Pointed M ϖ) (R := Sum.inl Rel.memVF)
    (t := .var 0) (v := ![y] ∘ fun _ => 0)).mp hv

private theorem pack_head_tail {M : Type} (a : Params (p + 1) q → M) :
    pack (a (Sum.inl 0)) (a ∘ Sum.map Fin.succ id) = a := by
  funext i
  rcases i with i | i
  · exact Fin.cases rfl (fun _ => rfl) i
  · rfl

/-- In one pointed structure, quantifying over roots and sorted tails is equivalent to
quantifying over sorted assignments satisfying `B_C`. -/
theorem onRootFibres_iff {M : Type} [LRV.Structure M] {ϖ : M} {P : Polynomial ℤ}
    {C : LRVpt.Formula (Params (p + 1) q)} {Q : (Params (p + 1) q → M) → Prop} :
    OnRootFibres ϖ P C Q ↔
      ∀ a : Params (p + 1) q → M, IsSorted a → Holds ϖ (familyBaseE P C) a → Q a := by
  constructor
  · intro h a ha hB
    rw [← pack_head_tail a] at ha hB ⊢
    obtain ⟨hy, hC⟩ := (holds_familyBaseE_pack_iff ϖ P C _ _).mp hB
    exact h _ hy _ ((isSorted_pack_iff _ _).mp ha).2 hC
  · intro h y hy s hs hC
    exact h _ ((isSorted_pack_iff y s).mpr ⟨isVF_of_isRootAt hy, hs⟩)
      ((holds_familyBaseE_pack_iff ϖ P C y s).mpr ⟨hy, hC⟩)

private theorem isSorted_coe_iff {M : Type} [LRV.Structure M] (S : LRV.Substructure M)
    (a : Params p q → S) : IsSorted (Subtype.val ∘ a) ↔ IsSorted a := by
  have hrel (r : LRV.Relations 1) (z : S) :
      Structure.RelMap r ![(z : M)] ↔ Structure.RelMap r ![z] := by
    have he : S.subtype ∘ ![z] = ![(z : M)] :=
      funext fun i => Fin.eq_zero i ▸ rfl
    rw [← he]
    exact S.subtype.map_rel r ![z]
  exact and_congr (forall_congr' fun i => hrel Rel.memVF (a (Sum.inl i)))
    (forall_congr' fun j => hrel Rel.memRV (a (Sum.inr j)))

/-- The hypothesis over the roots and fibres in every henselian base is equivalent to
Section 4's hypothesis over ambient assignments lying in those bases and satisfying `B_C`.
The codes are read in the ambient structure at the image of the packed assignment. -/
theorem onRootFibres_realization_iff {P : Polynomial ℤ}
    {C : LRVpt.Formula (Params (p + 1) q)} (hC : C.IsQF)
    {Q : (R : HenRealization) → (Params (p + 1) q → R.M) → Prop} :
    (∀ R : HenRealization, OnRootFibres R.basePt P C (fun a => Q R (Subtype.val ∘ a))) ↔
      ∀ (R : HenRealization) (a : Params (p + 1) q → R.M),
        IsSorted a → (∀ i, a i ∈ R.S.base) → Holds R.ϖ (familyBaseE P C) a → Q R a := by
  have hB := familyBaseE_isQF P hC
  constructor
  · intro h R a ha hmem haB
    let s : Params (p + 1) q → R.base := fun i => ⟨a i, hmem i⟩
    exact onRootFibres_iff.mp (h R) s ((isSorted_coe_iff R.S.base s).mp ha)
      ((holds_substructure_iff_of_isQF R.S.base R.mem hB s).mpr haB)
  · intro h R
    refine (onRootFibres_iff (Q := fun a => Q R (Subtype.val ∘ a))).mpr ?_
    intro s hs hsB
    exact h R (Subtype.val ∘ s) ((isSorted_coe_iff R.S.base s).mpr hs)
      (fun i => (s i).property) ((holds_substructure_iff_of_isQF R.S.base R.mem hB s).mp hsB)

variable (P : Polynomial ℤ) (C : LRVpt.Formula (Params (p + 1) q))

/-- Universally close the sorted tail of a family implication to transfer it between roots. -/
private theorem onRootFibres_of_fixed_root (hP : Irreducible (polyQ P))
    {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {ϖ θ : M}
    (hM : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ P θ)
    (φ : LRVpt.Formula (Params (p + 1) q))
    (h : ∀ s : Params p q → M, IsSorted s → Holds ϖ C (pack θ s) → Holds ϖ φ (pack θ s)) :
    OnRootFibres ϖ P C (Holds ϖ φ) := by
  let f : Params (p + 1) q → Fin 1 ⊕ Params p q :=
    Sum.elim (Fin.cases (Sum.inl 0) (Sum.inr ∘ Sum.inl)) (Sum.inr ∘ Sum.inr)
  let ψ := (((familyBase C).imp φ).relabel f).iAlls (Params p q)
  have hψ (y : M) : Holds ϖ ψ ![y] ↔
      ∀ s : Params p q → M, Holds ϖ (familyBase C) (pack y s) → Holds ϖ φ (pack y s) := by
    have hpack (s : Params p q → M) : Sum.elim ![y] s ∘ f = pack y s := by
      funext i
      rcases i with i | i
      · exact Fin.cases rfl (fun _ => rfl) i
      · rfl
    simp only [ψ, Holds, Formula.realize_iAlls, Formula.realize_relabel, hpack, Formula.realize_imp]
    rfl
  have hθψ := (hψ θ).mpr fun s hsB => by
    obtain ⟨hs, hsC⟩ := (holds_familyBase C _).mp hsB
    exact h s ((isSorted_pack_iff θ s).mp hs).2 hsC
  intro y hy s hs hsC
  have := valuedField_of_acvf (M := M)
  have hyψ := (holds_iff_of_root P hP hM hM ((isRootAt_iff_isVFRoot ϖ P θ).mp hθ)
    ((isRootAt_iff_isVFRoot ϖ P y).mp hy) ψ).mp hθψ
  exact (hψ y).mp hyψ s ((holds_familyBase C _).mpr
    ⟨(isSorted_pack_iff y s).mpr ⟨isVF_of_isRootAt hy, hs⟩, hsC⟩)

/-- **Theorem 6.3 (1).** Congruence of the realizing RV classes modulo `μI_sp` at every root and
fibre in every henselian realization gives eventual equality of their evaluations. -/
theorem theorem_6_3_1 (hC : C.IsQF) (U V : RVCode (p + 1) q k) (hU : U.IsQF) (hV : V.IsQF)
    (h : ∀ R : HenRealization, OnRootFibres R.basePt P C fun s =>
      let a := Subtype.val ∘ s
      ∃ U' V' : RVCode.Obj R k, U.Realizes R a U' ∧ V.Realizes R a V' ∧
        gammaGroundMeasuredRVFixedSpecialCongruence R.S.toGammaGroundContext R.hc k
          (gammaGroundMeasuredRVClass U') (gammaGroundMeasuredRVClass V')) :
    EventuallyOnRoots P C (fun L u t => U.evL L u t = V.evL L u t) :=
  eventuallyOnRoots_iff.mpr
    (ev_isp _ (familyBaseE_isQF P hC) U V hU hV ((onRootFibres_realization_iff hC).mp h))

/-- **Theorem 6.3 (2).** The measured integral relation at every root and fibre in every
henselian realization gives eventual equality of VF volume and RV evaluation. -/
theorem theorem_6_3_2 (hC : C.IsQF) (A : VFCode (p + 1) q k) (U : RVCode (p + 1) q k)
    (hA : A.IsQF) (hU : U.IsQF)
    (h : ∀ R : HenRealization, OnRootFibres R.basePt P C fun s =>
      let a := Subtype.val ∘ s
      ∃ (A' : VFCode.Obj R k) (U' : RVCode.Obj R k),
        A.Realizes R a A' ∧ U.Realizes R a U' ∧ IntegralEq R A' U') :
    EventuallyOnRoots P C (fun L u t => A.volL L u t = U.evL L u t) :=
  eventuallyOnRoots_iff.mpr
    (vol_ev _ (familyBaseE_isQF P hC) A U hA hU ((onRootFibres_realization_iff hC).mp h))

/-- **Theorem 6.3 (3).** Equality of measured VF semiring classes at every root and fibre in
every henselian realization gives eventual equality of volumes. As in Section 4, measured
isomorphism is sufficient because it implies equality of these classes. -/
theorem theorem_6_3_3 (hC : C.IsQF) (A D : VFCode (p + 1) q k) (hA : A.IsQF) (hD : D.IsQF)
    (h : ∀ R : HenRealization, OnRootFibres R.basePt P C fun s =>
      let a := Subtype.val ∘ s
      ∃ A' D' : VFCode.Obj R k, A.Realizes R a A' ∧ D.Realizes R a D' ∧
        gammaGroundMeasuredVFSemiringClass R.S.toGammaGroundContext R.hc R.hv A' =
          gammaGroundMeasuredVFSemiringClass R.S.toGammaGroundContext R.hc R.hv D') :
    EventuallyOnRoots P C (fun L u t => A.volL L u t = D.volL L u t) :=
  eventuallyOnRoots_iff.mpr (change_of_variables _ (familyBaseE_isQF P hC) A D hA hD
    ((onRootFibres_realization_iff hC).mp h))

/-- **Theorem 6.3 (4), all-roots form.** A VF dimension bound at every root and fibre in a
single pointed ACVF model gives eventual Haar-nullity of the local fibres. -/
theorem theorem_6_3_4_allRoots (hC : C.IsQF) {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G] {ϖ : M}
    (hM : ModelsTheory ϖ ACVFpt)
    (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    (X : LRVpt.Formula (Params (p + 1) q ⊕ Params k 0)) (hX : X.IsQF)
    (h : OnRootFibres ϖ P C fun a =>
      vfDimension {x : Mixed M k 0 |
        Holds ϖ X (Sum.elim a (Sum.elim (fun i => (x.1 i).val) Fin.elim0))} < (k : WithBot ℕ)) :
    EventuallyOnRoots P C (fun L u t =>
      haarPi L.carrier k {x | L.HoldsAt₂ X u t x Fin.elim0} = 0) :=
  eventuallyOnRoots_iff.mpr
    (null_sets_single_model hM hv _ (familyBaseE_isQF P hC) X hX (onRootFibres_iff.mp h))

/-- **Theorem 6.3 (4).** “If `X ⊆ C × VF^k` is a definable family of sets with
`dim_VF(X_c) < k` for all `c ∈ C`,” the local fibres are eventually Haar-null. Here `C` is read
at the fixed root `θ`. Lemma 6.1 moves the fixed-root hypothesis to every root by root-type
transfer of the first-order dimension bound. -/
theorem theorem_6_3_4 (hP : Irreducible (polyQ P)) (hC : C.IsQF)
    {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G] {ϖ θ : M}
    (hM : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ P θ)
    (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    (X : LRVpt.Formula (Params (p + 1) q ⊕ Params k 0)) (hX : X.IsQF)
    (h : ∀ s : Params p q → M, IsSorted s → Holds ϖ C (pack θ s) →
      vfDimension {x : Mixed M k 0 |
        Holds ϖ X (Sum.elim (pack θ s) (Sum.elim (fun i => (x.1 i).val) Fin.elim0))} <
        (k : WithBot ℕ)) :
    EventuallyOnRoots P C (fun L u t =>
      haarPi L.carrier k {x | L.HoldsAt₂ X u t x Fin.elim0} = 0) := by
  have hdim_iff (a : Params (p + 1) q → M) :
      Holds ϖ (∼ (hasFibrePolydisc X)) a ↔
        vfDimension {x : Mixed M k 0 |
          Holds ϖ X (Sum.elim a (Sum.elim (fun i => (x.1 i).val) Fin.elim0))} <
          (k : WithBot ℕ) := by
    have hempty (x : Mixed M k 0) :
        (fun j : Fin 0 => (x.2 j).val) = (Fin.elim0 : Fin 0 → M) := Subsingleton.elim _ _
    simpa only [hempty] using holds_noFibrePolydisc hv X a
  have hdim := onRootFibres_of_fixed_root P C hP hM hθ (∼ (hasFibrePolydisc X)) (fun s hs hsC =>
    (hdim_iff (pack θ s)).mpr (h s hs hsC))
  apply theorem_6_3_4_allRoots P C hC hM hv X hX
  intro y hy s hs hsC
  exact (hdim_iff (pack y s)).mp (hdim y hy s hs hsC)

/-- **The Jacobian sentence after Corollary 4.15 over `C`.** The realizing Jacobian data at every
root and fibre in every henselian realization give the eventual pointwise law on the complement
of the exceptional set and Haar-nullity of each exceptional VF fibre. -/
theorem theorem_6_3_jacobian (hC : C.IsQF) (A D : VFCode (p + 1) q k) (hA : A.IsQF) (hD : D.IsQF)
    (J : JacobianCode (p + 1) q k A.m D.m) (hJ : J.IsQF)
    (h : ∀ R : HenRealization, OnRootFibres R.basePt P C fun a =>
      J.Realizes (A := A) (A₂ := D) R (Subtype.val ∘ a)) :
    EventuallyOnRoots P C (fun L u t =>
      J.PointwiseL (A := A) (A₂ := D) L u t ∧
        ∀ r : Fin A.m → L.RV, haarPi L.carrier k {x | L.HoldsAt₂ J.exceptional u t x r} = 0) :=
  eventuallyOnRoots_iff.mpr (change_of_variables_jacobian _ (familyBaseE_isQF P hC)
    A D hA hD J hJ ((onRootFibres_realization_iff hC).mp h))

/-- **The Jacobian sentence, single-model all-roots form.** The pointwise model hypothesis at
every root and fibre in one pointed ACVF model gives the eventual pointwise law and exceptional
Haar-nullity on rooted local fields. -/
theorem theorem_6_3_jacobian_single_model_allRoots (hC : C.IsQF)
    {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G] {ϖ : M}
    (hM : ModelsTheory ϖ ACVFpt)
    (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    (A D : VFCode (p + 1) q k) (hA : A.IsQF) (hD : D.IsQF)
    (J : JacobianCode (p + 1) q k A.m D.m) (hJ : J.IsQF)
    (h : OnRootFibres ϖ P C (J.PointwiseM (A := A) (A₂ := D) ϖ)) :
    EventuallyOnRoots P C (fun L u t =>
      J.PointwiseL (A := A) (A₂ := D) L u t ∧
        ∀ r : Fin A.m → L.RV, haarPi L.carrier k {x | L.HoldsAt₂ J.exceptional u t x r} = 0) :=
  eventuallyOnRoots_iff.mpr (change_of_variables_jacobian_single_model hM hv _
    (familyBaseE_isQF P hC) A D hA hD J hJ (onRootFibres_iff.mp h))

/-- **The Jacobian sentence after Corollary 4.15 over `C`, single-model form.** The paper takes
“the Jacobian `J_b = jcb_VF F_b` in `𝕌`, and a definable family of sets `X_b ⊆ A_b` of
`VF`-dimension less than `k` outside which `F_b` and `J_b` are defined, `J_b` does not vanish and
(2.1) holds” to be given by formulas. Here `PointwiseM` is checked for each `c ∈ C` at the fixed
root `θ`. Lemma 6.1 moves the first-order certificate and exceptional dimension bound to every
root by root-type transfer, yielding the eventual local Jacobian law and exceptional Haar-nullity. -/
theorem theorem_6_3_jacobian_single_model (hP : Irreducible (polyQ P)) (hC : C.IsQF)
    {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G] {ϖ θ : M}
    (hM : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ P θ)
    (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    (A D : VFCode (p + 1) q k) (hA : A.IsQF) (hD : D.IsQF)
    (J : JacobianCode (p + 1) q k A.m D.m) (hJ : J.IsQF)
    (h : ∀ s : Params p q → M, IsSorted s → Holds ϖ C (pack θ s) →
      J.PointwiseM (A := A) (A₂ := D) ϖ (pack θ s)) :
    EventuallyOnRoots P C (fun L u t =>
      J.PointwiseL (A := A) (A₂ := D) L u t ∧
        ∀ r : Fin A.m → L.RV, haarPi L.carrier k {x | L.HoldsAt₂ J.exceptional u t x r} = 0) := by
  have hcert := onRootFibres_of_fixed_root P C hP hM hθ
    (J.pointwiseCert (A := A) (A₂ := D) ⊓ ∼ (hasFibrePolydisc J.exceptional)) (fun s hs hsC => by
      have hh := h s hs hsC
      exact Formula.realize_inf.mpr ⟨J.pointwiseCert_of_pointwiseM ϖ (pack θ s) hh,
        (holds_noFibrePolydisc hv J.exceptional (pack θ s)).mpr hh.2.1⟩)
  exact eventuallyOnRoots_iff.mpr (change_of_variables_jacobian_single_model_of_cert hM hv _
    (familyBaseE_isQF P hC) A D hA hD J hJ (onRootFibres_iff.mp hcert))

/-- **The Jacobian sentence, almost-everywhere form.** The eventual pointwise Jacobian law
and exceptional Haar-nullity imply the eventual weight identity on each source VF fibre.
Both rooted Jacobian theorems supply this local hypothesis. -/
theorem theorem_6_3_jacobian_weight_ae (A D : VFCode (p + 1) q k) (hA : A.IsQF)
    (J : JacobianCode (p + 1) q k A.m D.m)
    (h : EventuallyOnRoots P C fun L u t =>
      J.PointwiseL (A := A) (A₂ := D) L u t ∧
        ∀ r : Fin A.m → L.RV, haarPi L.carrier k {x | L.HoldsAt₂ J.exceptional u t x r} = 0) :
    EventuallyOnRoots P C (fun L u t =>
      ∀ r : Fin A.m → L.RV,
        ∀ᵐ x ∂((haarPi L.carrier k).restrict (A.fibreL L u t r)),
          qpowQ L.carrier (A.formL L u t x r) =
            qpowQ L.carrier (D.formL L u t (J.mapL L u t x r).1 (J.mapL L u t x r).2) *
              qpowQ L.carrier ((ordZ L.carrier (J.jacobianL L u t x r) : ℚ) : WithTop ℚ)) :=
  eventuallyOnRoots_iff.mpr (change_of_variables_jacobian_weight_ae _ A D hA J
    (eventuallyOnRoots_iff.mp h))

/-! ## Checking the relations over smaller bases -/

/-- At every root and fibre in a henselian realization, the relation is witnessed over some
paper base contained in the realization's base in the same ambient model. -/
def OnRootFibresOverBases (P : Polynomial ℤ) (C : LRVpt.Formula (Params (p + 1) q))
    (Q : (R : HenRealization) → PaperBase R.M → (Params (p + 1) q → R.M) → Prop) : Prop :=
  ∀ R : HenRealization, OnRootFibres R.basePt P C fun a =>
    ∃ S' : PaperBase R.M, S'.base ≤ R.S.base ∧ Q R S' (Subtype.val ∘ a)

/-- **Theorem 6.3, last sentence (part (1) hypothesis implication).** If the RV congruence modulo
`μI_sp` holds over a smaller `PaperBase` contained in `R.S.base` at every root and fibre in every
henselian realization, then the hypothesis of `theorem_6_3_1` holds over `R.S.base` (via
`remark_4_14_rv`). -/
theorem hypotheses_6_3_1_of_over_bases (U V : RVCode (p + 1) q k)
    (h : OnRootFibresOverBases P C fun R S' a =>
      ∃ U' V' : GammaGroundMeasuredRVObject R.hc S'.toGammaGroundContext.base k,
        U.RealizesIn R.hc S'.toGammaGroundContext.base R.ϖ a U' ∧
        V.RealizesIn R.hc S'.toGammaGroundContext.base R.ϖ a V' ∧
        gammaGroundMeasuredRVFixedSpecialCongruence S'.toGammaGroundContext R.hc k
          (gammaGroundMeasuredRVClass U') (gammaGroundMeasuredRVClass V')) :
    ∀ R : HenRealization, OnRootFibres R.basePt P C fun s =>
      let a := Subtype.val ∘ s
      ∃ U' V' : RVCode.Obj R k, U.Realizes R a U' ∧ V.Realizes R a V' ∧
        gammaGroundMeasuredRVFixedSpecialCongruence R.S.toGammaGroundContext R.hc k
          (gammaGroundMeasuredRVClass U') (gammaGroundMeasuredRVClass V') := by
  intro R y hy s hs hsC
  obtain ⟨S', hle, U', V', hU', hV', hcong⟩ := h R y hy s hs hsC
  exact remark_4_14_rv R S' hle U V _ U' V' hU' hV' hcong

/-- **Theorem 6.3, last sentence (part (2) hypothesis implication).** If the measured integral
relation holds over a smaller `PaperBase` contained in `R.S.base` at every root and fibre in every
henselian realization, then the hypothesis of `theorem_6_3_2` holds over `R.S.base` (via
`remark_4_14_vf`). -/
theorem hypotheses_6_3_2_of_over_bases (A : VFCode (p + 1) q k) (U : RVCode (p + 1) q k)
    (h : OnRootFibresOverBases P C fun R S' a =>
      ∃ (A' : GammaGroundMeasuredVFData R.hc S'.toGammaGroundContext.base k)
        (U' : GammaGroundMeasuredRVObject R.hc S'.toGammaGroundContext.base k),
        A.RealizesIn R.hc S'.toGammaGroundContext.base R.ϖ a A' ∧
        U.RealizesIn R.hc S'.toGammaGroundContext.base R.ϖ a U' ∧
        gammaGroundMeasuredPositiveIntegral
            (completedGammaGroundMeasuredLiftInput S'.toGammaGroundContext R.hc R.hv)
            (gammaGroundMeasuredVFSemiringClass S'.toGammaGroundContext R.hc R.hv A') =
          (gammaGroundMeasuredRVSpecialCongruence R.hc S'.toGammaGroundContext.base).mk'
            (gammaGroundMeasuredRVSemiringClass U')) :
    ∀ R : HenRealization, OnRootFibres R.basePt P C fun s =>
      let a := Subtype.val ∘ s
      ∃ (A' : VFCode.Obj R k) (U' : RVCode.Obj R k),
        A.Realizes R a A' ∧ U.Realizes R a U' ∧ IntegralEq R A' U' := by
  intro R y hy s hs hsC
  obtain ⟨S', hle, A', U', hA', hU', hint⟩ := h R y hy s hs hsC
  exact remark_4_14_vf R S' hle A U _ A' U' hA' hU' hint

/-- **Theorem 6.3, last sentence (part (3) hypothesis implication).** If equality of measured VF
semiring classes holds over a smaller `PaperBase` contained in `R.S.base` at every root and fibre
in every henselian realization, then the hypothesis of `theorem_6_3_3` holds over `R.S.base` (via
`measuredVFClass_mono`). -/
theorem hypotheses_6_3_3_of_over_bases (A D : VFCode (p + 1) q k)
    (h : OnRootFibresOverBases P C fun R S' a =>
      ∃ A' D' : GammaGroundMeasuredVFData R.hc S'.toGammaGroundContext.base k,
        A.RealizesIn R.hc S'.toGammaGroundContext.base R.ϖ a A' ∧
        D.RealizesIn R.hc S'.toGammaGroundContext.base R.ϖ a D' ∧
        gammaGroundMeasuredVFSemiringClass S'.toGammaGroundContext R.hc R.hv A' =
          gammaGroundMeasuredVFSemiringClass S'.toGammaGroundContext R.hc R.hv D') :
    ∀ R : HenRealization, OnRootFibres R.basePt P C fun s =>
      let a := Subtype.val ∘ s
      ∃ A' D' : VFCode.Obj R k, A.Realizes R a A' ∧ D.Realizes R a D' ∧
        gammaGroundMeasuredVFSemiringClass R.S.toGammaGroundContext R.hc R.hv A' =
          gammaGroundMeasuredVFSemiringClass R.S.toGammaGroundContext R.hc R.hv D' := by
  intro R y hy s hs hsC
  obtain ⟨S', hle, A', D', hA', hD', hclass⟩ := h R y hy s hs hsC
  let hg := baseGamma_mono R S' hle
  let E := S'.toGammaGroundContext
  refine ⟨A'.monoBase hle hg, D'.monoBase hle hg, ⟨hA'.arity, hA'.dom, hA'.form⟩,
    ⟨hD'.arity, hD'.dom, hD'.form⟩, ?_⟩
  simp only [← gammaGroundMeasuredVFKPlusToSemiring_class] at hclass ⊢
  apply congrArg (gammaGroundMeasuredVFKPlusToSemiring R.S.toGammaGroundContext R.hc R.hv)
  exact measuredVFClass_mono R S' hle
    (gammaGroundMeasuredVFKPlusToSemiring_injective (completedGammaGroundMeasuredLiftInput E R.hc R.hv)
      (completedGammaGroundDegreeMeasuredLiftInput E R.hc R.hv) k hclass)

/-- **Theorem 6.3 (1) over smaller bases.** The RV congruence can be checked over a smaller
base in each realization, as in Remark 4.14. -/
theorem theorem_6_3_1_over_bases (hC : C.IsQF) (U V : RVCode (p + 1) q k)
    (hU : U.IsQF) (hV : V.IsQF)
    (h : OnRootFibresOverBases P C fun R S' a =>
      ∃ U' V' : GammaGroundMeasuredRVObject R.hc S'.toGammaGroundContext.base k,
        U.RealizesIn R.hc S'.toGammaGroundContext.base R.ϖ a U' ∧
        V.RealizesIn R.hc S'.toGammaGroundContext.base R.ϖ a V' ∧
        gammaGroundMeasuredRVFixedSpecialCongruence S'.toGammaGroundContext R.hc k
          (gammaGroundMeasuredRVClass U') (gammaGroundMeasuredRVClass V')) :
    EventuallyOnRoots P C (fun L u t => U.evL L u t = V.evL L u t) :=
  theorem_6_3_1 P C hC U V hU hV (hypotheses_6_3_1_of_over_bases P C U V h)

/-- **Theorem 6.3 (2) over smaller bases.** The measured integral relation can be checked
over a smaller base in each realization, as in Remark 4.14. -/
theorem theorem_6_3_2_over_bases (hC : C.IsQF) (A : VFCode (p + 1) q k) (U : RVCode (p + 1) q k)
    (hA : A.IsQF) (hU : U.IsQF)
    (h : OnRootFibresOverBases P C fun R S' a =>
      ∃ (A' : GammaGroundMeasuredVFData R.hc S'.toGammaGroundContext.base k)
        (U' : GammaGroundMeasuredRVObject R.hc S'.toGammaGroundContext.base k),
        A.RealizesIn R.hc S'.toGammaGroundContext.base R.ϖ a A' ∧
        U.RealizesIn R.hc S'.toGammaGroundContext.base R.ϖ a U' ∧
        gammaGroundMeasuredPositiveIntegral
            (completedGammaGroundMeasuredLiftInput S'.toGammaGroundContext R.hc R.hv)
            (gammaGroundMeasuredVFSemiringClass S'.toGammaGroundContext R.hc R.hv A') =
          (gammaGroundMeasuredRVSpecialCongruence R.hc S'.toGammaGroundContext.base).mk'
            (gammaGroundMeasuredRVSemiringClass U')) :
    EventuallyOnRoots P C (fun L u t => A.volL L u t = U.evL L u t) :=
  theorem_6_3_2 P C hC A U hA hU (hypotheses_6_3_2_of_over_bases P C A U h)

/-- **Theorem 6.3 (3) over smaller bases.** Measured VF class equality can be checked over
a smaller base in each realization and carried to the larger base in the same ambient model. -/
theorem theorem_6_3_3_over_bases (hC : C.IsQF) (A D : VFCode (p + 1) q k)
    (hA : A.IsQF) (hD : D.IsQF)
    (h : OnRootFibresOverBases P C fun R S' a =>
      ∃ A' D' : GammaGroundMeasuredVFData R.hc S'.toGammaGroundContext.base k,
        A.RealizesIn R.hc S'.toGammaGroundContext.base R.ϖ a A' ∧
        D.RealizesIn R.hc S'.toGammaGroundContext.base R.ϖ a D' ∧
        gammaGroundMeasuredVFSemiringClass S'.toGammaGroundContext R.hc R.hv A' =
          gammaGroundMeasuredVFSemiringClass S'.toGammaGroundContext R.hc R.hv D') :
    EventuallyOnRoots P C (fun L u t => A.volL L u t = D.volL L u t) :=
  theorem_6_3_3 P C hC A D hA hD (hypotheses_6_3_3_of_over_bases P C A D h)

/-! ## Generated parameter bases `𝕊_{E,ϖ}⟨c⟩ = dcl(ϖ, y, c)` -/

private theorem isVF_coe_iff {M : Type} [LRV.Structure M] (S : LRV.Substructure M)
    (z : S) : iVF (z : M) ↔ iVF z := by
  change Structure.RelMap (L := LRV) Rel.memVF ![(z : M)] ↔
    Structure.RelMap (L := LRV) Rel.memVF ![z]
  have he : S.subtype ∘ ![z] = ![(z : M)] :=
    funext fun i => Fin.eq_zero i ▸ rfl
  rw [← he]
  exact S.subtype.map_rel Rel.memVF ![z]

private theorem definableClosure_union_left {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (A B : Set M) :
    definableClosure (definableClosure A ∪ B) = definableClosure (A ∪ B) := by
  apply Set.Subset.antisymm
  · calc
      definableClosure (definableClosure A ∪ B)
          ⊆ definableClosure (definableClosure (A ∪ B)) :=
        definableClosure_mono (Set.union_subset
          (definableClosure_mono Set.subset_union_left)
          (Set.subset_union_right.trans (subset_definableClosure (A ∪ B))))
      _ = definableClosure (A ∪ B) := definableClosure_idempotent (A ∪ B)
  · exact definableClosure_mono (Set.union_subset_union_left B (subset_definableClosure A))

private theorem mk_le_of_substructure_le {M : Type} [LRV.Structure M]
    {N₁ N₂ : LRV.Substructure M} (hle : N₁ ≤ N₂) : Cardinal.mk N₁ ≤ Cardinal.mk N₂ :=
  Cardinal.mk_le_of_injective (f := fun x : N₁ => (⟨x.val, hle x.property⟩ : N₂))
    fun _ _ h => Subtype.ext (congrArg (Subtype.val : N₂ → M) h)

private theorem definableClosure_isVFGenerated {M : Type} [LRV.Structure M] [hM : M ⊨ Axioms.ACVF]
    (h00 : M ⊨ Axioms.ACVF00) (A : Set M) (hA : ∀ x ∈ A, iVF x) :
    IsVFGenerated (definableClosure A) := by
  intro t ht htRV
  let r : DiamondIntegral.Section2.RVInfinity M := ⟨t, htRV⟩
  by_cases hr : r = DiamondIntegral.Section2.rvZero M
  · have hzero : DefinableClosureAt A .vf iVFZero :=
      definableClosureAt_function_symbol A Fn.vfZero Fin.elim0 (fun i => i.elim0)
        (fun i => i.elim0)
    exact ⟨iVFZero, ⟨.vf, hzero⟩, hzero.algebraic.sorted,
      (RVCalc.rv_zero_eq hM).trans (congrArg Subtype.val hr).symm⟩
  obtain ⟨σ, htDef⟩ := ht
  have hs : σ = .rv := CanonicalStructure.sort_unique hM htDef.algebraic.sorted htRV
  subst σ
  obtain ⟨x, hx⟩ := (rv_algebraicClosure_iff_lift h00 A hA r).mp htDef.algebraic
  obtain ⟨E, hE, hfin, hxE⟩ := (mem_vfAlgebraicClosureField A x.val).mp x.property
  let B : DiamondIntegral.Section2.ParameterBase M := ⟨A, ∅⟩
  have hEB : GammaParameters.DefinableAtBase (DiamondIntegral.Section2.adjoinRV B r) .vf E :=
    (GammaParameters.at_base_empty_iff (insert t A) .vf E).mpr (hE.mono (Set.subset_insert _ _))
  have hopen := DiamondIntegral.Section2.rvRawFibre_isOpenDisc r hr
  have hne : (E ∩ DiamondIntegral.Section2.rvRawFibre r).Nonempty :=
    ⟨x.val.val, hxE, x.val.property, congrArg Subtype.val hx⟩
  have hproper : E ∩ DiamondIntegral.Section2.rvRawFibre r ⊂
      DiamondIntegral.Section2.rvRawFibre r :=
    Set.ssubset_iff_subset_ne.mpr ⟨Set.inter_subset_right,
      fun he => hopen.infinite (he ▸ hfin.inter_of_left _)⟩
  obtain ⟨y, hy, hyDef⟩ := DiamondIntegral.Section2.lemma_2_21 h00
    (DiamondIntegral.Section2.adjoinRV B r) E (DiamondIntegral.Section2.rvRawFibre r) hEB
    (DiamondIntegral.Section2.rvRawFibre_definable B r) hopen.isBall hne hproper
  have hyA := (GammaParameters.dcl_base_empty_iff (insert t A) .vf y).mp hyDef
  refine ⟨y, ⟨.vf, hyA.eliminate_sorted_definable_params ?_⟩, hy.1, hy.2⟩
  intro b hb
  rcases Set.mem_insert_iff.mp hb with rfl | hb
  · exact ⟨.rv, htDef⟩
  · exact subset_definableClosure A hb

private theorem point_vf_nontrivial (R : HenRealization) :
    ∃ x : VFType (M := R.M), x.val = R.ϖ ∧ x ≠ 0 ∧ Section3.ambientValuation x < 1 := by
  have := valuedField_of_acvf (M := R.M)
  let Φ := nativeVFMap (Embedding.refl LRV R.M)
  let v := (Section3.ambientValuation (M := R.M)).comap Φ
  have hv (a b : SpecialTransformations.Section6.NativeField.VF R.M) :
      SpecialTransformations.Section6.NativeValuation.predV a b ↔ v a ≤ v b :=
    Values.presentation_compatible (Φ a) (Φ b)
  obtain ⟨a, ha_val, ha0, ha_lt⟩ := (models_point_iff_native v hv R.ϖ).mp R.point
  exact ⟨Φ a, ha_val, (map_ne_zero Φ).mpr ha0, ha_lt⟩

private theorem point_isVF (R : HenRealization) : iVF R.ϖ := by
  obtain ⟨x, hx, -, -⟩ := point_vf_nontrivial R
  exact hx ▸ x.property

private theorem valueGroup_nontrivial_of_point (R : HenRealization)
    {N : LRV.Substructure R.M} (hϖ : R.ϖ ∈ N) :
    ∃ γ ∈ valueGroup (N : Set R.M), γ ≠ 1 := by
  obtain ⟨x, hx_val, hx0, hx_lt⟩ := point_vf_nontrivial R
  have hx1 : Section3.ambientValuation x ≠ 1 := ne_of_lt hx_lt
  let t : DiamondIntegral.Section2.RV R.M := ⟨CanonicalRV.encodedRv x, fun h =>
    hx0 ((CanonicalRV.encodedRv_zero_iff x).mp (congrArg Subtype.val h))⟩
  have ht : t.val.val ∈ N := N.fun_mem Fn.rvMap ![x.val] (by
    intro i
    fin_cases i
    exact hx_val.symm ▸ hϖ)
  refine ⟨DiamondIntegral.Section2.rvFiniteValue t, ⟨t, ht, rfl⟩, ?_⟩
  intro h
  have hvalue := congrArg Subtype.val h
  rw [DiamondIntegral.Section2.rvFiniteValue_val, Values.gamma_val_one] at hvalue
  have he := congrArg (Values.paperValueEquiv (M := R.M)) hvalue
  rw [Values.paperValue_one] at he
  change Values.valueEquiv Section3.ambientValuation Values.presentation_compatible
    (Values.vrv (CanonicalRV.encodedRv x)) = 1 at he
  rw [Values.valueEquiv_apply_vf] at he
  exact hx1 ((Valuation.restrict_eq_one_iff (v := Section3.ambientValuation)).mp he)

/-- The substructure `𝕊_{E,ϖ}⟨c⟩ = dcl(ϖ, y, c)` in `R.M`, generated by the distinguished point
`R.ϖ`, a root `y ∈ R.base`, and a parameter tuple `c : Params p q → R.base`. -/
def rootParamBase (R : HenRealization) (y : R.base) (c : Params p q → R.base) :
    LRV.Substructure R.M :=
  definableClosureSubstructure R.hc ({R.ϖ, y.val} ∪ Set.range (Subtype.val ∘ c))

/-- `dcl(R.ϖ, y, c)` is contained in the henselian base `R.S.base`. -/
theorem rootParamBase_le (R : HenRealization) (y : R.base) (c : Params p q → R.base) :
    rootParamBase R y c ≤ R.S.base := by
  change definableClosure ({R.ϖ, y.val} ∪ Set.range (Subtype.val ∘ c)) ⊆ (R.S.base : Set R.M)
  refine (definableClosure_mono ?_).trans R.S.isBase.dclClosed
  refine Set.union_subset (Set.pair_subset R.mem y.property) ?_
  rintro _ ⟨i, rfl⟩
  exact (c i).property

/-- `dcl(R.ϖ, y, c)` coincides with `𝕊_{E,ϖ}⟨c⟩ = dcl(𝕊_{E,ϖ}, c)`. -/
theorem rootParamBase_eq_dcl_rootBase (R : HenRealization) (y : R.base)
    (c : Params p q → R.base) :
    rootParamBase R y c =
      definableClosureSubstructure R.hc
        ((rootBase R.hc R.ϖ y.val : Set R.M) ∪ Set.range (Subtype.val ∘ c)) :=
  SetLike.ext' (definableClosure_union_left {R.ϖ, y.val} (Set.range (Subtype.val ∘ c))).symm

/-- `dcl(R.ϖ, y, c)` coincides with `𝕊_ϖ⟨y, c⟩ = dcl(𝕊_ϖ, y, c)`. -/
theorem rootParamBase_eq_dcl_pointedBase (R : HenRealization) (y : R.base)
    (c : Params p q → R.base) :
    rootParamBase R y c =
      definableClosureSubstructure R.hc
        ((pointedBase R.hc R.ϖ : Set R.M) ∪ Set.range (Subtype.val ∘ pack y c)) := by
  have hset : ({R.ϖ, y.val} : Set R.M) ∪ Set.range (Subtype.val ∘ c) =
      {R.ϖ} ∪ Set.range (Subtype.val ∘ pack y c) := by
    ext z
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range,
      Function.comp_apply]
    constructor
    · rintro ((rfl | rfl) | ⟨i, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨Sum.inl 0, rfl⟩
      · rcases i with j | j
        · exact Or.inr ⟨Sum.inl j.succ, rfl⟩
        · exact Or.inr ⟨Sum.inr j, rfl⟩
    · rintro (rfl | ⟨i, rfl⟩)
      · exact Or.inl (Or.inl rfl)
      · rcases i with j | j
        · refine Fin.cases ?_ ?_ j
          · exact Or.inl (Or.inr rfl)
          · intro j'
            exact Or.inr ⟨Sum.inl j', rfl⟩
        · exact Or.inr ⟨Sum.inr j, rfl⟩
  apply SetLike.ext'
  change definableClosure ({R.ϖ, y.val} ∪ Set.range (Subtype.val ∘ c)) =
    definableClosure (definableClosure {R.ϖ} ∪ Set.range (Subtype.val ∘ pack y c))
  rw [hset, definableClosure_union_left]

/-- For `C ⊆ VF^r` (`q = 0`), `dcl(R.ϖ, y, c)` coincides with Section 2's `dclSubstructure`
extending `𝕊_{E,ϖ}` by the VF tuple `c`. -/
theorem rootParamBase_eq_dclSubstructure_vf (R : HenRealization) (y : R.base)
    (c : Params p 0 → R.base) :
    rootParamBase R y c =
      dclSubstructure R.hc (rootBase R.hc R.ϖ y.val : Set R.M) (Subtype.val ∘ c ∘ Sum.inl) := by
  have hrange : Set.range (Subtype.val ∘ c) = Set.range (Subtype.val ∘ c ∘ Sum.inl) := by
    ext z
    constructor
    · rintro ⟨i | j, rfl⟩
      · exact ⟨i, rfl⟩
      · exact j.elim0
    · rintro ⟨i, rfl⟩
      exact ⟨Sum.inl i, rfl⟩
  rw [rootParamBase_eq_dcl_rootBase, hrange]
  rfl

/-- **General `C` case of the last sentence of Theorem 6.3.** If `𝕊_{E,ϖ}⟨c⟩ = dcl(R.ϖ, y, c)`
is a base (`Section2.IsBase`), then it is a `PaperBase R.M` (inheriting the ambient model and
saturation data of `R.S`, and small since it lies in `R.S.base`). -/
def rootParamPaperBase (R : HenRealization) (y : R.base) (c : Params p q → R.base)
    (hbase : IsBase (rootParamBase R y c)) : PaperBase R.M :=
  { R.S with
    base := rootParamBase R y c
    small := (mk_le_of_substructure_le (rootParamBase_le R y c)).trans_lt R.S.small
    isBase := hbase }

/-- The underlying substructure of `rootParamPaperBase` is `dcl(R.ϖ, y, c)`. -/
@[simp] theorem rootParamPaperBase_base (R : HenRealization) (y : R.base)
    (c : Params p q → R.base) (hbase : IsBase (rootParamBase R y c)) :
    (rootParamPaperBase R y c hbase).base = rootParamBase R y c :=
  rfl

/-- `rootParamPaperBase` is contained in `R.S.base`. -/
theorem rootParamPaperBase_le (R : HenRealization) (y : R.base) (c : Params p q → R.base)
    (hbase : IsBase (rootParamBase R y c)) :
    (rootParamPaperBase R y c hbase).base ≤ R.S.base :=
  rootParamBase_le R y c

/-- **General case of the last sentence of Theorem 6.3.** If `𝕊_{E,ϖ}⟨c⟩ = dcl(R.ϖ, y, c)` is a
base (`Section2.IsBase`) at every root `y` and parameter tuple `c ∈ C` in every henselian
realization, then `rootParamPaperBase` supplies a `PaperBase R.M` contained in `R.S.base`, so
checking the relation over these bases yields `OnRootFibresOverBases P C Q`. -/
theorem onRootFibresOverBases_of_isBase {C : LRVpt.Formula (Params (p + 1) q)}
    {Q : (R : HenRealization) → PaperBase R.M → (Params (p + 1) q → R.M) → Prop}
    (hbase : ∀ (R : HenRealization) (y : R.base), IsRootAt R.basePt P y →
      ∀ (c : Params p q → R.base), IsSorted c → Holds R.basePt C (pack y c) →
        IsBase (rootParamBase R y c))
    (h : ∀ (R : HenRealization) (y : R.base) (hy : IsRootAt R.basePt P y)
      (c : Params p q → R.base) (hc : IsSorted c) (hC : Holds R.basePt C (pack y c)),
      Q R (rootParamPaperBase R y c (hbase R y hy c hc hC)) (Subtype.val ∘ pack y c)) :
    OnRootFibresOverBases P C Q := by
  intro R y hy c hc hC
  exact ⟨rootParamPaperBase R y c (hbase R y hy c hc hC),
    rootParamPaperBase_le R y c _, h R y hy c hc hC⟩

/-! ## VF parameters -/

/-- For `C ⊆ VF^r` (`q = 0`), a `VF` element `y ∈ R.base`, and a sorted `VF` tuple
`c : Params p 0 → R.base`, the substructure `dcl(R.ϖ, y, c)` is unconditionally a base
(`Section2.IsBase`): VF-generated because all generators lie in `VF`, definably closed by
idempotence of `dcl`, and with nontrivial value group from `R.ϖ ∈ 𝔪 \ 0`. -/
theorem rootParamBase_isBase_of_vf (R : HenRealization) (y : R.base) (c : Params p 0 → R.base)
    (hy : iVF y) (hc : IsSorted c) : IsBase (rootParamBase R y c) where
  vfGenerated := by
    apply definableClosure_isVFGenerated R.S.model00
    rintro z ((rfl | rfl) | ⟨i, rfl⟩)
    · exact point_isVF R
    · exact (isVF_coe_iff R.S.base y).mpr hy
    · rcases i with j | j
      · exact ((isSorted_coe_iff R.S.base c).mpr hc).1 j
      · exact j.elim0
  dclClosed := (definableClosure_idempotent _).le
  nontrivial :=
    valueGroup_nontrivial_of_point R
      (subset_definableClosure _ (Or.inl (Set.mem_insert R.ϖ {y.val})))

/-- For `C ⊆ VF^r` (`q = 0`), a `VF` element `y ∈ R.base`, and a sorted `VF` tuple
`c : Params p 0 → R.base`, `dcl(R.ϖ, y, c)` is unconditionally a `PaperBase R.M` (no
`HenselizationInput` is needed). -/
def generatedPaperBase (R : HenRealization) (y : R.base) (c : Params p 0 → R.base)
    (hy : iVF y) (hc : IsSorted c) : PaperBase R.M :=
  rootParamPaperBase R y c (rootParamBase_isBase_of_vf R y c hy hc)

/-- The underlying substructure of `generatedPaperBase R y c hy hc` is `dcl(R.ϖ, y, c)`. -/
@[simp] theorem generatedPaperBase_base (R : HenRealization) (y : R.base)
    (c : Params p 0 → R.base) (hy : iVF y) (hc : IsSorted c) :
    (generatedPaperBase R y c hy hc).base = rootParamBase R y c :=
  rfl

/-- The unconditionally generated base `dcl(R.ϖ, y, c)` lies in `R.S.base`. -/
theorem generatedPaperBase_le (R : HenRealization) (y : R.base)
    (c : Params p 0 → R.base) (hy : iVF y) (hc : IsSorted c) :
    (generatedPaperBase R y c hy hc).base ≤ R.S.base :=
  rootParamBase_le R y c

/-- Extending a pointed paper base by a sorted VF assignment adjoins both the root and the
VF parameters. For `S = 𝕊_ϖ` this is `𝕊_ϖ⟨y, c⟩`. -/
def vfParameterBase (R : HenRealization) (S : PaperBase R.M)
    (a : Params (p + 1) 0 → R.base) (ha : IsSorted a) : PaperBase R.M :=
  S.extend R.hc (Subtype.val ∘ a ∘ Sum.inl) ((isSorted_coe_iff R.S.base a).mpr ha).1

/-- The VF extension of a base contained in the henselian base stays in the henselian base. -/
theorem vfParameterBase_le (R : HenRealization) (S : PaperBase R.M) (hS : S.base ≤ R.S.base)
    (a : Params (p + 1) 0 → R.base) (ha : IsSorted a) :
    (vfParameterBase R S a ha).base ≤ R.S.base := by
  change dclWith (S.base : Set R.M) (Subtype.val ∘ a ∘ Sum.inl) ⊆ (R.S.base : Set R.M)
  exact (definableClosure_mono (Set.union_subset hS (by
    rintro _ ⟨i, rfl⟩
    exact (a (Sum.inl i)).property))).trans R.S.isBase.dclClosed

/-- **The VF-only case of the last sentence of Theorem 6.3.** When `C ⊆ VF^r` (`q = 0`),
`𝕊_{E,ϖ}⟨c⟩ = dcl(R.ϖ, y, c)` is unconditionally a `PaperBase R.M` contained in `R.S.base`
(`generatedPaperBase`), so it suffices to check the respective relation for (1), (2), or (3) over
`generatedPaperBase` at every root `y` and VF tuple `c ∈ C`. -/
theorem onRootFibresOverBases_of_vf {C : LRVpt.Formula (Params (p + 1) 0)}
    {Q : (R : HenRealization) → PaperBase R.M → (Params (p + 1) 0 → R.M) → Prop}
    (h : ∀ (R : HenRealization) (y : R.base) (hy : IsRootAt R.basePt P y)
      (c : Params p 0 → R.base) (hc : IsSorted c),
      Holds R.basePt C (pack y c) →
      Q R (generatedPaperBase R y c (isVF_of_isRootAt hy) hc) (Subtype.val ∘ pack y c)) :
    OnRootFibresOverBases P C Q :=
  onRootFibresOverBases_of_isBase P
    (fun R y hy c hc _ => rootParamBase_isBase_of_vf R y c (isVF_of_isRootAt hy) hc)
    (fun R y hy c hc hC => h R y hy c hc hC)

end SpecializingHK.PaperI.Section6
