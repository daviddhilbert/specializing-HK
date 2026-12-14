import SpecializingHK.PaperII.Section4.Prop41
import SpecializingHK.PaperI.Section4.Germs
import SpecializingHK.PaperI.Section4.Families
import FubiniTheorems.Prerequisites.Grothendieck.MeasuredTensorChart

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open scoped ENNReal TensorProduct
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry SpecialTransformations.Section4
open DiamondIntegral.Section3

namespace SpecializingHK.PaperII.Section4

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4

/-- The product used to evaluate a simple tensor in large residue characteristic. -/
def tensorProductValue {r m : ℕ} (X : RVCode 0 0 r) (I : GammaCode m)
    (L : PointedLocalField) : ℝ≥0∞ :=
  X.evL L Fin.elim0 Fin.elim0 * ((L.q : ℝ≥0∞) - 1) ^ m * I.evGammaL L

/-- The hypotheses of Proposition 4.1 (3) on a generating pair of the congruence
mentioned “after Proposition 4.1”. The domain, presentation, point and graph formulas
are quantifier-free, and in each model of `ACVFpt` (an algebraically closed valued field with a
point) the translation has the prescribed
weight and a lift of its translating value over each point of `X`. -/
def CompositeTranslate {r m : ℕ} (X : RVCode 0 0 r) (I J : GammaCode m)
    (hJ : J.a = I.a) (δS : LRVpt.Formula (Fin 1)) (i : Fin m)
    (c : LRVpt.Formula ((Fin 0 ⊕ Fin 0) ⊕ Fin (X.m + 1))) : Prop :=
  X.IsQF ∧ I.IsQF ∧ J.IsQF ∧ δS.IsQF ∧ c.IsQF ∧
  ∀ (K : Type) [LRV.Structure K] (ϖ : K), ModelsTheory ϖ ACVFpt →
    IsRVObject X ϖ ∧ I.IsObject ϖ ∧ J.IsObject ϖ ∧ IsGammaPoint δS ϖ ∧
    IsTranslate I J hJ δS i ϖ ∧
    ∀ u : Fin X.m → K, (∀ j, iRV (u j)) → Holds ϖ X.dom (Sum.elim noParams u) →
      ∃ d : K, iRV d ∧ Holds ϖ δS ![d] ∧
        Holds ϖ c (Sum.elim noParams (Fin.append u ![d])) ∧
        ∀ d' : K, iRV d' → Holds ϖ c (Sum.elim noParams (Fin.append u ![d'])) → d' = d

private abbrev SpecializationSemiring {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M) :=
  (gammaGroundMeasuredRVSpecialCongruence hc S.toGammaGroundContext.base).Quotient

private def specializationClass {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {hc : CanonicalStructure.IsCanonical (M := M)} {S : PaperBase M} {k : ℕ}
    (W : GammaGroundMeasuredRVObject hc S.toGammaGroundContext.base k) :
    SpecializationSemiring hc S :=
  (gammaGroundMeasuredRVSpecialCongruence hc S.toGammaGroundContext.base).mk'
    (gammaGroundMeasuredRVSemiringClass W)

private abbrev TensorSemiring {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M) :=
  GammaGroundMeasuredPositiveTensor hc S.toGammaGroundContext.base

private def tensorToSpecialization {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M) :
    TensorSemiring hc S →+* SpecializationSemiring hc S :=
  ((gammaGroundMeasuredRVSpecialCongruence hc S.toGammaGroundContext.base).mk').comp
    (gammaGroundMeasuredTensorMap (hc := hc) (ground := S.toGammaGroundContext.base))

/-- The `GammaCode` `I` realizes an object `W` of `μΓ[m]` (`GammaGroundMeasuredGammaObject`)
over `ground`: its finite set of tags is enumerated by an injective family `tag` of definable
tuples, each tag fibre `I^♯_{tag i}` is the `vrv`-preimage of `W.underlying.piece i`, and
`I.pres` presents the volume form `W.form i ∘ vrv`. -/
def GammaCode.RealizesIn {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M))
    (ground : SpecialTransformations.Section3.GammaParameters.Base (M := M))
    (ϖ : M) {m : ℕ} (I : GammaCode m)
    (W : GammaGroundMeasuredGammaObject hc ground m) : Prop :=
  ∃ tag : Fin W.underlying.tags → Fin I.a → CanonicalRV.RVSort M,
    Function.Injective tag ∧
    (∀ i, GammaGroundDefinable hc ground (rawRVSpace I.a) {tag i}) ∧
    (∀ (w : Fin m → CanonicalRV.RVSort M) (τ : Fin I.a → CanonicalRV.RVSort M),
      Holds ϖ I.dom (I.assignK (fun j => (w j).val) (fun j => (τ j).val)) ↔
        ∃ i : Fin W.underlying.tags, τ = tag i ∧
          ∃ c : ((volumeGammaSpace hc).power (Fin m)).domain,
            ((volumeGammaSpace hc).power (Fin m)).decode c ∈ (W.underlying.piece i).carrier ∧
            w = gammaCodeTuple c) ∧
    (∀ (i : Fin W.underlying.tags) (c : gammaGroundCodePreimage (W.underlying.piece i)),
      ∃ t : DiamondIntegral.Section2.RV M,
        (∀ t' : M, iRV t' →
          (Holds ϖ I.pres.graph
            (Sum.elim (I.assignK (fun j => (gammaCodeTuple c.val j).val) (fun j => (tag i j).val))
              (fun _ : Fin 1 => t')) ↔
            t' = t.val.val)) ∧
        (gammaGroundFormValue (W.form i) (gammaGroundCodeDecode (W.underlying.piece i) c)) ^ I.pres.n =
          DiamondIntegral.Section2.rvFiniteValue t)

/-- Every tag occurring in `I^♯` lies in `S.base` (as holds when `I.a = 0` or for standard
`{0, 1}`-tagged disjoint unions `I_1 ⊔ ⋯ ⊔ I_e`). Without this, a finite set of tags in
`acl(S.base) \ dcl(S.base)` need not split into individually `S.base`-definable `Γ`-pieces. -/
def GammaCode.HasBaseTags {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (S : PaperBase M) (ϖ : M) {m : ℕ} (I : GammaCode m) : Prop :=
  ∀ τ : Fin I.a → M, (∀ j, iRV (τ j)) →
    (∃ w : Fin m → M, (∀ j, iRV (w j)) ∧ Holds ϖ I.dom (I.assignK w τ)) →
    ∀ j, τ j ∈ S.base

/-- **After Proposition 4.1.** “The homomorphism `ev ∘ μΨ` on the tensor product is given on
the elements `[X] ⊗ [(I, σ)]` by the product
```
ev_L(X) (q_L − 1)^m ev^Γ_L(I, σ),
```
for `p_L` large, and (3) shows directly that it identifies the pairs that generate the
congruence `C_μ` of Proposition I.2.11.”

* For data of Proposition 4.1 (1), `tensor X I` realizes an object of `μRV[r + m]` over `𝕊_ϖ`,
  and the class of any such realized object maps under `ev` to the germ of the displayed product.
* For data of Proposition 4.1 (3), both `tensor X I` and `tensor X J` realize objects of
  `μRV[r + m]` over `𝕊_ϖ`, the represented classes have equal images under `ev`, and the
  displayed products agree for large `p_L`.
* On the tensor product `K₊ μRES[*] ⊗ K₊ μΓ[*]`, whenever `I` has base-rational tags
  (`I.HasBaseTags S ϖ`) it realizes an object `W_I` of `μΓ[m]`; for any `W_X ∈ μRES[r]`
  realized by `X` and `W_I ∈ μΓ[m]` realized by `I`, `μΨ([W_X] ⊗ [W_I])` equals the class of
  the object realized by `tensor X I`, so `(ev ∘ μΨ)([W_X] ⊗ [W_I])` is the germ of
  `ev_L(X) (q_L − 1)^m ev^Γ_L(I, σ)`, and generating pairs `(I, J)` of Proposition 4.1 (3)
  have equal images under `ev ∘ μΨ`. -/
def Prop41Composite : Prop :=
  (∀ {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (DiamondIntegral.Section2.VF M)]
    {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (DiamondIntegral.Section2.VF M) G]
    (_hv : ∀ x y : DiamondIntegral.Section2.VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    (ϖ : M) (_hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (_hS : S.base = pointedBase hc ϖ)
    (_hhens : SpecializingHK.PaperI.Section3.IsHenselian S.base),
    ∃ ev : SpecializationSemiring hc S →+* Filter.Germ largeP ℝ≥0∞,
      (∀ {k : ℕ} (W : GammaGroundMeasuredRVObject hc S.toGammaGroundContext.base k)
        (c : RVCode 0 0 k), c.IsQF → c.RealizesIn hc S.toGammaGroundContext.base ϖ noParams W →
        ev (specializationClass (S := S) W) =
          ((fun L : PointedLocalField => c.evL L Fin.elim0 Fin.elim0) : Filter.Germ largeP ℝ≥0∞)) ∧
      (∀ {r m : ℕ} (X : RVCode 0 0 r) (I : GammaCode m), X.IsQF → I.IsQF →
        (∀ (K : Type) [LRV.Structure K] (p : K), ModelsTheory p ACVFpt →
          IsRVObject X p ∧ I.IsObject p) →
        (∃ W : GammaGroundMeasuredRVObject hc S.toGammaGroundContext.base (r + m),
          (tensor X I).RealizesIn hc S.toGammaGroundContext.base ϖ noParams W) ∧
        ∀ (W : GammaGroundMeasuredRVObject hc S.toGammaGroundContext.base (r + m)),
          (tensor X I).RealizesIn hc S.toGammaGroundContext.base ϖ noParams W →
          ev (specializationClass (S := S) W) =
            (tensorProductValue X I : Filter.Germ largeP ℝ≥0∞)) ∧
      (∀ {r m : ℕ} (X : RVCode 0 0 r) (I J : GammaCode m) (hJ : J.a = I.a)
        (δS : LRVpt.Formula (Fin 1)) (i : Fin m)
        (c : LRVpt.Formula ((Fin 0 ⊕ Fin 0) ⊕ Fin (X.m + 1))),
        CompositeTranslate X I J hJ δS i c →
        (∃ W : GammaGroundMeasuredRVObject hc S.toGammaGroundContext.base (r + m),
          (tensor X I).RealizesIn hc S.toGammaGroundContext.base ϖ noParams W) ∧
        (∃ W' : GammaGroundMeasuredRVObject hc S.toGammaGroundContext.base (r + m),
          (tensor X J).RealizesIn hc S.toGammaGroundContext.base ϖ noParams W') ∧
        ∀ (W W' : GammaGroundMeasuredRVObject hc S.toGammaGroundContext.base (r + m)),
          (tensor X I).RealizesIn hc S.toGammaGroundContext.base ϖ noParams W →
          (tensor X J).RealizesIn hc S.toGammaGroundContext.base ϖ noParams W' →
          ev (specializationClass (S := S) W) = ev (specializationClass (S := S) W')) ∧
      (∀ {r m : ℕ} (X : RVCode 0 0 r) (I : GammaCode m), X.IsQF → I.IsQF →
        (∀ (K : Type) [LRV.Structure K] (p : K), ModelsTheory p ACVFpt →
          IsRVObject X p ∧ I.IsObject p) →
        (I.HasBaseTags S ϖ →
          ∃ W_I : GammaGroundMeasuredGammaObject hc S.toGammaGroundContext.base m,
            I.RealizesIn hc S.toGammaGroundContext.base ϖ W_I) ∧
        ∀ (W_X : GammaGroundMeasuredRESObject hc S.toGammaGroundContext.base r)
          (W_I : GammaGroundMeasuredGammaObject hc S.toGammaGroundContext.base m),
          X.RealizesIn hc S.toGammaGroundContext.base ϖ noParams W_X.obj →
          I.RealizesIn hc S.toGammaGroundContext.base ϖ W_I →
          (∀ W : GammaGroundMeasuredRVObject hc S.toGammaGroundContext.base (r + m),
            (tensor X I).RealizesIn hc S.toGammaGroundContext.base ϖ noParams W →
            gammaGroundMeasuredTensorMap (hc := hc) (ground := S.toGammaGroundContext.base)
              (gammaGroundMeasuredRESDirectSumClass W_X ⊗ₜ[GammaGroundMeasuredFiniteGammaPositiveSemiring hc S.toGammaGroundContext.base]
                gammaGroundMeasuredGammaSemiringClass W_I) =
              gammaGroundMeasuredRVSemiringClass W) ∧
          (ev.comp (tensorToSpecialization hc S))
            (gammaGroundMeasuredRESDirectSumClass W_X ⊗ₜ[GammaGroundMeasuredFiniteGammaPositiveSemiring hc S.toGammaGroundContext.base]
              gammaGroundMeasuredGammaSemiringClass W_I) =
            (tensorProductValue X I : Filter.Germ largeP ℝ≥0∞)) ∧
      (∀ {r m : ℕ} (X : RVCode 0 0 r) (I J : GammaCode m) (hJ : J.a = I.a)
        (δS : LRVpt.Formula (Fin 1)) (i : Fin m)
        (c : LRVpt.Formula ((Fin 0 ⊕ Fin 0) ⊕ Fin (X.m + 1))),
        CompositeTranslate X I J hJ δS i c →
        (I.HasBaseTags S ϖ →
          ∃ W_I : GammaGroundMeasuredGammaObject hc S.toGammaGroundContext.base m,
            I.RealizesIn hc S.toGammaGroundContext.base ϖ W_I) ∧
        (J.HasBaseTags S ϖ →
          ∃ W_J : GammaGroundMeasuredGammaObject hc S.toGammaGroundContext.base m,
            J.RealizesIn hc S.toGammaGroundContext.base ϖ W_J) ∧
        ∀ (W_X : GammaGroundMeasuredRESObject hc S.toGammaGroundContext.base r)
          (W_I W_J : GammaGroundMeasuredGammaObject hc S.toGammaGroundContext.base m),
          X.RealizesIn hc S.toGammaGroundContext.base ϖ noParams W_X.obj →
          I.RealizesIn hc S.toGammaGroundContext.base ϖ W_I →
          J.RealizesIn hc S.toGammaGroundContext.base ϖ W_J →
          (ev.comp (tensorToSpecialization hc S))
            (gammaGroundMeasuredRESDirectSumClass W_X ⊗ₜ[GammaGroundMeasuredFiniteGammaPositiveSemiring hc S.toGammaGroundContext.base]
              gammaGroundMeasuredGammaSemiringClass W_I) =
          (ev.comp (tensorToSpecialization hc S))
            (gammaGroundMeasuredRESDirectSumClass W_X ⊗ₜ[GammaGroundMeasuredFiniteGammaPositiveSemiring hc S.toGammaGroundContext.base]
              gammaGroundMeasuredGammaSemiringClass W_J))) ∧
  ∀ {r m : ℕ} (X : RVCode 0 0 r) (I J : GammaCode m) (hJ : J.a = I.a)
    (δS : LRVpt.Formula (Fin 1)) (i : Fin m)
    (c : LRVpt.Formula ((Fin 0 ⊕ Fin 0) ⊕ Fin (X.m + 1))),
    CompositeTranslate X I J hJ δS i c → ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p →
      tensorProductValue X I L = tensorProductValue X J L

private theorem compositeTranslate_values {r m : ℕ} (X : RVCode 0 0 r) (I J : GammaCode m)
    (hJ : J.a = I.a) (δS : LRVpt.Formula (Fin 1)) (i : Fin m)
    (c : LRVpt.Formula ((Fin 0 ⊕ Fin 0) ⊕ Fin (X.m + 1)))
    (h : CompositeTranslate X I J hJ δS i c) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → tensorProductValue X I L = tensorProductValue X J L := by
  obtain ⟨hX, hI, hJqf, hδ, hc, hdata⟩ := h
  obtain ⟨N, hN⟩ := prop41_3 X I J hJ δS i c hX hI hJqf hδ hc hdata
  refine ⟨N, fun L hp => ?_⟩
  unfold tensorProductValue
  rcases hN L hp with hEmpty | ⟨_, hEq⟩
  · have hzero : X.evL L Fin.elim0 Fin.elim0 = 0 := by
      have : IsEmpty (X.pointsL L Fin.elim0 Fin.elim0) :=
        ⟨fun u => by simpa [hEmpty] using u.property⟩
      simp [RVCode.evL]
    simp [hzero]
  · rw [hEq]

open private isQF_iInf from SpecializingHK.PaperII.Section4.Prop41 in
private theorem tensor_isQF {r m : ℕ} (X : RVCode 0 0 r) (I : GammaCode m)
    (hX : X.IsQF) (hI : I.IsQF) : (tensor X I).IsQF := by
  refine ⟨(isQF_relabel hX.1 _).inf (isQF_relabel hI.1 _),
    (isQF_relabel hX.2.1 _).inf (isQF_iInf _ fun _ => (BoundedFormula.IsAtomic.equal _ _).isQF),
    ?_⟩
  intro j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp only [tensor, Fin.lastCases_last, PresCode.IsQF, PresCode.relabel]
    exact isQF_relabel hI.2 _
  · simp only [tensor, Fin.lastCases_castSucc, PresCode.IsQF, PresCode.relabel]
    exact isQF_relabel (hX.2.2 j) _

private theorem tensor_isFamily {M : Type} [LRV.Structure M] (ϖ : M)
    {r m : ℕ} (X : RVCode 0 0 r) (I : GammaCode m)
    (hX : IsRVObject X ϖ) (hI : I.IsObject ϖ) :
    (tensor X I).IsFamily ⊤ ϖ := by
  intro s hs
  have hs0 : s = Sum.elim Fin.elim0 Fin.elim0 :=
    funext fun j => j.elim (fun i => i.elim0) (fun i => i.elim0)
  refine ⟨fun _ _ _ => Formula.realize_top.mpr trivial, fun hB => ?_⟩
  obtain ⟨hXgraph, hXfin, hXform⟩ := (hX s hs).2 hB
  obtain ⟨hIfinTags, hInz, _, hIpres, _⟩ := hI
  let uOf (v : Fin (X.m + (m + I.a)) → M) : Fin X.m → M :=
    fun j => v (Fin.castAdd (m + I.a) j)
  let wOf (v : Fin (X.m + (m + I.a)) → M) : Fin m → M :=
    fun j => v (Fin.natAdd X.m (Fin.castAdd I.a j))
  let τOf (v : Fin (X.m + (m + I.a)) → M) : Fin I.a → M :=
    fun j => v (Fin.natAdd X.m (Fin.natAdd m j))
  let tL (t : Fin (r + m) → M) : Fin r → M := fun i => t (Fin.castAdd m i)
  let tR (t : Fin (r + m) → M) : Fin m → M := fun i => t (Fin.natAdd r i)
  have hassignI (v : Fin (X.m + (m + I.a)) → M) :
      Sum.elim s v ∘ Sum.elim Sum.inl (fun j => Sum.inr (Fin.natAdd X.m j)) =
        I.assignK (wOf v) (τOf v) := by
    funext idx
    rcases idx with a | j
    · exact congrFun hs0 a
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp [GammaCode.assignK, wOf]
      · simp [GammaCode.assignK, τOf]
  have hassignX (v : Fin (X.m + (m + I.a)) → M) :
      Sum.elim s v ∘ Sum.elim Sum.inl (fun j => Sum.inr (Fin.castAdd (m + I.a) j)) =
        Sum.elim s (uOf v) := by
    funext idx
    rcases idx with a | j <;> rfl
  have hdom_iff (v : Fin (X.m + (m + I.a)) → M) :
      Holds ϖ (tensor X I).dom (Sum.elim s v) ↔
        Holds ϖ X.dom (Sum.elim s (uOf v)) ∧ Holds ϖ I.dom (I.assignK (wOf v) (τOf v)) := by
    refine (Formula.realize_inf (M := Pointed M ϖ)).trans (and_congr ?_ ?_)
    · exact (Formula.realize_relabel (M := Pointed M ϖ)).trans (by
        change Holds ϖ X.dom
          (Sum.elim s v ∘ Sum.elim Sum.inl (fun j => Sum.inr (Fin.castAdd (m + I.a) j))) ↔ _
        rw [hassignX v])
    · exact (Formula.realize_relabel (M := Pointed M ϖ)).trans (by
        change Holds ϖ I.dom
          (Sum.elim s v ∘ Sum.elim Sum.inl (fun j => Sum.inr (Fin.natAdd X.m j))) ↔ _
        rw [hassignI v])
  have hgraph_iff (v : Fin (X.m + (m + I.a)) → M) (t : Fin (r + m) → M) :
      Holds ϖ (tensor X I).graph (Sum.elim (Sum.elim s v) t) ↔
        Holds ϖ X.graph (Sum.elim (Sum.elim s (uOf v)) (tL t)) ∧ tR t = wOf v := by
    refine (Formula.realize_inf (M := Pointed M ϖ)).trans (and_congr ?_ ?_)
    · exact (Formula.realize_relabel (M := Pointed M ϖ)).trans (by
        have hcomp :
            Sum.elim (Sum.elim s v) t ∘
              Sum.elim (Sum.elim (fun j => Sum.inl (Sum.inl j))
                (fun j => Sum.inl (Sum.inr (Fin.castAdd (m + I.a) j))))
                (fun i => Sum.inr (Fin.castAdd m i)) =
              Sum.elim (Sum.elim s (uOf v)) (tL t) := by
          funext idx
          rcases idx with (a | j) | i <;> rfl
        change Holds ϖ X.graph (Sum.elim (Sum.elim s v) t ∘ _) ↔ _
        rw [hcomp])
    · refine (Formula.realize_iInf (M := Pointed M ϖ)).trans ?_
      rw [funext_iff]
      exact forall_congr' fun i => Formula.realize_equal (M := Pointed M ϖ)
  refine ⟨?_, ?_, ?_⟩
  · intro (v : Fin (X.m + (m + I.a)) → M) hv hdom
    obtain ⟨hdomX, hdomI⟩ := (hdom_iff v).mp hdom
    have hu : ∀ j, iRV (uOf v j) := fun j => hv _
    have hw : ∀ j, iRV (wOf v j) := fun j => hv _
    have hτ : ∀ j, iRV (τOf v j) := fun j => hv _
    obtain ⟨⟨t₁, ⟨ht₁RV, ht₁g⟩, ht₁u⟩, ht₁nz⟩ := hXgraph (uOf v) hu hdomX
    refine ⟨⟨Fin.append t₁ (wOf v), ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro i
      exact Fin.addCases (fun j => by simpa using ht₁RV j) (fun j => by simpa using hw j) i
    · rw [hgraph_iff]
      refine ⟨?_, funext fun i => by simp [tR]⟩
      have hL : tL (Fin.append t₁ (wOf v)) = t₁ := funext fun i => by simp [tL]
      rwa [hL]
    · rintro t' ⟨ht'RV, ht'g⟩
      obtain ⟨ht'L, ht'R⟩ := (hgraph_iff v t').mp ht'g
      have heL : tL t' = t₁ := ht₁u (tL t') ⟨fun i => ht'RV _, ht'L⟩
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa using congrFun heL j
      · simpa using congrFun ht'R j
    · intro t' ht'RV ht'g i
      obtain ⟨ht'L, ht'R⟩ := (hgraph_iff v t').mp ht'g
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · exact ht₁nz (tL t') (fun a => ht'RV _) ht'L j
      · have hwi : t' (Fin.natAdd r j) = wOf v j := congrFun ht'R j
        rw [hwi]
        exact hInz (wOf v) (τOf v) hw hτ hdomI j
  · intro t ht
    let split : (Fin (X.m + (m + I.a)) → M) → (Fin X.m → M) × (Fin m → M) × (Fin I.a → M) :=
      fun v => (uOf v, wOf v, τOf v)
    have hsplit_inj : Function.Injective split := by
      intro v₁ v₂ h
      have h1 : uOf v₁ = uOf v₂ := congrArg Prod.fst h
      have h2 : wOf v₁ = wOf v₂ := congrArg (fun p => p.2.1) h
      have h3 : τOf v₁ = τOf v₂ := congrArg (fun p => p.2.2) h
      funext j
      refine Fin.addCases (fun i => congrFun h1 i) (fun i => ?_) j
      exact Fin.addCases (fun a => congrFun h2 a) (fun a => congrFun h3 a) i
    let S₁ : Set (Fin X.m → M) :=
      {u | (∀ j, iRV (u j)) ∧ Holds ϖ X.dom (Sum.elim s u) ∧
        Holds ϖ X.graph (Sum.elim (Sum.elim s u) (tL t))}
    let S₃ : Set (Fin I.a → M) :=
      {τ | (∀ j, iRV (τ j)) ∧ ∃ w : Fin m → M, (∀ i, iRV (w i)) ∧ Holds ϖ I.dom (I.assignK w τ)}
    have hfinProd : (S₁ ×ˢ (({tR t} : Set (Fin m → M)) ×ˢ S₃)).Finite :=
      (hXfin (tL t) fun i => ht _).prod ((Set.finite_singleton (tR t)).prod hIfinTags)
    refine (hfinProd.preimage hsplit_inj.injOn).subset ?_
    rintro v ⟨hv, hdom, hgr⟩
    obtain ⟨hdomX, hdomI⟩ := (hdom_iff v).mp hdom
    obtain ⟨hgrX, hgrR⟩ := (hgraph_iff v t).mp hgr
    exact ⟨⟨fun j => hv _, hdomX, hgrX⟩, hgrR.symm, fun j => hv _, wOf v, fun j => hv _, hdomI⟩
  · intro j (v : Fin (X.m + (m + I.a)) → M) hv hdom
    obtain ⟨hdomX, hdomI⟩ := (hdom_iff v).mp hdom
    refine Fin.lastCases ?_ (fun j₀ => ?_) j
    · simp only [tensor, Fin.lastCases_last, PresCode.relabel]
      have hrel (z : M) :
          Holds ϖ (I.pres.graph.relabel (Sum.map (Sum.elim Sum.inl fun k => Sum.inr (Fin.natAdd X.m k)) id))
            (Sum.elim (Sum.elim s v) (fun _ => z)) ↔
            Holds ϖ I.pres.graph (Sum.elim (I.assignK (wOf v) (τOf v)) (fun _ => z)) := by
        have hcomp :
            Sum.elim (Sum.elim s v) (fun _ : Fin 1 => z) ∘
              Sum.map (Sum.elim Sum.inl fun k => Sum.inr (Fin.natAdd X.m k)) (id : Fin 1 → Fin 1) =
              Sum.elim (I.assignK (wOf v) (τOf v)) (fun _ : Fin 1 => z) := by
          funext idx
          rcases idx with a | k
          · exact congrFun (hassignI v) a
          · rfl
        exact (Formula.realize_relabel (M := Pointed M ϖ)).trans (by
          change Holds ϖ I.pres.graph
            (Sum.elim (Sum.elim s v) (fun _ : Fin 1 => z) ∘
              Sum.map (Sum.elim Sum.inl fun k => Sum.inr (Fin.natAdd X.m k)) (id : Fin 1 → Fin 1)) ↔ _
          rw [hcomp])
      obtain ⟨z₀, hz₀RV, hz₀nz, hz₀g, hz₀u⟩ :=
        hIpres (wOf v) (τOf v) (fun i => hv _) (fun i => hv _) hdomI
      refine ⟨⟨z₀, ⟨hz₀RV, (hrel z₀).mpr hz₀g⟩, fun z hz => hz₀u z hz.1 ((hrel z).mp hz.2)⟩, ?_⟩
      intro z hzRV hzg
      rw [hz₀u z hzRV ((hrel z).mp hzg)]
      exact hz₀nz
    · simp only [tensor, Fin.lastCases_castSucc, PresCode.relabel]
      have hrel (z : M) :
          Holds ϖ ((X.form.pres j₀).graph.relabel
              (Sum.map (Sum.elim Sum.inl fun k => Sum.inr (Fin.castAdd (m + I.a) k)) id))
            (Sum.elim (Sum.elim s v) (fun _ => z)) ↔
            Holds ϖ (X.form.pres j₀).graph (Sum.elim (Sum.elim s (uOf v)) (fun _ => z)) := by
        have hcomp :
            Sum.elim (Sum.elim s v) (fun _ : Fin 1 => z) ∘
              Sum.map (Sum.elim Sum.inl fun k => Sum.inr (Fin.castAdd (m + I.a) k)) (id : Fin 1 → Fin 1) =
              Sum.elim (Sum.elim s (uOf v)) (fun _ : Fin 1 => z) := by
          funext idx
          rcases idx with a | k
          · exact congrFun (hassignX v) a
          · rfl
        exact (Formula.realize_relabel (M := Pointed M ϖ)).trans (by
          change Holds ϖ (X.form.pres j₀).graph
            (Sum.elim (Sum.elim s v) (fun _ : Fin 1 => z) ∘
              Sum.map (Sum.elim Sum.inl fun k => Sum.inr (Fin.castAdd (m + I.a) k)) (id : Fin 1 → Fin 1)) ↔ _
          rw [hcomp])
      obtain ⟨⟨z₀, ⟨hz₀RV, hz₀g⟩, hz₀u⟩, hz₀nz⟩ := hXform j₀ (uOf v) (fun i => hv _) hdomX
      refine ⟨⟨z₀, ⟨hz₀RV, (hrel z₀).mpr hz₀g⟩, fun z hz => hz₀u z ⟨hz.1, (hrel z).mp hz.2⟩⟩, ?_⟩
      intro z hzRV hzg
      exact hz₀nz z hzRV ((hrel z).mp hzg)

private theorem vrvEqF_holds {M : Type} [LRV.Structure M] (ϖ : M) (a b : M) :
    Holds ϖ (vrvEqF (Term.var (0 : Fin 2)) (Term.var 1)) ![a, b] ↔ iLe (M := M) a b ∧ iLe (M := M) b a :=
  (Formula.realize_inf (M := Pointed M ϖ)).trans
    (and_congr
      (Formula.realize_rel₂ (L := LRVpt) (M := Pointed M ϖ) (R := Sum.inl Rel.rvLe))
      (Formula.realize_rel₂ (L := LRVpt) (M := Pointed M ϖ) (R := Sum.inl Rel.rvLe)))

private theorem pointedDefinableLocal {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (S : PaperBase M) (ϖ : M) (hϖ : ϖ ∈ S.base) {α β : Type}
    (s : α → M) (hs : ∀ i, s i ∈ S.base) (φ : LRVpt.Formula (α ⊕ β)) :
    (S.base : Set M).Definable LRV {v | Holds ϖ φ (Sum.elim s v)} := by
  let f : Unit ⊕ (α ⊕ β) → S.base ⊕ β :=
    Sum.elim (fun _ => Sum.inl ⟨ϖ, hϖ⟩) (Sum.map (fun i => ⟨s i, hs i⟩) id)
  let ψ : LRV.Formula (Unit ⊕ (α ⊕ β)) := BoundedFormula.constantsVarsEquiv φ
  refine Set.definable_iff_exists_formula_sum.mpr ⟨ψ.relabel f, ?_⟩
  ext v
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Formula.realize_relabel]
  have hf : Sum.elim (fun a : (S.base : Set M) => (a : M)) v ∘ f =
      Sum.elim (fun _ : Unit => ϖ) (Sum.elim s v) := by
    funext i
    rcases i with i | (i | i) <;> rfl
  rw [hf]
  exact (BoundedFormula.realize_constantsVarsEquiv
    (M := Pointed M ϖ) (φ := φ) (xs := Fin.elim0)).symm

private def gammaPowerLocal {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M) (n : ℕ) :
    GammaGroundVolumeForm hc S.toGammaGroundContext.base
      (GammaGroundDefSet.univ hc S.toGammaGroundContext.base (volumeGammaSpace hc)) :=
  match n with
  | 0 => gammaGroundOneForm _
  | n + 1 => (gammaPowerLocal hc S n).mul (GammaGroundMap.id _)

private theorem gammaPowerLocal_value {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M) (n : ℕ)
    (x : GammaGroundDefSet.univ hc S.toGammaGroundContext.base (volumeGammaSpace hc)) :
    gammaGroundFormValue (gammaPowerLocal hc S n) x = (show Γ M from x.val) ^ n := by
  induction n with
  | zero => rw [gammaPowerLocal, gammaGroundOneForm_value, pow_zero]
  | succ n ih =>
    rw [gammaPowerLocal, GammaGroundVolumeForm.mul_value, ih, pow_succ]
    rfl

private theorem gammaPowerLocal_bijective {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M) {n : ℕ} (hn : 0 < n) :
    Function.Bijective (gammaPowerLocal hc S n) := by
  constructor
  · intro x y h
    apply Subtype.ext
    apply (pow_left_strictMono (M := Γ M) hn.ne').injective
    change (show Γ M from x.val) ^ n = (show Γ M from y.val) ^ n
    rw [← gammaPowerLocal_value hc S n x, ← gammaPowerLocal_value hc S n y]
    exact congrArg (fun z => cast (gammaCarrier hc) z.val) h
  · intro y
    obtain ⟨x, hx⟩ :=
      SpecialTransformations.Section3.Values.gamma_pow_surjective n hn.ne' y.val
    refine ⟨⟨x, Set.mem_univ _⟩, ?_⟩
    apply Subtype.ext
    exact (gammaPowerLocal_value hc S n ⟨x, Set.mem_univ _⟩).trans hx

/-- A `GammaCode` satisfying `I.IsObject ϖ` whose tags lie in `S.base` realizes an object of
`μΓ[m]` (`GammaGroundMeasuredGammaObject`) over `S.toGammaGroundContext.base`. -/
theorem GammaCode.exists_realizesIn {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M)
    (ϖ : M) (hϖ : ϖ ∈ S.base) {m : ℕ} (I : GammaCode m)
    (hObj : I.IsObject ϖ) (hTags : I.HasBaseTags S ϖ) :
    ∃ W : GammaGroundMeasuredGammaObject hc S.toGammaGroundContext.base m,
      I.RealizesIn hc S.toGammaGroundContext.base ϖ W := by
  classical
  obtain ⟨hfinT, hnzW, hclosed, hpres, hpresConst⟩ := hObj
  let B := S.toGammaGroundContext.base
  let Q := (volumeGammaSpace hc).power (Fin m)
  let R := volumeGammaSpace hc
  let T : Set (Fin I.a → CanonicalRV.RVSort M) :=
    {τ | ∃ w : Fin m → M, (∀ j, iRV (w j)) ∧ Holds ϖ I.dom (I.assignK w (fun j => (τ j).val))}
  have hTfin : T.Finite := by
    refine (hfinT.preimage rvValues_injective.injOn).subset ?_
    rintro τ ⟨w, hw, hdom⟩
    exact ⟨fun j => (τ j).property, w, hw, hdom⟩
  let _ : Fintype T := hTfin.fintype
  let N := Fintype.card T
  let eT : Fin N ≃ T := (Fintype.equivFin T).symm
  let tag (i : Fin N) : Fin I.a → CanonicalRV.RVSort M := (eT i).val
  have htag_inj : Function.Injective tag :=
    Subtype.val_injective.comp eT.injective
  have htag_mem (i : Fin N) (j : Fin I.a) : (tag i j).val ∈ S.base := by
    obtain ⟨w, hw, hdom⟩ := (eT i).property
    exact hTags (fun k => (tag i k).val) (fun k => (tag i k).property) ⟨w, hw, hdom⟩ j
  have htag_def (i : Fin N) : GammaGroundDefinable hc B (rawRVSpace I.a) {tag i} := by
    apply (gammaGroundDefinable_iff_real S).mpr
    have hcoord (j : Fin I.a) :
        (S.base : Set M).Definable LRV {z : Fin I.a → M | z j = (tag i j).val} := by
      refine Set.definable_iff_exists_formula_sum.mpr
        ⟨(Term.var (Sum.inr j)).equal (Term.var (Sum.inl ⟨(tag i j).val, htag_mem i j⟩)), ?_⟩
      ext z
      simp [Set.mem_ofPred_eq]
    have hall : (S.base : Set M).Definable LRV {z : Fin I.a → M | ∀ j, z j = (tag i j).val} := by
      convert Set.definable_iInter_of_finite hcoord using 1
      ext z
      simp [Set.mem_ofPred_eq, Set.mem_iInter]
    have heq : (rawRVSpace I.a).preimage {tag i} =
        {z : Fin I.a → M | ∀ j, z j = (tag i j).val} := by
      ext z
      constructor
      · rintro ⟨hz, hdec⟩
        intro j
        have he := congrArg (fun u : Fin I.a → CanonicalRV.RVSort M => (u j).val) hdec
        exact (congrFun (rvValues_decode ⟨z, hz⟩) j).symm.trans he
      · intro hz
        have hdom : z ∈ (rawRVSpace I.a).domain :=
          ⟨tag i, funext fun j => (hz j).symm⟩
        refine ⟨hdom, ?_⟩
        exact rvValues_injective ((rvValues_decode ⟨z, hdom⟩).trans (funext hz))
    change (S.base : Set M).Definable LRV ((rawRVSpace I.a).preimage {tag i})
    rw [heq]
    exact hall
  have hdecode_eq (c₁ c₂ : Q.domain) :
      Q.decode c₁ = Q.decode c₂ ↔
        ∀ j : Fin m, Holds ϖ (vrvEqF (Term.var (0 : Fin 2)) (Term.var 1))
          ![(gammaCodeTuple c₁ j).val, (gammaCodeTuple c₂ j).val] := by
    rw [funext_iff]
    refine forall_congr' fun j => ?_
    rw [vrvEqF_holds]
    change SpecialTransformations.Section3.Values.gammaOf (gammaCodeTuple c₁ j)
        (c₁.property j).2 =
      SpecialTransformations.Section3.Values.gammaOf (gammaCodeTuple c₂ j)
        (c₂.property j).2 ↔ _
    exact ⟨fun h => (SpecialTransformations.Section3.Values.vrv_eq_iff _ _).mp
        (congrArg Subtype.val h),
      fun h => Subtype.ext ((SpecialTransformations.Section3.Values.vrv_eq_iff _ _).mpr h)⟩
  let domRel (i : Fin N) : LRVpt.Formula (Fin I.a ⊕ (Fin m × Fin 1)) :=
    I.dom.relabel (Sum.elim (fun a => a.elim (fun k => k.elim0) (fun k => k.elim0))
      (Fin.addCases (fun j => Sum.inr (j, 0)) (fun j => Sum.inl j)))
  have hdomRel (i : Fin N) (z : Fin m × Fin 1 → M) :
      Holds ϖ (domRel i) (Sum.elim (fun j => (tag i j).val) z) ↔
        Holds ϖ I.dom (I.assignK (fun j => z (j, 0)) (fun j => (tag i j).val)) := by
    refine (Formula.realize_relabel (M := Pointed M ϖ)).trans ?_
    have hcomp :
        Sum.elim (fun j => (tag i j).val) z ∘
          Sum.elim (fun a : Fin 0 ⊕ Fin 0 => a.elim (fun k => k.elim0) (fun k => k.elim0))
            (Fin.addCases (fun j => Sum.inr (j, 0)) (fun j => Sum.inl j)) =
          I.assignK (fun j => z (j, 0)) (fun j => (tag i j).val) := by
      funext idx
      rcases idx with a | j
      · exact a.elim (fun k => k.elim0) (fun k => k.elim0)
      · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
        · simp [GammaCode.assignK]
        · simp [GammaCode.assignK]
    exact Iff.of_eq (congrArg (Holds ϖ I.dom) hcomp)
  let pieceCarrier (i : Fin N) : Set Q.Carrier :=
    {g | ∃ c : Q.domain, Q.decode c = g ∧
      Holds ϖ I.dom (I.assignK (fun j => (gammaCodeTuple c j).val) (fun j => (tag i j).val))}
  have hpiece_preimage (i : Fin N) (c : Q.domain) :
      Q.decode c ∈ pieceCarrier i ↔
        Holds ϖ I.dom (I.assignK (fun j => (gammaCodeTuple c j).val) (fun j => (tag i j).val)) := by
    constructor
    · rintro ⟨c', hc', hdom'⟩
      exact hclosed (fun j => (gammaCodeTuple c' j).val) (fun j => (gammaCodeTuple c j).val)
        (fun j => (tag i j).val)
        (fun j => (c'.property j).1) (fun j => (c.property j).1) (fun j => (tag i j).property)
        (fun j => (c.property j).2) hdom' ((hdecode_eq c' c).mp hc')
    · intro hdom
      exact ⟨c, rfl, hdom⟩
  let piece (i : Fin N) : GammaGroundDefSet hc B Q :=
    ⟨pieceCarrier i, by
      apply (gammaGroundDefinable_iff_real S).mpr
      have h1 := pointedDefinableLocal S ϖ hϖ (fun j => (tag i j).val) (htag_mem i) (domRel i)
      change (S.base : Set M).Definable LRV _
      convert (Q.definable_domain (S.base : Set M)).inter h1 using 1
      ext z
      constructor
      · rintro ⟨hz, hm⟩
        exact ⟨hz, (hdomRel i z).mpr ((hpiece_preimage i ⟨z, hz⟩).mp hm)⟩
      · rintro ⟨hz, hm⟩
        exact ⟨hz, (hpiece_preimage i ⟨z, hz⟩).mpr ((hdomRel i z).mp hm)⟩⟩
  have hex (i : Fin N) (g : piece i) :
      ∃ γ : R.Carrier, ∀ c : Q.domain, Q.decode c = g.val →
        ∃ (t : M) (htRV : iRV t) (htnz : t ≠ iRVZero),
          Holds ϖ I.pres.graph
            (Sum.elim (I.assignK (fun j => (gammaCodeTuple c j).val) (fun j => (tag i j).val))
              (fun _ : Fin 1 => t)) ∧
          γ = SpecialTransformations.Section3.Values.gammaOf ⟨t, htRV⟩ htnz := by
    obtain ⟨c₀, hc₀, hdom₀⟩ := g.property
    obtain ⟨t₀, ht₀RV, ht₀nz, ht₀g, _⟩ :=
      hpres (fun j => (gammaCodeTuple c₀ j).val) (fun j => (tag i j).val)
        (fun j => (c₀.property j).1) (fun j => (tag i j).property) hdom₀
    refine ⟨SpecialTransformations.Section3.Values.gammaOf ⟨t₀, ht₀RV⟩ ht₀nz, fun c hc' => ?_⟩
    have hdomc :
        Holds ϖ I.dom (I.assignK (fun j => (gammaCodeTuple c j).val) (fun j => (tag i j).val)) :=
      (hpiece_preimage i c).mp (hc'.symm ▸ g.property)
    obtain ⟨t, htRV, htnz, htg, _⟩ :=
      hpres (fun j => (gammaCodeTuple c j).val) (fun j => (tag i j).val)
        (fun j => (c.property j).1) (fun j => (tag i j).property) hdomc
    have hvrv := hpresConst (fun j => (gammaCodeTuple c₀ j).val)
      (fun j => (gammaCodeTuple c j).val)
      (fun j => (tag i j).val) t₀ t (fun j => (c₀.property j).1) (fun j => (c.property j).1)
      (fun j => (tag i j).property) ht₀RV htRV hdom₀ hdomc
      ((hdecode_eq c₀ c).mp (hc₀.trans hc'.symm)) ht₀g htg
    have hγeq : SpecialTransformations.Section3.Values.gammaOf ⟨t₀, ht₀RV⟩ ht₀nz =
        SpecialTransformations.Section3.Values.gammaOf ⟨t, htRV⟩ htnz :=
      Subtype.ext ((SpecialTransformations.Section3.Values.vrv_eq_iff _ _).mpr
        ((vrvEqF_holds ϖ t₀ t).mp hvrv))
    exact ⟨t, htRV, htnz, htg, hγeq⟩
  let formPow (i : Fin N) : GammaGroundMap (piece i) (GammaGroundDefSet.univ hc B R) := by
    let fFun (g : piece i) : GammaGroundDefSet.univ hc B R := ⟨(hex i g).choose, Set.mem_univ _⟩
    refine ⟨fFun, ?_⟩
    apply (gammaGroundDefinable_iff_real S).mpr
    let α := (Fin m × Fin 1) ⊕ Fin 1
    let relPres : LRVpt.Formula (Fin I.a ⊕ (α ⊕ Fin 1)) :=
      (Relations.formula₁ (Sum.inl Rel.memRV) (Term.var (Sum.inr (Sum.inr 0)))) ⊓
      ((I.pres.graph.relabel (Sum.elim
        (Sum.elim (fun a => a.elim (fun k => k.elim0) (fun k => k.elim0))
          (Fin.addCases (fun j => Sum.inr (Sum.inl (Sum.inl (j, 0)))) (fun j => Sum.inl j)))
        (fun k => Sum.inr (Sum.inr k)))) ⊓
      vrvEqF (Term.var (Sum.inr (Sum.inl (Sum.inr 0)))) (Term.var (Sum.inr (Sum.inr 0))))
    have hrelPres (z : α → M) (y : Fin 1 → M) :
        Holds ϖ relPres (Sum.elim (fun j => (tag i j).val) (Sum.elim z y)) ↔
          iRV (y 0) ∧
          Holds ϖ I.pres.graph
            (Sum.elim (I.assignK (fun j => z (Sum.inl (j, 0))) (fun j => (tag i j).val)) y) ∧
          (iLe (M := M) (z (Sum.inr 0)) (y 0) ∧ iLe (M := M) (y 0) (z (Sum.inr 0))) := by
      have hcomp :
          Sum.elim (fun j => (tag i j).val) (Sum.elim z y) ∘
            Sum.elim
              (Sum.elim (fun a : Fin 0 ⊕ Fin 0 => a.elim (fun k => k.elim0) (fun k => k.elim0))
                (Fin.addCases (fun j => Sum.inr (Sum.inl (Sum.inl (j, 0)))) (fun j => Sum.inl j)))
              (fun k => Sum.inr (Sum.inr k)) =
            Sum.elim (I.assignK (fun j => z (Sum.inl (j, 0))) (fun j => (tag i j).val)) y := by
        funext idx
        rcases idx with (a | j) | k
        · exact a.elim (fun k => k.elim0) (fun k => k.elim0)
        · refine Fin.addCases (fun l => ?_) (fun l => ?_) j
          · simp [GammaCode.assignK]
          · simp [GammaCode.assignK]
        · rfl
      refine (Formula.realize_inf (M := Pointed M ϖ)).trans (and_congr ?_ ?_)
      · exact Formula.realize_rel₁ (L := LRVpt) (M := Pointed M ϖ) (R := Sum.inl Rel.memRV)
      · refine (Formula.realize_inf (M := Pointed M ϖ)).trans (and_congr ?_ ?_)
        · exact (Formula.realize_relabel (M := Pointed M ϖ)).trans
            (Iff.of_eq (congrArg (Holds ϖ I.pres.graph) hcomp))
        · exact (Formula.realize_inf (M := Pointed M ϖ)).trans
            (and_congr
              (Formula.realize_rel₂ (L := LRVpt) (M := Pointed M ϖ) (R := Sum.inl Rel.rvLe))
              (Formula.realize_rel₂ (L := LRVpt) (M := Pointed M ϖ) (R := Sum.inl Rel.rvLe)))
    have hD1 : (S.base : Set M).Definable LRV
        {p : α ⊕ Fin 1 → M | Holds ϖ relPres (Sum.elim (fun j => (tag i j).val) p)} :=
      pointedDefinableLocal S ϖ hϖ (fun j => (tag i j).val) (htag_mem i) relPres
    have hDex : (S.base : Set M).Definable LRV
        {z : α → M | ∃ y : Fin 1 → M, Holds ϖ relPres (Sum.elim (fun j => (tag i j).val) (Sum.elim z y))} :=
      hD1.exists_of_finite (β := Fin 1)
    have hDdom : (S.base : Set M).Definable LRV
        {z : α → M | Holds ϖ (domRel i) (Sum.elim (fun j => (tag i j).val) (z ∘ Sum.inl))} :=
      (pointedDefinableLocal S ϖ hϖ (fun j => (tag i j).val) (htag_mem i) (domRel i)).preimage_comp
        Sum.inl
    change (S.base : Set M).Definable LRV _
    convert ((Q.prod R).definable_domain (S.base : Set M)).inter (hDdom.inter hDex) using 1
    ext z
    constructor
    · rintro ⟨hz, g, hg1, hg2⟩
      have hg1' : Q.decode ⟨z ∘ Sum.inl, hz.1⟩ = g.val := hg1.symm
      have hdomz : Holds ϖ I.dom
          (I.assignK (fun j => z (Sum.inl (j, (0 : Fin 1)))) (fun j => (tag i j).val)) :=
        (hpiece_preimage i ⟨z ∘ Sum.inl, hz.1⟩).mp (hg1'.symm ▸ g.property)
      refine ⟨hz, (hdomRel i (z ∘ Sum.inl)).mpr hdomz, ?_⟩
      obtain ⟨t, htRV, htnz, htg, htγ⟩ := (hex i g).choose_spec ⟨z ∘ Sum.inl, hz.1⟩ hg1'
      refine ⟨fun _ => t, (hrelPres z (fun _ => t)).mpr ⟨htRV, htg, ?_⟩⟩
      have hReq : R.decode ⟨z ∘ Sum.inr, hz.2⟩ =
          SpecialTransformations.Section3.Values.gammaOf ⟨t, htRV⟩ htnz :=
        hg2.symm.trans htγ
      exact (SpecialTransformations.Section3.Values.vrv_eq_iff _ _).mp (congrArg Subtype.val hReq)
    · rintro ⟨hz, hdomz, y, hy⟩
      obtain ⟨hyRV, hyg, hle1, hle2⟩ := (hrelPres z y).mp hy
      have hdomz' : Holds ϖ I.dom
          (I.assignK (fun j => z (Sum.inl (j, (0 : Fin 1)))) (fun j => (tag i j).val)) :=
        (hdomRel i (z ∘ Sum.inl)).mp hdomz
      let g : piece i := ⟨Q.decode ⟨z ∘ Sum.inl, hz.1⟩, (hpiece_preimage i ⟨z ∘ Sum.inl, hz.1⟩).mpr hdomz'⟩
      refine ⟨hz, g, rfl, ?_⟩
      obtain ⟨t, htRV, htnz, htg, htγ⟩ := (hex i g).choose_spec ⟨z ∘ Sum.inl, hz.1⟩ rfl
      obtain ⟨t₁, _, _, ht₁g, ht₁u⟩ :=
        hpres (fun j => z (Sum.inl (j, (0 : Fin 1)))) (fun j => (tag i j).val)
          (fun j => (hz.1 j).1) (fun j => (tag i j).property) hdomz'
      have hyfun : y = fun _ => y 0 := funext fun k => congrArg y (Fin.eq_zero k)
      rw [hyfun] at hyg
      have hy_eq_t : y 0 = t := (ht₁u (y 0) hyRV hyg).trans (ht₁u t htRV htg).symm
      rw [hy_eq_t] at hle1 hle2
      change (fFun g).val = R.decode ⟨z ∘ Sum.inr, hz.2⟩
      change (hex i g).choose = SpecialTransformations.Section3.Values.gammaOf
        ⟨z (Sum.inr (0 : Fin 1)), hz.2.1⟩ hz.2.2
      rw [htγ]
      exact Subtype.ext ((SpecialTransformations.Section3.Values.vrv_eq_iff _ _).mpr ⟨hle2, hle1⟩)
  let form (i : Fin N) : GammaGroundVolumeForm hc B (piece i) :=
    ((gammaPowerLocal hc S I.pres.n).inverse (gammaPowerLocal_bijective hc S I.pres.pos)).comp
      (formPow i)
  let W : GammaGroundMeasuredGammaObject hc B m := ⟨⟨N, piece⟩, form⟩
  refine ⟨W, tag, htag_inj, htag_def, ?_, ?_⟩
  · intro w τ
    constructor
    · intro hdom
      have hτT : τ ∈ T := ⟨fun j => (w j).val, fun j => (w j).property, hdom⟩
      let i : Fin N := eT.symm ⟨τ, hτT⟩
      have hτeq : τ = tag i := by
        simp [tag, i]
      have hnz : ∀ j, (w j).val ≠ iRVZero :=
        hnzW (fun j => (w j).val) (fun j => (τ j).val) (fun j => (w j).property)
          (fun j => (τ j).property) hdom
      let c : Q.domain := ⟨fun p => (w p.1).val, fun j => ⟨(w j).property, hnz j⟩⟩
      refine ⟨i, hτeq, c, (hpiece_preimage i c).mpr ?_, funext fun _ => rfl⟩
      change Holds ϖ I.dom (I.assignK (fun j => (w j).val) (fun j => (tag i j).val))
      rw [← hτeq]
      exact hdom
    · rintro ⟨i, rfl, c, hcP, rfl⟩
      exact (hpiece_preimage i c).mp hcP
  · intro i c
    have hdomc :
        Holds ϖ I.dom (I.assignK (fun j => (gammaCodeTuple c.val j).val) (fun j => (tag i j).val)) :=
      (hpiece_preimage i c.val).mp c.property
    obtain ⟨t, htRV, htnz, htg, htu⟩ :=
      hpres (fun j => (gammaCodeTuple c.val j).val) (fun j => (tag i j).val)
        (fun j => (c.val.property j).1) (fun j => (tag i j).property) hdomc
    let tRV : DiamondIntegral.Section2.RV M :=
      ⟨⟨t, htRV⟩, fun h => htnz (congrArg Subtype.val h)⟩
    refine ⟨tRV, fun t' ht' => ⟨fun h => htu t' ht' h, fun h => h.symm ▸ htg⟩, ?_⟩
    let g : piece i := gammaGroundCodeDecode (piece i) c
    let root := (gammaPowerLocal hc S I.pres.n).inverse (gammaPowerLocal_bijective hc S I.pres.pos)
    have hpow : (gammaGroundFormValue (form i) g) ^ I.pres.n =
        gammaGroundFormValue (formPow i) g := by
      change (show Γ M from (root (formPow i g)).val) ^ I.pres.n = _
      rw [← gammaPowerLocal_value hc S I.pres.n]
      have hinv := GammaGroundMap.apply_inverse (gammaPowerLocal hc S I.pres.n)
        (gammaPowerLocal_bijective hc S I.pres.pos) (formPow i g)
      change (gammaPowerLocal hc S I.pres.n (root (formPow i g))).val = _
      rw [hinv]
      rfl
    rw [hpow]
    have hval : (formPow i g).val = SpecialTransformations.Section3.Values.gammaOf ⟨t, htRV⟩ htnz := by
      obtain ⟨t₁, h1, h2, ht₁g, ht₁eq⟩ := (hex i g).choose_spec c.val rfl
      have ht₁_eq : t₁ = t := htu t₁ h1 ht₁g
      subst ht₁_eq
      exact ht₁eq
    exact hval.trans (Subtype.ext rfl)

private theorem gammaGroundMeasuredTensorMap_eq_tensor
    {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M))
    (ground : SpecialTransformations.Section3.GammaParameters.Base (M := M))
    (ϖ : M) {r m : ℕ} (X : RVCode 0 0 r) (I : GammaCode m)
    (W_X : GammaGroundMeasuredRESObject hc ground r)
    (W_I : GammaGroundMeasuredGammaObject hc ground m)
    (W : GammaGroundMeasuredRVObject hc ground (r + m))
    (hX : X.RealizesIn hc ground ϖ noParams W_X.obj)
    (hI : I.RealizesIn hc ground ϖ W_I)
    (hW : (tensor X I).RealizesIn hc ground ϖ noParams W) :
    gammaGroundMeasuredTensorMap (hc := hc) (ground := ground)
        (gammaGroundMeasuredRESDirectSumClass W_X ⊗ₜ[GammaGroundMeasuredFiniteGammaPositiveSemiring hc ground]
          gammaGroundMeasuredGammaSemiringClass W_I) =
      gammaGroundMeasuredRVSemiringClass W := by
  classical
  rcases hI with ⟨tag, htag_inj, htag_def, hI_dom, hI_form⟩
  rw [gammaGroundMeasuredTensorMap_objects]
  rcases W with ⟨⟨mW, domW, volW, finW, nzW⟩, formW⟩
  have hmW : mW = X.m + (m + I.a) := hW.arity
  subst hmW
  let uOf (v : Fin (X.m + (m + I.a)) → CanonicalRV.RVSort M) :
      Fin W_X.obj.underlying.arity → CanonicalRV.RVSort M :=
    fun j => v (Fin.castAdd (m + I.a) (Fin.cast hX.arity j))
  let wOf (v : Fin (X.m + (m + I.a)) → CanonicalRV.RVSort M) :
      Fin m → CanonicalRV.RVSort M :=
    fun j => v (Fin.natAdd X.m (Fin.castAdd I.a j))
  let τOf (v : Fin (X.m + (m + I.a)) → CanonicalRV.RVSort M) :
      Fin I.a → CanonicalRV.RVSort M :=
    fun j => v (Fin.natAdd X.m (Fin.natAdd m j))
  have hdom_split (v : Fin (X.m + (m + I.a)) → CanonicalRV.RVSort M) :
      v ∈ domW.carrier ↔
        uOf v ∈ W_X.obj.underlying.domain.carrier ∧
        Holds ϖ I.dom (I.assignK (fun j => (wOf v j).val) (fun j => (τOf v j).val)) := by
    refine (hW.dom v).trans ?_
    have hXdom := hX.dom (fun j => v (Fin.castAdd (m + I.a) j))
    refine (Formula.realize_inf (M := Pointed M ϖ)).trans (and_congr ?_ ?_)
    · refine (Formula.realize_relabel (M := Pointed M ϖ)).trans ?_
      have hcomp :
          Sum.elim noParams (fun j => (v j).val) ∘
            Sum.elim Sum.inl (fun j => Sum.inr (Fin.castAdd (m + I.a) j)) =
            Sum.elim noParams (fun j => (v (Fin.castAdd (m + I.a) j)).val) := by
        funext idx; rcases idx with a | j <;> rfl
      exact (Iff.of_eq (congrArg (Holds ϖ X.dom) hcomp)).trans hXdom.symm
    · refine (Formula.realize_relabel (M := Pointed M ϖ)).trans ?_
      have hcomp :
          Sum.elim noParams (fun j => (v j).val) ∘
            Sum.elim Sum.inl (fun j => Sum.inr (Fin.natAdd X.m j)) =
            I.assignK (fun j => (wOf v j).val) (fun j => (τOf v j).val) := by
        funext idx
        rcases idx with a | j
        · exact a.elim (fun k => k.elim0) (fun k => k.elim0)
        · refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;> simp [GammaCode.assignK, wOf, τOf]
      exact Iff.of_eq (congrArg (Holds ϖ I.dom) hcomp)
  have hcode_of_mem (a : domW) :
      ∃ (i : Fin W_I.underlying.tags) (c : gammaGroundCodePreimage (W_I.underlying.piece i)),
        τOf a.val = tag i ∧ wOf a.val = gammaCodeTuple c.val := by
    obtain ⟨_, hIdom⟩ := (hdom_split a.val).mp a.property
    obtain ⟨i, hτ, c, hcP, hwc⟩ := (hI_dom (wOf a.val) (τOf a.val)).mp hIdom
    exact ⟨i, ⟨c, hcP⟩, hτ, hwc⟩
  have hcode_val_eq (i : Fin W_I.underlying.tags)
      (c : gammaGroundCodePreimage (W_I.underlying.piece i))
      (w : Fin m → CanonicalRV.RVSort M) (hw : w = gammaCodeTuple c.val) :
      (W_I.underlying.rvEncodeCode ⟨i, c⟩).val =
        rvAppend (rvFamilyTag (M := M) i) w := by
    subst hw
    funext idx
    refine Fin.addCases (fun k => ?_) (fun k => ?_) idx
    · change (gammaGroundRVFamilyTagMap i (W_I.underlying.rvPieces.piece i)
        ((gammaGroundGammaRVCodeBijection (W_I.underlying.piece i)).map c)).val (Fin.castAdd m k) = _
      simp [gammaGroundRVFamilyTagMap, GammaGroundMap.ofGlobal, rvFamilyTagMap, rvMapOfCode,
        Map.ofCodes, rvAppend]
    · change (gammaGroundRVFamilyTagMap i (W_I.underlying.rvPieces.piece i)
        ((gammaGroundGammaRVCodeBijection (W_I.underlying.piece i)).map c)).val (Fin.natAdd _ k) = _
      apply Subtype.ext
      simp only [gammaGroundRVFamilyTagMap, GammaGroundMap.ofGlobal, rvFamilyTagMap, rvMapOfCode,
        Map.ofCodes, rvAppend]
      rw [show Fin.natAdd W_I.underlying.rvPieces.tags k = Fin.natAdd W_I.underlying.tags k from rfl,
        Fin.append_right, Fin.append_right]
      rfl
  let toFun0 (a : domW) :
      W_X.obj.underlying.domain.prod W_I.rvLift.underlying.domain :=
    let i := (hcode_of_mem a).choose
    let c := (hcode_of_mem a).choose_spec.choose
    ⟨(uOf a.val, (W_I.underlying.rvEncodeCode ⟨i, c⟩).val),
      ((hdom_split a.val).mp a.property).1, (W_I.underlying.rvEncodeCode ⟨i, c⟩).property⟩
  let g_u := rvSelectCoordinates (fun j => Fin.castAdd (m + I.a) (Fin.cast hX.arity j))
    (DefSet.univ (rawRVSpace (M := M) (X.m + (m + I.a))) ground.real)
  let g_w := rvSelectCoordinates (fun j => Fin.natAdd X.m (Fin.castAdd I.a j))
    (DefSet.univ (rawRVSpace (M := M) (X.m + (m + I.a))) ground.real)
  let g_τ := rvSelectCoordinates (fun j => Fin.natAdd X.m (Fin.natAdd m j))
    (DefSet.univ (rawRVSpace (M := M) (X.m + (m + I.a))) ground.real)
  let pieceSlice (i : Fin W_I.underlying.tags) :
      GammaGroundDefSet hc ground (rawRVSpace (M := M) (X.m + (m + I.a))) :=
    ⟨{v | v ∈ domW.carrier ∧ τOf v = tag i},
      domW.definable.inter ((htag_def i).preimage g_τ)⟩
  let pieceGlobal (i : Fin W_I.underlying.tags) :=
    (g_u.pair ((rvFamilyTagMap i (DefSet.univ (rawRVSpace (M := M) m) ground.real)).comp g_w)).toUniv
  let pieceMap (i : Fin W_I.underlying.tags) :
      GammaGroundMap (pieceSlice i) (W_X.obj.underlying.domain.prod W_I.rvLift.underlying.domain) :=
    GammaGroundMap.ofGlobal (pieceSlice i) _ (pieceGlobal i) (fun a => by
      have haW : a.val ∈ domW.carrier := a.property.1
      have haτ : τOf a.val = tag i := a.property.2
      obtain ⟨i', c', hτ', hwc'⟩ := hcode_of_mem ⟨a.val, haW⟩
      have hii' : i' = i := htag_inj (hτ'.symm.trans haτ)
      subst hii'
      have hmem2 : rvAppend (rvFamilyTag (M := M) i') (wOf a.val) ∈
          W_I.rvLift.underlying.domain.carrier := by
        rw [← hcode_val_eq i' c' (wOf a.val) hwc']
        exact (W_I.underlying.rvEncodeCode ⟨i', c'⟩).property
      exact ⟨((hdom_split a.val).mp haW).1, hmem2⟩)
  let e0Map : GammaGroundMap domW (W_X.obj.underlying.domain.prod W_I.rvLift.underlying.domain) :=
    ⟨toFun0, by
      apply (GammaGroundDefinable.iUnion fun i => (pieceMap i).graph_definable).congr
      intro p
      constructor
      · intro hp
        obtain ⟨i, a, ha1, ha2⟩ := Set.mem_iUnion.mp hp
        refine ⟨⟨a.val, a.property.1⟩, ha1, ?_⟩
        rw [← ha2]
        apply Prod.ext
        · rfl
        · have hspec := (hcode_of_mem ⟨a.val, a.property.1⟩).choose_spec
          have hi_eq : (hcode_of_mem ⟨a.val, a.property.1⟩).choose = i :=
            htag_inj (hspec.choose_spec.1.symm.trans a.property.2)
          have hval := hcode_val_eq (hcode_of_mem ⟨a.val, a.property.1⟩).choose hspec.choose
            (wOf a.val) hspec.choose_spec.2
          change (W_I.underlying.rvEncodeCode ⟨_, _⟩).val = rvAppend (rvFamilyTag (M := M) i) (wOf a.val)
          rw [hval, hi_eq]
      · rintro ⟨a, ha1, ha2⟩
        let i := (hcode_of_mem a).choose
        have hspec := (hcode_of_mem a).choose_spec
        refine Set.mem_iUnion.mpr ⟨i, ⟨a.val, a.property, hspec.choose_spec.1⟩, ha1, ?_⟩
        rw [← ha2]
        apply Prod.ext
        · rfl
        · have hval := hcode_val_eq i hspec.choose (wOf a.val) hspec.choose_spec.2
          change rvAppend (rvFamilyTag (M := M) i) (wOf a.val) = (W_I.underlying.rvEncodeCode ⟨_, _⟩).val
          exact hval.symm⟩
  have he0_bij : Function.Bijective e0Map := by
    constructor
    · intro a₁ a₂ h
      have hu : uOf a₁.val = uOf a₂.val := congrArg (fun p => p.val.1) h
      have hz : (e0Map a₁).val.2 = (e0Map a₂).val.2 := congrArg (fun p => p.val.2) h
      have h1 := (hcode_of_mem a₁).choose_spec
      have h2 := (hcode_of_mem a₂).choose_spec
      have hz1 := hcode_val_eq (hcode_of_mem a₁).choose h1.choose (wOf a₁.val) h1.choose_spec.2
      have hz2 := hcode_val_eq (hcode_of_mem a₂).choose h2.choose (wOf a₂.val) h2.choose_spec.2
      change (W_I.underlying.rvEncodeCode _).val = (W_I.underlying.rvEncodeCode _).val at hz
      rw [hz1, hz2] at hz
      have htag_eq : rvFamilyTag (M := M) (hcode_of_mem a₁).choose =
          rvFamilyTag (M := M) (hcode_of_mem a₂).choose := by
        funext k
        simpa only [rvAppend, Fin.append_left] using congrFun hz (Fin.castAdd m k)
      have hi_eq : (hcode_of_mem a₁).choose = (hcode_of_mem a₂).choose :=
        rvFamilyTag_injective htag_eq
      have hw : wOf a₁.val = wOf a₂.val := by
        funext k
        simpa only [rvAppend, Fin.append_right] using congrFun hz (Fin.natAdd _ k)
      have hτ : τOf a₁.val = τOf a₂.val :=
        h1.choose_spec.1.trans ((congrArg tag hi_eq).trans h2.choose_spec.1.symm)
      apply Subtype.ext
      funext idx
      refine Fin.addCases (fun j => ?_) (fun j => ?_) idx
      · have hju := congrFun hu (Fin.cast hX.arity.symm j)
        exact (congrArg (fun x => a₁.val (Fin.castAdd (m + I.a) x)) (Fin.ext rfl)).symm.trans
          (hju.trans (congrArg (fun x => a₂.val (Fin.castAdd (m + I.a) x)) (Fin.ext rfl)))
      · refine Fin.addCases (fun k => congrFun hw k) (fun k => congrFun hτ k) j
    · rintro ⟨⟨u, z⟩, hu, hz⟩
      obtain ⟨⟨i, c⟩, hzc⟩ := W_I.underlying.rvEncodeCode_surjective ⟨z, hz⟩
      let v : Fin (X.m + (m + I.a)) → CanonicalRV.RVSort M :=
        Fin.append (fun j => u (Fin.cast hX.arity.symm j))
          (Fin.append (gammaCodeTuple c.val) (tag i))
      have hv_u : uOf v = u := by
        funext j
        simp only [uOf, v, Fin.append_left]
        exact congrArg u (Fin.ext rfl)
      have hv_w : wOf v = gammaCodeTuple c.val := by
        funext j
        simp only [wOf, v, Fin.append_right, Fin.append_left]
      have hv_τ : τOf v = tag i := by
        funext j
        simp only [τOf, v, Fin.append_right]
      have hv_mem : v ∈ domW.carrier :=
        (hdom_split v).mpr ⟨hv_u.symm ▸ hu,
          (hI_dom (wOf v) (τOf v)).mpr ⟨i, hv_τ, c.val, c.property, hv_w⟩⟩
      refine ⟨⟨v, hv_mem⟩, Subtype.ext (Prod.ext hv_u ?_)⟩
      have hspec := (hcode_of_mem ⟨v, hv_mem⟩).choose_spec
      have hi_eq : (hcode_of_mem ⟨v, hv_mem⟩).choose = i :=
        htag_inj (hspec.choose_spec.1.symm.trans hv_τ)
      have hval := hcode_val_eq (hcode_of_mem ⟨v, hv_mem⟩).choose hspec.choose
        (wOf v) hspec.choose_spec.2
      change (W_I.underlying.rvEncodeCode _).val = z
      rw [hval, hi_eq, hv_w, ← hcode_val_eq i c (gammaCodeTuple c.val) rfl, hzc]
  let e0 : GammaGroundBijection domW
      (W_X.obj.underlying.domain.prod W_I.rvLift.underlying.domain) := ⟨e0Map, he0_bij⟩
  let pack := gammaGroundRVPack W_X.obj.underlying.domain W_I.rvLift.underlying.domain
  let epack : GammaGroundBijection (W_X.obj.underlying.domain.prod W_I.rvLift.underlying.domain)
      (W_X.obj.product W_I.rvLift).underlying.domain :=
    ⟨pack.toImage, pack.toImage_bijective (gammaGroundRVPack_injective _ _)⟩
  let e := epack.comp e0
  refine (gammaGroundMeasuredRVSemiringClass_of_weight_bijection
    ⟨⟨X.m + (m + I.a), domW, volW, finW, nzW⟩, formW⟩ (W_X.obj.product W_I.rvLift) rfl e ?_).symm
  intro a
  let i := (hcode_of_mem a).choose
  let c := (hcode_of_mem a).choose_spec.choose
  have hτ : τOf a.val = tag i := (hcode_of_mem a).choose_spec.choose_spec.1
  have hwc : wOf a.val = gammaCodeTuple c.val := (hcode_of_mem a).choose_spec.choose_spec.2
  let uPt : W_X.obj.underlying.domain := ⟨uOf a.val, ((hdom_split a.val).mp a.property).1⟩
  have he_eq : e.map a = gammaGroundRVPackPair W_X.obj.underlying.domain W_I.rvLift.underlying.domain
      uPt (W_I.underlying.rvEncodeCode ⟨i, c⟩) := rfl
  rw [he_eq, GammaGroundMeasuredRVObject.product_combined_pair,
    gammaGroundMeasuredGammaLift_combined]
  unfold GammaGroundMeasuredRVObject.combinedWeight GammaGroundMeasuredGammaObject.combinedWeight
  -- 1. Identify the volume map `volW a` with `(W_X.obj.volume uPt, wOf a.val)`.
  have hvol_eq : ∀ k : Fin (r + m),
      ((volW a).val k).val =
        Fin.append (fun j => ((W_X.obj.underlying.volume uPt).val j).val)
          (fun j => (wOf a.val j).val) k := by
    have hvolG := (hW.graph a (fun k => ((volW a).val k).val)
      (fun k => ((volW a).val k).property)).mpr rfl
    obtain ⟨hGX, hGw⟩ := (Formula.realize_inf (M := Pointed M ϖ)).mp hvolG
    have hGX' : Holds ϖ X.graph
        (Sum.elim (Sum.elim noParams (fun j => (uPt.val (Fin.cast hX.arity.symm j)).val))
          (fun j => ((volW a).val (Fin.castAdd m j)).val)) := by
      have h1 := (Formula.realize_relabel (M := Pointed M ϖ)).mp hGX
      have hcomp :
          Sum.elim (Sum.elim noParams (fun j => (a.val (Fin.cast rfl j)).val))
              (fun k => ((volW a).val k).val) ∘
            Sum.elim (Sum.elim (fun j => Sum.inl (Sum.inl j))
              (fun j => Sum.inl (Sum.inr (Fin.castAdd (m + I.a) j))))
              (fun k => Sum.inr (Fin.castAdd m k)) =
            Sum.elim (Sum.elim noParams (fun j => (uPt.val (Fin.cast hX.arity.symm j)).val))
              (fun j => ((volW a).val (Fin.castAdd m j)).val) := by
        funext idx
        rcases idx with (b | j) | k
        · rfl
        · simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr, uPt, uOf]
          exact congrArg (fun x => (a.val (Fin.castAdd (m + I.a) x)).val) (Fin.ext rfl)
        · rfl
      exact (Iff.of_eq (congrArg (Holds ϖ X.graph) hcomp)).mp h1
    have hvolX := (hX.graph uPt (fun j => ((volW a).val (Fin.castAdd m j)).val)
      (fun j => ((volW a).val (Fin.castAdd m j)).property)).mp hGX'
    have hvolR : ∀ j : Fin m, ((volW a).val (Fin.natAdd r j)).val = (wOf a.val j).val := by
      intro j
      exact (Formula.realize_equal (M := Pointed M ϖ)).mp
        ((Formula.realize_iInf (M := Pointed M ϖ)).mp hGw j)
    intro k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · simpa only [Fin.append_left] using congrFun hvolX j
    · simpa only [Fin.append_right] using hvolR j
  have hprod_target :
      (∏ k : Fin (r + m),
        DiamondIntegral.Section2.rvFiniteValue
          (GammaGroundRVObject.target ⟨X.m + (m + I.a), domW, volW, finW, nzW⟩ a k)) =
      (∏ j : Fin r, DiamondIntegral.Section2.rvFiniteValue (W_X.obj.underlying.target uPt j)) *
        (∏ j : Fin m, W_I.underlying.coordinates (W_I.underlying.decode ⟨i, c⟩) j) := by
    rw [Fin.prod_univ_add]
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      apply congrArg DiamondIntegral.Section2.rvFiniteValue
      apply Subtype.ext; apply Subtype.ext
      exact (hvol_eq (Fin.castAdd m j)).trans (Fin.append_left _ _ j)
    · refine Finset.prod_congr rfl fun j _ => ?_
      apply Subtype.ext
      change SpecialTransformations.Section3.Values.vrv ((volW a).val (Fin.natAdd r j)) =
        SpecialTransformations.Section3.Values.vrv (gammaCodeTuple c.val j)
      apply congrArg SpecialTransformations.Section3.Values.vrv
      apply Subtype.ext
      exact (hvol_eq (Fin.natAdd r j)).trans
        ((Fin.append_right _ _ j).trans (congrArg (fun u => (u j).val) hwc))
  -- 2. Identify `gammaGroundFormValue formW a` with `form_X uPt * W_I.weight (decode ⟨i, c⟩)`.
  obtain ⟨γW, hγW, hprodW⟩ := hW.form a
  obtain ⟨γX, hγX, hprodX⟩ := hX.form uPt
  have hform_eq :
      gammaGroundFormValue formW a =
        gammaGroundFormValue W_X.obj.form uPt * W_I.weight (W_I.underlying.decode ⟨i, c⟩) := by
    rw [hprodW, hprodX]
    change (∏ j : Fin (X.form.r + 1), γW j) = _
    rw [Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      obtain ⟨tW, htW, hpowW⟩ := hγW (Fin.castSucc j)
      obtain ⟨tX, htX, hpowX⟩ := hγX j
      have ht_eq : tW = tX := by
        have h1 := (htW tW.val.val tW.val.property).mpr rfl
        have h1' : Holds ϖ ((X.form.pres j).graph.relabel
            (Sum.map (Sum.elim Sum.inl fun k => Sum.inr (Fin.castAdd (m + I.a) k)) id))
            (Sum.elim (Sum.elim noParams fun k => (a.val (Fin.cast rfl k)).val)
              (fun _ : Fin 1 => tW.val.val)) := by
          simpa only [tensor, Fin.lastCases_castSucc, PresCode.relabel] using h1
        have h1'' := (Formula.realize_relabel (M := Pointed M ϖ)).mp h1'
        have hcomp :
            Sum.elim (Sum.elim noParams (fun k => (a.val (Fin.cast rfl k)).val))
                (fun _ : Fin 1 => tW.val.val) ∘
              Sum.map (Sum.elim Sum.inl fun k => Sum.inr (Fin.castAdd (m + I.a) k))
                (id : Fin 1 → Fin 1) =
              Sum.elim (Sum.elim noParams (fun k => (uPt.val (Fin.cast hX.arity.symm k)).val))
                (fun _ : Fin 1 => tW.val.val) := by
          funext idx
          rcases idx with (b | k) | k
          · rfl
          · simp only [Function.comp_apply, Sum.map_inl, Sum.elim_inl, Sum.elim_inr, uPt, uOf]
            exact congrArg (fun x => (a.val (Fin.castAdd (m + I.a) x)).val) (Fin.ext rfl)
          · rfl
        have h2 := (Iff.of_eq (congrArg (Holds ϖ (X.form.pres j).graph) hcomp)).mp h1''
        exact Subtype.ext (Subtype.ext ((htX tW.val.val tW.val.property).mp h2))
      apply (pow_left_strictMono (M := Γ M) (X.form.pres j).pos.ne').injective
      have hpowW' : γW (Fin.castSucc j) ^ (X.form.pres j).n =
          DiamondIntegral.Section2.rvFiniteValue tW := by
        simpa only [tensor, Fin.lastCases_castSucc, PresCode.relabel] using hpowW
      exact hpowW'.trans (ht_eq ▸ hpowX.symm)
    · obtain ⟨tW, htW, hpowW⟩ := hγW (Fin.last X.form.r)
      obtain ⟨tI, htI, hpowI⟩ := hI_form i c
      have ht_eq : tW = tI := by
        have h1 := (htW tW.val.val tW.val.property).mpr rfl
        have h1' : Holds ϖ (I.pres.graph.relabel
            (Sum.map (Sum.elim Sum.inl fun k => Sum.inr (Fin.natAdd X.m k)) id))
            (Sum.elim (Sum.elim noParams fun k => (a.val (Fin.cast rfl k)).val)
              (fun _ : Fin 1 => tW.val.val)) := by
          simpa only [tensor, Fin.lastCases_last, PresCode.relabel] using h1
        have h1'' := (Formula.realize_relabel (M := Pointed M ϖ)).mp h1'
        have hcomp :
            Sum.elim (Sum.elim noParams (fun k => (a.val (Fin.cast rfl k)).val))
                (fun _ : Fin 1 => tW.val.val) ∘
              Sum.map (Sum.elim Sum.inl fun k => Sum.inr (Fin.natAdd X.m k))
                (id : Fin 1 → Fin 1) =
              Sum.elim (I.assignK (fun k => (gammaCodeTuple c.val k).val) (fun k => (tag i k).val))
                (fun _ : Fin 1 => tW.val.val) := by
          funext idx
          rcases idx with (b | k) | k
          · exact b.elim (fun l => l.elim0) (fun l => l.elim0)
          · refine Fin.addCases (fun l => ?_) (fun l => ?_) k
            · simp only [Function.comp_apply, Sum.map_inl, Sum.elim_inl, Sum.elim_inr,
                GammaCode.assignK, Fin.append_left]
              exact congrArg (fun u => (u l).val) hwc
            · simp only [Function.comp_apply, Sum.map_inl, Sum.elim_inl, Sum.elim_inr,
                GammaCode.assignK, Fin.append_right]
              exact congrArg (fun u => (u l).val) hτ
          · rfl
        have h2 := (Iff.of_eq (congrArg (Holds ϖ I.pres.graph) hcomp)).mp h1''
        exact Subtype.ext (Subtype.ext ((htI tW.val.val tW.val.property).mp h2))
      apply (pow_left_strictMono (M := Γ M) I.pres.pos.ne').injective
      have hpowW' : γW (Fin.last X.form.r) ^ I.pres.n =
          DiamondIntegral.Section2.rvFiniteValue tW := by
        simpa only [tensor, Fin.lastCases_last, PresCode.relabel] using hpowW
      exact hpowW'.trans (ht_eq ▸ hpowI.symm)
  rw [hform_eq, hprod_target]
  exact mul_mul_mul_comm _ _ _ _

private theorem tensor_exists_realizes {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M) (hU : ModelsTheory ϖ ACVFpt)
    (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)
    {r m : ℕ} (X : RVCode 0 0 r) (I : GammaCode m)
    (h : ∀ (K : Type) [LRV.Structure K] (p : K), ModelsTheory p ACVFpt →
      IsRVObject X p ∧ I.IsObject p) :
    ∃ W : GammaGroundMeasuredRVObject hc S.toGammaGroundContext.base (r + m),
      (tensor X I).RealizesIn hc S.toGammaGroundContext.base ϖ noParams W := by
  have hϖ : ϖ ∈ S.base := by
    rw [hS]
    exact SpecialTransformations.Section3.subset_definableClosure ({ϖ} : Set M) (Set.mem_singleton ϖ)
  have hfam : (tensor X I).IsFamily ⊤ ϖ :=
    tensor_isFamily ϖ X I (h M ϖ hU).1 (h M ϖ hU).2
  exact (tensor X I).exists_realizesIn hc S ϖ hϖ ⊤ hfam noParams
    ⟨fun i => i.elim0, fun i => i.elim0⟩
    (fun i => i.elim (fun j => j.elim0) (fun j => j.elim0))
    (Formula.realize_top.mpr trivial)

theorem prop41Composite : Prop41Composite := by
  refine ⟨?_, compositeTranslate_values⟩
  intro M _ _ hc _ G _ _ hv ϖ hU S hS hhens
  obtain ⟨ev, _, hev, _, _⟩ := germ_hom (G := G) hc hv ϖ hU S hS hhens
  have hϖ : ϖ ∈ S.base := by
    rw [hS]
    exact SpecialTransformations.Section3.subset_definableClosure ({ϖ} : Set M) (Set.mem_singleton ϖ)
  have hproduct {r m : ℕ} (X : RVCode 0 0 r) (I : GammaCode m)
      (hX : X.IsQF) (hI : I.IsQF)
      (h : ∀ (K : Type) [LRV.Structure K] (p : K), ModelsTheory p ACVFpt →
        IsRVObject X p ∧ I.IsObject p)
      (W : GammaGroundMeasuredRVObject hc S.toGammaGroundContext.base (r + m))
      (hW : (tensor X I).RealizesIn hc S.toGammaGroundContext.base ϖ noParams W) :
      ev (specializationClass (S := S) W) =
        (tensorProductValue X I : Filter.Germ largeP ℝ≥0∞) :=
    (hev W _ (tensor_isQF X I hX hI) hW).trans
      (Filter.Germ.coe_eq.mpr ((eventually_largeP_iff _).mpr (prop41_1 X I hX hI h)))
  have hpsi {r m : ℕ} (X : RVCode 0 0 r) (I : GammaCode m)
      (hX : X.IsQF) (hI : I.IsQF)
      (h : ∀ (K : Type) [LRV.Structure K] (p : K), ModelsTheory p ACVFpt →
        IsRVObject X p ∧ I.IsObject p)
      (W_X : GammaGroundMeasuredRESObject hc S.toGammaGroundContext.base r)
      (W_I : GammaGroundMeasuredGammaObject hc S.toGammaGroundContext.base m)
      (hWX : X.RealizesIn hc S.toGammaGroundContext.base ϖ noParams W_X.obj)
      (hWI : I.RealizesIn hc S.toGammaGroundContext.base ϖ W_I) :
      (ev.comp (tensorToSpecialization hc S))
        (gammaGroundMeasuredRESDirectSumClass W_X ⊗ₜ[GammaGroundMeasuredFiniteGammaPositiveSemiring hc S.toGammaGroundContext.base]
          gammaGroundMeasuredGammaSemiringClass W_I) =
        (tensorProductValue X I : Filter.Germ largeP ℝ≥0∞) := by
    obtain ⟨W, hW⟩ := tensor_exists_realizes hc ϖ hU S hS X I h
    have hμ := gammaGroundMeasuredTensorMap_eq_tensor hc S.toGammaGroundContext.base ϖ X I W_X W_I W
      hWX hWI hW
    change ev ((gammaGroundMeasuredRVSpecialCongruence hc S.toGammaGroundContext.base).mk'
      (gammaGroundMeasuredTensorMap (hc := hc) (ground := S.toGammaGroundContext.base) _)) = _
    rw [hμ]
    exact hproduct X I hX hI h W hW
  refine ⟨ev, hev,
    fun X I hX hI h => ⟨tensor_exists_realizes hc ϖ hU S hS X I h, hproduct X I hX hI h⟩,
    ?_, ?_, ?_⟩
  · intro r m X I J hJ δS i c h
    have hnumber := compositeTranslate_values X I J hJ δS i c h
    obtain ⟨hX, hI, hJqf, _, _, hdata⟩ := h
    have hXI : ∀ (K : Type) [LRV.Structure K] (p : K), ModelsTheory p ACVFpt →
        IsRVObject X p ∧ I.IsObject p := fun K _ p hp => ⟨(hdata K p hp).1, (hdata K p hp).2.1⟩
    have hXJ : ∀ (K : Type) [LRV.Structure K] (p : K), ModelsTheory p ACVFpt →
        IsRVObject X p ∧ J.IsObject p := fun K _ p hp => ⟨(hdata K p hp).1, (hdata K p hp).2.2.1⟩
    refine ⟨tensor_exists_realizes hc ϖ hU S hS X I hXI,
      tensor_exists_realizes hc ϖ hU S hS X J hXJ, fun W W' hW hW' => ?_⟩
    rw [hproduct X I hX hI hXI W hW, hproduct X J hX hJqf hXJ W' hW']
    exact Filter.Germ.coe_eq.mpr ((eventually_largeP_iff _).mpr hnumber)
  · intro r m X I hX hI h
    refine ⟨fun hTags => I.exists_realizesIn hc S ϖ hϖ (h M ϖ hU).2 hTags,
      fun W_X W_I hWX hWI => ⟨fun W hW =>
        gammaGroundMeasuredTensorMap_eq_tensor hc S.toGammaGroundContext.base ϖ X I W_X W_I W
          hWX hWI hW,
        hpsi X I hX hI h W_X W_I hWX hWI⟩⟩
  · intro r m X I J hJ δS i c h
    have hnumber := compositeTranslate_values X I J hJ δS i c h
    obtain ⟨hX, hI, hJqf, _, _, hdata⟩ := h
    have hXI : ∀ (K : Type) [LRV.Structure K] (p : K), ModelsTheory p ACVFpt →
        IsRVObject X p ∧ I.IsObject p := fun K _ p hp => ⟨(hdata K p hp).1, (hdata K p hp).2.1⟩
    have hXJ : ∀ (K : Type) [LRV.Structure K] (p : K), ModelsTheory p ACVFpt →
        IsRVObject X p ∧ J.IsObject p := fun K _ p hp => ⟨(hdata K p hp).1, (hdata K p hp).2.2.1⟩
    refine ⟨fun hTagsI => I.exists_realizesIn hc S ϖ hϖ (hXI M ϖ hU).2 hTagsI,
      fun hTagsJ => J.exists_realizesIn hc S ϖ hϖ (hXJ M ϖ hU).2 hTagsJ,
      fun W_X W_I W_J hWX hWI hWJ => ?_⟩
    rw [hpsi X I hX hI hXI W_X W_I hWX hWI, hpsi X J hX hJqf hXJ W_X W_J hWX hWJ]
    exact Filter.Germ.coe_eq.mpr ((eventually_largeP_iff _).mpr hnumber)

end SpecializingHK.PaperII.Section4
