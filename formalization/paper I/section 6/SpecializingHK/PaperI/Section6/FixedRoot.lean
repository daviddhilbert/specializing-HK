import SpecializingHK.PaperI.Section6.FixedRootTransfer

/-!
# Paper I, §6: fixed-root form of the last sentence of Theorem 6.3

In Theorem 6.3 (`\label{num:family}`), the paper states its last sentence at the *fixed* root `ϑ`
of the fixed saturated, strongly homogeneous ambient model `𝕌`:

> "If `𝕊_{E,ϖ}⟨c⟩` is a base for every `c ∈ C`, for instance if `C ⊆ VF^r`, then the hypotheses of
> (1)–(3) hold if the respective relations hold over these bases."

Here `𝕌` is given as a `PointedAmbient` (obtainable from any `R₀ : HenRealization` via
`R₀.toPointedAmbient` or directly from primitive `ACVF(0,0)` data via `PointedAmbient.ofModel00`),
`θ ∈ U.M` is a root of `P` (`IsRootAt U.ϖ P θ`), and `𝕊_{E,ϖ}⟨c⟩ = dcl(U.ϖ, θ, c)` is
`ambientParamPaperBase U θ c (hbase c hc hC)` (or `ambientGeneratedPaperBase` unconditionally when
`q = 0`, i.e. `C ⊆ VF^r`).

* `hypotheses_6_3_{1,2,3}_of_fixed_root`: deduce the all-realizations, all-roots hypotheses of
  `theorem_6_3_{1,2,3}` from the respective fixed-root relations over `𝕊_{E,ϖ}⟨c⟩` in `𝕌`.
* `theorem_6_3_{1,2,3}_fixed_root`: compose `hypotheses_6_3_{1,2,3}_of_fixed_root` with
  `theorem_6_3_{1,2,3}` to obtain the eventual local-field conclusions `EventuallyOnRoots`.
* `hypotheses_6_3_{1,2,3}_of_fixed_root_vf` and `theorem_6_3_{1,2,3}_fixed_root_vf`: the
  unconditional `C ⊆ VF^r` (`q = 0`) specializations requiring no `IsBase` hypothesis.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3
open DiamondIntegral.Section3

namespace SpecializingHK.PaperI.Section6

open Section2 Section4

variable {p q k : ℕ}

/-! ## General `C`: fixed-root hypothesis implications -/

/-- **Theorem 6.3, last sentence (part (3), fixed-root hypothesis implication).** If in one fixed
`PointedAmbient` `U` at one fixed root `θ` of `P`, for every sorted `c` with `C(θ, c)`,
`𝕊_{E,ϖ}⟨c⟩ = dcl(U.ϖ, θ, c)` is a base and the codes `A`, `D` realize objects over `𝕊_{E,ϖ}⟨c⟩`
with the same measured VF semiring class, then the all-realizations hypothesis of `theorem_6_3_3`
holds. -/
theorem hypotheses_6_3_3_of_fixed_root
    (P : Polynomial ℤ) (hP : Irreducible (polyQ P))
    (C : LRVpt.Formula (Params (p + 1) q)) (hC : C.IsQF)
    (U : PointedAmbient) {θ : U.M} (hθ : IsRootAt U.ϖ P θ)
    (A D : VFCode (p + 1) q k)
    (hbase : ∀ c : Params p q → U.M, IsSorted c → Holds U.ϖ C (pack θ c) →
      IsBase (ambientParamBase U θ c))
    (hrel : ∀ (c : Params p q → U.M) (hc : IsSorted c) (hCc : Holds U.ϖ C (pack θ c)),
      let S₀ := ambientParamPaperBase U θ c (hbase c hc hCc)
      ∃ A₀ D₀ : GammaGroundMeasuredVFData U.hc S₀.toGammaGroundContext.base k,
        A.RealizesIn U.hc S₀.toGammaGroundContext.base U.ϖ (pack θ c) A₀ ∧
        D.RealizesIn U.hc S₀.toGammaGroundContext.base U.ϖ (pack θ c) D₀ ∧
        gammaGroundMeasuredVFSemiringClass S₀.toGammaGroundContext U.hc U.hv A₀ =
          gammaGroundMeasuredVFSemiringClass S₀.toGammaGroundContext U.hc U.hv D₀) :
    ∀ R : HenRealization, OnRootFibres R.basePt P C fun s =>
      let a := Subtype.val ∘ s
      ∃ A' D' : VFCode.Obj R k, A.Realizes R a A' ∧ D.Realizes R a D' ∧
        gammaGroundMeasuredVFSemiringClass R.S.toGammaGroundContext R.hc R.hv A' =
          gammaGroundMeasuredVFSemiringClass R.S.toGammaGroundContext R.hc R.hv D' := by
  intro R y hy s hs hCs
  obtain ⟨c, hc, hCc, htype⟩ :=
    exists_param_samePointedType_of_holds U hP hC hθ R hy s hs hCs
  let S₀ := ambientParamPaperBase U θ c (hbase c hc hCc)
  have hS₀ : (S₀.base : Set U.M) = definableClosure (insert U.ϖ (Set.range (pack θ c))) :=
    ambientParamBase_coe_eq_dcl_pack U θ c
  obtain ⟨A₀, D₀, hA₀, hD₀, hclass₀⟩ := hrel c hc hCc
  let a : Params (p + 1) q → R.M := Subtype.val ∘ pack y s
  have ha : ∀ i, a i ∈ R.S.base := fun i => (pack y s i).property
  obtain ⟨A', hA'⟩ :=
    vfCode_realizes_of_samePointedType U S₀.toGammaGroundContext.base R A (pack θ c) a ha htype
      A₀ hA₀
  obtain ⟨D', hD'⟩ :=
    vfCode_realizes_of_samePointedType U S₀.toGammaGroundContext.base R D (pack θ c) a ha htype
      D₀ hD₀
  refine ⟨A', D', hA', hD', ?_⟩
  rw [vfSemiringClass_eq_iff_vfClass_eq R.hc R.hv R.S]
  have hvf₀ := (vfSemiringClass_eq_iff_vfClass_eq U.hc U.hv S₀ A₀ D₀).mp hclass₀
  exact transfer_measuredVFClass_eq U S₀ (pack θ c) hS₀ R a ha htype A D hA₀ hD₀ hA' hD' hvf₀

/-- **Theorem 6.3, last sentence (part (2), fixed-root hypothesis implication).** If in one fixed
`PointedAmbient` `U` at one fixed root `θ` of `P`, for every sorted `c` with `C(θ, c)`,
`𝕊_{E,ϖ}⟨c⟩ = dcl(U.ϖ, θ, c)` is a base and `A`, `V` realize objects over `𝕊_{E,ϖ}⟨c⟩` satisfying
`∫₊^μ [A₀] = [V₀] / μI_sp`, then the all-realizations hypothesis of `theorem_6_3_2` holds. -/
theorem hypotheses_6_3_2_of_fixed_root
    (P : Polynomial ℤ) (hP : Irreducible (polyQ P))
    (C : LRVpt.Formula (Params (p + 1) q)) (hC : C.IsQF)
    (U : PointedAmbient) {θ : U.M} (hθ : IsRootAt U.ϖ P θ)
    (A : VFCode (p + 1) q k) (V : RVCode (p + 1) q k)
    (hbase : ∀ c : Params p q → U.M, IsSorted c → Holds U.ϖ C (pack θ c) →
      IsBase (ambientParamBase U θ c))
    (hrel : ∀ (c : Params p q → U.M) (hc : IsSorted c) (hCc : Holds U.ϖ C (pack θ c)),
      let S₀ := ambientParamPaperBase U θ c (hbase c hc hCc)
      ∃ (A₀ : GammaGroundMeasuredVFData U.hc S₀.toGammaGroundContext.base k)
        (V₀ : GammaGroundMeasuredRVObject U.hc S₀.toGammaGroundContext.base k),
        A.RealizesIn U.hc S₀.toGammaGroundContext.base U.ϖ (pack θ c) A₀ ∧
        V.RealizesIn U.hc S₀.toGammaGroundContext.base U.ϖ (pack θ c) V₀ ∧
        gammaGroundMeasuredPositiveIntegral
            (completedGammaGroundMeasuredLiftInput S₀.toGammaGroundContext U.hc U.hv)
            (gammaGroundMeasuredVFSemiringClass S₀.toGammaGroundContext U.hc U.hv A₀) =
          (gammaGroundMeasuredRVSpecialCongruence U.hc S₀.toGammaGroundContext.base).mk'
            (gammaGroundMeasuredRVSemiringClass V₀)) :
    ∀ R : HenRealization, OnRootFibres R.basePt P C fun s =>
      let a := Subtype.val ∘ s
      ∃ (A' : VFCode.Obj R k) (V' : RVCode.Obj R k),
        A.Realizes R a A' ∧ V.Realizes R a V' ∧ IntegralEq R A' V' := by
  intro R y hy s hs hCs
  obtain ⟨c, hc, hCc, htype⟩ :=
    exists_param_samePointedType_of_holds U hP hC hθ R hy s hs hCs
  let S₀ := ambientParamPaperBase U θ c (hbase c hc hCc)
  have hS₀ : (S₀.base : Set U.M) = definableClosure (insert U.ϖ (Set.range (pack θ c))) :=
    ambientParamBase_coe_eq_dcl_pack U θ c
  obtain ⟨A₀, V₀, hA₀, hV₀, hint₀⟩ := hrel c hc hCc
  let a : Params (p + 1) q → R.M := Subtype.val ∘ pack y s
  have ha : ∀ i, a i ∈ R.S.base := fun i => (pack y s i).property
  obtain ⟨A', hA'⟩ :=
    vfCode_realizes_of_samePointedType U S₀.toGammaGroundContext.base R A (pack θ c) a ha htype
      A₀ hA₀
  obtain ⟨V', hV'⟩ :=
    rvCode_realizes_of_samePointedType U S₀.toGammaGroundContext.base R V (pack θ c) a ha htype
      V₀ hV₀
  refine ⟨A', V', hA', hV', ?_⟩
  unfold IntegralEq
  rw [positiveIntegral_eq_iff_lift_vfClass_eq R.hc R.hv R.S]
  have hvf₀ := (positiveIntegral_eq_iff_lift_vfClass_eq U.hc U.hv S₀ A₀ V₀).mp hint₀
  exact transfer_measuredVFClass_eq U S₀ (pack θ c) hS₀ R a ha htype A V.lift
    hA₀ (realizesIn_lift hV₀) hA' (realizesIn_lift hV') hvf₀

/-- **Theorem 6.3, last sentence (part (1), fixed-root hypothesis implication).** If in one fixed
`PointedAmbient` `U` at one fixed root `θ` of `P`, for every sorted `c` with `C(θ, c)`,
`𝕊_{E,ϖ}⟨c⟩ = dcl(U.ϖ, θ, c)` is a base and `V₁`, `V₂` realize objects over `𝕊_{E,ϖ}⟨c⟩` whose
classes are congruent modulo `μI_sp`, then the all-realizations hypothesis of `theorem_6_3_1`
holds. -/
theorem hypotheses_6_3_1_of_fixed_root
    (P : Polynomial ℤ) (hP : Irreducible (polyQ P))
    (C : LRVpt.Formula (Params (p + 1) q)) (hC : C.IsQF)
    (U : PointedAmbient) {θ : U.M} (hθ : IsRootAt U.ϖ P θ)
    (V₁ V₂ : RVCode (p + 1) q k)
    (hbase : ∀ c : Params p q → U.M, IsSorted c → Holds U.ϖ C (pack θ c) →
      IsBase (ambientParamBase U θ c))
    (hrel : ∀ (c : Params p q → U.M) (hc : IsSorted c) (hCc : Holds U.ϖ C (pack θ c)),
      let S₀ := ambientParamPaperBase U θ c (hbase c hc hCc)
      ∃ W₁ W₂ : GammaGroundMeasuredRVObject U.hc S₀.toGammaGroundContext.base k,
        V₁.RealizesIn U.hc S₀.toGammaGroundContext.base U.ϖ (pack θ c) W₁ ∧
        V₂.RealizesIn U.hc S₀.toGammaGroundContext.base U.ϖ (pack θ c) W₂ ∧
        gammaGroundMeasuredRVFixedSpecialCongruence S₀.toGammaGroundContext U.hc k
          (gammaGroundMeasuredRVClass W₁) (gammaGroundMeasuredRVClass W₂)) :
    ∀ R : HenRealization, OnRootFibres R.basePt P C fun s =>
      let a := Subtype.val ∘ s
      ∃ W₁' W₂' : RVCode.Obj R k, V₁.Realizes R a W₁' ∧ V₂.Realizes R a W₂' ∧
        gammaGroundMeasuredRVFixedSpecialCongruence R.S.toGammaGroundContext R.hc k
          (gammaGroundMeasuredRVClass W₁') (gammaGroundMeasuredRVClass W₂') := by
  intro R y hy s hs hCs
  obtain ⟨c, hc, hCc, htype⟩ :=
    exists_param_samePointedType_of_holds U hP hC hθ R hy s hs hCs
  let S₀ := ambientParamPaperBase U θ c (hbase c hc hCc)
  have hS₀ : (S₀.base : Set U.M) = definableClosure (insert U.ϖ (Set.range (pack θ c))) :=
    ambientParamBase_coe_eq_dcl_pack U θ c
  obtain ⟨W₁, W₂, hW₁, hW₂, hcong₀⟩ := hrel c hc hCc
  let a : Params (p + 1) q → R.M := Subtype.val ∘ pack y s
  have ha : ∀ i, a i ∈ R.S.base := fun i => (pack y s i).property
  obtain ⟨W₁', hW₁'⟩ :=
    rvCode_realizes_of_samePointedType U S₀.toGammaGroundContext.base R V₁ (pack θ c) a ha htype
      W₁ hW₁
  obtain ⟨W₂', hW₂'⟩ :=
    rvCode_realizes_of_samePointedType U S₀.toGammaGroundContext.base R V₂ (pack θ c) a ha htype
      W₂ hW₂
  refine ⟨W₁', W₂', hW₁', hW₂', ?_⟩
  rw [fixedSpecialCongruence_iff_lift_vfClass_eq R.hc R.hv R.S]
  have hvf₀ := (fixedSpecialCongruence_iff_lift_vfClass_eq U.hc U.hv S₀ W₁ W₂).mp hcong₀
  exact transfer_measuredVFClass_eq U S₀ (pack θ c) hS₀ R a ha htype V₁.lift V₂.lift
    (realizesIn_lift hW₁) (realizesIn_lift hW₂)
    (realizesIn_lift hW₁') (realizesIn_lift hW₂') hvf₀

/-! ## General `C`: Theorem 6.3(1)–(3) from fixed-root hypotheses -/

/-- **Theorem 6.3 (1), fixed-root form.** Checking `μI_sp`-congruence over `𝕊_{E,ϖ}⟨c⟩` at the fixed
root `θ` in `U` yields eventual equality of RV evaluations on rooted local fields. -/
theorem theorem_6_3_1_fixed_root
    (P : Polynomial ℤ) (hP : Irreducible (polyQ P))
    (C : LRVpt.Formula (Params (p + 1) q)) (hC : C.IsQF)
    (U : PointedAmbient) {θ : U.M} (hθ : IsRootAt U.ϖ P θ)
    (V₁ V₂ : RVCode (p + 1) q k) (hV₁ : V₁.IsQF) (hV₂ : V₂.IsQF)
    (hbase : ∀ c : Params p q → U.M, IsSorted c → Holds U.ϖ C (pack θ c) →
      IsBase (ambientParamBase U θ c))
    (hrel : ∀ (c : Params p q → U.M) (hc : IsSorted c) (hCc : Holds U.ϖ C (pack θ c)),
      let S₀ := ambientParamPaperBase U θ c (hbase c hc hCc)
      ∃ W₁ W₂ : GammaGroundMeasuredRVObject U.hc S₀.toGammaGroundContext.base k,
        V₁.RealizesIn U.hc S₀.toGammaGroundContext.base U.ϖ (pack θ c) W₁ ∧
        V₂.RealizesIn U.hc S₀.toGammaGroundContext.base U.ϖ (pack θ c) W₂ ∧
        gammaGroundMeasuredRVFixedSpecialCongruence S₀.toGammaGroundContext U.hc k
          (gammaGroundMeasuredRVClass W₁) (gammaGroundMeasuredRVClass W₂)) :
    EventuallyOnRoots P C (fun L u t => V₁.evL L u t = V₂.evL L u t) :=
  theorem_6_3_1 P C hC V₁ V₂ hV₁ hV₂
    (hypotheses_6_3_1_of_fixed_root P hP C hC U hθ V₁ V₂ hbase hrel)

/-- **Theorem 6.3 (2), fixed-root form.** Checking `∫₊^μ [A_c] = [V_c] / μI_sp` over `𝕊_{E,ϖ}⟨c⟩`
at the fixed root `θ` in `U` yields eventual equality `vol_L(A_c) = ev_L(V_c)` on rooted local
fields. -/
theorem theorem_6_3_2_fixed_root
    (P : Polynomial ℤ) (hP : Irreducible (polyQ P))
    (C : LRVpt.Formula (Params (p + 1) q)) (hC : C.IsQF)
    (U : PointedAmbient) {θ : U.M} (hθ : IsRootAt U.ϖ P θ)
    (A : VFCode (p + 1) q k) (V : RVCode (p + 1) q k) (hA : A.IsQF) (hV : V.IsQF)
    (hbase : ∀ c : Params p q → U.M, IsSorted c → Holds U.ϖ C (pack θ c) →
      IsBase (ambientParamBase U θ c))
    (hrel : ∀ (c : Params p q → U.M) (hc : IsSorted c) (hCc : Holds U.ϖ C (pack θ c)),
      let S₀ := ambientParamPaperBase U θ c (hbase c hc hCc)
      ∃ (A₀ : GammaGroundMeasuredVFData U.hc S₀.toGammaGroundContext.base k)
        (V₀ : GammaGroundMeasuredRVObject U.hc S₀.toGammaGroundContext.base k),
        A.RealizesIn U.hc S₀.toGammaGroundContext.base U.ϖ (pack θ c) A₀ ∧
        V.RealizesIn U.hc S₀.toGammaGroundContext.base U.ϖ (pack θ c) V₀ ∧
        gammaGroundMeasuredPositiveIntegral
            (completedGammaGroundMeasuredLiftInput S₀.toGammaGroundContext U.hc U.hv)
            (gammaGroundMeasuredVFSemiringClass S₀.toGammaGroundContext U.hc U.hv A₀) =
          (gammaGroundMeasuredRVSpecialCongruence U.hc S₀.toGammaGroundContext.base).mk'
            (gammaGroundMeasuredRVSemiringClass V₀)) :
    EventuallyOnRoots P C (fun L u t => A.volL L u t = V.evL L u t) :=
  theorem_6_3_2 P C hC A V hA hV
    (hypotheses_6_3_2_of_fixed_root P hP C hC U hθ A V hbase hrel)

/-- **Theorem 6.3 (3), fixed-root form.** Checking measured VF semiring class equality over
`𝕊_{E,ϖ}⟨c⟩` at the fixed root `θ` in `U` yields eventual equality of volumes on rooted local
fields. -/
theorem theorem_6_3_3_fixed_root
    (P : Polynomial ℤ) (hP : Irreducible (polyQ P))
    (C : LRVpt.Formula (Params (p + 1) q)) (hC : C.IsQF)
    (U : PointedAmbient) {θ : U.M} (hθ : IsRootAt U.ϖ P θ)
    (A D : VFCode (p + 1) q k) (hA : A.IsQF) (hD : D.IsQF)
    (hbase : ∀ c : Params p q → U.M, IsSorted c → Holds U.ϖ C (pack θ c) →
      IsBase (ambientParamBase U θ c))
    (hrel : ∀ (c : Params p q → U.M) (hc : IsSorted c) (hCc : Holds U.ϖ C (pack θ c)),
      let S₀ := ambientParamPaperBase U θ c (hbase c hc hCc)
      ∃ A₀ D₀ : GammaGroundMeasuredVFData U.hc S₀.toGammaGroundContext.base k,
        A.RealizesIn U.hc S₀.toGammaGroundContext.base U.ϖ (pack θ c) A₀ ∧
        D.RealizesIn U.hc S₀.toGammaGroundContext.base U.ϖ (pack θ c) D₀ ∧
        gammaGroundMeasuredVFSemiringClass S₀.toGammaGroundContext U.hc U.hv A₀ =
          gammaGroundMeasuredVFSemiringClass S₀.toGammaGroundContext U.hc U.hv D₀) :
    EventuallyOnRoots P C (fun L u t => A.volL L u t = D.volL L u t) :=
  theorem_6_3_3 P C hC A D hA hD
    (hypotheses_6_3_3_of_fixed_root P hP C hC U hθ A D hbase hrel)

/-! ## Unconditional `C ⊆ VF^r` (`q = 0`) fixed-root specializations -/

/-- **Theorem 6.3, last sentence (part (1), `C ⊆ VF^r` fixed-root hypothesis implication).** For
`q = 0`, `𝕊_{E,ϖ}⟨c⟩` is unconditionally a `PaperBase` (`ambientGeneratedPaperBase`), with no
`IsBase` or `HenselizationInput` assumption. -/
theorem hypotheses_6_3_1_of_fixed_root_vf
    (P : Polynomial ℤ) (hP : Irreducible (polyQ P))
    (C : LRVpt.Formula (Params (p + 1) 0)) (hC : C.IsQF)
    (U : PointedAmbient) {θ : U.M} (hθ : IsRootAt U.ϖ P θ)
    (V₁ V₂ : RVCode (p + 1) 0 k)
    (hrel : ∀ (c : Params p 0 → U.M) (hc : IsSorted c), Holds U.ϖ C (pack θ c) →
      let S₀ := ambientGeneratedPaperBase U θ c (isVF_of_isRootAt hθ) hc
      ∃ W₁ W₂ : GammaGroundMeasuredRVObject U.hc S₀.toGammaGroundContext.base k,
        V₁.RealizesIn U.hc S₀.toGammaGroundContext.base U.ϖ (pack θ c) W₁ ∧
        V₂.RealizesIn U.hc S₀.toGammaGroundContext.base U.ϖ (pack θ c) W₂ ∧
        gammaGroundMeasuredRVFixedSpecialCongruence S₀.toGammaGroundContext U.hc k
          (gammaGroundMeasuredRVClass W₁) (gammaGroundMeasuredRVClass W₂)) :
    ∀ R : HenRealization, OnRootFibres R.basePt P C fun s =>
      let a := Subtype.val ∘ s
      ∃ W₁' W₂' : RVCode.Obj R k, V₁.Realizes R a W₁' ∧ V₂.Realizes R a W₂' ∧
        gammaGroundMeasuredRVFixedSpecialCongruence R.S.toGammaGroundContext R.hc k
          (gammaGroundMeasuredRVClass W₁') (gammaGroundMeasuredRVClass W₂') :=
  hypotheses_6_3_1_of_fixed_root P hP C hC U hθ V₁ V₂
    (fun c hc _ => ambientParamBase_isBase_of_vf U θ c (isVF_of_isRootAt hθ) hc)
    (fun c hc hCc => hrel c hc hCc)

/-- **Theorem 6.3, last sentence (part (2), `C ⊆ VF^r` fixed-root hypothesis implication).** -/
theorem hypotheses_6_3_2_of_fixed_root_vf
    (P : Polynomial ℤ) (hP : Irreducible (polyQ P))
    (C : LRVpt.Formula (Params (p + 1) 0)) (hC : C.IsQF)
    (U : PointedAmbient) {θ : U.M} (hθ : IsRootAt U.ϖ P θ)
    (A : VFCode (p + 1) 0 k) (V : RVCode (p + 1) 0 k)
    (hrel : ∀ (c : Params p 0 → U.M) (hc : IsSorted c), Holds U.ϖ C (pack θ c) →
      let S₀ := ambientGeneratedPaperBase U θ c (isVF_of_isRootAt hθ) hc
      ∃ (A₀ : GammaGroundMeasuredVFData U.hc S₀.toGammaGroundContext.base k)
        (V₀ : GammaGroundMeasuredRVObject U.hc S₀.toGammaGroundContext.base k),
        A.RealizesIn U.hc S₀.toGammaGroundContext.base U.ϖ (pack θ c) A₀ ∧
        V.RealizesIn U.hc S₀.toGammaGroundContext.base U.ϖ (pack θ c) V₀ ∧
        gammaGroundMeasuredPositiveIntegral
            (completedGammaGroundMeasuredLiftInput S₀.toGammaGroundContext U.hc U.hv)
            (gammaGroundMeasuredVFSemiringClass S₀.toGammaGroundContext U.hc U.hv A₀) =
          (gammaGroundMeasuredRVSpecialCongruence U.hc S₀.toGammaGroundContext.base).mk'
            (gammaGroundMeasuredRVSemiringClass V₀)) :
    ∀ R : HenRealization, OnRootFibres R.basePt P C fun s =>
      let a := Subtype.val ∘ s
      ∃ (A' : VFCode.Obj R k) (V' : RVCode.Obj R k),
        A.Realizes R a A' ∧ V.Realizes R a V' ∧ IntegralEq R A' V' :=
  hypotheses_6_3_2_of_fixed_root P hP C hC U hθ A V
    (fun c hc _ => ambientParamBase_isBase_of_vf U θ c (isVF_of_isRootAt hθ) hc)
    (fun c hc hCc => hrel c hc hCc)

/-- **Theorem 6.3, last sentence (part (3), `C ⊆ VF^r` fixed-root hypothesis implication).** -/
theorem hypotheses_6_3_3_of_fixed_root_vf
    (P : Polynomial ℤ) (hP : Irreducible (polyQ P))
    (C : LRVpt.Formula (Params (p + 1) 0)) (hC : C.IsQF)
    (U : PointedAmbient) {θ : U.M} (hθ : IsRootAt U.ϖ P θ)
    (A D : VFCode (p + 1) 0 k)
    (hrel : ∀ (c : Params p 0 → U.M) (hc : IsSorted c), Holds U.ϖ C (pack θ c) →
      let S₀ := ambientGeneratedPaperBase U θ c (isVF_of_isRootAt hθ) hc
      ∃ A₀ D₀ : GammaGroundMeasuredVFData U.hc S₀.toGammaGroundContext.base k,
        A.RealizesIn U.hc S₀.toGammaGroundContext.base U.ϖ (pack θ c) A₀ ∧
        D.RealizesIn U.hc S₀.toGammaGroundContext.base U.ϖ (pack θ c) D₀ ∧
        gammaGroundMeasuredVFSemiringClass S₀.toGammaGroundContext U.hc U.hv A₀ =
          gammaGroundMeasuredVFSemiringClass S₀.toGammaGroundContext U.hc U.hv D₀) :
    ∀ R : HenRealization, OnRootFibres R.basePt P C fun s =>
      let a := Subtype.val ∘ s
      ∃ A' D' : VFCode.Obj R k, A.Realizes R a A' ∧ D.Realizes R a D' ∧
        gammaGroundMeasuredVFSemiringClass R.S.toGammaGroundContext R.hc R.hv A' =
          gammaGroundMeasuredVFSemiringClass R.S.toGammaGroundContext R.hc R.hv D' :=
  hypotheses_6_3_3_of_fixed_root P hP C hC U hθ A D
    (fun c hc _ => ambientParamBase_isBase_of_vf U θ c (isVF_of_isRootAt hθ) hc)
    (fun c hc hCc => hrel c hc hCc)

/-- **Theorem 6.3 (1), unconditional `C ⊆ VF^r` fixed-root form.** -/
theorem theorem_6_3_1_fixed_root_vf
    (P : Polynomial ℤ) (hP : Irreducible (polyQ P))
    (C : LRVpt.Formula (Params (p + 1) 0)) (hC : C.IsQF)
    (U : PointedAmbient) {θ : U.M} (hθ : IsRootAt U.ϖ P θ)
    (V₁ V₂ : RVCode (p + 1) 0 k) (hV₁ : V₁.IsQF) (hV₂ : V₂.IsQF)
    (hrel : ∀ (c : Params p 0 → U.M) (hc : IsSorted c), Holds U.ϖ C (pack θ c) →
      let S₀ := ambientGeneratedPaperBase U θ c (isVF_of_isRootAt hθ) hc
      ∃ W₁ W₂ : GammaGroundMeasuredRVObject U.hc S₀.toGammaGroundContext.base k,
        V₁.RealizesIn U.hc S₀.toGammaGroundContext.base U.ϖ (pack θ c) W₁ ∧
        V₂.RealizesIn U.hc S₀.toGammaGroundContext.base U.ϖ (pack θ c) W₂ ∧
        gammaGroundMeasuredRVFixedSpecialCongruence S₀.toGammaGroundContext U.hc k
          (gammaGroundMeasuredRVClass W₁) (gammaGroundMeasuredRVClass W₂)) :
    EventuallyOnRoots P C (fun L u t => V₁.evL L u t = V₂.evL L u t) :=
  theorem_6_3_1 P C hC V₁ V₂ hV₁ hV₂
    (hypotheses_6_3_1_of_fixed_root_vf P hP C hC U hθ V₁ V₂ hrel)

/-- **Theorem 6.3 (2), unconditional `C ⊆ VF^r` fixed-root form.** -/
theorem theorem_6_3_2_fixed_root_vf
    (P : Polynomial ℤ) (hP : Irreducible (polyQ P))
    (C : LRVpt.Formula (Params (p + 1) 0)) (hC : C.IsQF)
    (U : PointedAmbient) {θ : U.M} (hθ : IsRootAt U.ϖ P θ)
    (A : VFCode (p + 1) 0 k) (V : RVCode (p + 1) 0 k) (hA : A.IsQF) (hV : V.IsQF)
    (hrel : ∀ (c : Params p 0 → U.M) (hc : IsSorted c), Holds U.ϖ C (pack θ c) →
      let S₀ := ambientGeneratedPaperBase U θ c (isVF_of_isRootAt hθ) hc
      ∃ (A₀ : GammaGroundMeasuredVFData U.hc S₀.toGammaGroundContext.base k)
        (V₀ : GammaGroundMeasuredRVObject U.hc S₀.toGammaGroundContext.base k),
        A.RealizesIn U.hc S₀.toGammaGroundContext.base U.ϖ (pack θ c) A₀ ∧
        V.RealizesIn U.hc S₀.toGammaGroundContext.base U.ϖ (pack θ c) V₀ ∧
        gammaGroundMeasuredPositiveIntegral
            (completedGammaGroundMeasuredLiftInput S₀.toGammaGroundContext U.hc U.hv)
            (gammaGroundMeasuredVFSemiringClass S₀.toGammaGroundContext U.hc U.hv A₀) =
          (gammaGroundMeasuredRVSpecialCongruence U.hc S₀.toGammaGroundContext.base).mk'
            (gammaGroundMeasuredRVSemiringClass V₀)) :
    EventuallyOnRoots P C (fun L u t => A.volL L u t = V.evL L u t) :=
  theorem_6_3_2 P C hC A V hA hV
    (hypotheses_6_3_2_of_fixed_root_vf P hP C hC U hθ A V hrel)

/-- **Theorem 6.3 (3), unconditional `C ⊆ VF^r` fixed-root form.** -/
theorem theorem_6_3_3_fixed_root_vf
    (P : Polynomial ℤ) (hP : Irreducible (polyQ P))
    (C : LRVpt.Formula (Params (p + 1) 0)) (hC : C.IsQF)
    (U : PointedAmbient) {θ : U.M} (hθ : IsRootAt U.ϖ P θ)
    (A D : VFCode (p + 1) 0 k) (hA : A.IsQF) (hD : D.IsQF)
    (hrel : ∀ (c : Params p 0 → U.M) (hc : IsSorted c), Holds U.ϖ C (pack θ c) →
      let S₀ := ambientGeneratedPaperBase U θ c (isVF_of_isRootAt hθ) hc
      ∃ A₀ D₀ : GammaGroundMeasuredVFData U.hc S₀.toGammaGroundContext.base k,
        A.RealizesIn U.hc S₀.toGammaGroundContext.base U.ϖ (pack θ c) A₀ ∧
        D.RealizesIn U.hc S₀.toGammaGroundContext.base U.ϖ (pack θ c) D₀ ∧
        gammaGroundMeasuredVFSemiringClass S₀.toGammaGroundContext U.hc U.hv A₀ =
          gammaGroundMeasuredVFSemiringClass S₀.toGammaGroundContext U.hc U.hv D₀) :
    EventuallyOnRoots P C (fun L u t => A.volL L u t = D.volL L u t) :=
  theorem_6_3_3 P C hC A D hA hD
    (hypotheses_6_3_3_of_fixed_root_vf P hP C hC U hθ A D hrel)

end SpecializingHK.PaperI.Section6
