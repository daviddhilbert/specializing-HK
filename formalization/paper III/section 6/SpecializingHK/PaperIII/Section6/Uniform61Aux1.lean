import SpecializingHK.PaperIII.Section6.KCC61
import SpecializingHK.PaperIII.Section3.Uniform
import SpecializingHK.PaperIII.Section3.Closure
import SpecializingHK.PaperIII.Section3.AfterProp37
import SpecializingHK.PaperIII.Section3.AfterProp37Dist

/-!
# Paper III, Remark 6.1 (1): auxiliary combinators for §3.4 and Proposition 3.7 over `𝕊_{E,ϖ}`

Technical helpers supporting `Uniform61Aux2.lean` and `Uniform61.lean`:

* **Basic tuple, formula, local-box, and `IsSpecOfE` helpers**: `nonzeroParamE`, `inBoxL_iff_vL`,
  `glue_inBoxL_E`, `cubeAdditiveOnRange_of_coh_E`, `eventually_holds_vf_E`, `nonzero_of_IsSpecOfE`,
  `exists_nonzero_spec_of_mem_E`, and `localVal_le_of_IsSpecOfE`.
* **Equivalence `KCC U ≃ IFn U 0`**: `kccToIFn0`, together with `integralIFn_kccToIFn0`,
  `kccToIFn0_integralIFn`, `kccToIFn0_kccSmul`, and `kccSmul_mk_eq`.
* **Definable-family combinators on `KCCFamily`**:
  * `KCCFamily.relabel` (pulling back parameters along `σ : Fin p → Fin p'`);
  * `KCCFamily.sliceParam` (moving the first `m` point coordinates into parameter slots, yielding
    pointwise evaluation at `n = 0` and slicing of `1 + n` representatives at `m = 1`);
  * `KCCFamily.mulOPow` (multiplying by the open-cube volume factor `oPowCode n`);
  * `KCCFamily.restrictBall` (restricting to an open cube `𝔬(a, v(c))`), plus local slice/value
    lemmas for `ClosureAux.restrictBoxKCCFamily`;
  * `KCCFamily.twist` (phase-twisting `d ↦ d - a · x`, compatible with `twistIFn` and
    `UniformAux.spPsi_shift`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language Filter MeasureTheory
open scoped ENNReal Topology
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section2 (VF RVInfinity Gamma)
open DiamondIntegral.Section3 (GammaGroundContext GammaGroundMeasuredVFData)
open DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section7
open FourierSection2 FourierSection3.Bdd FourierSection4.Bdd FourierSection5.Bdd

namespace SpecializingHK.PaperIII.Section6

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5
open SpecializingHK.PaperI.Section6
open SpecializingHK.PaperII.Section5 (Psi IsSchwartzBruhat cube fracIdeal isOpen_fracIdeal dot)
open SpecializingHK.PaperII.Section5.CertificateCodes
open SpecializingHK.PaperIII.Section3

/-! ### Basic tuple, formula, and local-box helpers -/

section BasicHelpers

theorem append_one_one {α : Type*} (a b : α) :
    Fin.append (![a] : Fin 1 → α) (![b] : Fin 1 → α) = ![a, b] := by
  funext i; fin_cases i <;> rfl

theorem append_one_two {α : Type*} (a b c : α) :
    Fin.append (![a] : Fin 1 → α) (![b, c] : Fin 2 → α) = ![a, b, c] := by
  funext i; fin_cases i <;> rfl

theorem isQF_iInf_E {α : Type} {r : ℕ} {φ : Fin r → LRVpt.Formula α}
    (hφ : ∀ i, (φ i).IsQF) : (Formula.iInf φ).IsQF := by
  have fold (xs : List (Fin r)) : ((xs.map φ).foldr (· ⊓ ·) ⊤).IsQF := by
    induction xs with
    | nil => exact BoundedFormula.IsQF.top
    | cons i xs ih => exact (hφ i).inf ih
  exact fold _

/-- Quantifier-free formula asserting that the `i`-th `VF` parameter is nonzero. -/
def nonzeroParamE {p : ℕ} (i : Fin p) : LRVpt.Formula (Fin p ⊕ Fin 0) :=
  ∼ ((PtTerm.rv (Term.var (Sum.inl i))).equal PtTerm.rvZero)

theorem nonzeroParamE_isQF {p : ℕ} (i : Fin p) : (nonzeroParamE i).IsQF :=
  (BoundedFormula.IsAtomic.equal _ _).isQF.not

theorem holds_nonzeroParamE_model {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (ϖ : M) {p : ℕ} (b : Fin p → VF M) (i : Fin p) :
    Holds ϖ (nonzeroParamE i) (vfAssign b) ↔ b i ≠ 0 := by
  rw [nonzeroParamE, Holds, Formula.realize_not, Formula.realize_equal,
    SchwartzAux.realize_ptRV']
  have hR : (PtTerm.rvZero : LRVpt.Term _).realize (M := Pointed M ϖ) (vfAssign b) =
      iRVZero := by
    change Structure.funMap (L := LRV) (M := M) Fn.rvZero _ = _
    exact congrArg (Structure.funMap (L := LRV) (M := M) Fn.rvZero) (Subsingleton.elim _ Fin.elim0)
  rw [hR]
  exact not_congr (CanonicalRV.encodedRv_zero_iff (b i))

theorem holdsAt_nonzeroParamE_local (L : PointedLocalField) {p : ℕ}
    (b : Fin p → L.carrier) (i : Fin p) :
    L.HoldsAt (nonzeroParamE i) b Fin.elim0 ↔ b i ≠ 0 := by
  rw [PointedLocalField.HoldsAt, nonzeroParamE, Holds, Formula.realize_not, Formula.realize_equal,
    SchwartzAux.realize_ptRV']
  have hR : (PtTerm.rvZero : LRVpt.Term (Fin p ⊕ Fin 0)).realize (M := Pointed L.K L.pt)
      (L.assign b Fin.elim0) = iRVZero := by
    change Structure.funMap (L := LRV) (M := L.K) Fn.rvZero
      (fun j : Fin 0 => ((Fin.elim0 j : LRVpt.Term (Fin p ⊕ Fin 0)).realize
        (M := Pointed L.K L.pt) (L.assign b Fin.elim0))) =
      Structure.funMap (L := LRV) (M := L.K) Fn.rvZero Fin.elim0
    exact congrArg (Structure.funMap (L := LRV) (M := L.K) Fn.rvZero) (funext fun j => j.elim0)
  rw [hR]
  change (iRv (Sum.inl (b i) : L.K) ≠ iRVZero) ↔ b i ≠ 0
  rw [ACVFQE.Models.ConcreteValued.rvMap_eq, ACVFQE.Models.ConcreteValued.rvZero_eq]
  by_cases hb : b i = 0 <;> simp [RVCalc.rv, hb]

theorem inBoxL_iff_vL {L : PointedLocalField} {n : ℕ} {e : L.carrier} (he : e ≠ 0)
    (x : Fin n → L.carrier) :
    InBoxL e x ↔ ∀ i, vL L.carrier (x i) ≤ vL L.carrier e :=
  UniformAux.ord_le_iff_vL_le L.carrier he x

theorem exists_inBoxL_E {L : PointedLocalField} {n : ℕ} (x : Fin n → L.carrier) :
    ∃ e : L.carrier, e ≠ 0 ∧ InBoxL e x := by
  obtain ⟨e, he, hle, _⟩ := UniformAux.exists_vL_bound_pair L.carrier x x
  exact ⟨e, he, (inBoxL_iff_vL he x).mpr hle⟩

theorem isOpen_inBoxL_E {L : PointedLocalField} {n : ℕ} {e : L.carrier} (he : e ≠ 0) :
    IsOpen {x : Fin n → L.carrier | InBoxL e x} := by
  have hset : {x : Fin n → L.carrier | InBoxL e x} =
      Set.pi Set.univ (fun _ : Fin n => fracIdeal L.carrier (ordZ L.carrier e)) := by
    ext x
    simp [Set.mem_pi, InBoxL, fracIdeal, ord_of_ne_zero he]
  rw [hset]
  exact isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_fracIdeal L.carrier _)

/-- Glue a compatible family of locally constant functions on the open boxes `InBoxL e` of `L^n`
to a single locally constant function on `L^n`. -/
theorem glue_inBoxL_E {L : PointedLocalField} {n : ℕ}
    (f : L.carrier → (Fin n → L.carrier) → ℂ)
    (hcompat : ∀ (e e' : L.carrier) (x : Fin n → L.carrier),
      e ≠ 0 → e' ≠ 0 → InBoxL e x → InBoxL e' x → f e x = f e' x)
    (hloc : ∀ (e : L.carrier), e ≠ 0 → IsLocallyConstant (f e)) :
    ∃ hL : (Fin n → L.carrier) → ℂ, IsLocallyConstant hL ∧
      ∀ (e : L.carrier) (x : Fin n → L.carrier), e ≠ 0 → InBoxL e x → hL x = f e x := by
  choose e he hbox using fun x : Fin n → L.carrier => exists_inBoxL_E (L := L) x
  let hL (x : Fin n → L.carrier) : ℂ := f (e x) x
  have hagree (e' : L.carrier) (x : Fin n → L.carrier) (hne : e' ≠ 0) (hx : InBoxL e' x) :
      hL x = f e' x := hcompat (e x) e' x (he x) hne (hbox x) hx
  refine ⟨hL, ?_, hagree⟩
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hb : ∀ᶠ y in 𝓝 x, InBoxL (e x) y := (isOpen_inBoxL_E (he x)).mem_nhds (hbox x)
  have hf : ∀ᶠ y in 𝓝 x, f (e x) y = f (e x) x :=
    (hloc (e x) (he x)).eventually_eq x
  filter_upwards [hb, hf] with y hy hyf
  exact (hagree (e x) y (he x) hy).trans hyf

theorem cube_subset_of_mem_of_le_E {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {n : ℕ} {a b x : Fin n → K} {γ γ' : ℤ}
    (hba : b ∈ cube K a γ) (hγ : γ ≤ γ') (hxb : x ∈ cube K b γ') :
    x ∈ cube K a γ := by
  obtain ⟨c, hc0, hcγ⟩ := ordZ_surjective (L := K) γ
  obtain ⟨c', hc'0, hc'γ⟩ := ordZ_surjective (L := K) γ'
  subst hcγ hc'γ
  rw [UniformAux.cube_mem_iff_vL_lt K a hc0] at hba ⊢
  rw [UniformAux.cube_mem_iff_vL_lt K b hc'0] at hxb
  have hle : vL K c' ≤ vL K c := (vL_le_iff hc'0 hc0).mpr hγ
  intro i
  have heq : x i - a i = (x i - b i) + (b i - a i) := by ring
  rw [heq]
  exact ((vL K).map_add _ _).trans_lt (max_lt ((hxb i).trans_le hle) (hba i))

/-- Construct a `CubeAdditiveOnRange` function from compatibility, center invariance, and
coherence on a prescribed box and interval of radii. -/
theorem cubeAdditiveOnRange_of_coh_E {n : ℕ} (L : PointedLocalField)
    (e c₁ c₂ : L.carrier) (he : e ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hcontain : vL L.carrier c₁ ≤ vL L.carrier e)
    (g : L.carrier → (Fin n → L.carrier) → ℂ)
    (hCompat : ∀ c d, c ≠ 0 → d ≠ 0 → ordZ L.carrier c = ordZ L.carrier d →
      vL L.carrier c₂ ≤ vL L.carrier c → vL L.carrier c ≤ vL L.carrier c₁ →
      ∀ a, InBoxL e a → g c a = g d a)
    (hInv : ∀ c, c ≠ 0 →
      vL L.carrier c₂ ≤ vL L.carrier c → vL L.carrier c ≤ vL L.carrier c₁ →
      ∀ a b, InBoxL e a → InBoxL e b → b ∈ cube L.carrier a (ordZ L.carrier c) →
        g c a = g c b)
    (hCoh : ∀ c c', c ≠ 0 → c' ≠ 0 →
      vL L.carrier c₂ ≤ vL L.carrier c' → vL L.carrier c' ≤ vL L.carrier c →
      vL L.carrier c ≤ vL L.carrier c₁ → vL L.carrier c ≤ vL L.carrier e →
      ∀ a, InBoxL e a →
        ((dxMeasure L.carrier n (cube L.carrier 0 (ordZ L.carrier c'))).toReal : ℂ) * g c a =
          ∫ x in cube L.carrier a (ordZ L.carrier c), g c' x ∂(dxMeasure L.carrier n)) :
    ∃ gL : (Fin n → L.carrier) → ℤ → ℂ, CubeAdditiveOnRange L e c₁ c₂ gL ∧
      ∀ c, c ≠ 0 → vL L.carrier c₂ ≤ vL L.carrier c → vL L.carrier c ≤ vL L.carrier c₁ →
        ∀ a, InBoxL e a → gL a (ordZ L.carrier c) = g c a := by
  let cOf (γ : ℤ) : L.carrier := Classical.choose (ordZ_surjective (L := L.carrier) γ)
  have hne (γ : ℤ) : cOf γ ≠ 0 :=
    (Classical.choose_spec (ordZ_surjective (L := L.carrier) γ)).1
  have hord (γ : ℤ) : ordZ L.carrier (cOf γ) = γ :=
    (Classical.choose_spec (ordZ_surjective (L := L.carrier) γ)).2
  have hlo {γ : ℤ} (h : γ ≤ ordZ L.carrier c₂) : vL L.carrier c₂ ≤ vL L.carrier (cOf γ) :=
    (vL_le_iff hc₂ (hne γ)).2 (by rw [hord]; exact h)
  have hhi {γ : ℤ} (h : ordZ L.carrier c₁ ≤ γ) : vL L.carrier (cOf γ) ≤ vL L.carrier c₁ :=
    (vL_le_iff (hne γ) hc₁).2 (by rw [hord]; exact h)
  refine ⟨fun a γ => g (cOf γ) a, ⟨?_, ?_⟩, ?_⟩
  · intro a b γ h₁ h₂ ha hb hba
    apply hInv (cOf γ) (hne γ) (hlo h₂) (hhi h₁) a b ha hb
    simpa only [hord] using hba
  · intro a γ γ' h₁ hcc' h₂ ha s hsub hdis hcov
    have hle : vL L.carrier (cOf γ') ≤ vL L.carrier (cOf γ) :=
      (vL_le_iff (hne γ') (hne γ)).2 (by simpa only [hord] using hcc')
    have he' : vL L.carrier (cOf γ) ≤ vL L.carrier e := (hhi h₁).trans hcontain
    have hC := hCoh (cOf γ) (cOf γ') (hne γ) (hne γ') (hlo h₂) hle (hhi h₁) he' a ha
    have hI := hInv (cOf γ') (hne γ') (hlo h₂) (hhi (h₁.trans hcc'))
    have hconst : ∀ b ∈ s, ∀ x ∈ cube L.carrier b γ', g (cOf γ') x = g (cOf γ') b := by
      intro b hb x hx
      have hba : b ∈ cube L.carrier a (ordZ L.carrier (cOf γ)) := by
        rw [hord γ]; exact hsub b hb
      have hxa : x ∈ cube L.carrier a (ordZ L.carrier (cOf γ)) := by
        rw [hord γ]; exact cube_subset_of_mem_of_le_E (hsub b hb) hcc' hx
      have hae_vL := (inBoxL_iff_vL he a).mp ha
      have hbe := (inBoxL_iff_vL he b).mpr (UniformAux.vL_le_of_mem_cube L.carrier (hne γ) hae_vL he' hba)
      have hxe := (inBoxL_iff_vL he x).mpr (UniformAux.vL_le_of_mem_cube L.carrier (hne γ) hae_vL he' hxa)
      exact (hI b x hbe hxe (by rw [hord γ']; exact hx)).symm
    have hInt := UniformAux.integral_cube_of_partition_const L.carrier a γ γ' hcc' s
      hsub hdis hcov (g (cOf γ')) hconst
    rw [hord γ, hord γ'] at hC
    have hpos : ((dxMeasure L.carrier n (cube L.carrier 0 γ')).toReal : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (UniformAux.dxMeasure_cube_toReal_pos L.carrier 0 γ').ne'
    exact mul_left_cancel₀ hpos (hC.trans hInt)
  · intro c hc hlo hhi a ha
    exact (hCompat c (cOf (ordZ L.carrier c)) hc (hne _) (hord _).symm hlo hhi a ha).symm

end BasicHelpers

/-! ### Universal quantifier-free transfer over `𝔏_E` and `IsSpecOfE` helpers -/

section SpecEHelpers

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

private def splitRootKVars (k : ℕ) :
    Fin (1 + k) ⊕ Fin 0 → (Fin 1 ⊕ Fin 0) ⊕ (Fin k ⊕ Fin 0)
  | Sum.inl i => Fin.addCases (fun j => Sum.inl (Sum.inl j)) (fun j => Sum.inr (Sum.inl j)) i
  | Sum.inr j => j.elim0

private theorem elim_splitRootKVars {K : Type} {k : ℕ} (r : K) (x : Fin k → K) :
    Sum.elim (Sum.elim ![r] Fin.elim0) (Sum.elim x Fin.elim0) ∘ splitRootKVars k =
      Sum.elim (Fin.append ![r] x) Fin.elim0 := by
  funext u
  rcases u with i | j
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) i
    · rw [Fin.eq_zero l]; simp [splitRootKVars]
    · simp [splitRootKVars]
  · exact j.elim0

/-- Transfer of a universally quantified `VF` quantifier-free formula `ψ(ϑ, x)` from `(M, ϖ, θ)`
to `largePE D.P`, with one cutoff independent of the roots `ϑ_T`. -/
theorem eventually_holds_vf_E {D : PrimitivePolynomial} {ϖ θ : M}
    (hU : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ D.P θ)
    {k : ℕ} (ψ : LRVpt.Formula (Fin (1 + k) ⊕ Fin 0)) (hψ : ψ.IsQF)
    (hM : ∀ x : Fin k → VF M, Holds ϖ ψ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] x))) :
    ∀ᶠ T in largePE D.P, ∀ x : Fin k → T.toPointedLocalField.carrier,
      T.toPointedLocalField.HoldsAt ψ (Fin.append ![T.theta] x) Fin.elim0 := by
  have : M ⊨ SpecialTransformations.Section6.HenselianTheory.valuedField :=
    valuedField_of_acvf (M := M)
  have hθvf : IsVFRoot D.P θ := (isRootAt_iff_isVFRoot ϖ D.P θ).mp hθ
  let body : LRVpt.Formula ((Fin 1 ⊕ Fin 0) ⊕ (Fin k ⊕ Fin 0)) := ψ.relabel (splitRootKVars k)
  have hbody : body.IsQF := hψ.relabel (Sum.inl ∘ splitRootKVars k)
  let allPsi : LRVpt.Formula (Fin 1 ⊕ Fin 0) := allT body
  have hallM : Holds ϖ allPsi (Sum.elim ![θ] Fin.elim0) := by
    apply (holds_allT ϖ body (Sum.elim ![θ] Fin.elim0)).mpr
    intro s hs
    let x : Fin k → VF M := fun i => ⟨s (Sum.inl i), hs.1 i⟩
    have hsEq : s = Sum.elim (fun i => (x i).val) Fin.elim0 := by
      funext u
      rcases u with i | j
      · rfl
      · exact j.elim0
    change body.Realize (M := Pointed M ϖ) (Sum.elim (Sum.elim ![θ] Fin.elim0) s)
    rw [hsEq, Formula.realize_relabel, elim_splitRootKVars]
    have hvf : Sum.elim (Fin.append ![θ] (fun i => (x i).val)) Fin.elim0 =
        vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] x) := by
      funext u
      rcases u with i | j
      · refine Fin.addCases (fun l => ?_) (fun l => ?_) i
        · rw [Fin.eq_zero l]; simp [vfAssign]
        · simp [vfAssign]
      · exact j.elim0
    rw [hvf]
    exact hM x
  have hMatch := tupleMatching_root D hU hθvf allPsi (downward_of_isQF hbody).allT hallM
  filter_upwards [hMatch] with T hT x
  have hallT := (PointedLocalField.holds_allT T.toPointedLocalField body
    (T.toPointedLocalField.assign ![T.theta] Fin.elim0)).mp hT x Fin.elim0
  change body.Realize (M := Pointed T.toPointedLocalField.K T.toPointedLocalField.pt)
    (Sum.elim (T.toPointedLocalField.assign ![T.theta] Fin.elim0)
      (T.toPointedLocalField.assign x Fin.elim0)) at hallT
  have ha1 : T.toPointedLocalField.assign ![T.theta] Fin.elim0 =
      Sum.elim ![Sum.inl T.theta] Fin.elim0 := by
    funext u
    rcases u with i | j
    · rw [Fin.eq_zero i]; rfl
    · exact j.elim0
  have ha2 : T.toPointedLocalField.assign x Fin.elim0 =
      Sum.elim (fun i => Sum.inl (x i)) Fin.elim0 := by
    funext u
    rcases u with i | j
    · rfl
    · exact j.elim0
  have ha12 : Sum.elim (Fin.append ![(Sum.inl T.theta : T.toPointedLocalField.K)]
      (fun i => Sum.inl (x i))) Fin.elim0 =
      T.toPointedLocalField.assign (Fin.append ![T.theta] x) Fin.elim0 := by
    funext u
    rcases u with i | j
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) i
      · rw [Fin.eq_zero l]; simp [PointedLocalField.assign, mixedAssign]
      · simp [PointedLocalField.assign, mixedAssign]
    · exact j.elim0
  rw [ha1, ha2, Formula.realize_relabel, elim_splitRootKVars, ha12] at hallT
  exact hallT

/-- If `a ≠ 0` specializes to `aT` via `IsSpecOfE`, then `aT T ≠ 0` for `p_T` large. -/
theorem nonzero_of_IsSpecOfE {D : PrimitivePolynomial} {ϖ θ : M}
    (hU : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ D.P θ)
    {a : VF M} (ha : a ≠ 0)
    {aT : ∀ T : RootedLocalField D.P, T.toPointedLocalField.carrier}
    (haT : IsSpecOfE D.P ϖ θ a aT) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p → aT T ≠ 0 := by
  obtain ⟨φ, hφ, hφM, hφL⟩ := haT
  let ψ : LRVpt.Formula (Fin (1 + 1) ⊕ Fin 0) := φ.imp (nonzeroParamE (1 : Fin 2))
  have hψ : ψ.IsQF := hφ.imp (nonzeroParamE_isQF _)
  have hM (x : Fin 1 → VF M) : Holds ϖ ψ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] x)) := by
    rw [Holds, Formula.realize_imp]
    intro hhold
    have happ : vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] x) =
        Sum.elim ![θ, (x 0).val] Fin.elim0 := by
      funext u
      rcases u with i | j
      · fin_cases i <;> rfl
      · exact j.elim0
    have hxa : x 0 = a := (hφM (x 0)).mp (happ ▸ hhold)
    apply (holds_nonzeroParamE_model ϖ (Fin.append ![⟨θ, hθ.iVF⟩] x) (1 : Fin 2)).mpr
    have h1eq : Fin.append ![⟨θ, hθ.iVF⟩] x (1 : Fin 2) = x 0 := rfl
    rw [h1eq, hxa]
    exact ha
  have hEv := eventually_holds_vf_E hU hθ ψ hψ hM
  obtain ⟨N, hN⟩ := (eventually_largePE_iff _).mp (hEv.and hφL)
  refine ⟨N, fun T hT => ?_⟩
  obtain ⟨hψT, hφT⟩ := hN T hT
  have h1 := hψT ![aT T]
  dsimp only [ψ] at h1
  rw [PointedLocalField.HoldsAt, Holds, Formula.realize_imp] at h1
  have happ : Fin.append ![T.theta] ![aT T] = ![T.theta, aT T] := append_one_one _ _
  have hnz := h1 (by rw [happ]; exact (hφT (aT T)).mpr rfl)
  exact (holdsAt_nonzeroParamE_local T.toPointedLocalField _ (1 : Fin 2)).mp hnz

/-- Every nonzero element of `VF(𝕊_{E,ϖ})` specializes to a family of nonzero local elements. -/
theorem exists_nonzero_spec_of_mem_E (D : PrimitivePolynomial)
    (hc : CanonicalStructure.IsCanonical (M := M)) {ϖ θ : M}
    (hU : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ D.P θ)
    (S : PaperBase M) (hS : S.base = rootBase hc ϖ θ)
    (a : VF M) (ha : a ≠ 0) (haS : a.val ∈ (S.base : Set M)) :
    ∃ aT : ∀ T : RootedLocalField D.P, T.toPointedLocalField.carrier,
      IsSpecOfE D.P ϖ θ a aT ∧
      ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p → aT T ≠ 0 := by
  obtain ⟨aT, haT⟩ := exists_isSpecOfE D hc hU hθ a (hS ▸ haS)
  exact ⟨aT, haT, nonzero_of_IsSpecOfE hU hθ ha haT⟩

/-- Relabel a 2-variable `IsSpecOfE` formula `φ(ϑ, y)` into `Fin (1 + k) ⊕ Fin 0` placing `ϑ` at
index `0` and `y` at index `idx`. -/
def placeSpecE {k : ℕ} (φ : LRVpt.Formula (Fin 2 ⊕ Fin 0)) (idx : Fin (1 + k)) :
    LRVpt.Formula (Fin (1 + k) ⊕ Fin 0) :=
  φ.relabel (Sum.map ![0, idx] id)

theorem placeSpecE_isQF {k : ℕ} {φ : LRVpt.Formula (Fin 2 ⊕ Fin 0)} (hφ : φ.IsQF)
    (idx : Fin (1 + k)) : (placeSpecE φ idx).IsQF :=
  hφ.relabel (Sum.inl ∘ Sum.map ![0, idx] id)

omit [M ⊨ Axioms.ACVF] in
theorem holds_placeSpecE_model (ϖ : M) {k : ℕ} (φ : LRVpt.Formula (Fin 2 ⊕ Fin 0))
    (idx : Fin (1 + k)) (c : Fin (1 + k) → VF M) :
    Holds ϖ (placeSpecE φ idx) (vfAssign c) ↔
      Holds ϖ φ (Sum.elim ![(c 0).val, (c idx).val] Fin.elim0) := by
  change (φ.relabel _).Realize (M := Pointed M ϖ) (vfAssign c) ↔ _
  rw [Formula.realize_relabel]
  have hcomp : vfAssign c ∘ Sum.map ![0, idx] id = Sum.elim ![(c 0).val, (c idx).val] Fin.elim0 := by
    funext u
    rcases u with i | j
    · fin_cases i <;> rfl
    · exact j.elim0
  rw [hcomp]
  rfl

theorem holdsAt_placeSpecE_local (L : PointedLocalField) {k : ℕ}
    (φ : LRVpt.Formula (Fin 2 ⊕ Fin 0)) (idx : Fin (1 + k)) (c : Fin (1 + k) → L.carrier) :
    L.HoldsAt (placeSpecE φ idx) c Fin.elim0 ↔
      L.HoldsAt φ ![c 0, c idx] Fin.elim0 := by
  change (φ.relabel _).Realize (M := Pointed L.K L.pt) (L.assign c Fin.elim0) ↔ _
  rw [Formula.realize_relabel]
  have hcomp : L.assign c Fin.elim0 ∘ Sum.map ![0, idx] id = L.assign ![c 0, c idx] Fin.elim0 := by
    funext u
    rcases u with i | j
    · fin_cases i <;> rfl
    · exact j.elim0
  rw [hcomp]
  rfl

/-- Valuation inequalities between elements of `VF(𝕊_{E,ϖ})` specialize along `largePE D.P`. -/
theorem localVal_le_of_IsSpecOfE {D : PrimitivePolynomial} {ϖ θ : M}
    (hU : ModelsTheory ϖ ACVFpt) (hθ : IsRootAt ϖ D.P θ)
    {a b : VF M} {aT bT : ∀ T : RootedLocalField D.P, T.toPointedLocalField.carrier}
    (ha : IsSpecOfE D.P ϖ θ a aT) (hb : IsSpecOfE D.P ϖ θ b bT)
    (hab : Valued.v a ≤ Valued.v b) :
    ∃ N : ℕ, ∀ T : RootedLocalField D.P, N < T.toPointedLocalField.p →
      vL T.toPointedLocalField.carrier (aT T) ≤ vL T.toPointedLocalField.carrier (bT T) := by
  obtain ⟨φ, hφ, hφM, hφL⟩ := ha
  obtain ⟨ψ, hψ, hψM, hψL⟩ := hb
  let cmp : LRVpt.Formula (Fin (1 + 2) ⊕ Fin 0) :=
    PtTerm.le (PtTerm.rv (Term.var (Sum.inl 2))) (PtTerm.rv (Term.var (Sum.inl 1)))
  let χ : LRVpt.Formula (Fin (1 + 2) ⊕ Fin 0) :=
    (placeSpecE φ 1 ⊓ placeSpecE ψ 2).imp cmp
  have hχ : χ.IsQF := ((placeSpecE_isQF hφ 1).inf (placeSpecE_isQF hψ 2)).imp
    (BoundedFormula.IsAtomic.rel _ _).isQF
  have hM (x : Fin 2 → VF M) : Holds ϖ χ (vfAssign (Fin.append ![⟨θ, hθ.iVF⟩] x)) := by
    rw [Holds, Formula.realize_imp, Formula.realize_inf]
    rintro ⟨h1, h2⟩
    have h1' := (holds_placeSpecE_model ϖ φ 1 (Fin.append ![⟨θ, hθ.iVF⟩] x)).mp h1
    have h2' := (holds_placeSpecE_model ϖ ψ 2 (Fin.append ![⟨θ, hθ.iVF⟩] x)).mp h2
    have hxa : x 0 = a := (hφM (x 0)).mp h1'
    have hxb : x 1 = b := (hψM (x 1)).mp h2'
    change (PtTerm.le _ _).Realize (M := Pointed M ϖ) _
    rw [SchwartzAux.realize_ptLe', SchwartzAux.realize_ptRV', SchwartzAux.realize_ptRV']
    exact (modelValued_compatible (x 0) (x 1)).mpr (hxa.symm ▸ hxb.symm ▸ hab)
  have hEv := eventually_holds_vf_E hU hθ χ hχ hM
  obtain ⟨N, hN⟩ := (eventually_largePE_iff _).mp (hEv.and (hφL.and hψL))
  refine ⟨N, fun T hT => ?_⟩
  obtain ⟨hχT, hφT, hψT⟩ := hN T hT
  have h1 := hχT ![aT T, bT T]
  dsimp only [χ] at h1
  rw [PointedLocalField.HoldsAt, Holds, Formula.realize_imp, Formula.realize_inf] at h1
  have ha1 : T.toPointedLocalField.HoldsAt (placeSpecE φ 1)
      (Fin.append ![T.theta] ![aT T, bT T]) Fin.elim0 :=
    (holdsAt_placeSpecE_local T.toPointedLocalField φ 1 _).mpr ((hφT (aT T)).mpr rfl)
  have hb1 : T.toPointedLocalField.HoldsAt (placeSpecE ψ 2)
      (Fin.append ![T.theta] ![aT T, bT T]) Fin.elim0 :=
    (holdsAt_placeSpecE_local T.toPointedLocalField ψ 2 _).mpr ((hψT (bT T)).mpr rfl)
  have hcmp := h1 ⟨ha1, hb1⟩
  dsimp only [cmp] at hcmp
  rw [SchwartzAux.realize_ptLe', SchwartzAux.realize_ptRV', SchwartzAux.realize_ptRV',
    Term.realize_var, Term.realize_var] at hcmp
  change iLe (iRv (Sum.inl (bT T) : T.toPointedLocalField.K))
      (iRv (Sum.inl (aT T) : T.toPointedLocalField.K)) at hcmp
  rw [ACVFQE.Models.ConcreteValued.rvMap_eq, ACVFQE.Models.ConcreteValued.rvMap_eq,
    ACVFQE.Models.ConcreteValued.le_inr, _root_.RVCalc.vrv_rv, _root_.RVCalc.vrv_rv] at hcmp
  exact hcmp

end SpecEHelpers

/-! ### Equivalence `KCC U ≃ IFn U 0` and `toKCC` scalar action on `IRep` -/

section KCCToIFn0

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- Canonical inverse of `integralIFn U 0 : IFn U 0 →+ KCC U`: send `[Φ] ∈ KCC U` to the
`IFn U 0` class represented by `Φ : U.Fun 1`. -/
def kccToIFn0 (U : Setting M) : KCC U →+ IFn U 0 :=
  QuotientAddGroup.lift (fnVOIdeal U).toAddSubgroup
    { toFun := fun Φ => Submodule.Quotient.mk
        (⟨Φ.1, FamilyKCCLawsAux.firstInv_of_inv Φ.2⟩ : IRep U 0)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    (fun _ hΦ => (QuotientAddGroup.eq_zero_iff _).mpr (FamilyKCCLawsAux.firstInv_of_inv hΦ))

theorem integralIFn_kccToIFn0 (U : Setting M) (x : KCC U) :
    integralIFn U 0 (kccToIFn0 U x) = x := by
  obtain ⟨Φ, rfl⟩ := Ideal.Quotient.mk_surjective x
  change integralIFn U 0 (Submodule.Quotient.mk ⟨Φ.1, FamilyKCCLawsAux.firstInv_of_inv Φ.2⟩) = _
  rw [integralIFn_mk]
  congr 1
  exact Subtype.ext (pint_zero (S := U) Φ.1)

theorem kccToIFn0_integralIFn (U : Setting M) (g : IFn U 0) :
    kccToIFn0 U (integralIFn U 0 g) = g :=
  FamilyKCCLawsAux.ifn0_eq_of_integralIFn_eq (integralIFn_kccToIFn0 U (integralIFn U 0 g))

theorem kccToIFn0_kccSmul (U : Setting M) (c : KCC U) (x : KCC U) :
    c • kccToIFn0 U x = kccToIFn0 U (c * x) := by
  apply FamilyKCCLawsAux.ifn0_eq_of_integralIFn_eq
  rw [integralIFn_smul, integralIFn_kccToIFn0, integralIFn_kccToIFn0]

/-- Scaling an `IRep T n` by `q : KR T` corresponds in `IFn T n` to scaling by `toKCC T q`. -/
theorem kccSmul_mk_eq {T : Setting M} {n : ℕ} (q : KR T) (F : IRep T n) :
    let hinv : FirstInv T mmSet (q • F.1) := by
      intro d d' x hdd'
      rw [smul_value, smul_value]
      exact Agr.mul (Agr.bc (Bounded.subset_adjoinPt _ _) q |>.trans
        (Agr.bc (Bounded.subset_adjoinPt _ _) q).symm
        (fun c hc => Bounded.definable₁_of_mem (Or.inl (Bounded.subset_adjoinPt _ _ hc))))
        (F.2 d d' x hdd')
    (Submodule.Quotient.mk (⟨q • F.1, hinv⟩ : IRep T n) : IFn T n) =
      toKCC T q • (Submodule.Quotient.mk F : IFn T n) := by
  intro hinv
  refine ifn_ext fun b => ?_
  rw [valueKCC_kccSmul, valueKCC_mk, valueKCC_mk, kccBc_toKCC]
  unfold kccAt
  have hsl : (⟨lastSlice T (q • F.1) b,
      (firstInv_iff_lastSlice mmSet (q • F.1)).mp hinv b⟩ : FnOmega (ext0 T b)) =
      Bounded.baseChangeKRC T.hc (ModelValueGroup M) (base_subset_ext0 T b) q •
        ⟨lastSlice T F.1 b, (firstInv_iff_lastSlice mmSet F.1).mp F.2 b⟩ :=
    Subtype.ext (lastSlice_smul q F.1 b)
  rw [hsl, Algebra.smul_def, map_mul]
  rfl

end KCCToIFn0

/-! ### Combinators on `KCCFamily`: `relabel`, `sliceParam`, `mulOPow`, `restrictBall`, `twist` -/

section FamilyCombinators

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

private theorem formCode_relabel_valueL_E {α β : Type} (L : PointedLocalField)
    (ω : FormCode α) (g : α → β) (s : β → L.K) :
    (ω.relabel g).valueL L s = ω.valueL L (s ∘ g) := by
  unfold FormCode.valueL FormCode.relabel
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold PresCode.valueL PresCode.HoldsL PresCode.relabel
  have hiff (u : RVLUnit L.carrier) :
      Holds L.pt ((ω.pres j).graph.relabel (Sum.map g id)) (Sum.elim s (fun _ => L.rvPt u)) ↔
        Holds L.pt (ω.pres j).graph (Sum.elim (s ∘ g) (fun _ => L.rvPt u)) := by
    rw [Holds, Holds, Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id]
  have hex := existsUnique_congr hiff
  by_cases h1 : ∃! u : RVLUnit L.carrier,
      Holds L.pt ((ω.pres j).graph.relabel (Sum.map g id)) (Sum.elim s (fun _ => L.rvPt u))
  · have h2 := hex.mp h1
    rw [dite_eq_left h1, dite_eq_left h2]
    have heq : h1.choose = h2.choose :=
      h2.choose_spec.2 h1.choose ((hiff _).mp h1.choose_spec.1)
    rw [heq]
  · have h2 : ¬ ∃! u : RVLUnit L.carrier,
        Holds L.pt (ω.pres j).graph (Sum.elim (s ∘ g) (fun _ => L.rvPt u)) := fun h => h1 (hex.mpr h)
    rw [dite_eq_right h1, dite_eq_right h2]

/-! #### 1. Parameter relabeling `KCCFamily.relabel` -/

/-- Pull back a `KCCFamily p n` along a parameter reindexing `σ : Fin p → Fin p'`. -/
def _root_.SpecializingHK.PaperIII.Section3.KCCFamily.relabel {p p' n : ℕ}
    (H : KCCFamily p n) (σ : Fin p → Fin p') : KCCFamily p' n where
  r := H.r
  k := H.k
  ε := H.ε
  hε := H.hε
  code i := relabelParams (H.code i) (Sum.map σ id)
  qf i := relabelParams_qf (H.qf i) _

theorem _root_.SpecializingHK.PaperIII.Section3.KCCFamily.relabel_slice {p p' n : ℕ}
    (H : KCCFamily p n) (σ : Fin p → Fin p') (L : PointedLocalField)
    (z : Fin p' → L.carrier) (x : Fin n → L.carrier) (d : L.carrier) :
    (H.relabel σ).slice L z x d = H.slice L (z ∘ σ) x d := by
  unfold KCCFamily.slice KCCFamily.relabel
  dsimp only
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  let c := H.code i
  have hass (w : Fin (H.k i) → L.carrier) (t : Fin c.m → L.RV) :
      ((paramFibreCode (relabelParams c (Sum.map σ id))).assignL L
          (Fin.append z (Fin.append ![d] x)) Fin.elim0 w t ∘
          paramFibreVars p' (1 + n) (H.k i) c.m) ∘ Sum.map (Sum.map σ id) id =
        (paramFibreCode c).assignL L
          (Fin.append (z ∘ σ) (Fin.append ![d] x)) Fin.elim0 w t ∘
          paramFibreVars p (1 + n) (H.k i) c.m := by
    funext u
    rcases u with (j | j) | (j | j)
    · simp [paramFibreVars, VFCode.assignL, PointedLocalField.assign, mixedAssign, Fin.append_left]
    · exact j.elim0
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) j
      · simp [paramFibreVars, VFCode.assignL, PointedLocalField.assign, mixedAssign, Fin.append_right]
      · simp [paramFibreVars, VFCode.assignL]
    · rfl
  unfold VFCode.volL
  refine tsum_congr fun t => ?_
  have hfib : (paramFibreCode (relabelParams c (Sum.map σ id))).fibreL L
      (Fin.append z (Fin.append ![d] x)) Fin.elim0 t =
      (paramFibreCode c).fibreL L (Fin.append (z ∘ σ) (Fin.append ![d] x)) Fin.elim0 t := by
    ext w
    change Holds L.pt ((c.dom.relabel (Sum.map (Sum.map σ id) id)).relabel _) _ ↔
      Holds L.pt (c.dom.relabel _) _
    erw [AffineAux.holds_relabel, AffineAux.holds_relabel, AffineAux.holds_relabel]
    exact (congrArg (Holds L.pt c.dom) (hass w t)).to_iff
  rw [hfib]
  refine lintegral_congr fun w => congrArg (qpowQ L.carrier) ?_
  change ((c.form.relabel (Sum.map (Sum.map σ id) id)).relabel _).valueL L _ =
    (c.form.relabel _).valueL L _
  erw [formCode_relabel_valueL_E, formCode_relabel_valueL_E, formCode_relabel_valueL_E]
  exact congrArg (c.form.valueL L) (hass w t)

theorem _root_.SpecializingHK.PaperIII.Section3.KCCFamily.relabel_loc {p p' n : ℕ}
    (H : KCCFamily p n) (σ : Fin p → Fin p') (L : PointedLocalField)
    (ψ : AddChar L.carrier ℂ) (z : Fin p' → L.carrier) (x : Fin n → L.carrier) :
    (H.relabel σ).loc L ψ z x = H.loc L ψ (z ∘ σ) x := by
  change spPsi (fun d => (H.relabel σ).slice L z x d) ψ = spPsi (fun d => H.slice L (z ∘ σ) x d) ψ
  exact congrArg (fun g => spPsi g ψ) (funext fun d => H.relabel_slice σ L z x d)

theorem _root_.SpecializingHK.PaperIII.Section3.KCCFamily.relabel_representsAt
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M) {p p' n : ℕ}
    (H : KCCFamily p n) (σ : Fin p → Fin p') (z : Fin p' → VF M) (T : Setting M) (f : IFn T n)
    (hH : H.RepresentsAt hc ϖ (z ∘ σ) T f) :
    (H.relabel σ).RepresentsAt hc ϖ z T f := by
  obtain ⟨X, F, hF, hrep, hreal⟩ := hH
  refine ⟨X, F, hF, hrep, fun i C hC => ?_⟩
  apply SchwartzFamiliesAux.relabelParams_realizesIn' hc ϖ C (Sum.map σ id)
  have hcomp : vfAssign z ∘ Sum.map σ id = vfAssign (z ∘ σ) := by
    funext u
    rcases u with j | j
    · rfl
    · exact j.elim0
  rw [hcomp]
  exact hreal i C hC

/-! #### 2. Moving the first `m` point coordinates into parameters (`KCCFamily.sliceParam`) -/

/-- Variable reindexing moving the first `m` point coordinates of a `VFCode p 0 ((1 + (m + n)) + k)`
into the last `m` parameter slots of a `VFCode (p + m) 0 ((1 + n) + k)`. -/
def sliceParamVars (p m n k l : ℕ) :
    (Fin p ⊕ Fin 0) ⊕ (Fin ((1 + (m + n)) + k) ⊕ Fin l) →
      (Fin (p + m) ⊕ Fin 0) ⊕ (Fin ((1 + n) + k) ⊕ Fin l) :=
  Sum.elim
    (Sum.elim (fun j => Sum.inl (Sum.inl (Fin.castAdd m j))) Fin.elim0)
    (Sum.elim
      (Fin.addCases
        (Fin.addCases
          (fun j => Sum.inr (Sum.inl (Fin.castAdd k (Fin.castAdd n j))))
          (Fin.addCases
            (fun j => Sum.inl (Sum.inl (Fin.natAdd p j)))
            (fun j => Sum.inr (Sum.inl (Fin.castAdd k (Fin.natAdd 1 j))))))
        (fun j => Sum.inr (Sum.inl (Fin.natAdd (1 + n) j))))
      (fun j => Sum.inr (Sum.inr j)))

def sliceParamCode {p m n k : ℕ} (c : VFCode p 0 ((1 + (m + n)) + k)) :
    VFCode (p + m) 0 ((1 + n) + k) where
  m := c.m
  dom := c.dom.relabel (sliceParamVars p m n k c.m)
  form := c.form.relabel (sliceParamVars p m n k c.m)

theorem sliceParamCode_isQF {p m n k : ℕ} {c : VFCode p 0 ((1 + (m + n)) + k)} (hc : c.IsQF) :
    (sliceParamCode c).IsQF :=
  ⟨hc.1.relabel (Sum.inl ∘ sliceParamVars p m n k c.m),
   fun j => (hc.2 j).relabel (Sum.inl ∘ Sum.map (sliceParamVars p m n k c.m) id)⟩

/-- Move the first `m` point coordinates of `H : KCCFamily p (m + n)` into parameter slots,
giving a `KCCFamily (p + m) n`. At `n = 0`, this evaluates `H` at a parameter point into `IFn _ 0`. -/
def _root_.SpecializingHK.PaperIII.Section3.KCCFamily.sliceParam {p m n : ℕ}
    (H : KCCFamily p (m + n)) : KCCFamily (p + m) n where
  r := H.r
  k := H.k
  ε := H.ε
  hε := H.hε
  code i := sliceParamCode (H.code i)
  qf i := sliceParamCode_isQF (H.qf i)

theorem _root_.SpecializingHK.PaperIII.Section3.KCCFamily.sliceParam_slice {p m n : ℕ}
    (H : KCCFamily p (m + n)) (L : PointedLocalField)
    (z : Fin p → L.carrier) (u : Fin m → L.carrier) (x : Fin n → L.carrier) (d : L.carrier) :
    H.sliceParam.slice L (Fin.append z u) x d = H.slice L z (Fin.append u x) d := by
  unfold KCCFamily.slice KCCFamily.sliceParam
  dsimp only
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  let c := H.code i
  have hass (w : Fin (H.k i) → L.carrier) (t : Fin c.m → L.RV) :
      ((paramFibreCode (sliceParamCode c)).assignL L
          (Fin.append (Fin.append z u) (Fin.append ![d] x)) Fin.elim0 w t ∘
          paramFibreVars (p + m) (1 + n) (H.k i) c.m) ∘ sliceParamVars p m n (H.k i) c.m =
        (paramFibreCode c).assignL L
          (Fin.append z (Fin.append ![d] (Fin.append u x))) Fin.elim0 w t ∘
          paramFibreVars p (1 + (m + n)) (H.k i) c.m := by
    funext v
    rcases v with (j | j) | (j | j)
    · simp [paramFibreVars, sliceParamVars, VFCode.assignL, PointedLocalField.assign,
        mixedAssign, Fin.append_left]
    · exact j.elim0
    · refine Fin.addCases (fun q => ?_) (fun q => ?_) j
      · refine Fin.addCases (fun r => ?_) (fun r => ?_) q
        · simp [paramFibreVars, sliceParamVars, VFCode.assignL, PointedLocalField.assign,
            mixedAssign, Fin.append_right, Fin.append_left]
        · refine Fin.addCases (fun s => ?_) (fun s => ?_) r
          · simp [paramFibreVars, sliceParamVars, VFCode.assignL, PointedLocalField.assign,
              mixedAssign, Fin.append_left, Fin.append_right]
          · simp [paramFibreVars, sliceParamVars, VFCode.assignL, PointedLocalField.assign,
              mixedAssign, Fin.append_right]
      · simp [paramFibreVars, sliceParamVars, VFCode.assignL]
    · rfl
  unfold VFCode.volL
  refine tsum_congr fun t => ?_
  have hfib : (paramFibreCode (sliceParamCode c)).fibreL L
      (Fin.append (Fin.append z u) (Fin.append ![d] x)) Fin.elim0 t =
      (paramFibreCode c).fibreL L (Fin.append z (Fin.append ![d] (Fin.append u x))) Fin.elim0 t := by
    ext w
    change Holds L.pt ((c.dom.relabel (sliceParamVars p m n (H.k i) c.m)).relabel _) _ ↔
      Holds L.pt (c.dom.relabel _) _
    erw [AffineAux.holds_relabel, AffineAux.holds_relabel, AffineAux.holds_relabel]
    exact (congrArg (Holds L.pt c.dom) (hass w t)).to_iff
  rw [hfib]
  refine lintegral_congr fun w => congrArg (qpowQ L.carrier) ?_
  change ((c.form.relabel (sliceParamVars p m n (H.k i) c.m)).relabel _).valueL L _ =
    (c.form.relabel _).valueL L _
  erw [formCode_relabel_valueL_E, formCode_relabel_valueL_E, formCode_relabel_valueL_E]
  exact congrArg (c.form.valueL L) (hass w t)

theorem _root_.SpecializingHK.PaperIII.Section3.KCCFamily.sliceParam_loc {p m n : ℕ}
    (H : KCCFamily p (m + n)) (L : PointedLocalField) (ψ : AddChar L.carrier ℂ)
    (z : Fin p → L.carrier) (u : Fin m → L.carrier) (x : Fin n → L.carrier) :
    H.sliceParam.loc L ψ (Fin.append z u) x = H.loc L ψ z (Fin.append u x) := by
  change spPsi (fun d => H.sliceParam.slice L (Fin.append z u) x d) ψ =
    spPsi (fun d => H.slice L z (Fin.append u x) d) ψ
  exact congrArg (fun g => spPsi g ψ) (funext fun d => H.sliceParam_slice L z u x d)

/-- Coordinate permutation `((1 + (m + n)) + k) ≃ (m + ((1 + n) + k))` placing the first `m`
point coordinates in front. -/
private def slicePermEquiv (m n k : ℕ) :
    Fin ((1 + (m + n)) + k) ≃ Fin (m + ((1 + n) + k)) where
  toFun := Fin.addCases
    (Fin.addCases
      (fun j => Fin.natAdd m (Fin.castAdd k (Fin.castAdd n j)))
      (Fin.addCases
        (fun j => Fin.castAdd ((1 + n) + k) j)
        (fun j => Fin.natAdd m (Fin.castAdd k (Fin.natAdd 1 j)))))
    (fun j => Fin.natAdd m (Fin.natAdd (1 + n) j))
  invFun := Fin.addCases
    (fun j => Fin.castAdd k (Fin.natAdd 1 (Fin.castAdd n j)))
    (Fin.addCases
      (Fin.addCases
        (fun j => Fin.castAdd k (Fin.castAdd (m + n) j))
        (fun j => Fin.castAdd k (Fin.natAdd 1 (Fin.natAdd m j))))
      (fun j => Fin.natAdd (1 + (m + n)) j))
  left_inv i := by
    refine Fin.addCases (fun q => ?_) (fun q => ?_) i
    · refine Fin.addCases (fun r => ?_) (fun r => ?_) q
      · simp
      · refine Fin.addCases (fun s => ?_) (fun s => ?_) r <;> simp
    · simp
  right_inv i := by
    refine Fin.addCases (fun q => ?_) (fun q => ?_) i
    · simp
    · refine Fin.addCases (fun r => ?_) (fun r => ?_) q
      · refine Fin.addCases (fun s => ?_) (fun s => ?_) r <;> simp
      · simp

private theorem append_comp_slicePermEquiv {α : Type*} {m n k : ℕ}
    (u : Fin m → α) (w : Fin ((1 + n) + k) → α) :
    Fin.append u w ∘ slicePermEquiv m n k =
      Fin.append (Fin.append (w ∘ Fin.castAdd k ∘ Fin.castAdd n)
        (Fin.append u (w ∘ Fin.castAdd k ∘ Fin.natAdd 1))) (w ∘ Fin.natAdd (1 + n)) := by
  funext i
  refine Fin.addCases (fun q => ?_) (fun q => ?_) i
  · refine Fin.addCases (fun r => ?_) (fun r => ?_) q
    · simp [slicePermEquiv, Fin.append_left, Fin.append_right]
    · refine Fin.addCases (fun s => ?_) (fun s => ?_) r <;>
        simp [slicePermEquiv, Fin.append_left, Fin.append_right]
  · simp [slicePermEquiv, Fin.append_right]

private theorem append_comp_slicePermEquiv_dx {α : Type*} {m n k : ℕ}
    (u : Fin m → α) (d : Fin 1 → α) (x : Fin n → α) (y : Fin k → α) :
    Fin.append u (Fin.append (Fin.append d x) y) ∘ slicePermEquiv m n k =
      Fin.append (Fin.append d (Fin.append u x)) y := by
  rw [append_comp_slicePermEquiv]
  congr 1
  · congr 1
    · funext l; simp [Fin.append_left]
    · congr 1; funext l; simp [Fin.append_left, Fin.append_right]
  · funext l; simp [Fin.append_right]

/-- Slicing a `KCCFamily p (m + n)` at parameters `u : Fin m → VF M` produces a `KCCFamily (p + m) n`
representing a function `g : IFn U n` whose values agree with `f` at `(u, x)`. -/
theorem _root_.SpecializingHK.PaperIII.Section3.KCCFamily.sliceParam_representsAt
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M) {p m n : ℕ}
    (H : KCCFamily p (m + n)) (z : Fin p → VF M) {T U : Setting M}
    (hTU : (T.C.base : Set M) ⊆ U.C.base) (f : IFn T (m + n))
    (hH : H.RepresentsAt hc ϖ z T f)
    (u : Fin m → VF M) (hu : ∀ j, (u j).val ∈ (U.C.base : Set M)) :
    ∃ g : IFn U n,
      H.sliceParam.RepresentsAt hc ϖ (Fin.append z u) U g ∧
      ∀ (V : Setting M) (hUV : (U.C.base : Set M) ⊆ V.C.base)
        (x : Fin n → VF M) (hx : ∀ j, (x j).val ∈ (V.C.base : Set M)),
        valAt (ifnBc hUV g) x hx =
          valAt (ifnBc (hTU.trans hUV) f) (Fin.append u x)
            (append_mem_base (fun j => hUV (hu j)) hx) := by
  obtain ⟨X, F, hF, hrep, hreal⟩ := hH
  have hadj : Bounded.adjoinPt (T.C.base : Set M) u ⊆ (U.C.base : Set M) :=
    adjoinPt_sub_base hTU u hu
  let Y : (i : Fin H.r) → VFObject (M := M) (U.C.base : Set M) ((1 + n) + H.k i) :=
    fun i => Bounded.extObj hadj
      (Bounded.fibreObject (Bounded.permObj (slicePermEquiv m n (H.k i)) (X i)) u)
  let Gfun : U.Fun (1 + n) := Quotient.mk _ (signedRep H.k H.ε Y)
  have hB21 (d : Fin 1 → VF M) (x : Fin n → VF M) :
      Bounded.adjoinPt (T.C.base : Set M) (Fin.append d (Fin.append u x)) ⊆
        Bounded.adjoinPt (U.C.base : Set M) (Fin.append d x) := by
    rintro w (hw | ⟨j, rfl⟩)
    · exact Or.inl (hTU hw)
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) j
      · exact Or.inr ⟨Fin.castAdd n l, by
          change (Fin.append d x (Fin.castAdd n l)).val =
            (Fin.append d (Fin.append u x) (Fin.castAdd (m + n) l)).val
          simp [Fin.append_left]⟩
      · refine Fin.addCases (fun r => ?_) (fun r => ?_) l
        · exact Or.inl (by
            change (Fin.append d (Fin.append u x) (Fin.natAdd 1 (Fin.castAdd n r))).val ∈ U.C.base
            rw [Fin.append_right, Fin.append_left]
            exact hu r)
        · exact Or.inr ⟨Fin.natAdd 1 r, by
            change (Fin.append d x (Fin.natAdd 1 r)).val =
              (Fin.append d (Fin.append u x) (Fin.natAdd 1 (Fin.natAdd m r))).val
            simp [Fin.append_right]⟩
  have hval_agr (d : Fin 1 → VF M) (x : Fin n → VF M) :
      Agr U.hc (Setting.Fun.value U Gfun (Fin.append d x))
        (Setting.Fun.value T F.1 (Fin.append d (Fin.append u x))) := by
    let B₁ := Bounded.adjoinPt (U.C.base : Set M) (Fin.append d x)
    let B₂ := Bounded.adjoinPt (T.C.base : Set M) (Fin.append d (Fin.append u x))
    have hGsum : Setting.Fun.value U Gfun (Fin.append d x) =
        ∑ i, (H.ε i : Bounded.KRCD U.hc (ModelValueGroup M) B₁) *
          Bounded.valueAt U.hc (ModelValueGroup M) (Y i) (Fin.append d x) :=
      UniformAux.auxSignedRep_sum H.k H.ε Y H.hε
        (fun W => Bounded.valueAt U.hc (ModelValueGroup M) W.2 (Fin.append d x))
    have hFsum : Setting.Fun.value T F.1 (Fin.append d (Fin.append u x)) =
        ∑ i, (H.ε i : Bounded.KRCD T.hc (ModelValueGroup M) B₂) *
          Bounded.valueAt T.hc (ModelValueGroup M) (X i) (Fin.append d (Fin.append u x)) := by
      rw [hrep]
      exact UniformAux.auxSignedRep_sum H.k H.ε X H.hε
        (fun W => Bounded.valueAt T.hc (ModelValueGroup M) W.2 (Fin.append d (Fin.append u x)))
    have heq_bc : Setting.Fun.value U Gfun (Fin.append d x) =
        Bounded.baseChangeKRC U.hc (ModelValueGroup M) (hB21 d x)
          (Setting.Fun.value T F.1 (Fin.append d (Fin.append u x))) := by
      rw [hGsum, hFsum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_intCast]
      congr 1
      unfold Bounded.valueAt
      rw [Bounded.baseChangeKRC_toKRC, Bounded.baseChange_cls]
      congr 2
      refine Bounded.obj_ext rfl ?_ ?_
      · rintro ⟨y, t⟩
        change (Fin.append u (Fin.append (Fin.append d x) y) ∘ slicePermEquiv m n (H.k i), t) ∈
            (X i).carrier.carrier ↔
          (Fin.append (Fin.append d (Fin.append u x)) y, t) ∈ (X i).carrier.carrier
        rw [append_comp_slicePermEquiv_dx]
      · rintro ⟨y, t⟩ hA hB
        change DiamondIntegral.Section6.gammaMapValue (X i).form
            ⟨(Fin.append u (Fin.append (Fin.append d x) y) ∘ slicePermEquiv m n (H.k i), t), _⟩ =
          DiamondIntegral.Section6.gammaMapValue (X i).form
            ⟨(Fin.append (Fin.append d (Fin.append u x)) y, t), _⟩
        congr 1
        exact Subtype.ext (Prod.ext (append_comp_slicePermEquiv_dx u d x y) rfl)
    rw [heq_bc]
    exact Agr.bc (hB21 d x) _
  have hinv : FirstInv U mmSet Gfun := by
    intro d d' x hdd'
    have h1 := hval_agr d x
    have h2 := hval_agr d' x
    have h3 := F.2 d d' (Fin.append u x) hdd'
    exact (h1.trans h3 (fun c hc => Bounded.definable₁_of_mem (Or.inl (hB21 d x hc)))).trans
      h2.symm (fun c hc => Bounded.definable₁_of_mem (Or.inr (hB21 d' x hc)))
  let Grep : IRep U n := ⟨Gfun, hinv⟩
  let g : IFn U n := Submodule.Quotient.mk Grep
  refine ⟨g, ⟨Y, Grep, rfl, rfl, ?_⟩, ?_⟩
  · intro i C hC
    dsimp only [KCCFamily.sliceParam]
    have hreal_i := hreal i C (hTU.trans hC)
    refine ⟨hreal_i.arity, fun w t => ?_, fun q => ?_⟩
    · change (Fin.append u w ∘ slicePermEquiv m n (H.k i), _) ∈ (X i).carrier.carrier ↔ _
      refine (hreal_i.dom (Fin.append u w ∘ slicePermEquiv m n (H.k i)) t).trans ?_
      change Holds ϖ (H.code i).dom _ ↔ Holds ϖ ((H.code i).dom.relabel _) _
      rw [Holds, Holds, Formula.realize_relabel]
      apply iff_of_eq
      congr 1
      funext v
      rcases v with (j | j) | (j | j)
      · simp [sliceParamVars, vfAssign, Fin.append_left]
      · exact j.elim0
      · refine Fin.addCases (fun q => ?_) (fun q => ?_) j
        · refine Fin.addCases (fun r => ?_) (fun r => ?_) q
          · simp [sliceParamVars, slicePermEquiv, Fin.append_right]
          · refine Fin.addCases (fun s => ?_) (fun s => ?_) r
            · simp [sliceParamVars, slicePermEquiv, vfAssign, Fin.append_right]
            · simp [sliceParamVars, slicePermEquiv, Fin.append_right]
        · simp [sliceParamVars, slicePermEquiv, Fin.append_right]
      · rfl
    · let w' : (X i).carrier :=
        ⟨(Fin.append u q.val.1 ∘ slicePermEquiv m n (H.k i), q.val.2), q.property⟩
      obtain ⟨γ, hγ, hprod⟩ := hreal_i.form w'
      refine ⟨γ, fun j => ?_, hprod⟩
      obtain ⟨r, hr, hpow⟩ := hγ j
      refine ⟨r, fun t' ht' => ?_, hpow⟩
      refine Iff.trans ?_ (hr t' ht')
      change Holds ϖ (((H.code i).form.pres j).graph.relabel _) _ ↔ _
      rw [Holds, Holds, Formula.realize_relabel]
      apply iff_of_eq
      congr 1
      funext v
      rcases v with ((j | j) | (j | j)) | j
      · simp [sliceParamVars, vfAssign, Fin.append_left]
      · exact j.elim0
      · refine Fin.addCases (fun q' => ?_) (fun q' => ?_) j
        · refine Fin.addCases (fun r' => ?_) (fun r' => ?_) q'
          · simp [sliceParamVars, slicePermEquiv, w', Fin.append_right]
          · refine Fin.addCases (fun s => ?_) (fun s => ?_) r'
            · simp [sliceParamVars, slicePermEquiv, w', vfAssign, Fin.append_right]
            · simp [sliceParamVars, slicePermEquiv, w', Fin.append_right]
        · simp [sliceParamVars, slicePermEquiv, w', Fin.append_right]
      · rfl
      · rfl
  · intro V hUV x hx
    rw [← hF, valAt, valAt, ifnBc_mk, ifnBc_mk, valueKCC_mk, valueKCC_mk]
    unfold kccAt
    rw [FourierSection5.Bdd.kccBc_mk, FourierSection5.Bdd.kccBc_mk]
    congr 1
    apply Subtype.ext
    refine Setting.Fun.ext fun d => ?_
    have hVx : ((ext0 V x).C.base : Set M) ⊆ V.C.base :=
      reduce_extendVF_le V V x subset_rfl hx
    have hVux : ((ext0 V (Fin.append u x)).C.base : Set M) ⊆ V.C.base :=
      reduce_extendVF_le V V (Fin.append u x) subset_rfl (append_mem_base (fun j => hUV (hu j)) hx)
    have hV1 : Setting.Fun.value V
        (funBc (ext0 V x) V hVx (lastSlice V (irepBc hUV Grep).1 x)) d =
        Bounded.baseChangeKRC V.hc (ModelValueGroup M) (Bounded.adjoinPt_mono hVx d)
          (Setting.Fun.value (ext0 V x) (lastSlice V (irepBc hUV Grep).1 x) d) :=
      funBc_value hVx _ d
    have hV2 : Setting.Fun.value V
        (funBc (ext0 V (Fin.append u x)) V hVux
          (lastSlice V (irepBc (hTU.trans hUV) F).1 (Fin.append u x))) d =
        Bounded.baseChangeKRC V.hc (ModelValueGroup M) (Bounded.adjoinPt_mono hVux d)
          (Setting.Fun.value (ext0 V (Fin.append u x))
            (lastSlice V (irepBc (hTU.trans hUV) F).1 (Fin.append u x)) d) :=
      funBc_value hVux _ d
    have hL1 : Agr V.hc (Setting.Fun.value V
        (funBc (ext0 V x) V hVx (lastSlice V (irepBc hUV Grep).1 x)) d)
        (Setting.Fun.value V (irepBc hUV Grep).1 (Fin.append d x)) := by
      have ha1 : Agr V.hc
          (Setting.Fun.value V (funBc (ext0 V x) V hVx
            (lastSlice V (irepBc hUV Grep).1 x)) d)
          (Setting.Fun.value (ext0 V x) (lastSlice V (irepBc hUV Grep).1 x) d) := by
        rw [hV1]; exact Agr.bc _ _
      exact ha1.trans (lastSlice_value (irepBc hUV Grep).1 x d) (fun c hc =>
        Bounded.definable₁_of_mem (Or.inl (Bounded.adjoinPt_mono hVx d hc)))
    have hL2 : Agr V.hc (Setting.Fun.value V
        (funBc (ext0 V (Fin.append u x)) V hVux
          (lastSlice V (irepBc (hTU.trans hUV) F).1 (Fin.append u x))) d)
        (Setting.Fun.value V (irepBc (hTU.trans hUV) F).1 (Fin.append d (Fin.append u x))) := by
      have ha2 : Agr V.hc
          (Setting.Fun.value V (funBc (ext0 V (Fin.append u x)) V hVux
            (lastSlice V (irepBc (hTU.trans hUV) F).1 (Fin.append u x))) d)
          (Setting.Fun.value (ext0 V (Fin.append u x))
            (lastSlice V (irepBc (hTU.trans hUV) F).1 (Fin.append u x)) d) := by
        rw [hV2]; exact Agr.bc _ _
      exact ha2.trans (lastSlice_value (irepBc (hTU.trans hUV) F).1 (Fin.append u x) d) (fun c hc =>
        Bounded.definable₁_of_mem (Or.inl (Bounded.adjoinPt_mono hVux d hc)))
    have h3 : Agr U.hc (Setting.Fun.value V (irepBc hUV Grep).1 (Fin.append d x))
        (Setting.Fun.value U Gfun (Fin.append d x)) := by
      change Agr U.hc (Setting.Fun.value V (funBc U V hUV Gfun) (Fin.append d x)) _
      rw [funBc_value]
      exact Agr.bc (Bounded.adjoinPt_mono hUV _) _
    have h4 : Agr T.hc
        (Setting.Fun.value V (irepBc (hTU.trans hUV) F).1 (Fin.append d (Fin.append u x)))
        (Setting.Fun.value T F.1 (Fin.append d (Fin.append u x))) := by
      change Agr T.hc (Setting.Fun.value V (funBc T V (hTU.trans hUV) F.1) _) _
      rw [funBc_value]
      exact Agr.bc (Bounded.adjoinPt_mono (hTU.trans hUV) _) _
    have hsub1 : Bounded.adjoinPt (U.C.base : Set M) (Fin.append d x) ⊆
        Bounded.adjoinPt (V.C.base : Set M) d := by
      rintro w (hw | ⟨j, rfl⟩)
      · exact Or.inl (hUV hw)
      · refine Fin.addCases (fun l => ?_) (fun l => ?_) j
        · exact Or.inr ⟨l, by
            change (d l).val = (Fin.append d x (Fin.castAdd n l)).val
            simp [Fin.append_left]⟩
        · exact Or.inl (by
            change (Fin.append d x (Fin.natAdd 1 l)).val ∈ V.C.base
            rw [Fin.append_right]
            exact hx l)
    have hsub2 : Bounded.adjoinPt (T.C.base : Set M) (Fin.append d (Fin.append u x)) ⊆
        Bounded.adjoinPt (V.C.base : Set M) d := (hB21 d x).trans hsub1
    have hsub3 : Bounded.adjoinPt (V.C.base : Set M) (Fin.append d x) ⊆
        Bounded.adjoinPt (V.C.base : Set M) d := by
      rintro w (hw | ⟨j, rfl⟩)
      · exact Or.inl hw
      · refine Fin.addCases (fun l => ?_) (fun l => ?_) j
        · exact Or.inr ⟨l, by
            change (d l).val = (Fin.append d x (Fin.castAdd n l)).val
            simp [Fin.append_left]⟩
        · exact Or.inl (by
            change (Fin.append d x (Fin.natAdd 1 l)).val ∈ V.C.base
            rw [Fin.append_right]
            exact hx l)
    have hsub4 : Bounded.adjoinPt (V.C.base : Set M) (Fin.append d (Fin.append u x)) ⊆
        Bounded.adjoinPt (V.C.base : Set M) d := by
      rintro w (hw | ⟨j, rfl⟩)
      · exact Or.inl hw
      · refine Fin.addCases (fun l => ?_) (fun l => ?_) j
        · exact Or.inr ⟨l, by
            change (d l).val = (Fin.append d (Fin.append u x) (Fin.castAdd (m + n) l)).val
            simp [Fin.append_left]⟩
        · refine Fin.addCases (fun r => ?_) (fun r => ?_) l
          · exact Or.inl (by
              change (Fin.append d (Fin.append u x) (Fin.natAdd 1 (Fin.castAdd n r))).val ∈ V.C.base
              rw [Fin.append_right, Fin.append_left]
              exact hUV (hu r))
          · exact Or.inl (by
              change (Fin.append d (Fin.append u x) (Fin.natAdd 1 (Fin.natAdd m r))).val ∈ V.C.base
              rw [Fin.append_right, Fin.append_right]
              exact hx r)
    have h13 := hL1.trans h3 (fun c hc => Bounded.definable₁_of_mem (Or.inl (hsub3 hc)))
    have h13v := h13.trans (hval_agr d x) (fun c hc => Bounded.definable₁_of_mem (Or.inl (hsub1 hc)))
    have h13v4 := h13v.trans h4.symm (fun c hc => Bounded.definable₁_of_mem (Or.inl (hsub2 hc)))
    exact Agr.eq (h13v4.trans hL2.symm (fun c hc => Bounded.definable₁_of_mem (Or.inl (hsub4 hc))))

/-- Evaluating `H : KCCFamily p m` at a point `u : Fin m → VF M` via `H.sliceParam (n := 0)`
represents `kccToIFn0 U (valAt (ifnBc hTU f) u hu)`. -/
theorem _root_.SpecializingHK.PaperIII.Section3.KCCFamily.evalAt_representsAt
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M) {p m : ℕ}
    (H : KCCFamily p m) (z : Fin p → VF M) {T U : Setting M}
    (hTU : (T.C.base : Set M) ⊆ U.C.base) (f : IFn T m)
    (hH : H.RepresentsAt hc ϖ z T f)
    (u : Fin m → VF M) (hu : ∀ j, (u j).val ∈ (U.C.base : Set M)) :
    (H.sliceParam (n := 0)).RepresentsAt hc ϖ (Fin.append z u) U
      (kccToIFn0 U (valAt (ifnBc hTU f) u hu)) := by
  obtain ⟨g, hgRep, hgVal⟩ := H.sliceParam_representsAt (n := 0) hc ϖ z hTU f hH u hu
  have hge : g = kccToIFn0 U (valAt (ifnBc hTU f) u hu) := by
    apply FamilyKCCLawsAux.ifn0_eq_of_integralIFn_eq
    rw [integralIFn_kccToIFn0]
    have hv := hgVal U subset_rfl Fin.elim0 (fun i => i.elim0)
    have hval0 : valAt (ifnBc (subset_refl (U.C.base : Set M)) g) Fin.elim0 (fun i => i.elim0) =
        integralIFn U 0 g := by
      rw [ifnBc_refl]
      induction g using Submodule.Quotient.induction_on with | _ G =>
        rw [valAt, valueKCC_mk, integralIFn_mk]
        unfold kccAt
        rw [FourierSection5.Bdd.kccBc_mk]
        congr 1
        apply Subtype.ext
        have hU0 : ((ext0 U Fin.elim0).C.base : Set M) ⊆ U.C.base :=
          reduce_extendVF_le U U Fin.elim0 subset_rfl (fun i => i.elim0)
        change funBc (ext0 U Fin.elim0) U hU0 (lastSlice U G.1 Fin.elim0) = leb G.1
        rw [show leb G.1 = G.1 from pint_zero (S := U) G.1]
        refine Setting.Fun.ext fun d => ?_
        have hV1 : Agr U.hc
            (Setting.Fun.value U (funBc (ext0 U Fin.elim0) U hU0
              (lastSlice U G.1 Fin.elim0)) d)
            (Setting.Fun.value (ext0 U Fin.elim0) (lastSlice U G.1 Fin.elim0) d) := by
          rw [funBc_value]; exact Agr.bc _ _
        have hV2 := lastSlice_value G.1 (Fin.elim0 : Fin 0 → VF M) d
        have heq0 : Fin.append d (Fin.elim0 : Fin 0 → VF M) = d := append_elim0 d Fin.elim0
        rw [heq0] at hV2
        exact Agr.eq (hV1.trans hV2 (fun c hc => Bounded.definable₁_of_mem (Or.inl
          (Bounded.adjoinPt_mono hU0 d hc))))
    rw [hval0] at hv
    have happ : Fin.append u (Fin.elim0 : Fin 0 → VF M) = u := append_elim0 u Fin.elim0
    simpa only [happ] using hv
  rwa [← hge]

/-! #### 3. Multiplying a `KCCFamily` by `oPowCode n` (`KCCFamily.mulOPow`) -/

/-- Multiply every object in `H : KCCFamily p m` by `oPowCode n` at parameter `rIdx : Fin p`. -/
def _root_.SpecializingHK.PaperIII.Section3.KCCFamily.mulOPow {p m : ℕ}
    (H : KCCFamily p m) (n : ℕ) (rIdx : Fin p) : KCCFamily p m where
  r := H.r
  k i := H.k i + n
  ε := H.ε
  hε := H.hε
  code i := ClosureAux.paramMulObjCodeP (H.code i)
    (relabelParams (UniformAux.oPowCode n) (Sum.elim (fun _ => Sum.inl rIdx) Fin.elim0))
  qf i := ClosureAux.paramMulObjCodeP_isQF (H.qf i)
    (relabelParams_qf (UniformAux.oPowCode_isQF n) _)

private theorem reindex_realize {p j k m : ℕ} (h : j = k)
    (φ : LRVpt.Formula ((Fin p ⊕ Fin 0) ⊕ (Fin j ⊕ Fin m)))
    {K : Type} [LRV.Structure K] (pt : K)
    (v : (Fin p ⊕ Fin 0) ⊕ (Fin k ⊕ Fin m) → K) :
    Holds pt (h ▸ φ : LRVpt.Formula ((Fin p ⊕ Fin 0) ⊕ (Fin k ⊕ Fin m))) v ↔
      Holds pt φ (v ∘ Sum.map id (Sum.map (Fin.cast h) id)) := by
  subst h
  change Holds pt φ v ↔ Holds pt φ (v ∘ Sum.map id (Sum.map id id))
  simp [Sum.map_id_id]

private theorem reindex_form_valueL {p j k m : ℕ} (h : j = k)
    (ω : FormCode ((Fin p ⊕ Fin 0) ⊕ (Fin j ⊕ Fin m)))
    (L : PointedLocalField)
    (v : (Fin p ⊕ Fin 0) ⊕ (Fin k ⊕ Fin m) → L.K) :
    (h ▸ ω : FormCode ((Fin p ⊕ Fin 0) ⊕ (Fin k ⊕ Fin m))).valueL L v =
      ω.valueL L (v ∘ Sum.map id (Sum.map (Fin.cast h) id)) := by
  subst h
  change ω.valueL L v = ω.valueL L (v ∘ Sum.map id (Sum.map id id))
  simp [Sum.map_id_id]

private theorem prod_form_valueL {p q k k' : ℕ} (A : VFCode p q k) (B : VFCode p q k')
    (L : PointedLocalField)
    (v : (Fin p ⊕ Fin q) ⊕ (Fin (k + k') ⊕ Fin (A.m + B.m)) → L.K) :
    (A.prod B).form.valueL L v =
      A.form.valueL L (v ∘ Sum.map id (Sum.map (Fin.castAdd k') (Fin.castAdd B.m))) +
      B.form.valueL L (v ∘ Sum.map id (Sum.map (Fin.natAdd k) (Fin.natAdd A.m))) := by
  have h1 : (A.prod B).form.valueL L v =
      (A.form.relabel (Sum.map id (Sum.map (Fin.castAdd k') (Fin.castAdd B.m)))).valueL L v +
      (B.form.relabel (Sum.map id (Sum.map (Fin.natAdd k) (Fin.natAdd A.m)))).valueL L v := by
    change (∑ j : Fin (A.form.r + B.form.r),
        (Fin.append
          (A.form.relabel (Sum.map id (Sum.map (Fin.castAdd k') (Fin.castAdd B.m)))).pres
          (B.form.relabel (Sum.map id (Sum.map (Fin.natAdd k) (Fin.natAdd A.m)))).pres j).valueL L v) =
      (∑ j : Fin A.form.r,
        ((A.form.relabel (Sum.map id (Sum.map (Fin.castAdd k') (Fin.castAdd B.m)))).pres j).valueL L v) +
      (∑ j : Fin B.form.r,
        ((B.form.relabel (Sum.map id (Sum.map (Fin.natAdd k) (Fin.natAdd A.m)))).pres j).valueL L v)
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      exact congrArg (fun p : PresCode _ => p.valueL L v) (Fin.append_left _ _ j)
    · refine Finset.sum_congr rfl fun j _ => ?_
      exact congrArg (fun p : PresCode _ => p.valueL L v) (Fin.append_right _ _ j)
  rw [h1, formCode_relabel_valueL_E, formCode_relabel_valueL_E]

private theorem paramFibreCode_paramMulObjCodeP_volL {p N k d : ℕ}
    (A : VFCode p 0 (N + k)) (B : VFCode p 0 d) (hA : A.IsQF) (hB : B.IsQF)
    (L : PointedLocalField) (z : Fin p → L.carrier) (y : Fin N → L.carrier) :
    (paramFibreCode (ClosureAux.paramMulObjCodeP A B)).volL L (Fin.append z y) Fin.elim0 =
      (paramFibreCode A).volL L (Fin.append z y) Fin.elim0 * B.volL L z Fin.elim0 := by
  let B' : VFCode (p + N) 0 d := relabelParams B (Sum.map (Fin.castAdd N) id)
  have hB'_qf : B'.IsQF := relabelParams_qf hB _
  have hA_qf : (paramFibreCode A).IsQF :=
    ⟨hA.1.relabel _, fun j => (hA.2 j).relabel _⟩
  have hB'_vol : B'.volL L (Fin.append z y) Fin.elim0 = B.volL L z Fin.elim0 := by
    apply relabelParams_vol
    funext u
    rcases u with j | j
    · simp [PointedLocalField.assign, mixedAssign, Fin.append_left]
    · exact j.elim0
  rw [← hB'_vol, ← volL_prod (paramFibreCode A) B' hA_qf hB'_qf L (Fin.append z y) Fin.elim0]
  have hcast1 (q : Fin N) :
      Fin.cast (Nat.add_assoc N k d) (Fin.castAdd d (Fin.castAdd k q)) = Fin.castAdd (k + d) q :=
    Fin.ext (by simp)
  have hcast2 (q : Fin k) :
      Fin.cast (Nat.add_assoc N k d) (Fin.castAdd d (Fin.natAdd N q)) = Fin.natAdd N (Fin.castAdd d q) :=
    Fin.ext (by simp)
  have hcast3 (q : Fin d) :
      Fin.cast (Nat.add_assoc N k d) (Fin.natAdd (N + k) q) = Fin.natAdd N (Fin.natAdd k q) :=
    Fin.ext (by simp; omega)
  have hassign_left (w : Fin (k + d) → L.carrier) (t : Fin (A.m + B.m) → L.RV) :
      (((paramFibreCode (ClosureAux.paramMulObjCodeP A B)).assignL L (Fin.append z y) Fin.elim0 w t ∘
          paramFibreVars p N (k + d) (A.m + B.m)) ∘
        Sum.map id (Sum.map (Fin.cast (Nat.add_assoc N k d)) id)) ∘
        Sum.map id (Sum.map (Fin.castAdd d) (Fin.castAdd B.m)) =
      (((paramFibreCode A).prod B').assignL L (Fin.append z y) Fin.elim0 w t ∘
        Sum.map id (Sum.map (Fin.castAdd d) (Fin.castAdd B.m))) ∘
        paramFibreVars p N k A.m := by
    funext u
    rcases u with (j | j) | (j | j)
    · simp [paramFibreVars, VFCode.assignL, PointedLocalField.assign, mixedAssign, Fin.append_left]
    · exact j.elim0
    · refine Fin.addCases (fun q => ?_) (fun q => ?_) j
      · simp only [Function.comp_apply, Sum.map_inr, Sum.map_inl, Fin.addCases_left, hcast1,
          paramFibreVars, Sum.elim_inr, Sum.elim_inl, VFCode.assignL, PointedLocalField.assign,
          mixedAssign, Fin.append_right, id_eq]
      · simp only [Function.comp_apply, Sum.map_inr, Sum.map_inl, Fin.addCases_right, hcast2,
          paramFibreVars, Sum.elim_inr, Sum.elim_inl, VFCode.assignL]
    · simp [paramFibreVars, VFCode.assignL]
  have hassign_right (w : Fin (k + d) → L.carrier) (t : Fin (A.m + B.m) → L.RV) :
      (((paramFibreCode (ClosureAux.paramMulObjCodeP A B)).assignL L (Fin.append z y) Fin.elim0 w t ∘
          paramFibreVars p N (k + d) (A.m + B.m)) ∘
        Sum.map id (Sum.map (Fin.cast (Nat.add_assoc N k d)) id)) ∘
        Sum.map id (Sum.map (Fin.natAdd (N + k)) (Fin.natAdd A.m)) =
      (((paramFibreCode A).prod B').assignL L (Fin.append z y) Fin.elim0 w t ∘
        Sum.map id (Sum.map (Fin.natAdd k) (Fin.natAdd A.m))) ∘
        Sum.map (Sum.map (Fin.castAdd N) id) id := by
    funext u
    rcases u with (j | j) | (j | j)
    · simp [paramFibreVars, VFCode.assignL, PointedLocalField.assign, mixedAssign, Fin.append_left]
    · exact j.elim0
    · simp only [Function.comp_apply, Sum.map_inr, Sum.map_inl, hcast3, paramFibreVars,
        Sum.elim_inr, Sum.elim_inl, Fin.addCases_right, VFCode.assignL, id_eq]
    · simp [paramFibreVars, VFCode.assignL]
  unfold VFCode.volL
  refine tsum_congr fun t => ?_
  have hfib : (paramFibreCode (ClosureAux.paramMulObjCodeP A B)).fibreL L (Fin.append z y) Fin.elim0 t =
      ((paramFibreCode A).prod B').fibreL L (Fin.append z y) Fin.elim0 t := by
    ext w
    change Holds L.pt ((ClosureAux.paramMulObjCodeP A B).dom.relabel _) _ ↔
      Holds L.pt (((paramFibreCode A).dom.relabel _) ⊓ (B'.dom.relabel _)) _
    rw [AffineAux.holds_relabel]
    dsimp only [ClosureAux.paramMulObjCodeP, reindexParamCode]
    rw [reindex_realize (Nat.add_assoc N k d)]
    change Holds L.pt (A.dom.relabel _ ⊓ B.dom.relabel _) _ ↔ _
    rw [Holds, Holds, Formula.realize_inf, Formula.realize_inf]
    change (Holds L.pt (A.dom.relabel _) _ ∧ Holds L.pt (B.dom.relabel _) _) ↔
      (Holds L.pt ((A.dom.relabel _).relabel _) _ ∧ Holds L.pt ((B.dom.relabel _).relabel _) _)
    erw [AffineAux.holds_relabel, AffineAux.holds_relabel, AffineAux.holds_relabel,
      AffineAux.holds_relabel, AffineAux.holds_relabel, AffineAux.holds_relabel]
    exact and_congr
      (congrArg (Holds L.pt A.dom) (hassign_left w t)).to_iff
      (congrArg (Holds L.pt B.dom) (hassign_right w t)).to_iff
  rw [hfib]
  refine lintegral_congr fun w => congrArg (qpowQ L.carrier) ?_
  change ((ClosureAux.paramMulObjCodeP A B).form.relabel _).valueL L _ =
    (((paramFibreCode A).prod B').form).valueL L _
  rw [formCode_relabel_valueL_E]
  dsimp only [ClosureAux.paramMulObjCodeP, reindexParamCode]
  rw [reindex_form_valueL (Nat.add_assoc N k d), prod_form_valueL, prod_form_valueL]
  change A.form.valueL L _ + B.form.valueL L _ =
    (A.form.relabel _).valueL L _ + (B.form.relabel _).valueL L _
  erw [formCode_relabel_valueL_E, formCode_relabel_valueL_E]
  exact congrArg₂ (· + ·)
    (congrArg (A.form.valueL L) (hassign_left w t))
    (congrArg (B.form.valueL L) (hassign_right w t))

theorem _root_.SpecializingHK.PaperIII.Section3.KCCFamily.mulOPow_loc {p m : ℕ}
    (H : KCCFamily p m) (n : ℕ) (rIdx : Fin p) (L : PointedLocalField)
    (ψ : AddChar L.carrier ℂ) (z : Fin p → L.carrier) (a : Fin m → L.carrier)
    (hr : z rIdx ≠ 0) :
    (H.mulOPow n rIdx).loc L ψ z a =
      ((dxMeasure L.carrier n (cube L.carrier 0 (ordZ L.carrier (z rIdx)))).toReal : ℂ) *
        H.loc L ψ z a := by
  let B : VFCode p 0 n :=
    relabelParams (UniformAux.oPowCode n) (Sum.elim (fun _ => Sum.inl rIdx) Fin.elim0)
  have hBqf : B.IsQF := relabelParams_qf (UniformAux.oPowCode_isQF n) _
  have hBvol : B.volL L z Fin.elim0 =
      haarPi L.carrier n (cube L.carrier 0 (ordZ L.carrier (z rIdx))) := by
    rw [relabelParams_vol (UniformAux.oPowCode n) _ L z Fin.elim0 ![z rIdx] Fin.elim0 (by
      funext u
      rcases u with j | j
      · rw [Fin.eq_zero j]; rfl
      · exact j.elim0)]
    exact UniformAux.oPowCode_volL n L hr
  have hqnn : 0 ≤ qInvSqrt L.carrier ^ n :=
    pow_nonneg (by unfold qInvSqrt; exact Real.rpow_nonneg (Nat.cast_nonneg _) _) n
  have hdx : (dxMeasure L.carrier n (cube L.carrier 0 (ordZ L.carrier (z rIdx)))).toReal =
      qInvSqrt L.carrier ^ n * (B.volL L z Fin.elim0).toReal := by
    rw [hBvol, dxMeasure, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hqnn]
  change spPsi (fun d => (H.mulOPow n rIdx).slice L z a d) ψ =
    ((dxMeasure L.carrier n (cube L.carrier 0 (ordZ L.carrier (z rIdx)))).toReal : ℂ) *
      spPsi (fun d => H.slice L z a d) ψ
  rw [UniformAux.spPsi_mul_left]
  refine congrArg (fun g => spPsi g ψ) (funext fun d => ?_)
  unfold KCCFamily.slice KCCFamily.mulOPow
  dsimp only
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [paramFibreCode_paramMulObjCodeP_volL (H.code i) B (H.qf i) hBqf L z (Fin.append ![d] a),
    ENNReal.toReal_mul, pow_add, hdx]
  ring

theorem _root_.SpecializingHK.PaperIII.Section3.KCCFamily.mulOPow_representsAt
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M) {p m : ℕ}
    (H : KCCFamily p m) (n : ℕ) (rIdx : Fin p) (z : Fin p → VF M) (T : Setting M) (hThc : T.hc = hc)
    (hr0 : z rIdx ≠ 0) (hrT : (z rIdx).val ∈ (T.C.base : Set M)) (f : IFn T m)
    (hH : H.RepresentsAt hc ϖ z T f) :
    (H.mulOPow n rIdx).RepresentsAt hc ϖ z T (toKCC T (oPow' T n (z rIdx) hr0 hrT) • f) := by
  subst hThc
  obtain ⟨X, F, hF, hrep, hreal⟩ := hH
  let U := UniformAux.oPowObj T n (z rIdx) hr0 hrT
  let Z : (i : Fin H.r) → VFObject (M := M) (T.C.base : Set M) ((1 + m) + (H.k i + n)) :=
    fun i => Bounded.permObj (finCongr (Nat.add_assoc (1 + m) (H.k i) n))
      (DiamondProduct.VFObject.product T.hc (X i) U)
  have hfun : (Quotient.mk _ (signedRep (fun i => H.k i + n) H.ε Z) : T.Fun (1 + m)) =
      oPow' T n (z rIdx) hr0 hrT • F.1 := by
    rw [← ClosureAux.smulRep_signedRep T U H.k H.ε X, ClosureAux.mk_smulRep_eq,
      UniformAux.toKRC_cls_oPowObj, hrep]
  have hinv : FirstInv T mmSet (oPow' T n (z rIdx) hr0 hrT • F.1) := by
    intro d d' x hdd'
    rw [smul_value, smul_value]
    exact Agr.mul ((Agr.bc (Bounded.subset_adjoinPt _ _) _).trans
      (Agr.bc (Bounded.subset_adjoinPt _ _) _).symm
      (fun c hc => Bounded.definable₁_of_mem (Or.inl (Bounded.subset_adjoinPt _ _ hc))))
      (F.2 d d' x hdd')
  let Grep : IRep T m := ⟨oPow' T n (z rIdx) hr0 hrT • F.1, hinv⟩
  refine ⟨Z, Grep, ?_, hfun.symm, ?_⟩
  · rw [← hF]
    exact kccSmul_mk_eq (oPow' T n (z rIdx) hr0 hrT) F
  · intro i C hC
    refine ClosureAux.paramMulObjCodeP_realizesIn T.hc ϖ z (X i) U _ _ C hC (hreal i C hC) ?_
    apply SchwartzFamiliesAux.relabelParams_realizesIn' T.hc ϖ C _
    have hcomp : vfAssign z ∘ Sum.elim (fun _ : Fin 1 => (Sum.inl rIdx : Fin p ⊕ Fin 0)) Fin.elim0 =
        vfAssign ![z rIdx] := by
      funext u
      rcases u with j | j
      · rw [Fin.eq_zero j]; rfl
      · exact j.elim0
    rw [hcomp]
    exact UniformAux.oPowCode_realizesIn T.hc ϖ T n (z rIdx) hr0 hrT C hC

/-! #### 4. Restricting a `KCCFamily` to an open cube (`KCCFamily.restrictBall`) and box slices -/

/-- Restrict a code `VFCode p 0 ((1 + n) + k)` to the open cube `∀ j, v(x_j - a_j) < v(c)`. -/
def restrictBallCode {p n k : ℕ} (aIdx : Fin n → Fin p) (cIdx : Fin p)
    (code : VFCode p 0 ((1 + n) + k)) : VFCode p 0 ((1 + n) + k) where
  m := code.m
  dom := code.dom ⊓ Formula.iInf fun j : Fin n =>
    ∼ (PtTerm.le
      (PtTerm.rv (PtTerm.vfSub
        (Term.var (Sum.inr (Sum.inl (Fin.castAdd k (Fin.natAdd 1 j)))))
        (Term.var (Sum.inl (Sum.inl (aIdx j))))))
      (PtTerm.rv (Term.var (Sum.inl (Sum.inl cIdx)))))
  form := code.form

theorem restrictBallCode_isQF {p n k : ℕ} (aIdx : Fin n → Fin p) (cIdx : Fin p)
    {code : VFCode p 0 ((1 + n) + k)} (hq : code.IsQF) :
    (restrictBallCode aIdx cIdx code).IsQF :=
  ⟨hq.1.inf (isQF_iInf_E fun _ => (BoundedFormula.IsAtomic.rel _ _).isQF.not), hq.2⟩

/-- Restrict a `KCCFamily p n` to the open cube `𝔬(z ∘ aIdx, v(z cIdx))`. -/
def _root_.SpecializingHK.PaperIII.Section3.KCCFamily.restrictBall {p n : ℕ}
    (H : KCCFamily p n) (aIdx : Fin n → Fin p) (cIdx : Fin p) : KCCFamily p n where
  r := H.r
  k := H.k
  ε := H.ε
  hε := H.hε
  code i := restrictBallCode aIdx cIdx (H.code i)
  qf i := restrictBallCode_isQF aIdx cIdx (H.qf i)

private theorem realize_vfSub_pt {K α : Type} [LRV.Structure K] (pt : K)
    (s : α → K) (xVar aVar : α) :
    (PtTerm.vfSub (Term.var xVar) (Term.var aVar)).realize (M := Pointed K pt) s =
      iVFAdd (s xVar) (iVFNeg (s aVar)) := by
  let negA : LRVpt.Term α := Term.func (Sum.inl Fn.vfNeg) ![Term.var aVar]
  let v : α → Pointed K pt := SpecializingHK.PaperI.Section2.Pointed.mk pt ∘ s
  have hneg : negA.realize (M := Pointed K pt) v = iVFNeg (s aVar) :=
    Term.realize_functions_apply₁ (L := LRVpt) (f := Sum.inl Fn.vfNeg) (t := Term.var aVar) (v := v)
  have hadd : (PtTerm.vfSub (Term.var xVar) (Term.var aVar)).realize (M := Pointed K pt) v =
      iVFAdd (s xVar) (negA.realize (M := Pointed K pt) v) :=
    Term.realize_functions_apply₂ (L := LRVpt) (f := Sum.inl Fn.vfAdd)
      (t₁ := Term.var xVar) (t₂ := negA) (v := v)
  exact hadd.trans (congrArg (iVFAdd (s xVar)) hneg)

private theorem holds_vfSub_lt_local (L : PointedLocalField) {α : Type} (s : α → L.K)
    (cVar xVar aVar : α) (c x a : L.carrier)
    (hc : s cVar = Sum.inl c) (hx : s xVar = Sum.inl x) (ha : s aVar = Sum.inl a) :
    Holds L.pt (∼ (PtTerm.le
      (PtTerm.rv (PtTerm.vfSub (Term.var xVar) (Term.var aVar)))
      (PtTerm.rv (Term.var cVar)))) s ↔
      vL L.carrier (x - a) < vL L.carrier c := by
  rw [Holds, Formula.realize_not, SchwartzAux.realize_ptLe',
    SchwartzAux.realize_ptRV', SchwartzAux.realize_ptRV', realize_vfSub_pt, Term.realize_var,
    hx, ha, hc, ACVFQE.Models.ConcreteValued.vfNeg_eq, ACVFQE.Models.ConcreteValued.vfAdd_eq,
    ← sub_eq_add_neg, ACVFQE.Models.ConcreteValued.rvMap_eq, ACVFQE.Models.ConcreteValued.rvMap_eq]
  change (¬ iLe (Sum.inr (RVCalc.rv (vL L.carrier) (x - a)) : L.K)
      (Sum.inr (RVCalc.rv (vL L.carrier) c) : L.K)) ↔ vL L.carrier (x - a) < vL L.carrier c
  rw [ACVFQE.Models.ConcreteValued.le_inr, _root_.RVCalc.vrv_rv, _root_.RVCalc.vrv_rv, not_le]

theorem _root_.SpecializingHK.PaperIII.Section3.KCCFamily.restrictBall_loc {p n : ℕ}
    (H : KCCFamily p n) (aIdx : Fin n → Fin p) (cIdx : Fin p)
    (L : PointedLocalField) (ψ : AddChar L.carrier ℂ)
    (z : Fin p → L.carrier) (x : Fin n → L.carrier)
    (hc0 : z cIdx ≠ 0) (hx : x ∈ cube L.carrier (z ∘ aIdx) (ordZ L.carrier (z cIdx))) :
    (H.restrictBall aIdx cIdx).loc L ψ z x = H.loc L ψ z x := by
  have hxlt := (UniformAux.cube_mem_iff_vL_lt L.carrier (z ∘ aIdx) hc0 x).mp hx
  change spPsi (fun d => (H.restrictBall aIdx cIdx).slice L z x d) ψ =
    spPsi (fun d => H.slice L z x d) ψ
  refine congrArg (fun g => spPsi g ψ) (funext fun d => ?_)
  unfold KCCFamily.slice KCCFamily.restrictBall
  dsimp only
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  unfold VFCode.volL
  refine tsum_congr fun t => ?_
  have hfib : (paramFibreCode (restrictBallCode aIdx cIdx (H.code i))).fibreL L
      (Fin.append z (Fin.append ![d] x)) Fin.elim0 t =
      (paramFibreCode (H.code i)).fibreL L (Fin.append z (Fin.append ![d] x)) Fin.elim0 t := by
    ext w
    change ((restrictBallCode aIdx cIdx (H.code i)).dom.relabel _).Realize
        (M := Pointed L.K L.pt) _ ↔
      ((H.code i).dom.relabel _).Realize (M := Pointed L.K L.pt) _
    rw [Formula.realize_relabel, Formula.realize_relabel]
    unfold restrictBallCode
    dsimp only
    rw [Formula.realize_inf, Formula.realize_iInf]
    refine and_iff_left fun j => ?_
    exact (holds_vfSub_lt_local L _ _ _ _ (z cIdx) (x j) (z (aIdx j))
      (by simp [paramFibreVars, VFCode.assignL, PointedLocalField.assign, mixedAssign, Fin.append_left])
      (by simp [paramFibreVars, VFCode.assignL, PointedLocalField.assign, mixedAssign, Fin.append_right])
      (by simp [paramFibreVars, VFCode.assignL, PointedLocalField.assign, mixedAssign, Fin.append_left])).mpr
      (hxlt j)
  rw [hfib]
  rfl

theorem _root_.SpecializingHK.PaperIII.Section3.KCCFamily.restrictBall_representsAt
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M) {p n : ℕ}
    (H : KCCFamily p n) (aIdx : Fin n → Fin p) (cIdx : Fin p)
    (z : Fin p → VF M) (T : Setting M) (f : IFn T n)
    (hc0 : z cIdx ≠ 0) (haT : ∀ j, (z (aIdx j)).val ∈ (T.C.base : Set M))
    (hcT : (z cIdx).val ∈ (T.C.base : Set M))
    (hH : H.RepresentsAt hc ϖ z T f) :
    (H.restrictBall aIdx cIdx).RepresentsAt hc ϖ z T
      (mulIFn T n (indBall T (z ∘ aIdx) (z cIdx) hc0 haT hcT) f) := by
  obtain ⟨X, F, hF, hrep, hreal⟩ := hH
  have hrep' : F.1 = Quotient.mk _ (UniformAux.auxSignedRep H.k H.ε X) := hrep
  obtain ⟨Grep, hG1, hG2⟩ := UniformAux.irep_restrictBall (subset_refl (T.C.base : Set M)) F
    H.k H.ε X H.hε hrep' (z ∘ aIdx) (z cIdx) hc0 haT hcT
  have hext (i : Fin H.r) : Bounded.extObj (subset_refl (T.C.base : Set M)) (X i) = X i :=
    Bounded.obj_ext rfl (fun _ => Iff.rfl) (fun _ _ _ => rfl)
  simp_rw [hext] at hG1
  refine ⟨fun i => UniformAux.restrictBallObj T (z ∘ aIdx) (z cIdx) hc0 haT hcT (X i),
    Grep, ?_, hG1, ?_⟩
  · rw [hG2, ifnBc_refl, hF]
  · intro i C hC
    dsimp only [KCCFamily.restrictBall]
    have hi := hreal i C hC
    refine ⟨hi.arity, fun x t => ?_, fun w => hi.form ⟨w.val, w.property.1⟩⟩
    change ((x, _) ∈ (X i).carrier.carrier ∧
      ∀ j : Fin n, Valued.v (x (Fin.castAdd (H.k i) (Fin.natAdd 1 j)) - z (aIdx j)) <
        Valued.v (z cIdx)) ↔ _
    change _ ↔ ((H.code i).dom ⊓ _).Realize (M := Pointed M ϖ) _
    rw [Formula.realize_inf, Formula.realize_iInf]
    refine and_congr (hi.dom x t) (forall_congr' fun j => ?_)
    change _ ↔ ¬ (PtTerm.le _ _).Realize (M := Pointed M ϖ) _
    rw [SchwartzAux.realize_ptLe', SchwartzAux.realize_ptRV', SchwartzAux.realize_ptRV',
      realize_vfSub_pt, Term.realize_var]
    have hsub : iVFAdd (x (Fin.castAdd (H.k i) (Fin.natAdd 1 j))).val (iVFNeg (z (aIdx j)).val) =
        (x (Fin.castAdd (H.k i) (Fin.natAdd 1 j)) - z (aIdx j)).val := by
      rw [sub_eq_add_neg]; rfl
    change _ ↔ ¬ iLe (iRv (iVFAdd (x (Fin.castAdd (H.k i) (Fin.natAdd 1 j))).val
        (iVFNeg (z (aIdx j)).val))) (iRv (z cIdx).val)
    rw [hsub]
    have hcompat := modelValued_compatible (z cIdx) (x (Fin.castAdd (H.k i) (Fin.natAdd 1 j)) - z (aIdx j))
    exact (not_le.symm.trans (not_congr hcompat.symm))

/-- Local slices of `ClosureAux.restrictBoxKCCFamily eIdx H` agree with `H` on `InBoxL (z eIdx)`. -/
theorem restrictBoxKCCFamily_slice {p n : ℕ} (eIdx : Fin p) (H : KCCFamily p n)
    (L : PointedLocalField) (z : Fin p → L.carrier) (x : Fin n → L.carrier) (d : L.carrier)
    (he0 : z eIdx ≠ 0) (hx : InBoxL (z eIdx) x) :
    (ClosureAux.restrictBoxKCCFamily eIdx H).slice L z x d = H.slice L z x d := by
  have hxle := (inBoxL_iff_vL he0 x).mp hx
  unfold KCCFamily.slice ClosureAux.restrictBoxKCCFamily
  dsimp only
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  unfold VFCode.volL
  refine tsum_congr fun t => ?_
  have hfib : (paramFibreCode (ClosureAux.restrictBoxCode eIdx (H.code i))).fibreL L
      (Fin.append z (Fin.append ![d] x)) Fin.elim0 t =
      (paramFibreCode (H.code i)).fibreL L (Fin.append z (Fin.append ![d] x)) Fin.elim0 t := by
    ext w
    change ((ClosureAux.restrictBoxCode eIdx (H.code i)).dom.relabel _).Realize
        (M := Pointed L.K L.pt) _ ↔
      ((H.code i).dom.relabel _).Realize (M := Pointed L.K L.pt) _
    rw [Formula.realize_relabel, Formula.realize_relabel]
    unfold ClosureAux.restrictBoxCode
    dsimp only
    rw [Formula.realize_inf, Formula.realize_iInf]
    refine and_iff_left fun j => ?_
    rw [SchwartzAux.realize_ptLe', SchwartzAux.realize_ptRV', SchwartzAux.realize_ptRV',
      Term.realize_var, Term.realize_var]
    have he1 : ((paramFibreCode (ClosureAux.restrictBoxCode eIdx (H.code i))).assignL L
        (Fin.append z (Fin.append ![d] x)) Fin.elim0 w t ∘
        paramFibreVars p (1 + n) (H.k i) (H.code i).m) (Sum.inl (Sum.inl eIdx)) =
        Sum.inl (z eIdx) := by
      simp [paramFibreVars, VFCode.assignL, PointedLocalField.assign, mixedAssign, Fin.append_left]
    have hx1 : ((paramFibreCode (ClosureAux.restrictBoxCode eIdx (H.code i))).assignL L
        (Fin.append z (Fin.append ![d] x)) Fin.elim0 w t ∘
        paramFibreVars p (1 + n) (H.k i) (H.code i).m)
        (Sum.inr (Sum.inl (Fin.castAdd (H.k i) (Fin.natAdd 1 j)))) =
        Sum.inl (x j) := by
      simp [paramFibreVars, VFCode.assignL, PointedLocalField.assign, mixedAssign, Fin.append_right]
    change iLe (iRv (((paramFibreCode (ClosureAux.restrictBoxCode eIdx (H.code i))).assignL L
          (Fin.append z (Fin.append ![d] x)) Fin.elim0 w t ∘
          paramFibreVars p (1 + n) (H.k i) (H.code i).m) (Sum.inl (Sum.inl eIdx))))
        (iRv (((paramFibreCode (ClosureAux.restrictBoxCode eIdx (H.code i))).assignL L
          (Fin.append z (Fin.append ![d] x)) Fin.elim0 w t ∘
          paramFibreVars p (1 + n) (H.k i) (H.code i).m)
          (Sum.inr (Sum.inl (Fin.castAdd (H.k i) (Fin.natAdd 1 j))))))
    rw [he1, hx1, ACVFQE.Models.ConcreteValued.rvMap_eq, ACVFQE.Models.ConcreteValued.rvMap_eq,
      ACVFQE.Models.ConcreteValued.le_inr, _root_.RVCalc.vrv_rv, _root_.RVCalc.vrv_rv]
    exact hxle j
  rw [hfib]
  rfl

theorem restrictBoxKCCFamily_loc {p n : ℕ} (eIdx : Fin p) (H : KCCFamily p n)
    (L : PointedLocalField) (ψ : AddChar L.carrier ℂ)
    (z : Fin p → L.carrier) (x : Fin n → L.carrier)
    (he0 : z eIdx ≠ 0) (hx : InBoxL (z eIdx) x) :
    (ClosureAux.restrictBoxKCCFamily eIdx H).loc L ψ z x = H.loc L ψ z x := by
  change spPsi (fun d => (ClosureAux.restrictBoxKCCFamily eIdx H).slice L z x d) ψ =
    spPsi (fun d => H.slice L z x d) ψ
  exact congrArg (fun g => spPsi g ψ) (funext fun d =>
    restrictBoxKCCFamily_slice eIdx H L z x d he0 hx)

/-! #### 5. Phase twist `KCCFamily.twist` -/

/-- Term substitution sending the character coordinate `d` to `d - ∑ i, z (aIdx i) * x i`. -/
def twistSubst {p n k l : ℕ} (aIdx : Fin n → Fin p) :
    (Fin p ⊕ Fin 0) ⊕ (Fin ((1 + n) + k) ⊕ Fin l) →
      LRVpt.Term ((Fin p ⊕ Fin 0) ⊕ (Fin ((1 + n) + k) ⊕ Fin l)) :=
  Sum.elim
    (Sum.elim (fun j => Term.var (Sum.inl (Sum.inl j))) Fin.elim0)
    (Sum.elim
      (Fin.addCases
        (Fin.addCases
          (fun _ => UniformAux.vfSubDotT
            (Term.var (Sum.inr (Sum.inl (Fin.castAdd k (Fin.castAdd n 0)))))
            (fun i => Term.var (Sum.inl (Sum.inl (aIdx i))))
            (fun i => Term.var (Sum.inr (Sum.inl (Fin.castAdd k (Fin.natAdd 1 i))))))
          (fun j => Term.var (Sum.inr (Sum.inl (Fin.castAdd k (Fin.natAdd 1 j))))))
        (fun j => Term.var (Sum.inr (Sum.inl (Fin.natAdd (1 + n) j)))))
      (fun j => Term.var (Sum.inr (Sum.inr j))))

def twistCode {p n k : ℕ} (aIdx : Fin n → Fin p) (c : VFCode p 0 ((1 + n) + k)) :
    VFCode p 0 ((1 + n) + k) where
  m := c.m
  dom := c.dom.subst (twistSubst aIdx)
  form := UniformAux.formCodeSubst (twistSubst aIdx) c.form

theorem twistCode_isQF {p n k : ℕ} (aIdx : Fin n → Fin p) {c : VFCode p 0 ((1 + n) + k)}
    (hc : c.IsQF) : (twistCode aIdx c).IsQF :=
  ⟨UniformAux.subst_isQF hc.1 _, UniformAux.formCodeSubst_isQF hc.2 _⟩

/-- Phase-twist a `KCCFamily p n` by `a = z ∘ aIdx` (`d ↦ d - a · x`), representing `twistIFn`. -/
def _root_.SpecializingHK.PaperIII.Section3.KCCFamily.twist {p n : ℕ}
    (H : KCCFamily p n) (aIdx : Fin n → Fin p) : KCCFamily p n where
  r := H.r
  k := H.k
  ε := H.ε
  hε := H.hε
  code i := twistCode aIdx (H.code i)
  qf i := twistCode_isQF aIdx (H.qf i)

private theorem twistSubst_realize {K U : Type} [CommRing K] [LRV.Structure U]
    (pack : K → U)
    (hzero : Structure.funMap (L := LRV) (M := U) Fn.vfZero Fin.elim0 = pack 0)
    (hadd : ∀ x₁ x₂ : K, iVFAdd (pack x₁) (pack x₂) = pack (x₁ + x₂))
    (hmul : ∀ x₁ x₂ : K, iVFMul (pack x₁) (pack x₂) = pack (x₁ * x₂))
    (hneg : ∀ x : K, iVFNeg (pack x) = pack (-x))
    (pt : U) {p n k l : ℕ} (aIdx : Fin n → Fin p)
    (z : Fin p → K) (d : K) (x : Fin n → K) (w : Fin k → K) (t : Fin l → U) :
    let g : (Fin p ⊕ Fin 0) ⊕ (Fin ((1 + n) + k) ⊕ Fin l) → U :=
      Sum.elim (Sum.elim (fun i => pack (z i)) Fin.elim0)
        (Sum.elim (fun i => pack (Fin.append (Fin.append ![d] x) w i)) t)
    (fun u => (twistSubst (k := k) (l := l) aIdx u).realize (M := Pointed U pt) g) =
      Sum.elim (Sum.elim (fun i => pack (z i)) Fin.elim0)
        (Sum.elim (fun i => pack (Fin.append (Fin.append ![d - ∑ j, z (aIdx j) * x j] x) w i)) t) := by
  intro g
  funext u
  rcases u with (j | j) | (j | j)
  · rfl
  · exact j.elim0
  · refine Fin.addCases (fun q => ?_) (fun q => ?_) j
    · refine Fin.addCases (fun r => ?_) (fun r => ?_) q
      · rw [Fin.eq_zero r]
        simp only [twistSubst, Sum.elim_inr, Sum.elim_inl, Fin.addCases_left,
          Fin.append_left, Matrix.cons_val_zero]
        exact UniformAux.realize_vfSubDotT pack pt g hzero hadd hmul hneg _ _ _ d
          (fun m => z (aIdx m)) x
          (by simp [g, Fin.append_left])
          (fun m => by simp [g])
          (fun m => by simp [g, Fin.append_left, Fin.append_right])
      · simp [twistSubst, g, Fin.append_left, Fin.append_right]
    · simp [twistSubst, g, Fin.append_right]
  · rfl

theorem _root_.SpecializingHK.PaperIII.Section3.KCCFamily.twist_slice {p n : ℕ}
    (H : KCCFamily p n) (aIdx : Fin n → Fin p) (L : PointedLocalField)
    (z : Fin p → L.carrier) (x : Fin n → L.carrier) (d : L.carrier) :
    (H.twist aIdx).slice L z x d =
      H.slice L z x (d - dot L.carrier (z ∘ aIdx) x) := by
  unfold KCCFamily.slice KCCFamily.twist
  dsimp only
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  have hreal (w : Fin (H.k i) → L.carrier) (t : Fin (H.code i).m → L.RV) :
      (fun u => (twistSubst (k := H.k i) (l := (H.code i).m) aIdx u).realize (M := Pointed L.K L.pt)
          ((paramFibreCode (twistCode aIdx (H.code i))).assignL L
            (Fin.append z (Fin.append ![d] x)) Fin.elim0 w t ∘
            paramFibreVars p (1 + n) (H.k i) (H.code i).m)) =
        (paramFibreCode (H.code i)).assignL L
            (Fin.append z (Fin.append ![d - dot L.carrier (z ∘ aIdx) x] x)) Fin.elim0 w t ∘
          paramFibreVars p (1 + n) (H.k i) (H.code i).m := by
    have hg : (paramFibreCode (twistCode aIdx (H.code i))).assignL L
          (Fin.append z (Fin.append ![d] x)) Fin.elim0 w t ∘
          paramFibreVars p (1 + n) (H.k i) (H.code i).m =
        Sum.elim (Sum.elim (fun j => (Sum.inl (z j) : L.K)) Fin.elim0)
          (Sum.elim (fun j => Sum.inl (Fin.append (Fin.append ![d] x) w j))
            (fun j => (Sum.inr (t j) : L.K))) := by
      funext u
      rcases u with (j | j) | (j | j)
      · simp [paramFibreVars, VFCode.assignL, PointedLocalField.assign, mixedAssign, Fin.append_left]
      · exact j.elim0
      · refine Fin.addCases (fun q => ?_) (fun q => ?_) j
        · simp [paramFibreVars, VFCode.assignL, PointedLocalField.assign, mixedAssign,
            Fin.append_left, Fin.append_right]
        · simp [paramFibreVars, VFCode.assignL, PointedLocalField.assign, mixedAssign, Fin.append_right]
      · rfl
    have hg2 : (paramFibreCode (H.code i)).assignL L
          (Fin.append z (Fin.append ![d - dot L.carrier (z ∘ aIdx) x] x)) Fin.elim0 w t ∘
          paramFibreVars p (1 + n) (H.k i) (H.code i).m =
        Sum.elim (Sum.elim (fun j => (Sum.inl (z j) : L.K)) Fin.elim0)
          (Sum.elim (fun j => Sum.inl (Fin.append (Fin.append ![d - ∑ j, z (aIdx j) * x j] x) w j))
            (fun j => (Sum.inr (t j) : L.K))) := by
      funext u
      rcases u with (j | j) | (j | j)
      · simp [paramFibreVars, VFCode.assignL, PointedLocalField.assign, mixedAssign, Fin.append_left]
      · exact j.elim0
      · refine Fin.addCases (fun q => ?_) (fun q => ?_) j
        · refine Fin.addCases (fun r => ?_) (fun r => ?_) q
          · rw [Fin.eq_zero r]
            simp [paramFibreVars, VFCode.assignL, PointedLocalField.assign, mixedAssign,
              Fin.append_left, Fin.append_right, dot]
          · simp [paramFibreVars, VFCode.assignL, PointedLocalField.assign, mixedAssign,
              Fin.append_left, Fin.append_right]
        · simp [paramFibreVars, VFCode.assignL, PointedLocalField.assign, mixedAssign, Fin.append_right]
      · rfl
    rw [hg, hg2]
    exact twistSubst_realize (K := L.carrier) (U := L.K) Sum.inl
      rfl
      (fun x₁ x₂ => ACVFQE.Models.ConcreteValued.vfAdd_eq (vL L.carrier) x₁ x₂)
      (fun x₁ x₂ => ACVFQE.Models.ConcreteValued.vfMul_eq (vL L.carrier) x₁ x₂)
      (fun x₁ => ACVFQE.Models.ConcreteValued.vfNeg_eq (vL L.carrier) x₁)
      L.pt aIdx z d x w (fun j => (Sum.inr (t j) : L.K))
  unfold VFCode.volL
  refine tsum_congr fun t => ?_
  have hfib : (paramFibreCode (twistCode aIdx (H.code i))).fibreL L
      (Fin.append z (Fin.append ![d] x)) Fin.elim0 t =
      (paramFibreCode (H.code i)).fibreL L
        (Fin.append z (Fin.append ![d - dot L.carrier (z ∘ aIdx) x] x)) Fin.elim0 t := by
    ext w
    change Holds L.pt (Formula.relabel (paramFibreVars p (1 + n) (H.k i) (H.code i).m)
        ((H.code i).dom.subst (twistSubst aIdx))) _ ↔
      Holds L.pt (Formula.relabel (paramFibreVars p (1 + n) (H.k i) (H.code i).m)
        (H.code i).dom) _
    rw [AffineAux.holds_relabel, AffineAux.holds_relabel]
    exact (UniformAux.holds_subst (H.code i).dom (twistSubst aIdx) _).trans
      (congrArg (Holds L.pt (H.code i).dom) (hreal w t)).to_iff
  rw [hfib]
  refine lintegral_congr fun w => congrArg (qpowQ L.carrier) ?_
  change ((UniformAux.formCodeSubst (twistSubst aIdx) (H.code i).form).relabel
      (paramFibreVars p (1 + n) (H.k i) (H.code i).m)).valueL L _ =
    ((H.code i).form.relabel (paramFibreVars p (1 + n) (H.k i) (H.code i).m)).valueL L _
  rw [formCode_relabel_valueL_E, formCode_relabel_valueL_E,
    UniformAux.formCodeSubst_valueL, hreal w t]

theorem _root_.SpecializingHK.PaperIII.Section3.KCCFamily.twist_loc {p n : ℕ}
    (H : KCCFamily p n) (aIdx : Fin n → Fin p) (L : PointedLocalField)
    (ψ : AddChar L.carrier ℂ) (hψ : ψ ∈ Psi L.carrier)
    (z : Fin p → L.carrier) (x : Fin n → L.carrier)
    (hinv : ∀ d e : L.carrier, e ∈ maxIdeal L.carrier → H.slice L z x (d + e) = H.slice L z x d) :
    (H.twist aIdx).loc L ψ z x =
      ψ (dot L.carrier (z ∘ aIdx) x) * H.loc L ψ z x := by
  change spPsi (fun d => (H.twist aIdx).slice L z x d) ψ = _
  have hfun : (fun d => (H.twist aIdx).slice L z x d) =
      fun d => H.slice L z x (d - dot L.carrier (z ∘ aIdx) x) :=
    funext fun d => H.twist_slice aIdx L z x d
  rw [hfun]
  exact UniformAux.spPsi_shift hinv hψ (dot L.carrier (z ∘ aIdx) x)

theorem _root_.SpecializingHK.PaperIII.Section3.KCCFamily.twist_representsAt
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M) {p n : ℕ}
    (H : KCCFamily p n) (aIdx : Fin n → Fin p) (z : Fin p → VF M) (T : Setting M)
    (haT : ∀ j, (z (aIdx j)).val ∈ (T.C.base : Set M)) (f : IFn T n)
    (hH : H.RepresentsAt hc ϖ z T f) :
    (H.twist aIdx).RepresentsAt hc ϖ z T (twistIFn T (z ∘ aIdx) haT f) := by
  obtain ⟨X, F, hF, hrep, hreal⟩ := hH
  let τ := UniformAux.twistTransport T (z ∘ aIdx) haT
  let Y : (i : Fin H.r) → VFObject (M := M) (T.C.base : Set M) ((1 + n) + H.k i) :=
    fun i => τ.push (H.k i) (X i)
  refine ⟨Y, twistIRep T (z ∘ aIdx) haT F, ?_, ?_, ?_⟩
  · rw [← hF, twistIFn_mk]
  · change FourierSection4.Bdd.twist T (z ∘ aIdx) haT F.1 = _
    rw [← UniformAux.twistTransport_fn_eq T (z ∘ aIdx) haT F.1, hrep]
    exact congrArg (Quotient.mk _) (UniformAux.auxSignedRep_push τ H.k H.ε X)
  · intro i C hC
    dsimp only [KCCFamily.twist]
    have hi := hreal i C hC
    have hlab : (Y i).labels = (X i).labels :=
      UniformAux.twistTransport_push_labels T (z ∘ aIdx) haT (X i)
    let FM := ambientField (K := M)
    have hsub_assign (y : Fin ((1 + n) + H.k i) → VF M) (t : Fin (H.code i).m → M) :
        let d : VF M := y (Fin.castAdd (H.k i) (Fin.castAdd n 0))
        let x : Fin n → VF M := fun j => y (Fin.castAdd (H.k i) (Fin.natAdd 1 j))
        let w : Fin (H.k i) → VF M := fun j => y (Fin.natAdd (1 + n) j)
        (fun u => (twistSubst (k := H.k i) (l := (H.code i).m) aIdx u).realize (M := Pointed M ϖ)
          (Sum.elim (vfAssign z) (Sum.elim (fun l => (y l).val) t))) =
        Sum.elim (vfAssign z) (Sum.elim
          (fun l => (Fin.append (Fin.append ![d - ∑ j, z (aIdx j) * x j] x) w l).val) t) := by
      intro d x w
      have hy : y = Fin.append (Fin.append ![d] x) w := by
        funext l
        refine Fin.addCases (fun q => ?_) (fun q => ?_) l
        · refine Fin.addCases (fun r => ?_) (fun r => ?_) q
          · rw [Fin.eq_zero r]; simp [d, Fin.append_left]
          · simp [x, Fin.append_left, Fin.append_right]
        · simp [w, Fin.append_right]
      conv_lhs => rw [hy]
      exact twistSubst_realize FM.pack FM.zero.symm
        (fun a b => (FM.add a b).symm) (fun a b => (FM.mul a b).symm)
        (fun a => (FM.neg a).symm) ϖ aIdx z d x w t
    have hpt_eq (y : Fin ((1 + n) + H.k i) → VF M) :
        let d : Fin 1 → VF M := fun l => y (Fin.castAdd (H.k i) (Fin.castAdd n l))
        let x : Fin n → VF M := fun j => y (Fin.castAdd (H.k i) (Fin.natAdd 1 j))
        let w : Fin (H.k i) → VF M := fun j => y (Fin.natAdd (1 + n) j)
        Fin.append (τ.pt (Fin.append d x)) w =
          Fin.append (Fin.append ![d 0 - ∑ j, z (aIdx j) * x j] x) w := by
      intro d x w
      congr 1
      rw [UniformAux.twistTransport_pt T (z ∘ aIdx) haT d x]
      congr 1
      funext l; rw [Fin.eq_zero l]; rfl
    refine ⟨hlab.trans hi.arity, ?_, ?_⟩
    · intro y t
      let d : Fin 1 → VF M := fun l => y (Fin.castAdd (H.k i) (Fin.castAdd n l))
      let x : Fin n → VF M := fun j => y (Fin.castAdd (H.k i) (Fin.natAdd 1 j))
      let w : Fin (H.k i) → VF M := fun j => y (Fin.natAdd (1 + n) j)
      have hy : Fin.append (Fin.append d x) w = y := by
        funext l
        refine Fin.addCases (fun q => ?_) (fun q => ?_) l
        · refine Fin.addCases (fun r => ?_) (fun r => ?_) q
          · simp [d, Fin.append_left]
          · simp [x, Fin.append_left, Fin.append_right]
        · simp [w, Fin.append_right]
      let t' : Fin (Y i).labels → RVInfinity M := fun j => t (Fin.cast (hlab.trans hi.arity) j)
      have hmem := τ.mem_push_iff (X i) (Fin.append d x) w t'
      rw [hy] at hmem
      change (y, t') ∈ (Y i).carrier.carrier ↔ _
      refine hmem.trans ?_
      change (Fin.append (τ.pt (Fin.append d x)) w,
          fun j => t' (Fin.cast hlab.symm j)) ∈ (X i).carrier.carrier ↔ _
      rw [hpt_eq y]
      have htcast : (fun j : Fin (X i).labels => t' (Fin.cast hlab.symm j)) =
          fun j => t (Fin.cast hi.arity j) := by
        funext j; simp [t']
      rw [htcast]
      refine (hi.dom _ t).trans ?_
      change Holds ϖ (H.code i).dom _ ↔ Holds ϖ ((H.code i).dom.subst (twistSubst aIdx)) _
      rw [UniformAux.holds_subst]
      exact (congrArg (Holds ϖ (H.code i).dom) (hsub_assign y (fun j => (t j).val))).symm.to_iff
    · rintro ⟨⟨y, t⟩, hw⟩
      let d : Fin 1 → VF M := fun l => y (Fin.castAdd (H.k i) (Fin.castAdd n l))
      let x : Fin n → VF M := fun j => y (Fin.castAdd (H.k i) (Fin.natAdd 1 j))
      let w : Fin (H.k i) → VF M := fun j => y (Fin.natAdd (1 + n) j)
      have hy : Fin.append (Fin.append d x) w = y := by
        funext l
        refine Fin.addCases (fun q => ?_) (fun q => ?_) l
        · refine Fin.addCases (fun r => ?_) (fun r => ?_) q
          · simp [d, Fin.append_left]
          · simp [x, Fin.append_left, Fin.append_right]
        · simp [w, Fin.append_right]
      have hw' : (Fin.append (Fin.append d x) w, t) ∈ (Y i).carrier.carrier := hy.symm ▸ hw
      have hmemX : (Fin.append (τ.pt (Fin.append d x)) w,
          t ∘ Fin.cast hlab.symm) ∈ (X i).carrier.carrier :=
        (τ.mem_push_iff (X i) (Fin.append d x) w t).mp hw'
      have hft := τ.form_push (X i) (Fin.append d x) w t hw' hmemX
      have hmemX2 : (Fin.append (Fin.append ![d 0 - ∑ j, z (aIdx j) * x j] x) w,
          t ∘ Fin.cast hlab.symm) ∈ (X i).carrier.carrier :=
        hpt_eq y ▸ hmemX
      obtain ⟨γ, hγ, hprod⟩ := hi.form ⟨_, hmemX2⟩
      refine ⟨γ, fun j => ?_, ?_⟩
      · obtain ⟨u, hu, hpow⟩ := hγ j
        refine ⟨u, fun t' ht' => ?_, hpow⟩
        refine Iff.trans ?_ (hu t' ht')
        change Holds ϖ (((H.code i).form.pres j).graph.subst _) _ ↔ _
        rw [UniformAux.holds_subst]
        apply iff_of_eq
        congr 1
        funext v
        rcases v with v | v
        · have hsub := congrFun (hsub_assign y (fun l =>
            (t (Fin.cast (hlab.trans hi.arity).symm l)).val)) v
          change (Term.relabel Sum.inl (twistSubst aIdx v)).realize (M := Pointed M ϖ) _ = _
          rw [Term.realize_relabel]
          have heq_t : (fun l => (t (Fin.cast hlab.symm (Fin.cast hi.arity.symm l))).val) =
              fun l => (t (Fin.cast (hlab.trans hi.arity).symm l)).val := by
            funext l
            exact congrArg (fun idx => (t idx).val) (Fin.ext rfl)
          exact hsub.trans (congrFun (congrArg (fun f => Sum.elim (vfAssign z)
            (Sum.elim (fun l => (Fin.append (Fin.append ![d 0 - ∑ j, z (aIdx j) * x j] x) w l).val) f))
            heq_t.symm) v)
        · rfl
      · change gammaMapValue (Y i).form ⟨(y, t), hw⟩ = _
        have heq1 : gammaMapValue (Y i).form ⟨(y, t), hw⟩ =
            gammaMapValue (Y i).form ⟨(Fin.append (Fin.append d x) w, t), hw'⟩ :=
          congrArg (gammaMapValue (Y i).form) (Subtype.ext (Prod.ext hy.symm rfl))
        rw [heq1, hft]
        have heq2 : gammaMapValue (X i).form ⟨(Fin.append (τ.pt (Fin.append d x)) w, _), hmemX⟩ =
            gammaMapValue (X i).form ⟨_, hmemX2⟩ :=
          congrArg (gammaMapValue (X i).form) (Subtype.ext (Prod.ext (hpt_eq y) rfl))
        exact heq2.trans hprod

/-! #### 6. Membership in `ifnAKCC` for restricted and twisted functions -/

private def repTermE {T : Setting M} {n : ℕ}
    (R : Bounded.Rep (M := M) (T.C.base : Set M) (1 + n))
    (j : Fin (R.pos.length + R.neg.length)) : Bounded.HomRep (M := M) (T.C.base : Set M) (1 + n) :=
  if h : j.val < R.pos.length then R.pos[j.val] else R.neg[j.val - R.pos.length]

private def repSignE {T : Setting M} {n : ℕ}
    (R : Bounded.Rep (M := M) (T.C.base : Set M) (1 + n))
    (j : Fin (R.pos.length + R.neg.length)) : ℤ :=
  if j.val < R.pos.length then 1 else -1

private theorem repSignE_spec {T : Setting M} {n : ℕ}
    (R : Bounded.Rep (M := M) (T.C.base : Set M) (1 + n))
    (j : Fin (R.pos.length + R.neg.length)) :
    repSignE R j = 1 ∨ repSignE R j = -1 := by
  unfold repSignE
  split_ifs <;> simp

private theorem rep_eq_auxSignedRep {T : Setting M} {n : ℕ}
    (R : Bounded.Rep (M := M) (T.C.base : Set M) (1 + n)) :
    (Quotient.mk _ R : T.Fun (1 + n)) =
      Quotient.mk _ (UniformAux.auxSignedRep (fun j => (repTermE R j).1) (repSignE R)
        (fun j => (repTermE R j).2)) := by
  refine Setting.Fun.ext fun y => ?_
  let fHom : Bounded.HomRep (M := M) (T.C.base : Set M) (1 + n) →
      Bounded.KRCD T.hc (ModelValueGroup M) (Bounded.adjoinPt (T.C.base : Set M) y) :=
    fun W => Bounded.valueAt T.hc (ModelValueGroup M) W.2 y
  change (R.pos.map fHom).sum - (R.neg.map fHom).sum =
    ((UniformAux.auxSignedRep (fun j => (repTermE R j).1) (repSignE R)
      (fun j => (repTermE R j).2)).pos.map fHom).sum -
    ((UniformAux.auxSignedRep (fun j => (repTermE R j).1) (repSignE R)
      (fun j => (repTermE R j).2)).neg.map fHom).sum
  rw [UniformAux.auxSignedRep_sum (fun j => (repTermE R j).1) (repSignE R)
    (fun j => (repTermE R j).2) (repSignE_spec R) fHom, Fin.sum_univ_add]
  have hL : (∑ j : Fin R.pos.length,
      (repSignE R (Fin.castAdd R.neg.length j) :
          Bounded.KRCD T.hc (ModelValueGroup M) (Bounded.adjoinPt (T.C.base : Set M) y)) *
        fHom (repTermE R (Fin.castAdd R.neg.length j))) =
      (R.pos.map fHom).sum := by
    have hterm (j : Fin R.pos.length) :
        (repSignE R (Fin.castAdd R.neg.length j) :
            Bounded.KRCD T.hc (ModelValueGroup M) (Bounded.adjoinPt (T.C.base : Set M) y)) *
          fHom (repTermE R (Fin.castAdd R.neg.length j)) = fHom R.pos[j.val] := by
      have hj : (Fin.castAdd R.neg.length j).val < R.pos.length := j.isLt
      dsimp only [repSignE, repTermE]
      rw [ite_eq_left hj, dite_eq_left hj, Int.cast_one, one_mul]
      rfl
    simp_rw [hterm]
    rw [← List.sum_ofFn]
    exact congrArg List.sum (List.ofFn_getElem_eq_map R.pos fHom)
  have hR' : (∑ j : Fin R.neg.length,
      (repSignE R (Fin.natAdd R.pos.length j) :
          Bounded.KRCD T.hc (ModelValueGroup M) (Bounded.adjoinPt (T.C.base : Set M) y)) *
        fHom (repTermE R (Fin.natAdd R.pos.length j))) =
      -(R.neg.map fHom).sum := by
    have hterm (j : Fin R.neg.length) :
        (repSignE R (Fin.natAdd R.pos.length j) :
            Bounded.KRCD T.hc (ModelValueGroup M) (Bounded.adjoinPt (T.C.base : Set M) y)) *
          fHom (repTermE R (Fin.natAdd R.pos.length j)) = -fHom R.neg[j.val] := by
      have hj : ¬ (Fin.natAdd R.pos.length j).val < R.pos.length := by simp
      dsimp only [repSignE, repTermE]
      rw [ite_eq_right hj, dite_eq_right hj, Int.cast_neg, Int.cast_one, neg_one_mul]
      simp only [Fin.val_natAdd, Nat.add_sub_cancel_left]
    simp_rw [hterm, Finset.sum_neg_distrib]
    rw [← List.sum_ofFn]
    exact congrArg (fun z => -List.sum z) (List.ofFn_getElem_eq_map R.neg fHom)
  change (R.pos.map fHom).sum - (R.neg.map fHom).sum =
    (∑ j : Fin R.pos.length,
      (repSignE R (Fin.castAdd R.neg.length j) :
          Bounded.KRCD T.hc (ModelValueGroup M) (Bounded.adjoinPt (T.C.base : Set M) y)) *
        fHom (repTermE R (Fin.castAdd R.neg.length j))) +
    (∑ j : Fin R.neg.length,
      (repSignE R (Fin.natAdd R.pos.length j) :
          Bounded.KRCD T.hc (ModelValueGroup M) (Bounded.adjoinPt (T.C.base : Set M) y)) *
        fHom (repTermE R (Fin.natAdd R.pos.length j)))
  rw [hL, hR', ← sub_eq_add_neg]

theorem mulIFn_indBall_mem_ifnAKCC {T : Setting M} {n : ℕ}
    (a : Fin n → VF M) (c : VF M) (hc0 : c ≠ 0)
    (haT : ∀ i, (a i).val ∈ (T.C.base : Set M)) (hcT : c.val ∈ (T.C.base : Set M))
    (f : IFn T n) :
    mulIFn T n (indBall T a c hc0 haT hcT) f ∈
      ifnAKCC T n {x : Fin n → VF M | ∀ i, Valued.v (x i - a i) < Valued.v c} := by
  obtain ⟨F, rfl⟩ := Submodule.Quotient.mk_surjective (irepO T n) f
  let R := Quotient.out F.1
  have hR : Quotient.mk _ R = F.1 := Quotient.out_eq _
  have hFrep : F.1 = Quotient.mk _ (UniformAux.auxSignedRep (fun j => (repTermE R j).1)
      (repSignE R) (fun j => (repTermE R j).2)) :=
    hR.symm.trans (rep_eq_auxSignedRep R)
  obtain ⟨Grep, hG1, hG2⟩ := UniformAux.irep_restrictBall (subset_refl (T.C.base : Set M)) F
    (fun j => (repTermE R j).1) (repSignE R) (fun j => (repTermE R j).2) (repSignE_spec R)
    hFrep a c hc0 haT hcT
  rw [ifnBc_refl] at hG2
  refine mem_ifnA.mpr ⟨Grep, fun d x hx => ?_, hG2⟩
  have hx' : ¬ ∀ i, Valued.v (x i - a i) < Valued.v c := hx
  rw [hG1]
  change ((UniformAux.auxSignedRep _ _ _).pos.map _).sum -
    ((UniformAux.auxSignedRep _ _ _).neg.map _).sum = 0
  rw [UniformAux.auxSignedRep_sum _ _ _ (repSignE_spec R)]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [UniformAux.restrictBallObj_valueAt T a c hc0 haT hcT _ d x,
    ite_eq_right_iff.mpr (fun hp => absurd hp hx'), mul_zero]

theorem smul_twist_mulIFn_cBox_mem_ifnAKCC {T : Setting M} {n : ℕ}
    (q : KR T) (a : Fin n → VF M) (E : VF M) (hE : E ≠ 0)
    (haT : ∀ i, (a i).val ∈ (T.C.base : Set M)) (hET : E.val ∈ (T.C.base : Set M))
    (f : IFn T n) :
    toKCC T q • twistIFn T a haT (mulIFn T n (cBox T E hE hET) f) ∈
      ifnAKCC T n {x : Fin n → VF M | InBox E x} := by
  obtain ⟨F, rfl⟩ := Submodule.Quotient.mk_surjective (irepO T n) f
  let R := Quotient.out F.1
  have hR : Quotient.mk _ R = F.1 := Quotient.out_eq _
  have hFrep : F.1 = Quotient.mk _ (UniformAux.auxSignedRep (fun j => (repTermE R j).1)
      (repSignE R) (fun j => (repTermE R j).2)) :=
    hR.symm.trans (rep_eq_auxSignedRep R)
  obtain ⟨Gbox, hGbox1, hGbox2⟩ := UniformAux.irep_restrictBox (subset_refl (T.C.base : Set M)) F
    (fun j => (repTermE R j).1) (repSignE R) (fun j => (repTermE R j).2) (repSignE_spec R)
    hFrep E hE hET
  rw [ifnBc_refl] at hGbox2
  have hGbox_van (d : Fin 1 → VF M) (x : Fin n → VF M) (hx : ¬ InBox E x) :
      Setting.Fun.value T Gbox.1 (Fin.append d x) = 0 := by
    rw [hGbox1]
    change ((UniformAux.auxSignedRep _ _ _).pos.map _).sum -
      ((UniformAux.auxSignedRep _ _ _).neg.map _).sum = 0
    rw [UniformAux.auxSignedRep_sum _ _ _ (repSignE_spec R)]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [UniformAux.restrictBoxObj_valueAt T E hE hET _ d x,
      ite_eq_right_iff.mpr (fun hp => absurd hp hx), mul_zero]
  let Gtw : IRep T n := twistIRep T a haT Gbox
  have hGtw_van (d : Fin 1 → VF M) (x : Fin n → VF M) (hx : ¬ InBox E x) :
      Setting.Fun.value T Gtw.1 (Fin.append d x) = 0 := by
    have hagr := twist_value a haT Gbox.1 d x
    rw [hGbox_van _ x hx] at hagr
    exact Agr.eq (hagr.trans Agr.zero (fun c hc =>
      (twist_params a haT d x c hc).mono Set.subset_union_left))
  have hinv : FirstInv T mmSet (q • Gtw.1) := by
    intro d d' x hdd'
    rw [smul_value, smul_value]
    exact Agr.mul ((Agr.bc (Bounded.subset_adjoinPt _ _) q).trans
      (Agr.bc (Bounded.subset_adjoinPt _ _) q).symm
      (fun c hc => Bounded.definable₁_of_mem (Or.inl (Bounded.subset_adjoinPt _ _ hc))))
      (Gtw.2 d d' x hdd')
  refine mem_ifnA.mpr ⟨⟨q • Gtw.1, hinv⟩, fun d x hx => ?_, ?_⟩
  · rw [smul_value, hGtw_van d x hx, mul_zero]
  · rw [kccSmul_mk_eq q Gtw]
    have hGtw_mk : (Submodule.Quotient.mk Gtw : IFn T n) =
        twistIFn T a haT (mulIFn T n (cBox T E hE hET) (Submodule.Quotient.mk F)) := by
      change Submodule.Quotient.mk (twistIRep T a haT Gbox) = _
      rw [← twistIFn_mk, hGbox2]
    rw [hGtw_mk]

end FamilyCombinators

end SpecializingHK.PaperIII.Section6
