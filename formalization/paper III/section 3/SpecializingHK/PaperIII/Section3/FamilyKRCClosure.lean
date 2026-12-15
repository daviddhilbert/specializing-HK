import SpecializingHK.PaperIII.Section3.FamilyKRCLaws

/-!
# Paper III, Corollary 3.4 for definable families: the outputs are definable families

The operations of Corollary 3.4 take definable families to definable families, so the family laws of `FamilyKRC` and
`FamilyKRCLaws` apply with no hypothesis on the outputs:

* `KRCFamily.exists_prPerm`: `pr_E(f_c)` (Fourier-ACVF's `Fun.prPerm`);
* `KRCFamily.exists_integral`: `∫ f_c ∈ KRC`, as a family of functions on `VF⁰` with that integral;
* `KRCFamily.exists_affine`: `f_c ∘ φ_c⁻¹` for affine maps with coefficients given by quantifier-free graphs;
* `KRCFamily.exists_jac`: `[v(det M(c))]_0 ∈ KRC`, as a family of functions on `VF⁰` with that integral.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language MeasureTheory
open scoped Matrix
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section2 (VF)
open DiamondIntegral.Section6 DiamondIntegral.Section7
open FourierSection2

namespace SpecializingHK.PaperIII.Section3

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5

open private KRCFamily.permute KRCFamily.castDim KRCFamily.RepresentsAt.pint
  KRCFamily.RepresentsAt.permute KRCFamily.RepresentsAt.castDim vfDetTerm realize_vfDetTerm
  from SpecializingHK.PaperIII.Section3.FamilyKRCLaws

open private AffineAux.Coeff AffineAux.coefficients AffineAux.vfSorts AffineAux.holds_vfSorts
  AffineAux.affineGraph AffineAux.holds_affineGraph
  from SpecializingHK.PaperIII.Section3.FnAuxAffine

section Aux

private abbrev ParamCodeVars (p n k m : ℕ) := (Fin p ⊕ Fin 0) ⊕ (Fin (n + k) ⊕ Fin m)

private abbrev ParamRestVars (k m : ℕ) := Fin 0 ⊕ (Fin k ⊕ Fin m)

private def paramSplitVars (p n k m : ℕ) :
    ParamCodeVars p n k m ≃ (Fin p ⊕ Fin n) ⊕ ParamRestVars k m where
  toFun := Sum.elim
    (Sum.elim (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inl))
    (Sum.elim
      (Fin.addCases (Sum.inl ∘ Sum.inr) (Sum.inr ∘ Sum.inr ∘ Sum.inl))
      (Sum.inr ∘ Sum.inr ∘ Sum.inr))
  invFun := Sum.elim
    (Sum.elim (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inl ∘ Fin.castAdd k))
    (Sum.elim (Sum.inl ∘ Sum.inr)
      (Sum.elim (Sum.inr ∘ Sum.inl ∘ Fin.natAdd n) (Sum.inr ∘ Sum.inr)))
  left_inv := by
    rintro ((j | j) | (j | j))
    · rfl
    · exact j.elim0
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
        simp only [Sum.elim_inr, Sum.elim_inl, Function.comp_apply,
          Fin.addCases_left, Fin.addCases_right]
    · rfl
  right_inv := by
    rintro ((j | j) | (j | (j | j))) <;>
      simp only [Sum.elim_inr, Sum.elim_inl, Function.comp_apply,
        Fin.addCases_left, Fin.addCases_right]

private def paramSplitGraphVars (p n k m : ℕ) :
    ParamCodeVars p n k m ⊕ Fin 1 ≃ (Fin p ⊕ Fin n) ⊕ (ParamRestVars k m ⊕ Fin 1) :=
  ((paramSplitVars p n k m).sumCongr (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _)

private lemma paramSplitVars_assign {M : Type} [LRV.Structure M] {p n k m : ℕ}
    (c : Fin p → VF M) (a : Fin n → VF M) (z : Fin k → VF M) (t : Fin m → M) :
    Sum.elim (Sum.elim (Subtype.val ∘ c) (Subtype.val ∘ a))
        (Sum.elim Fin.elim0 (Sum.elim (Subtype.val ∘ z) t)) ∘ paramSplitVars p n k m =
      Sum.elim (vfAssign c) (Sum.elim (Subtype.val ∘ Fin.append a z) t) := by
  funext j
  rcases j with (j | j) | (j | j)
  · rfl
  · exact j.elim0
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
      simp [paramSplitVars, Fin.append_left, Fin.append_right]
  · rfl

private lemma paramSplitGraphVars_assign {M : Type} [LRV.Structure M] {p n k m : ℕ}
    (c : Fin p → VF M) (a : Fin n → VF M) (z : Fin k → VF M) (t : Fin m → M) (r : Fin 1 → M) :
    Sum.elim (Sum.elim (Subtype.val ∘ c) (Subtype.val ∘ a))
        (Sum.elim (Sum.elim Fin.elim0 (Sum.elim (Subtype.val ∘ z) t)) r) ∘
        paramSplitGraphVars p n k m =
      Sum.elim (Sum.elim (vfAssign c) (Sum.elim (Subtype.val ∘ Fin.append a z) t)) r := by
  let b := Sum.elim (Fin.elim0 : Fin 0 → M) (Sum.elim (Subtype.val ∘ z) t)
  have h (j : ParamCodeVars p n k m) :
      (Sum.elim (Sum.elim (Subtype.val ∘ c) (Subtype.val ∘ a)) (Sum.elim b r) ∘
          paramSplitGraphVars p n k m) (Sum.inl j) =
        (Sum.elim (Sum.elim (Subtype.val ∘ c) (Subtype.val ∘ a)) b ∘ paramSplitVars p n k m) j := by
    change Sum.elim (Sum.elim (Subtype.val ∘ c) (Subtype.val ∘ a)) (Sum.elim b r)
      (Equiv.sumAssoc _ _ _ (Sum.inl (paramSplitVars p n k m j))) = _
    rw [Function.comp_apply]
    cases paramSplitVars p n k m j <;> rfl
  funext j
  rcases j with j | j
  · exact (h j).trans (congrFun (paramSplitVars_assign c a z t) j)
  · rfl

private theorem paramAffinePreimage {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M)
    {p n : ℕ} (γ : LRVpt.Formula (Fin p ⊕ Fin 0))
    (Mat : (c : Fin p → VF M) → Matrix (Fin n) (Fin n) (VF M))
    (w : (c : Fin p → VF M) → Fin n → VF M) (hdet : ∀ c, (Mat c).det ≠ 0)
    (μ : Fin n → Fin n → LRVpt.Formula (Fin (p + 1) ⊕ Fin 0))
    (ν : Fin n → LRVpt.Formula (Fin (p + 1) ⊕ Fin 0))
    (hμ : ∀ c, Holds ϖ γ (vfAssign c) → ∀ i j (z : VF M),
      Holds ϖ (μ i j) (vfAssign (Fin.snoc c z)) ↔ z = Mat c i j)
    (hν : ∀ c, Holds ϖ γ (vfAssign c) → ∀ j (z : VF M),
      Holds ϖ (ν j) (vfAssign (Fin.snoc c z)) ↔ z = w c j)
    {β : Type} (φ : LRVpt.Formula ((Fin p ⊕ Fin n) ⊕ β)) :
    ∃ ψ : LRVpt.Formula ((Fin p ⊕ Fin n) ⊕ β), ψ.IsQF ∧
      ∀ c, Holds ϖ γ (vfAssign c) → ∀ (x : Fin n → VF M) (b : β → M),
        Holds ϖ ψ (Sum.elim (Sum.elim (Subtype.val ∘ c) (Subtype.val ∘ (Mat c *ᵥ x + w c))) b) ↔
          Holds ϖ φ (Sum.elim (Sum.elim (Subtype.val ∘ c) (Subtype.val ∘ x)) b) := by
  let I := ((Fin p ⊕ Fin n) ⊕ β) ⊕ (AffineAux.Coeff n ⊕ Fin n)
  let varC : Fin p → I := Sum.inl ∘ Sum.inl ∘ Sum.inl
  let varY : Fin n → I := Sum.inl ∘ Sum.inl ∘ Sum.inr
  let varB : β → I := Sum.inl ∘ Sum.inr
  let varCoeff : AffineAux.Coeff n → I := Sum.inr ∘ Sum.inl
  let varA (i j : Fin n) : I := varCoeff (Sum.inl (i, j))
  let varW (j : Fin n) : I := varCoeff (Sum.inr j)
  let varX : Fin n → I := Sum.inr ∘ Sum.inr
  let old : (Fin p ⊕ Fin n) ⊕ β → I := Sum.elim (Sum.elim varC varX) varB
  let guards : LRVpt.Formula I :=
    AffineAux.vfSorts varCoeff ⊓ AffineAux.vfSorts varX ⊓
      (Formula.iInf fun ij : Fin n × Fin n =>
        (μ ij.1 ij.2).relabel (Sum.elim (Fin.snoc varC (varA ij.1 ij.2)) Fin.elim0)) ⊓
      (Formula.iInf fun j : Fin n =>
        (ν j).relabel (Sum.elim (Fin.snoc varC (varW j)) Fin.elim0)) ⊓
      AffineAux.affineGraph varCoeff varX varY
  have guards_sem (s : I → M) :
      Holds ϖ guards s ↔
        (∀ u, iVF (s (varCoeff u))) ∧ (∀ i, iVF (s (varX i))) ∧
        (∀ i j, Holds ϖ (μ i j) (s ∘ Sum.elim (Fin.snoc varC (varA i j)) Fin.elim0)) ∧
        (∀ j, Holds ϖ (ν j) (s ∘ Sum.elim (Fin.snoc varC (varW j)) Fin.elim0)) ∧
        Holds ϖ (AffineAux.affineGraph varCoeff varX varY) s := by
    change guards.Realize (M := Pointed M ϖ) s ↔ _
    unfold guards
    simp only [Formula.realize_inf, Formula.realize_iInf, Formula.realize_relabel, Prod.forall]
    change (((Holds ϖ (AffineAux.vfSorts varCoeff) s ∧ Holds ϖ (AffineAux.vfSorts varX) s) ∧
        (∀ i j, Holds ϖ (μ i j) (s ∘ Sum.elim (Fin.snoc varC (varA i j)) Fin.elim0))) ∧
        (∀ j, Holds ϖ (ν j) (s ∘ Sum.elim (Fin.snoc varC (varW j)) Fin.elim0))) ∧
        Holds ϖ (AffineAux.affineGraph varCoeff varX varY) s ↔ _
    rw [AffineAux.holds_vfSorts, AffineAux.holds_vfSorts]
    tauto
  let χ : LRVpt.Formula ((Fin p ⊕ Fin n) ⊕ β) :=
    Formula.iExs (AffineAux.Coeff n ⊕ Fin n) (guards ⊓ φ.relabel old)
  obtain ⟨ψ, hψq, hψeq⟩ := AffineAux.pointed_qe hc ϖ χ
  refine ⟨ψ, hψq, fun c hcγ x b => ?_⟩
  let y : Fin n → VF M := Mat c *ᵥ x + w c
  let v : (Fin p ⊕ Fin n) ⊕ β → M := Sum.elim (Sum.elim (Subtype.val ∘ c) (Subtype.val ∘ y)) b
  have hsnoc (t : AffineAux.Coeff n ⊕ Fin n → M) (idx : I) (z : VF M)
      (hz : Sum.elim v t idx = z.val) :
      Sum.elim v t ∘ Sum.elim (Fin.snoc varC idx) Fin.elim0 = vfAssign (Fin.snoc c z) := by
    funext u
    rcases u with k | k
    · refine Fin.lastCases ?_ (fun l => ?_) k
      · simp [hz, vfAssign]
      · simp [varC, v, vfAssign]
    · exact k.elim0
  rw [hψeq v]
  change χ.Realize (M := Pointed M ϖ) v ↔ _
  rw [Formula.realize_iExs]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨hg, hφ⟩ := Formula.realize_inf.mp ht
    rw [Formula.realize_relabel] at hφ
    obtain ⟨hCoeff, hX, hμs, hνs, hG⟩ := (guards_sem (Sum.elim v t)).mp hg
    let A' : Matrix (Fin n) (Fin n) (VF M) := Matrix.of fun i j => ⟨Sum.elim v t (varA i j), hCoeff (Sum.inl (i, j))⟩
    let w' : Fin n → VF M := fun j => ⟨Sum.elim v t (varW j), hCoeff (Sum.inr j)⟩
    let x' : Fin n → VF M := fun i => ⟨Sum.elim v t (varX i), hX i⟩
    have hAeq : A' = Mat c := by
      ext i j
      exact (hμ c hcγ i j (A' i j)).mp (by
        rw [← hsnoc t (varA i j) (A' i j) rfl]
        exact hμs i j)
    have hweq : w' = w c := by
      funext j
      exact (hν c hcγ j (w' j)).mp (by
        rw [← hsnoc t (varW j) (w' j) rfl]
        exact hνs j)
    have hCoeffEq : Sum.elim v t ∘ varCoeff =
        (ambientField (K := M)).pack ∘ AffineAux.coefficients (Mat c) (w c) := by
      funext u
      rcases u with ⟨i, j⟩ | j
      · exact congrArg Subtype.val (congrFun (congrFun hAeq i) j)
      · exact congrArg Subtype.val (congrFun hweq j)
    have hyeq : y = Mat c *ᵥ x' + w c :=
      (AffineAux.holds_affineGraph (ambientField (K := M)) (Sum.elim v t) varCoeff varX varY
        (Mat c) (w c) x' y hCoeffEq rfl rfl).mp hG
    have hinj : Function.Injective (Mat c).mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det (Mat c)).mpr (isUnit_iff_ne_zero.mpr (hdet c)))
    have hxeq : x' = x := hinj (add_right_cancel hyeq.symm)
    have hold : Sum.elim v t ∘ old = Sum.elim (Sum.elim (Subtype.val ∘ c) (Subtype.val ∘ x)) b := by
      funext u
      rcases u with (i | i) | i
      · rfl
      · exact congrArg Subtype.val (congrFun hxeq i)
      · rfl
    rwa [hold] at hφ
  · intro hφ
    let t : AffineAux.Coeff n ⊕ Fin n → M :=
      Sum.elim (Subtype.val ∘ AffineAux.coefficients (Mat c) (w c)) (Subtype.val ∘ x)
    refine ⟨t, Formula.realize_inf.mpr ⟨(guards_sem (Sum.elim v t)).mpr ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩⟩
    · intro u; exact (AffineAux.coefficients (Mat c) (w c) u).property
    · intro i; exact (x i).property
    · intro i j
      rw [hsnoc t (varA i j) (Mat c i j) rfl]
      exact (hμ c hcγ i j (Mat c i j)).mpr rfl
    · intro j
      rw [hsnoc t (varW j) (w c j) rfl]
      exact (hν c hcγ j (w c j)).mpr rfl
    · exact (AffineAux.holds_affineGraph (ambientField (K := M)) (Sum.elim v t) varCoeff varX varY
        (Mat c) (w c) x y rfl rfl rfl).mpr rfl
    · rw [Formula.realize_relabel]
      have hold : Sum.elim v t ∘ old = Sum.elim (Sum.elim (Subtype.val ∘ c) (Subtype.val ∘ x)) b := by
        funext u
        rcases u with (i | i) | i <;> rfl
      rwa [hold]

private theorem paramAffinePreimageRelabel {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M)
    {p n : ℕ} (γ : LRVpt.Formula (Fin p ⊕ Fin 0))
    (Mat : (c : Fin p → VF M) → Matrix (Fin n) (Fin n) (VF M))
    (w : (c : Fin p → VF M) → Fin n → VF M) (hdet : ∀ c, (Mat c).det ≠ 0)
    (μ : Fin n → Fin n → LRVpt.Formula (Fin (p + 1) ⊕ Fin 0))
    (ν : Fin n → LRVpt.Formula (Fin (p + 1) ⊕ Fin 0))
    (hμ : ∀ c, Holds ϖ γ (vfAssign c) → ∀ i j (z : VF M),
      Holds ϖ (μ i j) (vfAssign (Fin.snoc c z)) ↔ z = Mat c i j)
    (hν : ∀ c, Holds ϖ γ (vfAssign c) → ∀ j (z : VF M),
      Holds ϖ (ν j) (vfAssign (Fin.snoc c z)) ↔ z = w c j)
    {α β : Type} (e : α ≃ (Fin p ⊕ Fin n) ⊕ β) (φ : LRVpt.Formula α) :
    ∃ ψ : LRVpt.Formula α, ψ.IsQF ∧
      ∀ c, Holds ϖ γ (vfAssign c) → ∀ (x : Fin n → VF M) (b : β → M),
        Holds ϖ ψ (Sum.elim (Sum.elim (Subtype.val ∘ c) (Subtype.val ∘ (Mat c *ᵥ x + w c))) b ∘ e) ↔
          Holds ϖ φ (Sum.elim (Sum.elim (Subtype.val ∘ c) (Subtype.val ∘ x)) b ∘ e) := by
  obtain ⟨ψ₀, hψ₀q, hψ₀eq⟩ := paramAffinePreimage hc ϖ γ Mat w hdet μ ν hμ hν (φ.relabel e)
  refine ⟨ψ₀.relabel e.symm, isQF_relabel hψ₀q e.symm, fun c hcγ x b => ?_⟩
  have hcomp (s : (Fin p ⊕ Fin n) ⊕ β → M) : (s ∘ e) ∘ e.symm = s := by
    funext u; exact congrArg s (e.apply_symm_apply u)
  rw [AffineAux.holds_relabel, hcomp]
  exact (hψ₀eq c hcγ x b).trans (AffineAux.holds_relabel φ e _)

private theorem paramAffineCode {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M)
    {p n k : ℕ} (γ : LRVpt.Formula (Fin p ⊕ Fin 0))
    (Mat : (c : Fin p → VF M) → Matrix (Fin n) (Fin n) (VF M))
    (w : (c : Fin p → VF M) → Fin n → VF M) (hdet : ∀ c, (Mat c).det ≠ 0)
    (μ : Fin n → Fin n → LRVpt.Formula (Fin (p + 1) ⊕ Fin 0))
    (ν : Fin n → LRVpt.Formula (Fin (p + 1) ⊕ Fin 0))
    (hμ : ∀ c, Holds ϖ γ (vfAssign c) → ∀ i j (z : VF M),
      Holds ϖ (μ i j) (vfAssign (Fin.snoc c z)) ↔ z = Mat c i j)
    (hν : ∀ c, Holds ϖ γ (vfAssign c) → ∀ j (z : VF M),
      Holds ϖ (ν j) (vfAssign (Fin.snoc c z)) ↔ z = w c j)
    (code : VFCode p 0 (n + k)) :
    ∃ code' : VFCode p 0 (n + k), code'.IsQF ∧
      ∀ c, Holds ϖ γ (vfAssign c) →
        ∀ {T : Set M} (τ : Bounded.Transport (M := M) T n),
          (∀ y, Mat c *ᵥ τ.pt y + w c = y) →
          ∀ (X : DiamondCategory.VFObject T (n + k))
            (C : DiamondIntegral.Section3.GammaGroundContext M) (hC : T ⊆ (C.real : Set M)),
            code.RealizesIn hc C.base ϖ (vfAssign c)
              (Corollary727.forgetMVF C hc (Bounded.extObj hC X)) →
            code'.RealizesIn hc C.base ϖ (vfAssign c)
              (Corollary727.forgetMVF C hc (Bounded.extObj hC (τ.push k X))) := by
  obtain ⟨dom', hdom'q, hdom'eq⟩ :=
    paramAffinePreimageRelabel hc ϖ γ Mat w hdet μ ν hμ hν (paramSplitVars p n k code.m) code.dom
  have hgraph (j : Fin code.form.r) :=
    paramAffinePreimageRelabel hc ϖ γ Mat w hdet μ ν hμ hν
      (paramSplitGraphVars p n k code.m) (code.form.pres j).graph
  choose graph' hgraph'q hgraph'eq using hgraph
  let code' : VFCode p 0 (n + k) :=
    ⟨code.m, dom', ⟨code.form.r, fun j => ⟨(code.form.pres j).n, (code.form.pres j).pos, graph' j⟩⟩⟩
  refine ⟨code', ⟨hdom'q, hgraph'q⟩, fun c hcγ T τ hτ X C hC hcX => ?_⟩
  let Y := τ.push k X
  let E (y : Fin n → VF M) := τ.fibre k X y
  have e : Y.labels = X.labels :=
    show (Bounded.extObj _ (Bounded.fibreObject (τ.push k X) (fun _ => 0))).labels =
        (Bounded.extObj _ (Bounded.fibreObject X (τ.pt (fun _ => 0)))).labels from
      congrArg DiamondCategory.VFObject.labels (E (fun _ => 0))
  have arity : Y.labels = code.m := e.trans hcX.arity
  have hmem (y : Fin n → VF M) (z : Fin k → VF M)
      (t : Fin code.m → DiamondIntegral.Section2.RVInfinity M) :
      (Fin.append y z, fun j => t (Fin.cast arity j)) ∈ Y.carrier.carrier ↔
        (Fin.append (τ.pt y) z, fun j => t (Fin.cast hcX.arity j)) ∈ X.carrier.carrier := by
    have h := Bounded.obj_eq_carrier (E y) (z, fun j => t (Fin.cast arity j))
    change (Fin.append y z, fun j => t (Fin.cast arity j)) ∈ Y.carrier.carrier ↔
      (Fin.append (τ.pt y) z, (fun j => t (Fin.cast arity j)) ∘
        Fin.cast (congrArg DiamondCategory.VFObject.labels (E y)).symm) ∈ X.carrier.carrier at h
    have ht : (fun j => t (Fin.cast arity j)) ∘
        Fin.cast (congrArg DiamondCategory.VFObject.labels (E y)).symm =
          (fun j => t (Fin.cast hcX.arity j)) := by
      funext j; rfl
    rwa [ht] at h
  have hform (y : Fin n → VF M) (z : Fin k → VF M)
      (t : Fin code.m → DiamondIntegral.Section2.RVInfinity M)
      (hY : (Fin.append y z, fun j => t (Fin.cast arity j)) ∈ Y.carrier.carrier)
      (hX : (Fin.append (τ.pt y) z, fun j => t (Fin.cast hcX.arity j)) ∈ X.carrier.carrier) :
      gammaMapValue Y.form ⟨_, hY⟩ = gammaMapValue X.form ⟨_, hX⟩ := by
    have ht : (fun j => t (Fin.cast arity j)) ∘
        Fin.cast (congrArg DiamondCategory.VFObject.labels (E y)).symm =
          (fun j => t (Fin.cast hcX.arity j)) := by
      funext j; rfl
    have hX' : (z, (fun j => t (Fin.cast arity j)) ∘
        Fin.cast (congrArg DiamondCategory.VFObject.labels (E y)).symm) ∈
          (Bounded.extObj _ (Bounded.fibreObject X (τ.pt y))).carrier.carrier := by
      rw [ht]; exact hX
    have he := Bounded.obj_eq_form (E y) (z, fun j => t (Fin.cast arity j)) hY hX'
    change gammaMapValue Y.form ⟨_, hY⟩ =
      gammaMapValue X.form ⟨(Fin.append (τ.pt y) z, _), _⟩ at he
    convert he using 2
    exact Subtype.ext (Prod.ext rfl ht.symm)
  have mem_formula (y : Fin n → VF M) (z : Fin k → VF M)
      (t : Fin code.m → DiamondIntegral.Section2.RVInfinity M) :
      Holds ϖ code'.dom (Sum.elim (vfAssign c) (Sum.elim (Subtype.val ∘ Fin.append y z) (Subtype.val ∘ t))) ↔
        Holds ϖ code.dom (Sum.elim (vfAssign c)
          (Sum.elim (Subtype.val ∘ Fin.append (τ.pt y) z) (Subtype.val ∘ t))) := by
    have he := hdom'eq c hcγ (τ.pt y) (Sum.elim Fin.elim0 (Sum.elim (Subtype.val ∘ z) (Subtype.val ∘ t)))
    rwa [hτ, paramSplitVars_assign, paramSplitVars_assign] at he
  have form_formula (y : Fin n → VF M) (z : Fin k → VF M)
      (t : Fin code.m → DiamondIntegral.Section2.RVInfinity M) (r : M) (j : Fin code.form.r) :
      Holds ϖ (code'.form.pres j).graph (Sum.elim
        (Sum.elim (vfAssign c) (Sum.elim (Subtype.val ∘ Fin.append y z) (Subtype.val ∘ t))) (fun _ => r)) ↔
        Holds ϖ (code.form.pres j).graph (Sum.elim (Sum.elim (vfAssign c)
          (Sum.elim (Subtype.val ∘ Fin.append (τ.pt y) z) (Subtype.val ∘ t))) (fun _ => r)) := by
    have he := hgraph'eq j c hcγ (τ.pt y) (Sum.elim
      (Sum.elim Fin.elim0 (Sum.elim (Subtype.val ∘ z) (Subtype.val ∘ t))) (fun _ => r))
    rwa [hτ, paramSplitGraphVars_assign, paramSplitGraphVars_assign] at he
  refine ⟨arity, ?_, ?_⟩
  · intro u t
    let y := u ∘ Fin.castAdd k
    let z := u ∘ Fin.natAdd n
    have eu : Fin.append y z = u := Fin.append_castAdd_natAdd
    rw [← eu]
    exact (hmem y z t).trans ((hcX.dom _ t).trans (mem_formula y z t).symm)
  · intro q
    let y := q.val.1 ∘ Fin.castAdd k
    let z := q.val.1 ∘ Fin.natAdd n
    let t : Fin code.m → DiamondIntegral.Section2.RVInfinity M := q.val.2 ∘ Fin.cast arity.symm
    have eu : Fin.append y z = q.val.1 := Fin.append_castAdd_natAdd
    have et : (fun j => t (Fin.cast arity j)) = q.val.2 := by
      funext j; simp [t]
    have hyp : (Fin.append y z, fun j => t (Fin.cast arity j)) ∈ Y.carrier.carrier := by
      rw [eu, et]; exact q.property
    let q' : (Corollary727.forgetMVF C hc (Bounded.extObj hC X)).domain :=
      ⟨(Fin.append (τ.pt y) z, fun j => t (Fin.cast hcX.arity j)), (hmem y z t).mp hyp⟩
    obtain ⟨δ, hδ, hprod⟩ := hcX.form q'
    refine ⟨δ, ?_, ?_⟩
    · intro j
      obtain ⟨r, hr, hpow⟩ := hδ j
      refine ⟨r, fun r' hr' => ?_, hpow⟩
      have eg := form_formula y z t r' j
      have hpt : (fun l => (q'.val.2 (Fin.cast hcX.arity.symm l)).val) = Subtype.val ∘ t := by
        funext l; simp [q']
      rw [← eu]
      change Holds ϖ (code'.form.pres j).graph (Sum.elim
        (Sum.elim (vfAssign c) (Sum.elim (Subtype.val ∘ Fin.append y z) (Subtype.val ∘ t))) (fun _ => r')) ↔ _
      apply eg.trans
      have hrr := hr r' hr'
      change Holds ϖ (code.form.pres j).graph (Sum.elim (Sum.elim (vfAssign c)
        (Sum.elim (Subtype.val ∘ Fin.append (τ.pt y) z)
          (fun l => (q'.val.2 (Fin.cast hcX.arity.symm l)).val))) (fun _ => r')) ↔ _ at hrr
      rwa [hpt] at hrr
    · have he := hform y z t hyp q'.property
      change gammaMapValue Y.form q = _
      rw [← hprod]
      change gammaMapValue Y.form q = gammaMapValue X.form q'
      convert he using 2
      exact Subtype.ext (Prod.ext eu.symm et.symm)

end Aux

section Pointed

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)

include hU hS in
/-- **`pr_E` of a definable family is a definable family.** -/
theorem KRCFamily.exists_prPerm {p n m : ℕ} (γ : LRVpt.Formula (Fin p ⊕ Fin 0))
    (σ : Equiv.Perm (Fin (n + m))) (f : (c : Fin p → VF M) → (settingAt hc S c).Fun (n + m))
    (H : KRCFamily p (n + m))
    (hH : ∀ c, Holds ϖ γ (vfAssign c) → H.RepresentsAt hc ϖ c (settingAt hc S c) (f c)) :
    ∃ G : KRCFamily p n, ∀ c, Holds ϖ γ (vfAssign c) →
      G.RepresentsAt hc ϖ c (settingAt hc S c) (Setting.Fun.prPerm (settingAt hc S c) σ (f c)) := by
  let _ := ‹CharZero (VF M)›; let _ := hU; let _ := hS
  exact ⟨(KRCFamily.permute σ H).pint, fun c hcγ =>
    KRCFamily.RepresentsAt.pint hc ϖ (KRCFamily.RepresentsAt.permute hc ϖ σ (hH c hcγ))⟩

include hU hS in
/-- **The integrals of a definable family form a definable family** of elements of `KRC`: a family of
representatives of functions `g_c` on `VF⁰` with `∫ g_c = ∫ f_c`. -/
theorem KRCFamily.exists_integral {p n : ℕ} (γ : LRVpt.Formula (Fin p ⊕ Fin 0))
    (f : (c : Fin p → VF M) → (settingAt hc S c).Fun n) (H : KRCFamily p n)
    (hH : ∀ c, Holds ϖ γ (vfAssign c) → H.RepresentsAt hc ϖ c (settingAt hc S c) (f c)) :
    ∃ (g : (c : Fin p → VF M) → (settingAt hc S c).Fun 0) (J : KRCFamily p 0), ∀ c, Holds ϖ γ (vfAssign c) →
      Setting.Fun.integral (settingAt hc S c) (g c) = Setting.Fun.integral (settingAt hc S c) (f c) ∧
        J.RepresentsAt hc ϖ c (settingAt hc S c) (g c) := by
  let _ := ‹CharZero (VF M)›; let _ := hU; let _ := hS
  refine ⟨fun c => Setting.Fun.pint (settingAt hc S c)
      (Setting.Fun.castDim (settingAt hc S c) (Nat.zero_add n).symm (f c)),
    (KRCFamily.castDim (Nat.zero_add n).symm H).pint, fun c hcγ => ⟨?_, ?_⟩⟩
  · rw [Setting.Fun.integral_pint, Setting.Fun.integral_castDim]
  · exact KRCFamily.RepresentsAt.pint hc ϖ
      (KRCFamily.RepresentsAt.castDim hc ϖ (Nat.zero_add n).symm (hH c hcγ))

include hU hS in
/-- **Affine substitutions of a definable family form a definable family**: for affine maps
`φ_c(x) = M(c) x + w(c)` with coefficients given by quantifier-free graphs `μ_{ij}`, `ν_j`, a family of
representatives of `f_c ∘ φ_c⁻¹` (`Setting.Fun.affine`). -/
theorem KRCFamily.exists_affine {p n : ℕ} (γ : LRVpt.Formula (Fin p ⊕ Fin 0)) (hγ : γ.IsQF)
    (Mat : (c : Fin p → VF M) → Matrix (Fin n) (Fin n) (VF M)) (w : (c : Fin p → VF M) → Fin n → VF M)
    (hMat : ∀ c i j, ((Mat c) i j).val ∈ ((settingAt hc S c).C.base : Set M))
    (hw : ∀ c j, (w c j).val ∈ ((settingAt hc S c).C.base : Set M)) (hdet : ∀ c, (Mat c).det ≠ 0)
    (μ : Fin n → Fin n → LRVpt.Formula (Fin (p + 1) ⊕ Fin 0)) (ν : Fin n → LRVpt.Formula (Fin (p + 1) ⊕ Fin 0))
    (hμq : ∀ i j, (μ i j).IsQF) (hνq : ∀ j, (ν j).IsQF)
    (hμ : ∀ c, Holds ϖ γ (vfAssign c) → ∀ i j (z : VF M),
      Holds ϖ (μ i j) (vfAssign (Fin.snoc c z)) ↔ z = Mat c i j)
    (hν : ∀ c, Holds ϖ γ (vfAssign c) → ∀ j (z : VF M), Holds ϖ (ν j) (vfAssign (Fin.snoc c z)) ↔ z = w c j)
    (f : (c : Fin p → VF M) → (settingAt hc S c).Fun n) (H : KRCFamily p n)
    (hH : ∀ c, Holds ϖ γ (vfAssign c) → H.RepresentsAt hc ϖ c (settingAt hc S c) (f c)) :
    ∃ H' : KRCFamily p n, ∀ c, Holds ϖ γ (vfAssign c) →
      H'.RepresentsAt hc ϖ c (settingAt hc S c)
        (Setting.Fun.affine (settingAt hc S c) (Mat c) (hMat c) (hdet c) (w c) (hw c) (f c)) := by
  let _ := ‹CharZero (VF M)›; let _ := hU; let _ := hS; let _ := hγ; let _ := hμq; let _ := hνq
  have hcode (i : Fin H.r) := paramAffineCode hc ϖ γ Mat w hdet μ ν hμ hν (H.code i)
  choose code' hq' hreal' using hcode
  let H' : KRCFamily p n := ⟨H.r, H.k, H.ε, H.hε, code', hq'⟩
  refine ⟨H', fun c hcγ => ?_⟩
  obtain ⟨X, hXrep, hXreal⟩ := hH c hcγ
  let τ := (settingAt hc S c).affineTransport (Mat c) (hMat c) (hdet c) (w c) (hw c)
  refine ⟨fun i => τ.push (H.k i) (X i), ?_, ?_⟩
  · change Quotient.mk _ (signedRep H.k H.ε (fun i => τ.push (H.k i) (X i))) =
      Setting.Fun.affine (settingAt hc S c) (Mat c) (hMat c) (hdet c) (w c) (hw c) (f c)
    rw [← SchwartzFamiliesAux.push_signedRep, ← hXrep]; rfl
  · intro i C hC
    exact hreal' i c hcγ τ
      ((settingAt hc S c).affineTransport_pt (Mat c) (hMat c) (hdet c) (w c) (hw c))
      (X i) C hC (hXreal i C hC)

include hU hS in
/-- **The Jacobian classes form a definable family** of elements of `KRC`: for matrices `M(c)` given by
quantifier-free graphs `μ_{ij}`, a family of representatives of functions `g_c` on `VF⁰` with
`∫ g_c = [v(det M(c))]_0`. -/
theorem KRCFamily.exists_jac {p n : ℕ} (γ : LRVpt.Formula (Fin p ⊕ Fin 0)) (hγ : γ.IsQF)
    (Mat : (c : Fin p → VF M) → Matrix (Fin n) (Fin n) (VF M))
    (hMat : ∀ c i j, ((Mat c) i j).val ∈ ((settingAt hc S c).C.base : Set M)) (hdet : ∀ c, (Mat c).det ≠ 0)
    (μ : Fin n → Fin n → LRVpt.Formula (Fin (p + 1) ⊕ Fin 0)) (hμq : ∀ i j, (μ i j).IsQF)
    (hμ : ∀ c, Holds ϖ γ (vfAssign c) → ∀ i j (z : VF M),
      Holds ϖ (μ i j) (vfAssign (Fin.snoc c z)) ↔ z = Mat c i j) :
    ∃ (g : (c : Fin p → VF M) → (settingAt hc S c).Fun 0) (J : KRCFamily p 0), ∀ c, Holds ϖ γ (vfAssign c) →
      Setting.Fun.integral (settingAt hc S c) (g c) =
          (settingAt hc S c).jac (Mat c).det (hdet c) ((settingAt hc S c).det_mem (Mat c) (hMat c)) ∧
        J.RepresentsAt hc ϖ c (settingAt hc S c) (g c) := by
  let _ := ‹CharZero (VF M)›; let _ := hU; let _ := hS; let _ := hγ; let _ := hμq
  let GVar := ((Fin p ⊕ Fin 0) ⊕ (Fin (0 + 0) ⊕ Fin 0)) ⊕ Fin 1
  let I := GVar ⊕ (Fin n × Fin n)
  let varC : Fin p → I := fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inl i)))
  let varR : I := Sum.inl (Sum.inr (0 : Fin 1))
  let varA : Fin n × Fin n → I := Sum.inr
  let body : LRVpt.Formula I :=
    AffineAux.vfSorts varA ⊓
      (Formula.iInf fun ij : Fin n × Fin n =>
        (μ ij.1 ij.2).relabel (Sum.elim (Fin.snoc varC (varA ij)) Fin.elim0)) ⊓
      (Term.var varR).equal
        (PtTerm.rv (vfDetTerm fun i j => Term.var (varA (i, j))))
  let χ : LRVpt.Formula GVar := Formula.iExs (Fin n × Fin n) body
  obtain ⟨graph, hgraphq, hgrapheq⟩ := AffineAux.pointed_qe hc ϖ χ
  have hgraph_iff (c : Fin p → VF M) (hcγ : Holds ϖ γ (vfAssign c))
      (x : Fin (0 + 0) → M) (t : Fin 0 → M) (y : M) :
      Holds ϖ graph (Sum.elim (Sum.elim (vfAssign c) (Sum.elim x t)) (fun _ : Fin 1 => y)) ↔
        y = iRv ((Mat c).det).val := by
    let v : GVar → M := Sum.elim (Sum.elim (vfAssign c) (Sum.elim x t)) (fun _ : Fin 1 => y)
    have hsnoc (a : Fin n × Fin n → M) (i j : Fin n) (z : VF M) (hz : a (i, j) = z.val) :
        Sum.elim v a ∘ Sum.elim (Fin.snoc varC (varA (i, j))) Fin.elim0 = vfAssign (Fin.snoc c z) := by
      funext u
      rcases u with k | k
      · refine Fin.lastCases ?_ (fun l => ?_) k
        · simp [varA, hz, vfAssign]
        · simp [varC, v, vfAssign]
      · exact k.elim0
    rw [hgrapheq v]
    change χ.Realize (M := Pointed M ϖ) v ↔ _
    rw [Formula.realize_iExs]
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨h1, heq⟩ := Formula.realize_inf.mp ha
      obtain ⟨hvf, hμa⟩ := Formula.realize_inf.mp h1
      have hvf' : ∀ ij : Fin n × Fin n, iVF (a ij) :=
        (AffineAux.holds_vfSorts varA (Sum.elim v a)).mp hvf
      let A' : Matrix (Fin n) (Fin n) (VF M) := Matrix.of fun i j => ⟨a (i, j), hvf' (i, j)⟩
      have hAeq : A' = Mat c := by
        ext i j
        have hμij := Formula.realize_iInf.mp hμa (i, j)
        rw [Formula.realize_relabel] at hμij
        exact (hμ c hcγ i j (A' i j)).mp (by
          rw [← hsnoc a i j (A' i j) rfl]
          exact hμij)
      rw [Formula.realize_equal, Term.realize_var] at heq
      have hrv : ((PtTerm.rv (vfDetTerm fun i j => Term.var (varA (i, j)))).realize
          (M := Pointed M ϖ) (Sum.elim v a) : M) =
          iRv ((vfDetTerm fun i j => Term.var (varA (i, j))).realize
            (M := Pointed M ϖ) (Sum.elim v a)) :=
        Term.realize_functions_apply₁ (L := LRVpt) (M := Pointed M ϖ) (f := Sum.inl Fn.rvMap)
          (t := vfDetTerm fun i j => Term.var (varA (i, j))) (v := Sum.elim v a)
      have hdetVal : (vfDetTerm fun i j => Term.var (varA (i, j))).realize
          (M := Pointed M ϖ) (Sum.elim v a) = (A'.det).val :=
        realize_vfDetTerm (ambientField (K := M)) ϖ (Sum.elim v a)
          (fun i j => Term.var (varA (i, j))) A' (fun _ _ => rfl)
      rw [hrv, hdetVal, hAeq] at heq
      exact heq
    · intro hy
      let a : Fin n × Fin n → M := fun ij => (Mat c ij.1 ij.2).val
      refine ⟨a, Formula.realize_inf.mpr ⟨Formula.realize_inf.mpr ⟨?_, ?_⟩, ?_⟩⟩
      · exact (AffineAux.holds_vfSorts varA (Sum.elim v a)).mpr fun ij => (Mat c ij.1 ij.2).property
      · refine Formula.realize_iInf.mpr fun ij => ?_
        rw [Formula.realize_relabel]
        change Holds ϖ (μ ij.1 ij.2) (Sum.elim v a ∘ Sum.elim (Fin.snoc varC (varA ij)) Fin.elim0)
        rw [hsnoc a ij.1 ij.2 (Mat c ij.1 ij.2) rfl]
        exact (hμ c hcγ ij.1 ij.2 (Mat c ij.1 ij.2)).mpr rfl
      · rw [Formula.realize_equal, Term.realize_var]
        have hrv : ((PtTerm.rv (vfDetTerm fun i j => Term.var (varA (i, j)))).realize
            (M := Pointed M ϖ) (Sum.elim v a) : M) =
            iRv ((vfDetTerm fun i j => Term.var (varA (i, j))).realize
              (M := Pointed M ϖ) (Sum.elim v a)) :=
          Term.realize_functions_apply₁ (L := LRVpt) (M := Pointed M ϖ) (f := Sum.inl Fn.rvMap)
            (t := vfDetTerm fun i j => Term.var (varA (i, j))) (v := Sum.elim v a)
        have hdetVal : (vfDetTerm fun i j => Term.var (varA (i, j))).realize
            (M := Pointed M ϖ) (Sum.elim v a) = ((Mat c).det).val :=
          realize_vfDetTerm (ambientField (K := M)) ϖ (Sum.elim v a)
            (fun i j => Term.var (varA (i, j))) (Mat c) (fun _ _ => rfl)
        rw [hrv, hdetVal]
        exact hy
  let jacCode : VFCode p 0 (0 + 0) :=
    { m := 0
      dom := ⊤
      form := ⟨1, fun _ => ⟨1, Nat.one_pos, graph⟩⟩ }
  let J : KRCFamily p 0 :=
    { r := 1
      k := fun _ => 0
      ε := fun _ => 1
      hε := fun _ => Or.inl rfl
      code := fun _ => jacCode
      qf := fun _ => ⟨BoundedFormula.IsQF.top, fun _ => hgraphq⟩ }
  let P (c : Fin p → VF M) : DiamondCategory.VFObject ((settingAt hc S c).C.base : Set M) (0 + 0) :=
    Bounded.ptObj hc ((settingAt hc S c).value_named (Mat c).det (hdet c)
      ((settingAt hc S c).det_mem (Mat c) (hMat c)))
  let g (c : Fin p → VF M) : (settingAt hc S c).Fun 0 :=
    Quotient.mk _ (signedRep (r := 1) (fun _ => 0) (fun _ => 1) (fun _ => P c))
  refine ⟨g, J, fun c hcγ => ⟨?_, ?_⟩⟩
  · have hsum := signedRep_sum (T := ((settingAt hc S c).C.base : Set M)) (n := 0) (r := 1)
      (fun _ => 0) (fun _ => 1) (fun _ => P c) (fun _ => Or.inl rfl)
      (fun W => Bounded.integral hc (ModelValueGroup M) W.2)
    change ((signedRep (r := 1) (fun _ => 0) (fun _ => 1) (fun _ => P c)).pos.map
        (fun W => Bounded.integral hc (ModelValueGroup M) W.2)).sum -
      ((signedRep (r := 1) (fun _ => 0) (fun _ => 1) (fun _ => P c)).neg.map
        (fun W => Bounded.integral hc (ModelValueGroup M) W.2)).sum = _
    rw [hsum, Fin.sum_univ_one, Int.cast_one, one_mul]
    rfl
  · refine ⟨fun _ => P c, rfl, fun _ C hC => ?_⟩
    refine ⟨rfl, fun _ _ => ⟨fun _ => Formula.realize_top.mpr trivial, fun _ => Set.mem_univ _⟩,
      fun w => ?_⟩
    let r := DiamondIntegral.Section2.rv M (Mat c).det
    have hr : r ≠ 0 := (SpecialTransformations.Section3.RVOperations.rv_ne_zero (Mat c).det).mpr (hdet c)
    let t : DiamondIntegral.Section2.RV M :=
      ⟨r, fun h => hr (h.trans (Subtype.ext SpecialTransformations.Section3.RVOperations.zero_val.symm))⟩
    let d : DiamondIntegral.Section2.Gamma M := DiamondIntegral.Section2.finiteValue (Mat c).det (hdet c)
    refine ⟨fun _ => d, fun _ => ⟨t, fun y _ => ?_, ?_⟩, ?_⟩
    · exact hgraph_iff c hcγ _ _ y
    · change d ^ (1 : ℕ) = DiamondIntegral.Section2.rvFiniteValue t
      rw [pow_one]
      rfl
    · change gammaMapValue (P c).form w = ∏ _ : Fin 1, d
      rw [Fin.prod_univ_one]
      exact one_mul d

end Pointed

end SpecializingHK.PaperIII.Section3
