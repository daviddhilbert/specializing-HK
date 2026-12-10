import SpecializingHK.PaperII.Section5.Statements
import SpecializingHK.PaperII.Section5.ExpData
import SpecializingHK.PaperI.Section2.Bridge
import «section 3».GammaMeasuredVFProductArrows
import Section9.DerivativeCoordinates

/-!
# Paper II, Lemma 5.11

Proof of Lemma 5.11 (`SpecializingHK.PaperII.Section5.Lemma511`) of `paper/uniform-integration.tex`:
compatibility of the averaging objects `𝐀_ζ` with the subdivision of cubes.

* **(a)** For `G ∈ VF(𝕊)[y]` nonzero, `b ∈ VF^n`, `r, s ∈ VF^×` with `vv(r) ≤ vv(s)`, and `ζ ∈ VF`,
  `𝐀_ζ` is a bounded object of `μVF[2n]` over every base `𝕋 ⊇ 𝕊` containing `b, r, s, ζ`.
  We obtain `𝐀_ζ` as the definable phase restriction of `𝔪^n × 𝐃_{b, vv(s)}`.
* **(b)** For `c ∈ VF` and `t ∈ 𝒪`, over `𝕋 = 𝕊⟨b, r, s, c, t⟩`,
  `[𝐀_c] - [𝐀_{c+t}] = [𝔪^n × 𝐃_{b, γ}[c]] - [𝔪^n × 𝐃_{b, γ}[c + t]]` in `K^b μVF[2n]_𝕋`
  (`γ = vv(r)`). We peel off the coordinate conditions `r y_i ∈ 𝒪` one index `i : Fin n` at a time
  using bounded scissor relations: on the `i`-th remainder piece (where `r y_j ∈ 𝒪` for `j < i`
  and `r y_i ∉ 𝒪`), the definable shear `(h, y) ↦ (h + (t / (r y_i)) e_i, y)` is a bijection with
  upper-triangular Jacobian matrix of determinant `1` that preserves `y` (hence the volume form),
  giving an isomorphism between the `c`- and `(c + t)`-pieces; the final piece where `r y_j ∈ 𝒪`
  for all `j` equals `𝔪^n × 𝐃_{b, γ}[ζ]`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section4
  SpecialTransformations.Section8 SpecialTransformations.Section9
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

/-! ## Valuation, definability, and object helpers -/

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

private theorem vfValue_mul (x y : VF M) : vfValue (x * y) = vfValue x * vfValue y :=
  map_mul Values.vfValueHom x y

private theorem vfValue_one : vfValue (1 : VF M) = (1 : Section2.Γ M).val := by
  change Values.vfValueHom (1 : VF M) = (1 : Section2.Γ M).val
  rw [map_one, Values.gamma_val_one]

private theorem vfValue_zero : vfValue (0 : VF M) = Values.infinity (M := M) :=
  (DiamondIntegral.Section2.vfValue_eq_infinity_iff (0 : VF M)).mpr rfl

private theorem vfValue_inv_of_ne_zero {u : VF M} (hu : u ≠ 0) :
    vfValue u⁻¹ = ((DiamondIntegral.Section2.finiteValue u hu)⁻¹).val := by
  let γ := DiamondIntegral.Section2.finiteValue u hu
  have h1 : γ.val * vfValue u⁻¹ = (1 : Section2.Γ M).val := by
    change vfValue u * vfValue u⁻¹ = (1 : Section2.Γ M).val
    rw [← vfValue_mul, mul_inv_cancel₀ hu, vfValue_one]
  calc
    vfValue u⁻¹ = (1 : Section2.Γ M).val * vfValue u⁻¹ := by
      rw [Values.gamma_val_one, one_mul]
    _ = ((γ⁻¹).val * γ.val) * vfValue u⁻¹ := by
      rw [← Values.gamma_val_mul, inv_mul_cancel]
    _ = (γ⁻¹).val * (γ.val * vfValue u⁻¹) := mul_assoc _ _ _
    _ = (γ⁻¹).val * (1 : Section2.Γ M).val := by rw [h1]
    _ = (γ⁻¹).val := by rw [Values.gamma_val_one, mul_one]

private theorem inO_mul_iff {s : VF M} (hs : s ≠ 0) (y : VF M) :
    InO (s * y) ↔ ((DiamondIntegral.Section2.finiteValue s hs)⁻¹).val ≤ vfValue y := by
  let γ := DiamondIntegral.Section2.finiteValue s hs
  change (1 : Section2.Γ M).val ≤ vfValue (s * y) ↔ (γ⁻¹).val ≤ vfValue y
  rw [vfValue_mul]
  change (1 : Section2.Γ M).val ≤ γ.val * vfValue y ↔ (γ⁻¹).val ≤ vfValue y
  constructor
  · intro h
    have hmul := mul_le_mul' (le_refl (γ⁻¹).val) h
    rw [Values.gamma_val_one, mul_one, ← mul_assoc, ← Values.gamma_val_mul, inv_mul_cancel,
      Values.gamma_val_one, one_mul] at hmul
    exact hmul
  · intro h
    have hmul := mul_le_mul' (le_refl γ.val) h
    rw [← Values.gamma_val_mul, mul_inv_cancel] at hmul
    exact hmul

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

private theorem inMax_zero : InMax (0 : VF M) := by
  unfold InMax
  rw [vfValue_zero]
  exact lt_of_le_of_ne (Values.le_infinity _) (1 : Section2.Γ M).property

private theorem inMax_sum {ι : Type} (s : Finset ι) (f : ι → VF M) (hf : ∀ i ∈ s, InMax (f i)) :
    InMax (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simpa only [Finset.sum_empty] using inMax_zero
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact inMax_add (hf a (Finset.mem_cons_self a s))
      (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

private theorem inMax_mul_of_inO_inMax {x y : VF M} (hx : InO x) (hy : InMax y) :
    InMax (x * y) := by
  unfold InMax
  rw [vfValue_mul]
  have h1 : vfValue y ≤ vfValue x * vfValue y := by
    simpa only [Values.gamma_val_one, one_mul] using mul_le_mul' hx (le_refl (vfValue y))
  exact lt_of_lt_of_le hy h1

private theorem ne_zero_of_not_inO {u : VF M} (hu : ¬ InO u) : u ≠ 0 := by
  intro h0
  apply hu
  unfold InO
  rw [h0, vfValue_zero]
  exact Values.le_infinity _

private theorem inMax_mul_inv_of_inO_not_inO {t u : VF M} (ht : InO t) (hu : ¬ InO u) :
    InMax (t * u⁻¹) := by
  have hu0 : u ≠ 0 := ne_zero_of_not_inO hu
  let γ := DiamondIntegral.Section2.finiteValue u hu0
  have hlt : γ < 1 := by
    change γ.val < (1 : Section2.Γ M).val
    exact not_le.mp hu
  have hinv_gt : (1 : Section2.Γ M).val < vfValue u⁻¹ := by
    rw [vfValue_inv_of_ne_zero hu0]
    exact one_lt_inv'.mpr hlt
  exact inMax_mul_of_inO_inMax ht hinv_gt

private theorem vfValue_add_eq_left_of_lt {x y : VF M} (h : vfValue x < vfValue y) :
    vfValue (x + y) = vfValue x := by
  apply le_antisymm
  · by_contra hnot
    have hgt : vfValue x < vfValue (x + y) := not_le.mp hnot
    have hx : x = (x + y) + (-y) := by ring
    have hmin := vfValue_add_ge_min (x + y) (-y)
    rw [← hx, vfValue_neg] at hmin
    exact (lt_min hgt h).not_ge hmin
  · exact (le_min le_rfl h.le).trans (vfValue_add_ge_min x y)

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
private theorem definableFun_rvMap {α : Type} {P : Set M} {f : (α → M) → M}
    (hf : P.DefinableFun LRV f) :
    P.DefinableFun LRV (fun z => iRv (f z)) := by
  have h := definableFun_funSym (P := P) Fn.rvMap ![f] (fun i => by fin_cases i; exact hf)
  convert h using 1
  funext z
  exact congrArg (Structure.funMap (L := LRV) Fn.rvMap) (funext fun i => by fin_cases i; rfl)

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

private def rawSum : List M → M
  | [] => iVFZero
  | a :: l => iVFAdd a (rawSum l)

private theorem rawSum_val (l : List (VF M)) : rawSum (l.map Subtype.val) = l.sum.val := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change iVFAdd a.val (rawSum (l.map Subtype.val)) = (a + l.sum).val
    rw [ih]; rfl

omit [M ⊨ Axioms.ACVF] in
private theorem definableFun_rawSum {α ι : Type} {P : Set M} (l : List ι)
    (f : ι → (α → M) → M) (hf : ∀ i ∈ l, P.DefinableFun LRV (f i)) :
    P.DefinableFun LRV (fun z => rawSum (l.map fun i => f i z)) := by
  induction l with
  | nil => exact definableFun_vfZero P
  | cons a l ih =>
    exact definableFun_vfAdd (hf a List.mem_cons_self)
      (ih (fun i hi => hf i (List.mem_cons_of_mem a hi)))

private theorem dotVF_raw_eq {n : ℕ} (a y : Fin n → VF M) :
    rawSum ((List.finRange n).map fun i => iVFMul (a i).val (y i).val) = (dotVF a y).val := by
  have hm : ((List.finRange n).map fun i => iVFMul (a i).val (y i).val) =
      ((List.finRange n).map fun i => a i * y i).map Subtype.val := by
    rw [List.map_map]
    exact List.map_congr_left fun _ _ => rfl
  rw [hm, rawSum_val]
  congr 1

private theorem inMax_iff_not_iLe (a : VF M) :
    InMax a ↔ ¬ iLe (iRv a.val) iRVOne := by
  let t := DiamondIntegral.Section2.rv M a
  have h : iLe (iRv a.val) iRVOne ↔ vfValue a ≤ (1 : Section2.Γ M).val := by
    change iLe t.val iRVOne ↔ Values.vrv t ≤ (1 : Section2.Γ M).val
    simpa only [RVOperations.one_val, RVOperations.vrv_one, Values.gamma_val_one] using
      (Values.vrv_le_iff t 1).symm
  rw [InMax, h, not_le]

private theorem inO_iff_iLe (a : VF M) :
    InO a ↔ iLe iRVOne (iRv a.val) := by
  let t := DiamondIntegral.Section2.rv M a
  change (1 : Section2.Γ M).val ≤ Values.vrv t ↔ iLe iRVOne t.val
  simpa only [RVOperations.one_val, RVOperations.vrv_one, Values.gamma_val_one] using
    (Values.vrv_le_iff 1 t)

private theorem gammaGroundDefSet_ext {hc : CanonicalStructure.IsCanonical (M := M)}
    {B : GammaParameters.Base (M := M)} {Q : Space LRV M}
    {A D : GammaGroundDefSet hc B Q} (h : A.carrier = D.carrier) : A = D := by
  cases A; cases D; cases h; rfl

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

private theorem mPow_arity {hc : CanonicalStructure.IsCanonical (M := M)}
    (T : PaperBase M) (j : ℕ) : (mPow hc T j).1.arity = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (mPow hc T j).1.arity + (objM hc T).arity = 0
    rw [ih, objM_arity]

private theorem mPow_mem {hc : CanonicalStructure.IsCanonical (M := M)}
    (T : PaperBase M) (j : ℕ)
    (p : (rawMixedSpace (M := M) j (mPow hc T j).1.arity).Carrier) :
    p ∈ (mPow hc T j).1.domain.carrier ↔ ∀ i : Fin j, InMax (p.1 i) := by
  induction j with
  | zero =>
    constructor
    · intro _ i; exact i.elim0
    · intro _; exact Set.mem_univ _
  | succ j ih =>
    change p ∈ (gammaGroundMixedProductDomain (mPow hc T j).1.domain (objM hc T).domain).carrier ↔ _
    rw [mem_gammaGroundMixedProductDomain, ih, objM_mem]
    constructor
    · rintro ⟨h1, h2⟩ i
      refine Fin.lastCases ?_ ?_ i
      · exact h2
      · intro l
        exact h1 l
    · intro h
      exact ⟨fun l => h (Fin.castAdd 1 l), h (Fin.natAdd j 0)⟩

private theorem mPow_form {hc : CanonicalStructure.IsCanonical (M := M)}
    (T : PaperBase M) (j : ℕ) (p : (mPow hc T j).1.domain) :
    gammaGroundFormValue (mPow hc T j).1.form p = 1 := by
  induction j with
  | zero => exact gammaGroundOneForm_value _ p
  | succ j ih =>
    change gammaGroundFormValue ((mPow hc T j).1.product (objM hc T)).form p = 1
    rw [GammaGroundMeasuredVFData.product_form, ih, objM_form, one_mul]

private theorem obj_eq_of_arity_zero {hc : CanonicalStructure.IsCanonical (M := M)}
    {T : PaperBase M} {k : ℕ} {U V : Obj hc T k}
    (hU : U.arity = 0) (hV : V.arity = 0)
    (hdom : ∀ (x : Fin k → VF M) (tU : Fin U.arity → CanonicalRV.RVSort M)
        (tV : Fin V.arity → CanonicalRV.RVSort M),
        (x, tU) ∈ U.domain.carrier ↔ (x, tV) ∈ V.domain.carrier)
    (hform : ∀ (pU : U.domain) (pV : V.domain), pU.val.1 = pV.val.1 →
        (gammaGroundFormValue U.form pU).val = (gammaGroundFormValue V.form pV).val) :
    U = V := by
  cases U with
  | mk aU domU finU formU =>
    cases V with
    | mk aV domV finV formV =>
      dsimp only at hU hV
      subst hU
      subst hV
      have hdomEq : domU = domV := by
        apply gammaGroundDefSet_ext
        ext p
        rcases p with ⟨x, t⟩
        exact hdom x t t
      subst hdomEq
      congr 1
      ext p
      exact Subtype.ext (hform p p rfl)

private theorem bddKClass_eq_of_iso {hc : CanonicalStructure.IsCanonical (M := M)}
    [CharZero (VF M)] {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
    (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    (T : PaperBase M) {k : ℕ} {A B : BddObj hc T k} (h : BddIso hc hv T A B) :
    bddKClass hc hv T A = bddKClass hc hv T B :=
  congrArg Algebra.GrothendieckAddGroup.of (positiveClass_iso (bddPresentation hc hv T k) h)

private theorem bddKClass_scissor {hc : CanonicalStructure.IsCanonical (M := M)}
    [CharZero (VF M)] {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
    (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    (T : PaperBase M) {k : ℕ} (U : BddObj hc T k)
    (X : GammaGroundDefSet hc T.toGammaGroundContext.base (rawMixedSpace (M := M) k U.1.arity))
    (hX : X.carrier ⊆ U.1.domain.carrier) :
    bddKClass hc hv T ⟨U.1.restrict X hX, isBounded_restrict hc T U.2 X hX⟩ +
      bddKClass hc hv T ⟨U.1.restrict (U.1.domain.sdiff X) (fun _ h => h.1),
        isBounded_restrict hc T U.2 _ _⟩ =
      bddKClass hc hv T U := by
  let P := bddPresentation hc hv T k
  let A : BddObj hc T k := ⟨U.1.restrict X hX, isBounded_restrict hc T U.2 X hX⟩
  let B : BddObj hc T k :=
    ⟨U.1.restrict (U.1.domain.sdiff X) (fun _ h => h.1), isBounded_restrict hc T U.2 _ _⟩
  have hcut : P.scissor A B U P.empty := ⟨U.1, X, hX, rfl, rfl, rfl, rfl⟩
  have hplus : bddPlusClass hc hv T A + bddPlusClass hc hv T B = bddPlusClass hc hv T U := by
    simpa only [positiveClass_empty, add_zero] using positiveClass_scissor P hcut
  simpa only [bddKClass, groupClass, map_add] using
    congrArg Algebra.GrothendieckAddGroup.of hplus

end Helpers

/-! ## Part (a): existence and boundedness of `𝐀_ζ` -/

section PartA

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- The definable phase condition `(b + r h) · y - ζ ∈ 𝔪` on `rawMixedSpace (n + n) a`. -/
private def avgPhaseSet (hc : CanonicalStructure.IsCanonical (M := M)) (T : PaperBase M)
    {n a : ℕ} (b : Fin n → VF M) (r ζ : VF M)
    (hb : ∀ i, (b i).val ∈ (T.base : Set M)) (hrT : r.val ∈ (T.base : Set M))
    (hζT : ζ.val ∈ (T.base : Set M)) :
    GammaGroundDefSet hc T.toGammaGroundContext.base (rawMixedSpace (M := M) (n + n) a) where
  carrier := {p | InMax (dotVF (fun i => b i + r * p.1 (Fin.castAdd n i))
    (fun i => p.1 (Fin.natAdd n i)) - ζ)}
  definable := by
    refine (gammaGroundDefinable_iff_real T).mpr ?_
    let Q := rawMixedSpace (M := M) (n + n) a
    change (T.base : Set M).Definable LRV (Q.preimage _)
    let rawDot : (Q.Index → M) → M := fun z =>
      rawSum ((List.finRange n).map fun i =>
        iVFMul (iVFAdd (b i).val (iVFMul r.val (z (Sum.inl (Fin.castAdd n i)))))
          (z (Sum.inl (Fin.natAdd n i))))
    have hdotDef : (T.base : Set M).DefinableFun LRV rawDot :=
      definableFun_rawSum (List.finRange n) _ (fun i _ =>
        definableFun_vfMul
          (definableFun_vfAdd (definableFun_const_mem (hb i))
            (definableFun_vfMul (definableFun_const_mem hrT) (Set.DefinableFun.proj LRV)))
          (Set.DefinableFun.proj LRV))
    have hdiffDef : (T.base : Set M).DefinableFun LRV (fun z => iVFAdd (rawDot z) (iVFNeg ζ.val)) :=
      definableFun_vfAdd hdotDef (definableFun_vfNeg (definableFun_const_mem hζT))
    have hcond : (T.base : Set M).Definable LRV
        {z : Q.Index → M | ¬ iLe (iRv (iVFAdd (rawDot z) (iVFNeg ζ.val))) iRVOne} :=
      (definable_rvLe (definableFun_rvMap hdiffDef) (definableFun_rvOne (T.base : Set M))).compl
    have heq : Q.preimage {p | InMax (dotVF (fun i => b i + r * p.1 (Fin.castAdd n i))
          (fun i => p.1 (Fin.natAdd n i)) - ζ)} =
        Q.domain ∩ {z : Q.Index → M | ¬ iLe (iRv (iVFAdd (rawDot z) (iVFNeg ζ.val))) iRVOne} := by
      ext z
      constructor
      · rintro ⟨hz, hp⟩
        refine ⟨hz, ?_⟩
        let w := Q.decode ⟨z, hz⟩
        have hw_h (i : Fin n) : (w.1 (Fin.castAdd n i)).val = z (Sum.inl (Fin.castAdd n i)) :=
          congrFun (mixedValues_decode ⟨z, hz⟩) (Sum.inl (Fin.castAdd n i))
        have hw_y (i : Fin n) : (w.1 (Fin.natAdd n i)).val = z (Sum.inl (Fin.natAdd n i)) :=
          congrFun (mixedValues_decode ⟨z, hz⟩) (Sum.inl (Fin.natAdd n i))
        have hdotEq : rawDot z =
            (dotVF (fun i => b i + r * w.1 (Fin.castAdd n i))
              (fun i => w.1 (Fin.natAdd n i))).val := by
          rw [← dotVF_raw_eq]
          dsimp only [rawDot]
          congr 1
          refine List.map_congr_left fun i _ => ?_
          rw [← hw_h i, ← hw_y i]; rfl
        have hsub : (dotVF (fun i => b i + r * w.1 (Fin.castAdd n i))
              (fun i => w.1 (Fin.natAdd n i)) - ζ).val =
            iVFAdd (rawDot z) (iVFNeg ζ.val) := by
          rw [hdotEq]; rfl
        change ¬ iLe (iRv (iVFAdd (rawDot z) (iVFNeg ζ.val))) iRVOne
        rw [← hsub]
        exact (inMax_iff_not_iLe _).mp hp
      · rintro ⟨hz, hp⟩
        refine ⟨hz, ?_⟩
        let w := Q.decode ⟨z, hz⟩
        have hw_h (i : Fin n) : (w.1 (Fin.castAdd n i)).val = z (Sum.inl (Fin.castAdd n i)) :=
          congrFun (mixedValues_decode ⟨z, hz⟩) (Sum.inl (Fin.castAdd n i))
        have hw_y (i : Fin n) : (w.1 (Fin.natAdd n i)).val = z (Sum.inl (Fin.natAdd n i)) :=
          congrFun (mixedValues_decode ⟨z, hz⟩) (Sum.inl (Fin.natAdd n i))
        have hdotEq : rawDot z =
            (dotVF (fun i => b i + r * w.1 (Fin.castAdd n i))
              (fun i => w.1 (Fin.natAdd n i))).val := by
          rw [← dotVF_raw_eq]
          dsimp only [rawDot]
          congr 1
          refine List.map_congr_left fun i _ => ?_
          rw [← hw_h i, ← hw_y i]; rfl
        have hsub : (dotVF (fun i => b i + r * w.1 (Fin.castAdd n i))
              (fun i => w.1 (Fin.natAdd n i)) - ζ).val =
            iVFAdd (rawDot z) (iVFNeg ζ.val) := by
          rw [hdotEq]; rfl
        change ¬ iLe (iRv (iVFAdd (rawDot z) (iVFNeg ζ.val))) iRVOne at hp
        exact (inMax_iff_not_iLe _).mpr (by rwa [hsub])
    rw [heq]
    exact (Q.domain_definable.mono (Set.empty_subset _)).inter hcond

/-- **Lemma 5.11 (a)**: `𝐀_ζ` exists as a bounded object over every base `𝕋 ⊇ 𝕊` containing
`b, r, s, ζ`. -/
private theorem lemma511_a (hc : CanonicalStructure.IsCanonical (M := M))
    (S : PaperBase M) {n : ℕ} (G : MvPolynomial (Fin n) (VF M)) (hG0 : G ≠ 0) (hGS : CoeffsIn S G)
    (b : Fin n → VF M) (r s : VF M) (hs : s ≠ 0)
    (T : PaperBase M) (hST : S.base ≤ T.base) (ζ : VF M)
    (hb : ∀ i, (b i).val ∈ (T.base : Set M)) (hrT : r.val ∈ (T.base : Set M))
    (hsT : s.val ∈ (T.base : Set M)) (hζT : ζ.val ∈ (T.base : Set M)) :
    ∃ W : BddObj hc T (n + n), IsAvg hc G b r s ζ W.1 := by
  obtain ⟨Ds, hDs_arity, hDs_dom, hDs_form, _⟩ :=
    (bernDatum hc S G hG0 hGS).1 T hST b s hs hb hsT
  let U : BddObj hc T (n + n) := bddProduct hc T (mPow hc T n) Ds.obj
  let Pset := avgPhaseSet hc T (a := U.1.arity) b r ζ hb hrT hζT
  let X := U.1.domain.inter Pset
  have hX : X.carrier ⊆ U.1.domain.carrier := Set.inter_subset_left
  let W : BddObj hc T (n + n) := ⟨U.1.restrict X hX, isBounded_restrict hc T U.2 X hX⟩
  refine ⟨W, ?_, ?_, ?_⟩
  · change (mPow hc T n).1.arity + Ds.obj.1.arity = 0
    rw [mPow_arity, hDs_arity]
  · intro p
    change (p ∈ (gammaGroundMixedProductDomain (mPow hc T n).1.domain Ds.obj.1.domain).carrier ∧
        p ∈ Pset.carrier) ↔ _
    rw [mem_gammaGroundMixedProductDomain, mPow_mem, hDs_dom]
    simp only [Function.comp_apply, inO_mul_iff hs]
    change ((∀ i, InMax (p.1 (Fin.castAdd n i))) ∧
      (MvPolynomial.eval (fun i => p.1 (Fin.natAdd n i)) G ≠ 0 ∧
        ∀ i, ((DiamondIntegral.Section2.finiteValue s hs)⁻¹).val ≤ vfValue (p.1 (Fin.natAdd n i)))) ∧
      InMax (dotVF (fun i => b i + r * p.1 (Fin.castAdd n i)) (fun i => p.1 (Fin.natAdd n i)) - ζ) ↔ _
    tauto
  · intro p
    change (gammaGroundFormValue ((mPow hc T n).1.product Ds.obj.1).form ⟨p.val, hX p.property⟩).val = _
    rw [GammaGroundMeasuredVFData.product_form, mPow_form, one_mul, hDs_form]
    rw [productRight_val]
    rfl

end PartA

/-! ## The shear isomorphism on each remainder piece -/

section Shear

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- The shear `(h, y) ↦ (h + (t / (r y_i)) e_i, y)` on `VF^{2n}`. -/
private def shearFun {n : ℕ} (i : Fin n) (r t : VF M) (x : Fin (n + n) → VF M) :
    Fin (n + n) → VF M :=
  x + Pi.single (Fin.castAdd n i) (t * (r * x (Fin.natAdd n i))⁻¹)

private theorem shearFun_castAdd_self {n : ℕ} (i : Fin n) (r t : VF M) (x : Fin (n + n) → VF M) :
    shearFun i r t x (Fin.castAdd n i) =
      x (Fin.castAdd n i) + t * (r * x (Fin.natAdd n i))⁻¹ := by
  simp only [shearFun, Pi.add_apply, Pi.single_eq_same]

private theorem shearFun_of_ne {n : ℕ} (i : Fin n) (r t : VF M) (x : Fin (n + n) → VF M)
    {k : Fin (n + n)} (hk : k ≠ Fin.castAdd n i) :
    shearFun i r t x k = x k := by
  simp only [shearFun, Pi.add_apply, Pi.single_eq_of_ne hk, add_zero]

private theorem shearFun_natAdd {n : ℕ} (i : Fin n) (r t : VF M) (x : Fin (n + n) → VF M)
    (j : Fin n) : shearFun i r t x (Fin.natAdd n j) = x (Fin.natAdd n j) :=
  shearFun_of_ne i r t x (by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
    omega)

private theorem shearFun_comp {n : ℕ} (i : Fin n) (r t u : VF M) (x : Fin (n + n) → VF M) :
    shearFun i r u (shearFun i r t x) = shearFun i r (t + u) x := by
  funext k
  by_cases hk : k = Fin.castAdd n i
  · subst hk
    rw [shearFun_castAdd_self, shearFun_castAdd_self, shearFun_castAdd_self, shearFun_natAdd]
    ring
  · rw [shearFun_of_ne i r u _ hk, shearFun_of_ne i r t _ hk, shearFun_of_ne i r (t + u) _ hk]

private theorem shearFun_zero {n : ℕ} (i : Fin n) (r : VF M) (x : Fin (n + n) → VF M) :
    shearFun i r 0 x = x := by
  funext k
  by_cases hk : k = Fin.castAdd n i
  · subst hk
    rw [shearFun_castAdd_self, zero_mul, add_zero]
  · rw [shearFun_of_ne i r 0 x hk]

private theorem shearFun_dotVF {n : ℕ} (i : Fin n) (b : Fin n → VF M) (r t : VF M)
    (x : Fin (n + n) → VF M) (hry : r * x (Fin.natAdd n i) ≠ 0) :
    dotVF (fun j => b j + r * shearFun i r t x (Fin.castAdd n j))
        (fun j => shearFun i r t x (Fin.natAdd n j)) =
      dotVF (fun j => b j + r * x (Fin.castAdd n j)) (fun j => x (Fin.natAdd n j)) + t := by
  unfold dotVF
  have hterm (j : Fin n) :
      (b j + r * shearFun i r t x (Fin.castAdd n j)) * shearFun i r t x (Fin.natAdd n j) =
        (b j + r * x (Fin.castAdd n j)) * x (Fin.natAdd n j) +
          if j = i then t else 0 := by
    rw [shearFun_natAdd]
    by_cases hji : j = i
    · subst hji
      rw [ite_eq_left rfl, shearFun_castAdd_self]
      have hmul : r * (t * (r * x (Fin.natAdd n j))⁻¹) * x (Fin.natAdd n j) = t := by
        calc
          r * (t * (r * x (Fin.natAdd n j))⁻¹) * x (Fin.natAdd n j)
              = t * ((r * x (Fin.natAdd n j)) * (r * x (Fin.natAdd n j))⁻¹) := by ring
          _ = t * 1 := by rw [mul_inv_cancel₀ hry]
          _ = t := mul_one t
      calc
        (b j + r * (x (Fin.castAdd n j) + t * (r * x (Fin.natAdd n j))⁻¹)) * x (Fin.natAdd n j)
            = (b j + r * x (Fin.castAdd n j)) * x (Fin.natAdd n j) +
                r * (t * (r * x (Fin.natAdd n j))⁻¹) * x (Fin.natAdd n j) := by ring
        _ = (b j + r * x (Fin.castAdd n j)) * x (Fin.natAdd n j) + t := by rw [hmul]
    · rw [ite_eq_right hji, add_zero]
      have hne : Fin.castAdd n j ≠ Fin.castAdd n i := fun h =>
        hji (Fin.ext (by simpa using congrArg Fin.val h))
      rw [shearFun_of_ne i r t x hne]
  calc
    ∑ j : Fin n, (b j + r * shearFun i r t x (Fin.castAdd n j)) * shearFun i r t x (Fin.natAdd n j)
        = ∑ j : Fin n, ((b j + r * x (Fin.castAdd n j)) * x (Fin.natAdd n j) +
            if j = i then t else 0) := Finset.sum_congr rfl fun j _ => hterm j
    _ = (∑ j : Fin n, (b j + r * x (Fin.castAdd n j)) * x (Fin.natAdd n j)) +
          ∑ j : Fin n, (if j = i then t else 0) := Finset.sum_add_distrib
    _ = (∑ j : Fin n, (b j + r * x (Fin.castAdd n j)) * x (Fin.natAdd n j)) + t := by
          rw [Finset.sum_ite_eq' Finset.univ i (fun _ => t), ite_eq_left (Finset.mem_univ i)]

/-- The Jacobian matrix `I + c E_{i, n + i}` of `shearFun i r t` at `a`. -/
private def shearDerivMatrix {n : ℕ} (i : Fin n) (c : VF M) :
    Matrix (Fin (n + n)) (Fin (n + n)) (VF M) :=
  (1 : Matrix (Fin (n + n)) (Fin (n + n)) (VF M)) +
    Matrix.of fun p q => if p = Fin.castAdd n i ∧ q = Fin.natAdd n i then c else 0

private theorem shearDerivMatrix_det {n : ℕ} (i : Fin n) (c : VF M) :
    (shearDerivMatrix i c).det = 1 := by
  have htri : (shearDerivMatrix i c).BlockTriangular id := by
    intro p q hpq
    change (1 : Matrix (Fin (n + n)) (Fin (n + n)) (VF M)) p q +
        (if p = Fin.castAdd n i ∧ q = Fin.natAdd n i then c else 0) = 0
    have hne : p ≠ q := ne_of_gt hpq
    have h1 : (1 : Matrix (Fin (n + n)) (Fin (n + n)) (VF M)) p q = 0 := Matrix.one_apply_ne hne
    have h2 : ¬ (p = Fin.castAdd n i ∧ q = Fin.natAdd n i) := by
      rintro ⟨rfl, rfl⟩
      have hv : (Fin.natAdd n i).val < (Fin.castAdd n i).val := hpq
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
      omega
    rw [h1, ite_eq_right h2, add_zero]
  rw [Matrix.det_of_isUpperTriangular htri]
  apply Finset.prod_eq_one
  intro p _
  change (1 : Matrix (Fin (n + n)) (Fin (n + n)) (VF M)) p p +
      (if p = Fin.castAdd n i ∧ p = Fin.natAdd n i then c else 0) = 1
  have h2 : ¬ (p = Fin.castAdd n i ∧ p = Fin.natAdd n i) := by
    rintro ⟨h1, h2⟩
    have hv := congrArg Fin.val (h1.symm.trans h2)
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    omega
  rw [Matrix.one_apply_eq, ite_eq_right h2, add_zero]

private theorem shearDerivMatrix_mulVec {n : ℕ} (i : Fin n) (c : VF M) (h : Fin (n + n) → VF M)
    (k : Fin (n + n)) :
    (Matrix.toLin' (shearDerivMatrix i c) h) k =
      h k + if k = Fin.castAdd n i then c * h (Fin.natAdd n i) else 0 := by
  change (shearDerivMatrix i c).mulVec h k = _
  simp only [Matrix.mulVec, dotProduct, shearDerivMatrix, Matrix.add_apply, Matrix.of_apply,
    add_mul, Finset.sum_add_distrib]
  have h1 : ∑ j : Fin (n + n), (1 : Matrix (Fin (n + n)) (Fin (n + n)) (VF M)) k j * h j = h k :=
    congrFun (Matrix.one_mulVec h) k
  rw [h1]
  congr 1
  by_cases hk : k = Fin.castAdd n i
  · subst hk
    rw [ite_eq_left rfl]
    calc
      ∑ j : Fin (n + n), (if Fin.castAdd n i = Fin.castAdd n i ∧ j = Fin.natAdd n i then c else 0) * h j
          = ∑ j : Fin (n + n), if j = Fin.natAdd n i then c * h j else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hj : j = Fin.natAdd n i
            · rw [ite_eq_left ⟨rfl, hj⟩, ite_eq_left hj]
            · rw [ite_eq_right (fun h => hj h.2), ite_eq_right hj, zero_mul]
      _ = c * h (Fin.natAdd n i) := by
            rw [Finset.sum_ite_eq' Finset.univ (Fin.natAdd n i) (fun j => c * h j),
              ite_eq_left (Finset.mem_univ _)]
  · rw [ite_eq_right hk]
    apply Finset.sum_eq_zero
    intro j _
    rw [ite_eq_right (fun h => hk h.1), zero_mul]

/-- The valued-field derivative of `shearFun i r t` at any point `a` with `a_{n+i} ≠ 0` is
`Matrix.toLin' (shearDerivMatrix i (-t * (r * a_{n+i}^2)⁻¹))`. -/
private theorem hasVFDerivativeAt_shearFun {n : ℕ} (i : Fin n) {r : VF M} (hr : r ≠ 0) (t : VF M)
    (a : Fin (n + n) → VF M) (hy0 : a (Fin.natAdd n i) ≠ 0) :
    HasVFDerivativeAt (shearFun i r t) a
      (Matrix.toLin' (shearDerivMatrix i (-(t * (r * a (Fin.natAdd n i) ^ 2)⁻¹)))) := by
  let y₀ := a (Fin.natAdd n i)
  let c := -(t * (r * y₀ ^ 2)⁻¹)
  apply hasVFDerivativeAt_of_components
  intro k ε
  by_cases hk : k = Fin.castAdd n i
  · subst hk
    by_cases ht0 : t = 0
    · refine ⟨1, fun h hn _ => ?_⟩
      have hzero : shearFun i r t (a + h) (Fin.castAdd n i) - shearFun i r t a (Fin.castAdd n i) -
          (Matrix.toLin' (shearDerivMatrix i c) h) (Fin.castAdd n i) = 0 := by
        rw [shearFun_castAdd_self, shearFun_castAdd_self, shearDerivMatrix_mulVec, ite_eq_left rfl]
        dsimp only [c]
        rw [ht0]
        simp only [Pi.add_apply, zero_mul, add_zero, neg_zero]
        ring
      rw [hzero, map_zero]
      exact value_lt_infinity (mul_ne_zero (finiteValue_ne_zero ε) (vfTupleValue_ne_zero hn))
    · have hcoef_ne : t * (r * y₀ ^ 3)⁻¹ ≠ 0 :=
        mul_ne_zero ht0 (inv_ne_zero (mul_ne_zero hr (pow_ne_zero 3 hy0)))
      let γy := DiamondIntegral.Section2.finiteValue y₀ hy0
      let γc := DiamondIntegral.Section2.finiteValue (t * (r * y₀ ^ 3)⁻¹) hcoef_ne
      refine ⟨max γy (ε * γc⁻¹), fun h hn hh => ?_⟩
      let dy := h (Fin.natAdd n i)
      have hdy_ge : vfTupleValue h ≤ Values.vfValueHom dy :=
        vfTupleValue_le_component h (Fin.natAdd n i)
      have hy_lt : vfValue y₀ < vfValue dy :=
        lt_of_lt_of_le (lt_of_le_of_lt (show γy.val ≤ (max γy (ε * γc⁻¹)).val from le_max_left _ _) hh)
          hdy_ge
      have hsum_val : vfValue (y₀ + dy) = vfValue y₀ := vfValue_add_eq_left_of_lt hy_lt
      have hsum_ne : y₀ + dy ≠ 0 := by
        intro h0
        have hinf : vfValue y₀ = Values.infinity (M := M) := by
          rw [← hsum_val, h0, vfValue_zero]
        exact hy0 ((DiamondIntegral.Section2.vfValue_eq_infinity_iff y₀).mp hinf)
      have hrem : shearFun i r t (a + h) (Fin.castAdd n i) - shearFun i r t a (Fin.castAdd n i) -
          (Matrix.toLin' (shearDerivMatrix i c) h) (Fin.castAdd n i) =
          t * (r * y₀ ^ 2 * (y₀ + dy))⁻¹ * dy ^ 2 := by
        rw [shearFun_castAdd_self, shearFun_castAdd_self, shearDerivMatrix_mulVec, ite_eq_left rfl]
        change (a (Fin.castAdd n i) + h (Fin.castAdd n i) + t * (r * (y₀ + dy))⁻¹) -
          (a (Fin.castAdd n i) + t * (r * y₀)⁻¹) - (h (Fin.castAdd n i) + c * dy) = _
        dsimp only [c]
        have hry0 : r * y₀ ≠ 0 := mul_ne_zero hr hy0
        have hry1 : r * (y₀ + dy) ≠ 0 := mul_ne_zero hr hsum_ne
        have hry2 : r * y₀ ^ 2 ≠ 0 := mul_ne_zero hr (pow_ne_zero 2 hy0)
        have hry3 : r * y₀ ^ 2 * (y₀ + dy) ≠ 0 := mul_ne_zero hry2 hsum_ne
        apply mul_right_cancel₀ hry3
        have ht1 : (t * (r * (y₀ + dy))⁻¹) * (r * y₀ ^ 2 * (y₀ + dy)) = t * y₀ ^ 2 := by
          calc
            (t * (r * (y₀ + dy))⁻¹) * (r * y₀ ^ 2 * (y₀ + dy))
                = t * y₀ ^ 2 * ((r * (y₀ + dy))⁻¹ * (r * (y₀ + dy))) := by ring
            _ = t * y₀ ^ 2 * 1 := by rw [inv_mul_cancel₀ hry1]
            _ = t * y₀ ^ 2 := mul_one _
        have ht2 : (t * (r * y₀)⁻¹) * (r * y₀ ^ 2 * (y₀ + dy)) = t * y₀ * (y₀ + dy) := by
          calc
            (t * (r * y₀)⁻¹) * (r * y₀ ^ 2 * (y₀ + dy))
                = t * y₀ * (y₀ + dy) * ((r * y₀)⁻¹ * (r * y₀)) := by ring
            _ = t * y₀ * (y₀ + dy) * 1 := by rw [inv_mul_cancel₀ hry0]
            _ = t * y₀ * (y₀ + dy) := mul_one _
        have ht3 : (t * (r * y₀ ^ 2)⁻¹ * dy) * (r * y₀ ^ 2 * (y₀ + dy)) = t * dy * (y₀ + dy) := by
          calc
            (t * (r * y₀ ^ 2)⁻¹ * dy) * (r * y₀ ^ 2 * (y₀ + dy))
                = t * dy * (y₀ + dy) * ((r * y₀ ^ 2)⁻¹ * (r * y₀ ^ 2)) := by ring
            _ = t * dy * (y₀ + dy) * 1 := by rw [inv_mul_cancel₀ hry2]
            _ = t * dy * (y₀ + dy) := mul_one _
        have ht4 : (t * (r * y₀ ^ 2 * (y₀ + dy))⁻¹ * dy ^ 2) * (r * y₀ ^ 2 * (y₀ + dy)) = t * dy ^ 2 := by
          calc
            (t * (r * y₀ ^ 2 * (y₀ + dy))⁻¹ * dy ^ 2) * (r * y₀ ^ 2 * (y₀ + dy))
                = t * dy ^ 2 * ((r * y₀ ^ 2 * (y₀ + dy))⁻¹ * (r * y₀ ^ 2 * (y₀ + dy))) := by ring
            _ = t * dy ^ 2 * 1 := by rw [inv_mul_cancel₀ hry3]
            _ = t * dy ^ 2 := mul_one _
        calc
          (a (Fin.castAdd n i) + h (Fin.castAdd n i) + t * (r * (y₀ + dy))⁻¹ -
              (a (Fin.castAdd n i) + t * (r * y₀)⁻¹) -
              (h (Fin.castAdd n i) + -(t * (r * y₀ ^ 2)⁻¹) * dy)) * (r * y₀ ^ 2 * (y₀ + dy))
              = (t * (r * (y₀ + dy))⁻¹) * (r * y₀ ^ 2 * (y₀ + dy)) -
                  (t * (r * y₀)⁻¹) * (r * y₀ ^ 2 * (y₀ + dy)) +
                  (t * (r * y₀ ^ 2)⁻¹ * dy) * (r * y₀ ^ 2 * (y₀ + dy)) := by ring
          _ = t * y₀ ^ 2 - t * y₀ * (y₀ + dy) + t * dy * (y₀ + dy) := by rw [ht1, ht2, ht3]
          _ = t * dy ^ 2 := by ring
          _ = (t * (r * y₀ ^ 2 * (y₀ + dy))⁻¹ * dy ^ 2) * (r * y₀ ^ 2 * (y₀ + dy)) := ht4.symm
      rw [hrem]
      have hval_inv_eq : vfValue (r * y₀ ^ 2 * (y₀ + dy))⁻¹ = vfValue (r * y₀ ^ 3)⁻¹ := by
        have hden : vfValue (r * y₀ ^ 2 * (y₀ + dy)) = vfValue (r * y₀ ^ 3) := by
          rw [vfValue_mul, vfValue_mul, hsum_val, show y₀ ^ 3 = y₀ ^ 2 * y₀ by ring,
            vfValue_mul, vfValue_mul, ← mul_assoc]
        have hne1 : r * y₀ ^ 2 * (y₀ + dy) ≠ 0 :=
          mul_ne_zero (mul_ne_zero hr (pow_ne_zero 2 hy0)) hsum_ne
        have hne2 : r * y₀ ^ 3 ≠ 0 := mul_ne_zero hr (pow_ne_zero 3 hy0)
        rw [vfValue_inv_of_ne_zero hne1, vfValue_inv_of_ne_zero hne2]
        congr 2
        exact Subtype.ext hden
      have hval_rem : Values.vfValueHom (t * (r * y₀ ^ 2 * (y₀ + dy))⁻¹ * dy ^ 2) =
          γc.val * (Values.vfValueHom dy * Values.vfValueHom dy) := by
        change vfValue (t * (r * y₀ ^ 2 * (y₀ + dy))⁻¹ * dy ^ 2) = _
        calc
          vfValue (t * (r * y₀ ^ 2 * (y₀ + dy))⁻¹ * dy ^ 2)
              = (vfValue t * vfValue (r * y₀ ^ 2 * (y₀ + dy))⁻¹) * vfValue (dy ^ 2) := by
                rw [vfValue_mul, vfValue_mul]
          _ = (vfValue t * vfValue (r * y₀ ^ 3)⁻¹) * (vfValue dy * vfValue dy) := by
                rw [hval_inv_eq, sq, vfValue_mul]
          _ = vfValue (t * (r * y₀ ^ 3)⁻¹) * (vfValue dy * vfValue dy) := by
                rw [← vfValue_mul]
          _ = γc.val * (Values.vfValueHom dy * Values.vfValueHom dy) := rfl
      rw [hval_rem]
      have hε_lt : (ε * γc⁻¹).val < vfTupleValue h :=
        lt_of_le_of_lt (show (ε * γc⁻¹).val ≤ (max γy (ε * γc⁻¹)).val from le_max_right _ _) hh
      have hε_mul : ε.val < γc.val * vfTupleValue h := by
        have hmul : γc.val * (ε * γc⁻¹).val < γc.val * vfTupleValue h :=
          lt_of_le_of_ne (mul_le_mul' le_rfl hε_lt.le)
            (fun he => hε_lt.ne (mul_left_cancel₀ (finiteValue_ne_zero γc) he))
        have hcancel : γc.val * (ε * γc⁻¹).val = ε.val := by
          rw [← Values.gamma_val_mul, mul_comm γc, inv_mul_cancel_right]
        rwa [hcancel] at hmul
      have hlt2 : ε.val * vfTupleValue h < (γc.val * vfTupleValue h) * vfTupleValue h :=
        lt_of_le_of_ne (mul_le_mul' hε_mul.le le_rfl)
          (fun he => hε_mul.ne (mul_right_cancel₀ (vfTupleValue_ne_zero hn) he))
      have hle2 : (γc.val * vfTupleValue h) * vfTupleValue h ≤
          γc.val * (Values.vfValueHom dy * Values.vfValueHom dy) := by
        rw [mul_assoc]
        exact mul_le_mul' le_rfl (mul_le_mul' hdy_ge hdy_ge)
      exact lt_of_lt_of_le hlt2 hle2
  · refine ⟨1, fun h hn _ => ?_⟩
    have hzero : shearFun i r t (a + h) k - shearFun i r t a k -
        (Matrix.toLin' (shearDerivMatrix i c) h) k = 0 := by
      rw [shearFun_of_ne i r t (a + h) hk, shearFun_of_ne i r t a hk,
        shearDerivMatrix_mulVec, ite_eq_right hk, add_zero]
      simp only [Pi.add_apply]
      ring
    rw [hzero, map_zero]
    exact value_lt_infinity (mul_ne_zero (finiteValue_ne_zero ε) (vfTupleValue_ne_zero hn))

/-- The definable map induced by `shearFun i r t` between definable subsets `A, B` of
`rawMixedSpace (n + n) 0`, assuming `r * y_i ≠ 0` on `A` and `shearFun i r t` maps `A` into `B`. -/
private def shearMap (hc : CanonicalStructure.IsCanonical (M := M)) (T : PaperBase M)
    {n : ℕ} (i : Fin n) (r t : VF M)
    (hrT : r.val ∈ (T.base : Set M)) (htT : t.val ∈ (T.base : Set M))
    (A B : GammaGroundDefSet hc T.toGammaGroundContext.base (rawMixedSpace (M := M) (n + n) 0))
    (hnz : ∀ p : A, r * p.val.1 (Fin.natAdd n i) ≠ 0)
    (hmaps : ∀ p : A, (shearFun i r t p.val.1, Fin.elim0) ∈ B.carrier) :
    GammaGroundMap A B where
  toFun p := ⟨(shearFun i r t p.val.1, Fin.elim0), hmaps p⟩
  graph_definable := by
    let P := rawMixedSpace (M := M) (n + n) 0
    have hA : GammaGroundDefinable hc T.toGammaGroundContext.base (P.prod P)
        {z | z.1 ∈ A.carrier} :=
      A.definable.preimage (universalProductFst P P T.base)
    let RelEq : Set (P.prod P).Carrier :=
      {z | ∀ k : Fin (n + n),
        if k = Fin.castAdd n i then
          (z.2.1 k - z.1.1 k) * (r * z.1.1 (Fin.natAdd n i)) = t
        else z.2.1 k = z.1.1 k}
    have hRel : GammaGroundDefinable hc T.toGammaGroundContext.base (P.prod P) RelEq := by
      refine (gammaGroundDefinable_iff_real T).mpr ?_
      change (T.base : Set M).Definable LRV ((P.prod P).preimage RelEq)
      let cond (k : Fin (n + n)) : Set ((P.prod P).Index → M) :=
        if k = Fin.castAdd n i then
          {z | iVFMul (iVFAdd (z (Sum.inr (Sum.inl k))) (iVFNeg (z (Sum.inl (Sum.inl k)))))
            (iVFMul r.val (z (Sum.inl (Sum.inl (Fin.natAdd n i))))) = t.val}
        else
          {z | z (Sum.inr (Sum.inl k)) = z (Sum.inl (Sum.inl k))}
      have hcond (k : Fin (n + n)) : (T.base : Set M).Definable LRV (cond k) := by
        dsimp only [cond]
        by_cases hk : k = Fin.castAdd n i
        · rw [ite_eq_left hk]
          exact (definableFun_vfMul
            (definableFun_vfAdd (Set.DefinableFun.proj LRV)
              (definableFun_vfNeg (Set.DefinableFun.proj LRV)))
            (definableFun_vfMul (definableFun_const_mem hrT)
              (Set.DefinableFun.proj LRV))).ofPred_eq (definableFun_const_mem htT)
        · rw [ite_eq_right hk]
          exact (Set.DefinableFun.proj LRV).ofPred_eq (Set.DefinableFun.proj LRV)
      have hall : (T.base : Set M).Definable LRV (⋂ k : Fin (n + n), cond k) :=
        Set.definable_iInter_of_finite hcond
      have heq : (P.prod P).preimage RelEq = (P.prod P).domain ∩ (⋂ k : Fin (n + n), cond k) := by
        ext z
        constructor
        · rintro ⟨hz, hrel⟩
          refine ⟨hz, Set.mem_iInter.mpr fun k => ?_⟩
          let w := (P.prod P).decode ⟨z, hz⟩
          have hw1 (l : Fin (n + n)) : (w.1.1 l).val = z (Sum.inl (Sum.inl l)) :=
            congrFun (mixedValues_decode ⟨z ∘ Sum.inl, hz.1⟩) (Sum.inl l)
          have hw2 (l : Fin (n + n)) : (w.2.1 l).val = z (Sum.inr (Sum.inl l)) :=
            congrFun (mixedValues_decode ⟨z ∘ Sum.inr, hz.2⟩) (Sum.inl l)
          have hk_rel := hrel k
          dsimp only [cond]
          by_cases hk : k = Fin.castAdd n i
          · rw [ite_eq_left hk] at hk_rel ⊢
            have hval := congrArg Subtype.val hk_rel
            change iVFMul (iVFAdd (w.2.1 k).val (iVFNeg (w.1.1 k).val))
              (iVFMul r.val (w.1.1 (Fin.natAdd n i)).val) = t.val at hval
            rwa [hw1 k, hw2 k, hw1 (Fin.natAdd n i)] at hval
          · rw [ite_eq_right hk] at hk_rel ⊢
            have hval := congrArg Subtype.val hk_rel
            rwa [hw1 k, hw2 k] at hval
        · rintro ⟨hz, hall_mem⟩
          refine ⟨hz, fun k => ?_⟩
          let w := (P.prod P).decode ⟨z, hz⟩
          have hw1 (l : Fin (n + n)) : (w.1.1 l).val = z (Sum.inl (Sum.inl l)) :=
            congrFun (mixedValues_decode ⟨z ∘ Sum.inl, hz.1⟩) (Sum.inl l)
          have hw2 (l : Fin (n + n)) : (w.2.1 l).val = z (Sum.inr (Sum.inl l)) :=
            congrFun (mixedValues_decode ⟨z ∘ Sum.inr, hz.2⟩) (Sum.inl l)
          have hck := Set.mem_iInter.mp hall_mem k
          dsimp only [cond] at hck
          by_cases hk : k = Fin.castAdd n i
          · rw [ite_eq_left hk] at hck ⊢
            apply Subtype.ext
            change iVFMul (iVFAdd (w.2.1 k).val (iVFNeg (w.1.1 k).val))
              (iVFMul r.val (w.1.1 (Fin.natAdd n i)).val) = t.val
            rw [hw1 k, hw2 k, hw1 (Fin.natAdd n i)]
            exact hck
          · rw [ite_eq_right hk] at hck ⊢
            apply Subtype.ext
            change (w.2.1 k).val = (w.1.1 k).val
            rw [hw1 k, hw2 k]
            exact hck
      rw [heq]
      exact ((P.prod P).domain_definable.mono (Set.empty_subset _)).inter hall
    apply (hA.inter hRel).congr
    intro z
    constructor
    · rintro ⟨hzA, hzRel⟩
      let a : A := ⟨z.1, hzA⟩
      refine ⟨a, rfl, ?_⟩
      refine Prod.ext (funext fun k => ?_) (Subsingleton.elim _ _)
      dsimp only
      have hk_rel := hzRel k
      by_cases hk : k = Fin.castAdd n i
      · subst hk
        rw [ite_eq_left rfl] at hk_rel
        rw [shearFun_castAdd_self]
        have hry : r * z.1.1 (Fin.natAdd n i) ≠ 0 := hnz a
        have hsub : z.2.1 (Fin.castAdd n i) - z.1.1 (Fin.castAdd n i) =
            t * (r * z.1.1 (Fin.natAdd n i))⁻¹ := by
          calc
            z.2.1 (Fin.castAdd n i) - z.1.1 (Fin.castAdd n i)
                = ((z.2.1 (Fin.castAdd n i) - z.1.1 (Fin.castAdd n i)) *
                    (r * z.1.1 (Fin.natAdd n i))) * (r * z.1.1 (Fin.natAdd n i))⁻¹ := by
                  rw [mul_inv_cancel_right₀ hry]
            _ = t * (r * z.1.1 (Fin.natAdd n i))⁻¹ := by rw [hk_rel]
        rw [← hsub]
        ring
      · rw [ite_eq_right hk] at hk_rel
        rw [shearFun_of_ne i r t z.1.1 hk]
        exact hk_rel.symm
    · rintro ⟨a, ha1, ha2⟩
      refine ⟨show z.1 ∈ A.carrier from ha1 ▸ a.property, fun k => ?_⟩
      rw [← ha1, ← ha2]
      dsimp only
      by_cases hk : k = Fin.castAdd n i
      · subst hk
        rw [ite_eq_left rfl, shearFun_castAdd_self]
        have hry : r * a.val.1 (Fin.natAdd n i) ≠ 0 := hnz a
        calc
          (a.val.1 (Fin.castAdd n i) + t * (r * a.val.1 (Fin.natAdd n i))⁻¹ -
              a.val.1 (Fin.castAdd n i)) * (r * a.val.1 (Fin.natAdd n i))
              = t * ((r * a.val.1 (Fin.natAdd n i))⁻¹ * (r * a.val.1 (Fin.natAdd n i))) := by ring
          _ = t * 1 := by rw [inv_mul_cancel₀ hry]
          _ = t := mul_one t
      · rw [ite_eq_right hk, shearFun_of_ne i r t a.val.1 hk]

/-- The shear map between two `arity = 0` bounded objects of dimension `2n` is a `BddIso` when
it preserves the domain (both ways) and the form depends only on `y`. -/
private theorem shear_bddIso {hc : CanonicalStructure.IsCanonical (M := M)}
    [CharZero (VF M)] {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
    (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    (T : PaperBase M) {n : ℕ} (i : Fin n) {r : VF M} (hr : r ≠ 0) (t : VF M)
    (hrT : r.val ∈ (T.base : Set M)) (htT : t.val ∈ (T.base : Set M))
    (U V : BddObj hc T (n + n)) (hU0 : U.1.arity = 0) (hV0 : V.1.arity = 0)
    (hnzU : ∀ p : U.1.domain, r * p.val.1 (Fin.natAdd n i) ≠ 0)
    (hnzV : ∀ q : V.1.domain, r * q.val.1 (Fin.natAdd n i) ≠ 0)
    (hUV : ∀ (p : U.1.domain) (tv : Fin V.1.arity → CanonicalRV.RVSort M),
      (shearFun i r t p.val.1, tv) ∈ V.1.domain.carrier)
    (hVU : ∀ (q : V.1.domain) (tu : Fin U.1.arity → CanonicalRV.RVSort M),
      (shearFun i r (-t) q.val.1, tu) ∈ U.1.domain.carrier)
    (hform : ∀ (p : U.1.domain) (q : V.1.domain),
      (∀ j, q.val.1 (Fin.natAdd n j) = p.val.1 (Fin.natAdd n j)) →
      (gammaGroundFormValue U.1.form p).val = (gammaGroundFormValue V.1.form q).val) :
    BddIso hc hv T U V := by
  rcases U with ⟨⟨aU, domU, finU, formU⟩, hBddU⟩
  rcases V with ⟨⟨aV, domV, finV, formV⟩, hBddV⟩
  dsimp only at hU0 hV0 hnzU hnzV hUV hVU hform
  subst hU0
  subst hV0
  let f : GammaGroundMap domU domV :=
    shearMap hc T i r t hrT htT domU domV hnzU (fun p => hUV p Fin.elim0)
  let g : GammaGroundMap domV domU :=
    shearMap hc T i r (-t) hrT (vf_neg_mem_base T htT) domV domU hnzV (fun q => hVU q Fin.elim0)
  have hbij : Function.Bijective f := by
    refine Function.bijective_iff_has_inverse.mpr ⟨g, fun p => ?_, fun q => ?_⟩
    · apply Subtype.ext
      refine Prod.ext ?_ (Subsingleton.elim _ _)
      change shearFun i r (-t) (shearFun i r t p.val.1) = p.val.1
      rw [shearFun_comp, add_neg_cancel, shearFun_zero]
    · apply Subtype.ext
      refine Prod.ext ?_ (Subsingleton.elim _ _)
      change shearFun i r t (shearFun i r (-t) q.val.1) = q.val.1
      rw [shearFun_comp, neg_add_cancel, shearFun_zero]
  let ctx := T.toGammaGroundContext
  let U0 : Obj hc T (n + n) := ⟨0, domU, finU, formU⟩
  let V0 : Obj hc T (n + n) := ⟨0, domV, finV, formV⟩
  let e0 : GammaGroundEssentialVFMap U0.domain V0.domain :=
    gammaEssentialOfBijection (show GammaGroundBijection domU domV from ⟨f, hbij⟩)
  have hpres : e0.PreservesGeneric Values.vfValueHom
      (gammaGroundMeasuredVFWeight U0) (gammaGroundMeasuredVFWeight V0) := by
    intro p hp
    obtain ⟨_, _, ⟨ρ, hρ⟩, _⟩ := gammaGround_differentiable_of_independent
      ctx.uncountable.le ctx.saturated ctx.small_real hv (GammaGroundMap.id U0.domain) p hp
    have hchart : IsVFChartAt f p (shearFun i r t) := by
      refine ⟨ρ, fun x hx => ?_⟩
      obtain ⟨hxU, _⟩ := hρ x hx
      exact ⟨hxU, Prod.ext rfl (Subsingleton.elim _ _)⟩
    have hy0 : p.val.1 (Fin.natAdd n i) ≠ 0 := right_ne_zero_of_mul (hnzU p)
    have hder := hasVFDerivativeAt_shearFun i hr t p.val.1 hy0
    refine ⟨1, ⟨shearFun i r t, hchart, ?_⟩, ?_⟩
    · have hj := hder.hasJacobianAt
      rw [LinearMap.toMatrix'_toLin', shearDerivMatrix_det] at hj
      exact hj
    · simp only [map_one, mul_one]
      exact hform p (f p) (fun j => shearFun_natAdd i r t p.val.1 j)
  exact ⟨gammaMeasuredHomOfGenericEssential ctx.uncountable.le ctx.saturated ctx.small_real hv
    e0 hpres⟩

end Shear

/-! ## Part (b): scissor decomposition and identity in `K^b μVF[2n]` -/

section PartB

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- The definable set `{p | InO (r * p.1 (Fin.natAdd n i))}` in `rawMixedSpace (n + n) a`. -/
private def coordInOSet (hc : CanonicalStructure.IsCanonical (M := M)) (T : PaperBase M)
    {n a : ℕ} (r : VF M) (hrT : r.val ∈ (T.base : Set M)) (i : Fin n) :
    GammaGroundDefSet hc T.toGammaGroundContext.base (rawMixedSpace (M := M) (n + n) a) where
  carrier := {p | InO (r * p.1 (Fin.natAdd n i))}
  definable := by
    refine (gammaGroundDefinable_iff_real T).mpr ?_
    let Q := rawMixedSpace (M := M) (n + n) a
    change (T.base : Set M).Definable LRV (Q.preimage _)
    have hcond : (T.base : Set M).Definable LRV
        {z : Q.Index → M | iLe iRVOne (iRv (iVFMul r.val (z (Sum.inl (Fin.natAdd n i)))))} :=
      definable_rvLe (definableFun_rvOne (T.base : Set M))
        (definableFun_rvMap (definableFun_vfMul (definableFun_const_mem hrT)
          (Set.DefinableFun.proj LRV)))
    have heq : Q.preimage {p | InO (r * p.1 (Fin.natAdd n i))} =
        Q.domain ∩ {z : Q.Index → M |
          iLe iRVOne (iRv (iVFMul r.val (z (Sum.inl (Fin.natAdd n i)))))} := by
      ext z
      constructor
      · rintro ⟨hz, hp⟩
        refine ⟨hz, ?_⟩
        have hy : ((Q.decode ⟨z, hz⟩).1 (Fin.natAdd n i)).val = z (Sum.inl (Fin.natAdd n i)) :=
          congrFun (mixedValues_decode ⟨z, hz⟩) (Sum.inl (Fin.natAdd n i))
        have hmul : (r * (Q.decode ⟨z, hz⟩).1 (Fin.natAdd n i)).val =
            iVFMul r.val (z (Sum.inl (Fin.natAdd n i))) := by
          rw [← hy]; rfl
        change iLe iRVOne (iRv (iVFMul r.val (z (Sum.inl (Fin.natAdd n i)))))
        rw [← hmul]
        exact (inO_iff_iLe _).mp hp
      · rintro ⟨hz, hp⟩
        refine ⟨hz, ?_⟩
        have hy : ((Q.decode ⟨z, hz⟩).1 (Fin.natAdd n i)).val = z (Sum.inl (Fin.natAdd n i)) :=
          congrFun (mixedValues_decode ⟨z, hz⟩) (Sum.inl (Fin.natAdd n i))
        have hmul : (r * (Q.decode ⟨z, hz⟩).1 (Fin.natAdd n i)).val =
            iVFMul r.val (z (Sum.inl (Fin.natAdd n i))) := by
          rw [← hy]; rfl
        change iLe iRVOne (iRv (iVFMul r.val (z (Sum.inl (Fin.natAdd n i))))) at hp
        exact (inO_iff_iLe _).mpr (by rwa [hmul])
    rw [heq]
    exact (Q.domain_definable.mono (Set.empty_subset _)).inter hcond

/-- Recursive prefix intersection of `A.1.domain` with `{r * y_j ∈ 𝒪}` for all `j < m`. -/
private def prefixObj (hc : CanonicalStructure.IsCanonical (M := M)) (T : PaperBase M)
    {n : ℕ} (r : VF M) (hrT : r.val ∈ (T.base : Set M)) (A : BddObj hc T (n + n)) :
    (m : ℕ) → m ≤ n → BddObj hc T (n + n)
  | 0, _ => A
  | m + 1, hm =>
    let prev := prefixObj hc T r hrT A m (Nat.le_of_succ_le hm)
    let C := coordInOSet hc T (a := prev.1.arity) r hrT ⟨m, hm⟩
    let X := prev.1.domain.inter C
    ⟨prev.1.restrict X Set.inter_subset_left,
      isBounded_restrict hc T prev.2 X Set.inter_subset_left⟩

private theorem prefixObj_arity (hc : CanonicalStructure.IsCanonical (M := M)) (T : PaperBase M)
    {n : ℕ} (r : VF M) (hrT : r.val ∈ (T.base : Set M)) (A : BddObj hc T (n + n))
    (m : ℕ) (hm : m ≤ n) :
    (prefixObj hc T r hrT A m hm).1.arity = A.1.arity := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih (Nat.le_of_succ_le hm)

private theorem prefixObj_mem_of_isAvg (hc : CanonicalStructure.IsCanonical (M := M)) (T : PaperBase M)
    {n : ℕ} (G : MvPolynomial (Fin n) (VF M)) (b : Fin n → VF M) (r s ζ : VF M)
    (hrT : r.val ∈ (T.base : Set M)) (A : BddObj hc T (n + n)) (hA : IsAvg hc G b r s ζ A.1)
    (m : ℕ) (hm : m ≤ n)
    (p : (rawMixedSpace (M := M) (n + n) (prefixObj hc T r hrT A m hm).1.arity).Carrier) :
    p ∈ (prefixObj hc T r hrT A m hm).1.domain.carrier ↔
      ((∀ j, InMax (p.1 (Fin.castAdd n j))) ∧
       MvPolynomial.eval (fun j => p.1 (Fin.natAdd n j)) G ≠ 0 ∧
       (∀ j, InO (s * p.1 (Fin.natAdd n j))) ∧
       InMax (dotVF (fun j => b j + r * p.1 (Fin.castAdd n j))
         (fun j => p.1 (Fin.natAdd n j)) - ζ) ∧
       ∀ j : Fin n, j.val < m → InO (r * p.1 (Fin.natAdd n j))) := by
  induction m with
  | zero =>
    change p ∈ A.1.domain.carrier ↔ _
    rw [hA.2.1 p]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, h3, h4, fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
    · rintro ⟨h1, h2, h3, h4, _⟩
      exact ⟨h1, h2, h3, h4⟩
  | succ m ih =>
    change (p ∈ (prefixObj hc T r hrT A m (Nat.le_of_succ_le hm)).1.domain.carrier ∧
        InO (r * p.1 (Fin.natAdd n ⟨m, hm⟩))) ↔ _
    rw [ih (Nat.le_of_succ_le hm) p]
    constructor
    · rintro ⟨⟨h1, h2, h3, h4, hlt⟩, hm_in⟩
      refine ⟨h1, h2, h3, h4, fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt' | heq
      · exact hlt j hlt'
      · have hj' : j = ⟨m, hm⟩ := Fin.ext heq
        rw [hj']
        exact hm_in
    · rintro ⟨h1, h2, h3, h4, hall⟩
      exact ⟨⟨h1, h2, h3, h4, fun j hj => hall j (Nat.lt_succ_of_lt hj)⟩,
        hall ⟨m, hm⟩ (Nat.lt_succ_self m)⟩

private theorem prefixObj_form_val (hc : CanonicalStructure.IsCanonical (M := M)) (T : PaperBase M)
    {n : ℕ} (G : MvPolynomial (Fin n) (VF M))
    (r : VF M) (hrT : r.val ∈ (T.base : Set M)) (A : BddObj hc T (n + n))
    (hformA : ∀ q : A.1.domain, (gammaGroundFormValue A.1.form q).val =
      vfValue (MvPolynomial.eval (fun j => q.val.1 (Fin.natAdd n j)) G))
    (m : ℕ) (hm : m ≤ n) (p : (prefixObj hc T r hrT A m hm).1.domain) :
    (gammaGroundFormValue (prefixObj hc T r hrT A m hm).1.form p).val =
      vfValue (MvPolynomial.eval (fun j => p.val.1 (Fin.natAdd n j)) G) := by
  induction m with
  | zero => exact hformA p
  | succ m ih =>
    exact ih (Nat.le_of_succ_le hm) ⟨p.val, p.property.1⟩

/-- **Lemma 5.11 (b)**: the Grothendieck-group identity in `K^b μVF[2n]_{𝕊⟨b,r,s,c,t⟩}`. -/
private theorem lemma511_b (hc : CanonicalStructure.IsCanonical (M := M))
    [CharZero (VF M)] {G_val : Type} [LinearOrderedCommGroupWithZero G_val] [Valued (VF M) G_val]
    (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    (S : PaperBase M) {n : ℕ} (G : MvPolynomial (Fin n) (VF M))
    (b : Fin n → VF M) (r s : VF M) (hr : r ≠ 0) (hrs : vfValue r ≤ vfValue s)
    (c t : VF M) (ht : InO t) :
    let T := ext hc S (Fin.append b ![r, s, c, t])
    ∀ (Ac Act : BddObj hc T (n + n)) (D : ExpDatum hc T n) (Wc Wct : BddObj hc T n),
      IsAvg hc G b r s c Ac.1 → IsAvg hc G b r s (c + t) Act.1 →
      IsBernD hc G b (DiamondIntegral.Section2.finiteValue r hr) D →
      IsShift (le_refl _) D c Wc.1 → IsShift (le_refl _) D (c + t) Wct.1 →
      bddKClass hc hv T Ac - bddKClass hc hv T Act =
        bddKClass hc hv T (bddProduct hc T (mPow hc T n) Wc) -
          bddKClass hc hv T (bddProduct hc T (mPow hc T n) Wct) := by
  intro T Ac Act D Wc Wct hAc hAct hD hWc hWct
  let tup : Fin (n + 4) → VF M := Fin.append b ![r, s, c, t]
  have hrT : r.val ∈ (T.base : Set M) := by
    have h := S.mem_extend hc (vfTup tup) (vfTup_iVF tup) (Fin.natAdd n 0)
    have heq : vfTup tup (Fin.natAdd n 0) = r.val := by
      change (Fin.append b ![r, s, c, t] (Fin.natAdd n 0)).val = r.val
      rw [Fin.append_right]
      rfl
    rwa [heq] at h
  have htT : t.val ∈ (T.base : Set M) := by
    have h := S.mem_extend hc (vfTup tup) (vfTup_iVF tup) (Fin.natAdd n 3)
    have heq : vfTup tup (Fin.natAdd n 3) = t.val := by
      change (Fin.append b ![r, s, c, t] (Fin.natAdd n 3)).val = t.val
      rw [Fin.append_right]
      rfl
    rwa [heq] at h
  -- Step 1: induction on m ≤ n showing [Prefix_c(m)] - [Prefix_{c+t}(m)] is constant.
  have hstep : ∀ (m : ℕ) (hm : m ≤ n),
      bddKClass hc hv T (prefixObj hc T r hrT Ac m hm) -
          bddKClass hc hv T (prefixObj hc T r hrT Act m hm) =
        bddKClass hc hv T Ac - bddKClass hc hv T Act := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      let i : Fin n := ⟨m, hm⟩
      let Pc := prefixObj hc T r hrT Ac m (Nat.le_of_succ_le hm)
      let Pct := prefixObj hc T r hrT Act m (Nat.le_of_succ_le hm)
      let Xc := Pc.1.domain.inter (coordInOSet hc T (a := Pc.1.arity) r hrT i)
      let Xct := Pct.1.domain.inter (coordInOSet hc T (a := Pct.1.arity) r hrT i)
      let Remc : BddObj hc T (n + n) :=
        ⟨Pc.1.restrict (Pc.1.domain.sdiff Xc) (fun _ h => h.1),
          isBounded_restrict hc T Pc.2 _ _⟩
      let Remct : BddObj hc T (n + n) :=
        ⟨Pct.1.restrict (Pct.1.domain.sdiff Xct) (fun _ h => h.1),
          isBounded_restrict hc T Pct.2 _ _⟩
      have hsc_c :
          bddKClass hc hv T (prefixObj hc T r hrT Ac (m + 1) hm) +
              bddKClass hc hv T Remc =
            bddKClass hc hv T Pc :=
        bddKClass_scissor hv T Pc Xc Set.inter_subset_left
      have hsc_ct :
          bddKClass hc hv T (prefixObj hc T r hrT Act (m + 1) hm) +
              bddKClass hc hv T Remct =
            bddKClass hc hv T Pct :=
        bddKClass_scissor hv T Pct Xct Set.inter_subset_left
      -- Membership characterization for Remc and Remct.
      have hRem_mem : ∀ (A : BddObj hc T (n + n)) (ζ : VF M) (hA : IsAvg hc G b r s ζ A.1)
          (p : (rawMixedSpace (M := M) (n + n)
            (prefixObj hc T r hrT A m (Nat.le_of_succ_le hm)).1.arity).Carrier),
          let P := prefixObj hc T r hrT A m (Nat.le_of_succ_le hm)
          let X := P.1.domain.inter (coordInOSet hc T (a := P.1.arity) r hrT i)
          p ∈ (P.1.domain.sdiff X).carrier ↔
            ((∀ j, InMax (p.1 (Fin.castAdd n j))) ∧
             MvPolynomial.eval (fun j => p.1 (Fin.natAdd n j)) G ≠ 0 ∧
             (∀ j, InO (s * p.1 (Fin.natAdd n j))) ∧
             InMax (dotVF (fun j => b j + r * p.1 (Fin.castAdd n j))
               (fun j => p.1 (Fin.natAdd n j)) - ζ) ∧
             (∀ j : Fin n, j.val < m → InO (r * p.1 (Fin.natAdd n j))) ∧
             ¬ InO (r * p.1 (Fin.natAdd n i))) := by
        intro A ζ hA p P X
        change (p ∈ P.1.domain.carrier ∧ ¬ (p ∈ P.1.domain.carrier ∧ InO (r * p.1 (Fin.natAdd n i)))) ↔ _
        rw [prefixObj_mem_of_isAvg hc T G b r s ζ hrT A hA m (Nat.le_of_succ_le hm) p]
        tauto
      -- Shear isomorphism Remc ≅ Remct.
      have hRem_iso : BddIso hc hv T Remc Remct := by
        apply shear_bddIso hv T i hr t hrT htT Remc Remct
          ((prefixObj_arity hc T r hrT Ac m (Nat.le_of_succ_le hm)).trans hAc.1)
          ((prefixObj_arity hc T r hrT Act m (Nat.le_of_succ_le hm)).trans hAct.1)
        · intro p
          exact ne_zero_of_not_inO ((hRem_mem Ac c hAc p.val).mp p.property).2.2.2.2.2
        · intro q
          exact ne_zero_of_not_inO ((hRem_mem Act (c + t) hAct q.val).mp q.property).2.2.2.2.2
        · intro p tv
          obtain ⟨hh, hGnz, hsy, hph, hlt, hnoti⟩ := (hRem_mem Ac c hAc p.val).mp p.property
          have hry : r * p.val.1 (Fin.natAdd n i) ≠ 0 := ne_zero_of_not_inO hnoti
          refine (hRem_mem Act (c + t) hAct (shearFun i r t p.val.1, tv)).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro j
            dsimp only
            by_cases hji : j = i
            · subst hji
              rw [shearFun_castAdd_self]
              exact inMax_add (hh i) (inMax_mul_inv_of_inO_not_inO ht hnoti)
            · have hne : Fin.castAdd n j ≠ Fin.castAdd n i := fun h =>
                hji (Fin.ext (by simpa using congrArg Fin.val h))
              rw [shearFun_of_ne i r t p.val.1 hne]
              exact hh j
          · simpa only [shearFun_natAdd] using hGnz
          · intro j; simpa only [shearFun_natAdd] using hsy j
          · dsimp only
            rw [shearFun_dotVF i b r t p.val.1 hry]
            have hsub : dotVF (fun j => b j + r * p.val.1 (Fin.castAdd n j))
                (fun j => p.val.1 (Fin.natAdd n j)) + t - (c + t) =
                dotVF (fun j => b j + r * p.val.1 (Fin.castAdd n j))
                  (fun j => p.val.1 (Fin.natAdd n j)) - c := by ring
            rwa [hsub]
          · intro j hj; simpa only [shearFun_natAdd] using hlt j hj
          · simpa only [shearFun_natAdd] using hnoti
        · intro q tu
          obtain ⟨hh, hGnz, hsy, hph, hlt, hnoti⟩ := (hRem_mem Act (c + t) hAct q.val).mp q.property
          have hry : r * q.val.1 (Fin.natAdd n i) ≠ 0 := ne_zero_of_not_inO hnoti
          refine (hRem_mem Ac c hAc (shearFun i r (-t) q.val.1, tu)).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro j
            dsimp only
            by_cases hji : j = i
            · subst hji
              rw [shearFun_castAdd_self]
              exact inMax_add (hh i) (inMax_mul_inv_of_inO_not_inO (inO_neg ht) hnoti)
            · have hne : Fin.castAdd n j ≠ Fin.castAdd n i := fun h =>
                hji (Fin.ext (by simpa using congrArg Fin.val h))
              rw [shearFun_of_ne i r (-t) q.val.1 hne]
              exact hh j
          · simpa only [shearFun_natAdd] using hGnz
          · intro j; simpa only [shearFun_natAdd] using hsy j
          · dsimp only
            rw [shearFun_dotVF i b r (-t) q.val.1 hry]
            have hsub : dotVF (fun j => b j + r * q.val.1 (Fin.castAdd n j))
                (fun j => q.val.1 (Fin.natAdd n j)) + (-t) - c =
                dotVF (fun j => b j + r * q.val.1 (Fin.castAdd n j))
                  (fun j => q.val.1 (Fin.natAdd n j)) - (c + t) := by ring
            rwa [hsub]
          · intro j hj; simpa only [shearFun_natAdd] using hlt j hj
          · simpa only [shearFun_natAdd] using hnoti
        · intro p q hy
          have hp_form : (gammaGroundFormValue Remc.1.form p).val =
              vfValue (MvPolynomial.eval (fun j => p.val.1 (Fin.natAdd n j)) G) :=
            prefixObj_form_val hc T G r hrT Ac hAc.2.2 m (Nat.le_of_succ_le hm) ⟨p.val, p.property.1⟩
          have hq_form : (gammaGroundFormValue Remct.1.form q).val =
              vfValue (MvPolynomial.eval (fun j => q.val.1 (Fin.natAdd n j)) G) :=
            prefixObj_form_val hc T G r hrT Act hAct.2.2 m (Nat.le_of_succ_le hm) ⟨q.val, q.property.1⟩
          rw [hp_form, hq_form,
            show (fun j => p.val.1 (Fin.natAdd n j)) = (fun j => q.val.1 (Fin.natAdd n j)) from
              funext fun j => (hy j).symm]
      have hRem_eq : bddKClass hc hv T Remc = bddKClass hc hv T Remct :=
        bddKClass_eq_of_iso hv T hRem_iso
      have hdiff :
          bddKClass hc hv T (prefixObj hc T r hrT Ac (m + 1) hm) -
              bddKClass hc hv T (prefixObj hc T r hrT Act (m + 1) hm) =
            bddKClass hc hv T Pc - bddKClass hc hv T Pct := by
        rw [← hsc_c, ← hsc_ct, hRem_eq]
        abel
      exact hdiff.trans (ih (Nat.le_of_succ_le hm))
  -- Step 2: identify Prefix_ζ(n) with mPow n × W_ζ.
  have hFinal : ∀ (A : BddObj hc T (n + n)) (W : BddObj hc T n) (ζ : VF M),
      IsAvg hc G b r s ζ A.1 → IsShift (le_refl _) D ζ W.1 →
      prefixObj hc T r hrT A n (le_refl n) = bddProduct hc T (mPow hc T n) W := by
    intro A W ζ hA hW
    rcases W with ⟨Wobj, hWBdd⟩
    obtain ⟨XW, hXW, hXW_eq, hW_eq⟩ := hW
    dsimp only at hW_eq
    subst hW_eq
    apply Subtype.ext
    apply obj_eq_of_arity_zero
      ((prefixObj_arity hc T r hrT A n (le_refl n)).trans hA.1)
      (by
        change (mPow hc T n).1.arity + D.obj.1.arity = 0
        rw [mPow_arity, zero_add]
        exact hD.1)
    · intro x t1 t2
      rw [prefixObj_mem_of_isAvg hc T G b r s ζ hrT A hA n (le_refl n) (x, t1)]
      change _ ↔ (x, t2) ∈ (gammaGroundMixedProductDomain (mPow hc T n).1.domain XW).carrier
      rw [mem_gammaGroundMixedProductDomain, mPow_mem]
      have hW_dom : (x ∘ Fin.natAdd n, t2 ∘ Fin.natAdd (mPow hc T n).1.arity) ∈ XW.carrier ↔
          MvPolynomial.eval (fun j => x (Fin.natAdd n j)) G ≠ 0 ∧
          (∀ j, InO (r * x (Fin.natAdd n j))) ∧
          InMax (dotVF b (fun j => x (Fin.natAdd n j)) - ζ) := by
        rw [hXW_eq]
        change (∃ hd : (x ∘ Fin.natAdd n, t2 ∘ Fin.natAdd (mPow hc T n).1.arity) ∈
            D.obj.1.domain.carrier, InMax (D.ξ ⟨_, hd⟩ - ζ)) ↔ _
        constructor
        · rintro ⟨hd, hmax⟩
          obtain ⟨hGnz, hry⟩ := (hD.2.1 _).mp hd
          refine ⟨hGnz, fun j => (inO_mul_iff hr _).mpr (hry j), ?_⟩
          rwa [hD.2.2.2] at hmax
        · rintro ⟨hGnz, hry, hmax⟩
          have hd : (x ∘ Fin.natAdd n, t2 ∘ Fin.natAdd (mPow hc T n).1.arity) ∈
              D.obj.1.domain.carrier :=
            (hD.2.1 _).mpr ⟨hGnz, fun j => (inO_mul_iff hr _).mp (hry j)⟩
          exact ⟨hd, by rwa [hD.2.2.2]⟩
      rw [hW_dom]
      have hrs_inO : ∀ y : VF M, InO (r * y) → InO (s * y) := by
        intro y hy
        unfold InO at hy ⊢
        rw [vfValue_mul] at hy ⊢
        exact hy.trans (mul_le_mul' hrs le_rfl)
      have hphase_iff : (∀ j, InMax (x (Fin.castAdd n j))) → (∀ j, InO (r * x (Fin.natAdd n j))) →
          (InMax (dotVF (fun j => b j + r * x (Fin.castAdd n j))
              (fun j => x (Fin.natAdd n j)) - ζ) ↔
            InMax (dotVF b (fun j => x (Fin.natAdd n j)) - ζ)) := by
        intro hh hry
        have hsplit : dotVF (fun j => b j + r * x (Fin.castAdd n j))
              (fun j => x (Fin.natAdd n j)) - ζ =
            (∑ j : Fin n, (r * x (Fin.natAdd n j)) * x (Fin.castAdd n j)) +
              (dotVF b (fun j => x (Fin.natAdd n j)) - ζ) := by
          unfold dotVF
          have hsum : ∑ j : Fin n, (b j + r * x (Fin.castAdd n j)) * x (Fin.natAdd n j) =
              (∑ j : Fin n, (r * x (Fin.natAdd n j)) * x (Fin.castAdd n j)) +
                ∑ j : Fin n, b j * x (Fin.natAdd n j) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
          rw [hsum]
          ring
        rw [hsplit]
        exact inMax_add_iff_right (inMax_sum Finset.univ _ fun j _ =>
          inMax_mul_of_inO_inMax (hry j) (hh j))
      constructor
      · rintro ⟨hh, hGnz, _, hph, hry⟩
        have hry' : ∀ j, InO (r * x (Fin.natAdd n j)) := fun j => hry j j.isLt
        exact ⟨hh, hGnz, hry', (hphase_iff hh hry').mp hph⟩
      · rintro ⟨hh, hGnz, hry, hph⟩
        exact ⟨hh, hGnz, fun j => hrs_inO _ (hry j), (hphase_iff hh hry).mpr hph,
          fun j _ => hry j⟩
    · intro p1 p2 hp12
      rw [prefixObj_form_val hc T G r hrT A hA.2.2 n (le_refl n) p1]
      change _ = (gammaGroundFormValue
        ((mPow hc T n).1.product ((objBaseChange hc (le_refl _) D.obj.1).restrict XW hXW)).form p2).val
      rw [GammaGroundMeasuredVFData.product_form, mPow_form, one_mul]
      have hW_form : ∀ q : ((objBaseChange hc (le_refl _) D.obj.1).restrict XW hXW).domain,
          (gammaGroundFormValue
            ((objBaseChange hc (le_refl _) D.obj.1).restrict XW hXW).form q).val =
          vfValue (MvPolynomial.eval q.val.1 G) :=
        fun q => hD.2.2.1 ⟨q.val, hXW q.property⟩
      rw [hW_form, productRight_val, hp12]
      rfl
  -- Step 3: conclude by specializing Step 1 at m = n and substituting Step 2.
  have hEq := (hstep n (le_refl n)).symm
  rw [hFinal Ac Wc c hAc hWc, hFinal Act Wct (c + t) hAct hWct] at hEq
  exact hEq

end PartB

/-- **Lemma 5.11.** -/
theorem lemma511 {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (hc : CanonicalStructure.IsCanonical (M := M))
    [CharZero (VF M)] {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
    (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y) :
    Lemma511 hc hv := by
  intro S n P hP0 hPS b r s hr hs hrs
  exact ⟨fun T hST ζ hb hrT hsT hζT => lemma511_a hc S P hP0 hPS b r s hs T hST ζ hb hrT hsT hζT,
    fun c t ht => lemma511_b hc hv S P b r s hr hrs c t ht⟩

end SpecializingHK.PaperII.Section5
