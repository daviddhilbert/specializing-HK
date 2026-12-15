import SpecializingHK.PaperIII.Section4.RelClass
import SpecializingHK.PaperIII.Section4.BaseChangeK
import SpecializingHK.PaperIII.Section4.ExpAux1
import FourierSection5.BoundedBC
import FourierSection3.BoundedKCCRing
import FourierSection3.BoundedExp
import FourierSection3.BoundedLemma33

/-!
# Auxiliary lemmas for `Exp.lean` (Part 2): cutoffs, well-definedness, ideal vanishing, `toKCC`, `kccExp`

* `LaurentSetting.proposition_4_7_2_KRC`: Proposition 4.7 (2) on `KRC`.
* Valuation helpers (`mem_ooSet_iff_vt_zpow`, `mem_mmSet_of_vt_zpow_one`,
  `vt_zpow_le_vfValue_add/_neg/_sub`, `mem_mmSet_of_iota`).
* `IsCutoffB.mono`, `WorksB.mono`, `isCutoffB_of_fibresCo`, `exists_worksB_mm`, `exists_worksB_oo`:
  building working boxes and cutoffs from coset-fibre representatives (Lemma 3.3).
* `degreeZeroCoordAux`, `muExpOfAux`, `muExpOfAux_change_h`, `muExpOfAux_eq_of_equivalent`,
  `muExpOmega`: well-definedness of `μ^exp_K` on `fn^b(Ω)`, additivity, and vanishing on
  `fn^b(VF/𝒪)` (`muExpOmega_eq_zero_of_mem_fnVOIdeal`).
* Values of `muExpOmega` on `KRC_K ⊆ fn^b(Ω)` (`muExpOmega_toKCC`, `muExpOmega_one`) and on
  `e_a = 𝟙_{a + 𝔐}` (`muExpOmega_ecFun`), plus base change of `kccExp` (`kccBc_kccExp`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open AlgebraicGeometry CategoryTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4
open SpecializingHK.PaperI.Section2
open DiamondIntegral.Section2 DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section6.DiamondProduct
open FourierSection2 FourierSection3 FourierSection3.Bdd

namespace SpecializingHK.PaperIII.Section4

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] [CharZero (VF M)]
variable {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)

namespace LaurentSetting

/-- Local abbreviation for the Fourier-ACVF setting over `K`, definitionally equal to `L.SetK`. -/
abbrev setK : FourierSection2.Setting M :=
  SpecializingHK.PaperIII.Section3.fourierSetting L.hc L.S

/-! ### Proposition 4.7 (2) on `KRC` and valuation helpers -/

/-- Proposition 4.7 (2) extended to `KRC_K`. -/
theorem proposition_4_7_2_KRC (k' : Type) [Field k'] [CharZero k'] [Algebra k k']
    (E : L.Ext k') (x : L.KRCK) :
    E.LF.muKRC (Bounded.baseChangeKRC L.hc (ModelValueGroup M) E.base_le x) =
      KR.baseChangePt k' (L.muKRC x) := by
  obtain ⟨y, rfl⟩ := Bounded.dehom_surjective _ x
  change E.LF.muKRC (Bounded.baseChangeKRC L.hc (ModelValueGroup M) E.base_le
      (Bounded.toKRC L.hc (ModelValueGroup M) (L.S.base : Set M) y)) =
    KR.baseChangePt k' (L.muKRC (Bounded.toKRC L.hc (ModelValueGroup M) (L.S.base : Set M) y))
  rw [Bounded.baseChangeKRC_toKRC, E.LF.muKRC_toKRC, L.muKRC_toKRC]
  exact L.proposition_4_7_2 k' E y

omit [CharZero (VF M)] in
/-- `v(t)^0 = 1` in `Γ`. -/
theorem vt_zpow_zero_val : (L.vt ^ (0 : ℤ)).val = (1 : Gamma M).val := by
  rw [zpow_zero]

omit [CharZero (VF M)] in
/-- Membership in `𝒪` in terms of `L.vt ^ 0`. -/
theorem mem_ooSet_iff_vt_zpow (y : VF M) :
    y ∈ ooSet ↔ (L.vt ^ (0 : ℤ)).val ≤ vfValue y := by
  rw [L.vt_zpow_zero_val]
  rfl

omit [CharZero (VF M)] in
/-- Every element of `t 𝒪` lies in the maximal ideal `𝔐`. -/
theorem mem_mmSet_of_vt_zpow_one {y : VF M} (hy : (L.vt ^ (1 : ℤ)).val ≤ vfValue y) :
    y ∈ mmSet := by
  have h01 : (1 : Gamma M).val < (L.vt ^ (1 : ℤ)).val := by
    rw [← L.vt_zpow_zero_val]
    refine lt_of_le_of_ne ((L.vt_zpow_le_iff 0 1).mpr (by omega)) fun h => ?_
    have h10 := (L.vt_zpow_le_iff 1 0).mp h.ge
    omega
  exact h01.trans_le hy

omit [CharZero (VF M)] in
/-- Ultrametric inequality for `L.vt ^ d ≤ vfValue`: closed under addition. -/
theorem vt_zpow_le_vfValue_add {d : ℤ} {x y : VF M}
    (hx : (L.vt ^ d).val ≤ vfValue x) (hy : (L.vt ^ d).val ≤ vfValue y) :
    (L.vt ^ d).val ≤ vfValue (x + y) := by
  have hs0 : (HahnSeries.single d (1 : k) : LaurentSeries k) ≠ 0 :=
    HahnSeries.single_ne_zero one_ne_zero
  have hs : vfValue (L.ι (HahnSeries.single d 1)) = (L.vt ^ d).val := by
    rw [L.vfValue_iota_eq _ hs0, HahnSeries.order_single one_ne_zero]
  rw [← hs] at hx hy ⊢
  rw [vfValue_le_iff_ambientValuation_le] at hx hy ⊢
  exact (Valuation.map_add _ x y).trans (max_le hx hy)

omit [CharZero (VF M)] in
/-- Negation preserves `L.vt ^ d ≤ vfValue`. -/
theorem vt_zpow_le_vfValue_neg {d : ℤ} {x : VF M} (hx : (L.vt ^ d).val ≤ vfValue x) :
    (L.vt ^ d).val ≤ vfValue (-x) := by
  have hs0 : (HahnSeries.single d (1 : k) : LaurentSeries k) ≠ 0 :=
    HahnSeries.single_ne_zero one_ne_zero
  have hs : vfValue (L.ι (HahnSeries.single d 1)) = (L.vt ^ d).val := by
    rw [L.vfValue_iota_eq _ hs0, HahnSeries.order_single one_ne_zero]
  rw [← hs] at hx ⊢
  rw [vfValue_le_iff_ambientValuation_le] at hx ⊢
  rwa [Valuation.map_neg]

omit [CharZero (VF M)] in
/-- Ultrametric inequality for `L.vt ^ d ≤ vfValue`: closed under subtraction. -/
theorem vt_zpow_le_vfValue_sub {d : ℤ} {x y : VF M}
    (hx : (L.vt ^ d).val ≤ vfValue x) (hy : (L.vt ^ d).val ≤ vfValue y) :
    (L.vt ^ d).val ≤ vfValue (x - y) := by
  rw [sub_eq_add_neg]
  exact L.vt_zpow_le_vfValue_add hx (L.vt_zpow_le_vfValue_neg hy)

omit [CharZero (VF M)] in
/-- A Laurent series `f ∈ k((t))` maps into `𝔐` iff all its coefficients of degree `≤ 0` vanish. -/
theorem mem_mmSet_of_iota (f : LaurentSeries k) :
    L.ι f ∈ mmSet ↔ ∀ n : ℤ, n ≤ 0 → f.coeff n = 0 := by
  by_cases hf : f = 0
  · subst hf
    simp only [map_zero, HahnSeries.coeff_zero, implies_true, iff_true]
    exact zero_mem_mmSet
  · change (1 : Gamma M).val < vfValue (L.ι f) ↔ _
    rw [← L.vt_zpow_zero_val, L.vfValue_iota_eq f hf]
    have hlt : (L.vt ^ (0 : ℤ)).val < (L.vt ^ f.order).val ↔ (0 : ℤ) < f.order := by
      constructor
      · intro h
        by_contra hle
        push Not at hle
        exact not_lt.mpr ((L.vt_zpow_le_iff f.order 0).mpr hle) h
      · intro h
        refine lt_of_le_of_ne ((L.vt_zpow_le_iff 0 f.order).mpr h.le) fun heq => ?_
        have := (L.vt_zpow_le_iff f.order 0).mp heq.ge
        omega
    rw [hlt]
    constructor
    · intro hord n hn
      exact HahnSeries.coeff_eq_zero_of_lt_order (hn.trans_lt hord)
    · intro hc
      by_contra hle
      push Not at hle
      exact (HahnSeries.coeff_order_eq_zero.not.mpr hf) (hc f.order hle)

/-! ### Monotonicity and existence of boxes and cutoffs -/

omit [CharZero (VF M)] in
/-- Monotonicity of `IsCutoffB` in the box bounds, cutoffs, and extra-variable bounds. -/
theorem IsCutoffB.mono {m n : ℕ} {X : VFObject (L.S.base : Set M) (m + n)}
    {B B' : Box m} {l' N l'' N' : ℤ}
    (hX : L.IsCutoffB X B l' N) (hlo : ∀ i, B'.lo i ≤ B.lo i) (hhi : ∀ i, B.hi i ≤ B'.hi i)
    (hl : l'' ≤ l') (hN : N ≤ N') :
    L.IsCutoffB X B' l'' N' := by
  refine ⟨hl.trans_lt (hX.1.trans_le hN), fun p hp => ⟨fun i => ?_, fun i => ?_⟩,
    fun x y s hy1 hy2 => hX.2.2 x y s (fun i => ?_) (fun i => ?_)⟩
  · exact ((L.vt_zpow_le_iff _ _).mpr (hlo i)).trans ((hX.2.1 p hp).1 i)
  · exact ((L.vt_zpow_le_iff _ _).mpr hl).trans ((hX.2.1 p hp).2 i)
  · exact ((L.vt_zpow_le_iff _ _).mpr (hhi i)).trans (hy1 i)
  · exact ((L.vt_zpow_le_iff _ _).mpr hN).trans (hy2 i)

omit [CharZero (VF M)] in
/-- Monotonicity of `WorksB` in the box bounds, cutoffs, and extra-variable bounds. -/
theorem WorksB.mono {m : ℕ} {R : Bounded.Rep (M := M) (L.S.base : Set M) m}
    {B B' : Box m} {l' N l'' N' : ℤ}
    (hR : L.WorksB R B l' N) (hlo : ∀ i, B'.lo i ≤ B.lo i) (hhi : ∀ i, B.hi i ≤ B'.hi i)
    (hl : l'' ≤ l') (hN : N ≤ N') :
    L.WorksB R B' l'' N' :=
  fun X hX => (hR X hX).mono L hlo hhi hl hN

omit [CharZero (VF M)] in
/-- Equality of extended fibre objects yields `FibresCo`. -/
theorem fibresCo_of_extObj_eq {S : Set M} {n k : ℕ} {X : VFObject (M := M) S (n + k)}
    {x x' : Fin n → VF M}
    (E : Bounded.extObj (Bounded.subset_pairBase_left S x x') (Bounded.fibreObject X x) =
      Bounded.extObj (Bounded.subset_pairBase_right S x x') (Bounded.fibreObject X x')) :
    FibresCo X x x' := by
  have hcast : ∀ (p : Mixed M k X.labels),
      ((p.1, p.2 ∘ Fin.cast (congrArg (fun Z => Z.labels) E).symm) : Mixed M k X.labels) = p := by
    intro p
    refine Prod.ext rfl (funext fun i => ?_)
    exact congrArg p.2 (Fin.ext rfl)
  refine ⟨fun p => ?_, fun p h h' => ?_⟩
  · have hm := obj_eq_mem E p
    rwa [hcast p] at hm
  · have h'cast : ((p.1, p.2 ∘ Fin.cast (congrArg (fun Z => Z.labels) E).symm) :
        Mixed M k X.labels) ∈
        (Bounded.extObj (Bounded.subset_pairBase_right S x x') (Bounded.fibreObject X x')).carrier.carrier := by
      rwa [hcast p]
    have heq : ((Fin.append x' p.1, p.2 ∘ Fin.cast (congrArg (fun Z => Z.labels) E).symm) :
        Mixed M (n + k) X.labels) = (Fin.append x' p.1, p.2) :=
      Prod.ext rfl (funext fun i => congrArg p.2 (Fin.ext rfl))
    exact (obj_eq_form E p h h'cast).trans (gmv_congr X h'cast h' heq)

omit [CharZero (VF M)] in
/-- If an object has a cutoff `(l₀, N₀)` and its fibres depend only on the first variable modulo
`t^H 𝒪`, then `Box.const 1 (-h) H` works with any `l' ≤ l₀` and `N ≥ N₀` once `-h ≤ l₀`. -/
theorem isCutoffB_of_fibresCo {n : ℕ} (X : VFObject (L.S.base : Set M) (1 + n))
    (H : ℤ) (hco : ∀ x x' : Fin 1 → VF M, (L.vt ^ H).val ≤ vfValue (x 0 - x' 0) → FibresCo X x x')
    (l₀ N₀ : ℤ) (hcut : L.IsCutoff X l₀ N₀) (h : ℕ) (hh : -(h : ℤ) < H) (hlh : -(h : ℤ) ≤ l₀)
    (l' N : ℤ) (hl' : l' ≤ l₀) (hN : N₀ ≤ N) :
    L.IsCutoffB X (Box.const 1 (-(h : ℤ)) H hh) l' N := by
  refine ⟨hl'.trans_lt (hcut.1.trans_le hN), fun p hp => ⟨fun i => ?_, fun i => ?_⟩,
    fun x y s hy1 hy2 => ?_⟩
  · exact ((L.vt_zpow_le_iff _ _).mpr hlh).trans (hcut.2.1 p hp (Fin.castAdd n i))
  · exact ((L.vt_zpow_le_iff _ _).mpr hl').trans (hcut.2.1 p hp (Fin.natAdd 1 i))
  · let x₁ : Fin 1 → VF M := fun i => x (Fin.castAdd n i)
    let x₂ : Fin n → VF M := fun i => x (Fin.natAdd 1 i)
    let y₁ : Fin 1 → VF M := fun i => y (Fin.castAdd n i)
    let y₂ : Fin n → VF M := fun i => y (Fin.natAdd 1 i)
    have hx_eq : x = Fin.append x₁ x₂ := (Fin.append_castAdd_natAdd (f := x)).symm
    have hxy_eq : x + y = Fin.append (x₁ + y₁) (x₂ + y₂) := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp [x₁, y₁, Fin.append_left]
      · simp [x₂, y₂, Fin.append_right]
    let y0 : Fin (1 + n) → VF M := Fin.append (0 : Fin 1 → VF M) y₂
    have hy0_bound : ∀ i : Fin (1 + n), (L.vt ^ N₀).val ≤ vfValue (y0 i) := by
      intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [y0, Fin.append_left, Pi.zero_apply] using L.vt_zpow_le_vfValue_zero N₀
      · simpa only [y0, Fin.append_right, y₂] using
          ((L.vt_zpow_le_iff N₀ N).mpr hN).trans (hy2 j)
    have hmid_eq : x + y0 = Fin.append x₁ (x₂ + y₂) := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp [x₁, y0, Fin.append_left]
      · simp [x₂, y0, y₂, Fin.append_right]
    have hstep1 := hcut.2.2 x y0 s hy0_bound
    have hdiff : (L.vt ^ H).val ≤ vfValue (x₁ 0 - (x₁ + y₁) 0) := by
      have hsub : x₁ 0 - (x₁ + y₁) 0 = -(y₁ 0) := by simp
      rw [hsub]
      exact L.vt_zpow_le_vfValue_neg (hy1 0)
    have hstep2 := hco x₁ (x₁ + y₁) hdiff
    have hiff1 : (x, s) ∈ X.carrier.carrier ↔
        (Fin.append x₁ (x₂ + y₂), s) ∈ X.carrier.carrier := by
      rw [← hmid_eq]
      exact hstep1.1
    have hiff2 : (Fin.append x₁ (x₂ + y₂), s) ∈ X.carrier.carrier ↔
        (x + y, s) ∈ X.carrier.carrier := by
      rw [hxy_eq]
      exact hstep2.1 (x₂ + y₂, s)
    refine ⟨hiff1.trans hiff2, fun hx hxy => ?_⟩
    have hmid : (x + y0, s) ∈ X.carrier.carrier := hstep1.1.mp hx
    have hmid' : (Fin.append x₁ (x₂ + y₂), s) ∈ X.carrier.carrier := by rwa [← hmid_eq]
    have hxy' : (Fin.append (x₁ + y₁) (x₂ + y₂), s) ∈ X.carrier.carrier := by rwa [← hxy_eq]
    calc gammaMapValue X.form ⟨(x, s), hx⟩
        = gammaMapValue X.form ⟨(x + y0, s), hmid⟩ := hstep1.2 hx hmid
      _ = gammaMapValue X.form ⟨(Fin.append x₁ (x₂ + y₂), s), hmid'⟩ :=
          gmv_congr X hmid hmid' (Prod.ext hmid_eq rfl)
      _ = gammaMapValue X.form ⟨(Fin.append (x₁ + y₁) (x₂ + y₂), s), hxy'⟩ :=
          hstep2.2 (x₂ + y₂, s) hmid' hxy'
      _ = gammaMapValue X.form ⟨(x + y, s), hxy⟩ :=
          gmv_congr X hxy' hxy (Prod.ext hxy_eq.symm rfl)

/-- Any finite list of terms on `VF^1` admits a common cutoff `(l₀, N₀)`. -/
theorem exists_cutoff_list (xs : List (Bounded.HomRep (M := M) (L.S.base : Set M) 1)) :
    ∃ l₀ N₀ : ℤ, ∀ X ∈ xs, L.IsCutoff X.2 l₀ N₀ := by
  induction xs with
  | nil => exact ⟨0, 1, fun _ h => (List.not_mem_nil h).elim⟩
  | cons X xs ih =>
    obtain ⟨l₁, N₁, h₁⟩ := L.exists_cutoff X.2
    obtain ⟨l₂, N₂, h₂⟩ := ih
    refine ⟨min l₁ l₂, max N₁ N₂, fun Y hY => ?_⟩
    rcases List.mem_cons.mp hY with rfl | hY'
    · exact LaurentSetting.IsCutoff.mono L h₁ (min_le_left _ _) (le_max_left _ _)
    · exact LaurentSetting.IsCutoff.mono L (h₂ Y hY') (min_le_right _ _) (le_max_right _ _)

/-- A representative with `𝔐`-coset fibres admits a working box `Box.const 1 (-h) 1` and `(l', N)`. -/
theorem exists_worksB_mm (R : Bounded.Rep (M := M) (L.S.base : Set M) 1)
    (hR : FourierSection3.Bdd.CosetFibres (S := L.setK) mmSet R) :
    ∃ (h : ℕ) (l' N : ℤ), L.WorksB R (Box.const 1 (-(h : ℤ)) 1 (by omega)) l' N := by
  obtain ⟨l₀, N₀, hcut⟩ := L.exists_cutoff_list (R.pos ++ R.neg)
  let h : ℕ := (-l₀).toNat
  refine ⟨h, l₀, N₀, fun X hX => ?_⟩
  exact L.isCutoffB_of_fibresCo X.2 1
    (fun x x' hdiff => hR X hX x x' (L.mem_mmSet_of_vt_zpow_one hdiff))
    l₀ N₀ (hcut X hX) h (by omega) (by dsimp only [h]; omega) l₀ N₀ le_rfl le_rfl

/-- A representative with `𝒪`-coset fibres admits a working box `Box.const 1 (-h) 0` (with `h ≥ 1`)
and `(l', N)`. -/
theorem exists_worksB_oo (R : Bounded.Rep (M := M) (L.S.base : Set M) 1)
    (hR : FourierSection3.Bdd.CosetFibres (S := L.setK) ooSet R) :
    ∃ (h : ℕ) (hh : 1 ≤ h) (l' N : ℤ),
      L.WorksB R (Box.const 1 (-(h : ℤ)) 0 (by omega)) l' N := by
  obtain ⟨l₀, N₀, hcut⟩ := L.exists_cutoff_list (R.pos ++ R.neg)
  let h : ℕ := max 1 (-l₀).toNat
  have hh : 1 ≤ h := le_max_left _ _
  refine ⟨h, hh, l₀, N₀, fun X hX => ?_⟩
  exact L.isCutoffB_of_fibresCo X.2 0
    (fun x x' hdiff => hR X hX x x' ((L.mem_ooSet_iff_vt_zpow _).mpr hdiff))
    l₀ N₀ (hcut X hX) h (by omega) (by dsimp only [h]; omega) l₀ N₀ le_rfl le_rfl

/-! ### Well-definedness of `μ^exp_K` on `fn^b(Ω)` and additivity -/

/-- Auxiliary version of `degreeZeroCoord`, definitionally equal to the one in `Exp.lean`. -/
def degreeZeroCoordAux (h : ℕ) :
    MvPolynomial (Fin (Box.const 1 (-(h : ℤ)) 1 (by omega)).dim) k :=
  MvPolynomial.X ((Box.const 1 (-(h : ℤ)) 1 (by omega)).idx 0 ⟨h, by simp [Box.const]⟩)

/-- Auxiliary version of `muExpOf`, definitionally equal to the one in `Exp.lean`. -/
def muExpOfAux (R : Bounded.Rep (M := M) (L.S.base : Set M) 1) (h : ℕ) (l' N : ℤ) : KExpPt k :=
  KR.phasePushAux (coeffSpace (k := k) (Box.const 1 (-(h : ℤ)) 1 (by omega))).toPt
    (degreeZeroCoordAux h)
    (L.relClass R (Box.const 1 (-(h : ℤ)) 1 (by omega)) l' N)

private def zeroPadAlgAux {m : ℕ} (B B' : Box m) (hhi : B'.hi = B.hi) (hlo : ∀ i, B'.lo i ≤ B.lo i) :
    MvPolynomial (Fin B'.dim) k →ₐ[k] MvPolynomial (Fin B.dim) k :=
  MvPolynomial.aeval fun u =>
    let p := finSigmaFinEquiv.symm u
    if h : B.lo p.1 ≤ B'.lo p.1 + (p.2 : ℤ) then
      MvPolynomial.X (B.idx p.1 ⟨(B'.lo p.1 + (p.2 : ℤ) - B.lo p.1).toNat, by
        have h1 := p.2.2
        have h2 := hlo p.1
        have h3 : B'.hi p.1 = B.hi p.1 := congrFun hhi p.1
        omega⟩)
    else 0

omit [CharZero k] in
private theorem zeroPadAlgAux_apply_idx {m : ℕ} (B B' : Box m) (hhi : B'.hi = B.hi)
    (hlo : ∀ i, B'.lo i ≤ B.lo i) (i : Fin m) (j : Fin (B'.hi i - B'.lo i).toNat)
    (hge : B.lo i ≤ B'.lo i + (j : ℤ)) :
    zeroPadAlgAux (k := k) B B' hhi hlo (MvPolynomial.X (B'.idx i j)) =
      MvPolynomial.X (B.idx i ⟨(B'.lo i + (j : ℤ) - B.lo i).toNat, by
        have := j.2; have h2 := hlo i; have h3 : B'.hi i = B.hi i := congrFun hhi i; omega⟩) := by
  simp only [zeroPadAlgAux, MvPolynomial.aeval_X]
  change (fun p : Σ i' : Fin m, Fin (B'.hi i' - B'.lo i').toNat =>
    if h : B.lo p.1 ≤ B'.lo p.1 + (p.2 : ℤ) then
      MvPolynomial.X (B.idx p.1 ⟨(B'.lo p.1 + (p.2 : ℤ) - B.lo p.1).toNat, by
        have := p.2.2; have h2 := hlo p.1; have h3 : B'.hi p.1 = B.hi p.1 := congrFun hhi p.1
        omega⟩)
    else 0) (finSigmaFinEquiv.symm (B'.idx i j)) = _
  rw [show finSigmaFinEquiv.symm (B'.idx i j) = (⟨i, j⟩ : Σ i' : Fin m, Fin (B'.hi i' - B'.lo i').toNat) from
    Equiv.symm_apply_apply finSigmaFinEquiv (⟨i, j⟩ : Σ i' : Fin m, Fin (B'.hi i' - B'.lo i').toNat)]
  exact dite_eq_left hge

/-- Enlarging `h` does not change `muExpOfAux`. -/
theorem muExpOfAux_change_h (R : Bounded.Rep (M := M) (L.S.base : Set M) 1)
    {h h' : ℕ} (hh : h ≤ h') (l' N : ℤ)
    (hR : L.WorksB R (Box.const 1 (-(h : ℤ)) 1 (by omega)) l' N) :
    L.muExpOfAux R h' l' N = L.muExpOfAux R h l' N := by
  let B := Box.const 1 (-(h : ℤ)) 1 (by omega)
  let B' := Box.const 1 (-(h' : ℤ)) 1 (by omega)
  have hhi : B'.hi = B.hi := rfl
  have hlo : ∀ i : Fin 1, B'.lo i ≤ B.lo i := fun _ => by simp [B, B', Box.const]; omega
  unfold muExpOfAux
  change KR.phasePushAux (coeffSpace (k := k) B').toPt (degreeZeroCoordAux h')
      (L.relClass R B' l' N) =
    KR.phasePushAux (coeffSpace (k := k) B).toPt (degreeZeroCoordAux h)
      (L.relClass R B l' N)
  rw [L.relClass_change_l R B B' hhi hlo l' N hR,
    KR.phasePushAux_push (zeroPadding B B' hhi hlo) (coeffSpace (k := k) B').toPt
      (zeroPadAlgAux (k := k) B B' hhi hlo).toRingHom rfl,
    ConsSet.Hom.eq_toPt ((zeroPadding B B' hhi hlo).comp (coeffSpace (k := k) B').toPt)]
  refine congrArg (fun φ => KR.phasePushAux (coeffSpace (k := k) B).toPt φ (L.relClass R B l' N)) ?_
  change zeroPadAlgAux (k := k) B B' hhi hlo (MvPolynomial.X (B'.idx 0 ⟨h', by simp [B', Box.const]⟩)) =
    MvPolynomial.X (B.idx 0 ⟨h, by simp [B, Box.const]⟩)
  rw [zeroPadAlgAux_apply_idx B B' hhi hlo 0 ⟨h', by simp [B', Box.const]⟩
    (by simp [B, B', Box.const])]
  congr 2
  apply Fin.ext
  simp [B, B', Box.const]

/-- Two equivalent representatives with working boxes have the same `muExpOfAux`. -/
theorem muExpOfAux_eq_of_equivalent (R R' : Bounded.Rep (M := M) (L.S.base : Set M) 1)
    (hRR' : R.Equivalent L.hc (ModelValueGroup M) R') (h h' : ℕ) (l' N l'' N' : ℤ)
    (hR : L.WorksB R (Box.const 1 (-(h : ℤ)) 1 (by omega)) l' N)
    (hR' : L.WorksB R' (Box.const 1 (-(h' : ℤ)) 1 (by omega)) l'' N') :
    L.muExpOfAux R h l' N = L.muExpOfAux R' h' l'' N' := by
  let H := max h h'
  rw [← L.muExpOfAux_change_h R (le_max_left h h') l' N hR,
    ← L.muExpOfAux_change_h R' (le_max_right h h') l'' N' hR']
  have hRH : L.WorksB R (Box.const 1 (-(H : ℤ)) 1 (by omega)) l' N :=
    hR.mono L (fun _ => by simp [Box.const, H]) (fun _ => le_rfl) le_rfl le_rfl
  have hR'H : L.WorksB R' (Box.const 1 (-(H : ℤ)) 1 (by omega)) l'' N' :=
    hR'.mono L (fun _ => by simp [Box.const, H]) (fun _ => le_rfl) le_rfl le_rfl
  unfold muExpOfAux
  rw [L.relClass_eq_of_equivalent R R' hRR' (Box.const 1 (-(H : ℤ)) 1 (by omega)) l' N l'' N' hRH hR'H]

/-- Every element of `fn^b(Ω)` has a representative admitting a working box `Box.const 1 (-h) 1`. -/
theorem exists_rep_worksB (Φ : FnOmega L.setK) :
    ∃ (R : Bounded.Rep (M := M) (L.S.base : Set M) 1) (h : ℕ) (l' N : ℤ),
      (Quotient.mk _ R : L.setK.Fun 1) = Φ.1 ∧
      L.WorksB R (Box.const 1 (-(h : ℤ)) 1 (by omega)) l' N := by
  obtain ⟨R, hR, hco⟩ := lemma_3_3_MM Φ.1 Φ.2
  obtain ⟨h, l', N, hW⟩ := L.exists_worksB_mm R hco
  exact ⟨R, h, l', N, hR, hW⟩

/-- The exponential realization `fn^b(Ω) → 𝐊^exp_k`, defined via any working representative. -/
def muExpOmega (Φ : FnOmega L.setK) : KExpPt k :=
  let hEx := L.exists_rep_worksB Φ
  let R := hEx.choose
  let h := hEx.choose_spec.choose
  let l' := hEx.choose_spec.choose_spec.choose
  let N := hEx.choose_spec.choose_spec.choose_spec.choose
  L.muExpOfAux R h l' N

/-- `L.muExpOmega Φ` equals `L.muExpOfAux R h l' N` for any representative `R` of `Φ` with a
working box `Box.const 1 (-h) 1` and `(l', N)`. -/
theorem muExpOmega_eq (Φ : FnOmega L.setK) (R : Bounded.Rep (M := M) (L.S.base : Set M) 1)
    (h : ℕ) (l' N : ℤ) (hR : (Quotient.mk _ R : L.setK.Fun 1) = Φ.1)
    (hW : L.WorksB R (Box.const 1 (-(h : ℤ)) 1 (by omega)) l' N) :
    L.muExpOmega Φ = L.muExpOfAux R h l' N := by
  let hEx := L.exists_rep_worksB Φ
  let R₀ := hEx.choose
  let h₀ := hEx.choose_spec.choose
  let l₀ := hEx.choose_spec.choose_spec.choose
  let N₀ := hEx.choose_spec.choose_spec.choose_spec.choose
  have hspec := hEx.choose_spec.choose_spec.choose_spec.choose_spec
  have heq : R₀.Equivalent L.hc (ModelValueGroup M) R :=
    Quotient.exact (hspec.1.trans hR.symm)
  exact L.muExpOfAux_eq_of_equivalent R₀ R heq h₀ h l₀ N₀ l' N hspec.2 hW

/-- `L.muExpOmega 0 = 0`. -/
theorem muExpOmega_zero : L.muExpOmega 0 = 0 := by
  have hW : L.WorksB (Bounded.Rep.zero : Bounded.Rep (M := M) (L.S.base : Set M) 1)
      (Box.const 1 (-(0 : ℕ) : ℤ) 1 (by omega)) 0 1 :=
    fun _ hX => (List.not_mem_nil hX).elim
  rw [L.muExpOmega_eq 0 Bounded.Rep.zero 0 0 1 rfl hW]
  unfold muExpOfAux relClass
  simp [Bounded.Rep.zero]

/-- `L.muExpOmega` is additive on `fn^b(Ω)`. -/
theorem muExpOmega_add (Φ Ψ : FnOmega L.setK) :
    L.muExpOmega (Φ + Ψ) = L.muExpOmega Φ + L.muExpOmega Ψ := by
  obtain ⟨R₁, h₁, l₁, N₁, hR₁, hW₁⟩ := L.exists_rep_worksB Φ
  obtain ⟨R₂, h₂, l₂, N₂, hR₂, hW₂⟩ := L.exists_rep_worksB Ψ
  let h := max h₁ h₂
  let l' := min l₁ l₂
  let N := max N₁ N₂
  let B := Box.const 1 (-(h : ℤ)) 1 (by omega)
  have hW₁' : L.WorksB R₁ B l' N :=
    hW₁.mono L (fun _ => by simp [B, Box.const, h]) (fun _ => le_rfl)
      (min_le_left _ _) (le_max_left _ _)
  have hW₂' : L.WorksB R₂ B l' N :=
    hW₂.mono L (fun _ => by simp [B, Box.const, h]) (fun _ => le_rfl)
      (min_le_right _ _) (le_max_right _ _)
  have hWadd : L.WorksB (R₁.add R₂) B l' N := by
    intro X hX
    simp only [Bounded.Rep.add, List.mem_append] at hX
    rcases hX with (hX | hX) | (hX | hX)
    · exact hW₁' X (List.mem_append_left _ hX)
    · exact hW₂' X (List.mem_append_left _ hX)
    · exact hW₁' X (List.mem_append_right _ hX)
    · exact hW₂' X (List.mem_append_right _ hX)
  have hmk : (Quotient.mk _ (R₁.add R₂) : L.setK.Fun 1) = (Φ + Ψ).1 := by
    change (Quotient.mk _ (R₁.add R₂) : L.setK.Fun 1) = Φ.1 + Ψ.1
    rw [← hR₁, ← hR₂]
    rfl
  rw [L.muExpOmega_eq (Φ + Ψ) (R₁.add R₂) h l' N hmk hWadd,
    L.muExpOmega_eq Φ R₁ h l' N hR₁ hW₁',
    L.muExpOmega_eq Ψ R₂ h l' N hR₂ hW₂']
  unfold muExpOfAux
  have hrel : L.relClass (R₁.add R₂) B l' N = L.relClass R₁ B l' N + L.relClass R₂ B l' N := by
    simp only [relClass, Bounded.Rep.add, List.map_append, List.sum_append]
    abel
  change KR.phasePushAux (coeffSpace (k := k) B).toPt (degreeZeroCoordAux h)
      (L.relClass (R₁.add R₂) B l' N) =
    KR.phasePushAux (coeffSpace (k := k) B).toPt (degreeZeroCoordAux h) (L.relClass R₁ B l' N) +
      KR.phasePushAux (coeffSpace (k := k) B).toPt (degreeZeroCoordAux h) (L.relClass R₂ B l' N)
  rw [hrel, map_add]

/-- `L.muExpOmega` preserves negation. -/
theorem muExpOmega_neg (Φ : FnOmega L.setK) : L.muExpOmega (-Φ) = -L.muExpOmega Φ :=
  eq_neg_of_add_eq_zero_left (by rw [← L.muExpOmega_add, neg_add_cancel, L.muExpOmega_zero])

/-! ### Vanishing on `fn^b(VF/𝒪)` -/

/-- Forward map of `truncOneEquiv`. -/
private def truncOneToFun (h : ℕ) (hh : 1 ≤ h) :
    Fin ((Box.const 1 (-(h : ℤ)) 0 (by omega)).dim + 1) →
      Fin (Box.const 1 (-(h : ℤ)) 1 (by omega)).dim :=
  Fin.lastCases
    ((Box.const 1 (-(h : ℤ)) 1 (by omega)).idx 0 ⟨h, by simp [Box.const]⟩)
    (fun i =>
      let p := finSigmaFinEquiv.symm i
      (Box.const 1 (-(h : ℤ)) 1 (by omega)).idx p.1
        ⟨p.2.1, by have := p.2.2; simp [Box.const] at this ⊢; omega⟩)

/-- Inverse map of `truncOneEquiv`. -/
private def truncOneInvFun (h : ℕ) (hh : 1 ≤ h) :
    Fin (Box.const 1 (-(h : ℤ)) 1 (by omega)).dim →
      Fin ((Box.const 1 (-(h : ℤ)) 0 (by omega)).dim + 1) :=
  fun w =>
    let B₀ := Box.const 1 (-(h : ℤ)) 0 (by omega)
    let p := finSigmaFinEquiv.symm w
    if hj : p.2.1 < (B₀.hi p.1 - B₀.lo p.1).toNat then
      Fin.castSucc (B₀.idx p.1 ⟨p.2.1, hj⟩)
    else
      Fin.last B₀.dim

/-- `truncOneToFun` on `Fin.castSucc (B₀.idx p.1 p.2)` equals `B₁.idx p.1 ⟨p.2.1, _⟩`. -/
private theorem truncOneToFun_castSucc_idx (h : ℕ) (hh : 1 ≤ h)
    (p : Σ i : Fin 1, Fin ((Box.const 1 (-(h : ℤ)) 0 (by omega)).hi i -
      (Box.const 1 (-(h : ℤ)) 0 (by omega)).lo i).toNat) :
    truncOneToFun h hh (Fin.castSucc ((Box.const 1 (-(h : ℤ)) 0 (by omega)).idx p.1 p.2)) =
      (Box.const 1 (-(h : ℤ)) 1 (by omega)).idx p.1
        ⟨p.2.1, by have := p.2.2; simp [Box.const] at this ⊢; omega⟩ := by
  rw [truncOneToFun, Fin.lastCases_castSucc]
  let B₀ := Box.const 1 (-(h : ℤ)) 0 (by omega)
  let B₁ := Box.const 1 (-(h : ℤ)) 1 (by omega)
  change (fun q : Σ i : Fin 1, Fin (B₀.hi i - B₀.lo i).toNat =>
    B₁.idx q.1 ⟨q.2.1, by have := q.2.2; simp [B₀, B₁, Box.const] at this ⊢; omega⟩)
    (finSigmaFinEquiv.symm (B₀.idx p.1 p.2)) = _
  rw [show finSigmaFinEquiv.symm (B₀.idx p.1 p.2) = p from
    Equiv.symm_apply_apply finSigmaFinEquiv p]

/-- The coordinate bijection between `Fin (B₀.dim + 1)` and `Fin B₁.dim` for
`B₀ = Box.const 1 (-h) 0` and `B₁ = Box.const 1 (-h) 1` (`h ≥ 1`), placing the degree-`0` coordinate
last. -/
private def truncOneEquiv (h : ℕ) (hh : 1 ≤ h) :
    Fin ((Box.const 1 (-(h : ℤ)) 0 (by omega)).dim + 1) ≃
      Fin (Box.const 1 (-(h : ℤ)) 1 (by omega)).dim where
  toFun := truncOneToFun h hh
  invFun := truncOneInvFun h hh
  left_inv u := by
    let B₀ := Box.const 1 (-(h : ℤ)) 0 (by omega)
    refine Fin.lastCases ?_ (fun i => ?_) u
    · change truncOneInvFun h hh (truncOneToFun h hh (Fin.last B₀.dim)) = Fin.last B₀.dim
      have hto : truncOneToFun h hh (Fin.last B₀.dim) =
          (Box.const 1 (-(h : ℤ)) 1 (by omega)).idx 0 ⟨h, by simp [Box.const]⟩ :=
        Fin.lastCases_last
      rw [hto]
      dsimp only [truncOneInvFun, Box.idx]
      rw [Equiv.symm_apply_apply finSigmaFinEquiv]
      have hnot : ¬ (h < (B₀.hi 0 - B₀.lo 0).toNat) := by simp [B₀, Box.const]
      exact dite_eq_right hnot
    · change truncOneInvFun h hh (truncOneToFun h hh (Fin.castSucc i)) = Fin.castSucc i
      have hto : truncOneToFun h hh (Fin.castSucc i) =
          (Box.const 1 (-(h : ℤ)) 1 (by omega)).idx (finSigmaFinEquiv.symm i).1
            ⟨(finSigmaFinEquiv.symm i).2.1, by
              have := (finSigmaFinEquiv.symm i).2.2; simp [Box.const] at this ⊢; omega⟩ :=
        Fin.lastCases_castSucc i
      rw [hto]
      dsimp only [truncOneInvFun, Box.idx]
      rw [Equiv.symm_apply_apply finSigmaFinEquiv]
      have hj : (finSigmaFinEquiv.symm i).2.1 <
          (B₀.hi (finSigmaFinEquiv.symm i).1 - B₀.lo (finSigmaFinEquiv.symm i).1).toNat :=
        (finSigmaFinEquiv.symm i).2.2
      rw [dite_eq_left hj]
      congr 1
      exact Equiv.apply_symm_apply finSigmaFinEquiv i
  right_inv w := by
    let B₀ := Box.const 1 (-(h : ℤ)) 0 (by omega)
    dsimp only [truncOneInvFun]
    split_ifs with hj
    · rw [truncOneToFun_castSucc_idx h hh ⟨(finSigmaFinEquiv.symm w).1, ⟨(finSigmaFinEquiv.symm w).2.1, hj⟩⟩]
      exact Equiv.apply_symm_apply finSigmaFinEquiv w
    · change truncOneToFun h hh (Fin.last B₀.dim) = w
      rw [truncOneToFun, Fin.lastCases_last]
      simp only [Box.idx]
      have hp1 : (finSigmaFinEquiv.symm w).1 = 0 := Subsingleton.elim _ _
      have hp2 : (finSigmaFinEquiv.symm w).2.1 = h := by
        have hlt := (finSigmaFinEquiv.symm w).2.2
        simp [Box.const] at hlt hj
        omega
      conv_rhs => rw [← Equiv.apply_symm_apply finSigmaFinEquiv w]
      congr 1
      refine Sigma.ext hp1.symm ?_
      refine (Fin.heq_ext_iff (by rw [hp1])).mpr ?_
      exact hp2.symm

/-- `L.muExpOmega` vanishes on `fn^b(VF/𝒪)`. -/
theorem muExpOmega_eq_zero_of_mem_fnVOIdeal (Φ : FnOmega L.setK) (hΦ : Φ ∈ fnVOIdeal L.setK) :
    L.muExpOmega Φ = 0 := by
  obtain ⟨R, hR, hco⟩ := lemma_3_3_OO Φ.1 hΦ
  obtain ⟨h, hh, l', N, hW₀⟩ := L.exists_worksB_oo R hco
  let B₀ := Box.const 1 (-(h : ℤ)) 0 (by omega)
  let B₁ := Box.const 1 (-(h : ℤ)) 1 (by omega)
  have hW₁ : L.WorksB R B₁ l' N :=
    hW₀.mono L (fun _ => le_rfl) (fun _ => by simp [B₁, Box.const]) le_rfl le_rfl
  rw [L.muExpOmega_eq Φ R h l' N hR hW₁]
  unfold muExpOfAux
  change KR.phasePushAux (coeffSpace (k := k) B₁).toPt (degreeZeroCoordAux h)
      (L.relClass R B₁ l' N) = 0
  rw [L.relClass_change_H R B₀ B₁ rfl (fun _ => by simp [B₀, B₁, Box.const]) l' N hW₀]
  let e := truncOneEquiv h hh
  have hρ : (truncation (k := k) B₀ B₁ rfl (fun _ => by simp [B₀, B₁, Box.const])).hom =
      renameMap (k := k) (e ∘ Fin.castSucc) := by
    change renameMap (k := k) _ = renameMap (k := k) (e ∘ Fin.castSucc)
    congr 1
    funext i
    change _ = truncOneToFun h hh (Fin.castSucc i)
    rw [truncOneToFun, Fin.lastCases_castSucc]
    rfl
  have hj₀ : e (Fin.last B₀.dim) = B₁.idx 0 ⟨h, by simp [B₁, Box.const]⟩ := by
    change truncOneToFun h hh (Fin.last B₀.dim) = _
    rw [truncOneToFun, Fin.lastCases_last]
  exact KR.phasePushAux_pull_rename_eq_zero (e ∘ Fin.castSucc)
    (B₁.idx 0 ⟨h, by simp [B₁, Box.const]⟩) e (fun _ => rfl) hj₀
    (truncation (k := k) B₀ B₁ rfl (fun _ => by simp [B₀, B₁, Box.const])) hρ
    (L.relClass R B₀ l' N)

/-! ### Value on `KRC_K ⊆ fn^b(Ω)` and on `1` -/

omit [CharZero k] in
/-- For a closed point `tuplePoint v`, every residue coordinate `X i` evaluates to `algebraMap k _ (v i)`. -/
theorem residueCoordinate_X_of_eq_tuplePoint {m : ℕ} (v : Fin m → k) (p : Aff k m)
    (hp : p = tuplePoint (k := k) v) (i : Fin m) :
    residueCoordinate p (MvPolynomial.X i) = algebraMap k (ResField m p) (v i) := by
  rw [← residueCoordinate_C p (v i)]
  apply sub_eq_zero.mp
  rw [← RingHom.map_sub]
  have hmem : MvPolynomial.X i - MvPolynomial.C (v i) ∈ p.asIdeal := by
    rw [hp]
    let ev : MvPolynomial (Fin m) k →ₐ[k] k := MvPolynomial.aeval v
    change ev (MvPolynomial.X i - MvPolynomial.C (v i)) = 0
    calc ev (MvPolynomial.X i - MvPolynomial.C (v i))
        = ev (MvPolynomial.X i) - ev (MvPolynomial.C (v i)) := ev.toRingHom.map_sub _ _
      _ = v i - v i := by
          dsimp only [ev]
          rw [MvPolynomial.aeval_X, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
      _ = 0 := sub_self _
  let R : CommRingCat := CommRingCat.of (MvPolynomial (Fin m) k)
  let e := (Scheme.Spec.residueFieldIso R p).commRingCatIsoToRingEquiv.symm
  change e (algebraMap (MvPolynomial (Fin m) k) p.asIdeal.ResidueField _) = 0
  have hq0 : Ideal.Quotient.mk p.asIdeal (MvPolynomial.X i - MvPolynomial.C (v i)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rw [← Ideal.algebraMap_quotient_residueField_mk, hq0]
  exact (e.toRingHom.comp (algebraMap (MvPolynomial (Fin m) k ⧸ p.asIdeal) p.asIdeal.ResidueField)).map_zero

omit [CharZero k] in
/-- Conversely, if every residue coordinate `X i` of `p` equals `algebraMap k _ (v i)`, then
`p = tuplePoint v`. -/
theorem eq_tuplePoint_of_residueCoordinate_X {m : ℕ} (v : Fin m → k) (p : Aff k m)
    (h : ∀ i : Fin m, residueCoordinate p (MvPolynomial.X i) = algebraMap k (ResField m p) (v i)) :
    p = tuplePoint (k := k) v := by
  have hp : tuplePoint (k := k) (fun i => residueCoordinate p (MvPolynomial.X i)) = p := by
    simpa only [Algebra.algebraMap_self, RingHom.id_apply] using
      tuplePoint_residueCoords p (N := ResField m p)
  rw [← hp]
  apply PrimeSpectrum.ext
  ext f
  let evp : MvPolynomial (Fin m) k →ₐ[k] ResField m p :=
    MvPolynomial.aeval (fun i => residueCoordinate p (MvPolynomial.X i))
  let evv : MvPolynomial (Fin m) k →ₐ[k] k := MvPolynomial.aeval v
  change evp f = 0 ↔ evv f = 0
  have hcomp : evp.toRingHom = (algebraMap k (ResField m p)).comp evv.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change evp (MvPolynomial.C c) = algebraMap k (ResField m p) (evv (MvPolynomial.C c))
      simp only [evp, evv, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    · intro i
      change evp (MvPolynomial.X i) = algebraMap k (ResField m p) (evv (MvPolynomial.X i))
      simp only [evp, evv, MvPolynomial.aeval_X, h i]
  have hf := DFunLike.congr_fun hcomp f
  change evp f = algebraMap k (ResField m p) (evv f) at hf
  rw [hf]
  exact map_eq_zero_iff _ (algebraMap k (ResField m p)).injective

/-- Value of `L.muExpOmega` on `c • 𝟙_𝔐` when `c` is the class of an object `U`. -/
theorem muExpOmega_toKCC_cls {d : ℕ} (U : VFObject (L.S.base : Set M) d) :
    L.muExpOmega (algebraMap (FourierSection3.Bdd.KR L.setK) (FnOmega L.setK)
      (Bounded.toKRC L.hc (ModelValueGroup M) (L.S.base : Set M) (Bounded.cls L.hc U))) =
      KR.toExp (ConsSet.pt k) (L.muK (Bounded.cls L.hc U)) := by
  let c : FourierSection3.Bdd.KR L.setK :=
    Bounded.toKRC L.hc (ModelValueGroup M) (L.S.base : Set M) (Bounded.cls L.hc U)
  let R_U : Bounded.Rep (M := M) (L.S.base : Set M) 1 :=
    smulRep L.setK U ⟨[⟨0, Bounded.maxObj L.hc (L.S.base : Set M)⟩], []⟩
  have hmk : (Quotient.mk _ R_U : L.setK.Fun 1) =
      (algebraMap (FourierSection3.Bdd.KR L.setK) (FnOmega L.setK) c).1 := by
    rw [algebraMap_val, ← smulObjFun_eq (S := L.setK) U c rfl (mmFun L.setK)]
    rfl
  obtain ⟨l₀, N₀, hU⟩ := L.exists_cutoff U
  let B₀ := Box.const 1 (-(0 : ℕ) : ℤ) 1 (by omega)
  have hW : L.WorksB R_U B₀ l₀ N₀ := by
    intro Z hZ
    have hZeq : Z = smulHom L.setK U ⟨0, Bounded.maxObj L.hc (L.S.base : Set M)⟩ := by
      simpa [R_U, smulRep] using hZ
    subst hZeq
    let X₀ : VFObject (L.S.base : Set M) (1 + 0) := Bounded.maxObj L.hc (L.S.base : Set M)
    let Wobj : VFObject (L.S.base : Set M) (1 + (0 + d)) :=
      Bounded.permObj (finCongr (Nat.add_assoc 1 0 d)) (VFObject.product L.hc X₀ U)
    change L.IsCutoffB Wobj B₀ l₀ N₀
    have hmem_iff : ∀ (a : Fin 1 → VF M) (u : Fin (0 + d) → VF M)
        (s : Fin (X₀.labels + U.labels) → RVInfinity M),
        (Fin.append a u, s) ∈ Wobj.carrier.carrier ↔
          a 0 ∈ mmSet ∧ (u ∘ (finCongr (Nat.zero_add d)).symm, s ∘ Fin.natAdd X₀.labels) ∈ U.carrier.carrier := by
      intro a u s
      have he : Fin.append a u ∘ finCongr (Nat.add_assoc 1 0 d) =
          Fin.append (a : Fin (1 + 0) → VF M) (u ∘ (finCongr (Nat.zero_add d)).symm) := by
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · have hj : j = 0 := Fin.ext (by omega)
          subst hj; rfl
        · simp only [Function.comp_apply, finCongr_apply, Fin.append_right]
          have hidx : Fin.cast (Nat.add_assoc 1 0 d) (Fin.natAdd (1 + 0) j) =
              Fin.natAdd 1 (Fin.cast (Nat.zero_add d).symm j) := Fin.ext (by simp)
          rw [hidx, Fin.append_right]
          rfl
      change (Fin.append a u ∘ finCongr (Nat.add_assoc 1 0 d), s) ∈
          (mixedProductDomain X₀.carrier U.carrier).carrier ↔ _
      rw [he, mem_mixedProductDomain]
      have ha_eq : (Fin.append (a : Fin (1 + 0) → VF M) (u ∘ (finCongr (Nat.zero_add d)).symm)) ∘
          Fin.castAdd d = a := by
        funext i; exact Fin.append_left _ _ i
      have hu_eq : (Fin.append (a : Fin (1 + 0) → VF M) (u ∘ (finCongr (Nat.zero_add d)).symm)) ∘
          Fin.natAdd (1 + 0) = u ∘ (finCongr (Nat.zero_add d)).symm := by
        funext i; simp [Fin.append_right]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · rw [ha_eq] at h1
          exact (memObj_maxObj (S := L.setK) a).mp ⟨_, h1⟩
        · rw [hu_eq] at h2; exact h2
      · rintro ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · obtain ⟨t, ht⟩ := (memObj_maxObj (S := L.setK) a).mpr h1
          have ht_eq : s ∘ Fin.castAdd U.labels = t :=
            funext fun i => (IsEmpty.false (α := Fin 0) i).elim
          rw [ha_eq, ht_eq]
          exact ht
        · rw [hu_eq]; exact h2
    have hform_eq : ∀ (a : Fin 1 → VF M) (u : Fin (0 + d) → VF M)
        (s : Fin (X₀.labels + U.labels) → RVInfinity M)
        (hZ' : (Fin.append a u, s) ∈ Wobj.carrier.carrier)
        (hU' : (u ∘ (finCongr (Nat.zero_add d)).symm, s ∘ Fin.natAdd X₀.labels) ∈ U.carrier.carrier),
        gammaMapValue Wobj.form ⟨(Fin.append a u, s), hZ'⟩ =
          gammaMapValue U.form ⟨(u ∘ (finCongr (Nat.zero_add d)).symm, s ∘ Fin.natAdd X₀.labels), hU'⟩ := by
      intro a u s hZ' hU'
      have hprod := productForm_value L.hc X₀ U (Fin.append a u ∘ finCongr (Nat.add_assoc 1 0 d)) s hZ'
      refine hprod.trans ?_
      have h1 : ∀ x, gammaMapValue X₀.form x = 1 := fun _ => rfl
      rw [h1, one_mul]
      refine gmv_congr U _ hU' (Prod.ext (funext fun i => ?_) rfl)
      change Fin.append a u (Fin.cast (Nat.add_assoc 1 0 d) (Fin.natAdd (1 + 0) i)) =
        u ((finCongr (Nat.zero_add d)).symm i)
      rw [show Fin.cast (Nat.add_assoc 1 0 d) (Fin.natAdd (1 + 0) i) =
        Fin.natAdd 1 ((finCongr (Nat.zero_add d)).symm i) from Fin.ext (by simp),
        Fin.append_right]
    refine ⟨hU.1, fun p hp => ?_, fun x y s hy1 hy2 => ?_⟩
    · let a : Fin 1 → VF M := fun i => p.1 (Fin.castAdd (0 + d) i)
      let u : Fin (0 + d) → VF M := fun i => p.1 (Fin.natAdd 1 i)
      have hp_eq : p.1 = Fin.append a u := (Fin.append_castAdd_natAdd (f := p.1)).symm
      have hp' : (Fin.append a u, p.2) ∈ Wobj.carrier.carrier := by rwa [← hp_eq]
      obtain ⟨ha, hu⟩ := (hmem_iff a u p.2).mp hp'
      refine ⟨fun i => ?_, fun i => ?_⟩
      · rw [Subsingleton.elim i 0]
        change (L.vt ^ (-(0 : ℕ) : ℤ)).val ≤ vfValue (a 0)
        rw [Nat.cast_zero, neg_zero, L.vt_zpow_zero_val]
        exact le_of_lt ha
      · simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
          hU.2.1 _ hu (finCongr (Nat.zero_add d) i)
    · let a : Fin 1 → VF M := fun i => x (Fin.castAdd (0 + d) i)
      let u : Fin (0 + d) → VF M := fun i => x (Fin.natAdd 1 i)
      let da : Fin 1 → VF M := fun i => y (Fin.castAdd (0 + d) i)
      let du : Fin (0 + d) → VF M := fun i => y (Fin.natAdd 1 i)
      have hx_eq : x = Fin.append a u := (Fin.append_castAdd_natAdd (f := x)).symm
      have hxy_eq : x + y = Fin.append (a + da) (u + du) := by
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simp [a, da, Fin.append_left]
        · simp [u, du, Fin.append_right]
      have hda : da 0 ∈ mmSet := L.mem_mmSet_of_vt_zpow_one (hy1 0)
      have hmm_iff : a 0 ∈ mmSet ↔ (a + da) 0 ∈ mmSet :=
        ⟨fun h => add_mem_mmSet h hda, fun h => by
          have := sub_mem_mmSet h hda
          simpa using this⟩
      have hU_step := hU.2.2 (u ∘ (finCongr (Nat.zero_add d)).symm)
        (du ∘ (finCongr (Nat.zero_add d)).symm) (s ∘ Fin.natAdd X₀.labels)
        (fun i => hy2 ((finCongr (Nat.zero_add d)).symm i))
      have hiff : (x, s) ∈ Wobj.carrier.carrier ↔ (x + y, s) ∈ Wobj.carrier.carrier := by
        rw [hxy_eq, hx_eq, hmem_iff, hmem_iff]
        exact and_congr hmm_iff hU_step.1
      refine ⟨hiff, fun hx hxy => ?_⟩
      have hx' : (Fin.append a u, s) ∈ Wobj.carrier.carrier := by rwa [← hx_eq]
      have hxy' : (Fin.append (a + da) (u + du), s) ∈ Wobj.carrier.carrier := by rwa [← hxy_eq]
      have hu1 := ((hmem_iff a u s).mp hx').2
      have hu2 := ((hmem_iff (a + da) (u + du) s).mp hxy').2
      calc gammaMapValue Wobj.form ⟨(x, s), hx⟩
          = gammaMapValue Wobj.form ⟨(Fin.append a u, s), hx'⟩ :=
            gmv_congr Wobj hx hx' (Prod.ext hx_eq rfl)
        _ = gammaMapValue U.form ⟨(u ∘ (finCongr (Nat.zero_add d)).symm, s ∘ Fin.natAdd X₀.labels), hu1⟩ :=
            hform_eq a u s hx' hu1
        _ = gammaMapValue U.form ⟨((u + du) ∘ (finCongr (Nat.zero_add d)).symm, s ∘ Fin.natAdd X₀.labels), hu2⟩ :=
            hU_step.2 hu1 hu2
        _ = gammaMapValue Wobj.form ⟨(Fin.append (a + da) (u + du), s), hxy'⟩ :=
            (hform_eq (a + da) (u + du) s hxy' hu2).symm
        _ = gammaMapValue Wobj.form ⟨(x + y, s), hxy⟩ :=
            gmv_congr Wobj hxy' hxy (Prod.ext hxy_eq.symm rfl)
  rw [L.muExpOmega_eq _ R_U 0 l₀ N₀ hmk hW]
  have hrel : L.relClass R_U B₀ l₀ N₀ =
      KR.push (ptHom (fun _ : Fin B₀.dim => (0 : k))) (L.muK (Bounded.cls L.hc U)) := by
    apply KVar.eq_of_fibre (coeffSpace (k := k) B₀)
    intro p
    let p0 : Aff k B₀.dim := p.1
    obtain ⟨E⟩ := L.exists_ext_resField B₀.dim p0
    rw [L.proposition_4_10_1 R_U B₀ l₀ N₀ hW p E]
    have hval : R_U.value L.hc (ModelValueGroup M) (pointTuple p0 E) =
        toPt L.setK (pointTuple p0 E) c *
          Setting.Fun.value L.setK (mmFun L.setK) (pointTuple p0 E) :=
      smulRep_value L.setK U ⟨[⟨0, Bounded.maxObj L.hc (L.S.base : Set M)⟩], []⟩ (pointTuple p0 E)
    let idx0 : Fin B₀.dim := B₀.idx 0 ⟨0, by simp [B₀, Box.const]⟩
    have hpt0 : pointTuple p0 E 0 =
        E.LF.ι (HahnSeries.single (0 : ℤ) (residueCoordinate p0 (MvPolynomial.X idx0))) := by
      change E.LF.ι (∑ j : Fin (B₀.hi 0 - B₀.lo 0).toNat,
        HahnSeries.single (B₀.lo 0 + (j : ℤ))
          (((Aff k B₀.dim).Γevaluation p0).hom
            ((Scheme.ΓSpecIso _).inv.hom (MvPolynomial.X (B₀.idx 0 j))))) = _
      congr 1
      have hlen : (B₀.hi 0 - B₀.lo 0).toNat = 1 := by simp [B₀, Box.const]
      let j0 : Fin (B₀.hi 0 - B₀.lo 0).toNat := ⟨0, by omega⟩
      rw [Finset.sum_eq_single j0]
      · have hdeg : B₀.lo 0 + (j0 : ℤ) = 0 := by simp [B₀, Box.const, j0]
        rw [hdeg, ← residueCoordinate_eq_Γevaluation p0 (MvPolynomial.X (B₀.idx 0 j0))]
      · intro j _ hj
        exfalso; apply hj; apply Fin.ext; have := j.2; omega
      · intro h; exact absurd (Finset.mem_univ j0) h
    by_cases hp : p0 = tuplePoint (k := k) (fun _ : Fin B₀.dim => (0 : k))
    · rw [KR.fibre_push_ptHom_eq _ p hp]
      have hc0 : residueCoordinate p0 (MvPolynomial.X idx0) = 0 := by
        rw [residueCoordinate_X_of_eq_tuplePoint (fun _ => (0 : k)) p0 hp idx0, map_zero]
      have hmm : pointTuple p0 E 0 ∈ mmSet := by
        rw [hpt0, hc0, map_zero, map_zero]
        exact zero_mem_mmSet
      rw [hval, mmFun_value_mem _ hmm, mul_one]
      change E.LF.muKRC (Bounded.baseChangeKRC L.hc (ModelValueGroup M)
          (adjoinPt_pointTuple_subset p0 E)
          (Bounded.baseChangeKRC L.hc (ModelValueGroup M)
            (Bounded.subset_adjoinPt (L.S.base : Set M) (pointTuple p0 E)) c)) =
        KR.baseChangePt (ResField B₀.dim p0) (L.muK (Bounded.cls L.hc U))
      rw [baseChangeKRC_baseChangeKRC, L.proposition_4_7_2_KRC _ E c, L.muKRC_toKRC]
    · rw [KR.fibre_push_ptHom_ne _ p hp]
      have hne0 : residueCoordinate p0 (MvPolynomial.X idx0) ≠ 0 := by
        intro hc0
        apply hp
        apply eq_tuplePoint_of_residueCoordinate_X
        intro i
        have hi : i = idx0 := by
          have hdim : B₀.dim = 1 := by simp [B₀, Box.dim, Box.const]
          apply Fin.ext
          have hi' := i.2
          have h0' := idx0.2
          omega
        rw [hi, hc0, map_zero]
      have hnotmm : pointTuple p0 E 0 ∉ mmSet := by
        rw [hpt0, E.LF.mem_mmSet_of_iota]
        intro hcoeff
        have h0 := hcoeff 0 le_rfl
        rw [HahnSeries.coeff_single_same] at h0
        exact hne0 h0
      rw [hval, mmFun_value_not_mem _ hnotmm, mul_zero, map_zero, map_zero]
  unfold muExpOfAux
  change KR.phasePushAux (coeffSpace (k := k) B₀).toPt (degreeZeroCoordAux 0)
      (L.relClass R_U B₀ l₀ N₀) = _
  rw [hrel, KR.phasePushAux_push_ptHom]
  have haeval0 :
      MvPolynomial.aeval (R := k) (fun _ : Fin B₀.dim => (0 : k)) (degreeZeroCoordAux (k := k) 0) = 0 := by
    simp [degreeZeroCoordAux]
  refine (congrArg (fun x => KR.phasePushAux (ConsSet.pt k).toPt (MvPolynomial.C x)
      (L.muK (Bounded.cls L.hc U))) haeval0).trans ?_
  rw [map_zero]
  exact KR.phasePushAux_toPt_zero (L.muK (Bounded.cls L.hc U))

/-- `L.muExpOmega` extends `KR.toExp ∘ L.muKRC` on `KRC_K ⊆ fn^b(Ω)`. -/
theorem muExpOmega_toKCC (c : FourierSection3.Bdd.KR L.setK) :
    L.muExpOmega (algebraMap (FourierSection3.Bdd.KR L.setK) (FnOmega L.setK) c) =
      KR.toExp (ConsSet.pt k) (L.muKRC c) := by
  obtain ⟨x, rfl⟩ := Bounded.dehom_surjective _ c
  have hx := Bounded.mem_closure_classSet L.hc (ModelValueGroup M) x
  induction hx using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨d, U, rfl⟩ := hy
    exact L.muExpOmega_toKCC_cls U
  | zero =>
    rw [map_zero, map_zero, map_zero, map_zero, L.muExpOmega_zero]
  | add y z _ _ hy hz =>
    rw [map_add, map_add, map_add, map_add, L.muExpOmega_add, hy, hz]
  | neg y _ hy =>
    rw [map_neg, map_neg, map_neg, map_neg, L.muExpOmega_neg, hy]

/-- `L.muExpOmega 1 = 1`. -/
theorem muExpOmega_one : L.muExpOmega 1 = 1 := by
  have h := L.muExpOmega_toKCC 1
  rwa [map_one, map_one, map_one] at h

/-! ### Value on `e_a = 𝟙_{a + 𝔐}` -/

/-- Value of `L.muExpOmega` on `e_a = 𝟙_{a + 𝔐}` for `a = L.ι f` (`f ∈ k((t))`). -/
theorem muExpOmega_ecFun (f : LaurentSeries k) (ha : (L.ι f).val ∈ (L.S.base : Set M)) :
    L.muExpOmega ⟨ecFun L.setK (L.ι f) ha, ecFun_inv (L.ι f) ha⟩ =
      Kι _ true (K0.phased (ConsSet.pt k) (MvPolynomial.C (f.coeff 0))
        (fun h => absurd h (by simp))) := by
  let a : VF M := L.ι f
  let h : ℕ := (-f.order).toNat
  have hord : f = 0 ∨ -(h : ℤ) ≤ f.order := by
    by_cases hf : f = 0
    · exact Or.inl hf
    · right; dsimp only [h]; omega
  let B := Box.const 1 (-(h : ℤ)) 1 (by omega)
  let τ := L.setK.translation (cst a) (fun _ => ha)
  let X₀ : VFObject (L.S.base : Set M) (1 + 0) := Bounded.maxObj L.hc (L.S.base : Set M)
  let R_a : Bounded.Rep (M := M) (L.S.base : Set M) 1 :=
    Bounded.Rep.push τ ⟨[⟨0, X₀⟩], []⟩
  have hmk : (Quotient.mk _ R_a : L.setK.Fun 1) = ecFun L.setK a ha := rfl
  have hW : L.WorksB R_a B 0 1 := by
    intro Z hZ
    have hZeq : Z = ⟨0, τ.push 0 X₀⟩ := by
      simpa [R_a, Bounded.Rep.push, Bounded.HomRep.push] using hZ
    subst hZeq
    let Wobj : VFObject (L.S.base : Set M) (1 + 0) := τ.push 0 X₀
    change L.IsCutoffB Wobj B 0 1
    have hZ_spec : ∀ (x : Fin 1 → VF M) (z : Fin 0 → VF M) (s : Fin Wobj.labels → RVInfinity M),
        ((Fin.append x z, s) ∈ Wobj.carrier.carrier ↔ x 0 - a ∈ mmSet) ∧
        ∀ hp : (Fin.append x z, s) ∈ Wobj.carrier.carrier,
          gammaMapValue Wobj.form ⟨(Fin.append x z, s), hp⟩ = 1 := by
      intro x z s
      have E := τ.fibre 0 X₀ x
      have hiff : (Fin.append x z, s) ∈ Wobj.carrier.carrier ↔ x 0 - a ∈ mmSet := by
        refine (obj_eq_mem E (z, s)).trans ?_
        show (Fin.append (x - cst a) z, _) ∈ X₀.carrier.carrier ↔ _
        rw [append_elim0]
        constructor
        · intro hmem; exact (memObj_maxObj (S := L.setK) (x - cst a)).mp ⟨_, hmem⟩
        · intro hmm
          obtain ⟨t, ht⟩ := (memObj_maxObj (S := L.setK) (x - cst a)).mpr hmm
          have heq : s ∘ Fin.cast (congrArg VFObject.labels E).symm = t :=
            funext fun i => (IsEmpty.false (α := Fin 0) i).elim
          rwa [heq]
      refine ⟨hiff, fun hp => ?_⟩
      have hq := (obj_eq_mem E (z, s)).mp hp
      exact (obj_eq_form E (z, s) hp hq).trans rfl
    refine ⟨by omega, fun p hp => ⟨fun i => ?_, fun i => i.elim0⟩, fun x y s hy1 _ => ?_⟩
    · let x₁ : Fin 1 → VF M := fun j => p.1 (Fin.castAdd 0 j)
      let z : Fin 0 → VF M := fun j => p.1 (Fin.natAdd 1 j)
      have hp_eq : p.1 = Fin.append x₁ z := (Fin.append_castAdd_natAdd (f := p.1)).symm
      have hp' : (Fin.append x₁ z, p.2) ∈ Wobj.carrier.carrier := by rwa [← hp_eq]
      have hmm : x₁ 0 - a ∈ mmSet := (hZ_spec x₁ z p.2).1.mp hp'
      rw [Subsingleton.elim i 0]
      change (L.vt ^ (-(h : ℤ))).val ≤ vfValue (x₁ 0)
      have h1 : (L.vt ^ (-(h : ℤ))).val ≤ vfValue (x₁ 0 - a) :=
        ((L.vt_zpow_le_iff (-(h : ℤ)) 0).mpr (by omega)).trans
          (by rw [L.vt_zpow_zero_val]; exact le_of_lt hmm)
      have h2 : (L.vt ^ (-(h : ℤ))).val ≤ vfValue a :=
        (L.vt_zpow_le_vfValue_iota_iff (-(h : ℤ)) f).mpr hord
      have hadd := L.vt_zpow_le_vfValue_add h1 h2
      rwa [sub_add_cancel] at hadd
    · let x₁ : Fin 1 → VF M := fun j => x (Fin.castAdd 0 j)
      let y₁ : Fin 1 → VF M := fun j => y (Fin.castAdd 0 j)
      have hx_eq : x = Fin.append x₁ Fin.elim0 := by
        funext j; have hj : j = 0 := Fin.ext (by omega); subst hj; rfl
      have hxy_eq : x + y = Fin.append (x₁ + y₁) Fin.elim0 := by
        funext j; have hj : j = 0 := Fin.ext (by omega); subst hj; rfl
      have hy_mm : y₁ 0 ∈ mmSet := L.mem_mmSet_of_vt_zpow_one (hy1 0)
      have hiff : (x, s) ∈ Wobj.carrier.carrier ↔ (x + y, s) ∈ Wobj.carrier.carrier := by
        rw [hxy_eq, hx_eq, (hZ_spec x₁ Fin.elim0 s).1, (hZ_spec (x₁ + y₁) Fin.elim0 s).1]
        have heq : (x₁ + y₁) 0 - a = (x₁ 0 - a) + y₁ 0 := by simp [add_sub_right_comm]
        rw [heq]
        exact ⟨fun hm => add_mem_mmSet hm hy_mm, fun hm => by
          have := sub_mem_mmSet hm hy_mm; simpa using this⟩
      refine ⟨hiff, fun hx hxy => ?_⟩
      have hx' : (Fin.append x₁ Fin.elim0, s) ∈ Wobj.carrier.carrier := by rwa [← hx_eq]
      have hxy' : (Fin.append (x₁ + y₁) Fin.elim0, s) ∈ Wobj.carrier.carrier := by rwa [← hxy_eq]
      calc gammaMapValue Wobj.form ⟨(x, s), hx⟩
          = gammaMapValue Wobj.form ⟨(Fin.append x₁ Fin.elim0, s), hx'⟩ :=
            gmv_congr Wobj hx hx' (Prod.ext hx_eq rfl)
        _ = 1 := (hZ_spec x₁ Fin.elim0 s).2 hx'
        _ = gammaMapValue Wobj.form ⟨(Fin.append (x₁ + y₁) Fin.elim0, s), hxy'⟩ :=
            ((hZ_spec (x₁ + y₁) Fin.elim0 s).2 hxy').symm
        _ = gammaMapValue Wobj.form ⟨(x + y, s), hxy⟩ :=
            gmv_congr Wobj hxy' hxy (Prod.ext hxy_eq.symm rfl)
  rw [L.muExpOmega_eq _ R_a h 0 1 hmk hW]
  let v_f : Fin B.dim → k := fun u => f.coeff (-(h : ℤ) + ((finSigmaFinEquiv.symm u).2 : ℤ))
  have hrel : L.relClass R_a B 0 1 = KR.push (ptHom v_f) 1 := by
    apply KVar.eq_of_fibre (coeffSpace (k := k) B)
    intro p
    let p0 : Aff k B.dim := p.1
    obtain ⟨E⟩ := L.exists_ext_resField B.dim p0
    rw [L.proposition_4_10_1 R_a B 0 1 hW p E]
    let F := ResField B.dim p0
    let g_p : LaurentSeries F :=
      ∑ j : Fin (B.hi 0 - B.lo 0).toNat,
        HahnSeries.single (-(h : ℤ) + (j : ℤ)) (residueCoordinate p0 (MvPolynomial.X (B.idx 0 j)))
    have hpt_eq : pointTuple p0 E 0 = E.LF.ι g_p := by
      change E.LF.ι (∑ j : Fin (B.hi 0 - B.lo 0).toNat,
        HahnSeries.single (B.lo 0 + (j : ℤ))
          (((Aff k B.dim).Γevaluation p0).hom
            ((Scheme.ΓSpecIso _).inv.hom (MvPolynomial.X (B.idx 0 j))))) = _
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← residueCoordinate_eq_Γevaluation p0 (MvPolynomial.X (B.idx 0 j))]
      rfl
    have hdiff_eq : pointTuple p0 E 0 - a = E.LF.ι (g_p - f.map (algebraMap k F)) := by
      rw [hpt_eq, show a = E.LF.ι (f.map (algebraMap k F)) from (E.comp f).symm, map_sub]
    have hval_eq : R_a.value L.hc (ModelValueGroup M) (pointTuple p0 E) =
        Setting.Fun.value L.setK (ecFun L.setK a ha) (pointTuple p0 E) := rfl
    by_cases hp : p0 = tuplePoint (k := k) v_f
    · rw [KR.fibre_push_ptHom_eq v_f p hp, map_one]
      have hmm : pointTuple p0 E 0 - a ∈ mmSet := by
        rw [hdiff_eq, E.LF.mem_mmSet_of_iota]
        intro n hn
        rw [HahnSeries.coeff_sub, coeff_sum_single, HahnSeries.map_coeff]
        by_cases hn_ge : -(h : ℤ) ≤ n
        · have hcond : -(h : ℤ) ≤ n ∧ n < -(h : ℤ) + ((B.hi 0 - B.lo 0).toNat : ℤ) := by
            refine ⟨hn_ge, ?_⟩
            have : ((B.hi 0 - B.lo 0).toNat : ℤ) = (h : ℤ) + 1 := by simp [B, Box.const]; omega
            omega
          rw [dite_eq_left hcond, residueCoordinate_X_of_eq_tuplePoint v_f p0 hp]
          dsimp only [v_f, Box.idx]
          rw [Equiv.symm_apply_apply finSigmaFinEquiv]
          have hdeg : -(h : ℤ) + (((n - -(h : ℤ)).toNat : ℕ) : ℤ) = n := by omega
          rw [hdeg, sub_self]
        · have hcond : ¬ (-(h : ℤ) ≤ n ∧ n < -(h : ℤ) + ((B.hi 0 - B.lo 0).toNat : ℤ)) :=
            fun hc => hn_ge hc.1
          rw [dite_eq_right hcond]
          have hfc : f.coeff n = 0 := by
            rcases hord with hf0 | hle
            · rw [hf0, HahnSeries.coeff_zero]
            · exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
          rw [hfc, map_zero, sub_self]
      rw [hval_eq, ecFun_value_mem a ha (pointTuple p0 E) hmm, map_one, map_one]
    · rw [KR.fibre_push_ptHom_ne v_f p hp]
      have hnotmm : pointTuple p0 E 0 - a ∉ mmSet := by
        rw [hdiff_eq, E.LF.mem_mmSet_of_iota]
        intro hall
        apply hp
        apply eq_tuplePoint_of_residueCoordinate_X v_f p0
        intro u
        let j := (finSigmaFinEquiv.symm u).2
        have hu : u = B.idx 0 j := by
          have h1 : (finSigmaFinEquiv.symm u).1 = 0 := Subsingleton.elim _ _
          conv_lhs => rw [← Equiv.apply_symm_apply finSigmaFinEquiv u]
          simp only [Box.idx]
          congr 1
          exact Sigma.ext h1 (Fin.heq_ext_iff (by rw [h1]) |>.mpr rfl)
        let n : ℤ := -(h : ℤ) + (j : ℤ)
        have hn : n ≤ 0 := by
          have hj := j.2
          simp [B, Box.const] at hj
          dsimp only [n]; omega
        have h0 := hall n hn
        rw [HahnSeries.coeff_sub, coeff_sum_single, HahnSeries.map_coeff] at h0
        have hcond : -(h : ℤ) ≤ n ∧ n < -(h : ℤ) + ((B.hi 0 - B.lo 0).toNat : ℤ) := by
          have hj := j.2
          dsimp only [n]
          have hlen : ((B.hi 0 - B.lo 0).toNat : ℤ) = (h : ℤ) + 1 := by simp [B, Box.const]; omega
          simp [B, Box.const] at hj
          omega
        rw [dite_eq_left hcond] at h0
        have hj_eq : (⟨(n - -(h : ℤ)).toNat, by omega⟩ : Fin (B.hi 0 - B.lo 0).toNat) = j := by
          apply Fin.ext; dsimp only [n]; omega
        rw [hj_eq, ← hu] at h0
        exact sub_eq_zero.mp h0
      rw [hval_eq, ecFun_value_not_mem a ha (pointTuple p0 E) hnotmm, map_zero, map_zero]
  unfold muExpOfAux
  change KR.phasePushAux (coeffSpace (k := k) B).toPt (degreeZeroCoordAux h)
      (L.relClass R_a B 0 1) = _
  rw [hrel, KR.phasePushAux_push_ptHom]
  have haeval : MvPolynomial.aeval (R := k) v_f (degreeZeroCoordAux (k := k) h) = f.coeff 0 := by
    simp only [degreeZeroCoordAux, MvPolynomial.aeval_X, v_f, Box.idx]
    rw [Equiv.symm_apply_apply finSigmaFinEquiv]
    have h0 : -(h : ℤ) + (h : ℤ) = 0 := neg_add_cancel _
    exact congrArg f.coeff h0
  refine (congrArg (fun x => KR.phasePushAux (ConsSet.pt k).toPt (MvPolynomial.C x)
      (1 : KVarPt k)) haeval).trans ?_
  exact KR.phasePushAux_toPt_C_one (f.coeff 0)

end LaurentSetting

/-! ### Base change of `kccExp` -/

omit [CharZero (VF M)] in
/-- Base change of `KCC` preserves `kccExp`. -/
theorem kccBc_kccExp {S T : FourierSection2.Setting M} (hST : (S.C.base : Set M) ⊆ T.C.base)
    (a : VF M) (ha : a.val ∈ (S.C.base : Set M)) :
    FourierSection5.Bdd.kccBc hST (kccExp S a ha) = kccExp T a (hST ha) := by
  rw [kccExp, kccExp, FourierSection5.Bdd.kccBc_mk]
  refine congrArg (Ideal.Quotient.mk (fnVOIdeal T)) (Subtype.ext ?_)
  change funBc S T hST (ecFun S a ha) = ecFun T a (hST ha)
  refine Setting.Fun.ext fun x => ?_
  rw [funBc_value]
  by_cases hx : x 0 - a ∈ mmSet
  · rw [ecFun_value_mem a ha x hx, ecFun_value_mem a (hST ha) x hx, map_one]
  · rw [ecFun_value_not_mem a ha x hx, ecFun_value_not_mem a (hST ha) x hx, map_zero]

end SpecializingHK.PaperIII.Section4
