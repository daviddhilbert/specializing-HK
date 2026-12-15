import SpecializingHK.PaperIII.Section4.Exp
import SpecializingHK.PaperIII.Section4.RelAux1
import SpecializingHK.PaperIII.Section4.RelAux2
import SpecializingHK.PaperIII.Section4.RelAux3
import SpecializingHK.PaperIII.Section4.RelAux4
import SpecializingHK.PaperIII.Section4.RelAux5
import SpecializingHK.PaperIII.Section4.RelAux6
import SpecializingHK.PaperIII.Section4.RelAux7
import SpecializingHK.PaperIII.Section4.RelAux8
import SpecializingHK.PaperIII.Section4.RelAux9
import SpecializingHK.PaperIII.Section4.RelAux10
import SpecializingHK.PaperIII.Section4.RelAux11
import SpecializingHK.PaperIII.Section4.RelAux12
import SpecializingHK.PaperIII.Section4.RelAux14
import SpecializingHK.PaperIII.Section4.RelAux15
import FourierSection3.BoundedFubiniIFn
import FourierSection3.BoundedIntegrable
import FourierSection3.BoundedCoVIFn
import FourierSection4.BoundedFourierIFn
import FourierSection4.BoundedProduct

/-!
# Paper III, Section 4: relative exponential classes (Proposition 4.15)

Let `A ⊆ VF^m` be definable over `K` and `f ∈ fn(A, KCC)` over `K` (Fourier-ACVF's `IFn`, functions
in `fn(VF^{1+m}, KRC)` invariant under `𝔪` in the phase variable, modulo those invariant under `𝒪`).
A representative `f̃` is given by objects `𝐗_i` of `μVF^⋄[1 + m + k_i]`; in Fourier-ACVF the phase
variable is the **first** coordinate (the paper puts it last). A box `B` with cutoffs for the
variables of `A` (the paper's `(l_A, H_A)`, or blocks of variables), a box `𝔠(0, l_Φ)` with cutoff
`H_Φ` (`l_Φ ≤ 0 < H_Φ`) for the phase variable and a box and cutoff `(l', N)` for the other variables
**work** for `f` if they work for the objects of some representative (`WorkData`, `Works`). Then, with
`D_A = 𝔸^{dim B}`, `D_Φ = 𝔸^{H_Φ - l_Φ}` and `d_0` the coordinate of `D_Φ` of degree `0`,

  `μ^exp_{/D_A}(f) = 𝕃^{1 - H_Φ} P(I_{f̃/(D_A × D_Φ)}) ∈ 𝐊^exp_{D_A}`,
  `P[Y → D_A × D_Φ] = [Y → D_A, d_0 ∘ ρ]` (`KR.phasePush`).

**Proposition 4.15.**
1. (`proposition_4_15_1`, `_1_indep`, `_1_point`, `_1_H`, `_1_l`) The fibre of `μ^exp_{/D_A}(f)` at a
   point `p` of `D_A` is `μ^exp_{E_κ(p)}(f(a_p))`; so `μ^exp_{/D_A}(f)` depends only on `f` and the box;
   for `m = 0` it is `μ^exp_K(f)`; enlarging the cutoff gives the pull-back along the truncation,
   lowering the box the push-forward along the embedding of coefficient spaces.
2. (`proposition_4_15_2`) Sums and products (`mulIFn`, the convolution in the phase variable).
3. (`proposition_4_15_3`, `_3_integral`) Fubini: `μ^exp_{/D_B}(∫_A f) = 𝕃^{m(1/2 - H_A)} (pr_{D_B})_! μ^exp_{/D_A × D_B}(f)`,
   and `μ^exp_K(∫_A f) = 𝕃^{m(1/2 - H_A)} π_! μ^exp_{/D_A}(f)`.
4. (`proposition_4_15_4`, `_4_integral`) Affine substitutions `φ(x) = x a + b`, `a ∈ GL_m(K)`,
   `b ∈ K^m`: `μ^exp_{/D'}(f ∘ φ) = φ_D^* μ^exp_{/D}(f)`, and
   `μ^exp_K(∫ f ∘ φ) = 𝕃^{v(det a)} μ^exp_K(∫ f)`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language Polynomial
open AlgebraicGeometry CategoryTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecializingHK.PaperI.Section2
open FourierSection2
open FourierSection3.Bdd (IFn IRep integralIFn innerIFn permIFn ext0)
open FourierSection4.Bdd (valueKCC mulIFn)

namespace SpecializingHK.PaperIII.Section4

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] [CharZero (DiamondIntegral.Section2.VF M)]
variable {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)

namespace LaurentSetting

/-- The coordinate of the first block `B` inside `Box.append B B'`. -/
def Box.appendLeftIdx {m m' : ℕ} (B : Box m) (B' : Box m') (c : Fin B.dim) :
    Fin (Box.append B B').dim :=
  (Box.append B B').idx (Fin.castAdd m' (finSigmaFinEquiv.symm c).1)
    (Fin.cast (by simp [Box.append]) (finSigmaFinEquiv.symm c).2)

/-- The coordinate of the second block `B'` inside `Box.append B B'`. -/
def Box.appendRightIdx {m m' : ℕ} (B : Box m) (B' : Box m') (c : Fin B'.dim) :
    Fin (Box.append B B').dim :=
  (Box.append B B').idx (Fin.natAdd m (finSigmaFinEquiv.symm c).1)
    (Fin.cast (by simp [Box.append]) (finSigmaFinEquiv.symm c).2)

private theorem Box.appendLeftIdx_idx {m m' : ℕ} (B : Box m) (B' : Box m')
    (i : Fin m) (j : Fin (B.hi i - B.lo i).toNat) :
    B.appendLeftIdx B' (B.idx i j) = (B.append B').idx (Fin.castAdd m' i)
      (Fin.cast (by simp only [Box.append, Fin.append_left]) j) := by
  let e : (Σ a, Fin (B.hi a - B.lo a).toNat) ≃ Fin B.dim := finSigmaFinEquiv
  exact congrArg
    (fun p : Σ i, Fin (B.hi i - B.lo i).toNat =>
      (B.append B').idx (Fin.castAdd m' p.1)
        (Fin.cast (by simp only [Box.append, Fin.append_left]) p.2))
    (e.symm_apply_apply ⟨i, j⟩)

private theorem Box.appendRightIdx_idx {m m' : ℕ} (B : Box m) (B' : Box m')
    (i : Fin m') (j : Fin (B'.hi i - B'.lo i).toNat) :
    B.appendRightIdx B' (B'.idx i j) = (B.append B').idx (Fin.natAdd m i)
      (Fin.cast (by simp only [Box.append, Fin.append_right]) j) := by
  let e : (Σ a, Fin (B'.hi a - B'.lo a).toNat) ≃ Fin B'.dim := finSigmaFinEquiv
  exact congrArg
    (fun p : Σ i, Fin (B'.hi i - B'.lo i).toNat =>
      (B.append B').idx (Fin.natAdd m p.1)
        (Fin.cast (by simp only [Box.append, Fin.append_right]) p.2))
    (e.symm_apply_apply ⟨i, j⟩)

/-- The morphism `𝔸^n_k → 𝔸^m_k`, `z ↦ (z_{f(1)}, …, z_{f(m)})`, for `f : Fin m → Fin n`. -/
def ConsSet.homOfRename {m n : ℕ} (f : Fin m → Fin n) :
    ConsSet.Hom (ConsSet.univ k n) (ConsSet.univ k m) :=
  ⟨Spec.map (CommRingCat.ofHom (MvPolynomial.rename f).toRingHom), by
    simp only [ConsSet.univ, affStr, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact (MvPolynomial.rename f).commutes x, fun _ _ => Set.mem_univ _⟩

/-- The box of the phase variable (first) and the variables of `A`. -/
def phaseBox {m : ℕ} (lΦ HΦ : ℤ) (hΦ : lΦ < HΦ) (B : Box m) : Box (1 + m) :=
  Box.append (Box.const 1 lΦ HΦ hΦ) B

/-- The projection `D_Φ × D_A → D_A` forgetting the coefficients of the phase variable. -/
def dropPhase {m : ℕ} (lΦ HΦ : ℤ) (hΦ : lΦ < HΦ) (B : Box m) :
    ConsSet.Hom (coeffSpace (k := k) (phaseBox lΦ HΦ hΦ B)) (coeffSpace B) :=
  ConsSet.homOfRename (Box.appendRightIdx (Box.const 1 lΦ HΦ hΦ) B)

/-- The coordinate `d_0` of `D_Φ`: the coefficient of degree `0` of the phase variable. -/
def degZeroPhase {m : ℕ} (lΦ HΦ : ℤ) (hΦ : lΦ < HΦ) (hl : lΦ ≤ 0) (hH : 0 < HΦ) (B : Box m) :
    MvPolynomial (Fin (phaseBox lΦ HΦ hΦ B).dim) k :=
  MvPolynomial.X (Box.appendLeftIdx (Box.const 1 lΦ HΦ hΦ) B
    ((Box.const 1 lΦ HΦ hΦ).idx 0 ⟨(-lΦ).toNat, by simp only [Box.const]; omega⟩))

/-- `𝕃^{1 - H_Φ} P(I_{f̃/(D_A × D_Φ)})` for a representative `R` of `f̃`. -/
def muExpRelOf {m : ℕ} (R : Bounded.Rep (M := M) (L.S.base : Set M) (1 + m)) (B : Box m)
    (lΦ HΦ : ℤ) (hΦ : lΦ < HΦ) (hl : lΦ ≤ 0) (hH : 0 < HΦ) (l' N : ℤ) : KExp (coeffSpace (k := k) B) :=
  KL _ true (1 - HΦ) *
    KR.phasePush (dropPhase lΦ HΦ hΦ B) (degZeroPhase lΦ HΦ hΦ hl hH B)
      (L.relClass R (phaseBox lΦ HΦ hΦ B) l' N)

/-- **The box `B` works for `f`**: a representative of `f` together with boxes and cutoffs for the
phase variable and the other variables. -/
structure WorkData {m : ℕ} (f : IFn L.SetK m) (B : Box m) where
  /-- the representative `f̃ ∈ fn(VF^{1+m}, KRC)`, phase variable first -/
  F : IRep L.SetK m
  hF : Submodule.Quotient.mk F = f
  /-- a representative of `f̃` by objects -/
  R : Bounded.Rep (M := M) (L.S.base : Set M) (1 + m)
  hR : (F.1 : L.SetK.Fun (1 + m)) = Quotient.mk _ R
  lΦ : ℤ
  HΦ : ℤ
  hΦ : lΦ < HΦ
  hl : lΦ ≤ 0
  hH : 0 < HΦ
  l' : ℤ
  N : ℤ
  works : L.WorksB R (phaseBox lΦ HΦ hΦ B) l' N

/-- `B` works for `f` (the paper's "`(l_A, H_A)` works for `f`", for `B = Box.const m l_A H_A`). -/
def Works {m : ℕ} (f : IFn L.SetK m) (B : Box m) : Prop := Nonempty (L.WorkData f B)

/-- **`μ^exp_{/D_A}(f)` ∈ `𝐊^exp_{D_A}`.** (It does not depend on the choices,
`proposition_4_15_1_indep`.) -/
def muExpRel {m : ℕ} (f : IFn L.SetK m) (B : Box m) (h : L.Works f B) : KExp (coeffSpace (k := k) B) :=
  let d := h.some
  L.muExpRelOf d.R B d.lΦ d.HΦ d.hΦ d.hl d.hH d.l' d.N

/-- `a_p` lies in `E_κ(p)`: the base of `S⟨a_p⟩` is contained in the base `E_κ(p)`. -/
theorem ext0_pointTuple_subset {m : ℕ} {B : Box m} (p : Aff k B.dim)
    (E : L.Ext (ResField B.dim p)) :
    ((ext0 L.SetK (pointTuple p E)).C.base : Set M) ⊆ (E.LF.SetK.C.base : Set M) := by
  refine FourierSection3.Bdd.reduce_extendVF_le L.SetK E.LF.SetK _ E.base_le ?_
  intro i
  exact adjoinPt_pointTuple_subset p E (Or.inr ⟨i, rfl⟩)

open FourierSection3.Bdd FourierSection4.Bdd in
set_option maxHeartbeats 1500000 in
private theorem muExpRelOf_fibre {m : ℕ} (f : IFn L.SetK m) (B : Box m) (d : L.WorkData f B)
    (p : (coeffSpace (k := k) B).carrier) (E : L.Ext (ResField B.dim p.1)) :
    KR.fibre p (L.muExpRelOf d.R B d.lΦ d.HΦ d.hΦ d.hl d.hH d.l' d.N) =
      E.LF.muExpK (FourierSection5.Bdd.kccBc (L.ext0_pointTuple_subset p.1 E)
        (valueKCC f (pointTuple p.1 E))) := by
  let a := pointTuple p.1 E
  let hsub := L.ext0_pointTuple_subset p.1 E
  let Φ := FourierSection5.Bdd.omegaBc hsub
    (⟨lastSlice L.SetK d.F.1 a, (firstInv_iff_lastSlice mmSet d.F.1).mp d.F.2 a⟩ :
      FnOmega (ext0 L.SetK a))
  have hΦ : Ideal.Quotient.mk (fnVOIdeal E.LF.SetK) Φ =
      FourierSection5.Bdd.kccBc hsub (valueKCC f a) := by
    rw [← d.hF, valueKCC_mk, kccAt, FourierSection5.Bdd.kccBc_mk]
  let Rₐ := phaseSliceRep a hsub d.R
  have hR : (Quotient.mk _ Rₐ : E.LF.SetK.Fun 1) = Φ.1 := by
    rw [phaseSliceRep_eq_lastSlice, ← d.hR]
    rfl
  let C := Box.const 1 d.lΦ d.HΦ d.hΦ
  have hw : E.LF.WorksB Rₐ C d.l' d.N := d.works.phaseSlice E hsub
  let π := dropPhase (k := k) d.lΦ d.HΦ d.hΦ B
  have hπ : π.hom = renameMap (C.appendIdxEquiv B ∘ Fin.castAdd C.dim) := by
    change renameMap (Box.appendRightIdx C B) = _
    exact congrArg (renameMap (k := k)) (funext fun i => (Box.appendIdxEquiv_castAdd C B i).symm)
  let u : Fin C.dim := C.idx 0 ⟨(-d.lΦ).toNat, by
    simp only [C, Box.const]
    have := d.hl
    have := d.hH
    omega⟩
  have hφ : degZeroPhase (k := k) d.lΦ d.HΦ d.hΦ d.hl d.hH B =
      MvPolynomial.X (C.appendIdxEquiv B (Fin.natAdd B.dim u)) := by
    unfold degZeroPhase
    exact congrArg (MvPolynomial.X (R := k)) (Box.appendIdxEquiv_natAdd C B u).symm
  have hf := phaseSlice_relClass_fibre p E hsub π hπ u d.R d.l' d.N
  have hL : KR.fibre p (KL (coeffSpace (k := k) B) true (1 - d.HΦ)) =
      KL (ConsSet.pt (ResField B.dim p.1)) true (1 - d.HΦ) :=
    KR.map_L (K0.fibreAlg p) _
  rw [muExpRelOf, hφ, map_mul, hL]
  exact (congrArg (fun z : KExpPt (ResField B.dim p.1) => KL _ true (1 - d.HΦ) * z) hf).trans
    ((E.LF.phasePush_relClass_eq_muExpK Φ Rₐ hR d.lΦ d.HΦ d.hl d.hH d.l' d.N hw).trans
      (congrArg E.LF.muExpK hΦ))

/-- **Proposition 4.15 (1).** The fibre of `μ^exp_{/D_A}(f)` at a point `p` of `D_A` is
`μ^exp_{E_κ(p)}(f(a_p))` (for any embedding of `E_κ(p)` over `K`; `f(a_p)` is the value of `f` at `a_p`,
`0` if `a_p ∉ A`, read over the base `E_κ(p)`). -/
theorem proposition_4_15_1 {m : ℕ} (f : IFn L.SetK m) (B : Box m) (h : L.Works f B)
    (p : (coeffSpace (k := k) B).carrier) (E : L.Ext (ResField B.dim p.1)) :
    KR.fibre p (L.muExpRel f B h) =
      E.LF.muExpK (FourierSection5.Bdd.kccBc (L.ext0_pointTuple_subset p.1 E)
        (valueKCC f (pointTuple p.1 E))) := by
  exact L.muExpRelOf_fibre f B h.some p E

/-- **Proposition 4.15 (1).** `μ^exp_{/D_A}(f)` depends only on `f` and on the box: it does not depend
on the representative or on `l_Φ`, `H_Φ` and `N`. -/
theorem proposition_4_15_1_indep {m : ℕ} (f : IFn L.SetK m) (B : Box m) (h : L.Works f B)
    (d : L.WorkData f B) :
    L.muExpRel f B h = L.muExpRelOf d.R B d.lΦ d.HΦ d.hΦ d.hl d.hH d.l' d.N := by
  apply KExp.eq_of_fibre
  intro p
  obtain ⟨E⟩ := L.exists_ext_resField B.dim p.1
  rw [L.proposition_4_15_1 f B h p E, L.muExpRelOf_fibre f B d p E]

private theorem integralIFn_zero_eq_valueKCC (f : IFn L.SetK 0)
    (hs : ((ext0 L.SetK Fin.elim0).C.base : Set M) ⊆ L.SetK.C.base) :
    integralIFn L.SetK 0 f = FourierSection5.Bdd.kccBc hs (valueKCC f Fin.elim0) := by
  induction f using Submodule.Quotient.induction_on with
  | _ F =>
    rw [FourierSection3.Bdd.integralIFn_mk, FourierSection4.Bdd.valueKCC_mk,
      FourierSection4.Bdd.kccAt, FourierSection5.Bdd.kccBc_mk]
    congr 1
    apply Subtype.ext
    change Setting.Fun.pint L.SetK (n := 1) (m := 0) F.1 =
      FourierSection3.Bdd.funBc (ext0 L.SetK Fin.elim0) L.SetK hs
        (FourierSection3.Bdd.lastSlice L.SetK F.1 Fin.elim0)
    rw [FourierSection3.Bdd.pint_zero]
    refine Setting.Fun.ext fun d => ?_
    have hd : Fin.append d (Fin.elim0 : Fin 0 → DiamondIntegral.Section2.VF M) = d := by
      funext i
      have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
      subst i
      rfl
    have hv := FourierSection3.Bdd.lastSlice_value F.1 Fin.elim0 d
    rw [hd] at hv
    have hv' := hv.bc_eq (Bounded.adjoinPt_mono hs d) (Set.Subset.rfl)
    rw [FourierSection3.Bdd.baseChangeKRC_refl] at hv'
    exact ((FourierSection3.Bdd.funBc_value hs _ d).trans hv').symm

private theorem phaseBox_zero {l H : ℤ} (h0 : l < H) (B : Box 0) :
    phaseBox l H h0 B = Box.const 1 l H h0 := by
  let C := Box.const 1 l H h0
  let P : Box 1 := phaseBox l H h0 B
  have hC₁ : P.lo = C.lo := by
    funext i
    have hi : i = Fin.castAdd 0 (0 : Fin 1) := by
      apply Fin.ext
      change i.val = 0
      have := i.isLt
      omega
    rw [hi]
    simp only [P, C, phaseBox, Box.append, Fin.append_left, Box.const]
  have hC₂ : P.hi = C.hi := by
    funext i
    have hi : i = Fin.castAdd 0 (0 : Fin 1) := by
      apply Fin.ext
      change i.val = 0
      have := i.isLt
      omega
    rw [hi]
    simp only [P, C, phaseBox, Box.append, Fin.append_left, Box.const]
  change P = C
  generalize P = P₀ at hC₁ hC₂ ⊢
  generalize C = C₀ at hC₁ hC₂ ⊢
  cases P₀
  cases C₀
  cases hC₁
  cases hC₂
  rfl


private theorem emptyBase_phasePush_congr (R : Bounded.Rep (M := M) (L.S.base : Set M) 1)
    (l' N : ℤ) (u v : Σ A : Box 1, Fin A.dim) (he : u = v) :
    KR.phasePush (coeffSpace u.1).toPt (MvPolynomial.X u.2) (L.relClass R u.1 l' N) =
      KR.phasePush (coeffSpace v.1).toPt (MvPolynomial.X v.2) (L.relClass R v.1 l' N) := by
  cases he
  rfl

set_option maxHeartbeats 4000000 in
private theorem muExpRelOf_emptyBase
    (R : Bounded.Rep (M := M) (L.S.base : Set M) 1) (B : Box 0)
    (l H : ℤ) (hl : l ≤ 0) (hH : 0 < H) (l' N : ℤ) :
    L.muExpRelOf R B l H (hl.trans_lt hH) hl hH l' N =
      KL (ConsSet.pt k) true (1 - H) *
        KR.phasePush (coeffSpace (k := k) (Box.const 1 l H (hl.trans_lt hH))).toPt
          (phaseAtZero l H hl hH) (L.relClass R (Box.const 1 l H (hl.trans_lt hH)) l' N) := by
  let C := Box.const 1 l H (hl.trans_lt hH)
  let P : Box 1 := phaseBox l H (hl.trans_lt hH) B
  have hPC : P = C := phaseBox_zero (hl.trans_lt hH) B
  let e : Fin (C.hi 0 - C.lo 0).toNat := ⟨(-l).toNat, by simp only [C, Box.const]; omega⟩
  let iP : Fin P.dim := C.appendLeftIdx B (C.idx 0 e)
  have hidx : (iP : ℕ) = (C.idx 0 e : ℕ) := by
    have h : iP = P.idx (Fin.castAdd 0 0)
        (Fin.cast (by simp only [P, phaseBox, C, Box.append, Fin.append_left]) e) :=
      C.appendLeftIdx_idx B 0 e
    rw [h]
    simp only [Box.idx, finSigmaFinEquiv_one, Fin.val_cast]
  have hCIdx : (⟨P, iP⟩ : Σ A : Box 1, Fin A.dim) = ⟨C, C.idx 0 e⟩ :=
    Sigma.ext hPC ((Fin.heq_ext_iff (congrArg Box.dim hPC)).mpr hidx)
  have hdrop : dropPhase (k := k) l H (hl.trans_lt hH) B = (coeffSpace P).toPt :=
    ConsSet.Hom.eq_toPt _
  unfold muExpRelOf
  rw [hdrop]
  exact congrArg (fun z : KExpPt k => KL (ConsSet.pt k) true (1 - H) * z)
    (L.emptyBase_phasePush_congr R l' N ⟨P, iP⟩ ⟨C, C.idx 0 e⟩ hCIdx)

/-- **Proposition 4.15 (1), `m = 0`.** For `m = 0` (`D_A` is a point), `μ^exp_{/D_A}(f) = μ^exp_K(f)`. -/
theorem proposition_4_15_1_point (f : IFn L.SetK 0) (B : Box 0) (h : L.Works f B) :
    L.muExpRel f B h = L.muExpK (FourierSection5.Bdd.kccBc
      (FourierSection5.Bdd.ext0_le_self Fin.elim0 (fun i => i.elim0))
      (valueKCC f Fin.elim0)) := by
  let d := h.some
  let Φ : FourierSection3.Bdd.FnOmega L.SetK := ⟨FourierSection3.Bdd.leb d.F.1, FourierSection3.Bdd.leb_inv d.F.2⟩
  have hΦ : Ideal.Quotient.mk (FourierSection3.Bdd.fnVOIdeal L.SetK) Φ =
      FourierSection5.Bdd.kccBc
        (FourierSection5.Bdd.ext0_le_self Fin.elim0 (fun i => i.elim0))
        (valueKCC f Fin.elim0) := by
    change integralIFn L.SetK 0 (Submodule.Quotient.mk d.F) = _
    rw [d.hF, L.integralIFn_zero_eq_valueKCC]
  have hR : (Quotient.mk _ d.R : L.SetK.Fun 1) = Φ.1 :=
    d.hR.symm.trans (FourierSection3.Bdd.pint_zero d.F.1).symm
  have hw := d.works
  rw [phaseBox_zero] at hw
  change L.muExpRelOf d.R B d.lΦ d.HΦ d.hΦ d.hl d.hH d.l' d.N = _
  rw [L.muExpRelOf_emptyBase d.R B d.lΦ d.HΦ d.hl d.hH d.l' d.N,
    L.phasePush_relClass_eq_muExpK Φ d.R hR d.lΦ d.HΦ d.hl d.hH d.l' d.N hw, hΦ]

set_option maxHeartbeats 1000000 in
/-- **Proposition 4.15 (1), change of `H_A`.** If the cutoffs are enlarged, `μ^exp_{/D_A}(f)` is
replaced by its pull-back along the truncation `D'_A → D_A`. -/
theorem proposition_4_15_1_H {m : ℕ} (f : IFn L.SetK m) (B B' : Box m) (hlo : B'.lo = B.lo)
    (hhi : ∀ i, B.hi i ≤ B'.hi i) (h : L.Works f B) :
    ∃ h' : L.Works f B', L.muExpRel f B' h' = KR.pull (truncation B B' hlo hhi) (L.muExpRel f B h) := by
  let d := h.some
  let C := Box.const 1 d.lΦ d.HΦ d.hΦ
  let P := phaseBox d.lΦ d.HΦ d.hΦ B
  let P' := phaseBox d.lΦ d.HΦ d.hΦ B'
  have hloP : P'.lo = P.lo := congrArg (Fin.append C.lo) hlo
  have hhiP : ∀ i, P.hi i ≤ P'.hi i := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [P, P', phaseBox, Box.append, Fin.append_left, le_refl]
    · simpa only [P, P', phaseBox, Box.append, Fin.append_right] using hhi j
  let d' : L.WorkData f B' :=
    { d with works := WorksB.mono L d.works (fun i => (congrFun hloP i).le) hhiP le_rfl le_rfl }
  let ρ := truncation (k := k) B B' hlo hhi
  let τ := truncation (k := k) P P' hloP hhiP
  let π := dropPhase (k := k) d.lΦ d.HΦ d.hΦ B
  let π' := dropPhase (k := k) d.lΦ d.HΦ d.hΦ B'
  let φ := degZeroPhase (k := k) d.lΦ d.HΦ d.hΦ d.hl d.hH B
  let φ' := degZeroPhase (k := k) d.lΦ d.HΦ d.hΦ d.hl d.hH B'
  have ht := Box.truncationIdx_append C B B' hlo hhi hloP hhiP
  have hproj (V : Box m) : Box.appendIdxEquiv C V ∘ Fin.castAdd C.dim = Box.appendRightIdx C V := by
    funext u
    exact Box.appendIdxEquiv_castAdd _ _ _
  have hs : IsPullback τ.hom π'.hom π.hom ρ.hom := by
    have hs' := renameMap_split_pullback (k := k) (Box.truncationIdx B B' hlo hhi)
      (Box.appendIdxEquiv C B) (Box.appendIdxEquiv C B') (Box.truncationIdx P P' hloP hhiP) ht
    rw [hproj, hproj] at hs'
    change IsPullback _ (renameMap (Box.appendRightIdx C B'))
      (renameMap (Box.appendRightIdx C B)) _
    dsimp only [τ, ρ]
    rw [Box.truncation_hom, Box.truncation_hom]
    exact hs'
  have hφ : τ.hom.appTop.hom (polyPhase φ) = polyPhase φ' := by
    have hz (u : Fin C.dim) : Box.truncationIdx P P' hloP hhiP (Box.appendLeftIdx C B u) =
        Box.appendLeftIdx C B' u := by
      have hu := congrFun ht (Fin.natAdd B.dim u)
      simp only [Function.comp_apply, liftRenameIdx, Fin.addCases_right, Box.appendIdxEquiv_natAdd] at hu
      exact hu
    dsimp only [τ, φ, φ', degZeroPhase]
    rw [Box.truncation_hom]
    change (renameMap (Box.truncationIdx P P' hloP hhiP)).appTop.hom
      (polyGlobal (MvPolynomial.X (Box.appendLeftIdx C B _))) =
      polyGlobal (MvPolynomial.X (Box.appendLeftIdx C B' _))
    rw [renameMap_appTop_polyGlobal, MvPolynomial.rename_X, hz]
    rfl
  refine ⟨⟨d'⟩, ?_⟩
  rw [L.proposition_4_15_1_indep f B' _ d']
  change KL _ true (1 - d.HΦ) * KR.phasePush π' φ' (L.relClass d.R P' d.l' d.N) =
    KR.pull ρ (KL _ true (1 - d.HΦ) * KR.phasePush π φ (L.relClass d.R P d.l' d.N))
  rw [L.relClass_change_H d.R P P' hloP hhiP d.l' d.N d.works,
    KR.phasePush_pull π π' τ ρ hs φ φ' hφ, map_mul]
  change _ = KR.map (K0.pullAlg ρ) (KR.L _ _) * _
  rw [KR.map_L]

set_option maxHeartbeats 2000000 in
/-- **Proposition 4.15 (1), change of `l_A`.** If the box is enlarged, `μ^exp_{/D_A}(f)` is replaced by
its push-forward along the embedding `D_A → D'_A` that sets the new coefficients to `0`. -/
theorem proposition_4_15_1_l {m : ℕ} (f : IFn L.SetK m) (B B' : Box m) (hhi : B'.hi = B.hi)
    (hlo : ∀ i, B'.lo i ≤ B.lo i) (h : L.Works f B) :
    ∃ h' : L.Works f B', L.muExpRel f B' h' = KR.push (zeroPadding B B' hhi hlo) (L.muExpRel f B h) := by
  let d := h.some
  let C := Box.const 1 d.lΦ d.HΦ d.hΦ
  let P := phaseBox d.lΦ d.HΦ d.hΦ B
  let P' := phaseBox d.lΦ d.HΦ d.hΦ B'
  have hhiP : P'.hi = P.hi := congrArg (Fin.append C.hi) hhi
  have hloP : ∀ i, P'.lo i ≤ P.lo i := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [P', P, phaseBox, Box.append]
    · simpa only [P', P, phaseBox, Box.append, Fin.append_right] using hlo j
  let d' : L.WorkData f B' :=
    { d with works := WorksB.mono L d.works hloP (fun i => (congrFun hhiP i).ge) le_rfl le_rfl }
  let q := zeroPadding (k := k) P P' hhiP hloP
  let qA := zeroPadding (k := k) B B' hhi hlo
  let r := dropPhase (k := k) d.lΦ d.HΦ d.hΦ B
  let r' := dropPhase (k := k) d.lΦ d.HΦ d.hΦ B'
  let φ := degZeroPhase (k := k) d.lΦ d.HΦ d.hΦ d.hl d.hH B
  let φ' := degZeroPhase (k := k) d.lΦ d.HΦ d.hΦ d.hl d.hH B'
  have hcompAlg :
      (paddingAlg (k := k) P P' hhiP hloP).comp (MvPolynomial.rename (Box.appendRightIdx C B')) =
        (MvPolynomial.rename (Box.appendRightIdx C B)).comp (paddingAlg B B' hhi hlo) := by
    apply MvPolynomial.algHom_ext
    intro u
    obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective u
    change paddingAlg P P' hhiP hloP (MvPolynomial.rename (Box.appendRightIdx C B')
        (MvPolynomial.X (B'.idx i j))) =
      MvPolynomial.rename (Box.appendRightIdx C B) (paddingAlg B B' hhi hlo (MvPolynomial.X (B'.idx i j)))
    let iP := Fin.natAdd 1 i
    let jP : Fin (P'.hi iP - P'.lo iP).toNat :=
      Fin.cast (by simp only [P', phaseBox, Box.append, iP, Fin.append_right]) j
    have hjP : Box.appendRightIdx C B' (B'.idx i j) = P'.idx iP jP := C.appendRightIdx_idx B' i j
    rw [MvPolynomial.rename_X, hjP, paddingAlg_X_idx, paddingAlg_X_idx]
    by_cases hj : B.lo i ≤ B'.lo i + (j : ℤ)
    · have hj' : P.lo iP ≤ P'.lo iP + (jP : ℤ) := by
        simpa only [P, P', phaseBox, Box.append, iP, Fin.append_right, jP, Fin.val_cast] using hj
      rw [dite_eq_left hj, dite_eq_left hj', MvPolynomial.rename_X, Box.appendRightIdx_idx]
      congr 1
      apply congrArg (P.idx iP)
      apply Fin.ext
      simp only [P, P', phaseBox, Box.append, iP, Fin.append_right, jP, Fin.val_cast]
    · have hj' : ¬ P.lo iP ≤ P'.lo iP + (jP : ℤ) := by
        simpa only [P, P', phaseBox, Box.append, iP, Fin.append_right, jP, Fin.val_cast] using hj
      rw [dite_eq_right hj, dite_eq_right hj', map_zero]
  have hcompHom : (q.comp r').hom = (r.comp qA).hom := by
    change q.hom ≫ r'.hom = r.hom ≫ qA.hom
    dsimp only [q, qA, r, r', dropPhase, ConsSet.homOfRename]
    rw [zeroPadding_hom_eq_specMap, zeroPadding_hom_eq_specMap, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (congrArg AlgHom.toRingHom hcompAlg)
  have hcomp : q.comp r' = r.comp qA := by
    generalize (q.comp r') = u at hcompHom ⊢
    generalize (r.comp qA) = v at hcompHom ⊢
    cases u
    cases v
    cases hcompHom
    rfl
  have hφ : q.hom.appTop.hom (polyPhase φ') = polyPhase φ := by
    dsimp only [q]
    rw [zeroPadding_hom_eq_specMap]
    change (Spec.map (CommRingCat.ofHom (paddingAlg (k := k) P P' hhiP hloP).toRingHom)).appTop.hom
      (polyPhase (m := P'.dim) φ') = polyPhase (m := P.dim) φ
    rw [specMap_appTop_polyPhase]
    congr 1
    dsimp only [φ', φ, degZeroPhase]
    let j : Fin (C.hi 0 - C.lo 0).toNat := ⟨(-d.lΦ).toNat, by
      simp only [C, Box.const]
      have := d.hl
      have := d.hH
      omega⟩
    let iP := Fin.castAdd m (0 : Fin 1)
    let jP' : Fin (P'.hi iP - P'.lo iP).toNat :=
      Fin.cast (by simp only [P', phaseBox, Box.append, iP, Fin.append_left, C]) j
    let jP : Fin (P.hi iP - P.lo iP).toNat :=
      Fin.cast (by simp only [P, phaseBox, Box.append, iP, Fin.append_left, C]) j
    have hjP' : Box.appendLeftIdx C B' (C.idx 0 j) = P'.idx iP jP' := C.appendLeftIdx_idx B' 0 j
    have hjP : Box.appendLeftIdx C B (C.idx 0 j) = P.idx iP jP := C.appendLeftIdx_idx B 0 j
    change paddingAlg P P' hhiP hloP (MvPolynomial.X (Box.appendLeftIdx C B' (C.idx 0 j))) =
      MvPolynomial.X (Box.appendLeftIdx C B (C.idx 0 j))
    rw [hjP', paddingAlg_X_idx, hjP]
    have hj : P.lo iP ≤ P'.lo iP + (jP' : ℤ) := by
      simp only [P, P', phaseBox, Box.append, iP, Fin.append_left]
      omega
    rw [dite_eq_left hj]
    congr 1
    apply congrArg (P.idx iP)
    apply Fin.ext
    simp only [P, P', phaseBox, Box.append, iP, Fin.append_left, jP, jP', Fin.val_cast]
    omega
  refine ⟨⟨d'⟩, ?_⟩
  rw [L.proposition_4_15_1_indep f B' ⟨d'⟩ d']
  change KL _ true (1 - d.HΦ) * KR.phasePush r' φ' (L.relClass d.R P' d.l' d.N) =
    KR.push qA (KL _ true (1 - d.HΦ) * KR.phasePush r φ (L.relClass d.R P d.l' d.N))
  rw [L.relClass_change_l d.R P P' hhiP hloP d.l' d.N d.works, KR.push_KL_mul,
    KR.phasePush_push r' q φ' φ hφ, KR.push_phasePush, hcomp]

/-- **Proposition 4.15 (2).** If `B` works for `f` and `g`, it works for `f + g` and `f g` (the
product of values in `KCC`, `mulIFn`), and `μ^exp_{/D_A}` is additive and multiplicative. -/
theorem proposition_4_15_2 {m : ℕ} (f g : IFn L.SetK m) (B : Box m) (hf : L.Works f B)
    (hg : L.Works g B) :
    (∃ h : L.Works (f + g) B, L.muExpRel (f + g) B h = L.muExpRel f B hf + L.muExpRel g B hg) ∧
    ∃ h : L.Works (mulIFn L.SetK m f g) B,
      L.muExpRel (mulIFn L.SetK m f g) B h = L.muExpRel f B hf * L.muExpRel g B hg := by
  let df := hf.some
  let dg := hg.some
  let lo := min df.lΦ dg.lΦ
  let hi := max df.HΦ dg.HΦ
  let l := min df.l' dg.l'
  let N := max df.N dg.N
  have hlo : lo ≤ 0 := (min_le_left _ _).trans df.hl
  have hhi : 0 < hi := df.hH.trans_le (le_max_left _ _)
  have hlt : lo < hi := hlo.trans_lt hhi
  have hf' : L.WorksB df.R (phaseBox lo hi hlt B) l N := by
    refine WorksB.mono L df.works ?_ ?_ (min_le_left _ _) (le_max_left _ _)
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [phaseBox, Box.append, Box.const, Fin.append_left] using min_le_left df.lΦ dg.lΦ
      · simp only [phaseBox, Box.append, Fin.append_right, le_refl]
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [phaseBox, Box.append, Box.const, Fin.append_left] using le_max_left df.HΦ dg.HΦ
      · simp only [phaseBox, Box.append, Fin.append_right, le_refl]
  have hg' : L.WorksB dg.R (phaseBox lo hi hlt B) l N := by
    refine WorksB.mono L dg.works ?_ ?_ (min_le_right _ _) (le_max_right _ _)
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [phaseBox, Box.append, Box.const, Fin.append_left] using min_le_right df.lΦ dg.lΦ
      · simp only [phaseBox, Box.append, Fin.append_right, le_refl]
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [phaseBox, Box.append, Box.const, Fin.append_left] using le_max_right df.HΦ dg.HΦ
      · simp only [phaseBox, Box.append, Fin.append_right, le_refl]
  constructor
  · let d : L.WorkData (f + g) B :=
      ⟨df.F + dg.F, by
        change Submodule.Quotient.mk df.F + Submodule.Quotient.mk dg.F = f + g
        rw [df.hF, dg.hF], df.R.add dg.R, by
        change df.F.1 + dg.F.1 = _
        rw [df.hR, dg.hR]
        rfl, lo, hi, hlt, hlo, hhi, l, N, WorksB.add L hf' hg'⟩
    refine ⟨⟨d⟩, KExp.eq_of_fibre _ _ _ ?_⟩
    intro p
    obtain ⟨E⟩ := L.exists_ext_resField B.dim p.1
    rw [map_add, L.proposition_4_15_1 _ B ⟨d⟩ p E, L.proposition_4_15_1 _ B hf p E,
      L.proposition_4_15_1 _ B hg p E, FourierSection4.Bdd.valueKCC_add]
    exact (E.LF.muExpK.comp (FourierSection5.Bdd.kccBc (L.ext0_pointTuple_subset p.1 E))).map_add _ _
  · obtain ⟨l', N', hw⟩ := L.exists_worksB_phaseProductRep df.R dg.R B lo hi hlt hf' hg'
    let d : L.WorkData (mulIFn L.SetK m f g) B :=
      ⟨FourierSection4.Bdd.mulIRep df.F dg.F,
        (FourierSection4.Bdd.mulIFn_mk df.F dg.F).symm.trans
          (congrArg₂ (mulIFn L.SetK m) df.hF dg.hF),
        L.phaseProductRep df.R dg.R, by
          change FourierSection4.Bdd.mulFun L.SetK df.F.1 dg.F.1 = _
          rw [df.hR, dg.hR, L.phaseProductRep_mk],
        lo, hi, hlt, hlo, hhi, l', N', hw⟩
    refine ⟨⟨d⟩, KExp.eq_of_fibre _ _ _ ?_⟩
    intro p
    obtain ⟨E⟩ := L.exists_ext_resField B.dim p.1
    rw [map_mul, L.proposition_4_15_1 _ B ⟨d⟩ p E, L.proposition_4_15_1 _ B hf p E,
      L.proposition_4_15_1 _ B hg p E, FourierSection4.Bdd.valueKCC_mulIFn]
    exact (E.LF.muExpK.comp (FourierSection5.Bdd.kccBc (L.ext0_pointTuple_subset p.1 E))).map_mul _ _

/-- The projection `D_B × D_A → D_B` (the coefficient space of the first block). -/
def projFirst {m m' : ℕ} (BB : Box m') (BA : Box m) :
    ConsSet.Hom (coeffSpace (k := k) (Box.append BB BA)) (coeffSpace BB) :=
  ConsSet.homOfRename (Box.appendLeftIdx BB BA)

set_option maxHeartbeats 800000 in
/-- **Proposition 4.15 (3) (Fubini).** Let `f ∈ fn(C, KCC)` with `C ⊆ VF^{m'} × VF^m` (in
Fourier-ACVF's order: the variables of `B` first, those of `A` last; `∫_A f = innerIFn f` integrates the
last `m` variables). If `(l_B, H_B)` (a box `BB`) and `(l_A, H_A)` work for `f` in the two blocks, for
one and the same representative (the box `Box.append`), then `∫_A f` works with `BB` and
`μ^exp_{/D_B}(∫_A f) = 𝕃^{m(1/2 - H_A)} (pr_{D_B})_! μ^exp_{/D_B × D_A}(f)`. -/
theorem proposition_4_15_3 {m m' : ℕ} (f : IFn L.SetK (m' + m)) (BB : Box m') (lA HA : ℤ)
    (hA : lA < HA) (h : L.Works f (Box.append BB (Box.const m lA HA hA))) :
    ∃ h' : L.Works (innerIFn L.SetK m' m f) BB,
      L.muExpRel (innerIFn L.SetK m' m f) BB h' =
        KL _ true ((m : ℚ) * (1 / 2 - HA)) *
          KR.push (projFirst BB (Box.const m lA HA hA))
            (L.muExpRel f (Box.append BB (Box.const m lA HA hA)) h) := by
  let BA := Box.const m lA HA hA
  let d := h.some
  let B := phaseBox d.lΦ d.HΦ d.hΦ BB
  let e : Fin (1 + (m' + m)) ≃ Fin ((1 + m') + m) := finCongr (Nat.add_assoc 1 m' m).symm
  let R := Bounded.Rep.pint (n := 1 + m') (m := m) (FourierSection3.Bdd.reindexRep (S := L.SetK) e d.R)
  let F := FourierSection3.Bdd.innerIRep L.SetK m' m d.F
  have hr : F.1 = Quotient.mk _ R := by
    change FourierSection3.Bdd.innerFun L.SetK d.F.1 = _
    rw [d.hR]
    rfl
  have hf : Submodule.Quotient.mk F = innerIFn L.SetK m' m f := by
    rw [← d.hF]
    rfl
  have hR : L.WorksB R B (min lA d.l') (max HA d.N) := by
    intro X hX
    have hmap : X ∈ (d.R.pos ++ d.R.neg).map
        (fun Y => Bounded.HomRep.pint (n := 1 + m') (m := m)
          (FourierSection3.Bdd.reindexHom (S := L.SetK) e Y)) := by
      rw [List.map_append]
      simpa only [R, Bounded.Rep.pint, FourierSection3.Bdd.reindexRep, List.map_map,
        Function.comp_def] using hX
    obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hmap
    change L.IsCutoffB (Bounded.permObj (finCongr (Nat.add_assoc (1 + m') m Y.1))
      (Bounded.permObj (FourierSection3.Bdd.liftEquiv e Y.1) Y.2)) B _ _
    refine IsCutoffB.permObj_append L (hA := hA) ?_ _ (fun _ => rfl)
    refine IsCutoffB.reindex L (d.works Y hY) e ?_ ?_
    · intro i
      exact congrFun (FourierSection3.Bdd.append_assoc_cast'
        (Box.const 1 d.lΦ d.HΦ d.hΦ).lo BB.lo BA.lo) i
    · intro i
      exact congrFun (FourierSection3.Bdd.append_assoc_cast'
        (Box.const 1 d.lΦ d.HΦ d.hΦ).hi BB.hi BA.hi) i
  let d' : L.WorkData (innerIFn L.SetK m' m f) BB :=
    ⟨F, hf, R, hr, d.lΦ, d.HΦ, d.hΦ, d.hl, d.hH, min lA d.l', max HA d.N, hR⟩
  refine ⟨⟨d'⟩, ?_⟩
  let C := Box.const 1 d.lΦ d.HΦ d.hΦ
  let P := phaseBox d.lΦ d.HΦ d.hΦ (BB.append BA)
  let iB : Fin B.dim → Fin P.dim :=
    (fun j : Fin (BB.dim + C.dim) =>
      Fin.addCases (fun i => C.appendRightIdx (BB.append BA) (BB.appendLeftIdx BA i))
        (C.appendLeftIdx (BB.append BA)) j) ∘ (C.appendIdxEquiv BB).symm
  let π := ConsSet.homOfRename (k := k) iB
  let drop := dropPhase (k := k) d.lΦ d.HΦ d.hΦ BB
  let drop' := dropPhase (k := k) d.lΦ d.HΦ d.hΦ (BB.append BA)
  let q := projFirst (k := k) BB BA
  let φ := degZeroPhase (k := k) d.lΦ d.HΦ d.hΦ d.hl d.hH BB
  let φ' := degZeroPhase (k := k) d.lΦ d.HΦ d.hΦ d.hl d.hH (BB.append BA)
  have hright (i : Fin BB.dim) : iB (C.appendRightIdx BB i) =
      C.appendRightIdx (BB.append BA) (BB.appendLeftIdx BA i) := by
    dsimp only [iB, Function.comp_apply]
    rw [show C.appendRightIdx BB i = C.appendIdxEquiv BB (Fin.castAdd C.dim i) from
      (C.appendIdxEquiv_castAdd BB i).symm, Equiv.symm_apply_apply, Fin.addCases_left]
  have hleft (i : Fin C.dim) : iB (C.appendLeftIdx BB i) = C.appendLeftIdx (BB.append BA) i := by
    dsimp only [iB, Function.comp_apply]
    rw [show C.appendLeftIdx BB i = C.appendIdxEquiv BB (Fin.natAdd BB.dim i) from
      (C.appendIdxEquiv_natAdd BB i).symm, Equiv.symm_apply_apply, Fin.addCases_right]
  have hcompHom : (π.comp drop).hom = (drop'.comp q).hom := by
    simp only [π, drop, drop', q, ConsSet.Hom.comp, dropPhase, projFirst, ConsSet.homOfRename]
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro c
      change MvPolynomial.rename iB (MvPolynomial.rename (C.appendRightIdx BB) (MvPolynomial.C c)) =
        MvPolynomial.rename (C.appendRightIdx (BB.append BA))
          (MvPolynomial.rename (BB.appendLeftIdx BA) (MvPolynomial.C c))
      simp only [MvPolynomial.rename_C]
      exact (MvPolynomial.rename iB).commutes c
    · intro i
      change MvPolynomial.rename iB (MvPolynomial.rename (C.appendRightIdx BB) (MvPolynomial.X i)) =
        MvPolynomial.rename (C.appendRightIdx (BB.append BA))
          (MvPolynomial.rename (BB.appendLeftIdx BA) (MvPolynomial.X i))
      simp only [MvPolynomial.rename_X]
      exact congrArg MvPolynomial.X (hright i)
  have hcomp : π.comp drop = drop'.comp q := by
    generalize (π.comp drop) = u at hcompHom ⊢
    generalize (drop'.comp q) = v at hcompHom ⊢
    cases u
    cases v
    cases hcompHom
    rfl
  have hφ : π.hom.appTop.hom (polyPhase φ) = polyPhase φ' := by
    change (Spec.map (CommRingCat.ofHom (MvPolynomial.rename iB).toRingHom)).appTop.hom
      (polyPhase φ) = polyPhase φ'
    rw [specMap_appTop_polyPhase]
    let j := C.idx 0 ⟨(-d.lΦ).toNat, by
      have hl := d.hl
      have hH := d.hH
      simp only [C, Box.const]
      omega⟩
    apply congrArg (polyPhase (m := P.dim))
    change MvPolynomial.rename iB (MvPolynomial.X (C.appendLeftIdx BB j)) =
      MvPolynomial.X (C.appendLeftIdx (BB.append BA) j)
    rw [MvPolynomial.rename_X, hleft]
  let w : ℚ := (m : ℚ) * (1 / 2 - HA)
  have hplain : L.relClass R B (min lA d.l') (max HA d.N) =
      KL _ false w * KR.push π (L.relClass d.R P d.l' d.N) := by
    let P₀ := B.append BA
    have hlo (i : Fin (1 + (m' + m))) : P₀.lo (e i) = P.lo i :=
      congrFun (FourierSection3.Bdd.append_assoc_cast' C.lo BB.lo BA.lo) i
    have hhi (i : Fin (1 + (m' + m))) : P₀.hi (e i) = P.hi i :=
      congrFun (FourierSection3.Bdd.append_assoc_cast' C.hi BB.hi BA.hi) i
    let R₀ := FourierSection3.Bdd.reindexRep (S := L.SetK) e d.R
    have hR₀ : L.WorksB R₀ P₀ d.l' d.N := by
      intro X hX
      have hx : X ∈ (d.R.pos ++ d.R.neg).map (FourierSection3.Bdd.reindexHom (S := L.SetK) e) := by
        rwa [List.map_append]
      obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hx
      exact IsCutoffB.reindex L (d.works Y hY) e hlo hhi
    let σ := P.reindexCoeff P₀ e hlo hhi
    have hidx {i j : Fin ((1 + m') + m)} (hij : i = j)
        {s : Fin (P₀.hi i - P₀.lo i).toNat} {t : Fin (P₀.hi j - P₀.lo j).toNat}
        (hv : s.val = t.val) : P₀.idx i s = P₀.idx j t := by
      subst j
      exact congrArg (P₀.idx i) (Fin.ext hv)
    have hσ (i : Fin B.dim) : σ (iB i) = B.appendLeftIdx BA i := by
      obtain ⟨u, rfl⟩ := (C.appendIdxEquiv BB).surjective i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) u
      · rw [show C.appendIdxEquiv BB (Fin.castAdd C.dim j) = C.appendRightIdx BB j from
          C.appendIdxEquiv_castAdd BB j]
        rw [hright]
        obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective j
        change σ (C.appendRightIdx (BB.append BA) (BB.appendLeftIdx BA (BB.idx i j))) =
          B.appendLeftIdx BA (C.appendRightIdx BB (BB.idx i j))
        let v := Fin.natAdd 1 i
        let jB : Fin (B.hi v - B.lo v).toNat := Fin.cast (by
          change _ = ((C.append BB).hi (Fin.natAdd 1 i) - (C.append BB).lo (Fin.natAdd 1 i)).toNat
          simp only [Box.append, Fin.append_right]) j
        have hj : C.appendRightIdx BB (BB.idx i j) = B.idx v jB := C.appendRightIdx_idx BB i j
        rw [hj, Box.appendLeftIdx_idx B BA, Box.appendLeftIdx_idx BB BA, Box.appendRightIdx_idx C]
        change P.reindexCoeff P₀ e hlo hhi (P.idx _ _) = P₀.idx _ _
        rw [Box.reindexCoeff_idx]
        exact hidx (Fin.ext rfl) rfl
      · rw [show C.appendIdxEquiv BB (Fin.natAdd BB.dim j) = C.appendLeftIdx BB j from
          C.appendIdxEquiv_natAdd BB j]
        rw [hleft]
        obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective j
        change σ (C.appendLeftIdx (BB.append BA) (C.idx i j)) = B.appendLeftIdx BA (C.appendLeftIdx BB (C.idx i j))
        let v := Fin.castAdd m' i
        let jB : Fin (B.hi v - B.lo v).toNat := Fin.cast (by
          change _ = ((C.append BB).hi (Fin.castAdd m' i) - (C.append BB).lo (Fin.castAdd m' i)).toNat
          simp only [Box.append, Fin.append_left]) j
        have hj : C.appendLeftIdx BB (C.idx i j) = B.idx v jB := C.appendLeftIdx_idx BB i j
        rw [hj, Box.appendLeftIdx_idx B BA, Box.appendLeftIdx_idx C (BB.append BA)]
        change P.reindexCoeff P₀ e hlo hhi (P.idx _ _) = P₀.idx _ _
        rw [Box.reindexCoeff_idx]
        exact hidx (Fin.ext rfl) rfl
    have hproj : (P.reindexHom P₀ e hlo hhi).comp (appendCoeffProj B BA) = π := by
      have hm : ((P.reindexHom P₀ e hlo hhi).comp (appendCoeffProj B BA)).hom = π.hom := by
        change renameMap σ.symm ≫ renameMap (B.appendIdxEquiv BA ∘ Fin.natAdd BA.dim) = renameMap iB
        rw [renameMap_comp]
        congr 1
        funext i
        rw [Function.comp_apply, Function.comp_apply,
          show B.appendIdxEquiv BA (Fin.natAdd BA.dim i) = B.appendLeftIdx BA i from
            B.appendIdxEquiv_natAdd BA i]
        rw [← hσ, Equiv.symm_apply_apply]
      have hhom {D D' : ConsSet k} (u v : ConsSet.Hom D D') (hv : u.hom = v.hom) : u = v := by
        cases u
        cases v
        cases hv
        rfl
      exact hhom _ _ hm
    change L.relClass R₀.pint B (min lA d.l') (max HA d.N) = _
    rw [L.relClass_pint_append R₀ B lA HA hA d.l' d.N hR₀,
      L.relClass_reindex e hlo hhi d.R d.l' d.N,
      ← KR.push_comp, hproj]
  rw [L.proposition_4_15_1_indep _ BB ⟨d'⟩ d']
  change KL _ true (1 - d.HΦ) * KR.phasePush drop φ (L.relClass R B _ _) =
    KL _ true w * KR.push q (KL _ true (1 - d.HΦ) * KR.phasePush drop' φ' (L.relClass d.R P _ _))
  rw [hplain, KR.phasePush_KL_mul, KR.phasePush_push drop π φ φ' hφ,
    KR.push_KL_mul, KR.push_phasePush, hcomp]
  ring

/-- **Proposition 4.15 (3), in particular.** `μ^exp_K(∫_A f) = 𝕃^{m(1/2 - H_A)} π_! μ^exp_{/D_A}(f)`. -/
theorem proposition_4_15_3_integral {m : ℕ} (f : IFn L.SetK m) (lA HA : ℤ) (hA : lA < HA)
    (h : L.Works f (Box.const m lA HA hA)) :
    L.muExpK (integralIFn L.SetK m f) =
      KL _ true ((m : ℚ) * (1 / 2 - HA)) * KR.pi _ (L.muExpRel f (Box.const m lA HA hA) h) := by
  let B0 := Box.const 0 lA HA hA
  let BA := Box.const m lA HA hA
  have htransport (n : ℕ) (hn : m = n) (fn : IFn L.SetK n) (hfn : hn ▸ f = fn) :
      ∃ hn' : L.Works fn (Box.const n lA HA hA),
        integralIFn L.SetK n fn = integralIFn L.SetK m f ∧
        KR.pi _ (L.muExpRel fn (Box.const n lA HA hA) hn') = KR.pi _ (L.muExpRel f BA h) := by
    subst n
    subst fn
    exact ⟨h, rfl, rfl⟩
  let f0 : IFn L.SetK (0 + m) := (Nat.zero_add m).symm ▸ f
  obtain ⟨hf0, hI, hP⟩ := htransport (0 + m) (Nat.zero_add m).symm f0 rfl
  have hB : B0.append BA = Box.const (0 + m) lA HA hA := by
    have hEq (B₁ B₂ : Box (0 + m)) (hlo : B₁.lo = B₂.lo) (hhi : B₁.hi = B₂.hi) : B₁ = B₂ := by
      cases B₁
      cases B₂
      cases hlo
      cases hhi
      rfl
    have hlo : (B0.append BA).lo = (Box.const (0 + m) lA HA hA).lo := by
      funext i
      refine Fin.addCases (fun j => j.elim0) (fun j => ?_) i
      simp only [Box.append, Fin.append_right]
      rfl
    have hhi : (B0.append BA).hi = (Box.const (0 + m) lA HA hA).hi := by
      funext i
      refine Fin.addCases (fun j => j.elim0) (fun j => ?_) i
      simp only [Box.append, Fin.append_right]
      rfl
    exact hEq _ _ hlo hhi
  have h0 : L.Works f0 (B0.append BA) := hB.symm ▸ hf0
  obtain ⟨h', hFubini⟩ := L.proposition_4_15_3 f0 B0 lA HA hA h0
  have hproj : projFirst (k := k) B0 BA = (coeffSpace (k := k) (B0.append BA)).toPt := by
    have hEq (ρ π : ConsSet.Hom (coeffSpace (k := k) (B0.append BA)) (ConsSet.pt k)) : ρ = π := by
      have hρ : ρ.hom = π.hom := by
        apply (cancel_mono (affStr k 0)).1
        exact ρ.over.trans π.over.symm
      cases ρ
      cases π
      cases hρ
      rfl
    exact hEq _ _
  have hpi {B : Box (0 + m)} (e : B = Box.const (0 + m) lA HA hA) (hw : L.Works f0 B) :
      KR.pi _ (L.muExpRel f0 B hw) = KR.pi _ (L.muExpRel f0 (Box.const (0 + m) lA HA hA) hf0) := by
    subst B
    rfl
  rw [hproj] at hFubini
  rw [← hI, ← FourierSection3.Bdd.integralIFn_inner f0, L.integralIFn_zero_eq_valueKCC _
    (FourierSection5.Bdd.ext0_le_self Fin.elim0 (fun i => i.elim0)),
    ← L.proposition_4_15_1_point _ B0 h', hFubini]
  change _ * KR.pi _ (L.muExpRel f0 (B0.append BA) h0) = _
  rw [hpi hB h0, hP]
  rfl

/-- The matrix `diag(1, (aᵀ)⁻¹)` on `VF^{1+m}` (phase variable first): `Fun.affine` with this matrix and
`affVec a b` is `f ↦ f ∘ ψ` for `ψ(d, x) = (d, x a + b)`. -/
def affMat (L : LaurentSetting k M) {m : ℕ} (a : Matrix (Fin m) (Fin m) (LaurentSeries k)) :
    Matrix (Fin (1 + m)) (Fin (1 + m)) (DiamondIntegral.Section2.VF M) :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks 1 0 0 ((a.map L.ι).transpose)⁻¹)

/-- The translation vector `(0, -(aᵀ)⁻¹ b)`. -/
def affVec (L : LaurentSetting k M) {m : ℕ} (a : Matrix (Fin m) (Fin m) (LaurentSeries k))
    (b : Fin m → LaurentSeries k) : Fin (1 + m) → DiamondIntegral.Section2.VF M :=
  Fin.append (0 : Fin 1 → DiamondIntegral.Section2.VF M)
    (-(Matrix.mulVec ((a.map L.ι).transpose)⁻¹ fun i => L.ι (b i)))

omit [CharZero (DiamondIntegral.Section2.VF M)] in
private theorem affMat_det {m : ℕ} (a : Matrix (Fin m) (Fin m) (LaurentSeries k)) :
    (L.affMat a).det = L.ι (a.det⁻¹) := by
  rw [affMat, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul,
    Matrix.det_nonsing_inv, Matrix.det_transpose, Ring.inverse_eq_inv, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, map_inv₀]

omit [CharZero (DiamondIntegral.Section2.VF M)] in
private theorem affMat_det_ne {m : ℕ} (a : Matrix (Fin m) (Fin m) (LaurentSeries k))
    (ha : IsUnit a.det) : (L.affMat a).det ≠ 0 := by
  rw [L.affMat_det]
  exact (map_ne_zero L.ι).mpr (inv_ne_zero ha.ne_zero)

omit [CharZero (DiamondIntegral.Section2.VF M)] in
private theorem affMat_inv_map {m : ℕ} (a : Matrix (Fin m) (Fin m) (LaurentSeries k))
    (ha : IsUnit a.det) : ((a.map L.ι).transpose)⁻¹ = (a.transpose⁻¹).map L.ι := by
  apply Matrix.inv_eq_left_inv
  change (a.transpose⁻¹).map L.ι * a.transpose.map L.ι = 1
  rw [← Matrix.map_mul, Matrix.nonsing_inv_mul]
  · exact Matrix.map_one _ (map_zero _) (map_one _)
  · rwa [Matrix.det_transpose]

omit [CharZero (DiamondIntegral.Section2.VF M)] in
private theorem affMat_mem {m : ℕ} (a : Matrix (Fin m) (Fin m) (LaurentSeries k))
    (ha : IsUnit a.det) (i j : Fin (1 + m)) :
    (L.affMat a i j).val ∈ (L.SetK.C.base : Set M) := by
  apply (L.base_vf _).mpr
  have hblocks :
      (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) _) 0 0 a.transpose⁻¹).map L.ι =
        Matrix.fromBlocks 1 0 0 ((a.map L.ι).transpose)⁻¹ := by
    rw [L.affMat_inv_map a ha]
    ext (u | u) (v | v) <;> simp [Matrix.one_apply, apply_ite]
  exact ⟨Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks 1 0 0 a.transpose⁻¹) i j, by
      change ((Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) _) 0 0 a.transpose⁻¹).map L.ι)
        (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) = _
      rw [hblocks]
      rfl⟩

omit [CharZero (DiamondIntegral.Section2.VF M)] in
private theorem affVec_mem {m : ℕ} (a : Matrix (Fin m) (Fin m) (LaurentSeries k))
    (ha : IsUnit a.det) (b : Fin m → LaurentSeries k) (i : Fin (1 + m)) :
    (L.affVec a b i).val ∈ (L.SetK.C.base : Set M) := by
  apply (L.base_vf _).mpr
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact ⟨0, by simp [affVec]⟩
  · exact ⟨-(Matrix.mulVec a.transpose⁻¹ b j), by
      simp [affVec, L.affMat_inv_map a ha, RingHom.map_mulVec, Function.comp_def]⟩

omit [CharZero (DiamondIntegral.Section2.VF M)] in
private theorem affMat_mulVec_append {m : ℕ} (a : Matrix (Fin m) (Fin m) (LaurentSeries k))
    (d : Fin 1 → DiamondIntegral.Section2.VF M) (x : Fin m → DiamondIntegral.Section2.VF M) :
    (L.affMat a).mulVec (Fin.append d x) =
      Fin.append d (Matrix.mulVec ((a.map L.ι).transpose)⁻¹ x) := by
  funext i
  have hmul := Matrix.fromBlocks_mulVec (1 : Matrix (Fin 1) (Fin 1) _) 0 0
    ((a.map L.ι).transpose)⁻¹ (Fin.append d x ∘ finSumFinEquiv)
  have heval := congrFun hmul (finSumFinEquiv.symm i)
  have h : Sum.elim d (((a.map L.ι).transpose)⁻¹.mulVec x) (finSumFinEquiv.symm i) =
      Fin.append d (((a.map L.ι).transpose)⁻¹.mulVec x) i := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  have hd : (Fin.append d x ∘ finSumFinEquiv) ∘ Sum.inl = d := by funext j; simp
  have hx : (Fin.append d x ∘ finSumFinEquiv) ∘ Sum.inr = x := by funext j; simp
  rw [hd, hx, Matrix.one_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, zero_add,
    h] at heval
  refine Eq.trans ?_ heval
  simp only [Matrix.mulVec, dotProduct, affMat, Matrix.reindex_apply, Matrix.submatrix_apply,
    Function.comp_apply]
  symm
  simpa only [affMat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply] using
    finSumFinEquiv.sum_comp
    (fun j : Fin (1 + m) => (L.affMat a) i j * Fin.append d x j)

omit [CharZero (DiamondIntegral.Section2.VF M)] in
private theorem affMat_mulVec_add_affVec {m : ℕ} (a : Matrix (Fin m) (Fin m) (LaurentSeries k))
    (ha : IsUnit a.det) (b : Fin m → LaurentSeries k)
    (d : Fin 1 → DiamondIntegral.Section2.VF M) (x : Fin m → DiamondIntegral.Section2.VF M) :
    (L.affMat a).mulVec
        (Fin.append d ((a.map L.ι).transpose.mulVec x + fun i => L.ι (b i))) + L.affVec a b =
      Fin.append d x := by
  have h : IsUnit ((a.map L.ι).transpose).det := by
    rw [Matrix.det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact ha.map L.ι
  rw [L.affMat_mulVec_append, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ h, Matrix.one_mulVec]
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [affVec]

omit [CharZero (DiamondIntegral.Section2.VF M)] in
private theorem affMat_firstInv {m : ℕ} (a : Matrix (Fin m) (Fin m) (LaurentSeries k))
    (ha : IsUnit a.det) (b : Fin m → LaurentSeries k) {W : Set (DiamondIntegral.Section2.VF M)}
    {F : L.SetK.Fun (1 + m)} (hF : FourierSection3.Bdd.FirstInv L.SetK W F) :
    FourierSection3.Bdd.FirstInv L.SetK W
      (Setting.Fun.affine L.SetK (L.affMat a) (L.affMat_mem a ha) (L.affMat_det_ne a ha)
        (L.affVec a b) (L.affVec_mem a ha b) F) := by
  intro d d' x h
  let τ := L.SetK.affineTransport (L.affMat a) (L.affMat_mem a ha) (L.affMat_det_ne a ha)
    (L.affVec a b) (L.affVec_mem a ha b)
  let z := (a.map L.ι).transpose.mulVec x + fun i => L.ι (b i)
  have hpt (e : Fin 1 → DiamondIntegral.Section2.VF M) :
      τ.pt (Fin.append e x) = Fin.append e z := by
    apply (Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (L.affMat_det_ne a ha))))
    apply add_right_cancel (b := L.affVec a b)
    exact (L.SetK.affineTransport_pt _ _ _ _ _ _).trans
      (L.affMat_mulVec_add_affVec a ha b e x).symm
  have hv := Bounded.Fn.push_value L.hc (ModelValueGroup M) τ F (Fin.append d x)
  have hv' := Bounded.Fn.push_value L.hc (ModelValueGroup M) τ F (Fin.append d' x)
  change FourierSection3.Bdd.Agr L.hc _ _ at hv hv'
  rw [hpt] at hv hv'
  have hdef (e : Fin 1 → DiamondIntegral.Section2.VF M) (c : M)
      (hc : c ∈ Bounded.adjoinPt (L.S.base : Set M) (Fin.append e z)) :=
    τ.definable (Fin.append e x) c ((hpt e).symm ▸ hc)
  exact (hv.trans (hF d d' z h) (fun c hc => (hdef d c hc).mono Set.subset_union_left)).trans
    hv'.symm (fun c hc => (hdef d' c hc).mono Set.subset_union_right)

/-- **The substitution `f ↦ f ∘ φ`** for `φ(x) = x a + b`, `a ∈ GL_m(K)`, `b ∈ K^m`, on `fn(VF^m, KCC)`
(through Fourier-ACVF's `Fun.affine`, acting on the variables of `A`, not on the phase variable). -/
def compAffine (L : LaurentSetting k M) {m : ℕ} (a : Matrix (Fin m) (Fin m) (LaurentSeries k))
    (ha : IsUnit a.det) (b : Fin m → LaurentSeries k) :
    IFn L.SetK m →ₗ[FourierSection3.Bdd.KR L.SetK] IFn L.SetK m :=
  Submodule.mapQ (FourierSection3.Bdd.irepO L.SetK m) (FourierSection3.Bdd.irepO L.SetK m)
    { toFun := fun F => ⟨Setting.Fun.affine L.SetK (L.affMat a) (L.affMat_mem a ha)
          (L.affMat_det_ne a ha) (L.affVec a b) (L.affVec_mem a ha b) F.1,
          L.affMat_firstInv a ha b F.2⟩
      map_add' := by
        intro F F'
        apply Subtype.ext
        change Setting.Fun.affine L.SetK _ _ _ _ _ (F.1 + F'.1) =
          Setting.Fun.affine L.SetK _ _ _ _ _ F.1 + Setting.Fun.affine L.SetK _ _ _ _ _ F'.1
        induction F.1 using Quotient.inductionOn with | _ R => ?_
        induction F'.1 using Quotient.inductionOn with | _ R' => ?_
        refine congrArg (Quotient.mk (Bounded.repSetoid L.hc (ModelValueGroup M)
          (L.S.base : Set M) (1 + m))) ?_
        simp only [Bounded.Rep.push, Bounded.Rep.add, List.map_append]
      map_smul' := by
        intro c F
        apply Subtype.ext
        apply Setting.Fun.ext
        intro y
        let τ := L.SetK.affineTransport (L.affMat a) (L.affMat_mem a ha) (L.affMat_det_ne a ha)
          (L.affVec a b) (L.affVec_mem a ha b)
        let T (G : L.SetK.Fun (1 + m)) : L.SetK.Fun (1 + m) :=
          Bounded.Fn.push L.hc (ModelValueGroup M) τ G
        apply Bounded.baseChangeKRC_injective_of_definable (τ.params y) (ModelValueGroup M) L.hc
          (Bounded.subset_pairBase_left _ y (τ.pt y))
        change Bounded.baseChangeKRC L.hc (ModelValueGroup M) _
            (Setting.Fun.value L.SetK (T (c • F.1)) y) =
          Bounded.baseChangeKRC L.hc (ModelValueGroup M) _
            (Setting.Fun.value L.SetK (c • T F.1) y)
        have hv (G : L.SetK.Fun (1 + m)) :
            Bounded.baseChangeKRC L.hc (ModelValueGroup M) (Bounded.subset_pairBase_left _ y (τ.pt y))
              (Setting.Fun.value L.SetK (T G) y) =
            Bounded.baseChangeKRC L.hc (ModelValueGroup M) (Bounded.subset_pairBase_right _ y (τ.pt y))
              (Setting.Fun.value L.SetK G (τ.pt y)) :=
          Bounded.Fn.push_value L.hc (ModelValueGroup M) τ G y
        rw [hv, FourierSection3.Bdd.smul_value, FourierSection3.Bdd.smul_value, map_mul, map_mul, hv]
        exact congrArg (· * _) ((FourierSection3.Bdd.Agr.scalar
          (Bounded.subset_adjoinPt _ (τ.pt y)) (Bounded.subset_adjoinPt _ y) c).bc_eq
          (Bounded.subset_pairBase_right _ y (τ.pt y)) (Bounded.subset_pairBase_left _ y (τ.pt y))) } (by
    intro F hF
    exact L.affMat_firstInv a ha b hF)

open FourierSection3.Bdd in
omit [CharZero (DiamondIntegral.Section2.VF M)] in
private theorem leb_affMat {m : ℕ} (a : Matrix (Fin m) (Fin m) (LaurentSeries k))
    (ha : IsUnit a.det) (b : Fin m → LaurentSeries k) (F : L.SetK.Fun (1 + m)) :
    leb (Setting.Fun.affine L.SetK (L.affMat a) (L.affMat_mem a ha) (L.affMat_det_ne a ha)
        (L.affVec a b) (L.affVec_mem a ha b) F) =
      L.SetK.jac _ (L.affMat_det_ne a ha) (L.SetK.det_mem _ (L.affMat_mem a ha)) • leb F := by
  let S := L.SetK
  let A := ((a.map L.ι).transpose)⁻¹
  let w := -(A.mulVec fun i => L.ι (b i))
  have hAdet : A.det = (L.affMat a).det := by
    simp only [affMat, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one,
      one_mul, A]
  have hA0 : A.det ≠ 0 := hAdet.trans_ne (L.affMat_det_ne a ha)
  have hAS (i j : Fin m) : (A i j).val ∈ (S.C.base : Set M) := by
    simpa [affMat, A] using L.affMat_mem a ha (Fin.natAdd 1 i) (Fin.natAdd 1 j)
  have hwS (i : Fin m) : (w i).val ∈ (S.C.base : Set M) := by
    simpa [affVec, A, w] using L.affVec_mem a ha b (Fin.natAdd 1 i)
  let G := Setting.Fun.affine S (L.affMat a) (L.affMat_mem a ha) (L.affMat_det_ne a ha)
    (L.affVec a b) (L.affVec_mem a ha b) F
  refine Setting.Fun.ext fun d => Agr.eq ?_
  let T := ext0 S d
  let hST : (S.C.base : Set M) ⊆ T.C.base := base_subset_ext0 S d
  let hAT (i j : Fin m) := hST (hAS i j)
  let hwT (i : Fin m) := hST (hwS i)
  let τ := T.affineTransport A hAT hA0 w hwT
  have hsl : Setting.Fun.slice S.reduce d G =
      Setting.Fun.affine T A hAT hA0 w hwT (Setting.Fun.slice S.reduce d F) := by
    refine slice_eq_of_agr G d _ (fun x => ?_)
    let z := (a.map L.ι).transpose.mulVec x + fun i => L.ι (b i)
    have hAz : A.mulVec z + w = x := by
      have hu : IsUnit ((a.map L.ι).transpose).det := by
        rw [Matrix.det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
        exact ha.map L.ι
      simp [z, A, w, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu]
    have hz : τ.pt x = z := by
      apply (Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hA0)))
      exact add_right_cancel ((T.affineTransport_pt A hAT hA0 w hwT x).trans hAz.symm)
    have e1 : Agr S.hc (Setting.Fun.value S G (Fin.append d x))
        (Setting.Fun.value S F (Fin.append d z)) :=
      Setting.Fun.affine_value _ _ _ _ _ F _ _ (L.affMat_mulVec_add_affVec a ha b d x)
    have e2 : Agr S.hc (Setting.Fun.value T (Setting.Fun.affine T A hAT hA0 w hwT
          (Setting.Fun.slice S.reduce d F)) x)
        (Setting.Fun.value T (Setting.Fun.slice S.reduce d F) z) :=
      Setting.Fun.affine_value _ _ _ _ _ _ _ _ hAz
    have e3 := slice_agr F d z
    have hdef : ∀ c ∈ Bounded.adjoinPt (T.C.base : Set M) z,
        (Bounded.adjoinPt (T.C.base : Set M) x).Definable₁ LRV {c} := by
      rw [← hz]
      exact τ.definable x
    have hsub := S.reduce.adjoinPt_append_subset d z
    exact e1.trans (e3.symm.trans e2.symm (fun c hc => (hdef c hc).mono Set.subset_union_right))
      (fun c hc => (hdef c (hsub hc)).mono Set.subset_union_right)
  have h1 := pint_agr_slice G d
  rw [hsl, Setting.Fun.integral_affine, ← jac_bc hST A.det hA0 (S.det_mem A hAS)] at h1
  rw [show S.jac A.det hA0 (S.det_mem A hAS) =
      S.jac _ (L.affMat_det_ne a ha) (S.det_mem _ (L.affMat_mem a ha)) from Setting.jac_congr hAdet] at h1
  have h2 := pint_agr_slice F d
  change Agr S.hc (Setting.Fun.value S (leb G) d) _
  rw [smul_value]
  exact h1.trans ((Agr.scalar _ _ _).mul h2.symm)
    (fun c hc => (ext0_definable S d c hc).mono Set.subset_union_left)

/-- The affine map `φ_D : D' → D` sending the coefficients (degrees `l', …, H' - 1`) of `x` to the
coefficients of degrees `l, …, H - 1` of `x a + b`. -/
def affineCoeffMap {m : ℕ} (a : Matrix (Fin m) (Fin m) (LaurentSeries k))
    (b : Fin m → LaurentSeries k) (l H l' H' : ℤ) (hlH : l < H) (hlH' : l' < H') :
    ConsSet.Hom (coeffSpace (k := k) (Box.const m l' H' hlH')) (coeffSpace (Box.const m l H hlH)) := by
  let B := Box.const m l H hlH
  let B' := Box.const m l' H' hlH'
  let g : MvPolynomial (Fin B.dim) k →ₐ[k] MvPolynomial (Fin B'.dim) k :=
    MvPolynomial.aeval fun i =>
      let u := finSigmaFinEquiv.symm i
      let d : ℤ := l + u.2
      (∑ r : Fin m, ∑ j : Fin (H' - l').toNat,
        MvPolynomial.X (B'.idx r j) * MvPolynomial.C ((a r u.1).coeff (d - (l' + j)))) +
        MvPolynomial.C ((b u.1).coeff d)
  refine ⟨Spec.map (CommRingCat.ofHom g.toRingHom), ?_, fun _ _ => Set.mem_univ _⟩
  rw [affStr, affStr, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  exact g.commutes c

/-- The specification of `φ_D` on points over any field `F ⊇ k`. -/
theorem affineCoeffMap_spec {m : ℕ} (a : Matrix (Fin m) (Fin m) (LaurentSeries k))
    (b : Fin m → LaurentSeries k) (l H l' H' : ℤ) (hlH : l < H) (hlH' : l' < H')
    (F : Type) [Field F] [Algebra k F] (z : Fin m → Fin (H' - l').toNat → F) :
    (affineCoeffMap a b l H l' H' hlH hlH').hom (tuplePoint (k := k)
        (fun i => z (finSigmaFinEquiv.symm i).1 (finSigmaFinEquiv.symm i).2 : Fin _ → F)) =
      tuplePoint (k := k) (fun i : Fin (Box.const m l H hlH).dim =>
        ((Matrix.vecMul (fun i => ∑ j : Fin (H' - l').toNat, HahnSeries.single (l' + j) (z i j))
            (a.map (HahnSeries.map · (algebraMap k F))) +
          (fun i => (b i).map (algebraMap k F))) (finSigmaFinEquiv.symm i).1).coeff
          (l + (finSigmaFinEquiv.symm i).2)) := by
  unfold affineCoeffMap
  refine (tuplePoint_spec_aeval _ _).trans ?_
  congr 1
  funext i
  simp only [map_add, map_sum, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
    Box.idx, Box.const, Equiv.symm_apply_apply, Pi.add_apply, Matrix.vecMul, dotProduct, Matrix.map_apply,
    HahnSeries.coeff_add, HahnSeries.coeff_sum, Finset.sum_mul, HahnSeries.coeff_single_mul,
    HahnSeries.map_coeff]

set_option maxHeartbeats 2000000 in
/-- **Proposition 4.15 (4) (affine substitutions).** Let `(l, H)` work for `f`, with a representative
whose objects project into `t^{l'} 𝒪^m` after `φ⁻¹`, and let `t^{H'} 𝒪^m a ⊆ t^H 𝒪^m` and
`φ(t^{l'} 𝒪^m) ⊆ t^l 𝒪^m`. Then `(l', H')` works for `f ∘ φ` and
`μ^exp_{/D'}(f ∘ φ) = φ_D^* μ^exp_{/D}(f)`. -/
theorem proposition_4_15_4 {m : ℕ} (f : IFn L.SetK m) (a : Matrix (Fin m) (Fin m) (LaurentSeries k))
    (ha : IsUnit a.det) (b : Fin m → LaurentSeries k) (l H l' H' : ℤ) (hlH : l < H) (hlH' : l' < H')
    (d : L.WorkData f (Box.const m l H hlH))
    (hH' : ∀ x : Fin m → LaurentSeries k, (∀ i, H' ≤ (x i).order ∨ x i = 0) →
      ∀ i, H ≤ (Matrix.vecMul x a i).order ∨ Matrix.vecMul x a i = 0)
    (hl' : ∀ x : Fin m → LaurentSeries k, (∀ i, l' ≤ (x i).order ∨ x i = 0) →
      ∀ i, l ≤ ((Matrix.vecMul x a + b) i).order ∨ (Matrix.vecMul x a + b) i = 0)
    (hS : ∀ X ∈ d.R.pos ++ d.R.neg, ∀ p ∈ X.2.carrier.carrier,
      ∀ y : Fin m → DiamondIntegral.Section2.VF M,
        Matrix.vecMul y (a.map L.ι) + (fun i => L.ι (b i)) =
          (fun i => p.1 (Fin.castAdd X.1 (Fin.natAdd 1 i))) →
        ∀ i, PaperI.Section3.ambientValuation (y i) ≤ PaperI.Section3.ambientValuation L.t ^ l') :
    ∃ h' : L.Works (L.compAffine a ha b f) (Box.const m l' H' hlH'),
      L.muExpRel (L.compAffine a ha b f) (Box.const m l' H' hlH') h' =
        KR.pull (affineCoeffMap a b l H l' H' hlH hlH') (L.muExpRel f (Box.const m l H hlH) ⟨d⟩) := by
  let B := Box.const m l H hlH
  let B' := Box.const m l' H' hlH'
  let C := Box.const 1 d.lΦ d.HΦ d.hΦ
  let P := phaseBox d.lΦ d.HΦ d.hΦ B
  let P' := phaseBox d.lΦ d.HΦ d.hΦ B'
  let φ (x : Fin m → DiamondIntegral.Section2.VF M) :=
    Matrix.vecMul x (a.map L.ι) + fun i => L.ι (b i)
  let τ := L.SetK.affineTransport (L.affMat a) (L.affMat_mem a ha) (L.affMat_det_ne a ha)
    (L.affVec a b) (L.affVec_mem a ha b)
  have hpt (e : Fin 1 → DiamondIntegral.Section2.VF M)
      (x : Fin m → DiamondIntegral.Section2.VF M) :
      τ.pt (Fin.append e x) = Fin.append e (φ x) := by
    apply (Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (L.affMat_det_ne a ha))))
    apply add_right_cancel (b := L.affVec a b)
    have hvec : (a.map L.ι).transpose.mulVec x = Matrix.vecMul x (a.map L.ι) := by
      rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]
    exact (L.SetK.affineTransport_pt _ _ _ _ _ _).trans
      (by simpa only [φ, hvec] using (L.affMat_mulVec_add_affVec a ha b e x).symm)
  have hw : L.WorksB (d.R.push τ) P' d.l' d.N := by
    apply L.worksB_transport τ d.works
    · intro X hX p hp y hy
      obtain ⟨e, x, rfl⟩ := FourierSection3.Bdd.exists_append y
      rw [hpt] at hy
      intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · have he := congrFun hy (Fin.castAdd m j)
        rw [Fin.append_left] at he
        simpa only [P, P', phaseBox, Box.append, Fin.append_left, he] using
          ((d.works X hX).2.1 p hp).1 (Fin.castAdd m j)
      · have hx : φ x = fun i => p.1 (Fin.castAdd X.1 (Fin.natAdd 1 i)) := by
          funext i
          simpa only [Fin.append_right] using congrFun hy (Fin.natAdd 1 i)
        simpa only [P', phaseBox, Box.append, Fin.append_right, B', Box.const] using
          (L.vt_zpow_le_vfValue_iff_ambientValuation l' (x j)).mpr (hS X hX p hp x hx j)
    · intro x y hy
      obtain ⟨e, u, rfl⟩ := FourierSection3.Bdd.exists_append x
      obtain ⟨e', v, rfl⟩ := FourierSection3.Bdd.exists_append y
      have hadd : Fin.append e u + Fin.append e' v = Fin.append (e + e') (u + v) := by
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
      have hφ : φ (u + v) - φ u = Matrix.vecMul v (a.map L.ι) := by
        dsimp only [φ]
        rw [Matrix.add_vecMul]
        abel
      have hv (j : Fin m) : PaperI.Section3.ambientValuation (v j) ≤
          PaperI.Section3.ambientValuation L.t ^ H' :=
        (L.vt_zpow_le_vfValue_iff_ambientValuation H' (v j)).mp
          (by simpa only [P', phaseBox, Box.append, Fin.append_right, B', Box.const] using
            hy (Fin.natAdd 1 j))
      rw [hadd, hpt, hpt]
      intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [P, P', phaseBox, Box.append, Fin.append_left, Pi.add_apply, add_sub_cancel_left]
          using hy (Fin.castAdd m j)
      · simpa only [P, phaseBox, Box.append, B, Box.const, Fin.append_right, ← Pi.sub_apply, hφ]
          using (L.vt_zpow_le_vfValue_iff_ambientValuation H
            (Matrix.vecMul v (a.map L.ι) j)).mpr (L.ambientValuation_vecMul_le a H' H hH' v hv j)
  let G : IRep L.SetK m :=
    ⟨Setting.Fun.affine L.SetK (L.affMat a) (L.affMat_mem a ha) (L.affMat_det_ne a ha)
      (L.affVec a b) (L.affVec_mem a ha b) d.F.1, L.affMat_firstInv a ha b d.F.2⟩
  have hG : Submodule.Quotient.mk G = L.compAffine a ha b f := by
    rw [← d.hF]
    rfl
  have hR : (G.1 : L.SetK.Fun (1 + m)) = Quotient.mk _ (d.R.push τ) := by
    change Bounded.Fn.push L.hc (ModelValueGroup M) τ d.F.1 = _
    rw [d.hR]
    rfl
  let d' : L.WorkData (L.compAffine a ha b f) B' :=
    { d with F := G, hF := hG, R := d.R.push τ, hR := hR, works := hw }
  let ρ := affineCoeffMap a b l H l' H' hlH hlH'
  let g : MvPolynomial (Fin B.dim) k →ₐ[k] MvPolynomial (Fin B'.dim) k :=
    MvPolynomial.aeval fun i =>
      let u := finSigmaFinEquiv.symm i
      let n : ℤ := l + u.2
      (∑ r : Fin m, ∑ j : Fin (H' - l').toNat,
        MvPolynomial.X (B'.idx r j) * MvPolynomial.C ((a r u.1).coeff (n - (l' + j)))) +
        MvPolynomial.C ((b u.1).coeff n)
  let u := C.appendIdxEquiv B
  let u' := C.appendIdxEquiv B'
  let gP : MvPolynomial (Fin P.dim) k →ₐ[k] MvPolynomial (Fin P'.dim) k :=
    splitPolyAlg g u u'
  let ρP : ConsSet.Hom (coeffSpace (k := k) P') (coeffSpace P) :=
    ⟨Spec.map (CommRingCat.ofHom gP.toRingHom), specMap_algHom_over gP, fun _ _ => Set.mem_univ _⟩
  let F := AlgebraicClosure k
  let : CharZero F := Algebra.charZero_of_charZero k F
  obtain ⟨E⟩ := L.exists_ext_algebraicClosure
  have hg (z : Fin m → Fin (H' - l').toNat → F) :
      polynomialJetCoeffs g z = fun i (j : Fin (H - l).toNat) =>
        ((Matrix.vecMul (fun r => jetSeries l' (z r))
            (a.map (HahnSeries.map · (algebraMap k F))) +
          (fun r => (b r).map (algebraMap k F))) i).coeff (l + j) := by
    funext i j
    let v : Fin B'.dim → F := fun u => z (finSigmaFinEquiv.symm u).1 (finSigmaFinEquiv.symm u).2
    have hidx : finSigmaFinEquiv.symm (B.idx i j) =
        (⟨i, j⟩ : Σ i, Fin (B.hi i - B.lo i).toNat) :=
      (finSigmaFinEquiv (n := fun i : Fin m => (B.hi i - B.lo i).toNat)).symm_apply_apply ⟨i, j⟩
    have hv (r : Fin m) (e : Fin (H' - l').toNat) : v (B'.idx r e) = z r e :=
      congrArg (fun p : Σ r : Fin m, Fin (H' - l').toNat => z p.1 p.2)
        ((finSigmaFinEquiv (n := fun _ : Fin m => (H' - l').toNat)).symm_apply_apply ⟨r, e⟩)
    change MvPolynomial.aeval v (g (MvPolynomial.X (B.idx i j))) = _
    dsimp only [g]
    rw [MvPolynomial.aeval_X, hidx]
    simp only [jetSeries, map_add, map_sum, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C, hv,
      Pi.add_apply, Matrix.vecMul, dotProduct, Matrix.map_apply, HahnSeries.coeff_add,
      HahnSeries.coeff_sum, Finset.sum_mul, HahnSeries.coeff_single_mul, HahnSeries.map_coeff]
  have hcut (z : (i : Fin (1 + m)) → Fin (P'.hi i - P'.lo i).toNat → F)
      (i : Fin (1 + m)) :
      (L.vt ^ P.hi i).val ≤ DiamondIntegral.Section2.vfValue
        (τ.pt (jetTuple E P' z) i - jetTuple E P (polynomialJetCoeffs gP z) i) := by
    let zC := leftJetCoeffs C B' z
    let zB := rightJetCoeffs C B' z
    have hz : appendJetCoeffs zC zB = z := appendJetCoeffs_left_right C B' z
    have hin : jetTuple E P' z = Fin.append (jetTuple E C zC) (jetTuple E B' zB) :=
      L.jetTuple_append E C B' z
    rw [hin, ← hz]
    rw [show polynomialJetCoeffs gP (appendJetCoeffs zC zB) =
      appendJetCoeffs zC (polynomialJetCoeffs g zB) from polynomialJetCoeffs_split g zC zB]
    change (L.vt ^ P.hi i).val ≤ DiamondIntegral.Section2.vfValue
      (τ.pt (Fin.append (jetTuple E C zC) (jetTuple E B' zB)) i -
        jetTuple E (C.append B) (appendJetCoeffs zC (polynomialJetCoeffs g zB)) i)
    rw [jetTuple_appendJetCoeffs, hpt]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [P, phaseBox, Box.append, Fin.append_left, sub_self] using
        L.vt_zpow_le_vfValue_zero (C.hi j)
    · rw [Fin.append_right, Fin.append_right, hg]
      simpa only [P, phaseBox, Box.append, Fin.append_right, B, B', Box.const, φ] using
        L.affineJet_sub E a b l H l' H' hlH hlH' hl' zB j
  have hclass : L.relClass d'.R P' d.l' d.N = KR.pull ρP (L.relClass d.R P d.l' d.N) :=
    L.relClass_transport τ gP F E d.R d.works hcut
  let π := dropPhase (k := k) d.lΦ d.HΦ d.hΦ B
  let π' := dropPhase (k := k) d.lΦ d.HΦ d.hΦ B'
  have hproj (V : Box m) : C.appendIdxEquiv V ∘ Fin.castAdd C.dim = C.appendRightIdx V := by
    funext i
    exact Box.appendIdxEquiv_castAdd C V i
  have hs : IsPullback ρP.hom π'.hom π.hom ρ.hom := by
    have hs' := splitPoly_isPullback g u u'
    dsimp only [u, u'] at hs'
    rw [hproj, hproj] at hs'
    exact hs'
  let p := degZeroPhase (k := k) d.lΦ d.HΦ d.hΦ d.hl d.hH B
  let p' := degZeroPhase (k := k) d.lΦ d.HΦ d.hΦ d.hl d.hH B'
  let j : Fin C.dim := C.idx 0 ⟨(-d.lΦ).toNat, by
    simp only [C, Box.const]
    have := d.hH
    have := d.hl
    omega⟩
  have hj (V : Box m) : C.appendLeftIdx V j = C.appendIdxEquiv V (Fin.natAdd V.dim j) :=
    (Box.appendIdxEquiv_natAdd C V j).symm
  have hp : ρP.hom.appTop.hom (polyPhase p) = polyPhase p' := by
    change (Spec.map (CommRingCat.ofHom gP.toRingHom)).appTop.hom
      (polyPhase (MvPolynomial.X (C.appendLeftIdx B j))) =
        polyPhase (MvPolynomial.X (C.appendLeftIdx B' j))
    rw [specMap_appTop_polyPhase, hj, hj]
    exact congrArg polyPhase (splitPolyAlg_X_right g u u' j)
  refine ⟨⟨d'⟩, ?_⟩
  rw [L.proposition_4_15_1_indep _ B' _ d', L.proposition_4_15_1_indep _ B _ d]
  change KL _ true (1 - d.HΦ) * KR.phasePush π' p' (L.relClass d'.R P' d.l' d.N) =
    KR.pull ρ (KL _ true (1 - d.HΦ) * KR.phasePush π p (L.relClass d.R P d.l' d.N))
  rw [hclass, KR.phasePush_pull π π' ρP ρ hs p p' hp, map_mul]
  change _ = KR.map (K0.pullAlg ρ) (KR.L _ _) * _
  rw [KR.map_L]

/-- **Proposition 4.15 (4), integrals.** `μ^exp_K(∫_{φ⁻¹(A)} f ∘ φ) = 𝕃^{v(det a)} μ^exp_K(∫_A f)`. -/
theorem proposition_4_15_4_integral {m : ℕ} (f : IFn L.SetK m)
    (a : Matrix (Fin m) (Fin m) (LaurentSeries k)) (ha : IsUnit a.det) (b : Fin m → LaurentSeries k) :
    L.muExpK (integralIFn L.SetK m (L.compAffine a ha b f)) =
      KL _ true (a.det.order : ℚ) * L.muExpK (integralIFn L.SetK m f) := by
  let J := L.SetK.jac _ (L.affMat_det_ne a ha) (L.SetK.det_mem _ (L.affMat_mem a ha))
  have hI : integralIFn L.SetK m (L.compAffine a ha b f) = J • integralIFn L.SetK m f := by
    induction f using Submodule.Quotient.induction_on with | _ F => ?_
    rw [← LinearMap.map_smul, ← Submodule.Quotient.mk_smul]
    change integralIFn L.SetK m (Submodule.Quotient.mk
        ⟨Setting.Fun.affine L.SetK (L.affMat a) (L.affMat_mem a ha) (L.affMat_det_ne a ha)
          (L.affVec a b) (L.affVec_mem a ha b) F.1, _⟩) = _
    rw [FourierSection3.Bdd.integralIFn_mk, FourierSection3.Bdd.integralIFn_mk]
    exact congrArg _ (Subtype.ext ((L.leb_affMat a ha b F.1).trans
      (FourierSection3.Bdd.leb_smul J F.1).symm))
  have horder : (a.det⁻¹).order = -a.det.order := by
    have h := HahnSeries.order_mul ha.ne_zero (inv_ne_zero ha.ne_zero)
    rw [mul_inv_cancel₀ ha.ne_zero, HahnSeries.order_one] at h
    omega
  have hvalue : DiamondIntegral.Section2.finiteValue (L.affMat a).det (L.affMat_det_ne a ha) =
      L.ratValue (-(a.det.order : ℤ)) := by
    apply Subtype.ext
    change DiamondIntegral.Section2.vfValue (L.affMat a).det = _
    rw [L.affMat_det, L.vfValue_iota_eq _ (inv_ne_zero ha.ne_zero), horder]
    simpa only [Int.cast_neg] using congrArg Subtype.val (L.ratValue_intCast_v (-a.det.order)).symm
  have hJ : L.muKRC J = KL _ false (a.det.order : ℚ) := by
    have hj : J = L.toKRC (L.jK (-(a.det.order : ℤ))) := by
      unfold J Setting.jac Bounded.jD
      congr 2
      exact Bounded.obj_ext rfl (fun _ => Iff.rfl) (fun _ _ _ => by
        change (1 : DiamondIntegral.Section2.Gamma M) *
            DiamondIntegral.Section2.finiteValue (L.affMat a).det (L.affMat_det_ne a ha) =
          1 * L.ratValue (-(a.det.order : ℤ))
        rw [hvalue])
    rw [hj, L.muKRC_toKRC_v, (L.proposition_4_6_2 (-(a.det.order : ℤ))).1]
    push_cast
    simp
  rw [hI, Algebra.smul_def]
  change L.muExpK (FourierSection3.Bdd.toKCC L.SetK J * integralIFn L.SetK m f) = _
  rw [map_mul, L.theorem_4_11.2.1, hJ]
  congr 1
  exact KR.map_L (K0.toExpAlg _) _

end LaurentSetting

end SpecializingHK.PaperIII.Section4
