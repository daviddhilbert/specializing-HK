import SpecializingHK.PaperIII.Section4.Rel
import FourierSection3.BoundedReindex
import FourierSection3.BoundedGammaLemma

/-!
# §4.4: Proposition 4.15 in the paper's conventions

`Rel.lean` proves Proposition 4.15 for boxes with a bound and a cutoff per variable (`Box`) and, in
(3), in Fourier-ACVF's order of the variables (those of `B` first, those of `A` last, `innerIFn`
integrating the last block). This file gives the statements in the paper's conventions, which
`Paper.lean` states:

* `Box.const_dim`: for a single pair `(l_A, H_A)` the coefficient space is `𝔸^{m(H_A - l_A)}`;
* `works_mono`, `exists_works`: if `(l_A, H_A)` works, so does `(l'_A, H'_A)` for `l'_A ≤ l_A`,
  `H'_A ≥ H_A`; some pair works for every `f`;
* `swapIFn`, `integralFirst`: for `f ∈ fn(C, KCC)`, `C ⊆ VF^m × VF^{m'}` (the variables of `A`
  first), `∫_A f ∈ fn(B, KCC)`; `proposition_4_15_3_paper` is Fubini in this order, with
  `D_A × D_B` and `pr_{D_B}`;
* `affineApply`, `compAffine_valueKCC`: `(f ∘ φ)(x) = f(φ(x))` for `φ(x) = x a + b`;
  `affine_condition_exists`: the last condition of 4.15 (4) can be achieved by decreasing `l`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open AlgebraicGeometry CategoryTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecializingHK.PaperI.Section2
open FourierSection2
open FourierSection3.Bdd (IFn IRep irepO integralIFn innerIFn firstInvSubmodule)
open FourierSection4.Bdd (valueKCC mulIFn)

namespace SpecializingHK.PaperIII.Section4

/-! ### Swapping the blocks of variables -/

section Swap

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] (S : FourierSection2.Setting M)

/-- `F ↦ ((d, b, a) ↦ F(d, a, b))` on representatives, `a ∈ VF^m`, `b ∈ VF^{m'}`. -/
def swapIRep (m m' : ℕ) : IRep S (m + m') →ₗ[FourierSection3.Bdd.KR S] IRep S (m' + m) where
  toFun F := ⟨FourierSection3.Bdd.reindexFun S (FourierSection3.Bdd.liftXE finAddFlip) F.1,
    FourierSection3.Bdd.firstInv_liftXE _ F.2⟩
  map_add' F G := Subtype.ext (FourierSection3.Bdd.reindexFun_add _ F.1 G.1)
  map_smul' c F := Subtype.ext (FourierSection3.Bdd.reindexFun_smul _ c F.1)

/-- The block swap on `fn(VF^{m+m'}, KCC)`: `f ↦ ((b, a) ↦ f(a, b))`. -/
def swapIFn (m m' : ℕ) : IFn S (m + m') →ₗ[FourierSection3.Bdd.KR S] IFn S (m' + m) :=
  Submodule.mapQ (irepO S (m + m')) (irepO S (m' + m)) (swapIRep S m m') (by
    intro F hF
    exact FourierSection3.Bdd.firstInv_liftXE _ hF)

/-- **`∫_A f ∈ fn(B, KCC)`** for `f ∈ fn(C, KCC)`, `C ⊆ VF^m × VF^{m'}` with the variables of `A`
first: `b ↦ ∫_{C_b} f(-, b)`. -/
def integralFirst (m m' : ℕ) (f : IFn S (m + m')) : IFn S m' :=
  innerIFn S m' m (swapIFn S m m' f)

end Swap

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] [CharZero (DiamondIntegral.Section2.VF M)]
variable {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)

namespace LaurentSetting

/-- For a single pair `(l, H)` the coefficient space has dimension `m (H - l)`. -/
theorem Box.const_dim (m : ℕ) (l H : ℤ) (h : l < H) : (Box.const m l H h).dim = m * (H - l).toNat := by
  simp [Box.dim, Box.const]

/-- **If `(l_A, H_A)` works for `f`, so does `(l'_A, H'_A)` for `l'_A ≤ l_A` and `H'_A ≥ H_A`.** -/
theorem works_mono {m : ℕ} (f : IFn L.SetK m) {lA HA lA' HA' : ℤ} (hA : lA < HA) (hA' : lA' < HA')
    (hl : lA' ≤ lA) (hH : HA ≤ HA') (h : L.Works f (Box.const m lA HA hA)) :
    L.Works f (Box.const m lA' HA' hA') := by
  obtain ⟨d⟩ := h
  refine ⟨{ d with works := WorksB.mono L d.works ?_ ?_ le_rfl le_rfl }⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [phaseBox, Box.append, Fin.append_left]
      exact le_rfl
    · simpa only [phaseBox, Box.append, Fin.append_right, Box.const] using hl
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [phaseBox, Box.append, Fin.append_left]
      exact le_rfl
    · simpa only [phaseBox, Box.append, Fin.append_right, Box.const] using hH

/-- **Some pair `(l_A, H_A)` works for every `f`.** -/
theorem exists_works {m : ℕ} (f : IFn L.SetK m) :
    ∃ (lA HA : ℤ) (hA : lA < HA), L.Works f (Box.const m lA HA hA) := by
  obtain ⟨F, hF⟩ := Submodule.Quotient.mk_surjective (irepO L.SetK m) f
  obtain ⟨R, hR⟩ := Quotient.exists_rep F.1
  obtain ⟨l, N, hl, hlN, hcut⟩ := L.exists_list_cutoff (R.pos ++ R.neg)
  let H := max N 1
  have hH : 0 < H := lt_of_lt_of_le Int.zero_lt_one (le_max_right _ _)
  have hlH : l < H := hlN.trans_le (le_max_left _ _)
  refine ⟨l, H, hlH, ⟨⟨F, hF, R, hR.symm, l, H, hlH, hl, hH, l, H, ?_⟩⟩⟩
  intro X hX
  have h := (hcut X hX).mono L le_rfl (le_max_left N 1)
  refine ⟨hlH, ?_, ?_⟩
  · intro p hp
    refine ⟨fun i => ?_, fun i => h.2.1 p hp _⟩
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simpa only [phaseBox, Box.append, Fin.append_left, Fin.append_right, Box.const] using h.2.1 p hp _
  · intro x y s hbase hfibre
    refine h.2.2 x y s fun i => Fin.addCases (fun j => ?_) (fun j => hfibre j) i
    refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j
    · simpa only [phaseBox, Box.append, Fin.append_left, Box.const] using hbase (Fin.castAdd m j')
    · simpa only [phaseBox, Box.append, Fin.append_right, Box.const] using hbase (Fin.natAdd 1 j')

private theorem Box.appendFlip_lo {m m' : ℕ} (BA : Box m) (BB : Box m') (i : Fin (m + m')) :
    (BB.append BA).lo (finAddFlip i) = (BA.append BB).lo i :=
  congrFun (FourierSection3.Bdd.append_finAddFlip' BB.lo BA.lo) i

private theorem Box.appendFlip_hi {m m' : ℕ} (BA : Box m) (BB : Box m') (i : Fin (m + m')) :
    (BB.append BA).hi (finAddFlip i) = (BA.append BB).hi i :=
  congrFun (FourierSection3.Bdd.append_finAddFlip' BB.hi BA.hi) i

private theorem phaseBox_appendFlip_lo {m m' : ℕ} (BA : Box m) (BB : Box m') (lΦ HΦ : ℤ)
    (hΦ : lΦ < HΦ) (i : Fin (1 + (m + m'))) :
    (phaseBox lΦ HΦ hΦ (BB.append BA)).lo (FourierSection3.Bdd.liftXE finAddFlip i) =
      (phaseBox lΦ HΦ hΦ (BA.append BB)).lo i :=
  congrFun (FourierSection3.Bdd.append_swapE (Box.const 1 lΦ HΦ hΦ).lo BB.lo BA.lo) i

private theorem phaseBox_appendFlip_hi {m m' : ℕ} (BA : Box m) (BB : Box m') (lΦ HΦ : ℤ)
    (hΦ : lΦ < HΦ) (i : Fin (1 + (m + m'))) :
    (phaseBox lΦ HΦ hΦ (BB.append BA)).hi (FourierSection3.Bdd.liftXE finAddFlip i) =
      (phaseBox lΦ HΦ hΦ (BA.append BB)).hi i :=
  congrFun (FourierSection3.Bdd.append_swapE (Box.const 1 lΦ HΦ hΦ).hi BB.hi BA.hi) i

private def WorkData.swap {m m' : ℕ} {f : IFn L.SetK (m + m')} {BA : Box m} {BB : Box m'}
    (d : L.WorkData f (BA.append BB)) : L.WorkData (swapIFn L.SetK m m' f) (BB.append BA) where
  F := swapIRep L.SetK m m' d.F
  hF := congrArg (swapIFn L.SetK m m') d.hF
  R := FourierSection3.Bdd.reindexRep (S := L.SetK) (FourierSection3.Bdd.liftXE finAddFlip) d.R
  hR := by
    change FourierSection3.Bdd.reindexFun L.SetK (FourierSection3.Bdd.liftXE finAddFlip) d.F.1 = _
    rw [d.hR]
    rfl
  lΦ := d.lΦ
  HΦ := d.HΦ
  hΦ := d.hΦ
  hl := d.hl
  hH := d.hH
  l' := d.l'
  N := d.N
  works := by
    intro X hX
    let e : Fin (1 + (m + m')) ≃ Fin (1 + (m' + m)) := FourierSection3.Bdd.liftXE finAddFlip
    have hmap : X ∈ (d.R.pos ++ d.R.neg).map (FourierSection3.Bdd.reindexHom (S := L.SetK) e) := by
      rw [List.map_append]
      exact hX
    obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hmap
    exact IsCutoffB.reindex L (d.works Y hY) e (phaseBox_appendFlip_lo BA BB d.lΦ d.HΦ d.hΦ)
      (phaseBox_appendFlip_hi BA BB d.lΦ d.HΦ d.hΦ)

private theorem appendLeftIdx_idx {m n : ℕ} (A : Box m) (B : Box n)
    (i : Fin m) (j : Fin (A.hi i - A.lo i).toNat) :
    A.appendLeftIdx B (A.idx i j) = (A.append B).idx (Fin.castAdd n i)
      (Fin.cast (by simp only [Box.append, Fin.append_left]) j) := by
  let e : (Σ a, Fin (A.hi a - A.lo a).toNat) ≃ Fin A.dim := finSigmaFinEquiv
  exact congrArg (fun p : Σ a, Fin (A.hi a - A.lo a).toNat =>
    (A.append B).idx (Fin.castAdd n p.1) (Fin.cast (by simp only [Box.append, Fin.append_left]) p.2))
    (e.symm_apply_apply ⟨i, j⟩)

private theorem appendRightIdx_idx {m n : ℕ} (A : Box m) (B : Box n)
    (i : Fin n) (j : Fin (B.hi i - B.lo i).toNat) :
    A.appendRightIdx B (B.idx i j) = (A.append B).idx (Fin.natAdd m i)
      (Fin.cast (by simp only [Box.append, Fin.append_right]) j) := by
  let e : (Σ a, Fin (B.hi a - B.lo a).toNat) ≃ Fin B.dim := finSigmaFinEquiv
  exact congrArg (fun p : Σ a, Fin (B.hi a - B.lo a).toNat =>
    (A.append B).idx (Fin.natAdd m p.1) (Fin.cast (by simp only [Box.append, Fin.append_right]) p.2))
    (e.symm_apply_apply ⟨i, j⟩)

private theorem idx_eq_of_coord_eq {m : ℕ} (B : Box m) {i i' : Fin m}
    {j : Fin (B.hi i - B.lo i).toNat} {j' : Fin (B.hi i' - B.lo i').toNat}
    (hi : i = i') (hj : j.val = j'.val) : B.idx i j = B.idx i' j' := by
  subst i'
  exact congrArg (B.idx i) (Fin.ext hj)

private theorem reindexCoeff_flip_right {m n : ℕ} (A : Box m) (B : Box n) (i : Fin B.dim) :
    (A.append B).reindexCoeff (B.append A) finAddFlip (A.appendFlip_lo B) (A.appendFlip_hi B)
      (A.appendRightIdx B i) = B.appendLeftIdx A i := by
  obtain ⟨⟨j, s⟩, rfl⟩ := finSigmaFinEquiv.surjective i
  change (A.append B).reindexCoeff (B.append A) finAddFlip (A.appendFlip_lo B) (A.appendFlip_hi B)
      (A.appendRightIdx B (B.idx j s)) = B.appendLeftIdx A (B.idx j s)
  rw [appendRightIdx_idx, appendLeftIdx_idx, Box.reindexCoeff_idx]
  exact idx_eq_of_coord_eq _ (finAddFlip_apply_natAdd j m) rfl

private theorem liftXE_castAdd {m n : ℕ} (e : Fin m ≃ Fin n) (i : Fin 1) :
    FourierSection3.Bdd.liftXE e (Fin.castAdd m i) = Fin.castAdd n i := by
  simp [FourierSection3.Bdd.liftXE]

private theorem liftXE_natAdd {m n : ℕ} (e : Fin m ≃ Fin n) (i : Fin m) :
    FourierSection3.Bdd.liftXE e (Fin.natAdd 1 i) = Fin.natAdd 1 (e i) := by
  simp [FourierSection3.Bdd.liftXE]

private theorem reindexCoeff_phase_right {m n : ℕ} (C : Box 1) (A : Box m) (B : Box n)
    (e : Fin m ≃ Fin n) (lo : ∀ i, B.lo (e i) = A.lo i) (hi : ∀ i, B.hi (e i) = A.hi i)
    (lo' : ∀ i, (C.append B).lo (FourierSection3.Bdd.liftXE e i) = (C.append A).lo i)
    (hi' : ∀ i, (C.append B).hi (FourierSection3.Bdd.liftXE e i) = (C.append A).hi i)
    (i : Fin A.dim) :
    (C.append A).reindexCoeff (C.append B) (FourierSection3.Bdd.liftXE e) lo' hi'
      (C.appendRightIdx A i) = C.appendRightIdx B (A.reindexCoeff B e lo hi i) := by
  obtain ⟨⟨j, s⟩, rfl⟩ := finSigmaFinEquiv.surjective i
  change (C.append A).reindexCoeff (C.append B) (FourierSection3.Bdd.liftXE e) lo' hi'
      (C.appendRightIdx A (A.idx j s)) = C.appendRightIdx B (A.reindexCoeff B e lo hi (A.idx j s))
  rw [appendRightIdx_idx C A, Box.reindexCoeff_idx, Box.reindexCoeff_idx, appendRightIdx_idx C B]
  exact idx_eq_of_coord_eq _ (liftXE_natAdd e j) rfl

private theorem reindexCoeff_phase_left {m n : ℕ} (C : Box 1) (A : Box m) (B : Box n)
    (e : Fin m ≃ Fin n)
    (lo' : ∀ i, (C.append B).lo (FourierSection3.Bdd.liftXE e i) = (C.append A).lo i)
    (hi' : ∀ i, (C.append B).hi (FourierSection3.Bdd.liftXE e i) = (C.append A).hi i)
    (i : Fin C.dim) :
    (C.append A).reindexCoeff (C.append B) (FourierSection3.Bdd.liftXE e) lo' hi'
      (C.appendLeftIdx A i) = C.appendLeftIdx B i := by
  obtain ⟨⟨j, s⟩, rfl⟩ := finSigmaFinEquiv.surjective i
  change (C.append A).reindexCoeff (C.append B) (FourierSection3.Bdd.liftXE e) lo' hi'
      (C.appendLeftIdx A (C.idx j s)) = C.appendLeftIdx B (C.idx j s)
  rw [appendLeftIdx_idx C A, Box.reindexCoeff_idx, appendLeftIdx_idx C B]
  exact idx_eq_of_coord_eq _ (liftXE_castAdd e j) rfl

omit [CharZero k] in
private theorem consSetHom_ext {D D' : ConsSet k} {u v : ConsSet.Hom D D'}
    (h : u.hom = v.hom) : u = v := by
  cases u
  cases v
  cases h
  rfl

set_option maxHeartbeats 1000000 in
private theorem muExpRelOf_swap {m n : ℕ} {f : IFn L.SetK (m + n)} (A : Box m) (B : Box n)
    (d : L.WorkData f (A.append B)) :
    L.muExpRelOf (d.swap L).R (B.append A) d.lΦ d.HΦ d.hΦ d.hl d.hH d.l' d.N =
      KR.push ((A.append B).reindexHom (B.append A) finAddFlip (A.appendFlip_lo B) (A.appendFlip_hi B))
        (L.muExpRelOf d.R (A.append B) d.lΦ d.HΦ d.hΦ d.hl d.hH d.l' d.N) := by
  let C := Box.const 1 d.lΦ d.HΦ d.hΦ
  let U := A.append B
  let V := B.append A
  let e : Fin (m + n) ≃ Fin (n + m) := finAddFlip
  let e' := FourierSection3.Bdd.liftXE e
  let hlo := phaseBox_appendFlip_lo A B d.lΦ d.HΦ d.hΦ
  let hhi := phaseBox_appendFlip_hi A B d.lΦ d.HΦ d.hΦ
  let σ := U.reindexCoeff V e (A.appendFlip_lo B) (A.appendFlip_hi B)
  let τ := (C.append U).reindexCoeff (C.append V) e' hlo hhi
  let s := U.reindexHom (k := k) V e (A.appendFlip_lo B) (A.appendFlip_hi B)
  let t := (C.append U).reindexHom (k := k) (C.append V) e' hlo hhi
  let π : ConsSet.Hom (coeffSpace (C.append U)) (coeffSpace U) :=
    dropPhase (k := k) d.lΦ d.HΦ d.hΦ U
  let π' : ConsSet.Hom (coeffSpace (C.append V)) (coeffSpace V) :=
    dropPhase (k := k) d.lΦ d.HΦ d.hΦ V
  let φ : MvPolynomial (Fin (coeffSpace (k := k) (C.append U)).dim) k :=
    degZeroPhase (k := k) d.lΦ d.HΦ d.hΦ d.hl d.hH U
  let φ' : MvPolynomial (Fin (coeffSpace (k := k) (C.append V)).dim) k :=
    degZeroPhase (k := k) d.lΦ d.HΦ d.hΦ d.hl d.hH V
  have hcomp : t.comp π' = π.comp s := by
    apply consSetHom_ext
    change renameMap τ.symm ≫ renameMap (C.appendRightIdx V) =
      renameMap (C.appendRightIdx U) ≫ renameMap σ.symm
    rw [renameMap_comp, renameMap_comp]
    congr 1
    funext i
    apply τ.injective
    change τ (τ.symm (C.appendRightIdx V i)) = τ (C.appendRightIdx U (σ.symm i))
    rw [τ.apply_symm_apply, reindexCoeff_phase_right C U V e (A.appendFlip_lo B) (A.appendFlip_hi B) hlo hhi,
      σ.apply_symm_apply]
  let u : Fin C.dim := C.idx 0 ⟨(-d.lΦ).toNat, by
    simp only [C, Box.const]
    have := d.hl
    have := d.hH
    omega⟩
  have hφ : t.hom.appTop.hom (polyPhase φ') = polyPhase φ := by
    change (renameMap (k := k) τ.symm).appTop.hom (polyGlobal (MvPolynomial.X (C.appendLeftIdx V u))) =
      polyGlobal (MvPolynomial.X (C.appendLeftIdx U u))
    rw [renameMap_appTop_polyGlobal, MvPolynomial.rename_X]
    congr 2
    exact τ.symm_apply_eq.mpr (reindexCoeff_phase_left C U V e hlo hhi u).symm
  change KL _ true (1 - d.HΦ) * KR.phasePush π' φ'
      (L.relClass (FourierSection3.Bdd.reindexRep (S := L.SetK) e' d.R) (C.append V) d.l' d.N) =
    KR.push s (KL _ true (1 - d.HΦ) * KR.phasePush π φ (L.relClass d.R (C.append U) d.l' d.N))
  have hr := L.relClass_reindex (B := C.append U) (B' := C.append V) e' hlo hhi d.R d.l' d.N
  change _ = KR.push t (L.relClass d.R (C.append U) d.l' d.N) at hr
  rw [hr, KR.phasePush_push π' t φ' φ hφ, KR.push_KL_mul,
    KR.push_phasePush, hcomp]

omit [CharZero k] in
private theorem push_identity {D : ConsSet k} {e : Bool} (x : KR (K0 D e)) :
    KR.push (ConsSet.Hom.id D) x = x := by
  have h (a : K0 D e) : K0.push (ConsSet.Hom.id D) a = a := by
    induction a using K0.induction_on with
    | zero => exact map_zero _
    | add a b ha hb => rw [map_add, ha, hb]
    | neg a ha => rw [map_neg, ha]
    | cls Y =>
      rw [K0.push_cls]
      apply K0.cls_iso
      exact ⟨Iso.refl _, by change 𝟙 _ ≫ Y.1.map = Y.1.map ≫ 𝟙 _; simp, rfl⟩
  obtain ⟨r, s, a, _, rfl⟩ := KRm.exists_decomp x
  simp only [map_sum, KR.push, KRm.map_of]
  exact Finset.sum_congr rfl (fun i _ => congrArg (KRm.of (i - r)) (h (a i)))

/-- The coefficient map from the swapped product of boxes to the original product of boxes. -/
def Box.swapCoeffHom {m n : ℕ} (A : Box m) (B : Box n) :
    ConsSet.Hom (coeffSpace (k := k) (B.append A)) (coeffSpace (A.append B)) :=
  ConsSet.homOfRename ((A.append B).reindexCoeff (B.append A) finAddFlip
    (A.appendFlip_lo B) (A.appendFlip_hi B))

/-- Swapping the two blocks preserves the working condition in the swapped order. The resulting relative
exponential measure is the pullback of the original measure along the coefficient swap. -/
theorem muExpRel_swap {m n : ℕ} (f : IFn L.SetK (m + n)) (A : Box m) (B : Box n)
    (h : L.Works f (A.append B)) :
    ∃ h' : L.Works (swapIFn L.SetK m n f) (B.append A),
      L.muExpRel (swapIFn L.SetK m n f) (B.append A) h' =
        KR.pull (A.swapCoeffHom B) (L.muExpRel f (A.append B) h) := by
  let d := h.some
  let d' := d.swap L
  let σ := (A.append B).reindexCoeff (B.append A) finAddFlip (A.appendFlip_lo B) (A.appendFlip_hi B)
  let s := (A.append B).reindexHom (k := k) (B.append A) finAddFlip (A.appendFlip_lo B) (A.appendFlip_hi B)
  let x := L.muExpRel f (A.append B) h
  have hs : (A.swapCoeffHom B).comp s = ConsSet.Hom.id (coeffSpace (B.append A)) := by
    apply consSetHom_ext
    exact (renameMapIso σ).hom_inv_id
  have hd : (B.append A).dim - (A.append B).dim = 0 := by
    apply Nat.sub_eq_zero_of_le
    simpa using (Fintype.card_congr σ.symm).le
  have hp := KR.push_pull_renameInj (A.swapCoeffHom B) σ rfl σ.injective x
  rw [hd, Nat.cast_zero, KR.L_zero_eq_one, one_mul] at hp
  refine ⟨⟨d'⟩, ?_⟩
  calc
    _ = KR.push s x := by
      change _ = KR.push s (L.muExpRel f (A.append B) h)
      rw [L.proposition_4_15_1_indep _ _ _ d', L.proposition_4_15_1_indep _ _ h d]
      exact L.muExpRelOf_swap A B d
    _ = KR.push s (KR.push (A.swapCoeffHom B) (KR.pull (A.swapCoeffHom B) x)) :=
      congrArg (KR.push s) hp.symm
    _ = KR.pull (A.swapCoeffHom B) x := by rw [← KR.push_comp, hs, push_identity]

set_option maxHeartbeats 1000000 in
/-- **Proposition 4.15 (3) (Fubini), in the paper's order.** Let `f ∈ fn(C, KCC)`,
`C ⊆ VF^m × VF^{m'}`, and let `(l_A, H_A)` and `(l_B, H_B)` work for `f` in the first `m` and the last
`m'` variables, for one and the same representative (the box `Box.append`), with coefficient spaces
`D_A`, `D_B`. Then `∫_A f` works with `(l_B, H_B)` and
`μ^exp_{/D_B}(∫_A f) = 𝕃^{m(1/2 - H_A)} (pr_{D_B})_! μ^exp_{/D_A × D_B}(f)`. -/
theorem proposition_4_15_3_paper {m m' : ℕ} (f : IFn L.SetK (m + m')) (lA HA lB HB : ℤ)
    (hA : lA < HA) (hB : lB < HB)
    (h : L.Works f (Box.append (Box.const m lA HA hA) (Box.const m' lB HB hB))) :
    ∃ h' : L.Works (integralFirst L.SetK m m' f) (Box.const m' lB HB hB),
      L.muExpRel (integralFirst L.SetK m m' f) (Box.const m' lB HB hB) h' =
        KL _ true ((m : ℚ) * (1 / 2 - HA)) *
          KR.push (ConsSet.homOfRename (Box.appendRightIdx (Box.const m lA HA hA)
              (Box.const m' lB HB hB)))
            (L.muExpRel f (Box.append (Box.const m lA HA hA) (Box.const m' lB HB hB)) h) := by
  let A := Box.const m lA HA hA
  let B := Box.const m' lB HB hB
  let d : L.WorkData f (A.append B) := h.some
  let d' := d.swap L
  let s := (A.append B).reindexHom (k := k) (B.append A) finAddFlip (A.appendFlip_lo B) (A.appendFlip_hi B)
  obtain ⟨h', hFubini⟩ := L.proposition_4_15_3 (swapIFn L.SetK m m' f) B lA HA hA ⟨d'⟩
  refine ⟨h', hFubini.trans ?_⟩
  rw [L.proposition_4_15_1_indep _ _ _ d', L.proposition_4_15_1_indep f _ h d]
  change KL _ true _ * KR.push (projFirst B A) (L.muExpRelOf d'.R (B.append A)
    d.lΦ d.HΦ d.hΦ d.hl d.hH d.l' d.N) = _
  rw [L.muExpRelOf_swap A B d, ← KR.push_comp]
  congr 3
  change s.comp (projFirst B A) = ConsSet.homOfRename (Box.appendRightIdx A B)
  apply consSetHom_ext
  let σ := (A.append B).reindexCoeff (B.append A) finAddFlip (A.appendFlip_lo B) (A.appendFlip_hi B)
  change renameMap σ.symm ≫ renameMap (B.appendLeftIdx A) = renameMap (A.appendRightIdx B)
  rw [renameMap_comp]
  congr 1
  funext i
  change σ.symm (B.appendLeftIdx A i) = A.appendRightIdx B i
  exact σ.symm_apply_eq.mpr (reindexCoeff_flip_right A B i).symm

/-- `φ(x) = x a + b` on `VF^m`, for `a`, `b` with entries in `K`. -/
def affineApply {m : ℕ} (a : Matrix (Fin m) (Fin m) (LaurentSeries k)) (b : Fin m → LaurentSeries k)
    (x : Fin m → DiamondIntegral.Section2.VF M) : Fin m → DiamondIntegral.Section2.VF M :=
  Matrix.vecMul x (a.map L.ι) + fun i => L.ι (b i)

open DiamondIntegral.Section2 in
omit [CharZero (DiamondIntegral.Section2.VF M)] in
/-- The inverse affine map on a point with its phase coordinate adjoined. -/
private theorem inverse_affine_append {m : ℕ}
    (a : Matrix (Fin m) (Fin m) (LaurentSeries k)) (ha : IsUnit a.det)
    (b : Fin m → LaurentSeries k) (d : Fin 1 → VF M) (x : Fin m → VF M) :
    (L.affMat a).mulVec (Fin.append d (L.affineApply a b x)) + L.affVec a b =
      Fin.append d x := by
  let A := (a.map L.ι).transpose
  let z := L.affineApply a b x
  have hA : IsUnit A.det := by
    change IsUnit ((a.map L.ι).transpose).det
    rw [Matrix.det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact ha.map L.ι
  have hz : A⁻¹.mulVec z + -(A⁻¹.mulVec fun i => L.ι (b i)) = x := by
    dsimp [z, affineApply]
    rw [← Matrix.mulVec_transpose]
    change A⁻¹.mulVec (A.mulVec x + _) + -_ = x
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA,
      Matrix.one_mulVec, add_neg_cancel_right]
  have hblock : (L.affMat a).mulVec (Fin.append d z) = Fin.append d (A⁻¹.mulVec z) := by
    funext i
    have h := congrFun (Matrix.fromBlocks_mulVec (1 : Matrix (Fin 1) (Fin 1) _) 0 0
      A⁻¹ (Fin.append d z ∘ finSumFinEquiv)) (finSumFinEquiv.symm i)
    have hd : (Fin.append d z ∘ finSumFinEquiv) ∘ Sum.inl = d := by funext j; simp
    have hz' : (Fin.append d z ∘ finSumFinEquiv) ∘ Sum.inr = z := by funext j; simp
    rw [hd, hz', Matrix.one_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec,
      add_zero, zero_add] at h
    have hi : Sum.elim d (A⁻¹.mulVec z) (finSumFinEquiv.symm i) =
        Fin.append d (A⁻¹.mulVec z) i := by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
    rw [hi] at h
    refine Eq.trans ?_ h
    simp only [Matrix.mulVec, dotProduct, affMat, Matrix.reindex_apply, Matrix.submatrix_apply,
      Function.comp_apply]
    symm
    simpa only [affMat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, A]
      using finSumFinEquiv.sum_comp (fun j => (L.affMat a) i j * Fin.append d z j)
  change (L.affMat a).mulVec (Fin.append d z) + L.affVec a b = _
  rw [hblock]
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [affVec]
  · simpa only [Pi.add_apply, affVec, Fin.append_right, A] using congrFun hz j

open FourierSection3.Bdd FourierSection4.Bdd FourierSection5.Bdd in
/-- **`(f ∘ φ)(x) = f(φ(x))`**: the value of `L.compAffine a ha b f` at `x` is the value of `f` at
`x a + b`, over the base with both points. -/
theorem compAffine_valueKCC {m : ℕ} (f : IFn L.SetK m) (a : Matrix (Fin m) (Fin m) (LaurentSeries k))
    (ha : IsUnit a.det) (b : Fin m → LaurentSeries k) (x : Fin m → DiamondIntegral.Section2.VF M) :
    FourierSection5.Bdd.kccBc
        (T := FourierSection3.Bdd.ext0 L.SetK (Fin.append x (L.affineApply a b x))) (by
          apply reduce_extendVF_le _ _ _ (base_subset_ext0 _ _)
          intro i
          simpa only [Fin.append_left, Fin.append_right] using coord_mem_ext0 (S := L.SetK)
            (Fin.append x (L.affineApply a b x)) (Fin.castAdd m i))
        (valueKCC (L.compAffine a ha b f) x) =
      FourierSection5.Bdd.kccBc
        (T := FourierSection3.Bdd.ext0 L.SetK (Fin.append x (L.affineApply a b x))) (by
          apply reduce_extendVF_le _ _ _ (base_subset_ext0 _ _)
          intro i
          simpa only [Fin.append_left, Fin.append_right] using coord_mem_ext0 (S := L.SetK)
            (Fin.append x (L.affineApply a b x)) (Fin.natAdd m i))
        (valueKCC f (L.affineApply a b x)) := by
  induction f using Submodule.Quotient.induction_on with | _ F => ?_
  rw [compAffine, Submodule.mapQ_apply, valueKCC_mk, valueKCC_mk]
  unfold kccAt
  rw [FourierSection5.Bdd.kccBc_mk, FourierSection5.Bdd.kccBc_mk]
  congr 1
  apply Subtype.ext
  apply Setting.Fun.ext
  intro d
  change Setting.Fun.value _ (funBc _ _ _ (lastSlice _ _ x)) d =
    Setting.Fun.value _ (funBc _ _ _ (lastSlice _ F.1 (L.affineApply a b x))) d
  rw [funBc_value, funBc_value]
  let z := L.affineApply a b x
  let T := ext0 L.SetK (Fin.append x z)
  have hT₁ : ((ext0 L.SetK x).C.base : Set M) ⊆ T.C.base := by
    apply reduce_extendVF_le _ _ _ (base_subset_ext0 _ _)
    intro i
    simpa only [T, Fin.append_left, Fin.append_right] using coord_mem_ext0 (S := L.SetK) (Fin.append x z) (Fin.castAdd m i)
  have hT₂ : ((ext0 L.SetK z).C.base : Set M) ⊆ T.C.base := by
    apply reduce_extendVF_le _ _ _ (base_subset_ext0 _ _)
    intro i
    simpa only [T, Fin.append_left, Fin.append_right] using coord_mem_ext0 (S := L.SetK) (Fin.append x z) (Fin.natAdd m i)
  have hp₁ := (adjoinPt_append_dx x d (S := L.SetK)).trans (adjoinPt_mono hT₁ d)
  have hp₂ := (adjoinPt_append_dx z d (S := L.SetK)).trans (adjoinPt_mono hT₂ d)
  refine ((lastSlice_value _ x d).bc_eq (adjoinPt_mono hT₁ d) hp₁).trans
    (Eq.trans ?_ ((lastSlice_value F.1 z d).symm.bc_eq hp₂ (adjoinPt_mono hT₂ d)))
  refine Agr.bc_eq ?_ hp₁ hp₂
  exact Setting.Fun.affine_value _ _ _ _ _ F.1 _ _ (L.inverse_affine_append a ha b d x)

/-- **The last condition of Proposition 4.15 (4) can always be achieved by decreasing `l`**: there is
`l_0` such that `φ(t^{l'} 𝒪^m) ⊆ t^l 𝒪^m` for every `l ≤ l_0`. -/
theorem affine_condition_exists {m : ℕ} (a : Matrix (Fin m) (Fin m) (LaurentSeries k))
    (b : Fin m → LaurentSeries k) (l' : ℤ) :
    ∃ l₀ : ℤ, ∀ l ≤ l₀, ∀ x : Fin m → LaurentSeries k, (∀ i, l' ≤ (x i).order ∨ x i = 0) →
      ∀ i, l ≤ ((Matrix.vecMul x a + b) i).order ∨ (Matrix.vecMul x a + b) i = 0 := by
  obtain ⟨α, hα⟩ := (Set.finite_range (fun ij : Fin m × Fin m => (a ij.1 ij.2).order)).bddBelow
  obtain ⟨β, hβ⟩ := (Set.finite_range (fun i : Fin m => (b i).order)).bddBelow
  refine ⟨min (l' + α) β, fun l hl x hx i => ?_⟩
  have bound (j : ℤ) (y : LaurentSeries k) :
      j ≤ y.order ∨ y = 0 ↔ (j : WithTop ℤ) ≤ y.orderTop := by
    by_cases hy : y = 0
    · simp [hy, HahnSeries.orderTop_zero]
    · rw [HahnSeries.orderTop_of_ne_zero hy, ← HahnSeries.order_of_ne hy, WithTop.coe_le_coe]
      simp [hy]
  have hadd {u v : LaurentSeries k} (hu : (l : WithTop ℤ) ≤ u.orderTop)
      (hv : (l : WithTop ℤ) ≤ v.orderTop) :
      (l : WithTop ℤ) ≤ (u + v).orderTop :=
    (le_min hu hv).trans HahnSeries.min_orderTop_le_orderTop_add
  have hx' (j : Fin m) : (l' : WithTop ℤ) ≤ (x j).orderTop := (bound _ _).mp (hx j)
  have hα' (j : Fin m) : (α : WithTop ℤ) ≤ (a j i).orderTop :=
    (bound _ _).mp (Or.inl (hα ⟨(j, i), rfl⟩))
  have hβ' : (l : WithTop ℤ) ≤ (b i).orderTop :=
    (bound _ _).mp (Or.inl ((hl.trans (min_le_right _ _)).trans (hβ ⟨i, rfl⟩)))
  have hmul (j : Fin m) : (l : WithTop ℤ) ≤ (x j * a j i).orderTop := by
    rw [HahnSeries.orderTop_mul]
    calc
      (l : WithTop ℤ) ≤ ((l' + α : ℤ) : WithTop ℤ) :=
        WithTop.coe_le_coe.mpr (hl.trans (min_le_left _ _))
      _ = (l' : WithTop ℤ) + α := WithTop.coe_add _ _
      _ ≤ _ := add_le_add (hx' j) (hα' j)
  have hsum (s : Finset (Fin m)) : (l : WithTop ℤ) ≤ (∑ j ∈ s, x j * a j i).orderTop := by
    induction s using Finset.induction_on with
    | empty => simp [HahnSeries.orderTop_zero]
    | insert j s hj hs => rw [Finset.sum_insert hj]; exact hadd (hmul j) hs
  apply (bound _ _).mpr
  change (l : WithTop ℤ) ≤ ((∑ j, x j * a j i) + b i).orderTop
  exact hadd (hsum Finset.univ) hβ'


end LaurentSetting

end SpecializingHK.PaperIII.Section4

end
