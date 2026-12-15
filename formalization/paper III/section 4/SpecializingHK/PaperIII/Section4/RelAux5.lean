import SpecializingHK.PaperIII.Section4.RelAux3
import SpecializingHK.PaperIII.Section4.RelAux1
import SpecializingHK.PaperIII.Section4.RelAux2
import SpecializingHK.PaperIII.Section4.RelAux4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DiamondIntegral.Section5
open Polynomial
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open FourierSection2

namespace SpecializingHK.PaperIII.Section4

variable {k : Type} [Field k]

attribute [local instance] reducedPullback_isReduced

private theorem renameMap_comp_map {u v w : ℕ} (f : Fin u → Fin v) (g : Fin v → Fin w) :
    renameMap (k := k) g ≫ renameMap f = renameMap (g ∘ f) := by
  rw [renameMap, renameMap, renameMap, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext <;> simp

private def renameSchemeIso {n n' : ℕ} (s : Fin n ≃ Fin n') : Aff k n ≅ Aff k n' :=
  Scheme.Spec.mapIso (MvPolynomial.renameEquiv k s.symm).toRingEquiv.toCommRingCatIso.op

private def reducedPullbackIsoRight {X Y Y' Z : Scheme} (f : X ⟶ Z) (g : Y ⟶ Z)
    (g' : Y' ⟶ Z) (s : Y ≅ Y') (hs : s.hom ≫ g' = g) :
    reducedPullback f g ≅ reducedPullback f g' where
  hom := reducedPullbackLift f g' (reducedPullbackFst f g) (reducedPullbackSnd f g ≫ s.hom)
    (by rw [Category.assoc, hs, reducedPullback_condition])
  inv := reducedPullbackLift f g (reducedPullbackFst f g') (reducedPullbackSnd f g' ≫ s.inv)
    (by rw [← hs, Category.assoc, Iso.inv_hom_id_assoc, reducedPullback_condition])
  hom_inv_id := by
    apply reducedPullback_hom_ext
    · simp only [Category.assoc, reducedPullbackLift_fst, Category.id_comp]
    · simp only [Category.assoc, reducedPullbackLift_snd, Category.id_comp]
      rw [← Category.assoc, reducedPullbackLift_snd, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  inv_hom_id := by
    apply reducedPullback_hom_ext
    · simp only [Category.assoc, reducedPullbackLift_fst, Category.id_comp]
    · simp only [Category.assoc, reducedPullbackLift_snd, Category.id_comp]
      rw [← Category.assoc, reducedPullbackLift_snd, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem linePullbackOver {n n' : ℕ} (Y : RelVar (ConsSet.univ k n))
    (ρ : ConsSet.Hom (ConsSet.univ k n') (ConsSet.univ k n))
    (s : Fin (n + 1) ≃ Fin n') (hs : ρ.hom = renameMap (s ∘ Fin.castSucc)) :
    let W := RelVar.affineBase k n'
    let g : Aff k n' ⟶ Aff k n := W.map ≫ ρ.hom
    ∃ j : reducedPullback Y.Y.str (affStr k 1) ≅ reducedPullback Y.map g,
      j.hom ≫ reducedPullbackFst Y.map g = reducedPullbackFst Y.Y.str (affStr k 1) ∧
      j.hom ≫ (Y.pullPiece ρ W).map ≫ ρ.hom = reducedPullbackFst Y.Y.str (affStr k 1) ≫ Y.map := by
  dsimp only
  let W := RelVar.affineBase k n'
  let g : Aff k n' ⟶ Aff k n := W.map ≫ ρ.hom
  let r := renameSchemeIso (k := k) s
  have hr : r.hom ≫ g = renameMap Fin.castSucc := by
    have hrename : r.hom = renameMap s.symm := rfl
    change r.hom ≫ (𝟙 (Aff k n') ≫ ρ.hom) = renameMap Fin.castSucc
    rw [Category.id_comp, hs, hrename, renameMap_comp_map]
    congr 1
    funext i
    exact s.symm_apply_apply _
  let j := timesLineReducedPullbackIso Y.Y Y.map Y.over ≪≫
    reducedPullbackIsoRight Y.map (renameMap Fin.castSucc) g r hr
  have hfst : j.hom ≫ reducedPullbackFst Y.map g = reducedPullbackFst Y.Y.str (affStr k 1) := by
    simp only [j, Iso.trans_hom, Category.assoc, reducedPullbackIsoRight,
      timesLineReducedPullbackIso, reducedPullbackLift_fst]
  refine ⟨j, hfst, ?_⟩
  change j.hom ≫ (reducedPullbackSnd Y.map g ≫ W.map) ≫ ρ.hom = _
  rw [Category.assoc (reducedPullbackSnd Y.map g) W.map ρ.hom]
  change j.hom ≫ (reducedPullbackSnd Y.map g ≫ g) = _
  rw [← reducedPullback_condition, ← Category.assoc, hfst]

set_option maxHeartbeats 600000 in
private theorem phasePush_pull_line₀ {e : Bool} {n n' : ℕ} {D : ConsSet k}
    (π : ConsSet.Hom (ConsSet.univ k n) D)
    (ρ : ConsSet.Hom (ConsSet.univ k n') (ConsSet.univ k n))
    (s : Fin (n + 1) ≃ Fin n') (hs : ρ.hom = renameMap (s ∘ Fin.castSucc))
    (φ : MvPolynomial (Fin n) k) (x : K0 (ConsSet.univ k n) e) :
    K0.phasePush (ρ.comp π) (MvPolynomial.rename (s ∘ Fin.castSucc) φ) (K0.pull ρ x) =
      K0.L D true * K0.phasePush π φ x := by
  induction x using K0.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb, mul_add]
  | neg a ha => simp [ha]
  | cls Y =>
    rw [K0.pull_cls_affine, K0.phasePush_cls, K0.phasePush_cls, K0.L_mul_cls_adm]
    let W := RelVar.affineBase k n'
    let g : Aff k n' ⟶ Aff k n := W.map ≫ ρ.hom
    obtain ⟨j, hfst, hmap⟩ := linePullbackOver Y.1 ρ s hs
    symm
    apply K0.cls_iso
    refine ⟨j, ?_, ?_⟩
    · change j.hom ≫ (Y.pullPiece ρ W).1.map ≫ ρ.hom ≫ π.hom =
        reducedPullbackFst Y.1.Y.str (affStr k 1) ≫ (Y.1.map ≫ π.hom)
      simpa only [Category.assoc] using! congrArg (· ≫ π.hom) hmap
    · let u : reducedPullback Y.1.map g ⟶ Aff k n' := (Y.pullPiece ρ W).1.map
      change j.hom.appTop.hom
          ((reducedPullbackFst Y.1.map g).appTop.hom Y.1.phase +
            u.appTop.hom (polyPhase (MvPolynomial.rename _ φ))) =
        (reducedPullbackFst Y.1.Y.str (affStr k 1)).appTop.hom
          (Y.1.phase + Y.1.map.appTop.hom (polyPhase φ))
      rw [map_add, map_add, ← appTop_comp_apply, hfst]
      congr 1
      have hφ : ρ.hom.appTop.hom (polyPhase φ) =
          polyPhase (MvPolynomial.rename (s ∘ Fin.castSucc) φ) := by
        rw [hs]
        exact renameMap_appTop_polyGlobal _ φ
      have hu : j.hom ≫ u ≫ ρ.hom = reducedPullbackFst Y.1.Y.str (affStr k 1) ≫ Y.1.map := hmap
      rw [← hφ]
      have hsections := congrArg (fun f : reducedPullback Y.1.Y.str (affStr k 1) ⟶ Aff k n =>
        f.appTop.hom (polyPhase φ)) hu
      simpa only [appTop_comp_apply] using! hsections

/-- Adding a free coordinate to the source of a phase map multiplies the resulting class by the
class of the affine line. -/
theorem KR.phasePush_pull_line {e : Bool} {n n' : ℕ} {D : ConsSet k}
    (π : ConsSet.Hom (ConsSet.univ k n) D)
    (ρ : ConsSet.Hom (ConsSet.univ k n') (ConsSet.univ k n))
    (s : Fin (n + 1) ≃ Fin n') (hs : ρ.hom = renameMap (s ∘ Fin.castSucc))
    (φ : MvPolynomial (Fin n) k) (x : KR (K0 (ConsSet.univ k n) e)) :
    KR.phasePush (ρ.comp π) (MvPolynomial.rename (s ∘ Fin.castSucc) φ) (KR.pull ρ x) =
      KL D true 1 * KR.phasePush π φ x := by
  obtain ⟨r, t, a, _, rfl⟩ := KRm.exists_decomp x
  have hp : (KR.pull (e := e) ρ : KR (K0 (ConsSet.univ k n) e) → _) =
      (KRm.map (K0.pullAlg (e := e) ρ).toLinearMap : KR (K0 (ConsSet.univ k n) e) → _) := rfl
  rw [hp]
  simp only [map_sum, KR.phasePush, KRm.map_of, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change KRm.of (i - r) (K0.phasePush (ρ.comp π) (MvPolynomial.rename (s ∘ Fin.castSucc) φ)
    (K0.pull ρ (a i))) = KL D true 1 * KRm.of (i - r) (K0.phasePush π φ (a i))
  rw [phasePush_pull_line₀ π ρ s hs φ]
  simp only [KL, KR.L_one, K0.algebraMap_X, KR.ι, KRm.of]
  change _ = ((1 : Lam) ⊗ₜ[ℤ[X]] K0.L D true) *
    (Lam.L (i - r) ⊗ₜ[ℤ[X]] K0.phasePush π φ (a i))
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]

private theorem push_pull_line₀ {e : Bool} {n n' : ℕ}
    (ρ : ConsSet.Hom (ConsSet.univ k n') (ConsSet.univ k n))
    (s : Fin (n + 1) ≃ Fin n') (hs : ρ.hom = renameMap (s ∘ Fin.castSucc))
    (x : K0 (ConsSet.univ k n) e) :
    K0.push ρ (K0.pull ρ x) = K0.L _ e * x := by
  induction x using K0.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb, mul_add]
  | neg a ha => simp [ha]
  | cls Y =>
    rw [K0.pull_cls_affine, K0.push_cls, K0.L_mul_cls_adm]
    obtain ⟨j, hfst, hmap⟩ := linePullbackOver Y.1 ρ s hs
    symm
    apply K0.cls_iso
    refine ⟨j, hmap, ?_⟩
    change j.hom.appTop.hom
      ((reducedPullbackFst Y.1.map ((RelVar.affineBase k n').map ≫ ρ.hom)).appTop.hom Y.1.phase) =
      (reducedPullbackFst Y.1.Y.str (affStr k 1)).appTop.hom Y.1.phase
    rw [← appTop_comp_apply, hfst]

private def renameConsHom {n n' : ℕ} (σ : Fin n → Fin n') :
    ConsSet.Hom (ConsSet.univ k n') (ConsSet.univ k n) :=
  ⟨renameMap σ, renameMap_over σ, fun _ _ => Set.mem_univ _⟩

private theorem consHom_eq {D D' : ConsSet k} {f g : ConsSet.Hom D D'} (h : f.hom = g.hom) :
    f = g := by
  cases f
  cases g
  cases h
  rfl

private theorem push_pull_renameEquiv₀ {e : Bool} {n n' : ℕ} (s : Fin n ≃ Fin n')
    (x : K0 (ConsSet.univ k n) e) :
    K0.push (renameConsHom s) (K0.pull (renameConsHom s) x) = x := by
  induction x using K0.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | neg a ha => simp [ha]
  | cls Y =>
    let ρ := renameConsHom (k := k) s
    let W := RelVar.affineBase k n'
    let g : Aff k n' ⟶ Aff k n := W.map ≫ ρ.hom
    let η := renameSchemeIso (k := k) s
    have hg : g = η.inv := by
      change 𝟙 (Aff k n') ≫ renameMap s = η.inv
      rw [Category.id_comp]
      rfl
    have hη : η.hom ≫ g = 𝟙 _ := hg ▸ η.hom_inv_id
    let j : Y.1.Y.X ≅ reducedPullback Y.1.map g :=
      { hom := reducedPullbackLift Y.1.map g (𝟙 _) (Y.1.map ≫ η.hom)
          (by rw [Category.id_comp, Category.assoc, hη]; exact (Category.comp_id Y.1.map).symm)
        inv := reducedPullbackFst Y.1.map g
        hom_inv_id := reducedPullbackLift_fst _ _ _ _ _
        inv_hom_id := by
          apply reducedPullback_hom_ext
          · rw [Category.assoc, reducedPullbackLift_fst, Category.comp_id, Category.id_comp]
          · rw [Category.assoc, reducedPullbackLift_snd, ← Category.assoc, reducedPullback_condition,
              Category.assoc, hg, Iso.inv_hom_id, Category.comp_id, Category.id_comp] }
    rw [K0.pull_cls_affine, K0.push_cls]
    symm
    apply K0.cls_iso
    refine ⟨j, ?_, ?_⟩
    · change j.hom ≫ (reducedPullbackSnd Y.1.map g ≫ W.map) ≫ ρ.hom = Y.1.map
      rw [Category.assoc (reducedPullbackSnd Y.1.map g)]
      change j.hom ≫ reducedPullbackSnd Y.1.map g ≫ g = _
      rw [← reducedPullback_condition, ← Category.assoc]
      change (j.hom ≫ j.inv) ≫ _ = _
      rw [j.hom_inv_id, Category.id_comp]
    · change j.hom.appTop.hom ((j.inv.appTop).hom Y.1.phase) = Y.1.phase
      rw [← appTop_comp_apply, j.hom_inv_id, appTop_id_apply]

set_option maxHeartbeats 1000000 in
private theorem push_pull_renameInj₀ {e : Bool} {n n' : ℕ} (σ : Fin n → Fin n')
    (hσ : Function.Injective σ) (x : K0 (ConsSet.univ k n) e) :
    K0.push (renameConsHom σ) (K0.pull (renameConsHom σ) x) = K0.L _ e ^ (n' - n) * x := by
  classical
  have hn : n ≤ n' := by simpa using Fintype.card_le_of_injective σ hσ
  induction n' with
  | zero =>
    have hn0 : n = 0 := by omega
    subst n
    let s := Equiv.ofBijective σ ⟨hσ, fun j => j.elim0⟩
    simpa using! push_pull_renameEquiv₀ s x
  | succ m ih =>
    by_cases h : n = m + 1
    · have hb : Function.Bijective σ := (Fintype.bijective_iff_injective_and_card σ).mpr
        ⟨hσ, by simpa using h⟩
      simpa [h] using! push_pull_renameEquiv₀ (Equiv.ofBijective σ hb) x
    · have hn' : n ≤ m := by omega
      have hns : ¬ Function.Surjective σ := fun hs => by
        have hcard : m + 1 ≤ n := by simpa using Fintype.card_le_of_surjective σ hs
        omega
      rw [Function.Surjective] at hns
      push Not at hns
      obtain ⟨j, hj⟩ := hns
      let s := (finSuccEquiv' (Fin.last m)).trans (finSuccEquiv' j).symm
      have hs (i : Fin m) : s (Fin.castSucc i) = j.succAbove i := by
        rw [show s (Fin.castSucc i) = (finSuccEquiv' j).symm (finSuccEquiv' (Fin.last m) (i.castSucc)) from rfl,
          finSuccEquiv'_last_apply_castSucc, finSuccEquiv'_symm_some]
      let τ (i : Fin n) : Fin m := Classical.choose (Fin.exists_succAbove_eq (hj i))
      have hτ (i : Fin n) : j.succAbove (τ i) = σ i := Classical.choose_spec (Fin.exists_succAbove_eq (hj i))
      have hinj : Function.Injective τ := fun i i' h => hσ ((hτ i).symm.trans ((congrArg _ h).trans (hτ i')))
      let ρ := renameConsHom (k := k) (j.succAbove)
      let π := renameConsHom (k := k) τ
      have hρ : ρ.hom = renameMap (s ∘ Fin.castSucc) := by
        change renameMap j.succAbove = _
        congr 1
        exact funext fun i => (hs i).symm
      have hc : ρ.comp π = renameConsHom (k := k) σ := by
        apply consHom_eq
        change renameMap j.succAbove ≫ renameMap τ = renameMap σ
        rw [renameMap_comp_map]
        congr 1
        exact funext hτ
      rw [← hc, K0.pull_comp, K0.push_comp, push_pull_line₀ ρ s hρ, K0.push_L_mul]
      have hi := ih τ hinj hn'
      change K0.L _ e * (K0.push π (K0.pull π x)) = _
      rw [hi, ← mul_assoc, ← pow_succ', show m - n + 1 = m + 1 - n by omega]

/-- Pulling back and pushing forward along an injective renaming of coordinates multiplies the
class by the affine-space class of the omitted coordinates. -/
theorem KR.push_pull_renameInj {e : Bool} {n n' : ℕ}
    (ρ : ConsSet.Hom (ConsSet.univ k n') (ConsSet.univ k n)) (σ : Fin n → Fin n')
    (hρ : ρ.hom = renameMap σ) (hσ : Function.Injective σ) (x : KR (K0 (ConsSet.univ k n) e)) :
    KR.push ρ (KR.pull ρ x) = KL _ e (↑(n' - n) : ℚ) * x := by
  have hr : ρ = renameConsHom σ := consHom_eq hρ
  subst ρ
  obtain ⟨r, t, a, _, rfl⟩ := KRm.exists_decomp x
  let ρ := renameConsHom (k := k) σ
  have hp : (KR.pull (e := e) ρ : KR (K0 (ConsSet.univ k n) e) → _) =
      (KRm.map (K0.pullAlg (e := e) ρ).toLinearMap : KR (K0 (ConsSet.univ k n) e) → _) := rfl
  change KR.push ρ (KR.pull ρ _) = _
  rw [hp]
  simp only [map_sum, KR.push, KRm.map_of, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change KRm.of (i - r) (K0.push ρ (K0.pull ρ (a i))) = KL _ e (↑(n' - n) : ℚ) * KRm.of (i - r) (a i)
  rw [push_pull_renameInj₀ σ hσ]
  let c := K0.L (ConsSet.univ k n) e ^ (n' - n)
  have hc : KL (ConsSet.univ k n) e (↑(n' - n) : ℚ) = KR.ι _ c := by
    exact (KR.L_natCast (A := K0 (ConsSet.univ k n) e) (n' - n)).trans
      (by rw [K0.algebraMap_X, ← map_pow])
  rw [hc]
  change Lam.L (i - r) ⊗ₜ[ℤ[X]] (c * a i) =
    ((1 : Lam) ⊗ₜ[ℤ[X]] c) * (Lam.L (i - r) ⊗ₜ[ℤ[X]] a i)
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]

namespace LaurentSetting

/-- The polynomial coordinate for degree zero in a one-variable jet box. -/
def phaseAtZero (l H : ℤ) (hl : l ≤ 0) (hH : 0 < H) :
    MvPolynomial (Fin (Box.const 1 l H (hl.trans_lt hH)).dim) k :=
  MvPolynomial.X ((Box.const 1 l H (hl.trans_lt hH)).idx 0
    ⟨(-l).toNat, by simp only [Box.const]; omega⟩)

private theorem oneBoxDim_succ {l H : ℤ} (h : l < H) (h' : l < H + 1) :
    (Box.const 1 l H h).dim + 1 = (Box.const 1 l (H + 1) h').dim := by
  simp only [Box.dim, Box.const, Fin.sum_univ_one]
  omega

private theorem phaseAtZero_succ (l H : ℤ) (hl : l ≤ 0) (hH : 0 < H) (hH' : 0 < H + 1) :
    MvPolynomial.rename (finCongr (oneBoxDim_succ (hl.trans_lt hH) (hl.trans_lt hH')) ∘ Fin.castSucc)
      (phaseAtZero (k := k) l H hl hH) = phaseAtZero l (H + 1) hl hH' := by
  rw [phaseAtZero, MvPolynomial.rename_X, phaseAtZero]
  congr 1

set_option maxHeartbeats 1000000 in
private theorem truncation_oneBox_succ (l H : ℤ) (h : l < H) (h' : l < H + 1) :
    (truncation (k := k) (Box.const 1 l H h) (Box.const 1 l (H + 1) h') rfl
      (fun _ => by simp only [Box.const]; omega)).hom =
    renameMap (finCongr (oneBoxDim_succ h h') ∘ Fin.castSucc) := by
  let B := Box.const 1 l H h
  let B' := Box.const 1 l (H + 1) h'
  let hhi : ∀ i, B.hi i ≤ B'.hi i := fun _ => by change H ≤ H + 1; omega
  rw [Box.truncation_hom B B' rfl hhi]
  congr 1
  funext u
  obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective u
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  change Box.truncationIdx B B' rfl hhi (B.idx 0 j) = _
  rw [Box.truncationIdx_idx]
  apply Fin.ext
  simp [B, B', Box.idx]

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable [CharZero k] [CharZero (DiamondIntegral.Section2.VF M)] (L : LaurentSetting k M)

/-- The compensating power of the affine-line class makes the absolute phase realization
independent of the phase cutoff once cutoff one is available. -/
theorem phasePush_relClass_raise (R : Bounded.Rep (M := M) (L.S.base : Set M) 1)
    (l H : ℤ) (hl : l ≤ 0) (hH : 0 < H) (l' N : ℤ)
    (hR : L.WorksB R (Box.const 1 l 1 (by omega)) l' N) :
    KL _ true (1 - H) * KR.phasePush (coeffSpace (k := k) (Box.const 1 l H (by omega))).toPt
      (phaseAtZero l H hl hH) (L.relClass R (Box.const 1 l H (by omega)) l' N) =
    KR.phasePush (coeffSpace (k := k) (Box.const 1 l 1 (by omega))).toPt
      (phaseAtZero l 1 hl (by decide)) (L.relClass R (Box.const 1 l 1 (by omega)) l' N) := by
  obtain ⟨r, hr⟩ : ∃ r : ℕ, H = 1 + r := ⟨(H - 1).toNat, by omega⟩
  subst H
  induction r with
  | zero => simp [KL_zero_v]
  | succ r ih =>
    let C := Box.const 1 l (1 + (r : ℤ)) (by omega)
    let C' := Box.const 1 l ((1 + (r : ℤ)) + 1) (by omega)
    let π := (coeffSpace (k := k) C).toPt
    let ρ := truncation (k := k) C C' rfl (fun _ => by simp only [C, C', Box.const]; omega)
    have hRC : L.WorksB R C l' N := WorksB.mono L hR (fun _ => le_rfl)
      (fun _ => by change 1 ≤ 1 + (r : ℤ); omega) le_rfl le_rfl
    have hstep := L.relClass_change_H R C C' rfl
      (fun _ => by simp only [C, C', Box.const]; omega) l' N hRC
    have hp := KR.phasePush_pull_line π ρ (finCongr (oneBoxDim_succ (by omega) (by omega)))
      (truncation_oneBox_succ (k := k) l (1 + (r : ℤ)) (by omega) (by omega))
      (phaseAtZero (k := k) l (1 + (r : ℤ)) hl (by omega)) (L.relClass R C l' N)
    rw [ConsSet.Hom.eq_toPt (ρ.comp π), phaseAtZero_succ l (1 + (r : ℤ)) hl (by omega)
      (by omega), ← hstep] at hp
    change KL _ true (1 - ↑(1 + (r : ℤ) + 1)) *
      KR.phasePush (coeffSpace (k := k) C').toPt
        (phaseAtZero l (1 + (r : ℤ) + 1) hl (by omega)) (L.relClass R C' l' N) = _
    rw [hp, ← mul_assoc, ← KR.L_add]
    have he : (1 - (↑(1 + (r : ℤ) + 1) : ℚ)) + 1 = 1 - ↑(1 + (r : ℤ)) := by
      push_cast
      ring
    rw [he]
    exact ih (by omega) hR

set_option maxHeartbeats 600000 in
private theorem phasePush_relClass_lower (R : Bounded.Rep (M := M) (L.S.base : Set M) 1)
    (l₀ l H : ℤ) (hle : l₀ ≤ l) (hl : l ≤ 0) (hH : 0 < H) (l' N : ℤ)
    (hR : L.WorksB R (Box.const 1 l H (by omega)) l' N) :
    KR.phasePush (coeffSpace (k := k) (Box.const 1 l₀ H (by omega))).toPt
        (phaseAtZero l₀ H (hle.trans hl) hH) (L.relClass R (Box.const 1 l₀ H (by omega)) l' N) =
      KR.phasePush (coeffSpace (k := k) (Box.const 1 l H (by omega))).toPt
        (phaseAtZero l H hl hH) (L.relClass R (Box.const 1 l H (by omega)) l' N) := by
  let C := Box.const 1 l H (hl.trans_lt hH)
  let C₀ := Box.const 1 l₀ H (hle.trans_lt (hl.trans_lt hH))
  let hl₀ : ∀ i, C₀.lo i ≤ C.lo i := fun _ => hle
  let hh : C₀.hi = C.hi := rfl
  let ρ := zeroPadding (k := k) C C₀ hh hl₀
  let φ : MvPolynomial (Fin C₀.dim) k := phaseAtZero l₀ H (hle.trans hl) hH
  let ψ : MvPolynomial (Fin C.dim) k := phaseAtZero l H hl hH
  have hφ : ρ.hom.appTop.hom (polyPhase φ) = polyPhase ψ := by
    refine (specMap_appTop_polyPhase (paddingAlg (k := k) C C₀ hh hl₀).toRingHom φ).trans ?_
    congr 1
    change paddingAlg (k := k) C C₀ hh hl₀ (MvPolynomial.X (C₀.idx 0 ⟨(-l₀).toNat, _⟩)) = _
    rw [paddingAlg_X_idx]
    have h0 : l₀ + ((-l₀).toNat : ℤ) = 0 := by omega
    have hi : C.lo 0 ≤ C₀.lo 0 + ((-l₀).toNat : ℤ) := by
      change l ≤ l₀ + ((-l₀).toNat : ℤ)
      omega
    rw [dite_eq_left hi]
    congr 2
    apply Fin.ext
    change (l₀ + ((-l₀).toNat : ℤ) - l).toNat = (-l).toNat
    omega
  let π := (coeffSpace (k := k) C₀).toPt
  change KR.phasePush π φ (L.relClass R C₀ l' N) =
      KR.phasePush (coeffSpace (k := k) C).toPt ψ (L.relClass R C l' N)
  rw [L.relClass_change_l R C C₀ hh hl₀ l' N hR, KR.phasePush_push π ρ φ ψ hφ,
    ConsSet.Hom.eq_toPt (ρ.comp π)]

/-- For a representative with an arbitrary working phase box, the normalized phase integral
agrees with the exponential realization of its class. -/
theorem phasePush_relClass_eq_muExpK (Φ : FourierSection3.Bdd.FnOmega L.SetK)
    (R : Bounded.Rep (M := M) (L.S.base : Set M) 1)
    (hr : (Quotient.mk _ R : L.SetK.Fun 1) = Φ.1)
    (l H : ℤ) (hl : l ≤ 0) (hH : 0 < H) (l' N : ℤ)
    (hR : L.WorksB R (Box.const 1 l H (by omega)) l' N) :
    KL _ true (1 - H) * KR.phasePush (coeffSpace (k := k) (Box.const 1 l H (by omega))).toPt
        (phaseAtZero l H hl hH) (L.relClass R (Box.const 1 l H (by omega)) l' N) =
      L.muExpK (Ideal.Quotient.mk _ Φ) := by
  obtain ⟨R₁, h, l₁, N₁, hRep, hcoset, hR₁⟩ := L.existsNormalizedPhaseRep Φ
  let p : ℤ := -(h : ℤ)
  let q := min l p
  have hp : p ≤ 0 := by dsimp [p]; omega
  have hql := min_le_left l p
  have hqp := min_le_right l p
  have hq := hql.trans hl
  let B := Box.const 1 q H (hq.trans_lt hH)
  let B₁ := Box.const 1 q 1 (by omega)
  have hRq : L.WorksB R B l' N := WorksB.mono L hR (fun _ => hql) (fun _ => le_rfl) le_rfl le_rfl
  have hR₁q : L.WorksB R₁ B₁ l₁ N₁ :=
    WorksB.mono L hR₁ (fun _ => hqp) (fun _ => le_rfl) le_rfl le_rfl
  have hR₁qH : L.WorksB R₁ B l₁ N₁ :=
    WorksB.mono L hR₁q (fun _ => le_rfl) (fun _ => by change 1 ≤ H; omega) le_rfl le_rfl
  have hEq : R.Equivalent L.hc (ModelValueGroup M) R₁ := Quotient.exact (hr.trans hRep.symm)
  rw [← L.phasePush_relClass_lower R q l H hql hl hH l' N hR,
    L.relClass_eq_of_equivalent R R₁ hEq B l' N l₁ N₁ hRq hR₁qH,
    L.phasePush_relClass_raise R₁ q H hq hH l₁ N₁ hR₁q,
    L.phasePush_relClass_lower R₁ q p 1 hqp hp (by decide) l₁ N₁ hR₁,
    L.theorem_4_11.1 Φ R₁ h l₁ N₁ hRep hcoset hR₁]
  unfold muExpOf phaseAtZero degreeZeroCoord p
  simp

end LaurentSetting

end SpecializingHK.PaperIII.Section4
