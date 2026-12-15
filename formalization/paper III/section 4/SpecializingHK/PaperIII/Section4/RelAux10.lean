import SpecializingHK.PaperIII.Section4.RelAux4
import SpecializingHK.PaperIII.Section4.Exp
import FourierSection3.BoundedReindex

/-! # Reindexing the variables of a relative class -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language AlgebraicGeometry CategoryTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section2 DiamondIntegral.Section6.DiamondCategory
open FourierSection2 FourierSection3.Bdd

namespace SpecializingHK.PaperIII.Section4.LaurentSetting

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] [CharZero (VF M)]
variable {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)

/-- A reindexing of the variables in a box reindexes its coefficients without changing their degrees. -/
def Box.reindexCoeff {p q : ℕ} (B : Box p) (B' : Box q) (e : Fin p ≃ Fin q)
    (hlo : ∀ i, B'.lo (e i) = B.lo i) (hhi : ∀ i, B'.hi (e i) = B.hi i) : Fin B.dim ≃ Fin B'.dim :=
  finSigmaFinEquiv.symm.trans <|
    (Equiv.sigmaCongr e fun i => finCongr (by rw [hlo i, hhi i])).trans finSigmaFinEquiv

/-- The reindexed coefficient has the same degree in the reindexed variable. -/
theorem Box.reindexCoeff_idx {p q : ℕ} (B : Box p) (B' : Box q) (e : Fin p ≃ Fin q)
    (hlo : ∀ i, B'.lo (e i) = B.lo i) (hhi : ∀ i, B'.hi (e i) = B.hi i)
    (i : Fin p) (j : Fin (B.hi i - B.lo i).toNat) :
    B.reindexCoeff B' e hlo hhi (B.idx i j) = B'.idx (e i) (Fin.cast (by rw [hlo i, hhi i]) j) := by
  exact congrArg (fun p : Σ i, Fin (B.hi i - B.lo i).toNat =>
    B'.idx (e p.1) (Fin.cast (by rw [hlo p.1, hhi p.1]) p.2))
    (finSigmaFinEquiv.symm_apply_apply ⟨i, j⟩)

/-- Reindexing variables induces the corresponding isomorphism of coefficient spaces. -/
def Box.reindexHom {p q : ℕ} (B : Box p) (B' : Box q) (e : Fin p ≃ Fin q)
    (hlo : ∀ i, B'.lo (e i) = B.lo i) (hhi : ∀ i, B'.hi (e i) = B.hi i) :
    ConsSet.Hom (coeffSpace (k := k) B) (coeffSpace B') :=
  ⟨renameMap (B.reindexCoeff B' e hlo hhi).symm, renameMap_over _, fun _ _ => Set.mem_univ _⟩

private theorem jetCoords_surj {F : Type} {m n r : ℕ} (B : Box m) (l N : ℤ)
    (v : Fin (B.dim + n * (N - l).toNat + r) → F) :
    jetCoordsB B l N
      (fun i j => v (Fin.castAdd r (Fin.castAdd (n * (N - l).toNat) (B.idx i j))))
      (fun i j => v (Fin.castAdd r (Fin.natAdd B.dim (finProdFinEquiv (i, j)))))
      (fun i => v (Fin.natAdd (B.dim + n * (N - l).toNat) i)) = v := by
  funext u
  refine Fin.addCases (fun u₁ => ?_) (fun u₂ => ?_) u
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) u₁
    · simp only [jetCoordsB, Fin.append_left, Box.idx, Sigma.eta]
      rw [Equiv.apply_symm_apply finSigmaFinEquiv i]
    · simp only [jetCoordsB, Fin.append_left, Fin.append_right, Prod.mk.eta, Equiv.apply_symm_apply]
  · simp only [jetCoordsB, Fin.append_right]

private theorem fullCoords_reindex {F : Type} {p q n r : ℕ} {B : Box p} {B' : Box q}
    (e : Fin p ≃ Fin q) (hlo : ∀ i, B'.lo (e i) = B.lo i) (hhi : ∀ i, B'.hi (e i) = B.hi i)
    (l N : ℤ) (z : (i : Fin q) → Fin (B'.hi i - B'.lo i).toNat → F)
    (a : Fin n → Fin (N - l).toNat → F) (s : Fin r → F) :
    jetCoordsB B' l N z a s ∘ liftEquiv (liftEquiv (B.reindexCoeff B' e hlo hhi) (n * (N - l).toNat)) r =
      jetCoordsB B l N (fun i j => z (e i) (Fin.cast (by rw [hlo i, hhi i]) j)) a s := by
  simp only [jetCoordsB, append_liftEquiv]
  congr 2
  funext u
  obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective u
  change z (finSigmaFinEquiv.symm (B.reindexCoeff B' e hlo hhi (B.idx i j))).1
      (finSigmaFinEquiv.symm (B.reindexCoeff B' e hlo hhi (B.idx i j))).2 = _
  rw [Box.reindexCoeff_idx]
  have hleft := congrArg (fun p : Σ i, Fin (B'.hi i - B'.lo i).toNat => z p.1 p.2)
    (finSigmaFinEquiv.symm_apply_apply ⟨e i, Fin.cast (by rw [hlo i, hhi i]) j⟩)
  have hright := congrArg (fun p : Σ i, Fin (B.hi i - B.lo i).toNat =>
    z (e p.1) (Fin.cast (by rw [hlo p.1, hhi p.1]) p.2)) (finSigmaFinEquiv.symm_apply_apply ⟨i, j⟩)
  exact hleft.trans hright.symm

private theorem jetPoint_reindex {F : Type} [Field F] [CharZero F] [Algebra k F] (E : L.Ext F)
    {p q n r : ℕ} {B : Box p} {B' : Box q}
    (e : Fin p ≃ Fin q) (hlo : ∀ i, B'.lo (e i) = B.lo i) (hhi : ∀ i, B'.hi (e i) = B.hi i)
    (l N : ℤ) (z : (i : Fin q) → Fin (B'.hi i - B'.lo i).toNat → F)
    (a : Fin n → Fin (N - l).toNat → F) (γ : Fin r → WithTop ℤ) (s : Fin r → F) :
    ((jetPointB E B' l N γ z a s).1 ∘ liftEquiv e n, (jetPointB E B' l N γ z a s).2) =
      jetPointB E B l N γ (fun i j => z (e i) (Fin.cast (by rw [hlo i, hhi i]) j)) a s := by
  simp only [jetPointB, append_liftEquiv]
  congr 2
  funext i
  change E.LF.ι (∑ j : Fin (B'.hi (e i) - B'.lo (e i)).toNat,
    HahnSeries.single (B'.lo (e i) + j) (z (e i) j)) = _
  congr 1
  symm
  apply Finset.sum_equiv (finCongr (show (B.hi i - B.lo i).toNat = (B'.hi (e i) - B'.lo (e i)).toNat by
    rw [hlo i, hhi i]))
  · intro j
    simp
  · intro j _
    exact congrArg (fun a : ℤ => HahnSeries.single (a + j)
      (z (e i) (Fin.cast (by rw [hlo i, hhi i]) j))) (hlo i).symm

set_option maxHeartbeats 1500000 in
private theorem coeffClass_reindex {p q n : ℕ} {B : Box p} {B' : Box q}
    (e : Fin p ≃ Fin q) (hlo : ∀ i, B'.lo (e i) = B.lo i) (hhi : ∀ i, B'.hi (e i) = B.hi i)
    (X : VFObject (L.S.base : Set M) (p + n)) (l N : ℤ) (γ : Fin X.labels → WithTop ℤ) (r : ℚ) :
    K0.consClass (e := false) (L.coeffProjB (Bounded.permObj (liftEquiv e n) X) B' l N γ r) =
      K0.push (B.reindexHom B' e hlo hhi) (K0.consClass (L.coeffProjB X B l N γ r)) := by
  let Y := Bounded.permObj (liftEquiv e n) X
  let η := B.reindexCoeff B' e hlo hhi
  let d := n * (N - l).toNat
  let u := liftEquiv (liftEquiv η d) X.labels
  let f := renameMap (k := k) u
  let ρ := B.reindexHom (k := k) B' e hlo hhi
  let π := L.coeffProjB X B l N γ r
  let π' := L.coeffProjB Y B' l N γ r
  have hmaps : f ≫ (π.comp ρ).hom = π'.hom := by
    change renameMap (k := k) u ≫
      (renameMap (fun i => Fin.castAdd X.labels (Fin.castAdd d i)) ≫ renameMap η.symm) = renameMap _
    rw [renameMap_comp, renameMap_comp]
    congr 1
    funext i
    simp [u, liftEquiv]
    rfl
  have hcoeff : L.coeffSetB Y B' l N γ r = f ⁻¹' L.coeffSetB X B l N γ r := by
    let F := AlgebraicClosure k
    have : CharZero F := Algebra.charZero_of_charZero k F
    obtain ⟨E⟩ := L.exists_ext_algebraicClosure
    apply constructible_eq_of_tuplePoints (𝕂 := F) _ _ (L.coeffSetB_spec Y B' l N γ r).1
      (isConstructible_preimage_specMap _ (L.coeffSetB_spec X B l N γ r).1)
    intro w
    let z : (i : Fin q) → Fin (B'.hi i - B'.lo i).toNat → F :=
      fun i j => w (Fin.castAdd X.labels (Fin.castAdd d (B'.idx i j)))
    let a : Fin n → Fin (N - l).toNat → F :=
      fun i j => w (Fin.castAdd X.labels (Fin.natAdd B'.dim (finProdFinEquiv (i, j))))
    let s : Fin X.labels → F := fun i => w (Fin.natAdd (B'.dim + d) i)
    have hw : jetCoordsB B' l N z a s = w := jetCoords_surj _ _ _ w
    have hc := fullCoords_reindex e hlo hhi l N z a s
    change tuplePoint (k := k) w ∈ L.coeffSetB Y B' l N γ r ↔
      renameMap u (tuplePoint (k := k) w) ∈ L.coeffSetB X B l N γ r
    rw [renameMap_tuplePoint, ← hw]
    change _ ↔ tuplePoint (k := k) (jetCoordsB B' l N z a s ∘ u) ∈ _
    rw [hc]
    rw [(L.coeffSetB_spec Y B' l N γ r).2 F E z a s,
      (L.coeffSetB_spec X B l N γ r).2 F E _ a s]
    have hJ := L.jetPoint_reindex E e hlo hhi l N z a γ s
    simp only [Y, Bounded.mem_permObj, Bounded.permObj_form, hJ]
    rfl
  let i := renameMapIso (k := k) u
  have hfs : Function.Surjective f := by
    intro x
    refine ⟨i.inv x, ?_⟩
    change i.hom (i.inv x) = x
    rw [← Scheme.Hom.comp_apply, i.inv_hom_id]
    rfl
  let : IsClosedImmersion f := IsClosedImmersion.spec_of_surjective _ (MvPolynomial.rename_surjective _ u.surjective)
  change K0.consClass π' = K0.push ρ (K0.push π 1)
  rw [← K0.push_comp]
  apply K0.consClass_closedImmersion_image π' (π.comp ρ) f hmaps
  change L.coeffSetB X B l N γ r = f '' L.coeffSetB Y B' l N γ r
  rw [hcoeff, Set.image_preimage_eq _ hfs]

private theorem relClassObj_support_reindex {m n : ℕ}
    (X : VFObject (L.S.base : Set M) (m + n)) (B : Box m) (l N : ℤ) :
    (Function.support fun t : (Fin X.labels → WithTop ℤ) × ℚ =>
      Kι _ false (K0.consClass (L.coeffProjB X B l N t.1 t.2)) *
        KL _ false ((n : ℚ) / 2 - (n : ℚ) * N - t.2)).Finite := by
  refine (L.coeffSetB_finite X B l N).subset ?_
  intro t ht
  by_contra hn
  apply ht
  have hx : L.coeffSetB X B l N t.1 t.2 = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
  dsimp only
  rw [K0.consClass_empty _ hx, map_zero, zero_mul]

/-- The relative class of a reindexed representative is pushed forward along the reindexing of the coefficient space. -/
theorem relClass_reindex {p q : ℕ} {B : Box p} {B' : Box q}
    (e : Fin p ≃ Fin q) (hlo : ∀ i, B'.lo (e i) = B.lo i) (hhi : ∀ i, B'.hi (e i) = B.hi i)
    (R : Bounded.Rep (M := M) (L.S.base : Set M) p) (l N : ℤ) :
    L.relClass (reindexRep (S := L.SetK) e R) B' l N =
      KR.push (B.reindexHom B' e hlo hhi) (L.relClass R B l N) := by
  have hobj {n : ℕ} (X : VFObject (L.S.base : Set M) (p + n)) :
      L.relClassObj (Bounded.permObj (liftEquiv e n) X) B' l N =
        KR.push (B.reindexHom B' e hlo hhi) (L.relClassObj X B l N) := by
    rw [relClassObj, relClassObj, map_finsum _ (L.relClassObj_support_reindex X B l N)]
    refine finsum_congr fun t => ?_
    rw [KR.push_mul_L, L.coeffClass_reindex e hlo hhi X l N t.1 t.2]
  simp only [relClass, reindexRep, List.map_map, map_list_sum, map_sub]
  congr 1 <;> congr 1 <;> exact List.map_congr_left fun X _ => hobj X.2

end SpecializingHK.PaperIII.Section4.LaurentSetting
