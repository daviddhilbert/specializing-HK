import SpecializingHK.PaperIII.Section4.RelClass
import SpecializingHK.PaperIII.Section4.BaseChangeK
import SpecializingHK.PaperIII.Section4.ExpAux1
import SpecializingHK.PaperIII.Section4.ExpAux2
import FourierSection3.BoundedKCCRing
import FourierSection3.BoundedLemma33

/-!
# Auxiliary lemmas for `Exp.lean` (Part 3): convolution and multiplicativity of `μ^exp_K`

This file proves `LaurentSetting.muExpOmega_mul`: `μ^exp_K(Φ ⋆ Ψ) = μ^exp_K(Φ) · μ^exp_K(Ψ)` for
`Φ, Ψ ∈ fn^b(Ω)`, following the proof of Theorem 4.11 in §4.3 of the paper:

* `LaurentSetting.muKRC_value_jetTuple_indep`: for a fixed tuple of coefficients `z` in a field
  extension `F ⊇ k`, `μ_{E_F}(f(jetTuple E B z))` does not depend on the choice of embedding
  `E : L.Ext F`.
* `LaurentSetting.fibre_pull_relClass`: fibre of `KR.pull σ (L.relClass R B l' N)` at any point `p`
  expressed over a single chosen embedding `E : L.Ext κ(p)`.
* `appendEquiv`, `isoBB`, `isoBBInv`: reindexing `D_{B ⊞ B} ≅ 𝔸^{dim B + dim B}`.
* `worksB_shear_prodRep`, `worksB_starRep`: working boxes for the shear product
  `R_H` representing `(a, x) ↦ Ψ(a - x) Φ(x)` and the convolution representative `R_star`.
* **Identity 1** (`relClass_shear_prodRep`):
  `isoBBInv^* I_{R_H} = sub^* I_{R₂} · snd^* I_{R₁}` (by fibre detection + `fibre_pull_relClass`).
* **Identity 2** (`relClass_starRep`):
  `I_{R_star} = fst_! (isoBBInv^* I_{R_H})` (by fibre detection + Proposition 4.10 (2) Fubini +
  Proposition 4.6 (1)).
* `muExpOmega_mul`: combining Identities 1 and 2 via `shearAffHom`, `shearInvAffHom`, and
  `KR.phasePushAux_push_addAffHom_mul`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open AlgebraicGeometry CategoryTheory Topology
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

/-! ### Independence of `E : L.Ext F` and fibre of pulled-back relative classes -/

private theorem jetCoords_surj_aux {F : Type} {n r : ℕ} (l N : ℤ)
    (v : Fin (n * (N - l).toNat + r) → F) :
    jetCoords l N
      (fun i j => v (Fin.castAdd r (finProdFinEquiv (i, j))))
      (fun i => v (Fin.natAdd (n * (N - l).toNat) i)) = v := by
  funext u
  refine Fin.addCases (fun u₁ => ?_) (fun u₂ => ?_) u
  · simp only [jetCoords, Fin.append_left, Prod.mk.eta, Equiv.apply_symm_apply]
  · simp only [jetCoords, Fin.append_right]

private theorem jetCoordsB_surj_aux {F : Type} {m n r : ℕ} (B : Box m) (l' N : ℤ)
    (v : Fin (B.dim + n * (N - l').toNat + r) → F) :
    jetCoordsB B l' N
      (fun i j => v (Fin.castAdd r (Fin.castAdd (n * (N - l').toNat) (B.idx i j))))
      (fun i j => v (Fin.castAdd r (Fin.natAdd B.dim (finProdFinEquiv (i, j)))))
      (fun i => v (Fin.natAdd (B.dim + n * (N - l').toNat) i)) = v := by
  funext u
  refine Fin.addCases (fun u₁ => ?_) (fun u₂ => ?_) u
  · refine Fin.addCases (fun a => ?_) (fun b => ?_) u₁
    · simp only [jetCoordsB, Fin.append_left, Box.idx, Sigma.eta]
      rw [Equiv.apply_symm_apply finSigmaFinEquiv a]
    · simp only [jetCoordsB, Fin.append_left, Fin.append_right, Prod.mk.eta, Equiv.apply_symm_apply]
  · simp only [jetCoordsB, Fin.append_right]

private theorem jetCoordsB_idx {F : Type} {m n r : ℕ} (B : Box m) (l' N : ℤ)
    (z : (i : Fin m) → Fin (B.hi i - B.lo i).toNat → F)
    (z' : Fin n → Fin (N - l').toNat → F) (ξ : Fin r → F)
    (i : Fin m) (j : Fin (B.hi i - B.lo i).toNat) :
    jetCoordsB B l' N z z' ξ (Fin.castAdd r (Fin.castAdd (n * (N - l').toNat) (B.idx i j))) =
      z i j := by
  simp only [jetCoordsB, Fin.append_left]
  change (fun p : Σ i' : Fin m, Fin (B.hi i' - B.lo i').toNat => z p.1 p.2)
    (finSigmaFinEquiv.symm (B.idx i j)) = z i j
  rw [show finSigmaFinEquiv.symm (B.idx i j) =
    (⟨i, j⟩ : Σ i' : Fin m, Fin (B.hi i' - B.lo i').toNat) from
    Equiv.symm_apply_apply finSigmaFinEquiv (⟨i, j⟩ : Σ i' : Fin m, Fin (B.hi i' - B.lo i').toNat)]

/-- The support of the finsum defining `L.relClassObj` is finite. -/
theorem relClassObj_support_finite_aux {m n : ℕ}
    (X : VFObject (L.S.base : Set M) (m + n)) (B : Box m) (l' N : ℤ) :
    (Function.support fun p : (Fin X.labels → WithTop ℤ) × ℚ =>
      Kι _ false (K0.consClass (L.coeffProjB X B l' N p.1 p.2)) *
        KL _ false ((n : ℚ) / 2 - (n : ℚ) * N - p.2)).Finite := by
  refine (L.coeffSetB_finite X B l' N).subset ?_
  intro q hq
  by_contra hne
  apply hq
  dsimp only
  have hempty : L.coeffSetB X B l' N q.1 q.2 = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
  rw [K0.consClass_empty (L.coeffProjB X B l' N q.1 q.2) hempty, map_zero, zero_mul]

omit [CharZero (VF M)] in
/-- The entries of `jetTuple E B z` lie in the base of `E.LF`. -/
theorem adjoinPt_jetTuple_subset {L : LaurentSetting k M} {F : Type} [Field F] [CharZero F]
    [Algebra k F] (E : L.Ext F) {m : ℕ} (B : Box m)
    (z : (i : Fin m) → Fin (B.hi i - B.lo i).toNat → F) :
    Bounded.adjoinPt (L.S.base : Set M) (jetTuple E B z) ⊆ (E.LF.S.base : Set M) := by
  refine Set.union_subset E.base_le ?_
  rintro _ ⟨i, rfl⟩
  exact (E.LF.base_vf (jetTuple E B z i)).mpr ⟨_, rfl⟩

omit [CharZero (VF M)] in
/-- Passing from `IsCutoffB` on `X` to `IsCutoff` on a fibre over an extension `E`. -/
theorem IsCutoffB.fibreExt {m n : ℕ} {X : VFObject (L.S.base : Set M) (m + n)}
    {B : Box m} {l' N : ℤ} (hX : L.IsCutoffB X B l' N)
    {F : Type} [Field F] [CharZero F] [Algebra k F] (E : L.Ext F)
    (a : Fin m → VF M) (hsub : Bounded.adjoinPt (L.S.base : Set M) a ⊆ (E.LF.S.base : Set M)) :
    E.LF.IsCutoff (Bounded.extObj hsub (Bounded.fibreObject X a)) l' N := by
  refine ⟨hX.1, ?_, ?_⟩
  · intro q hq i
    rw [E.vt_eq]
    simpa only [Fin.append_right] using (hX.2.1 _ hq).2 i
  · intro x y s hy
    have hy' : (∀ i : Fin m, (L.vt ^ B.hi i).val ≤
          vfValue ((Fin.append (0 : Fin m → _) y) (Fin.castAdd n i))) ∧
        (∀ i : Fin n, (L.vt ^ N).val ≤
          vfValue ((Fin.append (0 : Fin m → _) y) (Fin.natAdd m i))) := by
      refine ⟨fun i => ?_, fun i => ?_⟩
      · simpa only [Fin.append_left, Pi.zero_apply] using L.vt_zpow_le_vfValue_zero (B.hi i)
      · simpa only [Fin.append_right, E.vt_eq] using hy i
    have hadd : Fin.append a x + Fin.append (0 : Fin m → _) y = Fin.append a (x + y) := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp
      · simp
    have hstep := hX.2.2 (Fin.append a x) (Fin.append (0 : Fin m → _) y) s hy'.1 hy'.2
    rwa [hadd] at hstep

/-- For a fixed coefficient tuple `z` over `F ⊇ k` and an object `X` with `IsCutoffB`, the
realization `μ_{E_F}(X_{a})` at `a = jetTuple E B z` does not depend on the embedding `E : L.Ext F`. -/
theorem muKRC_valueAt_jetTuple_indep {m n : ℕ}
    (X : VFObject (L.S.base : Set M) (m + n)) (B : Box m) (l' N : ℤ)
    (hX : L.IsCutoffB X B l' N) {F : Type} [Field F] [CharZero F] [Algebra k F]
    (E₁ E₂ : L.Ext F) (z : (i : Fin m) → Fin (B.hi i - B.lo i).toNat → F) :
    E₁.LF.muKRC (Bounded.baseChangeKRC L.hc (ModelValueGroup M) (adjoinPt_jetTuple_subset E₁ B z)
        (Bounded.valueAt L.hc (ModelValueGroup M) X (jetTuple E₁ B z))) =
      E₂.LF.muKRC (Bounded.baseChangeKRC L.hc (ModelValueGroup M) (adjoinPt_jetTuple_subset E₂ B z)
        (Bounded.valueAt L.hc (ModelValueGroup M) X (jetTuple E₂ B z))) := by
  let Xa₁ := Bounded.extObj (adjoinPt_jetTuple_subset E₁ B z)
    (Bounded.fibreObject X (jetTuple E₁ B z))
  let Xa₂ := Bounded.extObj (adjoinPt_jetTuple_subset E₂ B z)
    (Bounded.fibreObject X (jetTuple E₂ B z))
  have hjet (E : L.Ext F) :
      E.LF.muKRC (Bounded.baseChangeKRC L.hc (ModelValueGroup M) (adjoinPt_jetTuple_subset E B z)
          (Bounded.valueAt L.hc (ModelValueGroup M) X (jetTuple E B z))) =
        E.LF.jetSum (Bounded.extObj (adjoinPt_jetTuple_subset E B z)
          (Bounded.fibreObject X (jetTuple E B z))) l' N := by
    rw [Bounded.valueAt, Bounded.baseChangeKRC_toKRC, Bounded.baseChange_cls, E.LF.muKRC_toKRC]
    exact E.LF.proposition_4_9 _ l' N (hX.fibreExt L E _ _)
  rw [hjet E₁, hjet E₂, E₁.LF.jetSum_eq_finsum_prod, E₂.LF.jetSum_eq_finsum_prod]
  refine finsum_congr fun q => ?_
  congr 2
  have hset : E₁.LF.coeffSet Xa₁ l' N q.1 q.2 = E₂.LF.coeffSet Xa₂ l' N q.1 q.2 := by
    let F' := AlgebraicClosure F
    have : CharZero F' := Algebra.charZero_of_charZero F F'
    obtain ⟨E₁'⟩ := E₁.LF.exists_ext_algebraicClosure
    obtain ⟨E₂'⟩ := E₂.LF.exists_ext_algebraicClosure
    apply constructible_eq_of_tuplePoints (k := F) (𝕂 := F') _ _
      (E₁.LF.coeffSet_spec Xa₁ l' N q.1 q.2).1 (E₂.LF.coeffSet_spec Xa₂ l' N q.1 q.2).1
    intro w
    let z' : Fin n → Fin (N - l').toNat → F' :=
      fun i j => w (Fin.castAdd X.labels (finProdFinEquiv (i, j)))
    let ξ : Fin X.labels → F' := fun i => w (Fin.natAdd (n * (N - l').toNat) i)
    have hw : jetCoords l' N z' ξ = w := jetCoords_surj_aux l' N w
    let zA : (i : Fin m) → Fin (B.hi i - B.lo i).toNat → F' :=
      fun i j => algebraMap F F' (z i j)
    have hmem_iff (E : L.Ext F) (E' : E.LF.Ext F') :
        let Xa := Bounded.extObj (adjoinPt_jetTuple_subset E B z)
          (Bounded.fibreObject X (jetTuple E B z))
        tuplePoint (k := F) w ∈ E.LF.coeffSet Xa l' N q.1 q.2 ↔
          tuplePoint (k := k) (jetCoordsB B l' N zA z' ξ) ∈ L.coeffSetB X B l' N q.1 q.2 := by
      intro Xa
      rw [← hw, (E.LF.coeffSet_spec Xa l' N q.1 q.2).2 F' E' z' ξ,
        (L.coeffSetB_spec X B l' N q.1 q.2).2 F' (E.trans E') zA z' ξ]
      have hjt : jetTuple (E.trans E') B zA = jetTuple E B z := by
        funext i
        change E'.LF.ι (∑ j : Fin (B.hi i - B.lo i).toNat,
            HahnSeries.single (B.lo i + (j : ℤ)) (algebraMap F F' (z i j))) =
          E.LF.ι (∑ j : Fin (B.hi i - B.lo i).toNat, HahnSeries.single (B.lo i + (j : ℤ)) (z i j))
        rw [← sum_single_map (algebraMap F F'), E'.comp]
      have hjp : jetPointB (E.trans E') B l' N q.1 zA z' ξ =
          (Fin.append (jetTuple E B z) (jetPoint E' l' N q.1 z' ξ).1,
            (jetPoint E' l' N q.1 z' ξ).2) := by
        refine Prod.ext ?_ rfl
        simp only [jetPointB, hjt, jetPoint]
        rfl
      have hcar : jetPoint E' l' N q.1 z' ξ ∈ Xa.carrier.carrier ↔
          jetPointB (E.trans E') B l' N q.1 zA z' ξ ∈ X.carrier.carrier := by
        rw [hjp]; rfl
      constructor
      · rintro ⟨h1, h2, hm, hf⟩
        refine ⟨h1, h2, hcar.mp hm, ?_⟩
        exact (gmv_congr X (hcar.mp hm) hm hjp).trans hf
      · rintro ⟨h1, h2, hm, hf⟩
        refine ⟨h1, h2, hcar.mpr hm, ?_⟩
        exact (gmv_congr X (hcar.mpr hm) hm hjp.symm).trans hf
    exact (hmem_iff E₁ E₁').trans (hmem_iff E₂ E₂').symm
  have hloc : E₁.LF.coeffLocus Xa₁ l' N q.1 q.2 = E₂.LF.coeffLocus Xa₂ l' N q.1 q.2 := by
    unfold coeffLocus
    congr 1
  rw [hloc]

/-- Representative version of `muKRC_valueAt_jetTuple_indep`. -/
theorem muKRC_value_jetTuple_indep {m : ℕ}
    (R : Bounded.Rep (M := M) (L.S.base : Set M) m) (B : Box m) (l' N : ℤ)
    (hR : L.WorksB R B l' N) {F : Type} [Field F] [CharZero F] [Algebra k F]
    (E₁ E₂ : L.Ext F) (z : (i : Fin m) → Fin (B.hi i - B.lo i).toNat → F) :
    E₁.LF.muKRC (Bounded.baseChangeKRC L.hc (ModelValueGroup M) (adjoinPt_jetTuple_subset E₁ B z)
        (R.value L.hc (ModelValueGroup M) (jetTuple E₁ B z))) =
      E₂.LF.muKRC (Bounded.baseChangeKRC L.hc (ModelValueGroup M) (adjoinPt_jetTuple_subset E₂ B z)
        (R.value L.hc (ModelValueGroup M) (jetTuple E₂ B z))) := by
  simp only [Bounded.Rep.value, map_sub, map_list_sum, List.map_map]
  congr 1
  · congr 1
    refine List.map_congr_left fun X hX => ?_
    exact L.muKRC_valueAt_jetTuple_indep X.2 B l' N (hR X (List.mem_append_left _ hX)) E₁ E₂ z
  · congr 1
    refine List.map_congr_left fun X hX => ?_
    exact L.muKRC_valueAt_jetTuple_indep X.2 B l' N (hR X (List.mem_append_right _ hX)) E₁ E₂ z

omit [CharZero k] in
/-- The residue field map of `Spec.map ψ` sends `residueCoordinate (f p) g` to
`residueCoordinate p (ψ g)`. -/
theorem residueFieldMap_specMap_residueCoordinate {m₁ m₂ : ℕ}
    (ψ : MvPolynomial (Fin m₂) k →ₐ[k] MvPolynomial (Fin m₁) k) (p : Aff k m₁)
    (g : MvPolynomial (Fin m₂) k) :
    let f : Aff k m₁ ⟶ Aff k m₂ := Spec.map (CommRingCat.ofHom ψ.toRingHom)
    (f.residueFieldMap p).hom (residueCoordinate (f p) g) = residueCoordinate p (ψ g) := by
  intro f
  rw [residueCoordinate_eq_Γevaluation (f p) g, residueCoordinate_eq_Γevaluation p (ψ g)]
  exact (Scheme.Γevaluation_naturality_apply f p _).trans
    (congrArg ((Aff k m₁).Γevaluation p).hom (specMap_appTop_polyGlobal ψ.toRingHom g))

omit [CharZero (VF M)] in
private theorem baseChangeKRC_value_congr {m : ℕ}
    {S T : Set M} (R : Bounded.Rep (M := M) S m) {a b : Fin m → VF M}
    (hab : a = b) (ha : Bounded.adjoinPt S a ⊆ T) (hb : Bounded.adjoinPt S b ⊆ T) :
    Bounded.baseChangeKRC L.hc (ModelValueGroup M) ha (R.value L.hc (ModelValueGroup M) a) =
      Bounded.baseChangeKRC L.hc (ModelValueGroup M) hb (R.value L.hc (ModelValueGroup M) b) := by
  subst hab; rfl

/-- The fibre at `p` of `KR.pull σ (L.relClass R B l' N)`, for a polynomial morphism `σ = Spec.map ψ`,
expressed using any chosen embedding `E : L.Ext κ(p)`. -/
theorem fibre_pull_relClass {m₁ m₂ : ℕ} (R : Bounded.Rep (M := M) (L.S.base : Set M) m₂)
    (B : Box m₂) (l' N : ℤ) (hR : L.WorksB R B l' N)
    (σ : ConsSet.Hom (ConsSet.univ k m₁) (coeffSpace (k := k) B))
    (ψ : MvPolynomial (Fin B.dim) k →ₐ[k] MvPolynomial (Fin m₁) k)
    (hσ : σ.hom = Spec.map (CommRingCat.ofHom ψ.toRingHom))
    (p : (ConsSet.univ k m₁).carrier) (E : L.Ext (ResField m₁ p.1)) :
    let p0 : Aff k m₁ := p.1
    let z : (i : Fin m₂) → Fin (B.hi i - B.lo i).toNat → ResField m₁ p0 :=
      fun i j => residueCoordinate p0 (ψ (MvPolynomial.X (B.idx i j)))
    KR.fibre p (KR.pull σ (L.relClass R B l' N)) =
      E.LF.muKRC (Bounded.baseChangeKRC L.hc (ModelValueGroup M) (adjoinPt_jetTuple_subset E B z)
        (R.value L.hc (ModelValueGroup M) (jetTuple E B z))) := by
  intro p0 z
  let q : (coeffSpace (k := k) B).carrier := ⟨σ.hom p0, Set.mem_univ _⟩
  let q0 : Aff k B.dim := q.1
  let : Algebra (ResField B.dim q0) (ResField m₁ p0) := (σ.hom.residueFieldMap p0).hom.toAlgebra
  have hrf (g : MvPolynomial (Fin B.dim) k) :
      algebraMap (ResField B.dim q0) (ResField m₁ p0) (residueCoordinate q0 g) =
        residueCoordinate p0 (ψ g) := by
    change (σ.hom.residueFieldMap p0).hom (residueCoordinate (σ.hom p0) g) = _
    have hspec := residueFieldMap_specMap_residueCoordinate ψ p0 g
    revert hspec
    rw [← hσ]
    intro hspec
    exact hspec
  have : IsScalarTower k (ResField B.dim q0) (ResField m₁ p0) :=
    IsScalarTower.of_algebraMap_eq fun c => by
      rw [← residueCoordinate_C p0 c, ← residueCoordinate_C q0 c, hrf (MvPolynomial.C c)]
      exact congrArg (residueCoordinate p0) (ψ.commutes c).symm
  obtain ⟨E₀⟩ := L.exists_ext_resField B.dim q0
  have hcard : Cardinal.mk (ResField m₁ p0) ≤ Cardinal.mk (ResField B.dim q0) :=
    (ResField.card_le m₁ p0).trans
      (Cardinal.mk_le_of_injective (algebraMap k (ResField B.dim q0)).injective)
  obtain ⟨E'⟩ := E₀.LF.exists_ext (ResField m₁ p0) hcard
  let E₁ : L.Ext (ResField m₁ p0) := E₀.trans E'
  have hpt_eq : pointTuple q0 E₀ = jetTuple E₁ B z := by
    funext i
    change E₀.LF.ι (∑ j : Fin (B.hi i - B.lo i).toNat,
        HahnSeries.single (B.lo i + (j : ℤ))
          (((Aff k B.dim).Γevaluation q0).hom
            ((Scheme.ΓSpecIso _).inv.hom (MvPolynomial.X (B.idx i j))))) =
      E'.LF.ι (∑ j : Fin (B.hi i - B.lo i).toNat, HahnSeries.single (B.lo i + (j : ℤ)) (z i j))
    rw [← E'.comp, sum_single_map]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [← residueCoordinate_eq_Γevaluation q0 (MvPolynomial.X (B.idx i j))]
    exact hrf (MvPolynomial.X (B.idx i j))
  let fq : KVarPt (ResField B.dim q0) := KR.fibre q (L.relClass R B l' N)
  have h1 : KR.fibre p (KR.pull σ (L.relClass R B l' N)) =
      KR.baseChangePt (ResField m₁ p0) fq :=
    KR.fibre_pull_univ σ p (L.relClass R B l' N)
  have hfq : fq = E₀.LF.muKRC (Bounded.baseChangeKRC L.hc (ModelValueGroup M)
      (adjoinPt_pointTuple_subset q0 E₀) (R.value L.hc (ModelValueGroup M) (pointTuple q0 E₀))) :=
    L.proposition_4_10_1 R B l' N hR q E₀
  rw [h1, hfq, ← E₀.LF.proposition_4_7_2_KRC _ E', baseChangeKRC_baseChangeKRC]
  have hrew :
      E₁.LF.muKRC (Bounded.baseChangeKRC L.hc (ModelValueGroup M)
          ((adjoinPt_pointTuple_subset q0 E₀).trans E'.base_le)
          (R.value L.hc (ModelValueGroup M) (pointTuple q0 E₀))) =
        E₁.LF.muKRC (Bounded.baseChangeKRC L.hc (ModelValueGroup M)
          (adjoinPt_jetTuple_subset E₁ B z)
          (R.value L.hc (ModelValueGroup M) (jetTuple E₁ B z))) :=
    congrArg E₁.LF.muKRC (L.baseChangeKRC_value_congr R hpt_eq _ _)
  exact hrew.trans (L.muKRC_value_jetTuple_indep R B l' N hR E₁ E z)

/-! ### Reindexing `B.append B` and working boxes for shear product and convolution -/

/-- Forward map of `appendEquiv B`. -/
private def appendEquivToFun (B : Box 1) :
    Fin (B.dim + B.dim) → Fin (B.append B).dim :=
  Fin.addCases
    (fun a =>
      let p := finSigmaFinEquiv.symm a
      (B.append B).idx (Fin.castAdd 1 p.1)
        (Fin.cast (by simp only [Box.append, Fin.append_left]) p.2))
    (fun b =>
      let p := finSigmaFinEquiv.symm b
      (B.append B).idx (Fin.natAdd 1 p.1)
        (Fin.cast (by simp only [Box.append, Fin.append_right]) p.2))

/-- Inverse map of `appendEquiv B`. -/
private def appendEquivInvFun (B : Box 1) :
    Fin (B.append B).dim → Fin (B.dim + B.dim) :=
  fun w =>
    let p := finSigmaFinEquiv.symm w
    Fin.addCases
      (fun i₁ j => Fin.castAdd B.dim
        (B.idx i₁ (Fin.cast (by simp only [Box.append, Fin.append_left]) j)))
      (fun i₂ j => Fin.natAdd B.dim
        (B.idx i₂ (Fin.cast (by simp only [Box.append, Fin.append_right]) j)))
      p.1 p.2

private theorem appendEquivToFun_castAdd_idx (B : Box 1) (i : Fin 1)
    (j : Fin (B.hi i - B.lo i).toNat) :
    appendEquivToFun B (Fin.castAdd B.dim (B.idx i j)) =
      (B.append B).idx (Fin.castAdd 1 i)
        (Fin.cast (by simp only [Box.append, Fin.append_left]) j) := by
  rw [appendEquivToFun, Fin.addCases_left]
  change (fun p : Σ i' : Fin 1, Fin (B.hi i' - B.lo i').toNat =>
    (B.append B).idx (Fin.castAdd 1 p.1)
      (Fin.cast (by simp only [Box.append, Fin.append_left]) p.2))
    (finSigmaFinEquiv.symm (B.idx i j)) = _
  rw [show finSigmaFinEquiv.symm (B.idx i j) =
    (⟨i, j⟩ : Σ i' : Fin 1, Fin (B.hi i' - B.lo i').toNat) from
    Equiv.symm_apply_apply finSigmaFinEquiv (⟨i, j⟩ : Σ i' : Fin 1, Fin (B.hi i' - B.lo i').toNat)]

private theorem appendEquivToFun_natAdd_idx (B : Box 1) (i : Fin 1)
    (j : Fin (B.hi i - B.lo i).toNat) :
    appendEquivToFun B (Fin.natAdd B.dim (B.idx i j)) =
      (B.append B).idx (Fin.natAdd 1 i)
        (Fin.cast (by simp only [Box.append, Fin.append_right]) j) := by
  rw [appendEquivToFun, Fin.addCases_right]
  change (fun p : Σ i' : Fin 1, Fin (B.hi i' - B.lo i').toNat =>
    (B.append B).idx (Fin.natAdd 1 p.1)
      (Fin.cast (by simp only [Box.append, Fin.append_right]) p.2))
    (finSigmaFinEquiv.symm (B.idx i j)) = _
  rw [show finSigmaFinEquiv.symm (B.idx i j) =
    (⟨i, j⟩ : Σ i' : Fin 1, Fin (B.hi i' - B.lo i').toNat) from
    Equiv.symm_apply_apply finSigmaFinEquiv (⟨i, j⟩ : Σ i' : Fin 1, Fin (B.hi i' - B.lo i').toNat)]

/-- Coordinate bijection `Fin (B.dim + B.dim) ≃ Fin (B.append B).dim` aligning the two copies of `B`. -/
def appendEquiv (B : Box 1) : Fin (B.dim + B.dim) ≃ Fin (B.append B).dim where
  toFun := appendEquivToFun B
  invFun := appendEquivInvFun B
  left_inv u := by
    refine Fin.addCases (fun a => ?_) (fun b => ?_) u
    · let p : Σ i' : Fin 1, Fin (B.hi i' - B.lo i').toNat := finSigmaFinEquiv.symm a
      have ha : a = B.idx p.1 p.2 := (Equiv.apply_symm_apply finSigmaFinEquiv a).symm
      rw [ha, appendEquivToFun_castAdd_idx]
      change (fun q : Σ i' : Fin (1 + 1), Fin ((B.append B).hi i' - (B.append B).lo i').toNat =>
        Fin.addCases (motive := fun i' => Fin ((B.append B).hi i' - (B.append B).lo i').toNat →
            Fin (B.dim + B.dim))
          (fun i₁ j => Fin.castAdd B.dim
            (B.idx i₁ (Fin.cast (by simp only [Box.append, Fin.append_left]) j)))
          (fun i₂ j => Fin.natAdd B.dim
            (B.idx i₂ (Fin.cast (by simp only [Box.append, Fin.append_right]) j)))
          q.1 q.2)
        (finSigmaFinEquiv.symm ((B.append B).idx (Fin.castAdd 1 p.1)
          (Fin.cast (by simp only [Box.append, Fin.append_left]) p.2))) = _
      rw [show finSigmaFinEquiv.symm ((B.append B).idx (Fin.castAdd 1 p.1)
            (Fin.cast (by simp only [Box.append, Fin.append_left]) p.2)) =
          (⟨Fin.castAdd 1 p.1, Fin.cast (by simp only [Box.append, Fin.append_left]) p.2⟩ :
            Σ i' : Fin (1 + 1), Fin ((B.append B).hi i' - (B.append B).lo i').toNat) from
          Equiv.symm_apply_apply finSigmaFinEquiv _]
      dsimp only
      rw [Fin.addCases_left]
      congr 2
    · let p : Σ i' : Fin 1, Fin (B.hi i' - B.lo i').toNat := finSigmaFinEquiv.symm b
      have hb : b = B.idx p.1 p.2 := (Equiv.apply_symm_apply finSigmaFinEquiv b).symm
      rw [hb, appendEquivToFun_natAdd_idx]
      change (fun q : Σ i' : Fin (1 + 1), Fin ((B.append B).hi i' - (B.append B).lo i').toNat =>
        Fin.addCases (motive := fun i' => Fin ((B.append B).hi i' - (B.append B).lo i').toNat →
            Fin (B.dim + B.dim))
          (fun i₁ j => Fin.castAdd B.dim
            (B.idx i₁ (Fin.cast (by simp only [Box.append, Fin.append_left]) j)))
          (fun i₂ j => Fin.natAdd B.dim
            (B.idx i₂ (Fin.cast (by simp only [Box.append, Fin.append_right]) j)))
          q.1 q.2)
        (finSigmaFinEquiv.symm ((B.append B).idx (Fin.natAdd 1 p.1)
          (Fin.cast (by simp only [Box.append, Fin.append_right]) p.2))) = _
      rw [show finSigmaFinEquiv.symm ((B.append B).idx (Fin.natAdd 1 p.1)
            (Fin.cast (by simp only [Box.append, Fin.append_right]) p.2)) =
          (⟨Fin.natAdd 1 p.1, Fin.cast (by simp only [Box.append, Fin.append_right]) p.2⟩ :
            Σ i' : Fin (1 + 1), Fin ((B.append B).hi i' - (B.append B).lo i').toNat) from
          Equiv.symm_apply_apply finSigmaFinEquiv _]
      dsimp only
      rw [Fin.addCases_right]
      congr 2
  right_inv w := by
    dsimp only [appendEquivInvFun]
    have hw : finSigmaFinEquiv (finSigmaFinEquiv.symm w) = w :=
      Equiv.apply_symm_apply finSigmaFinEquiv w
    generalize finSigmaFinEquiv.symm w = p at hw
    cases p with
    | mk i j =>
      revert j hw
      refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
      · intro j hw
        change appendEquivToFun B (Fin.addCases _ _ (Fin.castAdd 1 i₁) j) = w
        rw [Fin.addCases_left, appendEquivToFun_castAdd_idx, ← hw]
        congr 1
      · intro j hw
        change appendEquivToFun B (Fin.addCases _ _ (Fin.natAdd 1 i₂) j) = w
        rw [Fin.addCases_right, appendEquivToFun_natAdd_idx, ← hw]
        congr 1

/-- `appendEquiv B` sends the left block to the `Fin.castAdd 1` block of `B.append B`. -/
theorem appendEquiv_castAdd_idx (B : Box 1) (i : Fin 1) (j : Fin (B.hi i - B.lo i).toNat) :
    appendEquiv B (Fin.castAdd B.dim (B.idx i j)) =
      (B.append B).idx (Fin.castAdd 1 i)
        (Fin.cast (by simp only [Box.append, Fin.append_left]) j) :=
  appendEquivToFun_castAdd_idx B i j

/-- `appendEquiv B` sends the right block to the `Fin.natAdd 1` block of `B.append B`. -/
theorem appendEquiv_natAdd_idx (B : Box 1) (i : Fin 1) (j : Fin (B.hi i - B.lo i).toNat) :
    appendEquiv B (Fin.natAdd B.dim (B.idx i j)) =
      (B.append B).idx (Fin.natAdd 1 i)
        (Fin.cast (by simp only [Box.append, Fin.append_right]) j) :=
  appendEquivToFun_natAdd_idx B i j

/-- The isomorphism `D_{B ⊞ B} → 𝔸^{dim B + dim B}`. -/
def isoBB (B : Box 1) :
    ConsSet.Hom (coeffSpace (k := k) (B.append B)) (ConsSet.univ k (B.dim + B.dim)) :=
  ⟨renameMap (k := k) (appendEquiv B), renameMap_over _, fun _ _ => Set.mem_univ _⟩

/-- The inverse isomorphism `𝔸^{dim B + dim B} → D_{B ⊞ B}`. -/
def isoBBInv (B : Box 1) :
    ConsSet.Hom (ConsSet.univ k (B.dim + B.dim)) (coeffSpace (k := k) (B.append B)) :=
  ⟨renameMap (k := k) (appendEquiv B).symm, renameMap_over _, fun _ _ => Set.mem_univ _⟩

omit [CharZero k] in
/-- `isoBB B` followed by `isoBBInv B` is the identity on `D_{B ⊞ B}`. -/
theorem isoBB_comp_inv (B : Box 1) :
    (isoBB (k := k) B).comp (isoBBInv B) = ConsSet.Hom.id (coeffSpace (B.append B)) := by
  apply ConsSet.Hom.ext
  change renameMap (k := k) (appendEquiv B) ≫ renameMap (k := k) (appendEquiv B).symm = 𝟙 _
  rw [renameMap, renameMap, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro c; simp
  · intro i; simp

omit [CharZero k] in
/-- `isoBBInv B` followed by `isoBB B` is the identity on `𝔸^{dim B + dim B}`. -/
theorem isoBBInv_comp (B : Box 1) :
    (isoBBInv (k := k) B).comp (isoBB B) = ConsSet.Hom.id (ConsSet.univ k (B.dim + B.dim)) := by
  apply ConsSet.Hom.ext
  change renameMap (k := k) (appendEquiv B).symm ≫ renameMap (k := k) (appendEquiv B) = 𝟙 _
  rw [renameMap, renameMap, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro c; simp
  · intro i; simp

omit [CharZero (VF M)] in
/-- Every term of `prodRep S R₂ R₁` is `prodHom S X₂ X₁` for terms of `R₂` and `R₁`. -/
theorem mem_prodRep_append {S : FourierSection2.Setting M} {n m : ℕ}
    (R₂ : Bounded.Rep (M := M) (S.C.base : Set M) n)
    (R₁ : Bounded.Rep (M := M) (S.C.base : Set M) m)
    {Y : Bounded.HomRep (M := M) (S.C.base : Set M) (n + m)}
    (hY : Y ∈ (prodRep S R₂ R₁).pos ++ (prodRep S R₂ R₁).neg) :
    ∃ X₂ ∈ R₂.pos ++ R₂.neg, ∃ X₁ ∈ R₁.pos ++ R₁.neg, Y = prodHom S X₂ X₁ := by
  have hlist : ∀ (L₂ : List (Bounded.HomRep (M := M) (S.C.base : Set M) n))
      (L₁ : List (Bounded.HomRep (M := M) (S.C.base : Set M) m)),
      Y ∈ prodList S L₂ L₁ → ∃ X₂ ∈ L₂, ∃ X₁ ∈ L₁, Y = prodHom S X₂ X₁ := by
    intro L₂ L₁ hmem
    obtain ⟨X₂, hX₂, hmem'⟩ := List.mem_flatMap.mp hmem
    obtain ⟨X₁, hX₁, rfl⟩ := List.mem_map.mp hmem'
    exact ⟨X₂, hX₂, X₁, hX₁, rfl⟩
  simp only [prodRep, List.mem_append] at hY
  rcases hY with (h | h) | (h | h)
  · obtain ⟨X₂, h₂, X₁, h₁, rfl⟩ := hlist _ _ h
    exact ⟨X₂, List.mem_append_left _ h₂, X₁, List.mem_append_left _ h₁, rfl⟩
  · obtain ⟨X₂, h₂, X₁, h₁, rfl⟩ := hlist _ _ h
    exact ⟨X₂, List.mem_append_right _ h₂, X₁, List.mem_append_right _ h₁, rfl⟩
  · obtain ⟨X₂, h₂, X₁, h₁, rfl⟩ := hlist _ _ h
    exact ⟨X₂, List.mem_append_left _ h₂, X₁, List.mem_append_right _ h₁, rfl⟩
  · obtain ⟨X₂, h₂, X₁, h₁, rfl⟩ := hlist _ _ h
    exact ⟨X₂, List.mem_append_right _ h₂, X₁, List.mem_append_left _ h₁, rfl⟩

omit [CharZero (VF M)] in
private theorem shear_prodObj_labels (X₂ X₁ : Bounded.HomRep (M := M) (L.S.base : Set M) 1) :
    ((shearT L.setK).push (X₂.1 + X₁.1) (prodObj L.hc X₂.2 X₁.2)).labels =
      X₂.2.labels + X₁.2.labels :=
  congrArg VFObject.labels ((shearT L.setK).fibre (X₂.1 + X₁.1) (prodObj L.hc X₂.2 X₁.2) 0)

omit [CharZero (VF M)] in
private theorem shear_prodObj_spec (X₂ X₁ : Bounded.HomRep (M := M) (L.S.base : Set M) 1)
    (a x : Fin 1 → VF M) (z : Fin (X₂.1 + X₁.1) → VF M)
    (s : Fin ((shearT L.setK).push (X₂.1 + X₁.1) (prodObj L.hc X₂.2 X₁.2)).labels → RVInfinity M) :
    let Wobj : VFObject (L.S.base : Set M) ((1 + 1) + (X₂.1 + X₁.1)) :=
      (shearT L.setK).push (X₂.1 + X₁.1) (prodObj L.hc X₂.2 X₁.2)
    let s' : Fin (X₂.2.labels + X₁.2.labels) → RVInfinity M :=
      s ∘ Fin.cast (L.shear_prodObj_labels X₂ X₁).symm
    ((Fin.append (pt2 a x) z, s) ∈ Wobj.carrier.carrier ↔
      (Fin.append (a - x) (z ∘ Fin.castAdd X₁.1), s' ∘ Fin.castAdd X₁.2.labels) ∈ X₂.2.carrier.carrier ∧
      (Fin.append x (z ∘ Fin.natAdd X₂.1), s' ∘ Fin.natAdd X₂.2.labels) ∈ X₁.2.carrier.carrier) ∧
    ∀ (hp : (Fin.append (pt2 a x) z, s) ∈ Wobj.carrier.carrier)
      (hp2 : (Fin.append (a - x) (z ∘ Fin.castAdd X₁.1), s' ∘ Fin.castAdd X₁.2.labels) ∈ X₂.2.carrier.carrier)
      (hp1 : (Fin.append x (z ∘ Fin.natAdd X₂.1), s' ∘ Fin.natAdd X₂.2.labels) ∈ X₁.2.carrier.carrier),
      gammaMapValue Wobj.form ⟨(Fin.append (pt2 a x) z, s), hp⟩ =
        gammaMapValue X₂.2.form ⟨_, hp2⟩ * gammaMapValue X₁.2.form ⟨_, hp1⟩ := by
  intro Wobj s'
  let τ := shearT L.setK
  let P := prodObj L.hc X₂.2 X₁.2
  let E1 := τ.fibre (X₂.1 + X₁.1) P (pt2 a x)
  let E2 := fibreObject_prodObj L.hc X₂.2 X₁.2 (a - x) x
  have hpt : τ.pt (pt2 a x) = pt2 (a - x) x := unaryPt_pt2 a x
  have E1' : Bounded.extObj (Bounded.subset_pairBase_left (L.S.base : Set M) (pt2 a x) (τ.pt (pt2 a x)))
        (Bounded.fibreObject Wobj (pt2 a x)) =
      Bounded.extObj (Bounded.subset_pairBase_right (L.S.base : Set M) (pt2 a x) (τ.pt (pt2 a x)))
        (Bounded.fibreObject P (τ.pt (pt2 a x))) := E1
  have hs'_eq : s ∘ Fin.cast (congrArg VFObject.labels E1').symm = s' :=
    funext fun _ => congrArg s (Fin.ext rfl)
  have hmem1 : (Fin.append (pt2 a x) z, s) ∈ Wobj.carrier.carrier ↔
      (z, s') ∈ (Bounded.fibreObject P (pt2 (a - x) x)).carrier.carrier := by
    have hm := obj_eq_mem E1' (z, s)
    rw [hs'_eq] at hm
    change (Fin.append (pt2 a x) z, s) ∈ Wobj.carrier.carrier ↔
      (Fin.append (τ.pt (pt2 a x)) z, s') ∈ P.carrier.carrier at hm
    rw [hpt] at hm
    exact hm
  have hmem2 : (z, s') ∈ (Bounded.fibreObject P (pt2 (a - x) x)).carrier.carrier ↔
      (Fin.append (a - x) (z ∘ Fin.castAdd X₁.1), s' ∘ Fin.castAdd X₁.2.labels) ∈ X₂.2.carrier.carrier ∧
      (Fin.append x (z ∘ Fin.natAdd X₂.1), s' ∘ Fin.natAdd X₂.2.labels) ∈ X₁.2.carrier.carrier := by
    have hm := obj_eq_mem E2 (z, s')
    have hs'' : s' ∘ Fin.cast (congrArg VFObject.labels E2).symm = s' :=
      funext fun _ => congrArg s' (Fin.ext rfl)
    rw [hs''] at hm
    exact hm.trans (mem_mixedProductDomain _ _ _)
  refine ⟨hmem1.trans hmem2, fun hp hp2 hp1 => ?_⟩
  have hq1 : (z, s ∘ Fin.cast (congrArg VFObject.labels E1').symm) ∈
      (Bounded.extObj _ (Bounded.fibreObject P (τ.pt (pt2 a x)))).carrier.carrier :=
    (obj_eq_mem E1' (z, s)).mp hp
  have hq1' : (z, s') ∈ (Bounded.fibreObject P (pt2 (a - x) x)).carrier.carrier := by
    rw [hs'_eq] at hq1
    change (Fin.append (τ.pt (pt2 a x)) z, s') ∈ P.carrier.carrier at hq1
    rwa [hpt] at hq1
  have hq2 : (z, s' ∘ Fin.cast (congrArg VFObject.labels E2).symm) ∈
      (VFObject.product L.hc _ _).carrier.carrier :=
    (obj_eq_mem E2 (z, s')).mp hq1'
  have hf1 : gammaMapValue Wobj.form ⟨(Fin.append (pt2 a x) z, s), hp⟩ =
      gammaMapValue (Bounded.fibreObject P (pt2 (a - x) x)).form ⟨(z, s'), hq1'⟩ := by
    refine (obj_eq_form E1' (z, s) hp hq1).trans ?_
    exact gmv_congr P hq1 hq1' (Prod.ext (congrArg (fun u => Fin.append u z) hpt) hs'_eq)
  have hf2 : gammaMapValue (Bounded.fibreObject P (pt2 (a - x) x)).form ⟨(z, s'), hq1'⟩ =
      gammaMapValue X₂.2.form ⟨_, hp2⟩ * gammaMapValue X₁.2.form ⟨_, hp1⟩ := by
    refine (obj_eq_form E2 (z, s') hq1' hq2).trans ?_
    refine (productForm_value L.hc _ _ z _ hq2).trans ?_
    exact congrArg₂ (· * ·)
      (gmv_congr X₂.2 _ hp2 (Prod.ext rfl (funext fun _ => congrArg s' (Fin.ext rfl))))
      (gmv_congr X₁.2 _ hp1 (Prod.ext rfl (funext fun _ => congrArg s' (Fin.ext rfl))))
  exact hf1.trans hf2

omit [CharZero (VF M)] in
/-- `B_h ⊞ B_h` with `(l', N)` works for the shear product representative
`R_H = (shearT)_* (R₂ ⊠ R₁)` whenever `B_h` with `(l', N)` works for `R₁` and `R₂`. -/
theorem worksB_shear_prodRep (R₁ R₂ : Bounded.Rep (M := M) (L.S.base : Set M) 1)
    (h : ℕ) (l' N : ℤ)
    (hR₁ : L.WorksB R₁ (Box.const 1 (-(h : ℤ)) 1 (by omega)) l' N)
    (hR₂ : L.WorksB R₂ (Box.const 1 (-(h : ℤ)) 1 (by omega)) l' N) :
    let B := Box.const 1 (-(h : ℤ)) 1 (by omega)
    L.WorksB (Bounded.Rep.push (shearT L.setK) (prodRep L.setK R₂ R₁)) (B.append B) l' N := by
  intro B W hW
  obtain ⟨Y, hY, rfl⟩ := mem_map_pair (φ := Bounded.HomRep.push (shearT L.setK)) hW
  obtain ⟨X₂, hX₂, X₁, hX₁, rfl⟩ := mem_prodRep_append (S := L.setK) R₂ R₁ hY
  have h1 := hR₁ X₁ hX₁
  have h2 := hR₂ X₂ hX₂
  let Wobj : VFObject (L.S.base : Set M) ((1 + 1) + (X₂.1 + X₁.1)) :=
    (shearT L.setK).push (X₂.1 + X₁.1) (prodObj L.hc X₂.2 X₁.2)
  change L.IsCutoffB Wobj (B.append B) l' N
  have hW_spec := L.shear_prodObj_spec X₂ X₁
  refine ⟨h1.1, fun p hp => ?_, fun u v s hv1 hv2 => ?_⟩
  · let ax : Fin (1 + 1) → VF M := fun i => p.1 (Fin.castAdd (X₂.1 + X₁.1) i)
    let a : Fin 1 → VF M := fun i => ax (Fin.castAdd 1 i)
    let x : Fin 1 → VF M := fun i => ax (Fin.natAdd 1 i)
    let z : Fin (X₂.1 + X₁.1) → VF M := fun i => p.1 (Fin.natAdd (1 + 1) i)
    have hax : ax = pt2 a x := (Fin.append_castAdd_natAdd (f := ax)).symm
    have hp_eq : p.1 = Fin.append (pt2 a x) z := by
      rw [← hax]
      exact (Fin.append_castAdd_natAdd (f := p.1)).symm
    have hp' : (Fin.append (pt2 a x) z, p.2) ∈ Wobj.carrier.carrier := by rwa [← hp_eq]
    obtain ⟨hp2, hp1⟩ := (hW_spec a x z p.2).1.mp hp'
    have hax_bound : (L.vt ^ (-(h : ℤ))).val ≤ vfValue (a 0 - x 0) :=
      (h2.2.1 _ hp2).1 0
    have hx_bound : (L.vt ^ (-(h : ℤ))).val ≤ vfValue (x 0) :=
      (h1.2.1 _ hp1).1 0
    have ha_bound : (L.vt ^ (-(h : ℤ))).val ≤ vfValue (a 0) := by
      have hadd := L.vt_zpow_le_vfValue_add hax_bound hx_bound
      rwa [sub_add_cancel] at hadd
    refine ⟨fun i => ?_, fun i => ?_⟩
    · refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
      · rw [Subsingleton.elim i₁ 0]
        change (L.vt ^ (-(h : ℤ))).val ≤ vfValue (a 0)
        exact ha_bound
      · rw [Subsingleton.elim i₂ 0]
        change (L.vt ^ (-(h : ℤ))).val ≤ vfValue (x 0)
        exact hx_bound
    · refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
      · simpa only [Fin.append_right, Function.comp_apply] using (h2.2.1 _ hp2).2 i₁
      · simpa only [Fin.append_right, Function.comp_apply] using (h1.2.1 _ hp1).2 i₂
  · let uax : Fin (1 + 1) → VF M := fun i => u (Fin.castAdd (X₂.1 + X₁.1) i)
    let a : Fin 1 → VF M := fun i => uax (Fin.castAdd 1 i)
    let x : Fin 1 → VF M := fun i => uax (Fin.natAdd 1 i)
    let z : Fin (X₂.1 + X₁.1) → VF M := fun i => u (Fin.natAdd (1 + 1) i)
    let vax : Fin (1 + 1) → VF M := fun i => v (Fin.castAdd (X₂.1 + X₁.1) i)
    let da : Fin 1 → VF M := fun i => vax (Fin.castAdd 1 i)
    let dx : Fin 1 → VF M := fun i => vax (Fin.natAdd 1 i)
    let dz : Fin (X₂.1 + X₁.1) → VF M := fun i => v (Fin.natAdd (1 + 1) i)
    have hu_eq : u = Fin.append (pt2 a x) z := by
      have h1' : uax = pt2 a x := (Fin.append_castAdd_natAdd (f := uax)).symm
      rw [← h1']; exact (Fin.append_castAdd_natAdd (f := u)).symm
    have huv_eq : u + v = Fin.append (pt2 (a + da) (x + dx)) (z + dz) := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
        · simp only [Pi.add_apply, a, da, uax, vax, pt2, Fin.append_left]
        · simp only [Pi.add_apply, x, dx, uax, vax, pt2, Fin.append_left, Fin.append_right]
      · simp only [Pi.add_apply, z, dz, Fin.append_right]
    have hda : (L.vt ^ (1 : ℤ)).val ≤ vfValue (da 0) := hv1 (Fin.castAdd 1 0)
    have hdx : (L.vt ^ (1 : ℤ)).val ≤ vfValue (dx 0) := hv1 (Fin.natAdd 1 0)
    have hdax : (L.vt ^ (1 : ℤ)).val ≤ vfValue (da 0 - dx 0) :=
      L.vt_zpow_le_vfValue_sub hda hdx
    let s' : Fin (X₂.2.labels + X₁.2.labels) → RVInfinity M :=
      s ∘ Fin.cast (L.shear_prodObj_labels X₂ X₁).symm
    have hstep2 := h2.2.2
      (Fin.append (a - x) (z ∘ Fin.castAdd X₁.1))
      (Fin.append (da - dx) (dz ∘ Fin.castAdd X₁.1))
      (s' ∘ Fin.castAdd X₁.2.labels)
      (fun i => by rw [Subsingleton.elim i 0]; exact hdax)
      (fun i => by simpa only [Fin.append_right, Function.comp_apply, dz] using hv2 (Fin.castAdd X₁.1 i))
    have hstep1 := h1.2.2
      (Fin.append x (z ∘ Fin.natAdd X₂.1))
      (Fin.append dx (dz ∘ Fin.natAdd X₂.1))
      (s' ∘ Fin.natAdd X₂.2.labels)
      (fun i => by rw [Subsingleton.elim i 0]; exact hdx)
      (fun i => by simpa only [Fin.append_right, Function.comp_apply, dz] using hv2 (Fin.natAdd X₂.1 i))
    have hadd2 : Fin.append (a - x) (z ∘ Fin.castAdd X₁.1) +
          Fin.append (da - dx) (dz ∘ Fin.castAdd X₁.1) =
        Fin.append ((a + da) - (x + dx)) ((z + dz) ∘ Fin.castAdd X₁.1) := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp [Fin.append_left]; ring
      · simp [Fin.append_right]
    have hadd1 : Fin.append x (z ∘ Fin.natAdd X₂.1) +
          Fin.append dx (dz ∘ Fin.natAdd X₂.1) =
        Fin.append (x + dx) ((z + dz) ∘ Fin.natAdd X₂.1) := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp [Fin.append_left]
      · simp [Fin.append_right]
    rw [hadd2] at hstep2
    rw [hadd1] at hstep1
    have hiff : (u, s) ∈ Wobj.carrier.carrier ↔ (u + v, s) ∈ Wobj.carrier.carrier := by
      rw [huv_eq, hu_eq, (hW_spec a x z s).1, (hW_spec (a + da) (x + dx) (z + dz) s).1]
      exact and_congr hstep2.1 hstep1.1
    refine ⟨hiff, fun hu huv => ?_⟩
    have hu' : (Fin.append (pt2 a x) z, s) ∈ Wobj.carrier.carrier := by rwa [← hu_eq]
    have huv' : (Fin.append (pt2 (a + da) (x + dx)) (z + dz), s) ∈ Wobj.carrier.carrier := by
      rwa [← huv_eq]
    obtain ⟨hp2, hp1⟩ := (hW_spec a x z s).1.mp hu'
    obtain ⟨hq2, hq1⟩ := (hW_spec (a + da) (x + dx) (z + dz) s).1.mp huv'
    calc gammaMapValue Wobj.form ⟨(u, s), hu⟩
        = gammaMapValue Wobj.form ⟨(Fin.append (pt2 a x) z, s), hu'⟩ :=
          gmv_congr Wobj hu hu' (Prod.ext hu_eq rfl)
      _ = gammaMapValue X₂.2.form ⟨_, hp2⟩ * gammaMapValue X₁.2.form ⟨_, hp1⟩ :=
          (hW_spec a x z s).2 hu' hp2 hp1
      _ = gammaMapValue X₂.2.form ⟨_, hq2⟩ * gammaMapValue X₁.2.form ⟨_, hq1⟩ :=
          congrArg₂ (· * ·) (hstep2.2 hp2 hq2) (hstep1.2 hp1 hq1)
      _ = gammaMapValue Wobj.form ⟨(Fin.append (pt2 (a + da) (x + dx)) (z + dz), s), huv'⟩ :=
          ((hW_spec (a + da) (x + dx) (z + dz) s).2 huv' hq2 hq1).symm
      _ = gammaMapValue Wobj.form ⟨(u + v, s), huv⟩ :=
          gmv_congr Wobj huv' huv (Prod.ext huv_eq.symm rfl)

omit [CharZero (VF M)] in
/-- If `B_h ⊞ B_h` with `(l', N)` works for `R_H`, then `B_h` with `(min (min (-h) l') 0, max 1 N)`
works for `R_star = smulRep intObj (Rep.pint R_H)`. -/
theorem worksB_starRep (R_H : Bounded.Rep (M := M) (L.S.base : Set M) (1 + 1))
    (h : ℕ) (l' N : ℤ)
    (hRH : L.WorksB R_H ((Box.const 1 (-(h : ℤ)) 1 (by omega)).append
      (Box.const 1 (-(h : ℤ)) 1 (by omega))) l' N) :
    L.WorksB
      (smulRep L.setK (Bounded.intObj L.hc (L.S.base : Set M)) (Bounded.Rep.pint (n := 1) (m := 1) R_H))
      (Box.const 1 (-(h : ℤ)) 1 (by omega)) (min (min (-(h : ℤ)) l') 0) (max 1 N) := by
  let B := Box.const 1 (-(h : ℤ)) 1 (by omega)
  let O := Bounded.intObj L.hc (L.S.base : Set M)
  intro Z hZ
  obtain ⟨P, hP, rfl⟩ := mem_map_pair (φ := smulHom L.setK O) hZ
  obtain ⟨W, hW, rfl⟩ := mem_map_pair (φ := Bounded.HomRep.pint (n := 1) (m := 1)) hP
  have hWcut := hRH W hW
  let W' : VFObject (L.S.base : Set M) (1 + (1 + W.1)) :=
    Bounded.permObj (finCongr (Nat.add_assoc 1 1 W.1)) W.2
  let Zobj : VFObject (L.S.base : Set M) (1 + ((1 + W.1) + 1)) :=
    Bounded.permObj (finCongr (Nat.add_assoc 1 (1 + W.1) 1)) (VFObject.product L.hc W' O)
  change L.IsCutoffB Zobj B (min (min (-(h : ℤ)) l') 0) (max 1 N)
  have hmem_iff : ∀ (a x : Fin 1 → VF M) (z : Fin W.1 → VF M) (o : Fin 1 → VF M)
      (s : Fin (W.2.labels + O.labels) → RVInfinity M),
      (Fin.append a (Fin.append (Fin.append x z) o), s) ∈ Zobj.carrier.carrier ↔
        (Fin.append (pt2 a x) z, s ∘ Fin.castAdd O.labels) ∈ W.2.carrier.carrier ∧ o 0 ∈ ooSet := by
    intro a x z o s
    have he1 : Fin.append a (Fin.append (Fin.append x z) o) ∘ finCongr (Nat.add_assoc 1 (1 + W.1) 1) =
        Fin.append (Fin.append a (Fin.append x z)) o := (Fin.append_assoc a (Fin.append x z) o).symm
    have he2 : Fin.append a (Fin.append x z) ∘ finCongr (Nat.add_assoc 1 1 W.1) =
        Fin.append (pt2 a x) z := (Fin.append_assoc a x z).symm
    change (Fin.append a (Fin.append (Fin.append x z) o) ∘ finCongr (Nat.add_assoc 1 (1 + W.1) 1), s) ∈
        (mixedProductDomain W'.carrier O.carrier).carrier ↔ _
    rw [he1, mem_mixedProductDomain]
    have hL : (Fin.append (Fin.append a (Fin.append x z)) o ∘ Fin.castAdd 1, s ∘ Fin.castAdd O.labels) ∈
        W'.carrier.carrier ↔ (Fin.append (pt2 a x) z, s ∘ Fin.castAdd O.labels) ∈ W.2.carrier.carrier := by
      have hcomp : Fin.append (Fin.append a (Fin.append x z)) o ∘ Fin.castAdd 1 =
          Fin.append a (Fin.append x z) := by
        funext i; exact Fin.append_left _ _ i
      change ((Fin.append (Fin.append a (Fin.append x z)) o ∘ Fin.castAdd 1) ∘
          finCongr (Nat.add_assoc 1 1 W.1), s ∘ Fin.castAdd O.labels) ∈ W.2.carrier.carrier ↔ _
      rw [hcomp, he2]
    have hR : (Fin.append (Fin.append a (Fin.append x z)) o ∘ Fin.natAdd (1 + (1 + W.1)),
          s ∘ Fin.natAdd W.2.labels) ∈ O.carrier.carrier ↔ o 0 ∈ ooSet := by
      have hcomp : Fin.append (Fin.append a (Fin.append x z)) o ∘ Fin.natAdd (1 + (1 + W.1)) = o := by
        funext i; exact Fin.append_right _ _ i
      rw [hcomp]
      constructor
      · intro hm; exact (memObj_intObj (S := L.setK) o).mp ⟨_, hm⟩
      · intro ho
        obtain ⟨t, ht⟩ := (memObj_intObj (S := L.setK) o).mpr ho
        have ht_eq : s ∘ Fin.natAdd W.2.labels = t :=
          funext fun i => (IsEmpty.false (α := Fin 0) i).elim
        rwa [ht_eq]
    exact and_congr hL hR
  have hform_eq : ∀ (a x : Fin 1 → VF M) (z : Fin W.1 → VF M) (o : Fin 1 → VF M)
      (s : Fin (W.2.labels + O.labels) → RVInfinity M)
      (hZ' : (Fin.append a (Fin.append (Fin.append x z) o), s) ∈ Zobj.carrier.carrier)
      (hW' : (Fin.append (pt2 a x) z, s ∘ Fin.castAdd O.labels) ∈ W.2.carrier.carrier),
      gammaMapValue Zobj.form ⟨(Fin.append a (Fin.append (Fin.append x z) o), s), hZ'⟩ =
        gammaMapValue W.2.form ⟨(Fin.append (pt2 a x) z, s ∘ Fin.castAdd O.labels), hW'⟩ := by
    intro a x z o s hZ' hW'
    have hprod := productForm_value L.hc W' O
      (Fin.append a (Fin.append (Fin.append x z) o) ∘ finCongr (Nat.add_assoc 1 (1 + W.1) 1)) s hZ'
    refine hprod.trans ?_
    have h1 : ∀ x, gammaMapValue O.form x = 1 := fun _ => rfl
    rw [h1, mul_one]
    change gammaMapValue W.2.form
        ⟨(((Fin.append a (Fin.append (Fin.append x z) o) ∘ finCongr (Nat.add_assoc 1 (1 + W.1) 1)) ∘
            Fin.castAdd 1) ∘ finCongr (Nat.add_assoc 1 1 W.1), s ∘ Fin.castAdd O.labels), _⟩ = _
    refine gmv_congr W.2 _ hW' (Prod.ext (funext fun i => ?_) rfl)
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
      · simp only [Function.comp_apply, finCongr_apply, pt2, Fin.append_left]
        have hidx : Fin.cast (Nat.add_assoc 1 (1 + W.1) 1)
              (Fin.castAdd 1 (Fin.cast (Nat.add_assoc 1 1 W.1) (Fin.castAdd W.1 (Fin.castAdd 1 j₁)))) =
            Fin.castAdd (1 + W.1 + 1) j₁ := Fin.ext (by simp)
        rw [hidx, Fin.append_left]
      · simp only [Function.comp_apply, finCongr_apply, pt2, Fin.append_left, Fin.append_right]
        have hidx : Fin.cast (Nat.add_assoc 1 (1 + W.1) 1)
              (Fin.castAdd 1 (Fin.cast (Nat.add_assoc 1 1 W.1) (Fin.castAdd W.1 (Fin.natAdd 1 j₂)))) =
            Fin.natAdd 1 (Fin.castAdd 1 (Fin.castAdd W.1 j₂)) := Fin.ext (by simp)
        rw [hidx, Fin.append_right, Fin.append_left, Fin.append_left]
    · simp only [Function.comp_apply, finCongr_apply, Fin.append_right]
      have hidx : Fin.cast (Nat.add_assoc 1 (1 + W.1) 1)
            (Fin.castAdd 1 (Fin.cast (Nat.add_assoc 1 1 W.1) (Fin.natAdd (1 + 1) j))) =
          Fin.natAdd 1 (Fin.castAdd 1 (Fin.natAdd 1 j)) := Fin.ext (by simp; omega)
      rw [hidx, Fin.append_right, Fin.append_left, Fin.append_right]
  refine ⟨by omega, fun p hp => ?_, fun u v s hv1 hv2 => ?_⟩
  · let a : Fin 1 → VF M := fun i => p.1 (Fin.castAdd ((1 + W.1) + 1) i)
    let rest : Fin ((1 + W.1) + 1) → VF M := fun i => p.1 (Fin.natAdd 1 i)
    let xz : Fin (1 + W.1) → VF M := fun i => rest (Fin.castAdd 1 i)
    let o : Fin 1 → VF M := fun i => rest (Fin.natAdd (1 + W.1) i)
    let x : Fin 1 → VF M := fun i => xz (Fin.castAdd W.1 i)
    let z : Fin W.1 → VF M := fun i => xz (Fin.natAdd 1 i)
    have hp_eq : p.1 = Fin.append a (Fin.append (Fin.append x z) o) := by
      have h1' : xz = Fin.append x z := (Fin.append_castAdd_natAdd (f := xz)).symm
      have h2' : rest = Fin.append xz o := (Fin.append_castAdd_natAdd (f := rest)).symm
      rw [← h1', ← h2']
      exact (Fin.append_castAdd_natAdd (f := p.1)).symm
    have hp' : (Fin.append a (Fin.append (Fin.append x z) o), p.2) ∈ Zobj.carrier.carrier := by
      rwa [← hp_eq]
    obtain ⟨hWm, ho⟩ := (hmem_iff a x z o p.2).mp hp'
    refine ⟨fun i => ?_, fun i => ?_⟩
    · rw [Subsingleton.elim i 0]
      exact (hWcut.2.1 _ hWm).1 (Fin.castAdd 1 0)
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
        · rw [Subsingleton.elim j₁ 0]
          exact ((L.vt_zpow_le_iff _ _).mpr ((min_le_left _ _).trans (min_le_left _ _))).trans
            ((hWcut.2.1 _ hWm).1 (Fin.natAdd 1 0))
        · have hz : (Fin.append (pt2 a x) z, p.2 ∘ Fin.castAdd O.labels).1 (Fin.natAdd (1 + 1) j₂) =
              p.1 (Fin.natAdd 1 (Fin.castAdd 1 (Fin.natAdd 1 j₂))) := Fin.append_right _ _ j₂
          rw [← hz]
          exact ((L.vt_zpow_le_iff _ _).mpr ((min_le_left _ _).trans (min_le_right _ _))).trans
            ((hWcut.2.1 _ hWm).2 j₂)
      · rw [Subsingleton.elim j 0]
        exact ((L.vt_zpow_le_iff _ _).mpr (min_le_right _ _)).trans
          ((L.mem_ooSet_iff_vt_zpow (o 0)).mp ho)
  · let a : Fin 1 → VF M := fun i => u (Fin.castAdd ((1 + W.1) + 1) i)
    let urest : Fin ((1 + W.1) + 1) → VF M := fun i => u (Fin.natAdd 1 i)
    let uxz : Fin (1 + W.1) → VF M := fun i => urest (Fin.castAdd 1 i)
    let o : Fin 1 → VF M := fun i => urest (Fin.natAdd (1 + W.1) i)
    let x : Fin 1 → VF M := fun i => uxz (Fin.castAdd W.1 i)
    let z : Fin W.1 → VF M := fun i => uxz (Fin.natAdd 1 i)
    let da : Fin 1 → VF M := fun i => v (Fin.castAdd ((1 + W.1) + 1) i)
    let vrest : Fin ((1 + W.1) + 1) → VF M := fun i => v (Fin.natAdd 1 i)
    let vxz : Fin (1 + W.1) → VF M := fun i => vrest (Fin.castAdd 1 i)
    let do_ : Fin 1 → VF M := fun i => vrest (Fin.natAdd (1 + W.1) i)
    let dx : Fin 1 → VF M := fun i => vxz (Fin.castAdd W.1 i)
    let dz : Fin W.1 → VF M := fun i => vxz (Fin.natAdd 1 i)
    have hu_eq : u = Fin.append a (Fin.append (Fin.append x z) o) := by
      have h1' : uxz = Fin.append x z := (Fin.append_castAdd_natAdd (f := uxz)).symm
      have h2' : urest = Fin.append uxz o := (Fin.append_castAdd_natAdd (f := urest)).symm
      rw [← h1', ← h2']
      exact (Fin.append_castAdd_natAdd (f := u)).symm
    have huv_eq : u + v = Fin.append (a + da) (Fin.append (Fin.append (x + dx) (z + dz)) (o + do_)) := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp [a, da, Fin.append_left]
      · refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
        · refine Fin.addCases (fun j₁₁ => ?_) (fun j₁₂ => ?_) j₁
          · simp [x, dx, uxz, vxz, urest, vrest, Fin.append_right, Fin.append_left]
          · simp [z, dz, uxz, vxz, urest, vrest, Fin.append_right, Fin.append_left]
        · simp [o, do_, urest, vrest, Fin.append_right]
    have hdo_oo : do_ 0 ∈ ooSet :=
      (L.mem_ooSet_iff_vt_zpow _).mpr
        (((L.vt_zpow_le_iff 0 (max 1 N)).mpr (by omega)).trans (hv2 (Fin.natAdd (1 + W.1) 0)))
    have hoo_iff : o 0 ∈ ooSet ↔ (o + do_) 0 ∈ ooSet := by
      rw [L.mem_ooSet_iff_vt_zpow, L.mem_ooSet_iff_vt_zpow]
      have hdo0 : (L.vt ^ (0 : ℤ)).val ≤ vfValue (do_ 0) := (L.mem_ooSet_iff_vt_zpow _).mp hdo_oo
      exact ⟨fun h => L.vt_zpow_le_vfValue_add h hdo0, fun h => by
        have hsub := L.vt_zpow_le_vfValue_sub h hdo0
        simpa only [Pi.add_apply, add_sub_cancel_right] using hsub⟩
    have hWstep := hWcut.2.2
      (Fin.append (pt2 a x) z) (Fin.append (pt2 da dx) dz) (s ∘ Fin.castAdd O.labels)
      (fun i => by
        refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
        · rw [Subsingleton.elim i₁ 0]
          change (L.vt ^ ((B.append B).hi (Fin.castAdd 1 0))).val ≤
            vfValue (Fin.append (pt2 da dx) dz (Fin.castAdd W.1 (Fin.castAdd 1 0)))
          rw [Fin.append_left, pt2_left,
            show (B.append B).hi (Fin.castAdd 1 0) = B.hi 0 from Fin.append_left B.hi B.hi 0]
          exact hv1 0
        · rw [Subsingleton.elim i₂ 0]
          change (L.vt ^ ((B.append B).hi (Fin.natAdd 1 0))).val ≤
            vfValue (Fin.append (pt2 da dx) dz (Fin.castAdd W.1 (Fin.natAdd 1 0)))
          have hhi_r : (B.append B).hi (Fin.natAdd 1 0) = 1 := by
            simp only [Box.append, Fin.append_right, B, Box.const]
          rw [Fin.append_left, pt2_right, hhi_r]
          exact ((L.vt_zpow_le_iff 1 (max 1 N)).mpr (le_max_left 1 N)).trans
            (hv2 (Fin.castAdd 1 (Fin.castAdd W.1 0))))
      (fun i => by
        simpa only [Fin.append_right] using
          ((L.vt_zpow_le_iff N (max 1 N)).mpr (le_max_right 1 N)).trans
            (hv2 (Fin.castAdd 1 (Fin.natAdd 1 i))))
    have hWadd : Fin.append (pt2 a x) z + Fin.append (pt2 da dx) dz =
        Fin.append (pt2 (a + da) (x + dx)) (z + dz) := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
        · simp only [Pi.add_apply, pt2, Fin.append_left]
        · simp only [Pi.add_apply, pt2, Fin.append_left, Fin.append_right]
      · simp only [Pi.add_apply, Fin.append_right]
    rw [hWadd] at hWstep
    have hiff : (u, s) ∈ Zobj.carrier.carrier ↔ (u + v, s) ∈ Zobj.carrier.carrier := by
      rw [huv_eq, hu_eq, hmem_iff, hmem_iff]
      exact and_congr hWstep.1 hoo_iff
    refine ⟨hiff, fun hu huv => ?_⟩
    have hu' : (Fin.append a (Fin.append (Fin.append x z) o), s) ∈ Zobj.carrier.carrier := by
      rwa [← hu_eq]
    have huv' : (Fin.append (a + da) (Fin.append (Fin.append (x + dx) (z + dz)) (o + do_)), s) ∈
        Zobj.carrier.carrier := by rwa [← huv_eq]
    have hw1 := ((hmem_iff a x z o s).mp hu').1
    have hw2 := ((hmem_iff (a + da) (x + dx) (z + dz) (o + do_) s).mp huv').1
    calc gammaMapValue Zobj.form ⟨(u, s), hu⟩
        = gammaMapValue Zobj.form ⟨_, hu'⟩ := gmv_congr Zobj hu hu' (Prod.ext hu_eq rfl)
      _ = gammaMapValue W.2.form ⟨_, hw1⟩ := hform_eq a x z o s hu' hw1
      _ = gammaMapValue W.2.form ⟨_, hw2⟩ := hWstep.2 hw1 hw2
      _ = gammaMapValue Zobj.form ⟨_, huv'⟩ :=
          (hform_eq (a + da) (x + dx) (z + dz) (o + do_) s huv' hw2).symm
      _ = gammaMapValue Zobj.form ⟨(u + v, s), huv⟩ :=
          gmv_congr Zobj huv' huv (Prod.ext huv_eq.symm rfl)

/-! ### Identity 1: `isoBBInv^* I_{R_H} = sub^* I_{R₂} · snd^* I_{R₁}` -/

/-- **Identity 1** in the proof of multiplicativity: pulling back `I_{R_H}` to `𝔸^{dim B + dim B}`
gives the product of `sub^* I_{R₂}` and `snd^* I_{R₁}`. -/
theorem relClass_shear_prodRep (R₁ R₂ : Bounded.Rep (M := M) (L.S.base : Set M) 1)
    (h : ℕ) (l' N : ℤ)
    (hR₁ : L.WorksB R₁ (Box.const 1 (-(h : ℤ)) 1 (by omega)) l' N)
    (hR₂ : L.WorksB R₂ (Box.const 1 (-(h : ℤ)) 1 (by omega)) l' N) :
    let B := Box.const 1 (-(h : ℤ)) 1 (by omega)
    let R_H := Bounded.Rep.push (shearT L.setK) (prodRep L.setK R₂ R₁)
    KR.pull (isoBBInv B) (L.relClass R_H (B.append B) l' N) =
      KR.pull (subAffHom B.dim) (L.relClass R₂ B l' N) *
        KR.pull (sndAffHom B.dim) (L.relClass R₁ B l' N) := by
  intro B R_H
  have hRH : L.WorksB R_H (B.append B) l' N := L.worksB_shear_prodRep R₁ R₂ h l' N hR₁ hR₂
  apply KVar.eq_of_fibre (ConsSet.univ k (B.dim + B.dim))
  intro p
  let p0 : Aff k (B.dim + B.dim) := p.1
  obtain ⟨E⟩ := L.exists_ext_resField (B.dim + B.dim) p0
  rw [map_mul,
    L.fibre_pull_relClass R_H (B.append B) l' N hRH (isoBBInv B)
      (MvPolynomial.rename (appendEquiv B).symm) rfl p E,
    L.fibre_pull_relClass R₂ B l' N hR₂ (subAffHom B.dim) (subAffAlg B.dim) rfl p E,
    L.fibre_pull_relClass R₁ B l' N hR₁ (sndAffHom B.dim)
      (MvPolynomial.rename (Fin.natAdd B.dim)) rfl p E]
  let z₁ : (i : Fin 1) → Fin (B.hi i - B.lo i).toNat → ResField (B.dim + B.dim) p0 :=
    fun i j => residueCoordinate p0 (MvPolynomial.X (Fin.castAdd B.dim (B.idx i j)))
  let z₂ : (i : Fin 1) → Fin (B.hi i - B.lo i).toNat → ResField (B.dim + B.dim) p0 :=
    fun i j => residueCoordinate p0 (MvPolynomial.X (Fin.natAdd B.dim (B.idx i j)))
  let zBB : (i : Fin (1 + 1)) → Fin ((B.append B).hi i - (B.append B).lo i).toNat →
      ResField (B.dim + B.dim) p0 :=
    fun i j => residueCoordinate p0
      (MvPolynomial.rename (appendEquiv B).symm (MvPolynomial.X ((B.append B).idx i j)))
  let zSub : (i : Fin 1) → Fin (B.hi i - B.lo i).toNat → ResField (B.dim + B.dim) p0 :=
    fun i j => residueCoordinate p0 (subAffAlg B.dim (MvPolynomial.X (B.idx i j)))
  let zSnd : (i : Fin 1) → Fin (B.hi i - B.lo i).toNat → ResField (B.dim + B.dim) p0 :=
    fun i j => residueCoordinate p0
      (MvPolynomial.rename (Fin.natAdd B.dim) (MvPolynomial.X (B.idx i j)))
  change E.LF.muKRC (Bounded.baseChangeKRC L.hc (ModelValueGroup M)
        (adjoinPt_jetTuple_subset E (B.append B) zBB)
        (R_H.value L.hc (ModelValueGroup M) (jetTuple E (B.append B) zBB))) =
      E.LF.muKRC (Bounded.baseChangeKRC L.hc (ModelValueGroup M)
        (adjoinPt_jetTuple_subset E B zSub)
        (R₂.value L.hc (ModelValueGroup M) (jetTuple E B zSub))) *
      E.LF.muKRC (Bounded.baseChangeKRC L.hc (ModelValueGroup M)
        (adjoinPt_jetTuple_subset E B zSnd)
        (R₁.value L.hc (ModelValueGroup M) (jetTuple E B zSnd)))
  rw [← map_mul]
  let a_p : Fin 1 → VF M := jetTuple E B z₁
  let x_p : Fin 1 → VF M := jetTuple E B z₂
  have hBB : jetTuple E (B.append B) zBB = pt2 a_p x_p := by
    funext i
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
    · dsimp only [pt2]
      rw [Fin.append_left]
      change E.LF.ι (∑ j : Fin ((B.append B).hi (Fin.castAdd 1 i₁) -
          (B.append B).lo (Fin.castAdd 1 i₁)).toNat,
          HahnSeries.single ((B.append B).lo (Fin.castAdd 1 i₁) + (j : ℤ))
            (zBB (Fin.castAdd 1 i₁) j)) = a_p i₁
      congr 1
      refine Finset.sum_equiv (finCongr (by simp only [Box.append, Fin.append_left]))
        (fun _ => by simp) fun j _ => ?_
      have hlo : (B.append B).lo (Fin.castAdd 1 i₁) = B.lo i₁ := Fin.append_left _ _ i₁
      refine congrArg₂ (fun e c => HahnSeries.single e c) (congrArg (· + (j : ℤ)) hlo) ?_
      dsimp only [zBB, z₁]
      rw [MvPolynomial.rename_X]
      congr 2
      have hidx : (appendEquiv B).symm ((B.append B).idx (Fin.castAdd 1 i₁) j) =
          Fin.castAdd B.dim (B.idx i₁ (finCongr (by simp only [Box.append, Fin.append_left]) j)) := by
        apply (appendEquiv B).injective
        rw [Equiv.apply_symm_apply, appendEquiv_castAdd_idx]
        congr 1
      rw [hidx]
    · dsimp only [pt2]
      rw [Fin.append_right]
      change E.LF.ι (∑ j : Fin ((B.append B).hi (Fin.natAdd 1 i₂) -
          (B.append B).lo (Fin.natAdd 1 i₂)).toNat,
          HahnSeries.single ((B.append B).lo (Fin.natAdd 1 i₂) + (j : ℤ))
            (zBB (Fin.natAdd 1 i₂) j)) = x_p i₂
      congr 1
      refine Finset.sum_equiv (finCongr (by simp only [Box.append, Fin.append_right]))
        (fun _ => by simp) fun j _ => ?_
      have hlo : (B.append B).lo (Fin.natAdd 1 i₂) = B.lo i₂ := Fin.append_right _ _ i₂
      refine congrArg₂ (fun e c => HahnSeries.single e c) (congrArg (· + (j : ℤ)) hlo) ?_
      dsimp only [zBB, z₂]
      rw [MvPolynomial.rename_X]
      congr 2
      have hidx : (appendEquiv B).symm ((B.append B).idx (Fin.natAdd 1 i₂) j) =
          Fin.natAdd B.dim (B.idx i₂ (finCongr (by simp only [Box.append, Fin.append_right]) j)) := by
        apply (appendEquiv B).injective
        rw [Equiv.apply_symm_apply, appendEquiv_natAdd_idx]
        congr 1
      rw [hidx]
  have hSub : jetTuple E B zSub = a_p - x_p := by
    funext i
    change E.LF.ι (∑ j : Fin (B.hi i - B.lo i).toNat,
        HahnSeries.single (B.lo i + (j : ℤ)) (zSub i j)) = a_p i - x_p i
    have hcoeff (j : Fin (B.hi i - B.lo i).toNat) : zSub i j = z₁ i j - z₂ i j := by
      dsimp only [zSub, z₁, z₂, subAffAlg]
      rw [MvPolynomial.aeval_X]
      exact (residueCoordinate p0).map_sub _ _
    have hsum_sub :
        (∑ j : Fin (B.hi i - B.lo i).toNat, HahnSeries.single (B.lo i + (j : ℤ)) (zSub i j)) =
          (∑ j : Fin (B.hi i - B.lo i).toNat, HahnSeries.single (B.lo i + (j : ℤ)) (z₁ i j)) -
            (∑ j : Fin (B.hi i - B.lo i).toNat, HahnSeries.single (B.lo i + (j : ℤ)) (z₂ i j)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hcoeff j]
      ext n
      simp only [HahnSeries.coeff_sub, HahnSeries.coeff_single]
      split_ifs <;> simp
    rw [hsum_sub, map_sub]
    rfl
  have hSnd : jetTuple E B zSnd = x_p := by
    congr 1
    funext i j
    dsimp only [zSnd, z₂]
    rw [MvPolynomial.rename_X]
  congr 1
  have hpush := Bounded.Rep.value_push L.hc (ModelValueGroup M) (shearT L.setK)
    (prodRep L.setK R₂ R₁) (pt2 a_p x_p)
  have hpt_shear : (shearT L.setK).pt (pt2 a_p x_p) = pt2 (a_p - x_p) x_p := unaryPt_pt2 a_p x_p
  have hsub_pt2 : Bounded.adjoinPt (L.setK.C.base : Set M) (pt2 a_p x_p) ⊆ (E.LF.S.base : Set M) := by
    rw [← hBB]; exact adjoinPt_jetTuple_subset E (B.append B) zBB
  have hsub_sh : Bounded.adjoinPt (L.setK.C.base : Set M) (pt2 (a_p - x_p) x_p) ⊆ (E.LF.S.base : Set M) := by
    refine Set.union_subset E.base_le ?_
    rintro _ ⟨i, rfl⟩
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
    · dsimp only [vfValues, pt2]
      rw [Fin.append_left]
      exact (adjoinPt_jetTuple_subset E B zSub) (by rw [hSub]; exact Or.inr ⟨i₁, rfl⟩)
    · dsimp only [vfValues, pt2]
      rw [Fin.append_right]
      exact (adjoinPt_jetTuple_subset E B zSnd) (by rw [hSnd]; exact Or.inr ⟨i₂, rfl⟩)
  have hsub_pair : Bounded.pairBase (L.setK.C.base : Set M) (pt2 a_p x_p)
      ((shearT L.setK).pt (pt2 a_p x_p)) ⊆ (E.LF.S.base : Set M) := by
    rw [hpt_shear]
    exact Set.union_subset hsub_pt2 hsub_sh
  have hpushE := congrArg (Bounded.baseChangeKRC L.hc (ModelValueGroup M) hsub_pair) hpush
  rw [baseChangeKRC_baseChangeKRC, baseChangeKRC_baseChangeKRC] at hpushE
  have hLHS_eq :
      Bounded.baseChangeKRC L.hc (ModelValueGroup M) (adjoinPt_jetTuple_subset E (B.append B) zBB)
          (R_H.value L.hc (ModelValueGroup M) (jetTuple E (B.append B) zBB)) =
        Bounded.baseChangeKRC L.hc (ModelValueGroup M)
          ((Bounded.subset_pairBase_left _ _ _).trans hsub_pair)
          (R_H.value L.hc (ModelValueGroup M) (pt2 a_p x_p)) :=
    L.baseChangeKRC_value_congr R_H hBB _ _
  have hmid :
      Bounded.baseChangeKRC L.hc (ModelValueGroup M)
          ((Bounded.subset_pairBase_right _ _ _).trans hsub_pair)
          ((prodRep L.setK R₂ R₁).value L.hc (ModelValueGroup M) ((shearT L.setK).pt (pt2 a_p x_p))) =
        Bounded.baseChangeKRC L.hc (ModelValueGroup M) hsub_sh
          ((prodRep L.setK R₂ R₁).value L.hc (ModelValueGroup M) (pt2 (a_p - x_p) x_p)) :=
    L.baseChangeKRC_value_congr (prodRep L.setK R₂ R₁) hpt_shear _ _
  rw [hLHS_eq, hpushE, hmid, prodRep_value, map_mul, baseChangeKRC_baseChangeKRC,
    baseChangeKRC_baseChangeKRC]
  exact congrArg₂ (· * ·)
    (L.baseChangeKRC_value_congr R₂ hSub.symm _ _)
    (L.baseChangeKRC_value_congr R₁ hSnd.symm _ _)

/-! ### Identity 2: `I_{R_star} = fst_! (isoBBInv^* I_{R_H})` -/

/-- The slice of a term `W` on `VF^{1 + 1}` at `pointTuple p E`, as a term on `VF^1` over `E_κ(p)`. -/
def sliceHomE {B : Box 1} (p : Aff k B.dim) (E : L.Ext (ResField B.dim p))
    (W : Bounded.HomRep (M := M) (L.S.base : Set M) (1 + 1)) :
    Bounded.HomRep (M := M) (E.LF.S.base : Set M) 1 :=
  ⟨W.1, Bounded.extObj (adjoinPt_pointTuple_subset p E)
    (Bounded.fibreObject (Bounded.permObj (finCongr (Nat.add_assoc 1 1 W.1)) W.2)
      (pointTuple p E))⟩

/-- The slice of a representative `R_H` on `VF^{1 + 1}` at `pointTuple p E`. -/
def sliceRepE {B : Box 1} (p : Aff k B.dim) (E : L.Ext (ResField B.dim p))
    (R_H : Bounded.Rep (M := M) (L.S.base : Set M) (1 + 1)) :
    Bounded.Rep (M := M) (E.LF.S.base : Set M) 1 :=
  ⟨R_H.pos.map (L.sliceHomE p E), R_H.neg.map (L.sliceHomE p E)⟩

/-- `sliceRepE` has integral equal to the base-changed value of `Rep.pint R_H` at `pointTuple p E`. -/
theorem sliceRepE_integral {B : Box 1} (p : Aff k B.dim) (E : L.Ext (ResField B.dim p))
    (R_H : Bounded.Rep (M := M) (L.S.base : Set M) (1 + 1)) :
    (L.sliceRepE p E R_H).integral E.LF.hc (ModelValueGroup M) =
      Bounded.baseChangeKRC L.hc (ModelValueGroup M) (adjoinPt_pointTuple_subset p E)
        ((Bounded.Rep.pint (n := 1) (m := 1) R_H).value L.hc (ModelValueGroup M) (pointTuple p E)) := by
  have hterm (W : Bounded.HomRep (M := M) (L.S.base : Set M) (1 + 1)) :
      Bounded.integral E.LF.hc (ModelValueGroup M) (L.sliceHomE p E W).2 =
        Bounded.baseChangeKRC L.hc (ModelValueGroup M) (adjoinPt_pointTuple_subset p E)
          (Bounded.valueAt L.hc (ModelValueGroup M) (Bounded.HomRep.pint (n := 1) (m := 1) W).2
            (pointTuple p E)) := by
    show Bounded.toKRC L.hc (ModelValueGroup M) _ (Bounded.cls L.hc _) =
      Bounded.toKRC L.hc (ModelValueGroup M) _ (Bounded.baseChange L.hc (ModelValueGroup M) _
        (Bounded.cls L.hc _))
    rw [Bounded.baseChange_cls]
    rfl
  have hlist (xs : List (Bounded.HomRep (M := M) (L.S.base : Set M) (1 + 1))) :
      ((xs.map (L.sliceHomE p E)).map fun X => Bounded.integral E.LF.hc (ModelValueGroup M) X.2).sum =
        Bounded.baseChangeKRC L.hc (ModelValueGroup M) (adjoinPt_pointTuple_subset p E)
          ((xs.map (Bounded.HomRep.pint (n := 1) (m := 1))).map fun X =>
            Bounded.valueAt L.hc (ModelValueGroup M) X.2 (pointTuple p E)).sum := by
    rw [map_list_sum, List.map_map, List.map_map, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun W _ => hterm W)
  show ((R_H.pos.map (L.sliceHomE p E)).map _).sum - ((R_H.neg.map (L.sliceHomE p E)).map _).sum = _
  rw [hlist, hlist, ← map_sub]
  rfl

/-- If `B ⊞ B` with `(l', N)` works for `R_H`, then `B` with `(l', N)` works for `sliceRepE p E R_H`. -/
theorem worksB_sliceRepE {B : Box 1} (p : Aff k B.dim) (E : L.Ext (ResField B.dim p))
    (R_H : Bounded.Rep (M := M) (L.S.base : Set M) (1 + 1)) (l' N : ℤ)
    (hRH : L.WorksB R_H (B.append B) l' N) :
    E.LF.WorksB (L.sliceRepE p E R_H) B l' N := by
  intro Z hZ
  obtain ⟨W, hW, rfl⟩ := mem_map_pair (φ := L.sliceHomE p E) hZ
  have hcut := hRH W hW
  let a := pointTuple p E
  have hmem_iff (x : Fin 1 → VF M) (z : Fin W.1 → VF M) (s : Fin W.2.labels → RVInfinity M) :
      (Fin.append x z, s) ∈ (L.sliceHomE p E W).2.carrier.carrier ↔
        (Fin.append (pt2 a x) z, s) ∈ W.2.carrier.carrier := by
    have he : Fin.append a (Fin.append x z) ∘ finCongr (Nat.add_assoc 1 1 W.1) =
        Fin.append (pt2 a x) z := (Fin.append_assoc a x z).symm
    change (Fin.append a (Fin.append x z) ∘ finCongr (Nat.add_assoc 1 1 W.1), s) ∈
        W.2.carrier.carrier ↔ _
    rw [he]
  refine ⟨hcut.1, fun q hq => ?_, fun u v s hv1 hv2 => ?_⟩
  · let x : Fin 1 → VF M := fun i => q.1 (Fin.castAdd W.1 i)
    let z : Fin W.1 → VF M := fun i => q.1 (Fin.natAdd 1 i)
    have hq_eq : q.1 = Fin.append x z := (Fin.append_castAdd_natAdd (f := q.1)).symm
    have hq' : (Fin.append (pt2 a x) z, q.2) ∈ W.2.carrier.carrier :=
      (hmem_iff x z q.2).mp (by rwa [← hq_eq])
    refine ⟨fun i => ?_, fun i => ?_⟩
    · rw [E.vt_eq, Subsingleton.elim i 0]
      exact (hcut.2.1 _ hq').1 (Fin.natAdd 1 0)
    · rw [E.vt_eq]
      simpa only [Fin.append_right] using (hcut.2.1 _ hq').2 i
  · let x : Fin 1 → VF M := fun i => u (Fin.castAdd W.1 i)
    let z : Fin W.1 → VF M := fun i => u (Fin.natAdd 1 i)
    let dx : Fin 1 → VF M := fun i => v (Fin.castAdd W.1 i)
    let dz : Fin W.1 → VF M := fun i => v (Fin.natAdd 1 i)
    have hu_eq : u = Fin.append x z := (Fin.append_castAdd_natAdd (f := u)).symm
    have huv_eq : u + v = Fin.append (x + dx) (z + dz) := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · change u (Fin.castAdd W.1 j) + v (Fin.castAdd W.1 j) =
          Fin.append (x + dx) (z + dz) (Fin.castAdd W.1 j)
        simp only [Pi.add_apply, x, dx, Fin.append_left]
      · change u (Fin.natAdd 1 j) + v (Fin.natAdd 1 j) =
          Fin.append (x + dx) (z + dz) (Fin.natAdd 1 j)
        simp only [Pi.add_apply, z, dz, Fin.append_right]
    have hstep := hcut.2.2
      (Fin.append (pt2 a x) z) (Fin.append (pt2 (0 : Fin 1 → VF M) dx) dz) s
      (fun i => by
        refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
        · simpa only [Fin.append_left, pt2_left, Pi.zero_apply] using
            L.vt_zpow_le_vfValue_zero ((B.append B).hi (Fin.castAdd 1 i₁))
        · rw [Subsingleton.elim i₂ 0]
          rw [Fin.append_left, pt2_right,
            show (B.append B).hi (Fin.natAdd 1 0) = B.hi 0 from Fin.append_right B.hi B.hi 0]
          change (L.vt ^ B.hi 0).val ≤ vfValue (v (Fin.castAdd (L.sliceHomE p E W).1 0))
          simpa only [E.vt_eq] using hv1 0)
      (fun i => by simpa only [Fin.append_right, E.vt_eq] using hv2 i)
    have hadd : Fin.append (pt2 a x) z + Fin.append (pt2 (0 : Fin 1 → VF M) dx) dz =
        Fin.append (pt2 a (x + dx)) (z + dz) := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
        · simp only [Pi.add_apply, pt2, Fin.append_left, Pi.zero_apply, add_zero]
        · simp only [Pi.add_apply, pt2, Fin.append_left, Fin.append_right]
      · simp only [Pi.add_apply, Fin.append_right]
    rw [hadd] at hstep
    have hiff : (u, s) ∈ (L.sliceHomE p E W).2.carrier.carrier ↔
        (u + v, s) ∈ (L.sliceHomE p E W).2.carrier.carrier := by
      rw [huv_eq, hu_eq, hmem_iff, hmem_iff]
      exact hstep.1
    refine ⟨hiff, fun hu huv => ?_⟩
    have hu' : (Fin.append (pt2 a x) z, s) ∈ W.2.carrier.carrier :=
      (hmem_iff x z s).mp (by rwa [← hu_eq])
    have huv' : (Fin.append (pt2 a (x + dx)) (z + dz), s) ∈ W.2.carrier.carrier :=
      (hmem_iff (x + dx) (z + dz) s).mp (by rwa [← huv_eq])
    have h1 : gammaMapValue (L.sliceHomE p E W).2.form ⟨(u, s), hu⟩ =
        gammaMapValue W.2.form ⟨(Fin.append (pt2 a x) z, s), hu'⟩ :=
      gmv_congr W.2 _ hu' (Prod.ext (by
        change Fin.append a u ∘ finCongr (Nat.add_assoc 1 1 W.1) = Fin.append (pt2 a x) z
        rw [hu_eq]; exact (Fin.append_assoc a x z).symm) rfl)
    have h2 : gammaMapValue (L.sliceHomE p E W).2.form ⟨(u + v, s), huv⟩ =
        gammaMapValue W.2.form ⟨(Fin.append (pt2 a (x + dx)) (z + dz), s), huv'⟩ :=
      gmv_congr W.2 _ huv' (Prod.ext (by
        change Fin.append a (u + v) ∘ finCongr (Nat.add_assoc 1 1 W.1) =
          Fin.append (pt2 a (x + dx)) (z + dz)
        rw [huv_eq]; exact (Fin.append_assoc a (x + dx) (z + dz)).symm) rfl)
    exact h1.trans ((hstep.2 hu' huv').trans h2.symm)

/-- Coordinate bijection grouping `BB.dim + n*(N-l') + r` as `B.dim + (B.dim + n*(N-l') + r)`
with the first `B`-block placed in front. -/
private def splitFirstEquiv (B : Box 1) (m : ℕ) :
    Fin ((B.append B).dim + m) ≃ Fin (B.dim + (B.dim + m)) :=
  finSumFinEquiv.symm.trans
    ((Equiv.sumCongr ((appendEquiv B).symm.trans finSumFinEquiv.symm) (Equiv.refl (Fin m))).trans
      ((Equiv.sumAssoc (Fin B.dim) (Fin B.dim) (Fin m)).trans
        ((Equiv.sumCongr (Equiv.refl (Fin B.dim)) finSumFinEquiv).trans finSumFinEquiv)))

/-- The fibre of the pushed-forward coefficient locus `(coeffProjB W (B ⊞ B)).comp (isoBB ≫ fst)`
at `p` equals the push-forward to `Spec κ(p)` of the coefficient locus of `sliceHomE p E W`. -/
private theorem fibre_push_fst_coeffProjB {n : ℕ}
    (W : VFObject (L.S.base : Set M) ((1 + 1) + n)) (B : Box 1) (l' N : ℤ)
    (γ : Fin W.labels → WithTop ℤ) (r : ℚ) (p : (coeffSpace (k := k) B).carrier)
    (E : L.Ext (ResField B.dim p.1)) :
    let π := (isoBB (k := k) B).comp (fstAffHom B.dim)
    K0.fibre p (K0.push π (K0.consClass (e := false) (L.coeffProjB W (B.append B) l' N γ r))) =
      K0.pi (coeffSpace B) (K0.consClass (e := false)
        (E.LF.coeffProjB (L.sliceHomE p.1 E ⟨n, W⟩).2 B l' N γ r)) := by
  intro π
  let p0 : Aff k B.dim := p.1
  let F := ResField B.dim p0
  let BB := B.append B
  let tail := n * (N - l').toNat + W.labels
  let d := B.dim + n * (N - l').toNat + W.labels
  let e1 : Fin (BB.dim + n * (N - l').toNat + W.labels) ≃ Fin (BB.dim + tail) :=
    finCongr (Nat.add_assoc BB.dim (n * (N - l').toNat) W.labels)
  let e2 : Fin (BB.dim + tail) ≃ Fin (B.dim + (B.dim + tail)) := splitFirstEquiv B tail
  let e3 : Fin (B.dim + (B.dim + tail)) ≃ Fin (B.dim + d) :=
    finCongr (by dsimp only [d, tail]; omega)
  let eW : Fin (BB.dim + n * (N - l').toNat + W.labels) ≃ Fin (B.dim + d) :=
    e1.trans (e2.trans e3)
  let g : Aff k (BB.dim + n * (N - l').toNat + W.labels) ⟶ Aff k (B.dim + d) :=
    renameMap (k := k) eW.symm
  have hg_closed : IsClosedImmersion g :=
    IsClosedImmersion.spec_of_surjective _ (MvPolynomial.rename_surjective _ eW.symm.surjective)
  let Z : Set (Aff k (B.dim + d)) := g '' L.coeffSetB W BB l' N γ r
  have hZ : IsConstructible Z := by
    have hNoeth : TopologicalSpace.NoetherianSpace (Aff k (B.dim + d)) :=
      aff_noetherianSpace k (B.dim + d)
    exact IsConstructible.image_of_isClosedEmbedding hg_closed.isClosedEmbedding
      (fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _)
      (L.coeffSetB_spec W BB l' N γ r).1
  let ρZ : ConsSet.Hom ⟨B.dim + d, Z, hZ⟩ (coeffSpace (k := k) B) :=
    ⟨affProj B.dim d, affProj_over B.dim d, fun _ _ => Set.mem_univ _⟩
  have hpush_eq : K0.push π (K0.consClass (e := false) (L.coeffProjB W BB l' N γ r)) =
      K0.consClass ρZ := by
    rw [K0.consClass, ← K0.push_comp, ← K0.consClass]
    apply K0.consClass_closedImmersion_image _ _ g _ rfl
    change renameMap (k := k) eW.symm ≫ affProj B.dim d =
      (L.coeffProjB W BB l' N γ r).hom ≫ (isoBB B).hom ≫ (fstAffHom B.dim).hom
    have halg : (MvPolynomial.rename (R := k) eW.symm).comp (MvPolynomial.rename (Fin.castAdd d)) =
        (MvPolynomial.rename (R := k) fun i =>
            Fin.castAdd W.labels (Fin.castAdd (n * (N - l').toNat) i)).comp
          ((MvPolynomial.rename (R := k) (appendEquiv B)).comp
            (MvPolynomial.rename (R := k) (Fin.castAdd B.dim))) := by
      apply MvPolynomial.algHom_ext
      intro i
      dsimp only [BB]
      simp only [AlgHom.comp_apply, MvPolynomial.rename_X]
      congr 1
      apply eW.injective
      rw [Equiv.apply_symm_apply]
      apply Fin.ext
      simp only [eW, Equiv.trans_apply, e3, e2, e1, splitFirstEquiv, finCongr_apply,
        Fin.val_cast, Fin.val_castAdd]
      have hcast1 : (Fin.cast (Nat.add_assoc BB.dim (n * (N - l').toNat) W.labels)
            (Fin.castAdd W.labels (Fin.castAdd (n * (N - l').toNat)
              (appendEquiv B (Fin.castAdd B.dim i)))) : Fin (BB.dim + tail)) =
          Fin.castAdd tail (appendEquiv B (Fin.castAdd B.dim i)) := Fin.ext rfl
      rw [hcast1, finSumFinEquiv_symm_apply_castAdd]
      simp [finSumFinEquiv_symm_apply_castAdd]
    dsimp only [renameMap, affProj, coeffProjB, isoBB, fstAffHom]
    rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun f : MvPolynomial (Fin B.dim) k →ₐ[k]
        MvPolynomial (Fin (BB.dim + n * (N - l').toNat + W.labels)) k =>
      Spec.map (CommRingCat.ofHom f.toRingHom)) halg
  rw [hpush_eq, K0.pi_consClass]
  let F' := AlgebraicClosure F
  have : CharZero F' := Algebra.charZero_of_charZero F F'
  let E0 : L.Ext F := E
  obtain ⟨E'⟩ := E0.LF.exists_ext_algebraicClosure
  let Ec : L.Ext F' := E0.trans E'
  let Wa := (L.sliceHomE p0 E0 ⟨n, W⟩).2
  have hpt : ∀ y : Fin d → F',
      tuplePoint (k := F) y ∈ E0.LF.coeffSetB Wa B l' N γ r ↔
        tuplePoint (k := k)
          (Fin.append (fun i => algebraMap F F' (residueCoordinate p0 (MvPolynomial.X i))) y) ∈ Z := by
    intro y
    let z₂ : (i : Fin 1) → Fin (B.hi i - B.lo i).toNat → F' :=
      fun i j => y (Fin.castAdd W.labels (Fin.castAdd (n * (N - l').toNat) (B.idx i j)))
    let z' : Fin n → Fin (N - l').toNat → F' :=
      fun i j => y (Fin.castAdd W.labels (Fin.natAdd B.dim (finProdFinEquiv (i, j))))
    let ξ : Fin W.labels → F' := fun i => y (Fin.natAdd (B.dim + n * (N - l').toNat) i)
    have hy : jetCoordsB B l' N z₂ z' ξ = y := jetCoordsB_surj_aux B l' N y
    let zp : (i : Fin 1) → Fin (B.hi i - B.lo i).toNat → F :=
      fun i j => residueCoordinate p0 (MvPolynomial.X (B.idx i j))
    let zp' : (i : Fin 1) → Fin (B.hi i - B.lo i).toNat → F' :=
      fun i j => algebraMap F F' (zp i j)
    let zBB : (i : Fin (1 + 1)) → Fin (BB.hi i - BB.lo i).toNat → F' :=
      Fin.addCases
        (fun i₁ j => zp' i₁ (Fin.cast (by simp only [BB, Box.append, Fin.append_left]) j))
        (fun i₂ j => z₂ i₂ (Fin.cast (by simp only [BB, Box.append, Fin.append_right]) j))
    have hcomp_g : g ≫ renameMap (k := k) eW = 𝟙 _ := by
      dsimp only [g]
      rw [renameMap, renameMap, ← Spec.map_comp, ← Spec.map_id]
      congr 1
      apply CommRingCat.hom_ext
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro i; simp
    have hvec :
        (Fin.append (fun i => algebraMap F F' (residueCoordinate p0 (MvPolynomial.X i))) y) ∘ eW =
          jetCoordsB BB l' N zBB z' ξ := by
      funext u
      refine Fin.addCases (fun u₁ => ?_) (fun u₂ => ?_) u
      · refine Fin.addCases (fun a => ?_) (fun b => ?_) u₁
        · have ha_eq : appendEquiv B ((appendEquiv B).symm a) = a :=
            Equiv.apply_symm_apply (appendEquiv B) a
          generalize (appendEquiv B).symm a = ab at ha_eq
          revert ha_eq
          refine Fin.addCases (fun a₁ => ?_) (fun a₂ => ?_) ab
          · intro ha_eq
            have heW : eW (Fin.castAdd W.labels (Fin.castAdd (n * (N - l').toNat) a)) =
                Fin.castAdd d a₁ := by
              apply Fin.ext
              simp only [eW, Equiv.trans_apply, e3, e2, e1, splitFirstEquiv, finCongr_apply,
                Fin.val_cast, Fin.val_castAdd]
              have hcast1 : (Fin.cast (Nat.add_assoc BB.dim (n * (N - l').toNat) W.labels)
                    (Fin.castAdd W.labels (Fin.castAdd (n * (N - l').toNat) a)) : Fin (BB.dim + tail)) =
                  Fin.castAdd tail a := Fin.ext rfl
              rw [hcast1, ← ha_eq, finSumFinEquiv_symm_apply_castAdd]
              simp [finSumFinEquiv_symm_apply_castAdd]
            rw [Function.comp_apply, heW, Fin.append_left]
            let p₁ : Σ i : Fin 1, Fin (B.hi i - B.lo i).toNat := finSigmaFinEquiv.symm a₁
            have ha₁ : a₁ = B.idx p₁.1 p₁.2 := (Equiv.apply_symm_apply finSigmaFinEquiv a₁).symm
            rw [← ha_eq, ha₁, appendEquiv_castAdd_idx, jetCoordsB_idx]
            dsimp only [zBB]
            rw [Fin.addCases_left]
            dsimp only [zp', zp]
            congr 3
          · intro ha_eq
            have heW : eW (Fin.castAdd W.labels (Fin.castAdd (n * (N - l').toNat) a)) =
                Fin.natAdd B.dim (Fin.castAdd W.labels (Fin.castAdd (n * (N - l').toNat) a₂)) := by
              apply Fin.ext
              simp only [eW, Equiv.trans_apply, e3, e2, e1, splitFirstEquiv, finCongr_apply,
                Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
              have hcast1 : (Fin.cast (Nat.add_assoc BB.dim (n * (N - l').toNat) W.labels)
                    (Fin.castAdd W.labels (Fin.castAdd (n * (N - l').toNat) a)) : Fin (BB.dim + tail)) =
                  Fin.castAdd tail a := Fin.ext rfl
              rw [hcast1, ← ha_eq, finSumFinEquiv_symm_apply_castAdd]
              simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.trans_apply,
                Equiv.symm_apply_apply, finSumFinEquiv_symm_apply_natAdd,
                Equiv.sumAssoc_apply_inl_inr, Sum.map_inr,
                finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
                Fin.val_natAdd, Fin.val_castAdd]
            rw [Function.comp_apply, heW, Fin.append_right]
            let p₂ : Σ i : Fin 1, Fin (B.hi i - B.lo i).toNat := finSigmaFinEquiv.symm a₂
            have ha₂ : a₂ = B.idx p₂.1 p₂.2 := (Equiv.apply_symm_apply finSigmaFinEquiv a₂).symm
            rw [← ha_eq, ha₂, appendEquiv_natAdd_idx, jetCoordsB_idx]
            dsimp only [zBB]
            rw [Fin.addCases_right]
            dsimp only [z₂]
            congr 3
        · have heW : eW (Fin.castAdd W.labels (Fin.natAdd BB.dim b)) =
              Fin.natAdd B.dim (Fin.castAdd W.labels (Fin.natAdd B.dim b)) := by
            apply Fin.ext
            simp only [eW, Equiv.trans_apply, e3, e2, e1, splitFirstEquiv, finCongr_apply,
              Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
            have h1 : (Fin.cast (Nat.add_assoc BB.dim (n * (N - l').toNat) W.labels)
                  (Fin.castAdd W.labels (Fin.natAdd BB.dim b)) : Fin (BB.dim + tail)) =
                Fin.natAdd BB.dim (Fin.castAdd W.labels b) := Fin.ext (by simp)
            rw [h1, finSumFinEquiv_symm_apply_natAdd]
            simp [Fin.val_natAdd]
          rw [Function.comp_apply, heW, Fin.append_right]
          simp only [jetCoordsB, Fin.append_left, Fin.append_right, z', Prod.mk.eta,
            Equiv.apply_symm_apply]
      · have heW : eW (Fin.natAdd (BB.dim + n * (N - l').toNat) u₂) =
            Fin.natAdd B.dim (Fin.natAdd (B.dim + n * (N - l').toNat) u₂) := by
          apply Fin.ext
          simp only [eW, Equiv.trans_apply, e3, e2, e1, splitFirstEquiv, finCongr_apply,
            Fin.val_cast, Fin.val_natAdd]
          have h1 : (Fin.cast (Nat.add_assoc BB.dim (n * (N - l').toNat) W.labels)
                (Fin.natAdd (BB.dim + n * (N - l').toNat) u₂) : Fin (BB.dim + tail)) =
              Fin.natAdd BB.dim (Fin.natAdd (n * (N - l').toNat) u₂) := Fin.ext (by simp; omega)
          rw [h1, finSumFinEquiv_symm_apply_natAdd]
          simp [Fin.val_natAdd]
          omega
        rw [Function.comp_apply, heW, Fin.append_right]
        simp only [jetCoordsB, Fin.append_right, ξ]
    have hZ_iff :
        tuplePoint (k := k)
            (Fin.append (fun i => algebraMap F F' (residueCoordinate p0 (MvPolynomial.X i))) y) ∈ Z ↔
          tuplePoint (k := k) (jetCoordsB BB l' N zBB z' ξ) ∈ L.coeffSetB W BB l' N γ r := by
      constructor
      · rintro ⟨x, hx, hgx⟩
        have hx' : x = renameMap (k := k) eW (tuplePoint (k := k)
            (Fin.append (fun i => algebraMap F F' (residueCoordinate p0 (MvPolynomial.X i))) y)) := by
          rw [← hgx, ← Scheme.Hom.comp_apply, hcomp_g]; rfl
        rw [renameMap_tuplePoint, hvec] at hx'
        exact hx' ▸ hx
      · intro hmem
        refine ⟨tuplePoint (k := k) (jetCoordsB BB l' N zBB z' ξ), hmem, ?_⟩
        dsimp only [g]
        rw [renameMap_tuplePoint]
        congr 1
        rw [← hvec]
        funext u
        simp only [Function.comp_apply, Equiv.apply_symm_apply]
    rw [hZ_iff, ← hy, (E0.LF.coeffSetB_spec Wa B l' N γ r).2 F' E' z₂ z' ξ,
      (L.coeffSetB_spec W BB l' N γ r).2 F' Ec zBB z' ξ]
    have hjt1 : jetTuple Ec BB zBB = pt2 (pointTuple p0 E0) (jetTuple E' B z₂) := by
      funext i
      refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
      · dsimp only [pt2]
        rw [Fin.append_left]
        change E'.LF.ι (∑ j : Fin (BB.hi (Fin.castAdd 1 i₁) - BB.lo (Fin.castAdd 1 i₁)).toNat,
            HahnSeries.single (BB.lo (Fin.castAdd 1 i₁) + (j : ℤ))
              (zBB (Fin.castAdd 1 i₁) j)) = E0.LF.ι _
        rw [← E'.comp, sum_single_map]
        congr 1
        refine Finset.sum_equiv (finCongr (by simp only [BB, Box.append, Fin.append_left]))
          (fun _ => by simp) fun j _ => ?_
        have hlo : BB.lo (Fin.castAdd 1 i₁) = B.lo i₁ := Fin.append_left _ _ i₁
        refine congrArg₂ (fun e c => HahnSeries.single e c) (congrArg (· + (j : ℤ)) hlo) ?_
        simp only [zBB, Fin.addCases_left, zp', zp]
        congr 1
        exact residueCoordinate_eq_Γevaluation p0 (MvPolynomial.X (B.idx i₁ _))
      · dsimp only [pt2]
        rw [Fin.append_right]
        change E'.LF.ι (∑ j : Fin (BB.hi (Fin.natAdd 1 i₂) - BB.lo (Fin.natAdd 1 i₂)).toNat,
            HahnSeries.single (BB.lo (Fin.natAdd 1 i₂) + (j : ℤ))
              (zBB (Fin.natAdd 1 i₂) j)) = jetTuple E' B z₂ i₂
        congr 1
        refine Finset.sum_equiv (finCongr (by simp only [BB, Box.append, Fin.append_right]))
          (fun _ => by simp) fun j _ => ?_
        have hlo : BB.lo (Fin.natAdd 1 i₂) = B.lo i₂ := Fin.append_right _ _ i₂
        refine congrArg₂ (fun e c => HahnSeries.single e c) (congrArg (· + (j : ℤ)) hlo) ?_
        simp only [zBB, Fin.addCases_right]
        rfl
    have hjp : jetPointB Ec BB l' N γ zBB z' ξ =
        (Fin.append (pointTuple p0 E0) (jetPointB E' B l' N γ z₂ z' ξ).1 ∘
            finCongr (Nat.add_assoc 1 1 n),
          (jetPointB E' B l' N γ z₂ z' ξ).2) := by
      refine Prod.ext ?_ rfl
      simp only [jetPointB, hjt1]
      exact Fin.append_assoc (pointTuple p0 E0) (jetTuple E' B z₂) _
    have hmem_iff : jetPointB E' B l' N γ z₂ z' ξ ∈ Wa.carrier.carrier ↔
        jetPointB Ec BB l' N γ zBB z' ξ ∈ W.carrier.carrier := by
      rw [hjp]; rfl
    constructor
    · rintro ⟨h1, h2, hm, hf⟩
      exact ⟨h1, h2, hmem_iff.mp hm, (gmv_congr W (hmem_iff.mp hm) hm hjp).trans hf⟩
    · rintro ⟨h1, h2, hm, hf⟩
      exact ⟨h1, h2, hmem_iff.mpr hm, (gmv_congr W (hmem_iff.mpr hm) hm hjp.symm).trans hf⟩
  exact K0.fibre_consClass_proj Z hZ p (E0.LF.coeffSetB Wa B l' N γ r)
    (E0.LF.coeffSetB_spec Wa B l' N γ r).1 hpt

/-- **Identity 2** in the proof of multiplicativity: the relative class of the convolution
representative `R_star` equals `fst_! (isoBBInv^* I_{R_H})`. -/
theorem relClass_starRep (R_H : Bounded.Rep (M := M) (L.S.base : Set M) (1 + 1))
    (h : ℕ) (l' N : ℤ)
    (hRH : L.WorksB R_H ((Box.const 1 (-(h : ℤ)) 1 (by omega)).append
      (Box.const 1 (-(h : ℤ)) 1 (by omega))) l' N) :
    let B := Box.const 1 (-(h : ℤ)) 1 (by omega)
    let R_star := smulRep L.setK (Bounded.intObj L.hc (L.S.base : Set M))
      (Bounded.Rep.pint (n := 1) (m := 1) R_H)
    L.relClass R_star B (min (min (-(h : ℤ)) l') 0) (max 1 N) =
      KR.push (fstAffHom B.dim) (KR.pull (isoBBInv B) (L.relClass R_H (B.append B) l' N)) := by
  intro B R_star
  let l'' := min (min (-(h : ℤ)) l') 0
  let N'' := max 1 N
  have hWstar : L.WorksB R_star B l'' N'' := L.worksB_starRep R_H h l' N hRH
  let π := (isoBB (k := k) B).comp (fstAffHom B.dim)
  have hpull_eq : KR.push (fstAffHom B.dim)
        (KR.pull (isoBBInv B) (L.relClass R_H (B.append B) l' N)) =
      KR.push π (L.relClass R_H (B.append B) l' N) := by
    rw [KR.pull_iso_eq_push (isoBBInv B) (isoBB B)
        (congrArg ConsSet.Hom.hom (isoBBInv_comp B))
        (congrArg ConsSet.Hom.hom (isoBB_comp_inv B)),
      ← KR.push_comp]
  rw [hpull_eq]
  apply KVar.eq_of_fibre (coeffSpace (k := k) B)
  intro p
  let p0 : Aff k B.dim := p.1
  obtain ⟨E⟩ := L.exists_ext_resField B.dim p0
  -- LHS via Proposition 4.10 (1), Proposition 4.6 (1), and Proposition 4.10 (2) (Fubini)
  have hLHS : KR.fibre p (L.relClass R_star B l'' N'') =
      KR.pi (coeffSpace B) (E.LF.relClass (L.sliceRepE p0 E R_H) B l' N) := by
    rw [L.proposition_4_10_1 R_star B l'' N'' hWstar p E]
    let R_H' : Bounded.Rep (L.setK.C.base : Set M) (1 + 1) := R_H
    have hval : R_star.value L.hc (ModelValueGroup M) (pointTuple p0 E) =
        toPt L.setK (pointTuple p0 E) (qS L.setK) *
          (Bounded.Rep.pint (n := 1) (m := 1) R_H').value L.hc (ModelValueGroup M) (pointTuple p0 E) := by
      have h1 := smulRep_value L.setK (Bounded.intObj L.hc (L.S.base : Set M))
        (Bounded.Rep.pint (n := 1) (m := 1) R_H') (pointTuple p0 E)
      have hq : Bounded.toKRC L.hc (ModelValueGroup M) (L.setK.C.base : Set M)
          (Bounded.cls L.hc (Bounded.intObj L.hc (L.S.base : Set M))) = qS L.setK :=
        (indFun_integral (S := L.setK) (Bounded.intObj L.hc (L.S.base : Set M))).symm.trans
          ooFun_integral
      rwa [hq] at h1
    have hsub_pt : Bounded.adjoinPt (L.setK.C.base : Set M) (pointTuple p0 E) ⊆ (E.LF.S.base : Set M) :=
      adjoinPt_pointTuple_subset p0 E
    have hq_bc : Bounded.baseChangeKRC L.hc (ModelValueGroup M) hsub_pt
        (toPt L.setK (pointTuple p0 E) (qS L.setK)) =
        Bounded.qD E.LF.hc (ModelValueGroup M) (E.LF.S.base : Set M) := by
      rw [toPt, baseChangeKRC_baseChangeKRC, baseChangeKRC_qD]
    have hslice : Bounded.baseChangeKRC L.hc (ModelValueGroup M) hsub_pt
        ((Bounded.Rep.pint (n := 1) (m := 1) R_H').value L.hc (ModelValueGroup M) (pointTuple p0 E)) =
        (L.sliceRepE p0 E R_H).integral E.LF.hc (ModelValueGroup M) :=
      (L.sliceRepE_integral p0 E R_H).symm
    change E.LF.muKRC (Bounded.baseChangeKRC L.hc (ModelValueGroup M)
        hsub_pt (R_star.value L.hc (ModelValueGroup M) (pointTuple p0 E))) = _
    rw [hval, map_mul, map_mul, hq_bc, hslice]
    have hq_val : E.LF.muKRC (Bounded.qD E.LF.hc (ModelValueGroup M) (E.LF.S.base : Set M)) =
        KL _ false (1 / 2) := E.LF.proposition_4_6_1.2.2.2.1
    have hfub : E.LF.muKRC ((L.sliceRepE p0 E R_H).integral E.LF.hc (ModelValueGroup M)) =
        KL _ false ((1 : ℚ) / 2 - (1 : ℚ) * (1 : ℤ)) *
          KR.pi (coeffSpace B) (E.LF.relClass (L.sliceRepE p0 E R_H) B l' N) :=
      E.LF.proposition_4_10_2 (L.sliceRepE p0 E R_H) (-(h : ℤ)) 1 (by omega) l' N
        (L.worksB_sliceRepE p0 E R_H l' N hRH)
    rw [hq_val, hfub, ← mul_assoc, KL, KL, ← KR.L_add]
    have h0 : (1 / 2 : ℚ) + ((1 : ℚ) / 2 - (1 : ℚ) * (1 : ℤ)) = 0 := by norm_num
    rw [h0, ← KL, KL_zero, one_mul]
  -- RHS term by term via `fibre_push_fst_coeffProjB`
  have hRHS_obj : ∀ {n : ℕ} (W : VFObject (L.S.base : Set M) ((1 + 1) + n)),
      KR.fibre p (KR.push π (L.relClassObj W (B.append B) l' N)) =
        KR.pi (coeffSpace B) (E.LF.relClassObj (L.sliceHomE p0 E ⟨n, W⟩).2 B l' N) := by
    intro n W
    rw [relClassObj, relClassObj,
      map_finsum (KR.push π) (L.relClassObj_support_finite_aux W (B.append B) l' N),
      map_finsum (KR.fibre (e := false) p),
      map_finsum (KR.pi (coeffSpace B))
        (E.LF.relClassObj_support_finite_aux (L.sliceHomE p0 E ⟨n, W⟩).2 B l' N)]
    · refine finsum_congr fun q => ?_
      rw [KR.push_mul_L, map_mul, KR.fibre, KR.map_ι, KR.map_L, KR.pi_mul_L]
      exact congrArg (fun a => Kι (ConsSet.pt (ResField B.dim p0)) false a *
          KL (ConsSet.pt (ResField B.dim p0)) false _)
        (L.fibre_push_fst_coeffProjB W B l' N q.1 q.2 p E)
    · refine (L.relClassObj_support_finite_aux W (B.append B) l' N).subset fun q hq => ?_
      intro h0; apply hq; dsimp only at h0 ⊢; rw [h0, map_zero]
  rw [hLHS]
  simp only [relClass, sliceRepE, map_sub, map_list_sum, List.map_map]
  congr 1
  · congr 1
    refine List.map_congr_left fun W _ => (hRHS_obj W.2).symm
  · congr 1
    refine List.map_congr_left fun W _ => (hRHS_obj W.2).symm

/-! ### Multiplicativity of `muExpOmega` -/

/-- `L.muExpOmega` is multiplicative on `fn^b(Ω)` (convolution maps to product). -/
theorem muExpOmega_mul (Φ Ψ : FnOmega L.setK) :
    L.muExpOmega (Φ * Ψ) = L.muExpOmega Φ * L.muExpOmega Ψ := by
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
  let R_H := Bounded.Rep.push (shearT L.setK) (prodRep L.setK R₂ R₁)
  let R_star := smulRep L.setK (Bounded.intObj L.hc (L.S.base : Set M))
    (Bounded.Rep.pint (n := 1) (m := 1) R_H)
  have hRH : L.WorksB R_H (B.append B) l' N := L.worksB_shear_prodRep R₁ R₂ h l' N hW₁' hW₂'
  have hWstar : L.WorksB R_star B (min (min (-(h : ℤ)) l') 0) (max 1 N) :=
    L.worksB_starRep R_H h l' N hRH
  have hmk : (Quotient.mk _ R_star : L.setK.Fun 1) = (Φ * Ψ).1 := by
    change smulObjFun L.setK (Bounded.intObj L.hc (L.S.base : Set M))
      (convFun L.setK (Quotient.mk _ R₁) (Quotient.mk _ R₂)) = starFun L.setK Φ.1 Ψ.1
    rw [hR₁, hR₂, starFun]
    exact smulObjFun_eq (S := L.setK) (Bounded.intObj L.hc (L.S.base : Set M)) (qS L.setK)
      ((indFun_integral (S := L.setK) (Bounded.intObj L.hc (L.S.base : Set M))).symm.trans
        ooFun_integral) (convFun L.setK Φ.1 Ψ.1)
  rw [L.muExpOmega_eq (Φ * Ψ) R_star h (min (min (-(h : ℤ)) l') 0) (max 1 N) hmk hWstar,
    L.muExpOmega_eq Φ R₁ h l' N hR₁ hW₁',
    L.muExpOmega_eq Ψ R₂ h l' N hR₂ hW₂']
  unfold muExpOfAux
  let I₁ := L.relClass R₁ B l' N
  let I₂ := L.relClass R₂ B l' N
  let j₀ : Fin B.dim := B.idx 0 ⟨h, by simp [B, Box.const]⟩
  have hrel : L.relClass R_star B (min (min (-(h : ℤ)) l') 0) (max 1 N) =
      KR.push (addAffHom B.dim) (KR.pull (fstAffHom B.dim) I₂ * KR.pull (sndAffHom B.dim) I₁) := by
    conv_lhs =>
      rw [L.relClass_starRep R_H h l' N hRH, L.relClass_shear_prodRep R₁ R₂ h l' N hW₁' hW₂',
        ← shearAffHom_comp_fst B.dim, ← shearAffHom_comp_snd B.dim,
        KR.pull_comp, KR.pull_comp, ← map_mul,
        KR.pull_iso_eq_push (shearAffHom B.dim) (shearInvAffHom B.dim)
          (shearAffHom_comp_inv B.dim) (shearInvAffHom_comp B.dim),
        ← KR.push_comp, shearInvAffHom_comp_fst B.dim]
  change KR.phasePushAux (coeffSpace (k := k) B).toPt (MvPolynomial.X j₀)
      (L.relClass R_star B (min (min (-(h : ℤ)) l') 0) (max 1 N)) =
    KR.phasePushAux (coeffSpace (k := k) B).toPt (MvPolynomial.X j₀) I₁ *
      KR.phasePushAux (coeffSpace (k := k) B).toPt (MvPolynomial.X j₀) I₂
  rw [hrel, KR.phasePushAux_push_addAffHom_mul B.dim j₀ I₂ I₁, mul_comm]

end LaurentSetting

end SpecializingHK.PaperIII.Section4
