import SpecializingHK.PaperIII.Section4.FibreDetection
import SpecializingHK.PaperIII.Section4.BaseChangeK
import SpecializingHK.PaperIII.Section4.BaseChangeKAux1
import SpecializingHK.PaperIII.Section4.Extensions
import SpecializingHK.PaperIII.Section4.RelativeKAux1
import SpecializingHK.PaperIII.Section4.RelativeKAux2

/-!
# §4.4: fibres, pull-backs and push-forwards of relative classes

The claims of the paragraph before Lemma 4.14, for `𝐊_D` and `𝐊^exp_D` (`KR (K0 D e)`):

* the fibre at a point `p` of `D` is a ring homomorphism `𝐊_D → 𝐊_{κ(p)}` (`KR.fibre`), the pull-back
  `ρ^*` along `ρ : D' → D` is a ring homomorphism (`KR.pull`), and the push-forward `ρ_!` sends
  `[Y → D', g]` to `[Y → D, g]` (`KR.push_ι_cls`);
* the fibre of `ρ^* x` at `p'` is the fibre of `x` at `ρ(p')`, extended to `κ(p')` (`KR.fibre_pull`);
* the fibre of `ρ_! x` at `p` is the push-forward to the point of the restriction of `x` to the fibre
  `ρ⁻¹(p)`, a constructible set over `κ(p)` (`ConsSet.fibreOver`, `KR.restrictFibre`,
  `KR.fibre_push`). The restriction is determined by its fibres (`KR.restrictFibre_fibre` and
  Lemma 4.14 over `κ(p)`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section5

namespace SpecializingHK.PaperIII.Section4

variable {k : Type} [Field k] [CharZero k] {e : Bool} {D D' : ConsSet k}

/-- The coordinates of a point `p` of `𝔸^n_k` in its residue field `κ(p)`. -/
def pointCoords (n : ℕ) (p : Aff k n) : Fin n → ResField n p := fun i =>
  ((Aff k n).Γevaluation p).hom
    ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) k))).inv.hom (MvPolynomial.X i))

/-- The comorphism `k[X] → k[Y]` of a morphism of constructible sets (of their ambient affine
spaces). -/
def ConsSet.Hom.comorph (ρ : ConsSet.Hom D' D) :
    MvPolynomial (Fin D.dim) k →+* MvPolynomial (Fin D'.dim) k :=
  (Spec.preimage ρ.hom).hom

omit [CharZero k] in
private theorem fibreEquations_isClosed (ρ : ConsSet.Hom D' D) (p : D.carrier) :
    IsClosed {x : Aff (ResField D.dim p.1) D'.dim |
      ∀ i, MvPolynomial.map (algebraMap k (ResField D.dim p.1)) (ρ.comorph (MvPolynomial.X i)) -
        MvPolynomial.C (pointCoords D.dim p.1 i) ∈ x.asIdeal} := by
  let F := ResField D.dim p.1
  let equations : Fin D.dim → MvPolynomial (Fin D'.dim) F := fun i =>
    MvPolynomial.map (algebraMap k F) (ρ.comorph (MvPolynomial.X i)) -
      MvPolynomial.C (pointCoords D.dim p.1 i)
  have he : {x : Aff F D'.dim | ∀ i, equations i ∈ x.asIdeal} =
      PrimeSpectrum.zeroLocus (Set.range equations) := by
    ext x
    change (∀ i, equations i ∈ x.asIdeal) ↔ Set.range equations ⊆ x.asIdeal
    exact Set.range_subset_iff.symm
  change IsClosed {x : Aff F D'.dim | ∀ i, equations i ∈ x.asIdeal}
  rw [he]
  exact PrimeSpectrum.isClosed_zeroLocus _

/-- **The fibre `ρ⁻¹(p)`** of `ρ : D' → D` over a point `p` of `D`, a constructible subset of
`𝔸^{dim D'}_{κ(p)}`: the points `q` lying over `D'` at which the coordinates of `ρ` take the values of
the coordinates of `p`. -/
def ConsSet.fibreOver (ρ : ConsSet.Hom D' D) (p : D.carrier) : ConsSet (ResField D.dim p.1) where
  dim := D'.dim
  carrier := {q | affBaseChange (k := k) (ResField D.dim p.1) D'.dim q ∈ D'.carrier ∧
    ∀ i, MvPolynomial.map (algebraMap k (ResField D.dim p.1)) (ρ.comorph (MvPolynomial.X i)) -
      MvPolynomial.C (pointCoords D.dim p.1 i) ∈ q.asIdeal}
  isConstructible := by
    let F := ResField D.dim p.1
    have : TopologicalSpace.NoetherianSpace (Aff F D'.dim) := aff_noetherianSpace F D'.dim
    exact (D'.baseChange F).isConstructible.inter
      (isConstructible_of_isOpen_noetherian (fibreEquations_isClosed ρ p).isOpen_compl).of_compl

omit [CharZero k] in
private theorem fromSpecResidueField_eq_specMap {n : ℕ} (p : Aff k n) :
    (Aff k n).fromSpecResidueField p =
      Spec.map ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) k))).inv ≫
        (Aff k n).Γevaluation p) := by
  rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField, ← Spec.map_comp,
    Scheme.Spec.algebraMap_residueFieldIso_inv]
  rfl

set_option maxHeartbeats 800000 in
omit [CharZero k] in
private theorem fibreOver_comp_eq_iff_sections (ρ : ConsSet.Hom D' D) (p : D.carrier)
    {W : Scheme.{0}} (a : W ⟶ Aff (ResField D.dim p.1) D'.dim) :
    a ≫ affBaseChange (k := k) (ResField D.dim p.1) D'.dim ≫ ρ.hom =
        a ≫ affStr (ResField D.dim p.1) D'.dim ≫ (Aff k D.dim).fromSpecResidueField p.1 ↔
      ∀ i, a.appTop.hom ((Scheme.ΓSpecIso
          (CommRingCat.of (MvPolynomial (Fin D'.dim) (ResField D.dim p.1)))).inv.hom
            (MvPolynomial.map (algebraMap k (ResField D.dim p.1)) (ρ.comorph (MvPolynomial.X i)) -
              MvPolynomial.C (pointCoords D.dim p.1 i))) = 0 := by
  let F := ResField D.dim p.1
  let R := CommRingCat.of (MvPolynomial (Fin D.dim) k)
  let R' := CommRingCat.of (MvPolynomial (Fin D'.dim) F)
  let u := a ≫ affBaseChange (k := k) F D'.dim ≫ ρ.hom
  let v := a ≫ affStr F D'.dim ≫ (Aff k D.dim).fromSpecResidueField p.1
  let f := (Scheme.ΓSpecIso R).inv ≫ u.appTop
  let g := (Scheme.ΓSpecIso R).inv ≫ v.appTop
  have hconst (c : k) : f.hom (MvPolynomial.C c) = g.hom (MvPolynomial.C c) := by
    have hover : u ≫ affStr k D.dim = v ≫ affStr k D.dim := by
      simp only [u, v, Category.assoc, ρ.over, affBaseChange_over, fromSpecResidueField_over]
      rfl
    have he := congrArg (fun x : W ⟶ Spec (CommRingCat.of k) =>
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ x.appTop).hom c) hover
    simp only [Scheme.Hom.comp_appTop, affStr, ← Scheme.ΓSpecIso_inv_naturality_assoc,
      CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
      MvPolynomial.algebraMap_eq] at he
    exact he
  have hf (i : Fin D.dim) : f.hom (MvPolynomial.X i) =
      a.appTop.hom ((Scheme.ΓSpecIso R').inv.hom
        (MvPolynomial.map (algebraMap k F) (ρ.comorph (MvPolynomial.X i)))) := by
    dsimp only [f, u]
    conv_lhs => rw [← Spec.map_preimage ρ.hom]
    simp only [Scheme.Hom.comp_appTop, affBaseChange, Category.assoc,
      ← Scheme.ΓSpecIso_inv_naturality_assoc, CommRingCat.hom_comp, RingHom.comp_apply,
      CommRingCat.hom_ofHom, ConsSet.Hom.comorph]
    rfl
  have hg (i : Fin D.dim) : g.hom (MvPolynomial.X i) =
      a.appTop.hom ((Scheme.ΓSpecIso R').inv.hom (MvPolynomial.C (pointCoords D.dim p.1 i))) := by
    dsimp only [g, v]
    rw [fromSpecResidueField_eq_specMap]
    simp only [Scheme.Hom.comp_appTop, affStr, Category.assoc,
      ← Scheme.ΓSpecIso_inv_naturality_assoc, CommRingCat.hom_comp, RingHom.comp_apply,
      CommRingCat.hom_ofHom, pointCoords, MvPolynomial.algebraMap_eq]
    rfl
  change u = v ↔ _
  constructor
  · intro h i
    have hi : f.hom (MvPolynomial.X i) = g.hom (MvPolynomial.X i) := by simp only [f, g, h]
    rw [hf, hg] at hi
    simp only [RingHom.map_sub, sub_eq_zero]
    exact hi
  · intro h
    apply ext_to_Spec
    change f = g
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext hconst
    intro i
    rw [hf, hg]
    have hi := h i
    simpa only [RingHom.map_sub, sub_eq_zero] using hi

private theorem affine_section_mem_ideal_iff {F : Type} [Field F] {n : ℕ}
    {W : Scheme.{0}} (a : W ⟶ Aff F n) (f : MvPolynomial (Fin n) F) (w : W) :
    f ∈ (a w).asIdeal ↔ w ∉ W.basicOpen
      (a.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) F))).inv.hom f)) := by
  rw [← Scheme.preimage_basicOpen_top]
  change f ∈ (a w).asIdeal ↔ a w ∉ (Aff F n).basicOpen _
  rw [basicOpen_eq_of_affine]
  change f ∈ (a w).asIdeal ↔ ¬ f ∉ (a w).asIdeal
  exact not_not.symm

omit [CharZero k] in
/-- A morphism over the residue point has image in the fibre if its projection has image in the
source constructible set. -/
theorem ConsSet.fibreOver_mem_of_comp_eq (ρ : ConsSet.Hom D' D) (p : D.carrier)
    {W : Scheme.{0}} (a : W ⟶ Aff (ResField D.dim p.1) D'.dim)
    (h : a ≫ affBaseChange (k := k) (ResField D.dim p.1) D'.dim ≫ ρ.hom =
      a ≫ affStr (ResField D.dim p.1) D'.dim ≫ (Aff k D.dim).fromSpecResidueField p.1)
    (hmem : ∀ w, affBaseChange (k := k) (ResField D.dim p.1) D'.dim (a w) ∈ D'.carrier)
    (w : W) : a w ∈ (ConsSet.fibreOver ρ p).carrier := by
  refine ⟨hmem w, fun i => ?_⟩
  rw [affine_section_mem_ideal_iff, (fibreOver_comp_eq_iff_sections ρ p a).mp h i,
    Scheme.basicOpen_zero]
  simp

omit [CharZero k] in
/-- A morphism from a reduced scheme with image in the fibre commutes with the maps to the target
affine space. -/
theorem ConsSet.comp_eq_of_fibreOver_mem (ρ : ConsSet.Hom D' D) (p : D.carrier)
    {W : Scheme.{0}} [AlgebraicGeometry.IsReduced W]
    (a : W ⟶ Aff (ResField D.dim p.1) D'.dim)
    (hmem : ∀ w, a w ∈ (ConsSet.fibreOver ρ p).carrier) :
    a ≫ affBaseChange (k := k) (ResField D.dim p.1) D'.dim ≫ ρ.hom =
      a ≫ affStr (ResField D.dim p.1) D'.dim ≫ (Aff k D.dim).fromSpecResidueField p.1 := by
  apply (fibreOver_comp_eq_iff_sections ρ p a).mpr
  intro i
  apply eq_zero_of_basicOpen_eq_bot
  ext w
  exact iff_false_intro ((affine_section_mem_ideal_iff a _ w).mp ((hmem w).2 i))

/-- `ρ_![Y → D', g] = [Y → D, g]`. -/
theorem KR.push_ι_cls (ρ : ConsSet.Hom D' D) (Y : Adm D' e) :
    KR.push ρ (Kι _ e (K0.cls Y)) = Kι _ e (K0.cls (Y.push ρ)) := by
  change KRm.map (K0.pushLin ρ) (KRm.of 0 (K0.cls Y)) =
    KRm.of 0 (K0.cls (Y.push ρ))
  rw [KRm.map_of]
  exact congrArg (KRm.of 0) (K0.push_cls ρ Y)

/-- **The fibre of `ρ^* x` at `p'` is the fibre of `x` at `ρ(p')`, extended to `κ(p')`.** -/
theorem KR.fibre_pull (ρ : ConsSet.Hom D' D) (p' : D'.carrier) (x : KR (K0 D e)) :
    letI : Algebra (ResField D.dim (ρ.hom p'.1)) (ResField D'.dim p'.1) :=
      (ρ.hom.residueFieldMap p'.1).hom.toAlgebra
    KR.fibre p' (KR.pull ρ x) =
      KR.baseChangePt (k := ResField D.dim (ρ.hom p'.1)) (ResField D'.dim p'.1)
        (KR.fibre ⟨ρ.hom p'.1, ρ.mapsTo _ p'.2⟩ x) := by
  let : Algebra (ResField D.dim (ρ.hom p'.1)) (ResField D'.dim p'.1) :=
    (ρ.hom.residueFieldMap p'.1).hom.toAlgebra
  have h : (KR.fibre (e := e) p').comp (KR.pull ρ) =
      (KR.baseChangePt (ResField D'.dim p'.1)).comp
        (KR.fibre ⟨ρ.hom p'.1, ρ.mapsTo _ p'.2⟩) := by
    apply KR.hom_ext
    · intro a
      simp only [RingHom.comp_apply, KR.fibre, KR.pull, KR.baseChangePt, KR.map_ι]
      exact congrArg (KR.ι _) (K0.fibre_pull ρ p' a)
    · intro q
      simp only [RingHom.comp_apply, KR.fibre, KR.pull, KR.baseChangePt, KR.map_L]
  exact DFunLike.congr_fun h x

namespace RelVar

private abbrev restrictFibreFst (Y : RelVar D') (ρ : ConsSet.Hom D' D) (p : D.carrier) :
    ((Y.push ρ).fibre p.1).Y.X ⟶ Y.Y.X :=
  reducedPullbackFst (Y.push ρ).map ((Aff k D.dim).fromSpecResidueField p.1)

private def restrictFibreMap (Y : RelVar D') (ρ : ConsSet.Hom D' D) (p : D.carrier) :
    ((Y.push ρ).fibre p.1).Y.X ⟶ Aff (ResField D.dim p.1) D'.dim :=
  affBaseChangeLift (k := k) (ResField D.dim p.1) D'.dim
    ((Y.push ρ).fibre p.1).Y.str (Y.restrictFibreFst ρ p ≫ Y.map)

omit [CharZero k] in
private theorem restrictFibreMap_str (Y : RelVar D') (ρ : ConsSet.Hom D' D) (p : D.carrier) :
    Y.restrictFibreMap ρ p ≫ affStr (ResField D.dim p.1) D'.dim = ((Y.push ρ).fibre p.1).Y.str :=
  affBaseChangeLift_str (ResField D.dim p.1) _ _ _

omit [CharZero k] in
private theorem restrictFibreMap_base (Y : RelVar D') (ρ : ConsSet.Hom D' D) (p : D.carrier) :
    Y.restrictFibreMap ρ p ≫ affBaseChange (k := k) (ResField D.dim p.1) D'.dim =
      Y.restrictFibreFst ρ p ≫ Y.map := by
  apply affBaseChangeLift_base
  let fp := (Aff k D.dim).fromSpecResidueField p.1
  let a := reducedPullbackFst (Y.push ρ).map fp
  let b := reducedPullbackSnd (Y.push ρ).map fp
  change (a ≫ Y.map) ≫ affStr k D'.dim = b ≫ _
  calc
    _ = (a ≫ (Y.push ρ).map) ≫ affStr k D.dim := by
      simp only [RelVar.push, Category.assoc, ρ.over]
    _ = (b ≫ fp) ≫ affStr k D.dim := by rw [reducedPullback_condition]
    _ = _ := by rw [Category.assoc, fromSpecResidueField_over]

private def restrictFibre (Y : RelVar D') (ρ : ConsSet.Hom D' D) (p : D.carrier) :
    RelVar (ConsSet.fibreOver ρ p) where
  Y := ((Y.push ρ).fibre p.1).Y
  map := Y.restrictFibreMap ρ p
  «over» := Y.restrictFibreMap_str ρ p
  mem := by
    apply ConsSet.fibreOver_mem_of_comp_eq ρ p (Y.restrictFibreMap ρ p)
    · rw [← Category.assoc, Y.restrictFibreMap_base, ← Category.assoc, Y.restrictFibreMap_str, Category.assoc]
      exact reducedPullback_condition (Y.push ρ).map ((Aff k D.dim).fromSpecResidueField p.1)
    · intro w
      have h := congrArg (fun f : ((Y.push ρ).fibre p.1).Y.X ⟶ Aff k D'.dim => f w)
        (Y.restrictFibreMap_base ρ p)
      simp only [Scheme.Hom.comp_apply] at h
      rw [h]
      exact Y.mem _
  phase := ((Y.push ρ).fibre p.1).phase

omit [CharZero k] in
private theorem restrictFibre_map_base (Y : RelVar D') (ρ : ConsSet.Hom D' D) (p : D.carrier) :
    (Y.restrictFibre ρ p).map ≫ affBaseChange (k := k) (ResField D.dim p.1) D'.dim =
      Y.restrictFibreFst ρ p ≫ Y.map :=
  Y.restrictFibreMap_base ρ p

private def pushHom {Y Z : RelVar D'} (f : Hom Y Z) (ρ : ConsSet.Hom D' D) : Hom (Y.push ρ) (Z.push ρ) where
  hom := f.hom
  «over» := by
    change f.hom ≫ (Z.map ≫ ρ.hom) = Y.map ≫ ρ.hom
    rw [← Category.assoc, f.over]
  phase := f.phase

private def pushIso {Y Z : RelVar D'} (f : Iso Y Z) (ρ : ConsSet.Hom D' D) : Iso (Y.push ρ) (Z.push ρ) where
  iso := f.iso
  «over» := (pushHom f.toHom ρ).over
  phase := f.phase

private def pushScissor {X Y Z : RelVar D'} (c : Scissor X Y Z) (ρ : ConsSet.Hom D' D) :
    Scissor (X.push ρ) (Y.push ρ) (Z.push ρ) where
  i := pushHom c.i ρ
  j := pushHom c.j ρ
  closed := c.closed
  open_ := c.open_
  compl := c.compl

private def restrictFibreHom {Y Z : RelVar D'} (f : Hom Y Z) (ρ : ConsSet.Hom D' D) (p : D.carrier) :
    Hom (Y.restrictFibre ρ p) (Z.restrictFibre ρ p) := by
  let f' := fibreHom (pushHom f ρ) p.1
  refine ⟨f'.hom, ?_, f'.phase⟩
  apply affBaseChange_hom_ext (k := k) (ResField D.dim p.1) D'.dim
  · change (f'.hom ≫ Z.restrictFibreMap ρ p) ≫ affStr (ResField D.dim p.1) D'.dim =
      Y.restrictFibreMap ρ p ≫ affStr (ResField D.dim p.1) D'.dim
    rw [Category.assoc, Z.restrictFibreMap_str, Y.restrictFibreMap_str]
    rw [← ((Z.push ρ).fibre p.1).over, ← ((Y.push ρ).fibre p.1).over, ← Category.assoc, f'.over]
  · change (f'.hom ≫ Z.restrictFibreMap ρ p) ≫ affBaseChange (k := k) (ResField D.dim p.1) D'.dim =
      Y.restrictFibreMap ρ p ≫ affBaseChange (k := k) (ResField D.dim p.1) D'.dim
    rw [Category.assoc, Z.restrictFibreMap_base, Y.restrictFibreMap_base, ← Category.assoc]
    have hfst : f'.hom ≫ Z.restrictFibreFst ρ p = Y.restrictFibreFst ρ p ≫ f.hom :=
      reducedPullbackMap_fst _ _ _ _ _ _ (pushHom f ρ).over.symm (Category.id_comp _).symm
    rw [hfst, Category.assoc, f.over]

private def restrictFibreIso {Y Z : RelVar D'} (f : Iso Y Z) (ρ : ConsSet.Hom D' D) (p : D.carrier) :
    Iso (Y.restrictFibre ρ p) (Z.restrictFibre ρ p) where
  iso := (fibreIso (pushIso f ρ) p.1).iso
  «over» := (restrictFibreHom f.toHom ρ p).over
  phase := (restrictFibreHom f.toHom ρ p).phase

private def restrictFibreScissor {X Y Z : RelVar D'} (c : Scissor X Y Z) (ρ : ConsSet.Hom D' D)
    (p : D.carrier) : Scissor (X.restrictFibre ρ p) (Y.restrictFibre ρ p) (Z.restrictFibre ρ p) where
  i := restrictFibreHom c.i ρ p
  j := restrictFibreHom c.j ρ p
  closed := (fibreScissor (pushScissor c ρ) p.1).closed
  open_ := (fibreScissor (pushScissor c ρ) p.1).open_
  compl := (fibreScissor (pushScissor c ρ) p.1).compl

omit [CharZero k] in
private theorem pushTimesLine_over (Y : RelVar D') (ρ : ConsSet.Hom D' D) :
    𝟙 _ ≫ ((Y.push ρ).timesLine.map) = (Y.timesLine.push ρ).map := by
  change 𝟙 _ ≫ (reducedPullbackFst Y.Y.str (affStr k 1) ≫ (Y.map ≫ ρ.hom)) =
    (reducedPullbackFst Y.Y.str (affStr k 1) ≫ Y.map) ≫ ρ.hom
  rw [Category.id_comp, Category.assoc]

private def pushTimesLineIso (Y : RelVar D') (ρ : ConsSet.Hom D' D) :
    Iso (Y.timesLine.push ρ) ((Y.push ρ).timesLine) where
  iso := CategoryTheory.Iso.refl _
  «over» := pushTimesLine_over Y ρ
  phase := by simp [RelVar.push, RelVar.timesLine]

private def restrictFibreTimesLineIso (Y : RelVar D') (ρ : ConsSet.Hom D' D) (p : D.carrier) :
    Iso (Y.timesLine.restrictFibre ρ p) ((Y.restrictFibre ρ p).timesLine) := by
  let F := ResField D.dim p.1
  let fp := (Aff k D.dim).fromSpecResidueField p.1
  let first := fibreIso (pushTimesLineIso Y ρ) p.1
  let second := fibreTimesLineIso (Y.push ρ) p.1
  let g := first.trans second
  refine ⟨g.iso, ?_, g.phase⟩
  apply affBaseChange_hom_ext (k := k) F D'.dim
  · change (g.iso.hom ≫ (Y.restrictFibre ρ p).timesLine.map) ≫ affStr F (ConsSet.fibreOver ρ p).dim =
      (Y.timesLine.restrictFibre ρ p).map ≫ affStr F (ConsSet.fibreOver ρ p).dim
    rw [Category.assoc, ((Y.restrictFibre ρ p).timesLine).over, (Y.timesLine.restrictFibre ρ p).over]
    change g.iso.hom ≫ (((Y.push ρ).fibre p.1).timesLine).Y.str = ((Y.timesLine.push ρ).fibre p.1).Y.str
    rw [← (((Y.push ρ).fibre p.1).timesLine).over, ← ((Y.timesLine.push ρ).fibre p.1).over,
      ← Category.assoc, g.over]
  · let s := reducedPullbackFst (Y.restrictFibre ρ p).Y.str (affStr F 1)
    let t := reducedPullbackFst ((Y.push ρ).timesLine.map) fp
    let u := reducedPullbackFst Y.Y.str (affStr k 1)
    have hfirst : first.iso.hom ≫ t = Y.timesLine.restrictFibreFst ρ p := by
      have h := reducedPullbackMap_fst (Y.timesLine.push ρ).map fp ((Y.push ρ).timesLine.map) fp
        (𝟙 _) (𝟙 _) (pushTimesLine_over Y ρ).symm (Category.id_comp _).symm
      exact h.trans (Category.comp_id _)
    have hsecond : second.iso.hom ≫ s ≫ Y.restrictFibreFst ρ p = t ≫ u :=
      fibreTimesLineSchemeIso_fst_fst (Y.push ρ) p.1
    change (first.iso.hom ≫ second.iso.hom) ≫ (s ≫ Y.restrictFibreMap ρ p) ≫ affBaseChange (k := k) F D'.dim =
      Y.timesLine.restrictFibreMap ρ p ≫ affBaseChange (k := k) F D'.dim
    calc
      _ = first.iso.hom ≫ second.iso.hom ≫ s ≫ (Y.restrictFibreMap ρ p ≫ affBaseChange (k := k) F D'.dim) := by
        simp only [Category.assoc]
      _ = first.iso.hom ≫ second.iso.hom ≫ s ≫ (Y.restrictFibreFst ρ p ≫ Y.map) :=
        congrArg (fun t => first.iso.hom ≫ second.iso.hom ≫ s ≫ t) (Y.restrictFibreMap_base ρ p)
      _ =
          first.iso.hom ≫ (second.iso.hom ≫ s ≫ Y.restrictFibreFst ρ p) ≫ Y.map := by
            simp only [Category.assoc]
      _ = Y.timesLine.restrictFibreFst ρ p ≫ Y.timesLine.map := by
        rw [hsecond, Category.assoc t, ← Category.assoc first.iso.hom, hfirst]
        rfl
      _ = _ := (Y.timesLine.restrictFibreMap_base ρ p).symm

private def restrictFibreTimesLine0Iso (Y : RelVar D') (ρ : ConsSet.Hom D' D) (p : D.carrier) :
    Iso (Y.timesLine0.restrictFibre ρ p) ((Y.restrictFibre ρ p).timesLine0) := by
  let i : Iso (Y.timesLine0.push ρ) ((Y.push ρ).timesLine0) :=
    { iso := CategoryTheory.Iso.refl _
      «over» := pushTimesLine_over Y ρ
      phase := by
        simp only [CategoryTheory.Iso.refl_hom, Scheme.Hom.id_appTop]
        rfl }
  let g := (fibreIso i p.1).trans (fibreTimesLine0Iso (Y.push ρ) p.1)
  exact ⟨g.iso, (restrictFibreTimesLineIso Y ρ p).over, g.phase⟩

end RelVar

private def Adm.restrictFibre (Y : Adm D' e) (ρ : ConsSet.Hom D' D) (p : D.carrier) :
    Adm (ConsSet.fibreOver ρ p) e :=
  ⟨Y.1.restrictFibre ρ p, ((Y.push ρ).fibre p.1).2⟩

private def K0.restrictFibreAdd (ρ : ConsSet.Hom D' D) (p : D.carrier) :
    K0 D' e →+ K0 (ConsSet.fibreOver ρ p) e :=
  K0.lift (fun Y => K0.cls (Y.restrictFibre ρ p)) (by
    intro r hr
    cases hr with
    | iso Y Z f =>
      rw [map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
      exact K0.cls_iso _ _ (RelVar.restrictFibreIso f ρ p)
    | empty Y h =>
      rw [FreeAbelianGroup.lift_apply_of]
      exact K0.cls_empty _ ⟨fun w => h.elim (Y.1.restrictFibreFst ρ p w)⟩
    | scissor X Y Z c =>
      rw [map_sub, map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
        FreeAbelianGroup.lift_apply_of, sub_sub, sub_eq_zero]
      exact K0.cls_scissor _ _ _ (RelVar.restrictFibreScissor c ρ p)
    | exp he Y =>
      rw [FreeAbelianGroup.lift_apply_of]
      rw [K0.cls_iso _ (⟨(Y.1.restrictFibre ρ p).timesLine, Or.inl he⟩ : Adm (ConsSet.fibreOver ρ p) e)
        (RelVar.restrictFibreTimesLineIso Y.1 ρ p)]
      exact K0.cls_timesLine he (Y.restrictFibre ρ p))

omit [CharZero k] in
private theorem K0.restrictFibreAdd_cls (ρ : ConsSet.Hom D' D) (p : D.carrier) (Y : Adm D' e) :
    K0.restrictFibreAdd ρ p (K0.cls Y) = K0.cls (Y.restrictFibre ρ p) :=
  K0.lift_cls _ _ Y

omit [CharZero k] in
private theorem K0.restrictFibreAdd_L_mul_cls (ρ : ConsSet.Hom D' D) (p : D.carrier) (Y : Adm D' e) :
    K0.restrictFibreAdd ρ p (K0.L D' e * K0.cls Y) = K0.L (ConsSet.fibreOver ρ p) e * K0.cls (Y.restrictFibre ρ p) := by
  rw [K0.L_mul_cls_adm, K0.restrictFibreAdd_cls, K0.L_mul_cls_adm]
  exact K0.cls_iso _ _ (RelVar.restrictFibreTimesLine0Iso Y.1 ρ p)

section Restriction

omit [CharZero k]

set_option maxHeartbeats 1000000 in
private theorem K0.restrictFibreAdd_one (ρ : ConsSet.Hom D' D) (p : D.carrier) :
    K0.restrictFibreAdd (e := e) ρ p 1 = 1 := by
  let F := ResField D.dim p.1
  let E := ConsSet.fibreOver ρ p
  let b := affBaseChange (k := k) F D'.dim
  let S : Set (Aff F D'.dim) := {q | ∀ i,
    MvPolynomial.map (algebraMap k F) (ρ.comorph (MvPolynomial.X i)) -
      MvPolynomial.C (pointCoords D.dim p.1 i) ∈ q.asIdeal}
  have hS : IsClosed S := fibreEquations_isClosed ρ p
  let P : E.Partition :=
    { index := D'.partition.index
      piece := fun i => b ⁻¹' D'.partition.piece i ∩ S
      locallyClosed := fun i => ((D'.partition.locallyClosed i).preimage b.continuous).inter
        hS.isLocallyClosed
      partition := by
        intro q
        constructor
        · intro hq
          obtain ⟨i, hi, hu⟩ := (D'.partition.partition (b q)).mp hq.1
          exact ⟨i, ⟨hi, hq.2⟩, fun j hj => hu j hj.1⟩
        · rintro ⟨i, hi, _⟩
          exact ⟨D'.partition_piece_subset i hi.1, hi.2⟩ }
  have hP : ∀ i : P.index, P.piece i ⊆ E.carrier := fun i _ h =>
    ⟨D'.partition_piece_subset i h.1, h.2⟩
  rw [K0.one_eq_partition P hP]
  change K0.restrictFibreAdd ρ p (∑ i : D'.partition.index, K0.cls (D'.pieceAdm e i)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [K0.restrictFibreAdd_cls]
  let Y := (D'.pieceAdm e i).1
  let W := E.pieceVar (P.piece i) (P.locallyClosed i) (hP i)
  let Z := Y.restrictFibre ρ p
  have : IsImmersion Y.map := reducedLocallyClosedInclusion_isImmersion _ _
  have : IsImmersion W.map := reducedLocallyClosedInclusion_isImmersion _ _
  have hrY : Set.range Y.map = D'.partition.piece i := reducedLocallyClosedInclusion_range _ _
  have hrW : Set.range W.map = P.piece i := reducedLocallyClosedInclusion_range _ _
  have hZ : Z.map ≫ b = Y.restrictFibreFst ρ p ≫ Y.map := Y.restrictFibre_map_base ρ p
  have hin : Set.range Z.map ⊆ Set.range W.map := by
    rw [hrW]
    rintro _ ⟨z, rfl⟩
    refine ⟨?_, (Z.mem z).2⟩
    change b (Z.map z) ∈ D'.partition.piece i
    rw [← hrY]
    refine ⟨Y.restrictFibreFst ρ p z, ?_⟩
    change (Y.restrictFibreFst ρ p ≫ Y.map) z = (Z.map ≫ b) z
    exact congrArg (fun a : Z.Y.X ⟶ Aff k D'.dim => a z) hZ.symm
  have hout : Set.range (W.map ≫ b) ⊆ Set.range Y.map := by
    rw [hrY]
    rintro _ ⟨w, rfl⟩
    have hw : W.map w ∈ P.piece i := hrW ▸ Set.mem_range_self w
    exact hw.1
  obtain ⟨j, hj⟩ := reducedPiece_affBaseChange (F := F) Y.map ρ.hom
    ((Aff k D.dim).fromSpecResidueField p.1) Z.map W.map hZ Z.over
    (ConsSet.comp_eq_of_fibreOver_mem ρ p W.map W.mem) hin hout
  apply K0.cls_iso
  refine ⟨j, hj, ?_⟩
  change j.hom.appTop.hom 0 = (Y.restrictFibreFst ρ p).appTop.hom 0
  rw [map_zero, map_zero]

set_option maxHeartbeats 1000000 in
private theorem RelVar.restrictFibreProdIso (Y Y' : RelVar D') (ρ : ConsSet.Hom D' D) (p : D.carrier) :
    Nonempty (RelVar.Iso ((Y.prod Y').restrictFibre ρ p)
      ((Y.restrictFibre ρ p).prod (Y'.restrictFibre ρ p))) := by
  let Z := Y.restrictFibre ρ p
  let Z' := Y'.restrictFibre ρ p
  let Zₚ := (Y.prod Y').restrictFibre ρ p
  let f := Y.map
  let g := Y'.map
  let a := Z.map
  let b := Z'.map
  let c := Zₚ.map
  let fp := (Aff k D.dim).fromSpecResidueField p.1
  obtain ⟨j, hj₁, hj₂, hj₃⟩ := reducedProd_affBaseChange (F := ResField D.dim p.1) f g ρ.hom fp a b c
    (Y.restrictFibre_map_base ρ p) (Y'.restrictFibre_map_base ρ p)
    ((Y.prod Y').restrictFibre_map_base ρ p |>.trans (Category.assoc _ _ _))
    Z.over Z'.over Zₚ.over
  refine ⟨⟨j, ?_, ?_⟩⟩
  · change j.hom ≫ reducedPullbackFst a b ≫ a = c
    exact hj₃
  · let q₁ := reducedPullbackFst f g
    let q₂ := reducedPullbackSnd f g
    let s₁ := Y.restrictFibreFst ρ p
    let s₂ := Y'.restrictFibreFst ρ p
    let t := (Y.prod Y').restrictFibreFst ρ p
    let l := reducedPullbackFst a b
    let r := reducedPullbackSnd a b
    change j.hom.appTop.hom (l.appTop.hom (s₁.appTop.hom Y.phase) +
      r.appTop.hom (s₂.appTop.hom Y'.phase)) =
      t.appTop.hom (q₁.appTop.hom Y.phase + q₂.appTop.hom Y'.phase)
    rw [map_add, map_add]
    simp only [appTop_comp_apply']
    exact congrArg₂ (· + ·) (congrArg (fun u => u.appTop.hom Y.phase) hj₁)
      (congrArg (fun u => u.appTop.hom Y'.phase) hj₂)

private theorem K0.restrictFibreAdd_mul (ρ : ConsSet.Hom D' D) (p : D.carrier) (x y : K0 D' e) :
    K0.restrictFibreAdd ρ p (x * y) = K0.restrictFibreAdd ρ p x * K0.restrictFibreAdd ρ p y := by
  induction x using K0.induction_on with
  | zero => simp
  | add a b ha hb => simp [add_mul, map_add, ha, hb]
  | neg a ha => simp [neg_mul, map_neg, ha]
  | cls Y =>
    induction y using K0.induction_on with
    | zero => simp
    | add a b ha hb => simp [mul_add, map_add, ha, hb]
    | neg a ha => simp [mul_neg, map_neg, ha]
    | cls Z =>
      rw [K0.cls_mul_cls, K0.restrictFibreAdd_cls, K0.restrictFibreAdd_cls, K0.restrictFibreAdd_cls,
        K0.cls_mul_cls]
      obtain ⟨j⟩ := RelVar.restrictFibreProdIso Y.1 Z.1 ρ p
      exact K0.cls_iso _ _ j

private theorem K0.restrictFibreAdd_L (ρ : ConsSet.Hom D' D) (p : D.carrier) :
    K0.restrictFibreAdd ρ p (K0.L D' e) = K0.L (ConsSet.fibreOver ρ p) e := by
  have h (Y : Adm D' e) :
      K0.restrictFibreAdd ρ p (K0.cls Y.timesLine0) =
        K0.L (ConsSet.fibreOver ρ p) e * K0.restrictFibreAdd ρ p (K0.cls Y) := by
    rw [← K0.L_mul_cls_adm, K0.restrictFibreAdd_L_mul_cls, K0.restrictFibreAdd_cls]
  change K0.restrictFibreAdd ρ p (∑ i : D'.partition.index, K0.cls (D'.pieceAdm e i).timesLine0) = _
  rw [map_sum]
  simp_rw [h]
  rw [← Finset.mul_sum, ← map_sum]
  change K0.L (ConsSet.fibreOver ρ p) e * K0.restrictFibreAdd ρ p 1 = _
  rw [K0.restrictFibreAdd_one, mul_one]

open Polynomial in
private def K0.restrictFibreAlg (ρ : ConsSet.Hom D' D) (p : D.carrier) :
    K0 D' e →ₐ[ℤ[X]] K0 (ConsSet.fibreOver ρ p) e := by
  let f : K0 D' e →+* K0 (ConsSet.fibreOver ρ p) e :=
    { K0.restrictFibreAdd ρ p with
      map_one' := K0.restrictFibreAdd_one ρ p
      map_mul' := K0.restrictFibreAdd_mul ρ p }
  refine { f with commutes' := ?_ }
  intro a
  have h : (f.comp (algebraMap ℤ[X] (K0 D' e))).toIntAlgHom =
      (algebraMap ℤ[X] (K0 (ConsSet.fibreOver ρ p) e)).toIntAlgHom := by
    apply Polynomial.algHom_ext
    change f (algebraMap ℤ[X] (K0 D' e) Polynomial.X) =
      algebraMap ℤ[X] (K0 (ConsSet.fibreOver ρ p) e) Polynomial.X
    rw [K0.algebraMap_X, K0.algebraMap_X]
    exact K0.restrictFibreAdd_L ρ p
  exact DFunLike.congr_fun h a

/-- **The restriction to the fibre `ρ⁻¹(p)`**, `𝐊_{D'} → 𝐊_{ρ⁻¹(p)}` (a ring homomorphism),
`[Y → D', g] ↦ [Y ×_D Spec κ(p) → ρ⁻¹(p), g]`. -/
def KR.restrictFibre (ρ : ConsSet.Hom D' D) (p : D.carrier) :
    KR (K0 D' e) →+* KR (K0 (ConsSet.fibreOver ρ p) e) :=
  KR.map (K0.restrictFibreAlg ρ p)

end Restriction

set_option maxHeartbeats 1000000 in
omit [CharZero k] in
private theorem RelVar.restrictFibre_fibre_iso (Y : RelVar D') (ρ : ConsSet.Hom D' D)
    (p : D.carrier) (q : (ConsSet.fibreOver ρ p).carrier) :
    letI : Algebra (ResField D'.dim (affBaseChange (k := k) (ResField D.dim p.1) D'.dim q.1))
        (ResField (ConsSet.fibreOver ρ p).dim q.1) :=
      ((affBaseChange (k := k) (ResField D.dim p.1) D'.dim).residueFieldMap q.1).hom.toAlgebra
    Nonempty (RelVar.Iso ((Y.restrictFibre ρ p).fibre q.1)
      ((Y.fibre (affBaseChange (k := k) (ResField D.dim p.1) D'.dim q.1)).baseChange
        (ResField (ConsSet.fibreOver ρ p).dim q.1))) := by
  let F := ResField D.dim p.1
  let b := affBaseChange (k := k) F D'.dim
  let G := ResField (ConsSet.fibreOver ρ p).dim q.1
  let _ : Algebra (ResField D'.dim (b q.1)) G := (b.residueFieldMap q.1).hom.toAlgebra
  let Z := Y.restrictFibre ρ p
  let u := (Aff F D'.dim).fromSpecResidueField q.1
  let w := (Aff k D.dim).fromSpecResidueField p.1
  have hu := ConsSet.comp_eq_of_fibreOver_mem ρ p u (fun x => by
    change (Aff F D'.dim).fromSpecResidueField q.1 x ∈ (ConsSet.fibreOver ρ p).carrier
    rw [Scheme.fromSpecResidueField_apply]
    exact q.2)
  obtain ⟨j, hj₁, hj₂⟩ := reducedFibre_affBaseChange (F := F) Y.map ρ.hom w Z.map u
    (Y.restrictFibre_map_base ρ p) Z.over hu
  let i := Y.fibreBaseChangeIso b q.1
  let T := (Y.fibre (b q.1)).baseChange G
  let v := Spec.map (b.residueFieldMap q.1)
  let f₁ := reducedPullbackFst (Y.push ρ).map w
  let f₂ := reducedPullbackFst Z.map u
  let s₁ : T.Y.X ⟶ (Y.fibre (b q.1)).Y.X := reducedPullbackFst (Y.fibre (b q.1)).Y.str v
  let s₂ : (Y.fibre (b q.1)).Y.X ⟶ Y.Y.X :=
    reducedPullbackFst Y.map ((Aff k D'.dim).fromSpecResidueField (b q.1))
  refine ⟨⟨j.trans i.1, ?_, ?_⟩⟩
  · change (j.hom ≫ i.1.hom) ≫ (T.Y.str ≫ inv (affStr G 0)) =
      reducedPullbackSnd Z.map u ≫ inv (affStr G 0)
    have hi : i.1.hom ≫ T.Y.str = reducedPullbackSnd Y.map (u ≫ b) := i.2.1
    have hf : (j.hom ≫ i.1.hom) ≫ T.Y.str = reducedPullbackSnd Z.map u := by
      rw [Category.assoc, hi]
      exact hj₂
    rw [← Category.assoc, hf]
  · let g : reducedPullback Z.map u ⟶ T.Y.X := j.hom ≫ i.1.hom
    change g.appTop.hom (s₁.appTop.hom (s₂.appTop.hom Y.phase)) =
      f₂.appTop.hom (f₁.appTop.hom Y.phase)
    have hi : i.1.hom ≫ s₁ ≫ s₂ = reducedPullbackFst Y.map (u ≫ b) := i.2.2
    have hf : g ≫ s₁ ≫ s₂ = f₂ ≫ f₁ := by
      simp only [g, Category.assoc]
      rw [hi, hj₁]
      rfl
    calc
      _ = g.appTop.hom ((s₁ ≫ s₂).appTop.hom Y.phase) :=
        congrArg g.appTop.hom (appTop_comp_apply' s₁ s₂ Y.phase)
      _ = (g ≫ s₁ ≫ s₂).appTop.hom Y.phase := appTop_comp_apply' g (s₁ ≫ s₂) Y.phase
      _ = (f₂ ≫ f₁).appTop.hom Y.phase :=
        congrArg (fun (v : reducedPullback Z.map u ⟶ Y.Y.X) => v.appTop.hom Y.phase) hf
      _ = _ := (appTop_comp_apply' f₂ f₁ Y.phase).symm

set_option maxHeartbeats 1000000 in
/-- The fibre of the restriction at a point `q` of `ρ⁻¹(p)` is the fibre of `x` at the image of `q`
in `D'`, extended to `κ(q)`; by Lemma 4.14 over `κ(p)` this determines `KR.restrictFibre`. -/
theorem KR.restrictFibre_fibre (ρ : ConsSet.Hom D' D) (p : D.carrier)
    (q : (ConsSet.fibreOver ρ p).carrier) (x : KR (K0 D' e)) :
    letI : Algebra (ResField D'.dim (affBaseChange (k := k) (ResField D.dim p.1) D'.dim q.1))
        (ResField (ConsSet.fibreOver ρ p).dim q.1) :=
      ((affBaseChange (k := k) (ResField D.dim p.1) D'.dim).residueFieldMap q.1).hom.toAlgebra
    KR.fibre q (KR.restrictFibre ρ p x) =
      KR.baseChangePt (k := ResField D'.dim (affBaseChange (k := k) (ResField D.dim p.1) D'.dim q.1))
        (ResField (ConsSet.fibreOver ρ p).dim q.1)
        (KR.fibre ⟨affBaseChange (k := k) (ResField D.dim p.1) D'.dim q.1, q.2.1⟩ x) := by
  let F := ResField D.dim p.1
  let b := affBaseChange (k := k) F D'.dim
  let G := ResField (ConsSet.fibreOver ρ p).dim q.1
  let _ : Algebra (ResField D'.dim (b q.1)) G := (b.residueFieldMap q.1).hom.toAlgebra
  let q₀ : D'.carrier := ⟨b q.1, q.2.1⟩
  have heq :
      (KR.fibre q).comp (KR.restrictFibre (e := e) ρ p) =
        (KR.baseChangePt G).comp (KR.fibre q₀) := by
    apply KR.hom_ext
    · intro a
      simp only [RingHom.comp_apply, KR.fibre, KR.restrictFibre, KR.baseChangePt, KR.map_ι]
      apply congrArg (Kι _ e)
      change K0.fibre q (K0.restrictFibreAdd ρ p a) = K0.baseChange G (K0.fibre q₀ a)
      induction a using K0.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | neg a ha => simp only [map_neg, ha]
      | cls Y =>
        rw [K0.restrictFibreAdd_cls, K0.fibre_cls, K0.fibre_cls, K0.baseChange_cls]
        obtain ⟨j⟩ := RelVar.restrictFibre_fibre_iso Y.1 ρ p q
        exact K0.cls_iso _ _ j
    · intro r
      change KR.fibre q (KR.restrictFibre ρ p (KL D' e r)) =
        KR.baseChangePt G (KR.fibre q₀ (KL D' e r))
      simp only [KR.fibre, KR.restrictFibre, KR.baseChangePt, KR.map_L]
      rfl
  exact RingHom.congr_fun heq x

set_option maxHeartbeats 1600000 in
/-- **The fibre of `ρ_! x` at `p` is the push-forward to the point of the restriction of `x` to the
fibre `ρ⁻¹(p)`.** -/
theorem KR.fibre_push (ρ : ConsSet.Hom D' D) (p : D.carrier) (x : KR (K0 D' e)) :
    KR.fibre p (KR.push ρ x) = KR.pi _ (KR.restrictFibre ρ p x) := by
  have h (a : K0 D' e) : K0.fibre p (K0.push ρ a) = K0.pi _ (K0.restrictFibreAdd ρ p a) := by
    induction a using K0.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | neg a ha => simp only [map_neg, ha]
    | cls Y =>
      rw [K0.fibre_push, K0.restrictFibreAdd_cls, K0.pi, K0.push_cls]
      apply K0.cls_iso
      refine ⟨CategoryTheory.Iso.refl _, ?_, ?_⟩
      · rw [CategoryTheory.Iso.refl_hom, Category.id_comp]
        exact ((Y.restrictFibre ρ p).1.push (ConsSet.fibreOver ρ p).toPt).pt_map_eq_str_comp_inv
      · let V := ((Y.push ρ).fibre p.1).1
        change (𝟙 V.Y.X : V.Y.X ⟶ V.Y.X).appTop.hom V.phase = V.phase
        exact appTop_id_apply V.phase
  obtain ⟨n, s, a, _, rfl⟩ := KRm.exists_decomp x
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change KRm.map (K0.fibreAlg (e := e) p).toLinearMap
      (KRm.map (K0.pushLin ρ) (KRm.of _ (a i))) =
    KRm.map (K0.pushLin (ConsSet.fibreOver ρ p).toPt)
      (KRm.map (K0.restrictFibreAlg ρ p).toLinearMap (KRm.of _ (a i)))
  simp only [KRm.map_of]
  exact congrArg (KRm.of (i - n)) (h (a i))

end SpecializingHK.PaperIII.Section4

end
