import SpecializingHK.PaperIII.Section4.RelativeK
import SpecializingHK.PaperIII.Section4.RelPaper

/-!
# Auxiliary lemmas for `RunningText.lean`

* Base change of varieties, Grothendieck groups, and `𝐊`-rings over affine spaces
  `ConsSet.univ k n → ConsSet.univ k' n` (`K0.baseChangeAffAlg`), its compatibility with fibres
  (`K0.baseChangeAffAdd_fibre`) and with `KR.phasePush` to the point
  (`KR.phasePush_toPt_baseChangeAff`).
* Restriction of a `LaurentSetting F' M` along a field extension `F →+* F'`
  (`LaurentSetting.restrict`, `LaurentSetting.restrict_ext`), compatibility of `pointTuple` with
  `affBaseChange`, and base change of `muKRC` (`LaurentSetting.muKRC_baseChange`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section3
open DiamondIntegral.Section5
open FourierSection2

namespace SpecializingHK.PaperIII.Section4

attribute [local instance] reducedLocallyClosedScheme_isReduced
  reducedLocallyClosedInclusion_isImmersion
  reducedPullback_isReduced
  schemeReduction_isReduced
  schemeReductionMap_isClosedImmersion

/-! ### Base change over affine spaces `𝔸^n_k → 𝔸^n_{k'}` -/

section BaseChangeAffAux

variable {k : Type} [Field k] (k' : Type) [Field k'] [Algebra k k'] {e : Bool}

private def reducedPullbackCongrLeft {X Y Z : Scheme.{0}} {f f' : X ⟶ Z} (h : f = f')
    (g : Y ⟶ Z) : reducedPullback f g ≅ reducedPullback f' g where
  hom := reducedPullbackLift f' g (reducedPullbackFst f g) (reducedPullbackSnd f g) (by
    rw [← h]; exact reducedPullback_condition f g)
  inv := reducedPullbackLift f g (reducedPullbackFst f' g) (reducedPullbackSnd f' g) (by
    rw [h]; exact reducedPullback_condition f' g)
  hom_inv_id := by
    apply reducedPullback_hom_ext f g
    · rw [Category.id_comp, Category.assoc, reducedPullbackLift_fst, reducedPullbackLift_fst]
    · rw [Category.id_comp, Category.assoc, reducedPullbackLift_snd, reducedPullbackLift_snd]
  inv_hom_id := by
    apply reducedPullback_hom_ext f' g
    · rw [Category.id_comp, Category.assoc, reducedPullbackLift_fst, reducedPullbackLift_fst]
    · rw [Category.id_comp, Category.assoc, reducedPullbackLift_snd, reducedPullbackLift_snd]

private theorem reducedPullbackCongrLeft_fst {X Y Z : Scheme.{0}} {f f' : X ⟶ Z} (h : f = f')
    (g : Y ⟶ Z) :
    (reducedPullbackCongrLeft h g).hom ≫ reducedPullbackFst f' g = reducedPullbackFst f g :=
  reducedPullbackLift_fst _ _ _ _ _

private theorem reducedPullbackCongrLeft_snd {X Y Z : Scheme.{0}} {f f' : X ⟶ Z} (h : f = f')
    (g : Y ⟶ Z) :
    (reducedPullbackCongrLeft h g).hom ≫ reducedPullbackSnd f' g = reducedPullbackSnd f g :=
  reducedPullbackLift_snd _ _ _ _ _

private def reducedPullbackIsoLeft {A B Y Z : Scheme.{0}} (c : A ≅ B)
    (f : A ⟶ Z) (f' : B ⟶ Z) (hf : c.hom ≫ f' = f) (g : Y ⟶ Z) :
    reducedPullback f g ≅ reducedPullback f' g where
  hom := reducedPullbackLift f' g (reducedPullbackFst f g ≫ c.hom) (reducedPullbackSnd f g) (by
    rw [Category.assoc, hf]; exact reducedPullback_condition f g)
  inv := reducedPullbackLift f g (reducedPullbackFst f' g ≫ c.inv) (reducedPullbackSnd f' g) (by
    have hf' : c.inv ≫ f = f' := by rw [← hf, Iso.inv_hom_id_assoc]
    rw [Category.assoc, hf']; exact reducedPullback_condition f' g)
  hom_inv_id := by
    apply reducedPullback_hom_ext f g
    · rw [Category.id_comp, Category.assoc, reducedPullbackLift_fst, ← Category.assoc,
        reducedPullbackLift_fst, Category.assoc, c.hom_inv_id, Category.comp_id]
    · rw [Category.id_comp, Category.assoc, reducedPullbackLift_snd, reducedPullbackLift_snd]
  inv_hom_id := by
    apply reducedPullback_hom_ext f' g
    · rw [Category.id_comp, Category.assoc, reducedPullbackLift_fst, ← Category.assoc,
        reducedPullbackLift_fst, Category.assoc, c.inv_hom_id, Category.comp_id]
    · rw [Category.id_comp, Category.assoc, reducedPullbackLift_snd, reducedPullbackLift_snd]

private theorem reducedPullbackIsoLeft_fst {A B Y Z : Scheme.{0}} (c : A ≅ B)
    (f : A ⟶ Z) (f' : B ⟶ Z) (hf : c.hom ≫ f' = f) (g : Y ⟶ Z) :
    (reducedPullbackIsoLeft c f f' hf g).hom ≫ reducedPullbackFst f' g =
      reducedPullbackFst f g ≫ c.hom :=
  reducedPullbackLift_fst _ _ _ _ _

private theorem reducedPullbackIsoLeft_snd {A B Y Z : Scheme.{0}} (c : A ≅ B)
    (f : A ⟶ Z) (f' : B ⟶ Z) (hf : c.hom ≫ f' = f) (g : Y ⟶ Z) :
    (reducedPullbackIsoLeft c f f' hf g).hom ≫ reducedPullbackSnd f' g =
      reducedPullbackSnd f g :=
  reducedPullbackLift_snd _ _ _ _ _

namespace RelVar

/-- The base change of a variety over `𝔸^n_k` along a field extension `k → k'`: the reduced fibre
product `(Y ×_k k')_red` over `𝔸^n_{k'}` with the pulled-back phase. -/
def baseChangeAff {n : ℕ} (Y : RelVar (ConsSet.univ k n)) : RelVar (ConsSet.univ k' n) :=
  let sp := Spec.map (CommRingCat.ofHom (algebraMap k k'))
  let str := Y.map ≫ affStr k (ConsSet.univ k n).dim
  { Y :=
      { X := reducedPullback str sp
        str := reducedPullbackSnd str sp
        lft := by
          have : LocallyOfFiniteType str := by
            dsimp only [str]
            rw [Y.over]
            exact Y.Y.lft
          unfold reducedPullbackSnd
          infer_instance
        compact := by
          have := Y.Y.noetherianSpace
          exact QuasiCompact.compactSpace_of_compactSpace (schemeReductionMap _)
        sep := by
          have : IsSeparated str := by
            dsimp only [str]
            rw [Y.over]
            exact Y.Y.sep
          unfold reducedPullbackSnd
          infer_instance
        red := reducedPullback_isReduced _ _ }
    map := affBaseChangeLift (k := k) k' n
      (reducedPullbackSnd str sp)
      (reducedPullbackFst str sp ≫ Y.map)
    «over» := affBaseChangeLift_str k' n _ _
    mem := fun _ => Set.mem_univ _
    phase := ((reducedPullbackFst str sp).appTop).hom Y.phase }

/-- Composing the base-changed map to `𝔸^n_{k'}` with `𝔸^n_{k'} → 𝔸^n_k` agrees with projecting to
`Y` followed by `Y.map`. -/
theorem baseChangeAff_map_base {n : ℕ} (Y : RelVar (ConsSet.univ k n)) :
    (Y.baseChangeAff k').map ≫ affBaseChange (k := k) k' (ConsSet.univ k n).dim =
      reducedPullbackFst (Y.map ≫ affStr k (ConsSet.univ k n).dim)
          (Spec.map (CommRingCat.ofHom (algebraMap k k'))) ≫
        Y.map := by
  apply affBaseChangeLift_base
  rw [Category.assoc]
  exact reducedPullback_condition (Y.map ≫ affStr k (ConsSet.univ k n).dim)
    (Spec.map (CommRingCat.ofHom (algebraMap k k')))

/-- Admissibility is preserved under affine base change. -/
theorem baseChangeAff_admissible {n : ℕ} (Y : RelVar (ConsSet.univ k n))
    (hY : e = true ∨ Y.phase = 0) :
    e = true ∨ (Y.baseChangeAff k').phase = 0 := by
  rcases hY with h | h
  · exact Or.inl h
  · exact Or.inr (by simp [baseChangeAff, h])

private theorem affHom_str_eq {n : ℕ} {Y Z : RelVar (ConsSet.univ k n)} (f : Hom Y Z) :
    Y.map ≫ affStr k (ConsSet.univ k n).dim =
      f.hom ≫ (Z.map ≫ affStr k (ConsSet.univ k n).dim) := by
  rw [← Category.assoc, f.over]

/-- Functoriality of affine base change on morphisms of relative varieties. -/
def baseChangeAffHom {n : ℕ} {Y Z : RelVar (ConsSet.univ k n)} (f : Hom Y Z) :
    Hom (Y.baseChangeAff k') (Z.baseChangeAff k') where
  hom :=
    let sp := Spec.map (CommRingCat.ofHom (algebraMap k k'))
    reducedPullbackMap (Y.map ≫ affStr k (ConsSet.univ k n).dim) sp
      (Z.map ≫ affStr k (ConsSet.univ k n).dim) sp f.hom (𝟙 _)
      (affHom_str_eq f) (Category.id_comp _).symm
  «over» := by
    let sp := Spec.map (CommRingCat.ofHom (algebraMap k k'))
    let a : (Y.baseChangeAff k').Y.X ⟶ (Z.baseChangeAff k').Y.X :=
      reducedPullbackMap (Y.map ≫ affStr k (ConsSet.univ k n).dim) sp
        (Z.map ≫ affStr k (ConsSet.univ k n).dim) sp f.hom (𝟙 _)
        (affHom_str_eq f) (Category.id_comp _).symm
    change a ≫ (Z.baseChangeAff k').map = (Y.baseChangeAff k').map
    apply affBaseChange_hom_ext (k := k) k' (ConsSet.univ k' n).dim
    · rw [Category.assoc, (Z.baseChangeAff k').over, (Y.baseChangeAff k').over]
      exact (reducedPullbackMap_snd (Y.map ≫ affStr k (ConsSet.univ k n).dim) sp
        (Z.map ≫ affStr k (ConsSet.univ k n).dim) sp f.hom (𝟙 _)
        (affHom_str_eq f) (Category.id_comp _).symm).trans (Category.comp_id _)
    · change (a ≫ (Z.baseChangeAff k').map) ≫ affBaseChange (k := k) k' (ConsSet.univ k n).dim =
        (Y.baseChangeAff k').map ≫ affBaseChange (k := k) k' (ConsSet.univ k n).dim
      rw [Category.assoc, Z.baseChangeAff_map_base k', Y.baseChangeAff_map_base k', ← Category.assoc]
      have hfst : a ≫ reducedPullbackFst (Z.map ≫ affStr k (ConsSet.univ k n).dim) sp =
          reducedPullbackFst (Y.map ≫ affStr k (ConsSet.univ k n).dim) sp ≫ f.hom :=
        reducedPullbackMap_fst (Y.map ≫ affStr k (ConsSet.univ k n).dim) sp
          (Z.map ≫ affStr k (ConsSet.univ k n).dim) sp f.hom (𝟙 _)
          (affHom_str_eq f) (Category.id_comp _).symm
      rw [hfst, Category.assoc, f.over]
  phase := by
    let sp := Spec.map (CommRingCat.ofHom (algebraMap k k'))
    change ((reducedPullbackMap (Y.map ≫ affStr k (ConsSet.univ k n).dim) sp
        (Z.map ≫ affStr k (ConsSet.univ k n).dim) sp f.hom (𝟙 _)
        (affHom_str_eq f) (Category.id_comp _).symm).appTop).hom
        (((reducedPullbackFst (Z.map ≫ affStr k (ConsSet.univ k n).dim) sp).appTop).hom Z.phase) =
      ((reducedPullbackFst (Y.map ≫ affStr k (ConsSet.univ k n).dim) sp).appTop).hom Y.phase
    rw [appTop_comp_apply', reducedPullbackMap_fst, ← appTop_comp_apply', f.phase]

/-- Functoriality of affine base change on isomorphisms of relative varieties. -/
def baseChangeAffIso {n : ℕ} {Y Z : RelVar (ConsSet.univ k n)} (f : Iso Y Z) :
    Iso (Y.baseChangeAff k') (Z.baseChangeAff k') where
  iso :=
    let sp := Spec.map (CommRingCat.ofHom (algebraMap k k'))
    let sY := Y.map ≫ affStr k (ConsSet.univ k n).dim
    let sZ := Z.map ≫ affStr k (ConsSet.univ k n).dim
    let a : (Y.baseChangeAff k').Y.X ⟶ (Z.baseChangeAff k').Y.X :=
      (baseChangeAffHom k' f.toHom).hom
    let b : (Z.baseChangeAff k').Y.X ⟶ (Y.baseChangeAff k').Y.X :=
      (baseChangeAffHom k' f.symm.toHom).hom
    { hom := a
      inv := b
      hom_inv_id := by
        apply reducedPullback_hom_ext sY sp
        · rw [Category.id_comp, Category.assoc]
          have hb : b ≫ reducedPullbackFst sY sp = reducedPullbackFst sZ sp ≫ f.iso.inv :=
            reducedPullbackMap_fst sZ sp sY sp f.iso.inv (𝟙 _)
              (affHom_str_eq f.symm.toHom) (Category.id_comp _).symm
          have ha : a ≫ reducedPullbackFst sZ sp = reducedPullbackFst sY sp ≫ f.iso.hom :=
            reducedPullbackMap_fst sY sp sZ sp f.iso.hom (𝟙 _)
              (affHom_str_eq f.toHom) (Category.id_comp _).symm
          rw [hb, ← Category.assoc, ha, Category.assoc, f.iso.hom_inv_id, Category.comp_id]
        · rw [Category.id_comp, Category.assoc]
          have hb : b ≫ reducedPullbackSnd sY sp = reducedPullbackSnd sZ sp :=
            (reducedPullbackMap_snd sZ sp sY sp f.iso.inv (𝟙 _)
              (affHom_str_eq f.symm.toHom) (Category.id_comp _).symm).trans (Category.comp_id _)
          have ha : a ≫ reducedPullbackSnd sZ sp = reducedPullbackSnd sY sp :=
            (reducedPullbackMap_snd sY sp sZ sp f.iso.hom (𝟙 _)
              (affHom_str_eq f.toHom) (Category.id_comp _).symm).trans (Category.comp_id _)
          rw [hb, ha]
      inv_hom_id := by
        apply reducedPullback_hom_ext sZ sp
        · rw [Category.id_comp, Category.assoc]
          have ha : a ≫ reducedPullbackFst sZ sp = reducedPullbackFst sY sp ≫ f.iso.hom :=
            reducedPullbackMap_fst sY sp sZ sp f.iso.hom (𝟙 _)
              (affHom_str_eq f.toHom) (Category.id_comp _).symm
          have hb : b ≫ reducedPullbackFst sY sp = reducedPullbackFst sZ sp ≫ f.iso.inv :=
            reducedPullbackMap_fst sZ sp sY sp f.iso.inv (𝟙 _)
              (affHom_str_eq f.symm.toHom) (Category.id_comp _).symm
          rw [ha, ← Category.assoc, hb, Category.assoc, f.iso.inv_hom_id, Category.comp_id]
        · rw [Category.id_comp, Category.assoc]
          have ha : a ≫ reducedPullbackSnd sZ sp = reducedPullbackSnd sY sp :=
            (reducedPullbackMap_snd sY sp sZ sp f.iso.hom (𝟙 _)
              (affHom_str_eq f.toHom) (Category.id_comp _).symm).trans (Category.comp_id _)
          have hb : b ≫ reducedPullbackSnd sY sp = reducedPullbackSnd sZ sp :=
            (reducedPullbackMap_snd sZ sp sY sp f.iso.inv (𝟙 _)
              (affHom_str_eq f.symm.toHom) (Category.id_comp _).symm).trans (Category.comp_id _)
          rw [ha, hb] }
  «over» := (baseChangeAffHom k' f.toHom).over
  phase := (baseChangeAffHom k' f.toHom).phase

/-- Affine base change preserves scissor data. -/
def baseChangeAffScissor {n : ℕ} {X Y Z : RelVar (ConsSet.univ k n)} (c : Scissor X Y Z) :
    Scissor (X.baseChangeAff k') (Y.baseChangeAff k') (Z.baseChangeAff k') where
  i := baseChangeAffHom k' c.i
  j := baseChangeAffHom k' c.j
  closed := by
    let sp := Spec.map (CommRingCat.ofHom (algebraMap k k'))
    have := c.closed
    have : IsImmersion (baseChangeAffHom k' c.i).hom :=
      reducedPullbackMap_immersion _ sp _ sp c.i.hom (𝟙 _)
        (affHom_str_eq c.i) (Category.id_comp _).symm
    apply reduced_immersion_closed_of_range
    change IsClosed (Set.range (reducedPullbackMap _ sp _ sp c.i.hom (𝟙 _)
      (affHom_str_eq c.i) (Category.id_comp _).symm))
    have h1 : Set.range (𝟙 (Spec (CommRingCat.of k'))) = Set.univ := Set.range_id
    rw [reducedPullbackMap_range, h1, Set.preimage_univ, Set.inter_univ]
    exact c.i.hom.isClosedEmbedding.isClosed_range.preimage (reducedPullbackFst _ _).continuous
  open_ := by
    let sp := Spec.map (CommRingCat.ofHom (algebraMap k k'))
    have := c.open_
    have : IsImmersion (baseChangeAffHom k' c.j).hom :=
      reducedPullbackMap_immersion _ sp _ sp c.j.hom (𝟙 _)
        (affHom_str_eq c.j) (Category.id_comp _).symm
    apply reduced_immersion_open_of_range
    change IsOpen (Set.range (reducedPullbackMap _ sp _ sp c.j.hom (𝟙 _)
      (affHom_str_eq c.j) (Category.id_comp _).symm))
    have h1 : Set.range (𝟙 (Spec (CommRingCat.of k'))) = Set.univ := Set.range_id
    rw [reducedPullbackMap_range, h1, Set.preimage_univ, Set.inter_univ]
    exact c.j.hom.isOpenEmbedding.isOpen_range.preimage (reducedPullbackFst _ _).continuous
  compl := by
    let sp := Spec.map (CommRingCat.ofHom (algebraMap k k'))
    change Set.range (reducedPullbackMap _ sp _ sp c.j.hom (𝟙 _)
        (affHom_str_eq c.j) (Category.id_comp _).symm) =
      (Set.range (reducedPullbackMap _ sp _ sp c.i.hom (𝟙 _)
        (affHom_str_eq c.i) (Category.id_comp _).symm))ᶜ
    have h1 : Set.range (𝟙 (Spec (CommRingCat.of k'))) = Set.univ := Set.range_id
    rw [reducedPullbackMap_range, reducedPullbackMap_range, h1, Set.preimage_univ,
      Set.inter_univ, Set.inter_univ, c.compl]
    rfl

private def baseChangeAffTimesLineSchemeIso {n : ℕ} (Y : RelVar (ConsSet.univ k n)) :
    (Y.timesLine.baseChangeAff k').Y.X ≅ ((Y.baseChangeAff k').timesLine).Y.X :=
  let sp := Spec.map (CommRingCat.ofHom (algebraMap k k'))
  let Ypt : RelVar (ConsSet.pt k) := RelVar.ofVariety Y.Y Y.phase
  let c1 : (Y.timesLine.baseChangeAff k').Y.X ≅ (Ypt.timesLine.baseChange k').Y.X :=
    reducedPullbackCongrLeft Y.timesLine.over sp
  let c2 : (Ypt.timesLine.baseChange k').Y.X ≅ ((Ypt.baseChange k').timesLine).Y.X :=
    baseChangeTimesLineSchemeIso k' Ypt
  let cY : (Ypt.baseChange k').Y.X ≅ (Y.baseChangeAff k').Y.X :=
    reducedPullbackCongrLeft Y.over.symm sp
  let c3 : ((Ypt.baseChange k').timesLine).Y.X ≅ ((Y.baseChangeAff k').timesLine).Y.X :=
    reducedPullbackIsoLeft cY (Ypt.baseChange k').Y.str (Y.baseChangeAff k').Y.str
      (reducedPullbackCongrLeft_snd Y.over.symm sp) (affStr k' 1)
  c1.trans (c2.trans c3)

private theorem baseChangeAffTimesLineSchemeIso_fst_fst {n : ℕ} (Y : RelVar (ConsSet.univ k n)) :
    let sp := Spec.map (CommRingCat.ofHom (algebraMap k k'))
    (baseChangeAffTimesLineSchemeIso k' Y).hom ≫
        (reducedPullbackFst (Y.baseChangeAff k').Y.str (affStr k' 1) :
          ((Y.baseChangeAff k').timesLine).Y.X ⟶ (Y.baseChangeAff k').Y.X) ≫
        (reducedPullbackFst (Y.map ≫ affStr k (ConsSet.univ k n).dim) sp :
          (Y.baseChangeAff k').Y.X ⟶ Y.Y.X) =
      (reducedPullbackFst (Y.timesLine.map ≫ affStr k (ConsSet.univ k n).dim) sp :
          (Y.timesLine.baseChangeAff k').Y.X ⟶ Y.timesLine.Y.X) ≫
        (reducedPullbackFst Y.Y.str (affStr k 1) : Y.timesLine.Y.X ⟶ Y.Y.X) := by
  let sp := Spec.map (CommRingCat.ofHom (algebraMap k k'))
  let Ypt : RelVar (ConsSet.pt k) := RelVar.ofVariety Y.Y Y.phase
  let c1 : (Y.timesLine.baseChangeAff k').Y.X ≅ (Ypt.timesLine.baseChange k').Y.X :=
    reducedPullbackCongrLeft Y.timesLine.over sp
  let c2 : (Ypt.timesLine.baseChange k').Y.X ≅ ((Ypt.baseChange k').timesLine).Y.X :=
    baseChangeTimesLineSchemeIso k' Ypt
  let cY : (Ypt.baseChange k').Y.X ≅ (Y.baseChangeAff k').Y.X :=
    reducedPullbackCongrLeft Y.over.symm sp
  let c3 : ((Ypt.baseChange k').timesLine).Y.X ≅ ((Y.baseChangeAff k').timesLine).Y.X :=
    reducedPullbackIsoLeft cY (Ypt.baseChange k').Y.str (Y.baseChangeAff k').Y.str
      (reducedPullbackCongrLeft_snd Y.over.symm sp) (affStr k' 1)
  let r1 : ((Y.baseChangeAff k').timesLine).Y.X ⟶ (Y.baseChangeAff k').Y.X :=
    reducedPullbackFst (Y.baseChangeAff k').Y.str (affStr k' 1)
  let r1' : ((Ypt.baseChange k').timesLine).Y.X ⟶ (Ypt.baseChange k').Y.X :=
    reducedPullbackFst (Ypt.baseChange k').Y.str (affStr k' 1)
  let s1 : (Y.baseChangeAff k').Y.X ⟶ Y.Y.X :=
    reducedPullbackFst (Y.map ≫ affStr k (ConsSet.univ k n).dim) sp
  let s1' : (Ypt.baseChange k').Y.X ⟶ Y.Y.X := reducedPullbackFst Y.Y.str sp
  let p1 : (Y.timesLine.baseChangeAff k').Y.X ⟶ Y.timesLine.Y.X :=
    reducedPullbackFst (Y.timesLine.map ≫ affStr k (ConsSet.univ k n).dim) sp
  let p1' : (Ypt.timesLine.baseChange k').Y.X ⟶ Y.timesLine.Y.X :=
    reducedPullbackFst Ypt.timesLine.Y.str sp
  let q1 : Y.timesLine.Y.X ⟶ Y.Y.X := reducedPullbackFst Y.Y.str (affStr k 1)
  change (c1.hom ≫ c2.hom ≫ c3.hom) ≫ r1 ≫ s1 = p1 ≫ q1
  have h3 : c3.hom ≫ r1 = r1' ≫ cY.hom := reducedPullbackIsoLeft_fst cY _ _ _ _
  have hY : cY.hom ≫ s1 = s1' := reducedPullbackCongrLeft_fst Y.over.symm sp
  have h2 : c2.hom ≫ r1' ≫ s1' = p1' ≫ q1 := baseChangeTimesLineSchemeIso_fst_fst k' Ypt
  have h1 : c1.hom ≫ p1' = p1 := reducedPullbackCongrLeft_fst Y.timesLine.over sp
  calc
    (c1.hom ≫ c2.hom ≫ c3.hom) ≫ r1 ≫ s1
      = c1.hom ≫ c2.hom ≫ (c3.hom ≫ r1) ≫ s1 := by simp only [Category.assoc]
    _ = c1.hom ≫ c2.hom ≫ (r1' ≫ cY.hom) ≫ s1 := by rw [h3]
    _ = c1.hom ≫ (c2.hom ≫ r1' ≫ (cY.hom ≫ s1)) := by simp only [Category.assoc]
    _ = c1.hom ≫ (c2.hom ≫ r1' ≫ s1') := by rw [hY]
    _ = (c1.hom ≫ p1') ≫ q1 := by rw [h2, ← Category.assoc]
    _ = p1 ≫ q1 := by rw [h1]

private theorem baseChangeAffTimesLineSchemeIso_fst_snd {n : ℕ} (Y : RelVar (ConsSet.univ k n)) :
    let sp := Spec.map (CommRingCat.ofHom (algebraMap k k'))
    (baseChangeAffTimesLineSchemeIso k' Y).hom ≫
        (reducedPullbackFst (Y.baseChangeAff k').Y.str (affStr k' 1) :
          ((Y.baseChangeAff k').timesLine).Y.X ⟶ (Y.baseChangeAff k').Y.X) ≫
        (reducedPullbackSnd (Y.map ≫ affStr k (ConsSet.univ k n).dim) sp :
          (Y.baseChangeAff k').Y.X ⟶ Spec (CommRingCat.of k')) =
      (reducedPullbackSnd (Y.timesLine.map ≫ affStr k (ConsSet.univ k n).dim) sp :
        (Y.timesLine.baseChangeAff k').Y.X ⟶ Spec (CommRingCat.of k')) := by
  let sp := Spec.map (CommRingCat.ofHom (algebraMap k k'))
  let Ypt : RelVar (ConsSet.pt k) := RelVar.ofVariety Y.Y Y.phase
  let c1 : (Y.timesLine.baseChangeAff k').Y.X ≅ (Ypt.timesLine.baseChange k').Y.X :=
    reducedPullbackCongrLeft Y.timesLine.over sp
  let c2 : (Ypt.timesLine.baseChange k').Y.X ≅ ((Ypt.baseChange k').timesLine).Y.X :=
    baseChangeTimesLineSchemeIso k' Ypt
  let cY : (Ypt.baseChange k').Y.X ≅ (Y.baseChangeAff k').Y.X :=
    reducedPullbackCongrLeft Y.over.symm sp
  let c3 : ((Ypt.baseChange k').timesLine).Y.X ≅ ((Y.baseChangeAff k').timesLine).Y.X :=
    reducedPullbackIsoLeft cY (Ypt.baseChange k').Y.str (Y.baseChangeAff k').Y.str
      (reducedPullbackCongrLeft_snd Y.over.symm sp) (affStr k' 1)
  let r1 : ((Y.baseChangeAff k').timesLine).Y.X ⟶ (Y.baseChangeAff k').Y.X :=
    reducedPullbackFst (Y.baseChangeAff k').Y.str (affStr k' 1)
  let r1' : ((Ypt.baseChange k').timesLine).Y.X ⟶ (Ypt.baseChange k').Y.X :=
    reducedPullbackFst (Ypt.baseChange k').Y.str (affStr k' 1)
  let s2 : (Y.baseChangeAff k').Y.X ⟶ Spec (CommRingCat.of k') :=
    reducedPullbackSnd (Y.map ≫ affStr k (ConsSet.univ k n).dim) sp
  let s2' : (Ypt.baseChange k').Y.X ⟶ Spec (CommRingCat.of k') := reducedPullbackSnd Y.Y.str sp
  let p2 : (Y.timesLine.baseChangeAff k').Y.X ⟶ Spec (CommRingCat.of k') :=
    reducedPullbackSnd (Y.timesLine.map ≫ affStr k (ConsSet.univ k n).dim) sp
  let p2' : (Ypt.timesLine.baseChange k').Y.X ⟶ Spec (CommRingCat.of k') :=
    reducedPullbackSnd Ypt.timesLine.Y.str sp
  change (c1.hom ≫ c2.hom ≫ c3.hom) ≫ r1 ≫ s2 = p2
  have h3 : c3.hom ≫ r1 = r1' ≫ cY.hom := reducedPullbackIsoLeft_fst cY _ _ _ _
  have hY : cY.hom ≫ s2 = s2' := reducedPullbackCongrLeft_snd Y.over.symm sp
  have h2 : c2.hom ≫ r1' ≫ s2' = p2' := baseChangeTimesLineSchemeIso_fst_snd k' Ypt
  have h1 : c1.hom ≫ p2' = p2 := reducedPullbackCongrLeft_snd Y.timesLine.over sp
  calc
    (c1.hom ≫ c2.hom ≫ c3.hom) ≫ r1 ≫ s2
      = c1.hom ≫ c2.hom ≫ (c3.hom ≫ r1) ≫ s2 := by simp only [Category.assoc]
    _ = c1.hom ≫ c2.hom ≫ (r1' ≫ cY.hom) ≫ s2 := by rw [h3]
    _ = c1.hom ≫ (c2.hom ≫ r1' ≫ (cY.hom ≫ s2)) := by simp only [Category.assoc]
    _ = c1.hom ≫ (c2.hom ≫ r1' ≫ s2') := by rw [hY]
    _ = c1.hom ≫ p2' := by rw [h2]
    _ = p2 := h1

private theorem baseChangeAffTimesLineSchemeIso_snd_base {n : ℕ} (Y : RelVar (ConsSet.univ k n)) :
    let sp := Spec.map (CommRingCat.ofHom (algebraMap k k'))
    (baseChangeAffTimesLineSchemeIso k' Y).hom ≫
        (reducedPullbackSnd (Y.baseChangeAff k').Y.str (affStr k' 1) :
          ((Y.baseChangeAff k').timesLine).Y.X ⟶ Aff k' 1) ≫
        affLineBaseChange (k := k) k' =
      (reducedPullbackFst (Y.timesLine.map ≫ affStr k (ConsSet.univ k n).dim) sp :
          (Y.timesLine.baseChangeAff k').Y.X ⟶ Y.timesLine.Y.X) ≫
        (reducedPullbackSnd Y.Y.str (affStr k 1) : Y.timesLine.Y.X ⟶ Aff k 1) := by
  let sp := Spec.map (CommRingCat.ofHom (algebraMap k k'))
  let Ypt : RelVar (ConsSet.pt k) := RelVar.ofVariety Y.Y Y.phase
  let c1 : (Y.timesLine.baseChangeAff k').Y.X ≅ (Ypt.timesLine.baseChange k').Y.X :=
    reducedPullbackCongrLeft Y.timesLine.over sp
  let c2 : (Ypt.timesLine.baseChange k').Y.X ≅ ((Ypt.baseChange k').timesLine).Y.X :=
    baseChangeTimesLineSchemeIso k' Ypt
  let cY : (Ypt.baseChange k').Y.X ≅ (Y.baseChangeAff k').Y.X :=
    reducedPullbackCongrLeft Y.over.symm sp
  let c3 : ((Ypt.baseChange k').timesLine).Y.X ≅ ((Y.baseChangeAff k').timesLine).Y.X :=
    reducedPullbackIsoLeft cY (Ypt.baseChange k').Y.str (Y.baseChangeAff k').Y.str
      (reducedPullbackCongrLeft_snd Y.over.symm sp) (affStr k' 1)
  let r2 : ((Y.baseChangeAff k').timesLine).Y.X ⟶ Aff k' 1 :=
    reducedPullbackSnd (Y.baseChangeAff k').Y.str (affStr k' 1)
  let r2' : ((Ypt.baseChange k').timesLine).Y.X ⟶ Aff k' 1 :=
    reducedPullbackSnd (Ypt.baseChange k').Y.str (affStr k' 1)
  let p1 : (Y.timesLine.baseChangeAff k').Y.X ⟶ Y.timesLine.Y.X :=
    reducedPullbackFst (Y.timesLine.map ≫ affStr k (ConsSet.univ k n).dim) sp
  let p1' : (Ypt.timesLine.baseChange k').Y.X ⟶ Y.timesLine.Y.X :=
    reducedPullbackFst Ypt.timesLine.Y.str sp
  let q2 : Y.timesLine.Y.X ⟶ Aff k 1 := reducedPullbackSnd Y.Y.str (affStr k 1)
  let l := affLineBaseChange (k := k) k'
  change (c1.hom ≫ c2.hom ≫ c3.hom) ≫ r2 ≫ l = p1 ≫ q2
  have h3 : c3.hom ≫ r2 = r2' := reducedPullbackIsoLeft_snd cY _ _ _ _
  have h2 : c2.hom ≫ r2' ≫ l = p1' ≫ q2 := baseChangeTimesLineSchemeIso_snd_base k' Ypt
  have h1 : c1.hom ≫ p1' = p1 := reducedPullbackCongrLeft_fst Y.timesLine.over sp
  calc
    (c1.hom ≫ c2.hom ≫ c3.hom) ≫ r2 ≫ l
      = c1.hom ≫ c2.hom ≫ (c3.hom ≫ r2) ≫ l := by simp only [Category.assoc]
    _ = c1.hom ≫ (c2.hom ≫ r2' ≫ l) := by rw [h3]
    _ = (c1.hom ≫ p1') ≫ q2 := by rw [h2, ← Category.assoc]
    _ = p1 ≫ q2 := by rw [h1]

/-- Affine base change commutes with `timesLine`. -/
def baseChangeAffTimesLineIso {n : ℕ} (Y : RelVar (ConsSet.univ k n)) :
    Iso (Y.timesLine.baseChangeAff k') ((Y.baseChangeAff k').timesLine) where
  iso := baseChangeAffTimesLineSchemeIso k' Y
  «over» := by
    let e := baseChangeAffTimesLineSchemeIso k' Y
    let sp := Spec.map (CommRingCat.ofHom (algebraMap k k'))
    let r1 : ((Y.baseChangeAff k').timesLine).Y.X ⟶ (Y.baseChangeAff k').Y.X :=
      reducedPullbackFst (Y.baseChangeAff k').Y.str (affStr k' 1)
    let s1 : (Y.baseChangeAff k').Y.X ⟶ Y.Y.X :=
      reducedPullbackFst (Y.map ≫ affStr k (ConsSet.univ k n).dim) sp
    let p1 : (Y.timesLine.baseChangeAff k').Y.X ⟶ Y.timesLine.Y.X :=
      reducedPullbackFst (Y.timesLine.map ≫ affStr k (ConsSet.univ k n).dim) sp
    let q1 : Y.timesLine.Y.X ⟶ Y.Y.X := reducedPullbackFst Y.Y.str (affStr k 1)
    apply affBaseChange_hom_ext (k := k) k' (ConsSet.univ k' n).dim
    · rw [Category.assoc, ((Y.baseChangeAff k').timesLine).over, (Y.timesLine.baseChangeAff k').over]
      exact baseChangeAffTimesLineSchemeIso_fst_snd k' Y
    · let b := affBaseChange (k := k) k' (ConsSet.univ k n).dim
      let m : (Y.baseChangeAff k').Y.X ⟶ Aff k' (ConsSet.univ k n).dim := (Y.baseChangeAff k').map
      let mL : (Y.timesLine.baseChangeAff k').Y.X ⟶ Aff k' (ConsSet.univ k n).dim :=
        (Y.timesLine.baseChangeAff k').map
      change (e.hom ≫ (r1 ≫ m)) ≫ b = mL ≫ b
      have hm : m ≫ b = s1 ≫ Y.map := Y.baseChangeAff_map_base k'
      have hmL : mL ≫ b = p1 ≫ q1 ≫ Y.map := Y.timesLine.baseChangeAff_map_base k'
      rw [hmL]
      calc
        (e.hom ≫ (r1 ≫ m)) ≫ b
          = e.hom ≫ r1 ≫ (m ≫ b) := by simp only [Category.assoc]
        _ = e.hom ≫ r1 ≫ s1 ≫ Y.map := by rw [hm]
        _ = (e.hom ≫ r1 ≫ s1) ≫ Y.map := by simp only [Category.assoc]
        _ = (p1 ≫ q1) ≫ Y.map := by rw [baseChangeAffTimesLineSchemeIso_fst_fst k' Y]
        _ = p1 ≫ q1 ≫ Y.map := Category.assoc _ _ _
  phase := by
    let e := baseChangeAffTimesLineSchemeIso k' Y
    let sp := Spec.map (CommRingCat.ofHom (algebraMap k k'))
    let r1 : ((Y.baseChangeAff k').timesLine).Y.X ⟶ (Y.baseChangeAff k').Y.X :=
      reducedPullbackFst (Y.baseChangeAff k').Y.str (affStr k' 1)
    let r2 : ((Y.baseChangeAff k').timesLine).Y.X ⟶ Aff k' 1 :=
      reducedPullbackSnd (Y.baseChangeAff k').Y.str (affStr k' 1)
    let s1 : (Y.baseChangeAff k').Y.X ⟶ Y.Y.X :=
      reducedPullbackFst (Y.map ≫ affStr k (ConsSet.univ k n).dim) sp
    let p1 : (Y.timesLine.baseChangeAff k').Y.X ⟶ Y.timesLine.Y.X :=
      reducedPullbackFst (Y.timesLine.map ≫ affStr k (ConsSet.univ k n).dim) sp
    let q1 : Y.timesLine.Y.X ⟶ Y.Y.X := reducedPullbackFst Y.Y.str (affStr k 1)
    let q2 : Y.timesLine.Y.X ⟶ Aff k 1 := reducedPullbackSnd Y.Y.str (affStr k 1)
    change (e.hom.appTop).hom
        ((r1.appTop).hom ((s1.appTop).hom Y.phase) + (r2.appTop).hom (lineCoord (k := k'))) =
      (p1.appTop).hom ((q1.appTop).hom Y.phase + (q2.appTop).hom (lineCoord (k := k)))
    rw [map_add, map_add]
    congr 1
    · rw [appTop_comp_apply', appTop_comp_apply', Category.assoc,
        baseChangeAffTimesLineSchemeIso_fst_fst k' Y, ← appTop_comp_apply']
    · rw [← affLineBaseChange_lineCoord (k := k) k',
        appTop_comp_apply', appTop_comp_apply', Category.assoc,
        baseChangeAffTimesLineSchemeIso_snd_base k' Y, ← appTop_comp_apply']

/-- Affine base change commutes with `timesLine0`. -/
def baseChangeAffTimesLine0Iso {n : ℕ} (Y : RelVar (ConsSet.univ k n)) :
    Iso (Y.timesLine0.baseChangeAff k') ((Y.baseChangeAff k').timesLine0) where
  iso := baseChangeAffTimesLineSchemeIso k' Y
  «over» := (baseChangeAffTimesLineIso k' Y).over
  phase := by
    let e := baseChangeAffTimesLineSchemeIso k' Y
    let sp := Spec.map (CommRingCat.ofHom (algebraMap k k'))
    let r1 : ((Y.baseChangeAff k').timesLine).Y.X ⟶ (Y.baseChangeAff k').Y.X :=
      reducedPullbackFst (Y.baseChangeAff k').Y.str (affStr k' 1)
    let s1 : (Y.baseChangeAff k').Y.X ⟶ Y.Y.X :=
      reducedPullbackFst (Y.map ≫ affStr k (ConsSet.univ k n).dim) sp
    let p1 : (Y.timesLine.baseChangeAff k').Y.X ⟶ Y.timesLine.Y.X :=
      reducedPullbackFst (Y.timesLine.map ≫ affStr k (ConsSet.univ k n).dim) sp
    let q1 : Y.timesLine.Y.X ⟶ Y.Y.X := reducedPullbackFst Y.Y.str (affStr k 1)
    change (e.hom.appTop).hom ((r1.appTop).hom ((s1.appTop).hom Y.phase)) =
      (p1.appTop).hom ((q1.appTop).hom Y.phase)
    rw [appTop_comp_apply', appTop_comp_apply', Category.assoc,
      baseChangeAffTimesLineSchemeIso_fst_fst k' Y, ← appTop_comp_apply']

set_option maxHeartbeats 1000000 in
/-- Affine base change commutes with products over `𝔸^n`. -/
theorem baseChangeAffProdIso {n : ℕ} (Y Y' : RelVar (ConsSet.univ k n)) :
    Nonempty (Iso ((Y.prod Y').baseChangeAff k') ((Y.baseChangeAff k').prod (Y'.baseChangeAff k'))) := by
  let Z := Y.baseChangeAff k'
  let Z' := Y'.baseChangeAff k'
  let Zp := (Y.prod Y').baseChangeAff k'
  let sp := Spec.map (CommRingCat.ofHom (algebraMap k k'))
  let d := (ConsSet.univ k n).dim
  obtain ⟨j, hj₁, hj₂, hj₃⟩ := reducedProd_affBaseChange (F := k') Y.map Y'.map (affStr k d) sp
    Z.map Z'.map Zp.map (Y.baseChangeAff_map_base k') (Y'.baseChangeAff_map_base k')
    ((Y.prod Y').baseChangeAff_map_base k' |>.trans (Category.assoc _ _ _))
    Z.over Z'.over Zp.over
  refine ⟨⟨j, ?_, ?_⟩⟩
  · change j.hom ≫ reducedPullbackFst Z.map Z'.map ≫ Z.map = Zp.map
    exact hj₃
  · let q₁ := reducedPullbackFst Y.map Y'.map
    let q₂ := reducedPullbackSnd Y.map Y'.map
    let s₁ := reducedPullbackFst (Y.map ≫ affStr k d) sp
    let s₂ := reducedPullbackFst (Y'.map ≫ affStr k d) sp
    let t := reducedPullbackFst ((Y.prod Y').map ≫ affStr k d) sp
    let l := reducedPullbackFst Z.map Z'.map
    let r := reducedPullbackSnd Z.map Z'.map
    change j.hom.appTop.hom (l.appTop.hom (s₁.appTop.hom Y.phase) +
      r.appTop.hom (s₂.appTop.hom Y'.phase)) =
      t.appTop.hom (q₁.appTop.hom Y.phase + q₂.appTop.hom Y'.phase)
    rw [map_add, map_add]
    simp only [appTop_comp_apply']
    exact congrArg₂ (· + ·) (congrArg (fun u => u.appTop.hom Y.phase) hj₁)
      (congrArg (fun u => u.appTop.hom Y'.phase) hj₂)

set_option maxHeartbeats 1000000 in
/-- The fibre of the affine base change of `Y` at a point `q` of `𝔸^n_{k'}` is isomorphic to the
scalar extension of the fibre of `Y` at the image of `q` in `𝔸^n_k`. -/
theorem baseChangeAff_fibre_iso {n : ℕ} (Y : RelVar (ConsSet.univ k n))
    (q : (ConsSet.univ k' n).carrier) :
    letI : Algebra (ResField (ConsSet.univ k n).dim (affBaseChange (k := k) k' n q.1))
        (ResField (ConsSet.univ k' n).dim q.1) :=
      ((affBaseChange (k := k) k' n).residueFieldMap q.1).hom.toAlgebra
    Nonempty (Iso ((Y.baseChangeAff k').fibre q.1)
      ((Y.fibre (affBaseChange (k := k) k' n q.1)).baseChange
        (ResField (ConsSet.univ k' n).dim q.1))) := by
  let d := (ConsSet.univ k n).dim
  let b := affBaseChange (k := k) k' d
  let sp := Spec.map (CommRingCat.ofHom (algebraMap k k'))
  let G := ResField (ConsSet.univ k' n).dim q.1
  let _ : Algebra (ResField d (b q.1)) G := (b.residueFieldMap q.1).hom.toAlgebra
  let Z := Y.baseChangeAff k'
  let u := (Aff k' d).fromSpecResidueField q.1
  have hu : u ≫ b ≫ affStr k d = u ≫ affStr k' d ≫ sp := by rw [affBaseChange_over]
  obtain ⟨j, hj₁, hj₂⟩ := reducedFibre_affBaseChange (F := k') Y.map (affStr k d) sp Z.map u
    (Y.baseChangeAff_map_base k') Z.over hu
  let i := Y.fibreBaseChangeIso b q.1
  let T := (Y.fibre (b q.1)).baseChange G
  let v := Spec.map (b.residueFieldMap q.1)
  let f₁ := reducedPullbackFst (Y.map ≫ affStr k d) sp
  let f₂ := reducedPullbackFst Z.map u
  let s₁ : T.Y.X ⟶ (Y.fibre (b q.1)).Y.X := reducedPullbackFst (Y.fibre (b q.1)).Y.str v
  let s₂ : (Y.fibre (b q.1)).Y.X ⟶ Y.Y.X :=
    reducedPullbackFst Y.map ((Aff k d).fromSpecResidueField (b q.1))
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
    calc
      _ = g.appTop.hom ((s₁ ≫ s₂).appTop.hom Y.phase) :=
        congrArg g.appTop.hom (appTop_comp_apply' s₁ s₂ Y.phase)
      _ = (g ≫ s₁ ≫ s₂).appTop.hom Y.phase := appTop_comp_apply' g (s₁ ≫ s₂) Y.phase
      _ = (f₂ ≫ f₁).appTop.hom Y.phase :=
        congrArg (fun (w : reducedPullback Z.map u ⟶ Y.Y.X) => w.appTop.hom Y.phase) hf
      _ = _ := (appTop_comp_apply' f₂ f₁ Y.phase).symm

end RelVar

/-- The affine base change of an admissible generator over `𝔸^n_k`. -/
def Adm.baseChangeAff {n : ℕ} (Y : Adm (ConsSet.univ k n) e) : Adm (ConsSet.univ k' n) e :=
  ⟨Y.1.baseChangeAff k', RelVar.baseChangeAff_admissible k' Y.1 Y.2⟩

namespace K0

/-- The additive base-change homomorphism `K0 (ConsSet.univ k n) e →+ K0 (ConsSet.univ k' n) e`. -/
def baseChangeAffAdd (n : ℕ) : K0 (ConsSet.univ k n) e →+ K0 (ConsSet.univ k' n) e :=
  K0.lift (fun Y => K0.cls (Y.baseChangeAff k')) (by
    intro r hr
    cases hr with
    | iso Y Z f =>
      rw [map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
      exact K0.cls_iso _ _ (RelVar.baseChangeAffIso k' f)
    | empty Y h =>
      rw [FreeAbelianGroup.lift_apply_of]
      exact K0.cls_empty _ ⟨fun w => h.elim (reducedPullbackFst
        (Y.1.map ≫ affStr k (ConsSet.univ k n).dim)
        (Spec.map (CommRingCat.ofHom (algebraMap k k'))) w)⟩
    | scissor X Y Z c =>
      rw [map_sub, map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
        FreeAbelianGroup.lift_apply_of, sub_sub, sub_eq_zero]
      exact K0.cls_scissor _ _ _ (RelVar.baseChangeAffScissor k' c)
    | exp he Y =>
      rw [FreeAbelianGroup.lift_apply_of]
      rw [K0.cls_iso _ (⟨(Y.1.baseChangeAff k').timesLine, Or.inl he⟩ : Adm (ConsSet.univ k' n) e)
        (RelVar.baseChangeAffTimesLineIso k' Y.1)]
      exact K0.cls_timesLine he (Y.baseChangeAff k'))

/-- `K0.baseChangeAffAdd` acts on classes of varieties by `Adm.baseChangeAff`. -/
theorem baseChangeAffAdd_cls (n : ℕ) (Y : Adm (ConsSet.univ k n) e) :
    K0.baseChangeAffAdd k' n (K0.cls Y) = K0.cls (Y.baseChangeAff k') :=
  K0.lift_cls _ _ Y

/-- `K0.baseChangeAffAdd` commutes with multiplying a generator by `𝕃`. -/
theorem baseChangeAffAdd_L_mul_cls (n : ℕ) (Y : Adm (ConsSet.univ k n) e) :
    K0.baseChangeAffAdd k' n (K0.L (ConsSet.univ k n) e * K0.cls Y) =
      K0.L (ConsSet.univ k' n) e * K0.cls (Y.baseChangeAff k') := by
  rw [K0.L_mul_cls_adm, K0.baseChangeAffAdd_cls, K0.L_mul_cls_adm]
  exact K0.cls_iso _ _ (RelVar.baseChangeAffTimesLine0Iso k' Y.1)

set_option maxHeartbeats 1000000 in
/-- `K0.baseChangeAffAdd` preserves `1`. -/
theorem baseChangeAffAdd_one (n : ℕ) :
    K0.baseChangeAffAdd (k := k) (e := e) k' n 1 = 1 := by
  let D := ConsSet.univ k n
  let E := ConsSet.univ k' n
  let d := D.dim
  let b := affBaseChange (k := k) k' d
  let sp := Spec.map (CommRingCat.ofHom (algebraMap k k'))
  let P : E.Partition :=
    { index := D.partition.index
      piece := fun i => b ⁻¹' D.partition.piece i
      locallyClosed := fun i => (D.partition.locallyClosed i).preimage b.continuous
      partition := fun q => D.partition.partition (b q) }
  have hP : ∀ i : P.index, P.piece i ⊆ E.carrier := fun _ _ _ => Set.mem_univ _
  rw [K0.one_eq_partition P hP]
  change K0.baseChangeAffAdd k' n (∑ i : D.partition.index, K0.cls (D.pieceAdm e i)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [K0.baseChangeAffAdd_cls]
  let Y := (D.pieceAdm e i).1
  let W := E.pieceVar (P.piece i) (P.locallyClosed i) (hP i)
  let Z := Y.baseChangeAff k'
  have : IsImmersion Y.map := reducedLocallyClosedInclusion_isImmersion _ _
  have : IsImmersion W.map := reducedLocallyClosedInclusion_isImmersion _ _
  have hrY : Set.range Y.map = D.partition.piece i := reducedLocallyClosedInclusion_range _ _
  have hrW : Set.range W.map = P.piece i := reducedLocallyClosedInclusion_range _ _
  have hZ : Z.map ≫ b = reducedPullbackFst (Y.map ≫ affStr k d) sp ≫ Y.map :=
    Y.baseChangeAff_map_base k'
  have hin : Set.range Z.map ⊆ Set.range W.map := by
    rw [hrW]
    rintro _ ⟨z, rfl⟩
    change b (Z.map z) ∈ D.partition.piece i
    rw [← hrY]
    refine ⟨reducedPullbackFst (Y.map ≫ affStr k d) sp z, ?_⟩
    change (reducedPullbackFst (Y.map ≫ affStr k d) sp ≫ Y.map) z = (Z.map ≫ b) z
    exact congrArg (fun a : Z.Y.X ⟶ Aff k d => a z) hZ.symm
  have hout : Set.range (W.map ≫ b) ⊆ Set.range Y.map := by
    rw [hrY]
    rintro _ ⟨w, rfl⟩
    have hw : W.map w ∈ P.piece i := hrW ▸ Set.mem_range_self w
    exact hw
  obtain ⟨j, hj⟩ := reducedPiece_affBaseChange (F := k') Y.map (affStr k d) sp Z.map W.map
    hZ Z.over (by rw [affBaseChange_over]) hin hout
  apply K0.cls_iso
  refine ⟨j, hj, ?_⟩
  change j.hom.appTop.hom 0 = (reducedPullbackFst (Y.map ≫ affStr k d) sp).appTop.hom 0
  rw [map_zero, map_zero]

/-- `K0.baseChangeAffAdd` preserves multiplication. -/
theorem baseChangeAffAdd_mul (n : ℕ) (x y : K0 (ConsSet.univ k n) e) :
    K0.baseChangeAffAdd k' n (x * y) =
      K0.baseChangeAffAdd k' n x * K0.baseChangeAffAdd k' n y := by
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
      rw [K0.cls_mul_cls, K0.baseChangeAffAdd_cls, K0.baseChangeAffAdd_cls,
        K0.baseChangeAffAdd_cls, K0.cls_mul_cls]
      obtain ⟨j⟩ := RelVar.baseChangeAffProdIso k' Y.1 Z.1
      exact K0.cls_iso _ _ j

/-- `K0.baseChangeAffAdd` preserves `𝕃`. -/
theorem baseChangeAffAdd_L (n : ℕ) :
    K0.baseChangeAffAdd (k := k) (e := e) k' n (K0.L (ConsSet.univ k n) e) =
      K0.L (ConsSet.univ k' n) e := by
  let D := ConsSet.univ k n
  have h (Y : Adm D e) :
      K0.baseChangeAffAdd k' n (K0.cls Y.timesLine0) =
        K0.L (ConsSet.univ k' n) e * K0.baseChangeAffAdd k' n (K0.cls Y) := by
    rw [← K0.L_mul_cls_adm, K0.baseChangeAffAdd_L_mul_cls, K0.baseChangeAffAdd_cls]
  change K0.baseChangeAffAdd k' n (∑ i : D.partition.index, K0.cls (D.pieceAdm e i).timesLine0) = _
  rw [map_sum]
  simp_rw [h]
  rw [← Finset.mul_sum, ← map_sum]
  change K0.L (ConsSet.univ k' n) e * K0.baseChangeAffAdd k' n 1 = _
  rw [K0.baseChangeAffAdd_one, mul_one]

open Polynomial in
/-- Affine base change on `K0`, as a `ℤ[X]`-algebra homomorphism. -/
def baseChangeAffAlg (n : ℕ) :
    K0 (ConsSet.univ k n) e →ₐ[ℤ[X]] K0 (ConsSet.univ k' n) e := by
  let f : K0 (ConsSet.univ k n) e →+* K0 (ConsSet.univ k' n) e :=
    { K0.baseChangeAffAdd k' n with
      map_one' := K0.baseChangeAffAdd_one k' n
      map_mul' := K0.baseChangeAffAdd_mul k' n }
  refine { f with commutes' := ?_ }
  intro a
  have h : (f.comp (algebraMap ℤ[X] (K0 (ConsSet.univ k n) e))).toIntAlgHom =
      (algebraMap ℤ[X] (K0 (ConsSet.univ k' n) e)).toIntAlgHom := by
    apply Polynomial.algHom_ext
    change f (algebraMap ℤ[X] (K0 (ConsSet.univ k n) e) Polynomial.X) =
      algebraMap ℤ[X] (K0 (ConsSet.univ k' n) e) Polynomial.X
    rw [K0.algebraMap_X, K0.algebraMap_X]
    exact K0.baseChangeAffAdd_L k' n
  exact DFunLike.congr_fun h a

/-- The fibre of `K0.baseChangeAffAdd` at a point `q` of `𝔸^n_{k'}` is the scalar extension of the
fibre at the image of `q` in `𝔸^n_k`. -/
theorem baseChangeAffAdd_fibre (n : ℕ) (q : (ConsSet.univ k' n).carrier)
    (a : K0 (ConsSet.univ k n) e) :
    letI : Algebra (ResField (ConsSet.univ k n).dim (affBaseChange (k := k) k' n q.1))
        (ResField (ConsSet.univ k' n).dim q.1) :=
      ((affBaseChange (k := k) k' n).residueFieldMap q.1).hom.toAlgebra
    K0.fibre q (K0.baseChangeAffAdd k' n a) =
      K0.baseChange (ResField (ConsSet.univ k' n).dim q.1)
        (K0.fibre (D := ConsSet.univ k n) ⟨affBaseChange (k := k) k' n q.1, Set.mem_univ _⟩ a) := by
  let _ : Algebra (ResField (ConsSet.univ k n).dim (affBaseChange (k := k) k' n q.1))
      (ResField (ConsSet.univ k' n).dim q.1) :=
    ((affBaseChange (k := k) k' n).residueFieldMap q.1).hom.toAlgebra
  induction a using K0.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | neg x hx => simp only [map_neg, hx]
  | cls Y =>
    rw [K0.baseChangeAffAdd_cls, K0.fibre_cls, K0.fibre_cls, K0.baseChange_cls]
    obtain ⟨j⟩ := RelVar.baseChangeAff_fibre_iso k' Y.1 q
    exact K0.cls_iso _ _ j

end K0

private theorem affBaseChange_appTop_polyPhase {n : ℕ} (φ : MvPolynomial (Fin n) k) :
    (affBaseChange (k := k) k' n).appTop.hom (polyPhase φ) =
      polyPhase (MvPolynomial.map (algebraMap k k') φ) := by
  let R := CommRingCat.of (MvPolynomial (Fin n) k)
  let R' := CommRingCat.of (MvPolynomial (Fin n) k')
  let f : R ⟶ R' := CommRingCat.ofHom (MvPolynomial.map (algebraMap k k'))
  have h := congrArg (fun u : R ⟶ Γ(Aff k' n, ⊤) => u.hom φ)
    (Scheme.ΓSpecIso_inv_naturality f)
  simpa only [R, R', f, CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
    affBaseChange, polyPhase] using h.symm

set_option maxHeartbeats 600000 in
/-- `K0.phasePush` to the point commutes with affine base change. -/
theorem K0.phasePush_toPt_baseChangeAff (n : ℕ) (φ : MvPolynomial (Fin n) k)
    (a : K0 (ConsSet.univ k n) e) :
    K0.phasePush (ConsSet.univ k' n).toPt (MvPolynomial.map (algebraMap k k') φ)
        (K0.baseChangeAffAdd k' n a) =
      K0.baseChange k' (K0.phasePush (ConsSet.univ k n).toPt φ a) := by
  induction a using K0.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | neg x hx => simp only [map_neg, hx]
  | cls Y =>
    rw [K0.baseChangeAffAdd_cls, K0.phasePush_cls, K0.phasePush_cls, K0.baseChange_cls]
    let sp := Spec.map (CommRingCat.ofHom (algebraMap k k'))
    let d := (ConsSet.univ k n).dim
    let c := reducedPullbackCongrLeft Y.1.over sp
    apply K0.cls_iso
    refine ⟨c, ?_, ?_⟩
    · change c.hom ≫ (reducedPullbackSnd Y.1.Y.str sp ≫ inv (affStr k' 0)) =
        (Y.1.baseChangeAff k').map ≫ (ConsSet.univ k' n).toPt.hom
      rw [← Category.assoc, reducedPullbackCongrLeft_snd Y.1.over sp]
      have hpt : ((Y.1.baseChangeAff k').push (ConsSet.univ k' n).toPt).map =
          (Y.1.baseChangeAff k').Y.str ≫ inv (affStr k' 0) :=
        ((Y.1.baseChangeAff k').push (ConsSet.univ k' n).toPt).pt_map_eq_str_comp_inv
      exact hpt.symm
    · let fY : reducedPullback Y.1.Y.str sp ⟶ Y.1.Y.X := reducedPullbackFst Y.1.Y.str sp
      let fM : reducedPullback (Y.1.map ≫ affStr k d) sp ⟶ Y.1.Y.X :=
        reducedPullbackFst (Y.1.map ≫ affStr k d) sp
      let m' : reducedPullback (Y.1.map ≫ affStr k d) sp ⟶ Aff k' n :=
        (Y.1.baseChangeAff k').map
      let m : Y.1.Y.X ⟶ Aff k n := Y.1.map
      change c.hom.appTop.hom (fY.appTop.hom (Y.1.phase + m.appTop.hom (polyPhase φ))) =
        fM.appTop.hom Y.1.phase +
          m'.appTop.hom (polyPhase (MvPolynomial.map (algebraMap k k') φ))
      have hcf : c.hom ≫ fY = fM := reducedPullbackCongrLeft_fst Y.1.over sp
      have hmb : m' ≫ affBaseChange (k := k) k' n = fM ≫ m := Y.1.baseChangeAff_map_base k'
      have h1 : fY.appTop.hom (Y.1.phase + m.appTop.hom (polyPhase φ)) =
          fY.appTop.hom Y.1.phase + fY.appTop.hom (m.appTop.hom (polyPhase φ)) :=
        map_add fY.appTop.hom _ _
      have h2 : c.hom.appTop.hom (fY.appTop.hom Y.1.phase + fY.appTop.hom (m.appTop.hom (polyPhase φ))) =
          c.hom.appTop.hom (fY.appTop.hom Y.1.phase) +
            c.hom.appTop.hom (fY.appTop.hom (m.appTop.hom (polyPhase φ))) :=
        map_add c.hom.appTop.hom _ _
      have h3 : c.hom.appTop.hom (fY.appTop.hom Y.1.phase) = fM.appTop.hom Y.1.phase :=
        (appTop_comp_apply' c.hom fY Y.1.phase).trans (congrArg (fun u => u.appTop.hom Y.1.phase) hcf)
      have h4 : c.hom.appTop.hom (fY.appTop.hom (m.appTop.hom (polyPhase φ))) =
          m'.appTop.hom (polyPhase (MvPolynomial.map (algebraMap k k') φ)) :=
        (appTop_comp_apply' c.hom fY (m.appTop.hom (polyPhase φ))).trans <|
        (congrArg (fun u => u.appTop.hom (m.appTop.hom (polyPhase φ))) hcf).trans <|
        (appTop_comp_apply' fM m (polyPhase φ)).trans <|
        (congrArg (fun u => u.appTop.hom (polyPhase φ)) hmb.symm).trans <|
        (appTop_comp_apply' m' (affBaseChange (k := k) k' n) (polyPhase φ)).symm.trans <|
        congrArg m'.appTop.hom (affBaseChange_appTop_polyPhase k' φ)
      exact (congrArg c.hom.appTop.hom h1).trans (h2.trans (congrArg₂ (· + ·) h3 h4))

/-- `KR.phasePush` to the point commutes with affine base change. -/
theorem KR.phasePush_toPt_baseChangeAff (n : ℕ) (φ : MvPolynomial (Fin n) k)
    (x : KR (K0 (ConsSet.univ k n) e)) :
    KR.phasePush (ConsSet.univ k' n).toPt (MvPolynomial.map (algebraMap k k') φ)
        (KR.map (K0.baseChangeAffAlg k' n) x) =
      KR.baseChangePt k' (KR.phasePush (ConsSet.univ k n).toPt φ x) := by
  obtain ⟨r, s, a, _, rfl⟩ := KRm.exists_decomp x
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change KRm.map (K0.phasePushLin _ _) (KRm.map (K0.baseChangeAffAlg k' n).toLinearMap (KRm.of _ (a i))) =
    KRm.map (K0.baseChangeAlg k').toLinearMap (KRm.map (K0.phasePushLin _ _) (KRm.of _ (a i)))
  simp only [KRm.map_of]
  exact congrArg (KRm.of (i - r)) (K0.phasePush_toPt_baseChangeAff k' n φ (a i))

end BaseChangeAffAux

/-! ### Restriction of a `LaurentSetting` along a field extension -/

section RestrictSetting

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] [CharZero (DiamondIntegral.Section2.VF M)]

open CoefficientLoci (mapLaurentCoeffs mapLaurentCoeffs_single)
open DiamondIntegral.Section5 (vfFieldSubstructure vfFieldSubstructureBase)

private theorem mapLaurent_laurentT {E F : Type} [Field E] [Field F] (f : E →+* F) :
    mapLaurentCoeffs f (laurentT E) = laurentT F := by
  rw [laurentT, mapLaurentCoeffs_single, map_one]

omit [CharZero (DiamondIntegral.Section2.VF M)] in
private theorem isHenselian_laurentSub {E : Type} [Field E]
    (hc : CanonicalStructure.IsCanonical (M := M)) (f : LaurentSeries E →+* VFType (M := M))
    (hf : ∀ a b, ambientValuation (f a) ≤ ambientValuation (f b) ↔
      laurentValuation E a ≤ laurentValuation E b) :
    IsHenselian (vfFieldSubstructure hc f.fieldRange) := by
  let B := vfFieldSubstructureBase hc f.fieldRange
  let := laurentValuation_henselian E
  refine isHenselian_of_valuedFieldImage (laurentValuation E) f _ (fun x => (B.mem_iff x).symm)
    ?_ hf ⟨laurentT E, HahnSeries.single_ne_zero one_ne_zero, (laurentValuation_lt_one E).ne⟩
  intro x hx hrv
  obtain ⟨a, ha⟩ := B.rv_lift x hx hrv
  exact ⟨a.val.val, (B.mem_iff _).mp a.property, a.val.property, ha⟩

omit [CharZero (DiamondIntegral.Section2.VF M)] in
private theorem uniformizer_lt_one {E : Type} [Field E]
    (f : LaurentSeries E →+* VFType (M := M))
    (hf : ∀ a b, ambientValuation (f a) ≤ ambientValuation (f b) ↔
      laurentValuation E a ≤ laurentValuation E b) :
    ambientValuation (f (laurentT E)) < 1 := by
  have h := (hf 1 (laurentT E)).not
  rw [map_one, map_one, map_one, not_le, not_le] at h
  exact h.mpr (laurentValuation_lt_one E)

/-- Given a Laurent setting over `F'` and a subfield `F ⊆ F'`, restrict the setting to `F`. -/
def LaurentSetting.restrictSetting {F F' : Type} [Field F] [CharZero F] [Field F'] [CharZero F']
    [Algebra F F'] (L' : LaurentSetting F' M) : LaurentSetting F M := by
  letI : Algebra F (AlgebraicClosure F') :=
    ((algebraMap F' (AlgebraicClosure F')).comp (algebraMap F F')).toAlgebra
  let φ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F' := IsAlgClosed.lift
  let ι : LaurentSeries F →+* VFType (M := M) :=
    L'.ι.comp (mapLaurentCoeffs (algebraMap F F'))
  let ι' : LaurentSeries (AlgebraicClosure F) →+* VFType (M := M) :=
    L'.ι'.comp (mapLaurentCoeffs φ.toRingHom)
  have ht' : ambientValuation (L'.ι' (laurentT (AlgebraicClosure F'))) < 1 := by
    have ht := L'.ext (laurentT F')
    change L'.ι' (mapLaurentCoeffs (algebraMap F' (AlgebraicClosure F')) (laurentT F')) =
      L'.ι (laurentT F') at ht
    rw [mapLaurent_laurentT] at ht
    rw [ht]
    exact L'.ambientValuation_t_lt_one
  have hL'_val : ∀ a b : LaurentSeries F',
      ambientValuation (L'.ι a) ≤ ambientValuation (L'.ι b) ↔
        laurentValuation F' a ≤ laurentValuation F' b :=
    (laurentValuation_comparison_iff L'.ι ambientValuation L'.ambientValuation_t_lt_one).mpr L'.val_ι
  have hL'_val' : ∀ a b : LaurentSeries (AlgebraicClosure F'),
      ambientValuation (L'.ι' a) ≤ ambientValuation (L'.ι' b) ↔
        laurentValuation (AlgebraicClosure F') a ≤ laurentValuation (AlgebraicClosure F') b :=
    (laurentValuation_comparison_iff L'.ι' ambientValuation ht').mpr L'.val_ι'
  have hι (a b : LaurentSeries F) :
      ambientValuation (ι a) ≤ ambientValuation (ι b) ↔
        laurentValuation F a ≤ laurentValuation F b := by
    refine (hL'_val _ _).trans ?_
    change laurentValuation F' (a.map (algebraMap F F')) ≤
        laurentValuation F' (b.map (algebraMap F F')) ↔ _
    rw [laurentValuation_map, laurentValuation_map]
  have hι' (a b : LaurentSeries (AlgebraicClosure F)) :
      ambientValuation (ι' a) ≤ ambientValuation (ι' b) ↔
        laurentValuation (AlgebraicClosure F) a ≤ laurentValuation (AlgebraicClosure F) b := by
    refine (hL'_val' _ _).trans ?_
    change laurentValuation (AlgebraicClosure F') (a.map φ.toRingHom) ≤
        laurentValuation (AlgebraicClosure F') (b.map φ.toRingHom) ↔ _
    rw [laurentValuation_map, laurentValuation_map]
  have hext (a : LaurentSeries F) : ι' (a.map (algebraMap F (AlgebraicClosure F))) = ι a := by
    have hser : mapLaurentCoeffs φ.toRingHom (a.map (algebraMap F (AlgebraicClosure F))) =
        (a.map (algebraMap F F')).map (algebraMap F' (AlgebraicClosure F')) := by
      apply HahnSeries.ext
      funext n
      change φ (algebraMap F (AlgebraicClosure F) (a.coeff n)) =
        algebraMap F' (AlgebraicClosure F') (algebraMap F F' (a.coeff n))
      exact φ.commutes (a.coeff n)
    change L'.ι' (mapLaurentCoeffs φ.toRingHom (a.map (algebraMap F (AlgebraicClosure F)))) = _
    rw [hser]
    exact L'.ext (a.map (algebraMap F F'))
  let N := vfFieldSubstructure L'.hc ι.fieldRange
  let N' := vfFieldSubstructure L'.hc ι'.fieldRange
  have hN := isHenselian_laurentSub L'.hc ι hι
  have hN' := isHenselian_laurentSub L'.hc ι' hι'
  have hNvf (x : VFType (M := M)) : x.val ∈ N ↔ x ∈ Set.range ι :=
    ((vfFieldSubstructureBase L'.hc ι.fieldRange).mem_iff x).symm
  have hN'vf (x : VFType (M := M)) : x.val ∈ N' ↔ x ∈ Set.range ι' :=
    ((vfFieldSubstructureBase L'.hc ι'.fieldRange).mem_iff x).symm
  have hNle : N ≤ L'.S.base := by
    intro x hx
    rcases TypedModelMap.sort_cover x with hvf | hrv
    · obtain ⟨a, ha⟩ := (hNvf ⟨x, hvf⟩).mp hx
      exact (L'.base_vf ⟨x, hvf⟩).mpr ⟨a.map (algebraMap F F'), ha⟩
    · obtain ⟨a, ha, hvf, rfl⟩ := hN.vfGenerated x hx hrv
      obtain ⟨b, hb⟩ := (hNvf ⟨a, hvf⟩).mp ha
      exact L'.S.base.fun_mem Fn.rvMap ![a] (fun i => by
        rw [Fin.eq_zero i]
        exact (L'.base_vf ⟨a, hvf⟩).mpr ⟨b.map (algebraMap F F'), hb⟩)
  have hsmall : Cardinal.mk N < L'.S.κ :=
    (Cardinal.mk_le_of_injective
      (f := fun x : N => (⟨x.1, hNle x.2⟩ : L'.S.base))
      (fun _ _ h => Subtype.ext (congrArg (fun z : L'.S.base => z.1) h))).trans_lt L'.S.small
  let S := PaperBase.ofHenselian L'.hc L'.S.model00 L'.S.κ L'.S.uncountable L'.S.saturated
    L'.S.homogeneous N hsmall hN
  exact
    { hc := L'.hc
      S := S
      henselian := hN
      ι := ι
      base_vf := hNvf
      val_ι := (laurentValuation_comparison_iff ι ambientValuation
        (uniformizer_lt_one ι hι)).mp hι
      S' := N'
      henselian' := hN'
      ι' := ι'
      ext := hext
      base'_vf := hN'vf
      val_ι' := (laurentValuation_comparison_iff ι' ambientValuation
        (uniformizer_lt_one ι' hι')).mp hι' }

/-- A Laurent setting over `F'` is an extension of its restriction to a subfield `F ⊆ F'`. -/
def LaurentSetting.restrictExt {F F' : Type} [Field F] [CharZero F] [Field F'] [CharZero F']
    [Algebra F F'] (L' : LaurentSetting F' M) : (L'.restrictSetting (F := F)).Ext F' where
  LF := L'
  comp := fun _ => rfl
  base_le := by
    intro x hx
    rcases TypedModelMap.sort_cover x with hvf | hrv
    · obtain ⟨a, ha⟩ := ((L'.restrictSetting (F := F)).base_vf ⟨x, hvf⟩).mp hx
      exact (L'.base_vf ⟨x, hvf⟩).mpr ⟨a.map (algebraMap F F'), ha⟩
    · obtain ⟨a, ha, hvf, rfl⟩ := (L'.restrictSetting (F := F)).henselian.vfGenerated x hx hrv
      obtain ⟨b, hb⟩ := ((L'.restrictSetting (F := F)).base_vf ⟨a, hvf⟩).mp ha
      exact L'.S.base.fun_mem Fn.rvMap ![a] (fun i => by
        rw [Fin.eq_zero i]
        exact (L'.base_vf ⟨a, hvf⟩).mpr ⟨b.map (algebraMap F F'), hb⟩)

/-- Given a commuting square of field extensions `k → k' → F'` and `k → F → F'` with `E : L.Ext k'`
and `E' : E.LF.Ext F'`, the restriction of `E'.LF` to `F` is an extension of `L`. -/
def LaurentSetting.extOfRestrict {k k' F F' : Type} [Field k] [CharZero k] [Field k'] [CharZero k']
    [Algebra k k'] [Field F] [CharZero F] [Algebra k F] [Field F'] [CharZero F']
    [Algebra k' F'] [Algebra F F']
    {L : LaurentSetting k M} (E : L.Ext k') (E' : E.LF.Ext F')
    (hcomm : ∀ c : k, algebraMap F F' (algebraMap k F c) = algebraMap k' F' (algebraMap k k' c)) :
    L.Ext F where
  LF := E'.LF.restrictSetting (F := F)
  comp := by
    intro a
    change E'.LF.ι (mapLaurentCoeffs (algebraMap F F') (a.map (algebraMap k F))) = L.ι a
    have hser : mapLaurentCoeffs (algebraMap F F') (a.map (algebraMap k F)) =
        (a.map (algebraMap k k')).map (algebraMap k' F') := by
      apply HahnSeries.ext
      funext n
      exact hcomm (a.coeff n)
    rw [hser, E'.comp, E.comp]
  base_le := by
    have hcomp : ∀ a : LaurentSeries k,
        (E'.LF.restrictSetting (F := F)).ι (a.map (algebraMap k F)) = L.ι a := by
      intro a
      change E'.LF.ι (mapLaurentCoeffs (algebraMap F F') (a.map (algebraMap k F))) = L.ι a
      have hser : mapLaurentCoeffs (algebraMap F F') (a.map (algebraMap k F)) =
          (a.map (algebraMap k k')).map (algebraMap k' F') := by
        apply HahnSeries.ext
        funext n
        exact hcomm (a.coeff n)
      rw [hser, E'.comp, E.comp]
    have hVFle (x : VFType (M := M)) (hx : x.val ∈ L.S.base) :
        x.val ∈ (E'.LF.restrictSetting (F := F)).S.base := by
      obtain ⟨a, rfl⟩ := (L.base_vf x).mp hx
      exact ((E'.LF.restrictSetting (F := F)).base_vf _).mpr ⟨a.map (algebraMap k F), hcomp a⟩
    intro x hx
    rcases TypedModelMap.sort_cover x with hvf | hrv
    · exact hVFle ⟨x, hvf⟩ hx
    · obtain ⟨a, ha, hvf, rfl⟩ := L.henselian.vfGenerated x hx hrv
      exact (E'.LF.restrictSetting (F := F)).S.base.fun_mem Fn.rvMap ![a] (fun i => by
        rw [Fin.eq_zero i]
        exact hVFle ⟨a, hvf⟩ ha)

/-- The residue field map induced by `affBaseChange k' n` at a point `q` of `𝔸^n_{k'}` maps the
evaluation of a polynomial at the image point `p` to the evaluation of the base-changed polynomial
at `q`. -/
theorem affBaseChange_Γevaluation {k k' : Type} [Field k] [Field k'] [Algebra k k']
    (n : ℕ) (q : Aff k' n) (f : MvPolynomial (Fin n) k) :
    ((affBaseChange (k := k) k' n).residueFieldMap q).hom
        (((Aff k n).Γevaluation (affBaseChange (k := k) k' n q)).hom
          ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) k))).inv.hom f)) =
      ((Aff k' n).Γevaluation q).hom
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) k'))).inv.hom
          (MvPolynomial.map (algebraMap k k') f)) := by
  rw [Scheme.Γevaluation_naturality_apply]
  exact congrArg ((Aff k' n).Γevaluation q).hom (affBaseChange_appTop_polyPhase k' f)

/-- For a point `q` of `𝔸^n_{k'}` with image `p` in `𝔸^n_k`, the square of field homomorphisms
`k → k' → κ(q)` and `k → κ(p) → κ(q)` commutes. -/
theorem affBaseChange_resField_comm {k k' : Type} [Field k] [Field k'] [Algebra k k']
    (n : ℕ) (q : Aff k' n) (c : k) :
    letI : Algebra (ResField n (affBaseChange (k := k) k' n q)) (ResField n q) :=
      ((affBaseChange (k := k) k' n).residueFieldMap q).hom.toAlgebra
    algebraMap (ResField n (affBaseChange (k := k) k' n q)) (ResField n q)
        (algebraMap k (ResField n (affBaseChange (k := k) k' n q)) c) =
      algebraMap k' (ResField n q) (algebraMap k k' c) := by
  change ((affBaseChange (k := k) k' n).residueFieldMap q).hom
      (((Aff k n).Γevaluation (affBaseChange (k := k) k' n q)).hom
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) k))).inv.hom
          (algebraMap k (MvPolynomial (Fin n) k) c))) =
    ((Aff k' n).Γevaluation q).hom
      ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) k'))).inv.hom
        (algebraMap k' (MvPolynomial (Fin n) k') (algebraMap k k' c)))
  simpa only [MvPolynomial.algebraMap_eq, MvPolynomial.map_C] using
    affBaseChange_Γevaluation n q (MvPolynomial.C c)

omit [CharZero (DiamondIntegral.Section2.VF M)] in
/-- Under restriction of an extension `E'` of `E.LF` at a point `q` of `𝔸^n_{k'}` to the residue
field of its image `p` in `𝔸^n_k`, the associated Laurent-polynomial tuples coincide. -/
theorem LaurentSetting.pointTuple_restrict_eq {k k' : Type} [Field k] [CharZero k]
    [Field k'] [CharZero k'] [Algebra k k'] {L : LaurentSetting k M}
    (E : L.Ext k') {m : ℕ} (B : Box m) (q : Aff k' B.dim)
    (E' : E.LF.Ext (ResField B.dim q)) :
    let p := affBaseChange (k := k) k' B.dim q
    letI : Algebra (ResField B.dim p) (ResField B.dim q) :=
      ((affBaseChange (k := k) k' B.dim).residueFieldMap q).hom.toAlgebra
    pointTuple p (LaurentSetting.extOfRestrict E E' (affBaseChange_resField_comm B.dim q)) =
      pointTuple q E' := by
  let p := affBaseChange (k := k) k' B.dim q
  let _ : Algebra (ResField B.dim p) (ResField B.dim q) :=
    ((affBaseChange (k := k) k' B.dim).residueFieldMap q).hom.toAlgebra
  funext i
  change E'.LF.ι (mapLaurentCoeffs (algebraMap (ResField B.dim p) (ResField B.dim q))
      (∑ j : Fin (B.hi i - B.lo i).toNat, HahnSeries.single (B.lo i + (j : ℤ))
        (((Aff k B.dim).Γevaluation p).hom
          ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin B.dim) k))).inv.hom
            (MvPolynomial.X (B.idx i j)))))) =
    E'.LF.ι (∑ j : Fin (B.hi i - B.lo i).toNat, HahnSeries.single (B.lo i + (j : ℤ))
      (((Aff k' B.dim).Γevaluation q).hom
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin B.dim) k'))).inv.hom
          (MvPolynomial.X (B.idx i j)))))
  congr 1
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mapLaurentCoeffs_single]
  congr 1
  change ((affBaseChange (k := k) k' B.dim).residueFieldMap q).hom
      (((Aff k B.dim).Γevaluation p).hom
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin B.dim) k))).inv.hom
          (MvPolynomial.X (B.idx i j)))) = _
  simpa only [MvPolynomial.map_X] using
    affBaseChange_Γevaluation B.dim q (MvPolynomial.X (B.idx i j))

/-- **Proposition 4.7 (2) on `KRC`.** For a field extension `k ⊆ k'` and `K_{k'} = k'((t))`
embedded over `K`, `μ_{K_{k'}}(x) = (μ_K(x))_{k'}` for `x ∈ KRC_K`. -/
theorem LaurentSetting.muKRC_baseChange {k k' : Type} [Field k] [CharZero k]
    [Field k'] [CharZero k'] [Algebra k k'] (L : LaurentSetting k M) (E : L.Ext k')
    (x : L.KRCK) :
    E.LF.muKRC (Bounded.baseChangeKRC L.hc (ModelValueGroup M) E.base_le x) =
      KR.baseChangePt k' (L.muKRC x) := by
  obtain ⟨y, rfl⟩ := Bounded.dehom_surjective _ x
  have hle : (L.S.base : Set M) ⊆ (E.LF.S.base : Set M) := E.base_le
  change E.LF.muKRC (Bounded.baseChangeKRC L.hc (ModelValueGroup M) hle
      (Bounded.toKRC L.hc (ModelValueGroup M) (L.S.base : Set M) y)) =
    KR.baseChangePt k' (L.muKRC (Bounded.toKRC L.hc (ModelValueGroup M) (L.S.base : Set M) y))
  rw [Bounded.baseChangeKRC_toKRC, E.LF.muKRC_toKRC, L.muKRC_toKRC]
  exact L.proposition_4_7_2 k' E y

end RestrictSetting

end SpecializingHK.PaperIII.Section4

end
