import SpecializingHK.PaperIII.Section4.BaseChangeK
import SpecializingHK.PaperIII.Section4.RelClassAux1

/-!
# Auxiliary scheme and Grothendieck-ring lemmas for `Exp.lean`

Pure algebraic-geometry and Grothendieck-ring results used in the construction of `μ^exp_K` and
Theorem 4.11:

* `K0.phasePushRel`, `K0.phasePushAux`, `K0.phasePushAux_L_mul`, `K0.phasePushLin_map_smul`,
  `K0.phasePushLinAux`, `KR.phasePushAux`: well-definedness and `ℤ[X]`-linearity of the phase
  push-forward `[Y → D, g] ↦ [Y → D', g + φ ∘ ρ]`, together with its composition with push-forward,
  its agreement with `KR.toExp` at phase `0`, and its value on `1` with constant phase.
* `univVar`, `K0.pull_univ_cls`, `K0.pull_iso_eq_push`, `KR.pull_iso_eq_push`: explicit description
  of pull-back to an affine space `𝔸^m_k`, and equality of pull-back with push-forward along an
  inverse isomorphism.
* `K0.fibre_pull_univ`, `KR.fibre_pull_univ`: compatibility of fibres with pull-back to an affine
  space via field base change along `residueFieldMap`.
* `K0.phasePushAux_pull_castSucc_eq_zero`, `KR.phasePushAux_pull_castSucc_eq_zero`,
  `KR.phasePushAux_pull_rename_eq_zero`: vanishing of the phase push-forward on classes pulled back
  along a coordinate projection forgetting the phase coordinate (used for `fn^b(VF/𝒪)`).
* `fstAffHom`, `sndAffHom`, `addAffHom`, `subAffHom`, `shearAffHom`, `shearInvAffHom`, and
  `KR.phasePushAux_push_addAffHom_mul`: multiplicativity of the phase push-forward under external
  product followed by addition of coefficient vectors.
* `ptHom`, `K0.fibre_push_ptHom_eq`, `K0.fibre_push_ptHom_ne`, `KR.fibre_push_ptHom_eq`,
  `KR.fibre_push_ptHom_ne`, `KR.phasePushAux_push_ptHom`: push-forward along a `k`-rational point
  `Spec k → 𝔸^m_k`, its fibres and its image under `phasePush`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Polynomial TensorProduct
open DiamondIntegral.Section5

namespace SpecializingHK.PaperIII.Section4

attribute [local instance] reducedLocallyClosedScheme_isReduced
  reducedLocallyClosedInclusion_isImmersion
  reducedPullback_isReduced
  schemeReduction_isReduced
  schemeReductionMap_isClosedImmersion

/-! ### Phase push-forward: relations, linearity, and functoriality -/

section PhasePushAux

variable {k : Type} [Field k] {e : Bool} {D D' : ConsSet k}

/-- Relation invariance for the phase push-forward `[Y → D, g] ↦ [Y → D', g + φ ∘ ρ]`. -/
theorem K0.phasePushRel (π : ConsSet.Hom D D') (φ : MvPolynomial (Fin D.dim) k)
    (r : FreeAbelianGroup (Adm D e)) (hr : K0Rel D e r) :
    FreeAbelianGroup.lift (fun Y : Adm D e =>
      K0.cls ({ Y.1.push π with
        phase := Y.1.phase + (Y.1.map.appTop).hom (polyPhase φ) } : RelVar D').admExp) r = 0 := by
  cases hr with
  | iso Y Y' f =>
    rw [map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
    exact K0.cls_iso _ _
      ⟨f.iso,
        by
          change f.iso.hom ≫ (Y'.1.map ≫ π.hom) = Y.1.map ≫ π.hom
          rw [← Category.assoc, f.over],
        by
          change (f.iso.hom.appTop).hom (Y'.1.phase + (Y'.1.map.appTop).hom (polyPhase φ)) =
            Y.1.phase + (Y.1.map.appTop).hom (polyPhase φ)
          calc (f.iso.hom.appTop).hom (Y'.1.phase + (Y'.1.map.appTop).hom (polyPhase φ))
              = (f.iso.hom.appTop).hom Y'.1.phase +
                  (f.iso.hom.appTop).hom ((Y'.1.map.appTop).hom (polyPhase φ)) :=
                (f.iso.hom.appTop).hom.map_add _ _
            _ = Y.1.phase + ((f.iso.hom ≫ Y'.1.map).appTop).hom (polyPhase φ) :=
                congrArg₂ (· + ·) f.phase (appTop_comp_apply' f.iso.hom Y'.1.map (polyPhase φ))
            _ = Y.1.phase + (Y.1.map.appTop).hom (polyPhase φ) :=
                congrArg (fun u => Y.1.phase + (u.appTop).hom (polyPhase φ)) f.over⟩
  | empty Y h =>
    rw [FreeAbelianGroup.lift_apply_of]
    exact K0.cls_empty _ h
  | scissor X Y Z c =>
    rw [map_sub, map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
      FreeAbelianGroup.lift_apply_of, sub_sub, sub_eq_zero]
    let X' : RelVar D' :=
      { X.1.push π with phase := X.1.phase + (X.1.map.appTop).hom (polyPhase φ) }
    let Y' : RelVar D' :=
      { Y.1.push π with phase := Y.1.phase + (Y.1.map.appTop).hom (polyPhase φ) }
    let Z' : RelVar D' :=
      { Z.1.push π with phase := Z.1.phase + (Z.1.map.appTop).hom (polyPhase φ) }
    let hi : RelVar.Hom Y' X' :=
      ⟨c.i.hom,
        by
          change c.i.hom ≫ (X.1.map ≫ π.hom) = Y.1.map ≫ π.hom
          rw [← Category.assoc, c.i.over],
        by
          change (c.i.hom.appTop).hom (X.1.phase + (X.1.map.appTop).hom (polyPhase φ)) =
            Y.1.phase + (Y.1.map.appTop).hom (polyPhase φ)
          calc (c.i.hom.appTop).hom (X.1.phase + (X.1.map.appTop).hom (polyPhase φ))
              = (c.i.hom.appTop).hom X.1.phase +
                  (c.i.hom.appTop).hom ((X.1.map.appTop).hom (polyPhase φ)) :=
                (c.i.hom.appTop).hom.map_add _ _
            _ = Y.1.phase + ((c.i.hom ≫ X.1.map).appTop).hom (polyPhase φ) :=
                congrArg₂ (· + ·) c.i.phase (appTop_comp_apply' c.i.hom X.1.map (polyPhase φ))
            _ = Y.1.phase + (Y.1.map.appTop).hom (polyPhase φ) :=
                congrArg (fun u => Y.1.phase + (u.appTop).hom (polyPhase φ)) c.i.over⟩
    let hj : RelVar.Hom Z' X' :=
      ⟨c.j.hom,
        by
          change c.j.hom ≫ (X.1.map ≫ π.hom) = Z.1.map ≫ π.hom
          rw [← Category.assoc, c.j.over],
        by
          change (c.j.hom.appTop).hom (X.1.phase + (X.1.map.appTop).hom (polyPhase φ)) =
            Z.1.phase + (Z.1.map.appTop).hom (polyPhase φ)
          calc (c.j.hom.appTop).hom (X.1.phase + (X.1.map.appTop).hom (polyPhase φ))
              = (c.j.hom.appTop).hom X.1.phase +
                  (c.j.hom.appTop).hom ((X.1.map.appTop).hom (polyPhase φ)) :=
                (c.j.hom.appTop).hom.map_add _ _
            _ = Z.1.phase + ((c.j.hom ≫ X.1.map).appTop).hom (polyPhase φ) :=
                congrArg₂ (· + ·) c.j.phase (appTop_comp_apply' c.j.hom X.1.map (polyPhase φ))
            _ = Z.1.phase + (Z.1.map.appTop).hom (polyPhase φ) :=
                congrArg (fun u => Z.1.phase + (u.appTop).hom (polyPhase φ)) c.j.over⟩
    exact K0.cls_scissor X'.admExp Y'.admExp Z'.admExp ⟨hi, hj, c.closed, c.open_, c.compl⟩
  | exp he Y =>
    rw [FreeAbelianGroup.lift_apply_of]
    let Y' : RelVar D' :=
      { Y.1.push π with phase := Y.1.phase + (Y.1.map.appTop).hom (polyPhase φ) }
    let S' : RelVar D' :=
      { Y.1.timesLine.push π with
          phase := Y.1.timesLine.phase + (Y.1.timesLine.map.appTop).hom (polyPhase φ) }
    let pr1 := reducedPullbackFst Y.1.Y.str (affStr k 1)
    let pr2 := reducedPullbackSnd Y.1.Y.str (affStr k 1)
    have hiso : RelVar.Iso S' Y'.timesLine :=
      ⟨CategoryTheory.Iso.refl _,
        by
          change 𝟙 S'.Y.X ≫ (pr1 ≫ (Y.1.map ≫ π.hom)) = (pr1 ≫ Y.1.map) ≫ π.hom
          rw [Category.id_comp, Category.assoc],
        by
          let X0 := reducedPullback Y.1.Y.str (affStr k 1)
          change ((𝟙 X0 : X0 ⟶ X0).appTop).hom
              ((pr1.appTop).hom (Y.1.phase + (Y.1.map.appTop).hom (polyPhase φ)) +
                (pr2.appTop).hom lineCoord) =
            ((pr1.appTop).hom Y.1.phase + (pr2.appTop).hom lineCoord) +
              ((pr1 ≫ Y.1.map).appTop).hom (polyPhase φ)
          have hid : ∀ a : Γ(X0, ⊤), ((𝟙 X0 : X0 ⟶ X0).appTop).hom a = a := fun a => by
            have h := Scheme.Hom.id_appTop (X := X0)
            exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) a
          calc ((𝟙 X0 : X0 ⟶ X0).appTop).hom
                ((pr1.appTop).hom (Y.1.phase + (Y.1.map.appTop).hom (polyPhase φ)) +
                  (pr2.appTop).hom lineCoord)
              = (pr1.appTop).hom (Y.1.phase + (Y.1.map.appTop).hom (polyPhase φ)) +
                  (pr2.appTop).hom lineCoord := hid _
            _ = ((pr1.appTop).hom Y.1.phase + (pr1.appTop).hom ((Y.1.map.appTop).hom (polyPhase φ))) +
                  (pr2.appTop).hom lineCoord :=
                congrArg (· + _) ((pr1.appTop).hom.map_add _ _)
            _ = ((pr1.appTop).hom Y.1.phase + ((pr1 ≫ Y.1.map).appTop).hom (polyPhase φ)) +
                  (pr2.appTop).hom lineCoord :=
                congrArg (fun a => ((pr1.appTop).hom Y.1.phase + a) + (pr2.appTop).hom lineCoord)
                  (appTop_comp_apply' pr1 Y.1.map (polyPhase φ))
            _ = ((pr1.appTop).hom Y.1.phase + (pr2.appTop).hom lineCoord) +
                  ((pr1 ≫ Y.1.map).appTop).hom (polyPhase φ) :=
                add_right_comm _ _ _⟩
    rw [K0.cls_iso S'.admExp ⟨Y'.timesLine, Or.inl rfl⟩ hiso]
    exact K0.cls_timesLine rfl Y'.admExp

/-- Auxiliary additive phase push-forward, definitionally equal to `K0.phasePush`. -/
def K0.phasePushAux (π : ConsSet.Hom D D') (φ : MvPolynomial (Fin D.dim) k) :
    K0 D e →+ K0ExpVar D' :=
  K0.lift (fun Y => K0.cls ({ Y.1.push π with
      phase := Y.1.phase + (Y.1.map.appTop).hom (polyPhase φ) } : RelVar D').admExp)
    (K0.phasePushRel π φ)

/-- Evaluation of `K0.phasePushAux` on a generator class. -/
theorem K0.phasePushAux_cls (π : ConsSet.Hom D D') (φ : MvPolynomial (Fin D.dim) k) (Y : Adm D e) :
    K0.phasePushAux π φ (K0.cls Y) = K0.cls ({ Y.1.push π with
      phase := Y.1.phase + (Y.1.map.appTop).hom (polyPhase φ) } : RelVar D').admExp :=
  K0.lift_cls _ _ Y

/-- Phase push-forward commutes with multiplication by `𝕃`. -/
theorem K0.phasePushAux_L_mul (π : ConsSet.Hom D D') (φ : MvPolynomial (Fin D.dim) k) (x : K0 D e) :
    K0.phasePushAux π φ (K0.L D e * x) = K0.L D' true * K0.phasePushAux π φ x := by
  induction x using K0.induction_on with
  | zero => simp
  | add a b ha hb => simp [mul_add, map_add, ha, hb]
  | neg a ha => simp [mul_neg, map_neg, ha]
  | cls Y =>
    rw [K0.L_mul_cls_adm, K0.phasePushAux_cls, K0.phasePushAux_cls, K0.L_mul_cls_adm]
    apply K0.cls_iso
    exact
      ⟨CategoryTheory.Iso.refl _,
        by
          change 𝟙 _ ≫ (reducedPullbackFst Y.1.Y.str (affStr k 1) ≫ (Y.1.map ≫ π.hom)) =
            (reducedPullbackFst Y.1.Y.str (affStr k 1) ≫ Y.1.map) ≫ π.hom
          rw [Category.id_comp, Category.assoc],
        by
          let pr1 := reducedPullbackFst Y.1.Y.str (affStr k 1)
          change ((𝟙 (reducedPullback Y.1.Y.str (affStr k 1)) :
              reducedPullback Y.1.Y.str (affStr k 1) ⟶
                reducedPullback Y.1.Y.str (affStr k 1)).appTop).hom
              ((pr1.appTop).hom (Y.1.phase + (Y.1.map.appTop).hom (polyPhase φ))) =
            (pr1.appTop).hom Y.1.phase + ((pr1 ≫ Y.1.map).appTop).hom (polyPhase φ)
          calc ((𝟙 (reducedPullback Y.1.Y.str (affStr k 1)) :
                reducedPullback Y.1.Y.str (affStr k 1) ⟶
                  reducedPullback Y.1.Y.str (affStr k 1)).appTop).hom
                ((pr1.appTop).hom (Y.1.phase + (Y.1.map.appTop).hom (polyPhase φ)))
              = (pr1.appTop).hom (Y.1.phase + (Y.1.map.appTop).hom (polyPhase φ)) := by
                rw [Scheme.Hom.id_appTop, CommRingCat.hom_id, RingHom.id_apply]
            _ = (pr1.appTop).hom Y.1.phase + (pr1.appTop).hom ((Y.1.map.appTop).hom (polyPhase φ)) :=
                (pr1.appTop).hom.map_add _ _
            _ = (pr1.appTop).hom Y.1.phase + ((pr1 ≫ Y.1.map).appTop).hom (polyPhase φ) :=
                congrArg (_ + ·) (appTop_comp_apply' pr1 Y.1.map (polyPhase φ))⟩

/-- `ℤ[X]`-linearity of `K0.phasePushAux`. -/
theorem K0.phasePushLin_map_smul (π : ConsSet.Hom D D') (φ : MvPolynomial (Fin D.dim) k)
    (p : ℤ[X]) (x : K0 D e) :
    K0.phasePushAux π φ (p • x) = p • K0.phasePushAux π φ x := by
  have hX (y : K0 D e) :
      K0.phasePushAux π φ ((X : ℤ[X]) • y) = (X : ℤ[X]) • K0.phasePushAux π φ y := by
    simpa only [Algebra.smul_def, K0.algebraMap_X] using K0.phasePushAux_L_mul π φ y
  induction p using Polynomial.induction_on generalizing x with
  | C n =>
    rw [← Polynomial.algebraMap_eq, eq_intCast, Int.cast_smul_eq_zsmul,
      Int.cast_smul_eq_zsmul, map_zsmul]
  | add p q hp hq => simp only [add_smul, map_add, hp, hq]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, mul_smul, ih, hX]
    simp only [mul_smul]

/-- Auxiliary `ℤ[X]`-linear phase push-forward, definitionally equal to `K0.phasePushLin`. -/
def K0.phasePushLinAux (π : ConsSet.Hom D D') (φ : MvPolynomial (Fin D.dim) k) :
    K0 D e →ₗ[ℤ[X]] K0ExpVar D' :=
  { K0.phasePushAux π φ with map_smul' := K0.phasePushLin_map_smul π φ }

/-- Auxiliary phase push-forward on `KR`, definitionally equal to `KR.phasePush`. -/
def KR.phasePushAux (π : ConsSet.Hom D D') (φ : MvPolynomial (Fin D.dim) k) :
    KR (K0 D e) →ₗ[ℤ[X]] KExp D' :=
  KRm.map (K0.phasePushLinAux π φ)

/-- `KR.phasePushAux` commutes with `Kι a * KL q`. -/
theorem KR.phasePushAux_mul_L (π : ConsSet.Hom D D') (φ : MvPolynomial (Fin D.dim) k)
    (a : K0 D e) (q : ℚ) :
    KR.phasePushAux π φ (Kι D e a * KL D e q) =
      Kι D' true (K0.phasePushAux π φ a) * KL D' true q := by
  rw [KR.ι_mul_L, KR.ι_mul_L, KR.phasePushAux, KRm.map_of]
  rfl

/-- `KR.phasePushAux` commutes with `Kι`. -/
theorem KR.phasePushAux_ι (π : ConsSet.Hom D D') (φ : MvPolynomial (Fin D.dim) k) (a : K0 D e) :
    KR.phasePushAux π φ (Kι D e a) = Kι D' true (K0.phasePushAux π φ a) := by
  have h := KR.phasePushAux_mul_L π φ a 0
  simpa only [KR.L_zero_eq_one, mul_one] using h

/-- `KR.phasePushAux` commutes with left multiplication by `KL q`. -/
theorem KR.phasePushAux_L_mul (π : ConsSet.Hom D D') (φ : MvPolynomial (Fin D.dim) k)
    (q : ℚ) (x : KR (K0 D e)) :
    KR.phasePushAux π φ (KL D e q * x) = KL D' true q * KR.phasePushAux π φ x := by
  refine TensorProduct.inductionOn x ?_ (fun x y hx hy => by simp [mul_add, map_add, hx, hy])
  intro l a
  change KR.phasePushAux π φ ((Lam.L q ⊗ₜ[ℤ[X]] (1 : K0 D e)) * (l ⊗ₜ[ℤ[X]] a)) =
    (Lam.L q ⊗ₜ[ℤ[X]] (1 : K0ExpVar D')) * KR.phasePushAux π φ (l ⊗ₜ[ℤ[X]] a)
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  simp only [KR.phasePushAux, KRm.map, LinearMap.lTensor_tmul]
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- Composition of `K0.phasePushAux` with `K0.push` along a morphism given by `Spec.map ψ`. -/
theorem K0.phasePushAux_push {D₁ : ConsSet k} (σ : ConsSet.Hom D₁ D) (π : ConsSet.Hom D D')
    (ψ : MvPolynomial (Fin D.dim) k →+* MvPolynomial (Fin D₁.dim) k)
    (hσ : σ.hom = Spec.map (CommRingCat.ofHom ψ)) (φ : MvPolynomial (Fin D.dim) k) (x : K0 D₁ e) :
    K0.phasePushAux π φ (K0.push σ x) = K0.phasePushAux (σ.comp π) (ψ φ) x := by
  induction x using K0.induction_on with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | neg a ha => simp [map_neg, ha]
  | cls Y =>
    rw [K0.push_cls, K0.phasePushAux_cls, K0.phasePushAux_cls]
    apply K0.cls_iso
    exact
      ⟨CategoryTheory.Iso.refl _,
        by
          change 𝟙 _ ≫ (Y.1.map ≫ (σ.hom ≫ π.hom)) = (Y.1.map ≫ σ.hom) ≫ π.hom
          rw [Category.id_comp, Category.assoc],
        by
          change ((𝟙 Y.1.Y.X : Y.1.Y.X ⟶ Y.1.Y.X).appTop).hom
              (Y.1.phase + (Y.1.map.appTop).hom (polyPhase (ψ φ))) =
            Y.1.phase + (((Y.1.map ≫ σ.hom).appTop).hom (polyPhase φ))
          rw [Scheme.Hom.id_appTop, CommRingCat.hom_id, RingHom.id_apply, ← appTop_comp_apply',
            hσ]
          exact congrArg (fun s => Y.1.phase + (Y.1.map.appTop).hom s)
            (specMap_appTop_polyGlobal ψ φ).symm⟩

/-- Composition of `KR.phasePushAux` with `KR.push` along a morphism given by `Spec.map ψ`. -/
theorem KR.phasePushAux_push {D₁ : ConsSet k} (σ : ConsSet.Hom D₁ D) (π : ConsSet.Hom D D')
    (ψ : MvPolynomial (Fin D.dim) k →+* MvPolynomial (Fin D₁.dim) k)
    (hσ : σ.hom = Spec.map (CommRingCat.ofHom ψ)) (φ : MvPolynomial (Fin D.dim) k)
    (x : KR (K0 D₁ e)) :
    KR.phasePushAux π φ (KR.push σ x) = KR.phasePushAux (σ.comp π) (ψ φ) x := by
  refine TensorProduct.inductionOn x ?_ (fun a b ha hb => by simp [map_add, ha, hb])
  intro l a
  simp only [KR.phasePushAux, KR.push, KRm.map, LinearMap.lTensor_tmul]
  congr 1
  exact K0.phasePushAux_push σ π ψ hσ φ a

/-- On `K0Var (ConsSet.pt k)`, phase push-forward to the point with phase `0` is `K0.toExp`. -/
theorem K0.phasePushAux_toPt_zero (x : K0Var (ConsSet.pt k)) :
    K0.phasePushAux (ConsSet.pt k).toPt 0 x = K0.toExp (ConsSet.pt k) x := by
  induction x using K0.induction_on with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | neg a ha => simp [map_neg, ha]
  | cls Y =>
    rw [K0.phasePushAux_cls, K0.toExp_cls]
    apply K0.cls_iso
    exact
      ⟨CategoryTheory.Iso.refl _,
        by
          change 𝟙 _ ≫ Y.1.map = Y.1.map ≫ (ConsSet.pt k).toPt.hom
          rw [Category.id_comp, ← ConsSet.Hom.eq_toPt (ConsSet.Hom.id (ConsSet.pt k))]
          exact (Category.comp_id _).symm,
        by
          change ((𝟙 Y.1.Y.X : Y.1.Y.X ⟶ Y.1.Y.X).appTop).hom Y.1.phase =
            Y.1.phase + (Y.1.map.appTop).hom (polyPhase 0)
          rw [Scheme.Hom.id_appTop, CommRingCat.hom_id, RingHom.id_apply, polyPhase, map_zero,
            map_zero, add_zero]⟩

/-- On `KVarPt k`, phase push-forward to the point with phase `0` is `KR.toExp`. -/
theorem KR.phasePushAux_toPt_zero (x : KVarPt k) :
    KR.phasePushAux (ConsSet.pt k).toPt 0 x = KR.toExp (ConsSet.pt k) x := by
  refine TensorProduct.inductionOn x ?_ (fun a b ha hb => by simp [map_add, ha, hb])
  intro l a
  change l ⊗ₜ[ℤ[X]] K0.phasePushAux (ConsSet.pt k).toPt 0 a =
    l ⊗ₜ[ℤ[X]] K0.toExp (ConsSet.pt k) a
  rw [K0.phasePushAux_toPt_zero]

/-- On `1 ∈ K0Var (ConsSet.pt k)`, phase push-forward to the point with constant phase `C c`
gives `K0.phased (ConsSet.pt k) (C c)`. -/
theorem K0.phasePushAux_toPt_C_one [CharZero k] (c : k) :
    K0.phasePushAux (ConsSet.pt k).toPt (MvPolynomial.C c) (1 : K0Var (ConsSet.pt k)) =
      K0.phased (ConsSet.pt k) (MvPolynomial.C c) (fun h => absurd h (by simp)) := by
  change K0.phasePushAux (ConsSet.pt k).toPt (MvPolynomial.C c)
      (∑ i : (ConsSet.pt k).partition.index, K0.cls ((ConsSet.pt k).pieceAdm false i)) =
    ∑ i : (ConsSet.pt k).partition.index, _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [K0.phasePushAux_cls]
  apply K0.cls_iso
  exact
    ⟨CategoryTheory.Iso.refl _,
      by
        change 𝟙 _ ≫ _ = _ ≫ (ConsSet.pt k).toPt.hom
        rw [Category.id_comp, ← ConsSet.Hom.eq_toPt (ConsSet.Hom.id (ConsSet.pt k))]
        exact (Category.comp_id _).symm,
      by
        let X0 := ((ConsSet.pt k).pieceAdm false i).1.Y.X
        change ((𝟙 X0 : X0 ⟶ X0).appTop).hom _ =
          ((ConsSet.pt k).pieceAdm false i).1.phase + _
        have hp0 : ((ConsSet.pt k).pieceAdm false i).1.phase = 0 := rfl
        rw [Scheme.Hom.id_appTop, CommRingCat.hom_id, RingHom.id_apply, hp0, zero_add]
        rfl⟩

end PhasePushAux

/-! ### Pull-back on affine spaces `ConsSet.univ`, isomorphisms, and fibres -/

section PullUniv

variable {k : Type} [Field k] {e : Bool}

/-- The whole affine space `𝔸^m_k` as a variety over `ConsSet.univ k m` with phase `0`. -/
def univVar (m : ℕ) : RelVar (ConsSet.univ k m) :=
  ⟨{ X := Aff k m
     str := affStr k m
     lft := aff_locallyOfFiniteType k m
     compact := inferInstance
     sep := aff_isSeparated k m
     red := inferInstanceAs (IsReduced (Spec (CommRingCat.of (MvPolynomial (Fin m) k)))) },
   𝟙 (Aff k m), Category.id_comp _, fun _ => Set.mem_univ _, 0⟩

/-- Pull-back of a generator along a morphism from `ConsSet.univ k m'` equals its single
`pullPiece` against `univVar m'`. -/
theorem K0.pull_univ_cls {m' : ℕ} {D : ConsSet k}
    (ρ : ConsSet.Hom (ConsSet.univ k m') D) (Y : Adm D e) :
    K0.pull ρ (K0.cls Y) = K0.cls (Y.pullPiece ρ (univVar m')) := by
  change K0.pullAdd ρ (K0.cls Y) = K0.cls (Y.pullPiece ρ (univVar m'))
  rw [K0.pullAdd_cls]
  let D' := ConsSet.univ k m'
  let f : ∀ j : D'.partition.index,
      RelVar.Hom (Y.pullPiece ρ (D'.pieceAdm e j).1).1 (Y.pullPiece ρ (univVar m')).1 := fun j =>
    let ιj := (D'.pieceAdm e j).1.map
    ⟨reducedPullbackMap Y.1.map (ιj ≫ ρ.hom) Y.1.map ((univVar m').map ≫ ρ.hom)
        (𝟙 Y.1.Y.X) ιj (Category.id_comp _).symm (by simp [univVar]),
      by
        change reducedPullbackMap _ _ _ _ _ _ _ _ ≫ (reducedPullbackSnd _ _ ≫ 𝟙 _) =
          reducedPullbackSnd _ _ ≫ ιj
        rw [Category.comp_id, reducedPullbackMap_snd],
      by
        change ((reducedPullbackMap _ _ _ _ _ _ _ _).appTop).hom
            (((reducedPullbackFst _ _).appTop).hom Y.1.phase) =
          ((reducedPullbackFst _ _).appTop).hom Y.1.phase
        rw [appTop_comp_apply', reducedPullbackMap_fst, Category.comp_id]⟩
  have himm : ∀ j : D'.partition.index, IsImmersion (f j).hom := fun j => by
    have : IsImmersion (D'.pieceAdm e j).1.map :=
      reducedLocallyClosedInclusion_isImmersion (D'.partition.piece j) (D'.partition.locallyClosed j)
    exact reducedPullbackMap_immersion Y.1.map ((D'.pieceAdm e j).1.map ≫ ρ.hom)
      Y.1.map ((univVar m').map ≫ ρ.hom) (𝟙 Y.1.Y.X) (D'.pieceAdm e j).1.map
      (Category.id_comp _).symm (by simp [univVar])
  symm
  refine K0.cls_immersed_partition (Y.pullPiece ρ (univVar m'))
    (fun j => Y.pullPiece ρ (D'.pieceAdm e j).1) f ?_
  intro z
  let w : Aff k m' := reducedPullbackSnd Y.1.map ((univVar m').map ≫ ρ.hom) z
  obtain ⟨j₀, hj₀, huniq⟩ := (D'.partition.partition w).mp (Set.mem_univ w)
  have hmem_iff (j : D'.partition.index) :
      z ∈ Set.range (f j).hom ↔ w ∈ D'.partition.piece j := by
    have hrange := reducedPullbackMap_range Y.1.map ((D'.pieceAdm e j).1.map ≫ ρ.hom)
      Y.1.map ((univVar m').map ≫ ρ.hom) (𝟙 Y.1.Y.X) (D'.pieceAdm e j).1.map
      (Category.id_comp _).symm (by simp [univVar])
    change z ∈ Set.range (reducedPullbackMap Y.1.map ((D'.pieceAdm e j).1.map ≫ ρ.hom)
      Y.1.map ((univVar m').map ≫ ρ.hom) (𝟙 Y.1.Y.X) (D'.pieceAdm e j).1.map
      (Category.id_comp _).symm (by simp [univVar])) ↔ _
    rw [hrange]
    simp only [Set.mem_inter_iff, Set.mem_preimage, Scheme.Hom.id_base, TopCat.coe_id,
      Set.range_id, Set.mem_univ, true_and]
    change w ∈ Set.range (reducedLocallyClosedInclusion (D'.partition.piece j)
      (D'.partition.locallyClosed j)) ↔ w ∈ D'.partition.piece j
    rw [reducedLocallyClosedInclusion_range]
  refine ⟨j₀, (hmem_iff j₀).mpr hj₀, fun j hj => huniq j ((hmem_iff j).mp hj)⟩

/-- If `f : 𝔸^{m'} → 𝔸^m` and `g : 𝔸^m → 𝔸^{m'}` are inverse morphisms of affine spaces, then
`K0.pull f = K0.push g`. -/
theorem K0.pull_iso_eq_push {m m' : ℕ}
    (f : ConsSet.Hom (ConsSet.univ k m') (ConsSet.univ k m))
    (g : ConsSet.Hom (ConsSet.univ k m) (ConsSet.univ k m'))
    (hfg : f.hom ≫ g.hom = 𝟙 (Aff k m')) (hgf : g.hom ≫ f.hom = 𝟙 (Aff k m))
    (x : K0 (ConsSet.univ k m) e) :
    K0.pull f x = K0.push g x := by
  induction x using K0.induction_on with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | neg a ha => simp [map_neg, ha]
  | cls Y =>
    rw [K0.pull_univ_cls, K0.push_cls]
    apply K0.cls_iso
    change RelVar.Iso (Y.1.pullPiece f (univVar m')) (Y.1.push g)
    let f' : Aff k m' ⟶ Aff k m := (univVar m').map ≫ f.hom
    have hf' : f' = f.hom := Category.id_comp _
    have hcond : reducedPullbackFst Y.1.map f' ≫ Y.1.map =
        reducedPullbackSnd Y.1.map f' ≫ f.hom := by
      have h := reducedPullback_condition Y.1.map f'
      rw [hf'] at h
      exact h
    let φ : reducedPullback Y.1.map f' ⟶ Y.1.Y.X := reducedPullbackFst Y.1.map f'
    let ψ : Y.1.Y.X ⟶ reducedPullback Y.1.map f' :=
      reducedPullbackLift Y.1.map f' (𝟙 Y.1.Y.X) (Y.1.map ≫ g.hom) (by
        rw [hf', Category.id_comp, Category.assoc, hgf]
        exact (Category.comp_id Y.1.map).symm)
    exact
      ⟨{ hom := φ
         inv := ψ
         hom_inv_id := by
           apply reducedPullback_hom_ext
           · change (φ ≫ ψ) ≫ reducedPullbackFst Y.1.map f' =
               𝟙 (reducedPullback Y.1.map f') ≫ reducedPullbackFst Y.1.map f'
             rw [Category.assoc, reducedPullbackLift_fst, Category.comp_id, Category.id_comp]
           · change (φ ≫ ψ) ≫ reducedPullbackSnd Y.1.map f' =
               𝟙 (reducedPullback Y.1.map f') ≫ reducedPullbackSnd Y.1.map f'
             rw [Category.assoc, reducedPullbackLift_snd, Category.id_comp, ← Category.assoc,
               hcond, Category.assoc, hfg, Category.comp_id]
         inv_hom_id := by
           change ψ ≫ φ = 𝟙 Y.1.Y.X
           exact reducedPullbackLift_fst _ _ _ _ _ },
        by
          change φ ≫ (Y.1.map ≫ g.hom) = reducedPullbackSnd Y.1.map f' ≫ 𝟙 _
          rw [Category.comp_id, ← Category.assoc, hcond, Category.assoc, hfg, Category.comp_id],
        rfl⟩

/-- `KR`-version of `K0.pull_iso_eq_push`: for inverse morphisms of affine spaces,
`KR.pull f = KR.push g`. -/
theorem KR.pull_iso_eq_push {m m' : ℕ}
    (f : ConsSet.Hom (ConsSet.univ k m') (ConsSet.univ k m))
    (g : ConsSet.Hom (ConsSet.univ k m) (ConsSet.univ k m'))
    (hfg : f.hom ≫ g.hom = 𝟙 (Aff k m')) (hgf : g.hom ≫ f.hom = 𝟙 (Aff k m))
    (x : KR (K0 (ConsSet.univ k m) e)) :
    KR.pull f x = KR.push g x := by
  refine TensorProduct.inductionOn x ?_ (fun a b ha hb => by simp [map_add, ha, hb])
  intro l a
  change l ⊗ₜ[ℤ[X]] K0.pull f a = l ⊗ₜ[ℤ[X]] K0.push g a
  rw [K0.pull_iso_eq_push f g hfg hgf a]

/-- Compatibility of `K0.fibre` with `K0.pull` on an affine space `ConsSet.univ k m'`: the fibre of
`ρ^* x` at `p` is the base change of the fibre of `x` at `ρ(p)` along `κ(ρ(p)) → κ(p)`. -/
theorem K0.fibre_pull_univ {m' : ℕ} {D : ConsSet k}
    (ρ : ConsSet.Hom (ConsSet.univ k m') D) (p : (ConsSet.univ k m').carrier)
    (x : K0 D e) :
    letI : Algebra (ResField D.dim (ρ.hom p.1)) (ResField m' p.1) :=
      (ρ.hom.residueFieldMap p.1).hom.toAlgebra
    K0.fibre p (K0.pull ρ x) =
      K0.baseChange (ResField m' p.1) (K0.fibre ⟨ρ.hom p.1, ρ.mapsTo p.1 p.2⟩ x) := by
  let : Algebra (ResField D.dim (ρ.hom p.1)) (ResField m' p.1) :=
    (ρ.hom.residueFieldMap p.1).hom.toAlgebra
  let q : D.carrier := ⟨ρ.hom p.1, ρ.mapsTo p.1 p.2⟩
  let fp : Spec (CommRingCat.of (ResField m' p.1)) ⟶ Aff k m' :=
    (Aff k m').fromSpecResidueField p.1
  let fq : Spec (CommRingCat.of (ResField D.dim q.1)) ⟶ Aff k D.dim :=
    (Aff k D.dim).fromSpecResidueField q.1
  let α : Spec (CommRingCat.of (ResField m' p.1)) ⟶ Spec (CommRingCat.of (ResField D.dim q.1)) :=
    Spec.map (CommRingCat.ofHom (algebraMap (ResField D.dim q.1) (ResField m' p.1)))
  have hα : α ≫ fq = fp ≫ ρ.hom :=
    ρ.hom.SpecMap_residueFieldMap_fromSpecResidueField p.1
  induction x using K0.induction_on with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | neg a ha => simp [map_neg, ha]
  | cls Y =>
    rw [K0.pull_univ_cls, K0.fibre_cls, K0.fibre_cls, K0.baseChange_cls]
    apply K0.cls_iso
    let W := Y.1.pullPiece ρ (univVar m')
    let A := W.fibre p.1
    let B := (Y.1.fibre q.1).baseChange (ResField m' p.1)
    change RelVar.Iso A B
    let f' : Aff k m' ⟶ Aff k D.dim := (univVar m').map ≫ ρ.hom
    let pW1 : W.Y.X ⟶ Y.1.Y.X := reducedPullbackFst Y.1.map f'
    let pW2 : W.Y.X ⟶ Aff k m' := reducedPullbackSnd Y.1.map f'
    let pA1 : A.Y.X ⟶ W.Y.X := reducedPullbackFst W.map fp
    let pA2 : A.Y.X ⟶ Spec (CommRingCat.of (ResField m' p.1)) := reducedPullbackSnd W.map fp
    let pY1 : (Y.1.fibre q.1).Y.X ⟶ Y.1.Y.X := reducedPullbackFst Y.1.map fq
    let pY2 : (Y.1.fibre q.1).Y.X ⟶ Spec (CommRingCat.of (ResField D.dim q.1)) :=
      reducedPullbackSnd Y.1.map fq
    let pB1 : B.Y.X ⟶ (Y.1.fibre q.1).Y.X := reducedPullbackFst pY2 α
    let pB2 : B.Y.X ⟶ Spec (CommRingCat.of (ResField m' p.1)) := reducedPullbackSnd pY2 α
    have hWcond : pW1 ≫ Y.1.map = pW2 ≫ ρ.hom := by
      simpa only [pW1, pW2, f', univVar, Category.id_comp] using
        reducedPullback_condition Y.1.map f'
    have hAcond : pA1 ≫ pW2 = pA2 ≫ fp := by
      have h := reducedPullback_condition W.map fp
      change pA1 ≫ (pW2 ≫ 𝟙 _) = pA2 ≫ fp at h
      rwa [Category.comp_id] at h
    have hYcond : pY1 ≫ Y.1.map = pY2 ≫ fq := reducedPullback_condition Y.1.map fq
    have hBcond : pB1 ≫ pY2 = pB2 ≫ α := reducedPullback_condition pY2 α
    let toY : A.Y.X ⟶ (Y.1.fibre q.1).Y.X :=
      reducedPullbackLift Y.1.map fq (pA1 ≫ pW1) (pA2 ≫ α) (by
        rw [Category.assoc, hWcond, ← Category.assoc, hAcond, Category.assoc, ← hα, Category.assoc])
    let homAB : A.Y.X ⟶ B.Y.X :=
      reducedPullbackLift pY2 α toY pA2 (reducedPullbackLift_snd _ _ _ _ _)
    let toW : B.Y.X ⟶ W.Y.X :=
      reducedPullbackLift Y.1.map f' (pB1 ≫ pY1) (pB2 ≫ fp) (by
        have h1 : (pB1 ≫ pY1) ≫ Y.1.map = pB2 ≫ (α ≫ fq) := by
          rw [Category.assoc, hYcond, ← Category.assoc, hBcond, Category.assoc]
        have hf' : f' = ρ.hom := Category.id_comp _
        rw [h1, hα, hf', ← Category.assoc])
    let invBA : B.Y.X ⟶ A.Y.X :=
      reducedPullbackLift W.map fp toW pB2 (by
        change toW ≫ (pW2 ≫ 𝟙 _) = pB2 ≫ fp
        rw [Category.comp_id]
        exact reducedPullbackLift_snd _ _ _ _ _)
    have hAB_1 : homAB ≫ pB1 = toY := reducedPullbackLift_fst _ _ _ _ _
    have hAB_2 : homAB ≫ pB2 = pA2 := reducedPullbackLift_snd _ _ _ _ _
    have hBA_1 : invBA ≫ pA1 = toW := reducedPullbackLift_fst _ _ _ _ _
    have hBA_2 : invBA ≫ pA2 = pB2 := reducedPullbackLift_snd _ _ _ _ _
    have htoY_1 : toY ≫ pY1 = pA1 ≫ pW1 := reducedPullbackLift_fst _ _ _ _ _
    have htoY_2 : toY ≫ pY2 = pA2 ≫ α := reducedPullbackLift_snd _ _ _ _ _
    have htoW_1 : toW ≫ pW1 = pB1 ≫ pY1 := reducedPullbackLift_fst _ _ _ _ _
    have htoW_2 : toW ≫ pW2 = pB2 ≫ fp := reducedPullbackLift_snd _ _ _ _ _
    exact
      ⟨{ hom := homAB
         inv := invBA
         hom_inv_id := by
           apply reducedPullback_hom_ext
           · change (homAB ≫ invBA) ≫ pA1 = 𝟙 A.Y.X ≫ pA1
             rw [Category.assoc, hBA_1, Category.id_comp]
             apply reducedPullback_hom_ext
             · change (homAB ≫ toW) ≫ pW1 = pA1 ≫ pW1
               rw [Category.assoc, htoW_1, ← Category.assoc, hAB_1, htoY_1]
             · change (homAB ≫ toW) ≫ pW2 = pA1 ≫ pW2
               rw [Category.assoc, htoW_2, ← Category.assoc, hAB_2, hAcond]
           · change (homAB ≫ invBA) ≫ pA2 = 𝟙 A.Y.X ≫ pA2
             rw [Category.assoc, hBA_2, hAB_2, Category.id_comp]
         inv_hom_id := by
           apply reducedPullback_hom_ext
           · change (invBA ≫ homAB) ≫ pB1 = 𝟙 B.Y.X ≫ pB1
             rw [Category.assoc, hAB_1, Category.id_comp]
             apply reducedPullback_hom_ext
             · change (invBA ≫ toY) ≫ pY1 = pB1 ≫ pY1
               rw [Category.assoc, htoY_1, ← Category.assoc, hBA_1, htoW_1]
             · change (invBA ≫ toY) ≫ pY2 = pB1 ≫ pY2
               rw [Category.assoc, htoY_2, ← Category.assoc, hBA_2, hBcond]
           · change (invBA ≫ homAB) ≫ pB2 = 𝟙 B.Y.X ≫ pB2
             rw [Category.assoc, hAB_2, hBA_2, Category.id_comp] },
        by
          change homAB ≫ (pB2 ≫ inv (affStr (ResField m' p.1) 0)) =
            pA2 ≫ inv (affStr (ResField m' p.1) 0)
          rw [← Category.assoc, hAB_2],
        by
          change (homAB.appTop).hom ((pB1.appTop).hom ((pY1.appTop).hom Y.1.phase)) =
            (pA1.appTop).hom ((pW1.appTop).hom Y.1.phase)
          rw [appTop_comp_apply', appTop_comp_apply', hAB_1, htoY_1, ← appTop_comp_apply']⟩

/-- `KR`-version of `K0.fibre_pull_univ`. -/
theorem KR.fibre_pull_univ {m' : ℕ} {D : ConsSet k}
    (ρ : ConsSet.Hom (ConsSet.univ k m') D) (p : (ConsSet.univ k m').carrier)
    (x : KR (K0 D e)) :
    letI : Algebra (ResField D.dim (ρ.hom p.1)) (ResField m' p.1) :=
      (ρ.hom.residueFieldMap p.1).hom.toAlgebra
    KR.fibre p (KR.pull ρ x) =
      KR.baseChangePt (ResField m' p.1) (KR.fibre ⟨ρ.hom p.1, ρ.mapsTo p.1 p.2⟩ x) := by
  let : Algebra (ResField D.dim (ρ.hom p.1)) (ResField m' p.1) :=
    (ρ.hom.residueFieldMap p.1).hom.toAlgebra
  refine TensorProduct.inductionOn x ?_ (fun a b ha hb => by simp [map_add, ha, hb])
  intro l a
  change l ⊗ₜ[ℤ[X]] K0.fibre p (K0.pull ρ a) =
    l ⊗ₜ[ℤ[X]] K0.baseChange (ResField m' p.1) (K0.fibre ⟨ρ.hom p.1, ρ.mapsTo p.1 p.2⟩ a)
  rw [K0.fibre_pull_univ ρ p a]

end PullUniv

/-! ### Vanishing of phase push-forward on cylinders (for `fn^b(VF/𝒪)`) -/

section PullCastSucc

variable {k : Type} [Field k] {e : Bool}

/-- The projection `𝔸^{m+1}_k → 𝔸^m_k` forgetting the last coordinate. -/
def castSuccHom (m : ℕ) :
    ConsSet.Hom (ConsSet.univ k (m + 1)) (ConsSet.univ k m) :=
  ⟨renameMap (k := k) Fin.castSucc, renameMap_over _, fun _ _ => Set.mem_univ _⟩

/-- `K0.phasePushAux` to the point with phase the last coordinate vanishes on every class pulled
back along `castSuccHom m`. -/
theorem K0.phasePushAux_pull_castSucc_eq_zero (m : ℕ) (x : K0 (ConsSet.univ k m) e) :
    K0.phasePushAux (ConsSet.univ k (m + 1)).toPt (MvPolynomial.X (Fin.last m))
      (K0.pull (castSuccHom m) x) = 0 := by
  induction x using K0.induction_on with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | neg a ha => simp [map_neg, ha]
  | cls Y =>
    rw [K0.pull_univ_cls, K0.phasePushAux_cls]
    let Y' : RelVar (ConsSet.pt k) := Y.1.push (ConsSet.univ k m).toPt
    let f' : Aff k (m + 1) ⟶ Aff k m := (univVar (m + 1)).map ≫ (castSuccHom m).hom
    have hf' : f' = renameMap (k := k) Fin.castSucc := Category.id_comp _
    let iso1 : reducedPullback Y.1.Y.str (affStr k 1) ≅
        reducedPullback Y.1.map (renameMap (k := k) Fin.castSucc) :=
      timesLineReducedPullbackIso Y.1.Y Y.1.map Y.1.over
    let iso2 : reducedPullback Y.1.map (renameMap (k := k) Fin.castSucc) ≅
        reducedPullback Y.1.map f' :=
      { hom := reducedPullbackLift Y.1.map f'
          (reducedPullbackFst Y.1.map (renameMap Fin.castSucc))
          (reducedPullbackSnd Y.1.map (renameMap Fin.castSucc))
          (by rw [hf']; exact reducedPullback_condition Y.1.map (renameMap (k := k) Fin.castSucc))
        inv := reducedPullbackLift Y.1.map (renameMap Fin.castSucc)
          (reducedPullbackFst Y.1.map f')
          (reducedPullbackSnd Y.1.map f')
          (by rw [← hf']; exact reducedPullback_condition Y.1.map f')
        hom_inv_id := by
          apply reducedPullback_hom_ext
          · rw [Category.assoc, reducedPullbackLift_fst, reducedPullbackLift_fst, Category.id_comp]
          · rw [Category.assoc, reducedPullbackLift_snd, reducedPullbackLift_snd, Category.id_comp]
        inv_hom_id := by
          apply reducedPullback_hom_ext
          · rw [Category.assoc, reducedPullbackLift_fst, reducedPullbackLift_fst, Category.id_comp]
          · rw [Category.assoc, reducedPullbackLift_snd, reducedPullbackLift_snd, Category.id_comp] }
    let W : RelVar (ConsSet.univ k (m + 1)) := Y.1.pullPiece (castSuccHom m) (univVar (m + 1))
    let T : RelVar (ConsSet.pt k) :=
      { W.push (ConsSet.univ k (m + 1)).toPt with
        phase := W.phase + (W.map.appTop).hom (polyPhase (MvPolynomial.X (Fin.last m))) }
    let iso : Y'.timesLine.Y.X ≅ T.Y.X := iso1 ≪≫ iso2
    have hiso_fst : iso.hom ≫ reducedPullbackFst Y.1.map f' =
        reducedPullbackFst Y.1.Y.str (affStr k 1) := by
      change (iso1.hom ≫ iso2.hom) ≫ _ = _
      rw [Category.assoc, reducedPullbackLift_fst]
      exact reducedPullbackLift_fst _ _ _ _ _
    have hiso_snd : iso.hom ≫ reducedPullbackSnd Y.1.map f' =
        timesLineToAff Y.1.Y Y.1.map Y.1.over := by
      change (iso1.hom ≫ iso2.hom) ≫ _ = _
      rw [Category.assoc, reducedPullbackLift_snd]
      exact reducedPullbackLift_snd _ _ _ _ _
    have hrel : RelVar.Iso Y'.timesLine T :=
      ⟨iso,
        by
          apply (cancel_mono (affStr k 0)).mp
          have hT : T.map ≫ affStr k 0 = T.Y.str := T.over
          have hY' : Y'.timesLine.map ≫ affStr k 0 = Y'.timesLine.Y.str := Y'.timesLine.over
          rw [Category.assoc, hT, hY']
          change iso.hom ≫ (reducedPullbackFst Y.1.map f' ≫ Y.1.Y.str) =
            reducedPullbackFst Y.1.Y.str (affStr k 1) ≫ Y.1.Y.str
          rw [← Category.assoc, hiso_fst],
        by
          let p1 : T.Y.X ⟶ Y.1.Y.X := reducedPullbackFst Y.1.map f'
          let p2 : T.Y.X ⟶ Aff k (m + 1) := reducedPullbackSnd Y.1.map f'
          change (iso.hom.appTop).hom
              ((p1.appTop).hom Y.1.phase +
                ((p2 ≫ 𝟙 (Aff k (m + 1))).appTop).hom (polyPhase (MvPolynomial.X (Fin.last m)))) =
            ((reducedPullbackFst Y.1.Y.str (affStr k 1)).appTop).hom Y.1.phase +
              ((reducedPullbackSnd Y.1.Y.str (affStr k 1)).appTop).hom lineCoord
          have h1 : (iso.hom.appTop).hom ((p1.appTop).hom Y.1.phase) =
              ((reducedPullbackFst Y.1.Y.str (affStr k 1)).appTop).hom Y.1.phase :=
            (appTop_comp_apply' iso.hom p1 Y.1.phase).trans
              (congrArg (fun u => (u.appTop).hom Y.1.phase) hiso_fst)
          have hline : polyPhase (k := k) (MvPolynomial.X (Fin.last m)) =
              ((renameMap (k := k) (fun _ : Fin 1 => Fin.last m)).appTop).hom lineCoord := by
            change polyGlobal (k := k) (MvPolynomial.X (Fin.last m)) =
              ((renameMap (k := k) (fun _ : Fin 1 => Fin.last m)).appTop).hom
                (polyGlobal (k := k) (MvPolynomial.X (0 : Fin 1)))
            rw [renameMap_appTop_polyGlobal]
            simp
          have h2 : (iso.hom.appTop).hom
                (((p2 ≫ 𝟙 (Aff k (m + 1))).appTop).hom (polyPhase (MvPolynomial.X (Fin.last m)))) =
              ((reducedPullbackSnd Y.1.Y.str (affStr k 1)).appTop).hom lineCoord := by
            have heq1 : iso.hom ≫ (p2 ≫ 𝟙 (Aff k (m + 1))) = timesLineToAff Y.1.Y Y.1.map Y.1.over := by
              rw [Category.comp_id]; exact hiso_snd
            have heq2 : timesLineToAff Y.1.Y Y.1.map Y.1.over ≫
                  renameMap (k := k) (fun _ : Fin 1 => Fin.last m) =
                reducedPullbackSnd Y.1.Y.str (affStr k 1) :=
              timesLineToAff_snd Y.1.Y Y.1.map Y.1.over
            calc (iso.hom.appTop).hom
                  (((p2 ≫ 𝟙 (Aff k (m + 1))).appTop).hom (polyPhase (MvPolynomial.X (Fin.last m))))
                = ((iso.hom ≫ (p2 ≫ 𝟙 (Aff k (m + 1)))).appTop).hom
                    (polyPhase (MvPolynomial.X (Fin.last m))) :=
                  appTop_comp_apply' iso.hom (p2 ≫ 𝟙 (Aff k (m + 1))) _
              _ = ((timesLineToAff Y.1.Y Y.1.map Y.1.over).appTop).hom
                    (polyPhase (MvPolynomial.X (Fin.last m))) :=
                  congrArg (fun u : Y'.timesLine.Y.X ⟶ Aff k (m + 1) =>
                    (u.appTop).hom (polyPhase (MvPolynomial.X (Fin.last m)))) heq1
              _ = ((timesLineToAff Y.1.Y Y.1.map Y.1.over).appTop).hom
                    (((renameMap (k := k) (fun _ : Fin 1 => Fin.last m)).appTop).hom lineCoord) :=
                  congrArg _ hline
              _ = ((timesLineToAff Y.1.Y Y.1.map Y.1.over ≫
                    renameMap (k := k) (fun _ : Fin 1 => Fin.last m)).appTop).hom lineCoord :=
                  appTop_comp_apply' _ _ _
              _ = ((reducedPullbackSnd Y.1.Y.str (affStr k 1)).appTop).hom lineCoord :=
                  congrArg (fun u : Y'.timesLine.Y.X ⟶ Aff k 1 => (u.appTop).hom lineCoord) heq2
          exact ((iso.hom.appTop).hom.map_add _ _).trans (congrArg₂ (· + ·) h1 h2)⟩
    change K0.cls T.admExp = 0
    rw [← K0.cls_iso ⟨Y'.timesLine, Or.inl rfl⟩ T.admExp hrel]
    exact K0.cls_timesLine rfl Y'.admExp

/-- `KR`-version of `K0.phasePushAux_pull_castSucc_eq_zero`. -/
theorem KR.phasePushAux_pull_castSucc_eq_zero (m : ℕ) (x : KR (K0 (ConsSet.univ k m) e)) :
    KR.phasePushAux (ConsSet.univ k (m + 1)).toPt (MvPolynomial.X (Fin.last m))
      (KR.pull (castSuccHom m) x) = 0 := by
  refine TensorProduct.inductionOn x ?_ (fun a b ha hb => by simp [map_add, ha, hb])
  intro l a
  change l ⊗ₜ[ℤ[X]] K0.phasePushAux (ConsSet.univ k (m + 1)).toPt (MvPolynomial.X (Fin.last m))
      (K0.pull (castSuccHom m) a) = 0
  rw [K0.phasePushAux_pull_castSucc_eq_zero, TensorProduct.tmul_zero]

/-- Reindexed version of `KR.phasePushAux_pull_castSucc_eq_zero`: if `σ : Fin m → Fin n` and
`j₀ : Fin n` correspond via an equivalence `eqv : Fin (m + 1) ≃ Fin n` to `Fin.castSucc` and
`Fin.last m`, then `KR.phasePushAux` with phase `X j₀` vanishes on pull-backs along `renameMap σ`. -/
theorem KR.phasePushAux_pull_rename_eq_zero {m n : ℕ}
    (σ : Fin m → Fin n) (j₀ : Fin n) (eqv : Fin (m + 1) ≃ Fin n)
    (hσ : ∀ i : Fin m, eqv (Fin.castSucc i) = σ i) (hj₀ : eqv (Fin.last m) = j₀)
    (ρ : ConsSet.Hom (ConsSet.univ k n) (ConsSet.univ k m)) (hρ : ρ.hom = renameMap (k := k) σ)
    (x : KR (K0 (ConsSet.univ k m) e)) :
    KR.phasePushAux (ConsSet.univ k n).toPt (MvPolynomial.X j₀) (KR.pull ρ x) = 0 := by
  let f : ConsSet.Hom (ConsSet.univ k n) (ConsSet.univ k (m + 1)) :=
    ⟨renameMap (k := k) eqv, renameMap_over _, fun _ _ => Set.mem_univ _⟩
  let g : ConsSet.Hom (ConsSet.univ k (m + 1)) (ConsSet.univ k n) :=
    ⟨renameMap (k := k) eqv.symm, renameMap_over _, fun _ _ => Set.mem_univ _⟩
  have hfg : f.hom ≫ g.hom = 𝟙 (Aff k n) := by
    change renameMap (k := k) eqv ≫ renameMap (k := k) eqv.symm = 𝟙 _
    rw [renameMap, renameMap, ← Spec.map_comp, ← Spec.map_id]
    congr 1
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i; simp
  have hgf : g.hom ≫ f.hom = 𝟙 (Aff k (m + 1)) := by
    change renameMap (k := k) eqv.symm ≫ renameMap (k := k) eqv = 𝟙 _
    rw [renameMap, renameMap, ← Spec.map_comp, ← Spec.map_id]
    congr 1
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i; simp
  have hcomp : ρ = f.comp (castSuccHom m) := by
    cases ρ with
    | mk hom hover mapsTo =>
      congr 1
      dsimp only at hρ
      rw [hρ]
      change renameMap (k := k) σ = renameMap (k := k) eqv ≫ renameMap (k := k) Fin.castSucc
      rw [renameMap, renameMap, renameMap, ← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro i; simp [hσ i]
  have hpull : KR.pull ρ x = KR.pull f (KR.pull (castSuccHom m) x) := by
    rw [hcomp]
    refine TensorProduct.inductionOn x ?_ (fun a b ha hb => by simp [map_add, ha, hb])
    intro l a
    change l ⊗ₜ[ℤ[X]] K0.pull (f.comp (castSuccHom m)) a =
      l ⊗ₜ[ℤ[X]] K0.pull f (K0.pull (castSuccHom m) a)
    rw [K0.pull_comp]
  rw [hpull, KR.pull_iso_eq_push f g hfg hgf,
    KR.phasePushAux_push g (ConsSet.univ k n).toPt (MvPolynomial.rename eqv.symm).toRingHom rfl,
    ConsSet.Hom.eq_toPt (g.comp (ConsSet.univ k n).toPt)]
  have hvar : MvPolynomial.rename (R := k) eqv.symm (MvPolynomial.X j₀) =
      MvPolynomial.X (Fin.last m) := by
    simp [← hj₀]
  change KR.phasePushAux (ConsSet.univ k (m + 1)).toPt
      (MvPolynomial.rename (R := k) eqv.symm (MvPolynomial.X j₀)) (KR.pull (castSuccHom m) x) = 0
  rw [hvar]
  exact KR.phasePushAux_pull_castSucc_eq_zero m x

end PullCastSucc

/-! ### Affine products, shears, and multiplicativity of phase push-forward -/

section AffMul

variable {k : Type} [Field k] {e : Bool}

/-- The `k`-algebra isomorphism `k[X_0, …, X_{m-1}] ⊗_k k[X_0, …, X_{n-1}] ≃ k[X_0, …, X_{m+n-1}]`. -/
def mvPolyTensorEquiv (m n : ℕ) :
    MvPolynomial (Fin m) k ⊗[k] MvPolynomial (Fin n) k ≃ₐ[k] MvPolynomial (Fin (m + n)) k :=
  AlgEquiv.ofAlgHom
    (Algebra.TensorProduct.lift
      (MvPolynomial.rename (Fin.castAdd n))
      (MvPolynomial.rename (Fin.natAdd m))
      (fun _ _ => Commute.all _ _))
    (MvPolynomial.aeval (Fin.addCases
      (fun i => MvPolynomial.X i ⊗ₜ[k] (1 : MvPolynomial (Fin n) k))
      (fun j => (1 : MvPolynomial (Fin m) k) ⊗ₜ[k] MvPolynomial.X j)))
    (by
      apply MvPolynomial.algHom_ext
      intro i
      refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> simp)
    (by
      apply Algebra.TensorProduct.ext
      · apply MvPolynomial.algHom_ext
        intro i
        simp
      · apply MvPolynomial.algHom_ext
        intro j
        simp)

/-- The canonical isomorphism `𝔸^m_k ×_{Spec k} 𝔸^n_k ≅ 𝔸^{m+n}_k`. -/
def affProdAffIso (m n : ℕ) :
    pullback (affStr k m) (affStr k n) ≅ Aff k (m + n) :=
  pullbackSpecIso k (MvPolynomial (Fin m) k) (MvPolynomial (Fin n) k) ≪≫
    Scheme.Spec.mapIso (mvPolyTensorEquiv (k := k) m n).symm.toRingEquiv.toCommRingCatIso.op

/-- Compatibility of `affProdAffIso.hom` with the first projection. -/
theorem affProdAffIso_hom_fst (m n : ℕ) :
    (affProdAffIso (k := k) m n).hom ≫ renameMap (Fin.castAdd n) =
      pullback.fst (affStr k m) (affStr k n) := by
  unfold affProdAffIso renameMap
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  change (pullbackSpecIso k (MvPolynomial (Fin m) k) (MvPolynomial (Fin n) k)).hom ≫
      (Spec.map (mvPolyTensorEquiv (k := k) m n).symm.toRingEquiv.toCommRingCatIso.hom ≫
        Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := k) (Fin.castAdd n)).toRingHom)) = _
  rw [← Spec.map_comp]
  have h : CommRingCat.ofHom (MvPolynomial.rename (R := k) (Fin.castAdd n)).toRingHom ≫
      (mvPolyTensorEquiv (k := k) m n).symm.toRingEquiv.toCommRingCatIso.hom =
      CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro p
    change (mvPolyTensorEquiv (k := k) m n).symm (MvPolynomial.rename (Fin.castAdd n) p) = p ⊗ₜ[k] 1
    apply (mvPolyTensorEquiv (k := k) m n).injective
    rw [AlgEquiv.apply_symm_apply]
    simp [mvPolyTensorEquiv]
  rw [h]
  exact pullbackSpecIso_hom_fst k (MvPolynomial (Fin m) k) (MvPolynomial (Fin n) k)

/-- Compatibility of `affProdAffIso.hom` with the second projection. -/
theorem affProdAffIso_hom_snd (m n : ℕ) :
    (affProdAffIso (k := k) m n).hom ≫ renameMap (Fin.natAdd m) =
      pullback.snd (affStr k m) (affStr k n) := by
  unfold affProdAffIso renameMap
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  change (pullbackSpecIso k (MvPolynomial (Fin m) k) (MvPolynomial (Fin n) k)).hom ≫
      (Spec.map (mvPolyTensorEquiv (k := k) m n).symm.toRingEquiv.toCommRingCatIso.hom ≫
        Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := k) (Fin.natAdd m)).toRingHom)) = _
  rw [← Spec.map_comp]
  have h : CommRingCat.ofHom (MvPolynomial.rename (R := k) (Fin.natAdd m)).toRingHom ≫
      (mvPolyTensorEquiv (k := k) m n).symm.toRingEquiv.toCommRingCatIso.hom =
      CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := k) (A := MvPolynomial (Fin m) k)
        (B := MvPolynomial (Fin n) k)).toRingHom := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro p
    change (mvPolyTensorEquiv (k := k) m n).symm (MvPolynomial.rename (Fin.natAdd m) p) = 1 ⊗ₜ[k] p
    apply (mvPolyTensorEquiv (k := k) m n).injective
    rw [AlgEquiv.apply_symm_apply]
    simp [mvPolyTensorEquiv]
  rw [h]
  exact pullbackSpecIso_hom_snd k (MvPolynomial (Fin m) k) (MvPolynomial (Fin n) k)

/-- Compatibility of `affProdAffIso.inv` with the first projection. -/
theorem affProdAffIso_inv_fst (m n : ℕ) :
    (affProdAffIso (k := k) m n).inv ≫ pullback.fst (affStr k m) (affStr k n) =
      renameMap (Fin.castAdd n) := by
  rw [← affProdAffIso_hom_fst, Iso.inv_hom_id_assoc]

/-- Compatibility of `affProdAffIso.inv` with the second projection. -/
theorem affProdAffIso_inv_snd (m n : ℕ) :
    (affProdAffIso (k := k) m n).inv ≫ pullback.snd (affStr k m) (affStr k n) =
      renameMap (Fin.natAdd m) := by
  rw [← affProdAffIso_hom_snd, Iso.inv_hom_id_assoc]

/-- The first projection `𝔸^{m+m}_k → 𝔸^m_k`. -/
def fstAffHom (m : ℕ) :
    ConsSet.Hom (ConsSet.univ k (m + m)) (ConsSet.univ k m) :=
  ⟨renameMap (k := k) (Fin.castAdd m), renameMap_over _, fun _ _ => Set.mem_univ _⟩

/-- The second projection `𝔸^{m+m}_k → 𝔸^m_k`. -/
def sndAffHom (m : ℕ) :
    ConsSet.Hom (ConsSet.univ k (m + m)) (ConsSet.univ k m) :=
  ⟨renameMap (k := k) (Fin.natAdd m), renameMap_over _, fun _ _ => Set.mem_univ _⟩

/-- The `k`-algebra map for addition `𝔸^{m+m}_k → 𝔸^m_k`, `X_i ↦ X_i + X_{m+i}`. -/
def addAffAlg (m : ℕ) :
    MvPolynomial (Fin m) k →ₐ[k] MvPolynomial (Fin (m + m)) k :=
  MvPolynomial.aeval fun i =>
    MvPolynomial.X (Fin.castAdd m i) + MvPolynomial.X (Fin.natAdd m i)

/-- The addition morphism `(y, x) ↦ y + x` on `𝔸^m_k × 𝔸^m_k → 𝔸^m_k`. -/
def addAffHom (m : ℕ) :
    ConsSet.Hom (ConsSet.univ k (m + m)) (ConsSet.univ k m) :=
  ⟨Spec.map (CommRingCat.ofHom (addAffAlg (k := k) m).toRingHom),
    by
      unfold affStr
      rw [← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro c
      exact (addAffAlg (k := k) m).commutes c,
    fun _ _ => Set.mem_univ _⟩

/-- The `k`-algebra map for subtraction `𝔸^{m+m}_k → 𝔸^m_k`, `X_i ↦ X_i - X_{m+i}`. -/
def subAffAlg (m : ℕ) :
    MvPolynomial (Fin m) k →ₐ[k] MvPolynomial (Fin (m + m)) k :=
  MvPolynomial.aeval fun i =>
    MvPolynomial.X (Fin.castAdd m i) - MvPolynomial.X (Fin.natAdd m i)

/-- The subtraction morphism `(a, x) ↦ a - x` on `𝔸^m_k × 𝔸^m_k → 𝔸^m_k`. -/
def subAffHom (m : ℕ) :
    ConsSet.Hom (ConsSet.univ k (m + m)) (ConsSet.univ k m) :=
  ⟨Spec.map (CommRingCat.ofHom (subAffAlg (k := k) m).toRingHom),
    by
      unfold affStr
      rw [← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro c
      exact (subAffAlg (k := k) m).commutes c,
    fun _ _ => Set.mem_univ _⟩

/-- The `k`-algebra map for the shear `(a, x) ↦ (a - x, x)`. -/
def shearAffAlg (m : ℕ) :
    MvPolynomial (Fin (m + m)) k →ₐ[k] MvPolynomial (Fin (m + m)) k :=
  MvPolynomial.aeval <|
    Fin.addCases
      (fun i => MvPolynomial.X (Fin.castAdd m i) - MvPolynomial.X (Fin.natAdd m i))
      (fun i => MvPolynomial.X (Fin.natAdd m i))

/-- The `k`-algebra map for the inverse shear `(y, x) ↦ (y + x, x)`. -/
def shearInvAffAlg (m : ℕ) :
    MvPolynomial (Fin (m + m)) k →ₐ[k] MvPolynomial (Fin (m + m)) k :=
  MvPolynomial.aeval <|
    Fin.addCases
      (fun i => MvPolynomial.X (Fin.castAdd m i) + MvPolynomial.X (Fin.natAdd m i))
      (fun i => MvPolynomial.X (Fin.natAdd m i))

/-- The shear automorphism `(a, x) ↦ (a - x, x)` of `𝔸^{m+m}_k`. -/
def shearAffHom (m : ℕ) :
    ConsSet.Hom (ConsSet.univ k (m + m)) (ConsSet.univ k (m + m)) :=
  ⟨Spec.map (CommRingCat.ofHom (shearAffAlg (k := k) m).toRingHom),
    by
      unfold affStr
      rw [← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro c
      exact (shearAffAlg (k := k) m).commutes c,
    fun _ _ => Set.mem_univ _⟩

/-- The inverse shear automorphism `(y, x) ↦ (y + x, x)` of `𝔸^{m+m}_k`. -/
def shearInvAffHom (m : ℕ) :
    ConsSet.Hom (ConsSet.univ k (m + m)) (ConsSet.univ k (m + m)) :=
  ⟨Spec.map (CommRingCat.ofHom (shearInvAffAlg (k := k) m).toRingHom),
    by
      unfold affStr
      rw [← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro c
      exact (shearInvAffAlg (k := k) m).commutes c,
    fun _ _ => Set.mem_univ _⟩

/-- Two morphisms of constructible sets with the same underlying scheme morphism are equal. -/
theorem ConsSet.Hom.ext {D' D : ConsSet k} {f g : ConsSet.Hom D' D} (h : f.hom = g.hom) :
    f = g := by
  cases f
  cases g
  cases h
  rfl

/-- The shear morphism followed by its inverse is the identity on `𝔸^{m+m}_k`. -/
theorem shearAffHom_comp_inv (m : ℕ) :
    (shearAffHom (k := k) m).hom ≫ (shearInvAffHom (k := k) m).hom = 𝟙 (Aff k (m + m)) := by
  change Spec.map _ ≫ Spec.map _ = 𝟙 _
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  have halg : (shearAffAlg (k := k) m).comp (shearInvAffAlg (k := k) m) = AlgHom.id k _ := by
    apply MvPolynomial.algHom_ext
    intro u
    refine Fin.addCases (fun i => ?_) (fun i => ?_) u
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, shearAffAlg, shearInvAffAlg,
        MvPolynomial.aeval_X, Fin.addCases_left, map_add, Fin.addCases_right,
        sub_add_cancel]
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, shearAffAlg, shearInvAffAlg,
        MvPolynomial.aeval_X, Fin.addCases_right]
  apply CommRingCat.hom_ext
  exact congrArg AlgHom.toRingHom halg

/-- The inverse shear morphism followed by the shear morphism is the identity on `𝔸^{m+m}_k`. -/
theorem shearInvAffHom_comp (m : ℕ) :
    (shearInvAffHom (k := k) m).hom ≫ (shearAffHom (k := k) m).hom = 𝟙 (Aff k (m + m)) := by
  change Spec.map _ ≫ Spec.map _ = 𝟙 _
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  have halg : (shearInvAffAlg (k := k) m).comp (shearAffAlg (k := k) m) = AlgHom.id k _ := by
    apply MvPolynomial.algHom_ext
    intro u
    refine Fin.addCases (fun i => ?_) (fun i => ?_) u
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, shearAffAlg, shearInvAffAlg,
        MvPolynomial.aeval_X, Fin.addCases_left, map_sub, Fin.addCases_right,
        add_sub_cancel_right]
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, shearAffAlg, shearInvAffAlg,
        MvPolynomial.aeval_X, Fin.addCases_right]
  apply CommRingCat.hom_ext
  exact congrArg AlgHom.toRingHom halg

/-- Composing the shear morphism `(u, v) ↦ (u - v, v)` with the first projection gives subtraction. -/
theorem shearAffHom_comp_fst (m : ℕ) :
    (shearAffHom (k := k) m).comp (fstAffHom m) = subAffHom m := by
  apply ConsSet.Hom.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  congr 1
  have halg : (shearAffAlg (k := k) m).comp (MvPolynomial.rename (Fin.castAdd m)) =
      subAffAlg (k := k) m := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, MvPolynomial.rename_X, shearAffAlg, subAffAlg,
      MvPolynomial.aeval_X, Fin.addCases_left]
  apply CommRingCat.hom_ext
  exact congrArg AlgHom.toRingHom halg

/-- Composing the shear morphism `(u, v) ↦ (u - v, v)` with the second projection leaves it unchanged. -/
theorem shearAffHom_comp_snd (m : ℕ) :
    (shearAffHom (k := k) m).comp (sndAffHom m) = sndAffHom m := by
  apply ConsSet.Hom.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  congr 1
  have halg : (shearAffAlg (k := k) m).comp (MvPolynomial.rename (Fin.natAdd m)) =
      MvPolynomial.rename (Fin.natAdd m) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, MvPolynomial.rename_X, shearAffAlg, MvPolynomial.aeval_X,
      Fin.addCases_right]
  apply CommRingCat.hom_ext
  exact congrArg AlgHom.toRingHom halg

/-- Composing the inverse shear morphism `(u, v) ↦ (u + v, v)` with the first projection gives addition. -/
theorem shearInvAffHom_comp_fst (m : ℕ) :
    (shearInvAffHom (k := k) m).comp (fstAffHom m) = addAffHom m := by
  apply ConsSet.Hom.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  congr 1
  have halg : (shearInvAffAlg (k := k) m).comp (MvPolynomial.rename (Fin.castAdd m)) =
      addAffAlg (k := k) m := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, MvPolynomial.rename_X, shearInvAffAlg, addAffAlg,
      MvPolynomial.aeval_X, Fin.addCases_left]
  apply CommRingCat.hom_ext
  exact congrArg AlgHom.toRingHom halg

/-- Phase push-forward on `K0Var` sends `addAffHom_!(pr₁^* u · pr₂^* v)` to the product of the
phase push-forwards of `u` and `v`. -/
theorem K0.phasePushAux_push_addAffHom_mul (m : ℕ) (j₀ : Fin m)
    (u v : K0Var (ConsSet.univ k m)) :
    K0.phasePushAux (ConsSet.univ k m).toPt (MvPolynomial.X j₀)
        (K0.push (addAffHom m) (K0.pull (fstAffHom m) u * K0.pull (sndAffHom m) v)) =
      K0.phasePushAux (ConsSet.univ k m).toPt (MvPolynomial.X j₀) u *
        K0.phasePushAux (ConsSet.univ k m).toPt (MvPolynomial.X j₀) v := by
  rw [K0.phasePushAux_push (addAffHom m) (ConsSet.univ k m).toPt (addAffAlg (k := k) m).toRingHom
      rfl (MvPolynomial.X j₀),
    ConsSet.Hom.eq_toPt ((addAffHom m).comp (ConsSet.univ k m).toPt)]
  have hφ : addAffAlg (k := k) m (MvPolynomial.X j₀) =
      MvPolynomial.X (Fin.castAdd m j₀) + MvPolynomial.X (Fin.natAdd m j₀) := by
    simp [addAffAlg]
  change K0.phasePushAux (ConsSet.univ k (m + m)).toPt (addAffAlg (k := k) m (MvPolynomial.X j₀))
      (K0.pull (fstAffHom m) u * K0.pull (sndAffHom m) v) = _
  rw [hφ]
  induction u using K0.induction_on with
  | zero => simp only [map_zero, zero_mul]
  | add a b ha hb => simp only [map_add, add_mul, ha, hb]
  | neg a ha => simp only [map_neg, neg_mul, ha]
  | cls Y₁ =>
    induction v using K0.induction_on with
    | zero => simp only [map_zero, mul_zero]
    | add a b ha hb => simp only [map_add, mul_add, ha, hb]
    | neg a ha => simp only [map_neg, mul_neg, ha]
    | cls Y₂ =>
      rw [K0.pull_univ_cls, K0.pull_univ_cls, K0.cls_mul_cls, K0.phasePushAux_cls,
        K0.phasePushAux_cls, K0.phasePushAux_cls, K0.cls_mul_cls]
      apply K0.cls_iso
      let P₁ := Y₁.1.pullPiece (fstAffHom m) (univVar (m + m))
      let P₂ := Y₂.1.pullPiece (sndAffHom m) (univVar (m + m))
      let Q₁ : RelVar (ConsSet.pt k) :=
        { Y₁.1.push (ConsSet.univ k m).toPt with
          phase := Y₁.1.phase + (Y₁.1.map.appTop).hom (polyPhase (MvPolynomial.X j₀)) }
      let Q₂ : RelVar (ConsSet.pt k) :=
        { Y₂.1.push (ConsSet.univ k m).toPt with
          phase := Y₂.1.phase + (Y₂.1.map.appTop).hom (polyPhase (MvPolynomial.X j₀)) }
      let LVar : RelVar (ConsSet.pt k) :=
        { (P₁.prod P₂).push (ConsSet.univ k (m + m)).toPt with
          phase := (P₁.prod P₂).phase +
            ((P₁.prod P₂).map.appTop).hom
              (polyPhase (MvPolynomial.X (Fin.castAdd m j₀) + MvPolynomial.X (Fin.natAdd m j₀))) }
      let RVar : RelVar (ConsSet.pt k) := Q₁.prod Q₂
      change RelVar.Iso LVar RVar
      let f1 : Aff k (m + m) ⟶ Aff k m := (univVar (m + m)).map ≫ (fstAffHom m).hom
      let f2 : Aff k (m + m) ⟶ Aff k m := (univVar (m + m)).map ≫ (sndAffHom m).hom
      let p11 : P₁.Y.X ⟶ Y₁.1.Y.X := reducedPullbackFst Y₁.1.map f1
      let p12 : P₁.Y.X ⟶ Aff k (m + m) := reducedPullbackSnd Y₁.1.map f1
      let p21 : P₂.Y.X ⟶ Y₂.1.Y.X := reducedPullbackFst Y₂.1.map f2
      let p22 : P₂.Y.X ⟶ Aff k (m + m) := reducedPullbackSnd Y₂.1.map f2
      let l1 : (P₁.prod P₂).Y.X ⟶ P₁.Y.X := reducedPullbackFst P₁.map P₂.map
      let l2 : (P₁.prod P₂).Y.X ⟶ P₂.Y.X := reducedPullbackSnd P₁.map P₂.map
      let r1 : RVar.Y.X ⟶ Y₁.1.Y.X := reducedPullbackFst Q₁.map Q₂.map
      let r2 : RVar.Y.X ⟶ Y₂.1.Y.X := reducedPullbackSnd Q₁.map Q₂.map
      have hf1 : f1 = renameMap (Fin.castAdd m) := Category.id_comp _
      have hf2 : f2 = renameMap (Fin.natAdd m) := Category.id_comp _
      have hp1 : p11 ≫ Y₁.1.map = p12 ≫ renameMap (Fin.castAdd m) := by
        simpa [p11, p12, hf1] using reducedPullback_condition Y₁.1.map f1
      have hp2 : p21 ≫ Y₂.1.map = p22 ≫ renameMap (Fin.natAdd m) := by
        simpa [p21, p22, hf2] using reducedPullback_condition Y₂.1.map f2
      have hl : l1 ≫ p12 = l2 ≫ p22 := by
        have h := reducedPullback_condition P₁.map P₂.map
        change l1 ≫ (p12 ≫ 𝟙 _) = l2 ≫ (p22 ≫ 𝟙 _) at h
        simpa only [Category.comp_id] using h
      have hQ1 : Q₁.map ≫ affStr k 0 = Y₁.1.Y.str := Q₁.over
      have hQ2 : Q₂.map ≫ affStr k 0 = Y₂.1.Y.str := Q₂.over
      have hY1 : Y₁.1.map ≫ affStr k m = Y₁.1.Y.str := Y₁.1.over
      have hY2 : Y₂.1.map ≫ affStr k m = Y₂.1.Y.str := Y₂.1.over
      have hr_str : r1 ≫ Y₁.1.Y.str = r2 ≫ Y₂.1.Y.str := by
        have h := congrArg (· ≫ affStr k 0) (reducedPullback_condition Q₁.map Q₂.map)
        change (r1 ≫ Q₁.map) ≫ affStr k 0 = (r2 ≫ Q₂.map) ≫ affStr k 0 at h
        rw [Category.assoc, Category.assoc, hQ1, hQ2] at h
        exact h
      let homLR : (P₁.prod P₂).Y.X ⟶ RVar.Y.X :=
        reducedPullbackLift Q₁.map Q₂.map (l1 ≫ p11) (l2 ≫ p21) (by
          apply (cancel_mono (affStr k 0)).mp
          calc ((l1 ≫ p11) ≫ Q₁.map) ≫ affStr k 0
              = (l1 ≫ p11) ≫ (Q₁.map ≫ affStr k 0) := Category.assoc _ _ _
            _ = (l1 ≫ p11) ≫ Y₁.1.Y.str := by rw [hQ1]
            _ = (l1 ≫ p11) ≫ (Y₁.1.map ≫ affStr k m) := by rw [hY1]
            _ = l1 ≫ (p11 ≫ Y₁.1.map) ≫ affStr k m := by simp only [Category.assoc]
            _ = l1 ≫ (p12 ≫ renameMap (Fin.castAdd m)) ≫ affStr k m := by rw [hp1]
            _ = (l1 ≫ p12) ≫ (renameMap (Fin.castAdd m) ≫ affStr k m) := by simp only [Category.assoc]
            _ = (l1 ≫ p12) ≫ affStr k (m + m) := by rw [renameMap_over]
            _ = (l2 ≫ p22) ≫ affStr k (m + m) := by rw [hl]
            _ = (l2 ≫ p22) ≫ (renameMap (Fin.natAdd m) ≫ affStr k m) := by rw [renameMap_over]
            _ = l2 ≫ (p22 ≫ renameMap (Fin.natAdd m)) ≫ affStr k m := by simp only [Category.assoc]
            _ = l2 ≫ (p21 ≫ Y₂.1.map) ≫ affStr k m := by rw [← hp2]
            _ = (l2 ≫ p21) ≫ (Y₂.1.map ≫ affStr k m) := by simp only [Category.assoc]
            _ = (l2 ≫ p21) ≫ Y₂.1.Y.str := by rw [hY2]
            _ = (l2 ≫ p21) ≫ (Q₂.map ≫ affStr k 0) := by rw [hQ2]
            _ = ((l2 ≫ p21) ≫ Q₂.map) ≫ affStr k 0 := (Category.assoc _ _ _).symm)
      let rToAff : RVar.Y.X ⟶ Aff k (m + m) :=
        pullback.lift (r1 ≫ Y₁.1.map) (r2 ≫ Y₂.1.map)
          (by rw [Category.assoc, hY1, Category.assoc, hY2, hr_str]) ≫
          (affProdAffIso (k := k) m m).hom
      have hrToAff_fst : rToAff ≫ renameMap (Fin.castAdd m) = r1 ≫ Y₁.1.map := by
        dsimp only [rToAff]
        rw [Category.assoc, affProdAffIso_hom_fst, pullback.lift_fst]
      have hrToAff_snd : rToAff ≫ renameMap (Fin.natAdd m) = r2 ≫ Y₂.1.map := by
        dsimp only [rToAff]
        rw [Category.assoc, affProdAffIso_hom_snd, pullback.lift_snd]
      let toP₁ : RVar.Y.X ⟶ P₁.Y.X :=
        reducedPullbackLift Y₁.1.map f1 r1 rToAff (by rw [hf1, hrToAff_fst])
      let toP₂ : RVar.Y.X ⟶ P₂.Y.X :=
        reducedPullbackLift Y₂.1.map f2 r2 rToAff (by rw [hf2, hrToAff_snd])
      let invRL : RVar.Y.X ⟶ (P₁.prod P₂).Y.X :=
        reducedPullbackLift P₁.map P₂.map toP₁ toP₂ (by
          change toP₁ ≫ (p12 ≫ 𝟙 _) = toP₂ ≫ (p22 ≫ 𝟙 _)
          rw [Category.comp_id, Category.comp_id, reducedPullbackLift_snd, reducedPullbackLift_snd])
      have hLR_1 : homLR ≫ r1 = l1 ≫ p11 := reducedPullbackLift_fst _ _ _ _ _
      have hLR_2 : homLR ≫ r2 = l2 ≫ p21 := reducedPullbackLift_snd _ _ _ _ _
      have hRL_1 : invRL ≫ l1 = toP₁ := reducedPullbackLift_fst _ _ _ _ _
      have hRL_2 : invRL ≫ l2 = toP₂ := reducedPullbackLift_snd _ _ _ _ _
      have htoP1_1 : toP₁ ≫ p11 = r1 := reducedPullbackLift_fst _ _ _ _ _
      have htoP1_2 : toP₁ ≫ p12 = rToAff := reducedPullbackLift_snd _ _ _ _ _
      have htoP2_1 : toP₂ ≫ p21 = r2 := reducedPullbackLift_fst _ _ _ _ _
      have htoP2_2 : toP₂ ≫ p22 = rToAff := reducedPullbackLift_snd _ _ _ _ _
      have hhom_rToAff : homLR ≫ rToAff = l1 ≫ p12 := by
        apply (cancel_mono (affProdAffIso (k := k) m m).inv).mp
        apply pullback.hom_ext
        · rw [Category.assoc, Category.assoc, affProdAffIso_inv_fst, hrToAff_fst,
            ← Category.assoc, hLR_1, Category.assoc, hp1, Category.assoc, affProdAffIso_inv_fst,
            Category.assoc]
        · rw [Category.assoc, Category.assoc, affProdAffIso_inv_snd, hrToAff_snd,
            ← Category.assoc, hLR_2, Category.assoc, hp2, Category.assoc, affProdAffIso_inv_snd,
            hl, Category.assoc]
      exact
        ⟨{ hom := homLR
           inv := invRL
           hom_inv_id := by
             apply reducedPullback_hom_ext
             · change (homLR ≫ invRL) ≫ l1 = 𝟙 (P₁.prod P₂).Y.X ≫ l1
               rw [Category.assoc, hRL_1, Category.id_comp]
               apply reducedPullback_hom_ext
               · change (homLR ≫ toP₁) ≫ p11 = l1 ≫ p11
                 rw [Category.assoc, htoP1_1, hLR_1]
               · change (homLR ≫ toP₁) ≫ p12 = l1 ≫ p12
                 rw [Category.assoc, htoP1_2, hhom_rToAff]
             · change (homLR ≫ invRL) ≫ l2 = 𝟙 (P₁.prod P₂).Y.X ≫ l2
               rw [Category.assoc, hRL_2, Category.id_comp]
               apply reducedPullback_hom_ext
               · change (homLR ≫ toP₂) ≫ p21 = l2 ≫ p21
                 rw [Category.assoc, htoP2_1, hLR_2]
               · change (homLR ≫ toP₂) ≫ p22 = l2 ≫ p22
                 rw [Category.assoc, htoP2_2, hhom_rToAff, hl]
           inv_hom_id := by
             apply reducedPullback_hom_ext
             · change (invRL ≫ homLR) ≫ r1 = 𝟙 RVar.Y.X ≫ r1
               rw [Category.assoc, hLR_1, ← Category.assoc, hRL_1, htoP1_1, Category.id_comp]
             · change (invRL ≫ homLR) ≫ r2 = 𝟙 RVar.Y.X ≫ r2
               rw [Category.assoc, hLR_2, ← Category.assoc, hRL_2, htoP2_1, Category.id_comp] },
          by
            apply (cancel_mono (affStr k 0)).mp
            have hR : RVar.map ≫ affStr k 0 = RVar.Y.str := RVar.over
            have hL : LVar.map ≫ affStr k 0 = LVar.Y.str := LVar.over
            change homLR ≫ RVar.map ≫ affStr k 0 = LVar.map ≫ affStr k 0
            rw [hR, hL]
            change homLR ≫ (r1 ≫ Y₁.1.Y.str) = l1 ≫ (p11 ≫ Y₁.1.Y.str)
            rw [← Category.assoc, hLR_1, Category.assoc],
          by
            have hY₁0 : Y₁.1.phase = 0 := Y₁.2.resolve_left (by decide)
            have hY₂0 : Y₂.1.phase = 0 := Y₂.2.resolve_left (by decide)
            have hP₁0 : P₁.phase = 0 := by simp [P₁, RelVar.pullPiece, hY₁0]
            have hP₂0 : P₂.phase = 0 := by simp [P₂, RelVar.pullPiece, hY₂0]
            have hprod0 : (P₁.prod P₂).phase = 0 := by simp [RelVar.prod, hP₁0, hP₂0]
            let φ1 := polyPhase (k := k) (MvPolynomial.X j₀)
            let φsum := polyPhase (k := k)
              (MvPolynomial.X (Fin.castAdd m j₀) + MvPolynomial.X (Fin.natAdd m j₀))
            have hsum_poly :
                φsum = ((renameMap (k := k) (Fin.castAdd m)).appTop).hom φ1 +
                    ((renameMap (k := k) (Fin.natAdd m)).appTop).hom φ1 := by
              have hren1 : polyGlobal (k := k) (MvPolynomial.X (Fin.castAdd m j₀)) =
                  ((renameMap (k := k) (Fin.castAdd m)).appTop).hom φ1 := by
                have h := (renameMap_appTop_polyGlobal (k := k) (Fin.castAdd m) (MvPolynomial.X j₀)).symm
                rwa [MvPolynomial.rename_X] at h
              have hren2 : polyGlobal (k := k) (MvPolynomial.X (Fin.natAdd m j₀)) =
                  ((renameMap (k := k) (Fin.natAdd m)).appTop).hom φ1 := by
                have h := (renameMap_appTop_polyGlobal (k := k) (Fin.natAdd m) (MvPolynomial.X j₀)).symm
                rwa [MvPolynomial.rename_X] at h
              change (Scheme.ΓSpecIso _).inv.hom
                  (MvPolynomial.X (Fin.castAdd m j₀) + MvPolynomial.X (Fin.natAdd m j₀)) = _
              exact ((Scheme.ΓSpecIso _).inv.hom.map_add _ _).trans (congrArg₂ (· + ·) hren1 hren2)
            have hq1 : Q₁.phase = (Y₁.1.map.appTop).hom φ1 := by
              change Y₁.1.phase + (Y₁.1.map.appTop).hom φ1 = _
              rw [hY₁0, zero_add]
            have hq2 : Q₂.phase = (Y₂.1.map.appTop).hom φ1 := by
              change Y₂.1.phase + (Y₂.1.map.appTop).hom φ1 = _
              rw [hY₂0, zero_add]
            have hL1 : (homLR.appTop).hom ((r1.appTop).hom Q₁.phase) =
                (((l1 ≫ p12) ≫ renameMap (k := k) (Fin.castAdd m)).appTop).hom φ1 := by
              have hcomp1 : (homLR ≫ r1) ≫ Y₁.1.map =
                  (l1 ≫ p12) ≫ renameMap (k := k) (Fin.castAdd m) := by
                rw [hLR_1, Category.assoc, hp1, ← Category.assoc]
              calc (homLR.appTop).hom ((r1.appTop).hom Q₁.phase)
                  = (homLR.appTop).hom ((r1.appTop).hom ((Y₁.1.map.appTop).hom φ1)) :=
                    congrArg (fun a => (homLR.appTop).hom ((r1.appTop).hom a)) hq1
                _ = ((homLR ≫ r1).appTop).hom ((Y₁.1.map.appTop).hom φ1) :=
                    appTop_comp_apply' homLR r1 _
                _ = (((homLR ≫ r1) ≫ Y₁.1.map).appTop).hom φ1 :=
                    appTop_comp_apply' (homLR ≫ r1) Y₁.1.map φ1
                _ = (((l1 ≫ p12) ≫ renameMap (k := k) (Fin.castAdd m)).appTop).hom φ1 :=
                    congrArg (fun u : (P₁.prod P₂).Y.X ⟶ Aff k m => (u.appTop).hom φ1) hcomp1
            have hL2 : (homLR.appTop).hom ((r2.appTop).hom Q₂.phase) =
                (((l1 ≫ p12) ≫ renameMap (k := k) (Fin.natAdd m)).appTop).hom φ1 := by
              have hcomp2 : (homLR ≫ r2) ≫ Y₂.1.map =
                  (l1 ≫ p12) ≫ renameMap (k := k) (Fin.natAdd m) := by
                rw [hLR_2, Category.assoc, hp2, ← Category.assoc, ← hl]
              calc (homLR.appTop).hom ((r2.appTop).hom Q₂.phase)
                  = (homLR.appTop).hom ((r2.appTop).hom ((Y₂.1.map.appTop).hom φ1)) :=
                    congrArg (fun a => (homLR.appTop).hom ((r2.appTop).hom a)) hq2
                _ = ((homLR ≫ r2).appTop).hom ((Y₂.1.map.appTop).hom φ1) :=
                    appTop_comp_apply' homLR r2 _
                _ = (((homLR ≫ r2) ≫ Y₂.1.map).appTop).hom φ1 :=
                    appTop_comp_apply' (homLR ≫ r2) Y₂.1.map φ1
                _ = (((l1 ≫ p12) ≫ renameMap (k := k) (Fin.natAdd m)).appTop).hom φ1 :=
                    congrArg (fun u : (P₁.prod P₂).Y.X ⟶ Aff k m => (u.appTop).hom φ1) hcomp2
            have hR : ((P₁.prod P₂).map.appTop).hom φsum =
                (((l1 ≫ p12) ≫ renameMap (k := k) (Fin.castAdd m)).appTop).hom φ1 +
                  (((l1 ≫ p12) ≫ renameMap (k := k) (Fin.natAdd m)).appTop).hom φ1 := by
              have hmap : (P₁.prod P₂).map = l1 ≫ p12 := by
                change l1 ≫ (p12 ≫ 𝟙 _) = l1 ≫ p12
                rw [Category.comp_id]
              calc ((P₁.prod P₂).map.appTop).hom φsum
                  = ((l1 ≫ p12).appTop).hom φsum := congrArg (fun u => (u.appTop).hom φsum) hmap
                _ = ((l1 ≫ p12).appTop).hom
                      (((renameMap (k := k) (Fin.castAdd m)).appTop).hom φ1 +
                        ((renameMap (k := k) (Fin.natAdd m)).appTop).hom φ1) :=
                    congrArg _ hsum_poly
                _ = ((l1 ≫ p12).appTop).hom (((renameMap (k := k) (Fin.castAdd m)).appTop).hom φ1) +
                      ((l1 ≫ p12).appTop).hom (((renameMap (k := k) (Fin.natAdd m)).appTop).hom φ1) :=
                    ((l1 ≫ p12).appTop).hom.map_add _ _
                _ = (((l1 ≫ p12) ≫ renameMap (k := k) (Fin.castAdd m)).appTop).hom φ1 +
                      (((l1 ≫ p12) ≫ renameMap (k := k) (Fin.natAdd m)).appTop).hom φ1 :=
                    congrArg₂ (· + ·) (appTop_comp_apply' _ _ _) (appTop_comp_apply' _ _ _)
            change (homLR.appTop).hom ((r1.appTop).hom Q₁.phase + (r2.appTop).hom Q₂.phase) =
              (P₁.prod P₂).phase + ((P₁.prod P₂).map.appTop).hom φsum
            calc (homLR.appTop).hom ((r1.appTop).hom Q₁.phase + (r2.appTop).hom Q₂.phase)
                = (homLR.appTop).hom ((r1.appTop).hom Q₁.phase) +
                    (homLR.appTop).hom ((r2.appTop).hom Q₂.phase) :=
                  (homLR.appTop).hom.map_add _ _
              _ = (((l1 ≫ p12) ≫ renameMap (k := k) (Fin.castAdd m)).appTop).hom φ1 +
                    (((l1 ≫ p12) ≫ renameMap (k := k) (Fin.natAdd m)).appTop).hom φ1 :=
                  congrArg₂ (· + ·) hL1 hL2
              _ = ((P₁.prod P₂).map.appTop).hom φsum := hR.symm
              _ = (P₁.prod P₂).phase + ((P₁.prod P₂).map.appTop).hom φsum := by
                  rw [hprod0, zero_add]⟩

/-- `KR`-version of `K0.phasePushAux_push_addAffHom_mul`. -/
theorem KR.phasePushAux_push_addAffHom_mul (m : ℕ) (j₀ : Fin m)
    (u v : KVar (ConsSet.univ k m)) :
    KR.phasePushAux (ConsSet.univ k m).toPt (MvPolynomial.X j₀)
        (KR.push (addAffHom m) (KR.pull (fstAffHom m) u * KR.pull (sndAffHom m) v)) =
      KR.phasePushAux (ConsSet.univ k m).toPt (MvPolynomial.X j₀) u *
        KR.phasePushAux (ConsSet.univ k m).toPt (MvPolynomial.X j₀) v := by
  refine TensorProduct.inductionOn u ?_ (fun a b ha hb => by simp [map_add, add_mul, ha, hb])
  intro l₁ a₁
  refine TensorProduct.inductionOn v ?_ (fun a b ha hb => by simp [map_add, mul_add, ha, hb])
  intro l₂ a₂
  change KR.phasePushAux (ConsSet.univ k m).toPt (MvPolynomial.X j₀)
      (KR.push (addAffHom m)
        ((l₁ ⊗ₜ[ℤ[X]] K0.pull (fstAffHom m) a₁) * (l₂ ⊗ₜ[ℤ[X]] K0.pull (sndAffHom m) a₂))) =
    (l₁ ⊗ₜ[ℤ[X]] K0.phasePushAux (ConsSet.univ k m).toPt (MvPolynomial.X j₀) a₁) *
      (l₂ ⊗ₜ[ℤ[X]] K0.phasePushAux (ConsSet.univ k m).toPt (MvPolynomial.X j₀) a₂)
  rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
  change (l₁ * l₂) ⊗ₜ[ℤ[X]]
      K0.phasePushAux (ConsSet.univ k m).toPt (MvPolynomial.X j₀)
        (K0.push (addAffHom m) (K0.pull (fstAffHom m) a₁ * K0.pull (sndAffHom m) a₂)) = _
  rw [K0.phasePushAux_push_addAffHom_mul]

end AffMul

/-! ### Push-forward along a `k`-rational point `Spec k → 𝔸^m_k` -/

section PtHom

variable {k : Type} [Field k] {e : Bool}

/-- The `k`-algebra map `k[X_0, …, X_{m-1}] → k[∅]` evaluating at `v : Fin m → k`. -/
def ptAlg {m : ℕ} (v : Fin m → k) :
    MvPolynomial (Fin m) k →ₐ[k] MvPolynomial (Fin 0) k :=
  MvPolynomial.aeval fun i => MvPolynomial.C (v i)

/-- The `k`-rational point `Spec k → 𝔸^m_k` with coordinates `v : Fin m → k`. -/
def ptHom {m : ℕ} (v : Fin m → k) :
    ConsSet.Hom (ConsSet.pt k) (ConsSet.univ k m) :=
  ⟨Spec.map (CommRingCat.ofHom (ptAlg v).toRingHom),
    by
      unfold affStr
      rw [← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro c
      exact (ptAlg v).commutes c,
    fun _ _ => Set.mem_univ _⟩

/-- Every point of `Aff k 0` maps to `tuplePoint v` under `ptHom v`. -/
theorem ptHom_apply {m : ℕ} (v : Fin m → k) (x : Aff k 0) :
    (ptHom v).hom x = tuplePoint (k := k) v := by
  have hx : x = tuplePoint (k := k) (Fin.elim0 : Fin 0 → k) := by
    apply PrimeSpectrum.ext
    ext f
    have h0 : (MvPolynomial.isEmptyAlgEquiv k (Fin 0) : MvPolynomial (Fin 0) k →ₐ[k] k) =
        MvPolynomial.aeval (Fin.elim0 : Fin 0 → k) :=
      MvPolynomial.algHom_ext fun i => i.elim0
    change f ∈ x.asIdeal ↔ f ∈ RingHom.ker (MvPolynomial.aeval (Fin.elim0 : Fin 0 → k)).toRingHom
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← congrArg (fun φ => φ f) h0]
    have hbot : x.asIdeal = ⊥ := by
      rw [eq_bot_iff]
      intro a ha
      rw [Ideal.mem_bot]
      by_contra ha0
      let eqv := MvPolynomial.isEmptyAlgEquiv k (Fin 0)
      have hne : eqv a ≠ 0 := fun h => ha0 (eqv.injective (h.trans (map_zero eqv).symm))
      have h1 : eqv.symm (eqv a)⁻¹ * a = 1 := by
        apply eqv.injective
        rw [map_mul, AlgEquiv.apply_symm_apply, inv_mul_cancel₀ hne, map_one]
      have hmem1 : (1 : MvPolynomial (Fin 0) k) ∈ x.asIdeal := by
        rw [← h1]
        exact x.asIdeal.mul_mem_left _ ha
      exact x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem1 isUnit_one)
    rw [hbot, Ideal.mem_bot]
    exact (map_eq_zero_iff _ (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).injective).symm
  rw [hx]
  change Spec.map (CommRingCat.ofHom (ptAlg v).toRingHom) (tuplePoint (k := k) Fin.elim0) = _
  rw [specMap_algHom_tuplePoint]
  congr 1
  funext i
  simp [ptAlg]

/-- At `p = tuplePoint v`, the morphism `Spec κ(p) → 𝔸^m_k` factors through the section
`inv (affStr k 0) ≫ (ptHom v).hom`. -/
theorem fromSpecResidueField_eq_of_eq_tuplePoint {m : ℕ} (v : Fin m → k) (p : Aff k m)
    (hp : p = tuplePoint (k := k) v) :
    (Aff k m).fromSpecResidueField p =
      Spec.map (CommRingCat.ofHom (algebraMap k (ResField m p))) ≫
        inv (affStr k 0) ≫ (ptHom v).hom := by
  let R : CommRingCat := CommRingCat.of (MvPolynomial (Fin m) k)
  have h1 : CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 0) k)) ≫
      CommRingCat.ofHom (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).toRingEquiv.toRingHom =
      𝟙 (CommRingCat.of k) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    simp
  have hinv : inv (affStr k 0) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).toRingEquiv.toRingHom) := by
    apply IsIso.inv_eq_of_inv_hom_id
    unfold affStr
    rw [← Spec.map_comp, h1, Spec.map_id]
  have hres (f : MvPolynomial (Fin m) k) :
      (Scheme.Spec.residueFieldIso R p).inv.hom
          (algebraMap (MvPolynomial (Fin m) k) p.asIdeal.ResidueField f) =
        residueCoordinate p f := by
    rw [residueCoordinate_eq_Γevaluation]
    exact DFunLike.congr_fun
      (congrArg CommRingCat.Hom.hom (Scheme.Spec.algebraMap_residueFieldIso_inv R p)) f
  rw [hinv, ← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField R p]
  change Spec.map _ ≫ Spec.map _ =
    Spec.map _ ≫ Spec.map _ ≫ Spec.map (CommRingCat.ofHom (ptAlg v).toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro c
    change (Scheme.Spec.residueFieldIso R p).inv.hom
        (algebraMap (MvPolynomial (Fin m) k) p.asIdeal.ResidueField (MvPolynomial.C c)) =
      algebraMap k (ResField m p)
        ((MvPolynomial.isEmptyAlgEquiv k (Fin 0)) ((ptAlg v) (MvPolynomial.C c)))
    rw [hres, residueCoordinate_C]
    have hptC : (MvPolynomial.isEmptyAlgEquiv k (Fin 0)) ((ptAlg v) (MvPolynomial.C c)) = c := by
      simp [ptAlg]
    rw [hptC]
  · intro i
    change (Scheme.Spec.residueFieldIso R p).inv.hom
        (algebraMap (MvPolynomial (Fin m) k) p.asIdeal.ResidueField (MvPolynomial.X i)) =
      algebraMap k (ResField m p)
        ((MvPolynomial.isEmptyAlgEquiv k (Fin 0)) ((ptAlg v) (MvPolynomial.X i)))
    rw [hres]
    have hR : (MvPolynomial.isEmptyAlgEquiv k (Fin 0)) ((ptAlg v) (MvPolynomial.X i)) = v i := by
      simp [ptAlg]
    rw [hR, ← residueCoordinate_C p (v i)]
    apply sub_eq_zero.mp
    rw [← RingHom.map_sub]
    have hmem : MvPolynomial.X i - MvPolynomial.C (v i) ∈ p.asIdeal := by
      rw [hp]
      let ev : MvPolynomial (Fin m) k →ₐ[k] k := MvPolynomial.aeval v
      change ev (MvPolynomial.X i - MvPolynomial.C (v i)) = 0
      calc ev (MvPolynomial.X i - MvPolynomial.C (v i))
          = ev (MvPolynomial.X i) - ev (MvPolynomial.C (v i)) :=
            ev.toRingHom.map_sub _ _
        _ = v i - v i := by
            dsimp only [ev]
            rw [MvPolynomial.aeval_X, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
        _ = 0 := sub_self _
    let e := (Scheme.Spec.residueFieldIso R p).commRingCatIsoToRingEquiv.symm
    change e (algebraMap (MvPolynomial (Fin m) k) p.asIdeal.ResidueField _) = 0
    have hq0 : Ideal.Quotient.mk p.asIdeal (MvPolynomial.X i - MvPolynomial.C (v i)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [← Ideal.algebraMap_quotient_residueField_mk, hq0]
    exact (e.toRingHom.comp (algebraMap (MvPolynomial (Fin m) k ⧸ p.asIdeal) p.asIdeal.ResidueField)).map_zero

/-- At `p = tuplePoint v`, the fibre of `K0.push (ptHom v) y` is the base change of `y` to `κ(p)`. -/
theorem K0.fibre_push_ptHom_eq {m : ℕ} (v : Fin m → k) (p : (ConsSet.univ k m).carrier)
    (hp : p.1 = tuplePoint (k := k) v) (y : K0 (ConsSet.pt k) e) :
    K0.fibre p (K0.push (ptHom v) y) = K0.baseChange (ResField m p.1) y := by
  induction y using K0.induction_on with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | neg a ha => simp [map_neg, ha]
  | cls Y =>
    rw [K0.push_cls, K0.fibre_cls, K0.baseChange_cls]
    apply K0.cls_iso
    let A := (Y.1.push (ptHom v)).fibre p.1
    let B := Y.1.baseChange (ResField m p.1)
    change RelVar.Iso A B
    let sv : Spec (CommRingCat.of k) ⟶ Aff k m := inv (affStr k 0) ≫ (ptHom v).hom
    have hsv : sv ≫ affStr k m = 𝟙 (Spec (CommRingCat.of k)) := by
      have hover : (ptHom v).hom ≫ affStr k m = affStr k 0 := (ptHom v).over
      dsimp only [sv]
      rw [Category.assoc, hover, IsIso.inv_hom_id]
    have hYmap : (Y.1.push (ptHom v)).map = Y.1.Y.str ≫ sv := by
      change Y.1.map ≫ (ptHom v).hom = Y.1.Y.str ≫ (inv (affStr k 0) ≫ (ptHom v).hom)
      rw [← Category.assoc, ← RelVar.pt_map_eq_str_comp_inv Y.1]
    let α : Spec (CommRingCat.of (ResField m p.1)) ⟶ Spec (CommRingCat.of k) :=
      Spec.map (CommRingCat.ofHom (algebraMap k (ResField m p.1)))
    have hfp : (Aff k m).fromSpecResidueField p.1 = α ≫ sv :=
      fromSpecResidueField_eq_of_eq_tuplePoint v p.1 hp
    let fp : Spec (CommRingCat.of (ResField m p.1)) ⟶ Aff k m :=
      (Aff k m).fromSpecResidueField p.1
    let pA1 : A.Y.X ⟶ Y.1.Y.X := reducedPullbackFst (Y.1.push (ptHom v)).map fp
    let pA2 : A.Y.X ⟶ Spec (CommRingCat.of (ResField m p.1)) :=
      reducedPullbackSnd (Y.1.push (ptHom v)).map fp
    let pB1 : B.Y.X ⟶ Y.1.Y.X := reducedPullbackFst Y.1.Y.str α
    let pB2 : B.Y.X ⟶ Spec (CommRingCat.of (ResField m p.1)) := reducedPullbackSnd Y.1.Y.str α
    have hAcond : pA1 ≫ Y.1.Y.str = pA2 ≫ α := by
      calc
        pA1 ≫ Y.1.Y.str = pA1 ≫ Y.1.Y.str ≫ (sv ≫ affStr k m) := by rw [hsv, Category.comp_id]
        _ = (pA1 ≫ (Y.1.Y.str ≫ sv)) ≫ affStr k m := by simp only [Category.assoc]
        _ = (pA1 ≫ (Y.1.push (ptHom v)).map) ≫ affStr k m := by rw [hYmap]
        _ = (pA2 ≫ fp) ≫ affStr k m := by
            rw [reducedPullback_condition (Y.1.push (ptHom v)).map fp]
        _ = (pA2 ≫ (α ≫ sv)) ≫ affStr k m := by rw [show fp = α ≫ sv from hfp]
        _ = pA2 ≫ α ≫ (sv ≫ affStr k m) := by simp only [Category.assoc]
        _ = pA2 ≫ α := by rw [hsv, Category.comp_id]
    have hBcond : pB1 ≫ (Y.1.push (ptHom v)).map = pB2 ≫ fp := by
      rw [hYmap, show fp = α ≫ sv from hfp, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ sv) (reducedPullback_condition Y.1.Y.str α)
    let homAB : A.Y.X ⟶ B.Y.X := reducedPullbackLift Y.1.Y.str α pA1 pA2 hAcond
    let invBA : B.Y.X ⟶ A.Y.X :=
      reducedPullbackLift (Y.1.push (ptHom v)).map fp pB1 pB2 hBcond
    have hAB_1 : homAB ≫ pB1 = pA1 := reducedPullbackLift_fst _ _ _ _ _
    have hAB_2 : homAB ≫ pB2 = pA2 := reducedPullbackLift_snd _ _ _ _ _
    have hBA_1 : invBA ≫ pA1 = pB1 := reducedPullbackLift_fst _ _ _ _ _
    have hBA_2 : invBA ≫ pA2 = pB2 := reducedPullbackLift_snd _ _ _ _ _
    exact
      ⟨{ hom := homAB
         inv := invBA
         hom_inv_id := by
           apply reducedPullback_hom_ext
           · change (homAB ≫ invBA) ≫ pA1 = 𝟙 A.Y.X ≫ pA1
             rw [Category.assoc, hBA_1, hAB_1, Category.id_comp]
           · change (homAB ≫ invBA) ≫ pA2 = 𝟙 A.Y.X ≫ pA2
             rw [Category.assoc, hBA_2, hAB_2, Category.id_comp]
         inv_hom_id := by
           apply reducedPullback_hom_ext
           · change (invBA ≫ homAB) ≫ pB1 = 𝟙 B.Y.X ≫ pB1
             rw [Category.assoc, hAB_1, hBA_1, Category.id_comp]
           · change (invBA ≫ homAB) ≫ pB2 = 𝟙 B.Y.X ≫ pB2
             rw [Category.assoc, hAB_2, hBA_2, Category.id_comp] },
        by
          change homAB ≫ (pB2 ≫ inv (affStr (ResField m p.1) 0)) =
            pA2 ≫ inv (affStr (ResField m p.1) 0)
          rw [← Category.assoc, hAB_2],
        by
          change (homAB.appTop).hom ((pB1.appTop).hom Y.1.phase) = (pA1.appTop).hom Y.1.phase
          rw [appTop_comp_apply', hAB_1]⟩

/-- Away from `tuplePoint v`, the fibre of `K0.push (ptHom v) y` vanishes. -/
theorem K0.fibre_push_ptHom_ne {m : ℕ} (v : Fin m → k) (p : (ConsSet.univ k m).carrier)
    (hp : p.1 ≠ tuplePoint (k := k) v) (y : K0 (ConsSet.pt k) e) :
    K0.fibre p (K0.push (ptHom v) y) = 0 := by
  induction y using K0.induction_on with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | neg a ha => simp [map_neg, ha]
  | cls Y =>
    rw [K0.push_cls, K0.fibre_cls]
    apply K0.cls_empty
    apply RelVar.fibre_isEmpty_of_not_mem
    rintro ⟨z, hz⟩
    change (ptHom v).hom (Y.1.map z) = p.1 at hz
    rw [ptHom_apply v (Y.1.map z)] at hz
    exact hp hz.symm

/-- `KR`-version of `K0.fibre_push_ptHom_eq`. -/
theorem KR.fibre_push_ptHom_eq {m : ℕ} (v : Fin m → k) (p : (ConsSet.univ k m).carrier)
    (hp : p.1 = tuplePoint (k := k) v) (y : KR (K0 (ConsSet.pt k) e)) :
    KR.fibre p (KR.push (ptHom v) y) = KR.baseChangePt (ResField m p.1) y := by
  refine TensorProduct.inductionOn y ?_ (fun a b ha hb => by simp [map_add, ha, hb])
  intro l a
  change l ⊗ₜ[ℤ[X]] K0.fibre p (K0.push (ptHom v) a) =
    l ⊗ₜ[ℤ[X]] K0.baseChange (ResField m p.1) a
  rw [K0.fibre_push_ptHom_eq v p hp a]

/-- `KR`-version of `K0.fibre_push_ptHom_ne`. -/
theorem KR.fibre_push_ptHom_ne {m : ℕ} (v : Fin m → k) (p : (ConsSet.univ k m).carrier)
    (hp : p.1 ≠ tuplePoint (k := k) v) (y : KR (K0 (ConsSet.pt k) e)) :
    KR.fibre p (KR.push (ptHom v) y) = 0 := by
  refine TensorProduct.inductionOn y ?_ (fun a b ha hb => by simp [map_add, ha, hb])
  intro l a
  change l ⊗ₜ[ℤ[X]] K0.fibre p (K0.push (ptHom v) a) = 0
  rw [K0.fibre_push_ptHom_ne v p hp a, TensorProduct.tmul_zero]

/-- Applying `KR.phasePushAux` to `KR.push (ptHom v) y` evaluates the polynomial phase at `v`. -/
theorem KR.phasePushAux_push_ptHom {m : ℕ} (v : Fin m → k) (φ : MvPolynomial (Fin m) k)
    (y : KR (K0 (ConsSet.pt k) e)) :
    KR.phasePushAux (ConsSet.univ k m).toPt φ (KR.push (ptHom v) y) =
      KR.phasePushAux (ConsSet.pt k).toPt (MvPolynomial.C (MvPolynomial.aeval v φ)) y := by
  rw [KR.phasePushAux_push (ptHom v) (ConsSet.univ k m).toPt (ptAlg v).toRingHom rfl φ y,
    ConsSet.Hom.eq_toPt ((ptHom v).comp (ConsSet.univ k m).toPt)]
  have heval : ptAlg v φ = MvPolynomial.C (MvPolynomial.aeval v φ) :=
    DFunLike.congr_fun
      (MvPolynomial.ringHom_ext (fun c => by simp [ptAlg]) (fun i => by simp [ptAlg]) :
        (ptAlg v).toRingHom =
          (MvPolynomial.C : k →+* MvPolynomial (Fin 0) k).comp (MvPolynomial.aeval v).toRingHom) φ
  change KR.phasePushAux (ConsSet.pt k).toPt (ptAlg v φ) y = _
  rw [heval]
  rfl

/-- `KR`-version of `K0.phasePushAux_toPt_C_one`. -/
theorem KR.phasePushAux_toPt_C_one [CharZero k] (c : k) :
    KR.phasePushAux (ConsSet.pt k).toPt (MvPolynomial.C c) (1 : KVarPt k) =
      Kι _ true (K0.phased (ConsSet.pt k) (MvPolynomial.C c) (fun h => absurd h (by simp))) := by
  change KR.phasePushAux (ConsSet.pt k).toPt (MvPolynomial.C c) (Kι _ false 1) = _
  rw [KR.phasePushAux_ι, K0.phasePushAux_toPt_C_one]

/-- `KR`-version of `K0.pull_comp`. -/
theorem KR.pull_comp {D'' D' D : ConsSet k} (σ : ConsSet.Hom D'' D') (ρ : ConsSet.Hom D' D)
    (x : KR (K0 D e)) :
    KR.pull (σ.comp ρ) x = KR.pull σ (KR.pull ρ x) := by
  refine TensorProduct.inductionOn x ?_ (fun a b ha hb => by simp [map_add, ha, hb])
  intro l a
  change l ⊗ₜ[ℤ[X]] K0.pull (σ.comp ρ) a = l ⊗ₜ[ℤ[X]] K0.pull σ (K0.pull ρ a)
  rw [K0.pull_comp]

/-- `KR`-version of `K0.push_comp`. -/
theorem KR.push_comp {D'' D' D : ConsSet k} (σ : ConsSet.Hom D'' D') (ρ : ConsSet.Hom D' D)
    (x : KR (K0 D'' e)) :
    KR.push (σ.comp ρ) x = KR.push ρ (KR.push σ x) := by
  refine TensorProduct.inductionOn x ?_ (fun a b ha hb => by simp [map_add, ha, hb])
  intro l a
  change l ⊗ₜ[ℤ[X]] K0.push (σ.comp ρ) a = l ⊗ₜ[ℤ[X]] K0.push ρ (K0.push σ a)
  rw [K0.push_comp]

/-- `KR`-version of `K0.pull_id`. -/
theorem KR.pull_id {D : ConsSet k} (x : KR (K0 D e)) :
    KR.pull (ConsSet.Hom.id D) x = x := by
  refine TensorProduct.inductionOn x ?_ (fun a b ha hb => by simp [map_add, ha, hb])
  intro l a
  change l ⊗ₜ[ℤ[X]] K0.pull (ConsSet.Hom.id D) a = l ⊗ₜ[ℤ[X]] a
  rw [K0.pull_id]

end PtHom

end SpecializingHK.PaperIII.Section4
