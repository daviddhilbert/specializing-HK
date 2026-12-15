import SpecializingHK.PaperIII.Section4.RelAux14
import SpecializingHK.PaperIII.Section4.RelAux8

/-! # Lifting polynomial maps with reordered coordinates -/

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace SpecializingHK.PaperIII.Section4

variable {k : Type} [Field k]

/-- Extend a polynomial map by the identity on another block, with the coordinates of both spaces reordered. -/
def splitPolyAlg {m m' p p' d : ℕ}
    (g : MvPolynomial (Fin m) k →ₐ[k] MvPolynomial (Fin m') k)
    (u : Fin (m + d) ≃ Fin p) (u' : Fin (m' + d) ≃ Fin p') :
    MvPolynomial (Fin p) k →ₐ[k] MvPolynomial (Fin p') k :=
  (MvPolynomial.rename u').comp ((liftPolyAlg g d).comp (MvPolynomial.rename u.symm))

/-- The extended polynomial map preserves the variables in the added block. -/
theorem splitPolyAlg_X_right {m m' p p' d : ℕ}
    (g : MvPolynomial (Fin m) k →ₐ[k] MvPolynomial (Fin m') k)
    (u : Fin (m + d) ≃ Fin p) (u' : Fin (m' + d) ≃ Fin p') (j : Fin d) :
    splitPolyAlg g u u' (MvPolynomial.X (u (Fin.natAdd m j))) =
      MvPolynomial.X (u' (Fin.natAdd m' j)) := by
  simp [splitPolyAlg, liftPolyAlg]

/-- Evaluation on the original block uses the coordinates of that block in the input tuple. -/
theorem splitPolyAlg_aeval_left {m m' p p' d : ℕ} {F : Type} [Field F] [Algebra k F]
    (g : MvPolynomial (Fin m) k →ₐ[k] MvPolynomial (Fin m') k)
    (u : Fin (m + d) ≃ Fin p) (u' : Fin (m' + d) ≃ Fin p') (v : Fin p' → F) (i : Fin m) :
    MvPolynomial.aeval v (splitPolyAlg g u u' (MvPolynomial.X (u (Fin.castAdd d i)))) =
      MvPolynomial.aeval (v ∘ u' ∘ Fin.castAdd d) (g (MvPolynomial.X i)) := by
  simp [splitPolyAlg, liftPolyAlg, MvPolynomial.aeval_rename, Function.comp_def]

/-- Extending a polynomial map by the identity gives a pullback square after reordering the coordinates. -/
theorem splitPoly_isPullback {m m' p p' d : ℕ}
    (g : MvPolynomial (Fin m) k →ₐ[k] MvPolynomial (Fin m') k)
    (u : Fin (m + d) ≃ Fin p) (u' : Fin (m' + d) ≃ Fin p') :
    IsPullback (Spec.map (CommRingCat.ofHom (splitPolyAlg g u u').toRingHom))
      (renameMap (u' ∘ Fin.castAdd d)) (renameMap (u ∘ Fin.castAdd d))
      (Spec.map (CommRingCat.ofHom g.toRingHom)) := by
  apply (liftPoly_isPullback g d).of_iso' (renameMapIso u') (renameMapIso u)
    (Iso.refl _) (Iso.refl _)
  · change renameMap u' ≫ Spec.map (CommRingCat.ofHom (liftPolyAlg g d).toRingHom) =
      Spec.map (CommRingCat.ofHom (splitPolyAlg g u u').toRingHom) ≫ renameMap u
    rw [renameMap, renameMap, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext <;> intro x <;> simp [splitPolyAlg]
  · change renameMap u' ≫ renameMap (Fin.castAdd d) = _ ≫ 𝟙 _
    rw [Category.comp_id, renameMap_comp]
  · change renameMap u ≫ renameMap (Fin.castAdd d) = _ ≫ 𝟙 _
    rw [Category.comp_id, renameMap_comp]
  · simp

namespace LaurentSetting

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- Extending the map on the second box preserves the jet coefficients of the first box. -/
theorem polynomialJetCoeffs_split {m : ℕ} {C : Box 1} {B B' : Box m}
    {F : Type} [Field F] [Algebra k F]
    (g : MvPolynomial (Fin B.dim) k →ₐ[k] MvPolynomial (Fin B'.dim) k)
    (zC : (i : Fin 1) → Fin (C.hi i - C.lo i).toNat → F)
    (zB : (i : Fin m) → Fin (B'.hi i - B'.lo i).toNat → F) :
    polynomialJetCoeffs (splitPolyAlg g (C.appendIdxEquiv B) (C.appendIdxEquiv B'))
      (appendJetCoeffs zC zB) = appendJetCoeffs zC (polynomialJetCoeffs g zB) := by
  let v : Fin (C.append B').dim → F := fun u =>
    appendJetCoeffs zC zB (finSigmaFinEquiv.symm u).1 (finSigmaFinEquiv.symm u).2
  have hleft (D : Box m) (i : Fin 1) (j : Fin (C.hi i - C.lo i).toNat) :
      C.appendIdxEquiv D (Fin.natAdd D.dim (C.idx i j)) =
        (C.append D).idx (Fin.castAdd m i) (Fin.cast (by simp [Box.append]) j) := by
    rw [Box.appendIdxEquiv_natAdd]
    exact congrArg (fun p : Σ i, Fin (C.hi i - C.lo i).toNat =>
      (C.append D).idx (Fin.castAdd m p.1) (Fin.cast (by simp [Box.append]) p.2))
      ((finSigmaFinEquiv (n := fun i => (C.hi i - C.lo i).toNat)).symm_apply_apply ⟨i, j⟩)
  have hright (D : Box m) (i : Fin m) (j : Fin (D.hi i - D.lo i).toNat) :
      C.appendIdxEquiv D (Fin.castAdd C.dim (D.idx i j)) =
        (C.append D).idx (Fin.natAdd 1 i) (Fin.cast (by simp [Box.append]) j) := by
    rw [Box.appendIdxEquiv_castAdd]
    exact congrArg (fun p : Σ i, Fin (D.hi i - D.lo i).toNat =>
      (C.append D).idx (Fin.natAdd 1 p.1) (Fin.cast (by simp [Box.append]) p.2))
      ((finSigmaFinEquiv (n := fun i => (D.hi i - D.lo i).toNat)).symm_apply_apply ⟨i, j⟩)
  have hv (i : Fin (1 + m)) (j : Fin ((C.append B').hi i - (C.append B').lo i).toNat) :
      v ((C.append B').idx i j) = appendJetCoeffs zC zB i j := by
    exact congrArg (fun p : Σ i, Fin ((C.append B').hi i - (C.append B').lo i).toNat =>
      appendJetCoeffs zC zB p.1 p.2)
      ((finSigmaFinEquiv (n := fun i => ((C.append B').hi i - (C.append B').lo i).toNat)).symm_apply_apply
        ⟨i, j⟩)
  have hvbase : v ∘ C.appendIdxEquiv B' ∘ Fin.castAdd C.dim =
      fun u => zB (finSigmaFinEquiv.symm u).1 (finSigmaFinEquiv.symm u).2 := by
    funext u
    obtain ⟨⟨i, j⟩, rfl⟩ := (finSigmaFinEquiv (n := fun i => (B'.hi i - B'.lo i).toNat)).surjective u
    change v (C.appendIdxEquiv B' (Fin.castAdd C.dim (B'.idx i j))) = _
    rw [hright, hv]
    simp only [appendJetCoeffs, Fin.addCases_right, Fin.cast_cast, Fin.cast_refl, id_eq]
    exact (congrArg (fun p : Σ i, Fin (B'.hi i - B'.lo i).toNat => zB p.1 p.2)
      ((finSigmaFinEquiv (n := fun i => (B'.hi i - B'.lo i).toNat)).symm_apply_apply ⟨i, j⟩)).symm
  funext i j
  revert j
  refine Fin.addCases (fun i j => ?_) (fun i j => ?_) i
  · let j' : Fin (C.hi i - C.lo i).toNat := Fin.cast (by simp [Box.append]) j
    have hidx : C.appendIdxEquiv B (Fin.natAdd B.dim (C.idx i j')) =
        (C.append B).idx (Fin.castAdd m i) j := by
      rw [hleft]
      simp only [j', Fin.cast_cast, Fin.cast_refl, id_eq]
    simp only [appendJetCoeffs, Fin.addCases_left]
    change MvPolynomial.aeval v (splitPolyAlg g _ _ (MvPolynomial.X ((C.append B).idx _ j))) =
      zC i j'
    rw [← hidx, splitPolyAlg_X_right, MvPolynomial.aeval_X, hleft, hv]
    simp only [appendJetCoeffs, Fin.addCases_left, Fin.cast_cast, Fin.cast_refl, id_eq]
  · let j' : Fin (B.hi i - B.lo i).toNat := Fin.cast (by simp [Box.append]) j
    have hidx : C.appendIdxEquiv B (Fin.castAdd C.dim (B.idx i j')) =
        (C.append B).idx (Fin.natAdd 1 i) j := by
      rw [hright]
      simp only [j', Fin.cast_cast, Fin.cast_refl, id_eq]
    simp only [appendJetCoeffs, Fin.addCases_right]
    change MvPolynomial.aeval v (splitPolyAlg g _ _ (MvPolynomial.X ((C.append B).idx _ j))) =
      polynomialJetCoeffs g zB i j'
    rw [← hidx, splitPolyAlg_aeval_left, hvbase]
    rfl

end LaurentSetting

end SpecializingHK.PaperIII.Section4
