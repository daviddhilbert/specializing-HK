import SpecializingHK.PaperIII.Section4.RelClass

/-! # Coordinate renamings for products and truncations of coefficient spaces -/

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace SpecializingHK.PaperIII.Section4

variable {k : Type} [Field k]

/-- The composite of coordinate renamings is induced by the composite of their index maps. -/
theorem renameMap_comp {l m n : ℕ} (f : Fin l → Fin m) (g : Fin m → Fin n) :
    renameMap (k := k) g ≫ renameMap f = renameMap (g ∘ f) := by
  unfold renameMap
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro x
    simp
  · intro i
    simp

private theorem renameMap_id_aux {m : ℕ} : renameMap (k := k) (id : Fin m → Fin m) = 𝟙 _ := by
  rw [renameMap, ← Spec.map_id]
  congr 1
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext <;> simp

/-- An equivalence of coordinate indices induces an isomorphism of affine spaces. -/
def renameMapIso {m n : ℕ} (e : Fin m ≃ Fin n) : Aff k n ≅ Aff k m where
  hom := renameMap e
  inv := renameMap e.symm
  hom_inv_id := by rw [renameMap_comp, e.self_comp_symm, renameMap_id_aux]
  inv_hom_id := by rw [renameMap_comp, e.symm_comp_self, renameMap_id_aux]

/-- Lifting a coordinate renaming by the identity on the other coordinates gives a pullback square after any reordering. -/
theorem renameMap_split_pullback {m m' p p' d : ℕ} (σ : Fin m → Fin m')
    (u : Fin (m + d) ≃ Fin p) (u' : Fin (m' + d) ≃ Fin p') (τ : Fin p → Fin p')
    (hτ : τ ∘ u = u' ∘ liftRenameIdx σ d) :
    IsPullback (renameMap (k := k) τ) (renameMap (u' ∘ Fin.castAdd d))
      (renameMap (u ∘ Fin.castAdd d)) (renameMap σ) := by
  apply (liftRename_isPullback (k := k) σ d).of_iso' (renameMapIso u') (renameMapIso u)
    (Iso.refl _) (Iso.refl _)
  · change renameMap u' ≫ renameMap (liftRenameIdx σ d) = renameMap τ ≫ renameMap u
    rw [renameMap_comp, renameMap_comp, hτ]
  · change renameMap u' ≫ renameMap (Fin.castAdd d) = _ ≫ 𝟙 _
    rw [Category.comp_id, renameMap_comp]
  · change renameMap u ≫ renameMap (Fin.castAdd d) = _ ≫ 𝟙 _
    rw [Category.comp_id, renameMap_comp]
  · simp

namespace LaurentSetting.Box

/-- The indices of an appended box, with the second block listed first. -/
def appendIdxEquiv {m n : ℕ} (C : Box m) (B : Box n) : Fin (B.dim + C.dim) ≃ Fin (C.append B).dim :=
  finSumFinEquiv.symm.trans <|
    (Equiv.sumComm _ _).trans <|
      (Equiv.sumCongr finSigmaFinEquiv.symm finSigmaFinEquiv.symm).trans <|
        (Equiv.sumCongr (Equiv.sigmaCongrRight fun i => finCongr (by simp [Box.append]))
          (Equiv.sigmaCongrRight fun i => finCongr (by simp [Box.append]))).trans <|
            (Equiv.sumSigmaDistrib fun i =>
              Fin ((C.append B).hi (finSumFinEquiv i) - (C.append B).lo (finSumFinEquiv i)).toNat).symm.trans <|
              (Equiv.sigmaCongrLeft (β := fun i : Fin (m + n) =>
                Fin ((C.append B).hi i - (C.append B).lo i).toNat) finSumFinEquiv).trans
                  (finSigmaFinEquiv (n := fun i => ((C.append B).hi i - (C.append B).lo i).toNat))

/-- The index in the reordered list of the coefficient from the second block. -/
theorem appendIdxEquiv_castAdd {m n : ℕ} (C : Box m) (B : Box n) (u : Fin B.dim) :
    appendIdxEquiv C B (Fin.castAdd C.dim u) =
      (C.append B).idx (Fin.natAdd m (finSigmaFinEquiv.symm u).1)
        (Fin.cast (by simp [Box.append]) (finSigmaFinEquiv.symm u).2) := by
  simp only [appendIdxEquiv, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd]
  rfl

/-- The index in the reordered list of the coefficient from the first block. -/
theorem appendIdxEquiv_natAdd {m n : ℕ} (C : Box m) (B : Box n) (u : Fin C.dim) :
    appendIdxEquiv C B (Fin.natAdd B.dim u) =
      (C.append B).idx (Fin.castAdd n (finSigmaFinEquiv.symm u).1)
        (Fin.cast (by simp [Box.append]) (finSigmaFinEquiv.symm u).2) := by
  simp only [appendIdxEquiv, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd]
  rfl

/-- The index of a coefficient before truncating the box at smaller cutoffs. -/
def truncationIdx {m : ℕ} (B B' : Box m) (hlo : B'.lo = B.lo) (hhi : ∀ i, B.hi i ≤ B'.hi i)
    (u : Fin B.dim) : Fin B'.dim :=
  let p := finSigmaFinEquiv.symm u
  B'.idx p.1 ⟨p.2.1, by
    have hp := p.2.2
    have hc := hhi p.1
    rw [hlo]
    omega⟩

/-- The morphism truncating a box renames the coordinates by inclusion of their indices. -/
theorem truncation_hom {m : ℕ} (B B' : Box m) (hlo : B'.lo = B.lo) (hhi : ∀ i, B.hi i ≤ B'.hi i) :
    (truncation (k := k) B B' hlo hhi).hom = renameMap (truncationIdx B B' hlo hhi) := rfl

/-- Truncation keeps the variable and exponent of each coefficient it retains. -/
theorem truncationIdx_idx {m : ℕ} (B B' : Box m) (hlo : B'.lo = B.lo) (hhi : ∀ i, B.hi i ≤ B'.hi i)
    (i : Fin m) (j : Fin (B.hi i - B.lo i).toNat) :
    truncationIdx B B' hlo hhi (B.idx i j) = B'.idx i
      (Fin.castLE (by rw [hlo]; exact Int.toNat_le_toNat (sub_le_sub_right (hhi i) _)) j) := by
  simp only [truncationIdx, Box.idx]
  exact congrArg (fun p : Σ i, Fin (B.hi i - B.lo i).toNat =>
    B'.idx p.1 (Fin.castLE (by rw [hlo]; exact Int.toNat_le_toNat (sub_le_sub_right (hhi p.1) _)) p.2))
    (finSigmaFinEquiv.symm_apply_apply ⟨i, j⟩)

private theorem appendIdxEquiv_right_idx {m n : ℕ} (C : Box m) (B : Box n)
    (i : Fin n) (j : Fin (B.hi i - B.lo i).toNat) :
    appendIdxEquiv C B (Fin.castAdd C.dim (B.idx i j)) =
      (C.append B).idx (Fin.natAdd m i) (Fin.cast (by simp [Box.append]) j) := by
  rw [appendIdxEquiv_castAdd]
  exact congrArg (fun p : Σ i, Fin (B.hi i - B.lo i).toNat =>
    (C.append B).idx (Fin.natAdd m p.1) (Fin.cast (by simp [Box.append]) p.2))
    (finSigmaFinEquiv.symm_apply_apply ⟨i, j⟩)

private theorem appendIdxEquiv_left_idx {m n : ℕ} (C : Box m) (B : Box n)
    (i : Fin m) (j : Fin (C.hi i - C.lo i).toNat) :
    appendIdxEquiv C B (Fin.natAdd B.dim (C.idx i j)) =
      (C.append B).idx (Fin.castAdd n i) (Fin.cast (by simp [Box.append]) j) := by
  rw [appendIdxEquiv_natAdd]
  exact congrArg (fun p : Σ i, Fin (C.hi i - C.lo i).toNat =>
    (C.append B).idx (Fin.castAdd n p.1) (Fin.cast (by simp [Box.append]) p.2))
    (finSigmaFinEquiv.symm_apply_apply ⟨i, j⟩)

/-- Truncating only the second block of a box fixes the coordinates of the first block. -/
theorem truncationIdx_append {m n : ℕ} (C : Box m) (B B' : Box n)
    (hlo : B'.lo = B.lo) (hhi : ∀ i, B.hi i ≤ B'.hi i)
    (hloP : (C.append B').lo = (C.append B).lo) (hhiP : ∀ i, (C.append B).hi i ≤ (C.append B').hi i) :
    truncationIdx (C.append B) (C.append B') hloP hhiP ∘ appendIdxEquiv C B =
      appendIdxEquiv C B' ∘ liftRenameIdx (truncationIdx B B' hlo hhi) C.dim := by
  funext t
  refine Fin.addCases (fun u => ?_) (fun u => ?_) t
  · obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective u
    change truncationIdx (C.append B) (C.append B') hloP hhiP
        (appendIdxEquiv C B (Fin.castAdd C.dim (B.idx i j))) =
      appendIdxEquiv C B' (liftRenameIdx (truncationIdx B B' hlo hhi) C.dim (Fin.castAdd C.dim (B.idx i j)))
    rw [liftRenameIdx, Fin.addCases_left, appendIdxEquiv_right_idx, truncationIdx_idx, truncationIdx_idx,
      appendIdxEquiv_right_idx]
    rfl
  · obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective u
    change truncationIdx (C.append B) (C.append B') hloP hhiP
        (appendIdxEquiv C B (Fin.natAdd B.dim (C.idx i j))) =
      appendIdxEquiv C B' (liftRenameIdx (truncationIdx B B' hlo hhi) C.dim (Fin.natAdd B.dim (C.idx i j)))
    rw [liftRenameIdx, Fin.addCases_right, appendIdxEquiv_left_idx, truncationIdx_idx, appendIdxEquiv_left_idx]
    rfl

end LaurentSetting.Box

end SpecializingHK.PaperIII.Section4
