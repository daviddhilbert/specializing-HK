import SpecializingHK.PaperIII.Section4.CoefficientLoci

/-! Coordinate orders for the affine fibres of a centripetal step. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SpecializingHK.PaperIII.Section4

section Coordinates

/-- The jet entries outside the translated row, together with the retained RV labels. -/
abbrev FixedCoordinates {n : ℕ} (i : Fin n) (d r : ℕ) :=
  {j : Fin n × Fin d // j.1 ≠ i} ⊕ Fin r

/-- An enumeration of the fixed coordinates in a centripetal step. -/
def fixedIndex {n : ℕ} (i : Fin n) (d r : ℕ) :
    FixedCoordinates i d r ≃ Fin (Fintype.card (FixedCoordinates i d r)) := Fintype.equivFin _

private def rowIndex {n d : ℕ} (i : Fin n) :
    Fin d ≃ {j : Fin n × Fin d // ¬ j.1 ≠ i} where
  toFun j := ⟨(i, j), not_not_intro rfl⟩
  invFun j := j.val.2
  left_inv _ := rfl
  right_inv j := Subtype.ext (Prod.ext (not_not.mp j.property).symm rfl)

private def sourceIndex {n : ℕ} (i : Fin n) (d r : ℕ) :
    (Fin n × Fin d) ⊕ Fin r ≃ FixedCoordinates i d r ⊕ Fin d :=
  (Equiv.sumCongr ((Equiv.sumCompl (fun j : Fin n × Fin d => j.1 ≠ i)).symm.trans
      (Equiv.sumCongr (Equiv.refl _) (rowIndex i).symm)) (Equiv.refl _)).trans
    ((Equiv.sumAssoc _ _ _).trans
      ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans (Equiv.sumAssoc _ _ _).symm))

/-- The source coordinate order with fixed coordinates first and the translated row last. -/
def sourceOrder {n : ℕ} (i : Fin n) (d r : ℕ) :
    Fin (n * d + r) ≃ Fin (Fintype.card (FixedCoordinates i d r) + d) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr finProdFinEquiv.symm (Equiv.refl _)).trans
    ((sourceIndex i d r).trans ((Equiv.sumCongr (fixedIndex i d r) (Equiv.refl _)).trans
      finSumFinEquiv)))

/-- The target coordinate order with fixed coordinates first, followed by the translated row and the branch tag. -/
def targetOrder {n : ℕ} (i : Fin n) (d r : ℕ) :
    Fin (n * d + (1 + r)) ≃ Fin (Fintype.card (FixedCoordinates i d r) + (d + 1)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl _) (finSumFinEquiv.symm.trans
    (Equiv.sumComm _ _))).trans ((Equiv.sumAssoc _ _ _).symm.trans
    ((Equiv.sumCongr (finSumFinEquiv.trans (sourceOrder i d r)) (Equiv.refl _)).trans
      ((Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)).trans
        ((Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans
          finSumFinEquiv))))))

/-- The source order places each field coefficient in its fixed or translated block. -/
theorem sourceOrder_field {n : ℕ} (i q : Fin n) {d r : ℕ} (j : Fin d) :
    sourceOrder i d r (Fin.castAdd r (finProdFinEquiv (q, j))) =
      if h : q ≠ i then Fin.castAdd d (fixedIndex i d r (Sum.inl ⟨(q, j), h⟩))
      else Fin.natAdd _ j := by
  by_cases h : q ≠ i
  · simp [sourceOrder, sourceIndex, h]
  · simp [sourceOrder, sourceIndex, rowIndex, h]

/-- The source order places the retained labels in the fixed block. -/
theorem sourceOrder_label {n : ℕ} (i : Fin n) (d : ℕ) {r : ℕ} (j : Fin r) :
    sourceOrder i d r (Fin.natAdd (n * d) j) =
      Fin.castAdd d (fixedIndex i d r (Sum.inr j)) := by
  simp [sourceOrder, sourceIndex]

/-- The target order places each field coefficient in its fixed or translated block. -/
theorem targetOrder_field {n : ℕ} (i q : Fin n) {d r : ℕ} (j : Fin d) :
    targetOrder i d r (Fin.castAdd (1 + r) (finProdFinEquiv (q, j))) =
      if h : q ≠ i then Fin.castAdd (d + 1) (fixedIndex i d r (Sum.inl ⟨(q, j), h⟩))
      else Fin.natAdd _ (Fin.castAdd 1 j) := by
  by_cases h : q ≠ i <;> simp [targetOrder, sourceOrder_field, h]

/-- The target order places the retained labels in the fixed block. -/
theorem targetOrder_label {n : ℕ} (i : Fin n) (d : ℕ) {r : ℕ} (j : Fin r) :
    targetOrder i d r (Fin.natAdd (n * d) (Fin.natAdd 1 j)) =
      Fin.castAdd (d + 1) (fixedIndex i d r (Sum.inr j)) := by
  simp [targetOrder, sourceOrder_label]

/-- The target order places the branch tag at the end of the translated block. -/
theorem targetOrder_tag {n : ℕ} (i : Fin n) (d r : ℕ) (j : Fin 1) :
    targetOrder i d r (Fin.natAdd (n * d) (Fin.castAdd r j)) = Fin.natAdd _ (Fin.natAdd d j) := by
  simp [targetOrder]

/-- The fixed jet coefficients, with a zero row at the translated coordinate. -/
def fixedJets {n d r : ℕ} {F : Type} [Zero F] (i : Fin n)
    (v : Fin (Fintype.card (FixedCoordinates i d r)) → F) (q : Fin n) (j : Fin d) : F :=
  if hq : q ≠ i then v (fixedIndex i d r (Sum.inl ⟨(q, j), hq⟩)) else 0

/-- The retained RV coefficients read from the fixed coordinates. -/
def fixedLabels {n d r : ℕ} {F : Type} (i : Fin n)
    (v : Fin (Fintype.card (FixedCoordinates i d r)) → F) (j : Fin r) : F :=
  v (fixedIndex i d r (Sum.inr j))

/-- In the original source order, appending a row to the fixed coordinates gives the source jet. -/
theorem sourceOrder_jetCoords {n r : ℕ} {F : Type} [Zero F] (i : Fin n) (l N : ℤ)
    (v : Fin (Fintype.card (FixedCoordinates i (N - l).toNat r)) → F)
    (a : Fin (N - l).toNat → F) :
    (Fin.append v a) ∘ sourceOrder i (N - l).toNat r =
      LaurentSetting.jetCoords l N (Function.update (fixedJets i v) i a) (fixedLabels i v) := by
  funext x
  refine Fin.addCases (fun x => ?_) (fun x => ?_) x
  · obtain ⟨⟨q, j⟩, rfl⟩ := (finProdFinEquiv (m := n) (n := (N - l).toNat)).surjective x
    simp only [Function.comp_apply, sourceOrder_field, LaurentSetting.jetCoords, Fin.append_left]
    change _ = Function.update (fixedJets i v) i a
      (finProdFinEquiv.symm (finProdFinEquiv (q, j))).1
      (finProdFinEquiv.symm (finProdFinEquiv (q, j))).2
    rw [Equiv.symm_apply_apply]
    by_cases hq : q = i
    · subst q
      simp
    · simp [hq, fixedJets]
  · simp [sourceOrder_label, LaurentSetting.jetCoords, fixedLabels]

/-- In the original target order, the row and branch tag complete the target jet. -/
theorem targetOrder_jetCoords {n r : ℕ} {F : Type} [Zero F] (i : Fin n) (l N : ℤ)
    (v : Fin (Fintype.card (FixedCoordinates i (N - l).toNat r)) → F)
    (a : Fin (N - l).toNat → F) (b : Fin 1 → F) :
    (Fin.append v (Fin.append a b)) ∘ targetOrder i (N - l).toNat r =
      LaurentSetting.jetCoords l N (Function.update (fixedJets i v) i a)
        (Fin.append b (fixedLabels i v)) := by
  funext x
  refine Fin.addCases (fun x => ?_) (fun x => ?_) x
  · obtain ⟨⟨q, j⟩, rfl⟩ := (finProdFinEquiv (m := n) (n := (N - l).toNat)).surjective x
    simp only [Function.comp_apply, targetOrder_field, LaurentSetting.jetCoords, Fin.append_left]
    change _ = Function.update (fixedJets i v) i a
      (finProdFinEquiv.symm (finProdFinEquiv (q, j))).1
      (finProdFinEquiv.symm (finProdFinEquiv (q, j))).2
    rw [Equiv.symm_apply_apply]
    by_cases hq : q = i
    · subst q
      simp
    · simp [hq, fixedJets]
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) x
    · simp [targetOrder_tag, LaurentSetting.jetCoords]
    · simp [targetOrder_label, LaurentSetting.jetCoords, fixedLabels]

end Coordinates

end SpecializingHK.PaperIII.Section4
