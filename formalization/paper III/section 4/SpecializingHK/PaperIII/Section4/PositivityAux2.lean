import SpecializingHK.PaperIII.Section4.Rel

/-!
# Sign changes on affine coefficient spaces
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace SpecializingHK.PaperIII.Section4.LaurentSetting

variable (k : Type) [Field k]

/-- The polynomial substitution negating the variables selected by the given predicate. -/
def signedAlg {d : ℕ} (neg : Fin d → Prop) [DecidablePred neg] :
    MvPolynomial (Fin d) k →ₐ[k] MvPolynomial (Fin d) k :=
  MvPolynomial.aeval (fun i => if neg i then -MvPolynomial.X i else MvPolynomial.X i)

/-- The affine map that negates the selected coordinates. -/
def signedMap {d : ℕ} (neg : Fin d → Prop) [DecidablePred neg] : Aff k d ⟶ Aff k d :=
  Spec.map (CommRingCat.ofHom (signedAlg k neg).toRingHom)

variable {k}

/-- The affine sign change preserves the structure morphism to the base field. -/
theorem signedMap_over {d : ℕ} (neg : Fin d → Prop) [DecidablePred neg] :
    signedMap k neg ≫ affStr k d = affStr k d := by
  rw [signedMap, affStr, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact (signedAlg k neg).commutes a

/-- Changing the signs of the selected coordinates twice gives the identity. -/
theorem signedMap_involutive {d : ℕ} (neg : Fin d → Prop) [DecidablePred neg] :
    signedMap k neg ≫ signedMap k neg = 𝟙 (Aff k d) := by
  have h : (signedAlg k neg).comp (signedAlg k neg) = AlgHom.id k _ := by
    apply MvPolynomial.algHom_ext
    intro i
    by_cases hi : neg i <;> simp [signedAlg, hi]
  rw [signedMap, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  exact CommRingCat.hom_ext (congrArg AlgHom.toRingHom h)

/-- The affine sign change is an isomorphism with itself as inverse. -/
def signedMap_iso {d : ℕ} (neg : Fin d → Prop) [DecidablePred neg] : Aff k d ≅ Aff k d where
  hom := signedMap k neg
  inv := signedMap k neg
  hom_inv_id := signedMap_involutive neg
  inv_hom_id := signedMap_involutive neg

/-- The morphism changing selected signs has an inverse in the category of schemes. -/
instance {d : ℕ} (neg : Fin d → Prop) [DecidablePred neg] : IsIso (signedMap k neg) :=
  (signedMap_iso neg).isIso_hom

/-- The affine sign change negates the selected entries of a tuple over a field extension. -/
theorem signedMap_tuplePoint {F : Type} [Field F] [Algebra k F] {d : ℕ}
    (neg : Fin d → Prop) [DecidablePred neg] (v : Fin d → F) :
    signedMap k neg (tuplePoint (k := k) v) =
      tuplePoint (k := k) (fun i => if neg i then -v i else v i) := by
  rw [signedMap, specMap_algHom_tuplePoint]
  congr 1
  funext i
  by_cases hi : neg i <;> simp [signedAlg, hi]

/-- Pulling back a polynomial global function along a sign change substitutes the signed variables. -/
theorem signedMap_appTop_polyGlobal {d : ℕ} (neg : Fin d → Prop) [DecidablePred neg]
    (p : MvPolynomial (Fin d) k) :
    (signedMap k neg).appTop.hom (polyGlobal p) = polyGlobal (signedAlg k neg p) :=
  specMap_appTop_polyGlobal (signedAlg k neg).toRingHom p

/-- A coordinate map commutes with sign changes when each coordinate and its image have the same sign. -/
theorem signedMap_renameMap {d e : ℕ} (neg : Fin d → Prop) (neg' : Fin e → Prop)
    [DecidablePred neg] [DecidablePred neg'] (ι : Fin e → Fin d) (hι : ∀ i, neg (ι i) ↔ neg' i) :
    signedMap k neg ≫ renameMap (k := k) ι = renameMap (k := k) ι ≫ signedMap k neg' := by
  have h : (signedAlg k neg).comp (MvPolynomial.rename ι) =
      (MvPolynomial.rename ι).comp (signedAlg k neg') := by
    apply MvPolynomial.algHom_ext
    intro i
    by_cases hi : neg' i
    · simp [signedAlg, hi, (hι i).mpr hi]
    · have hd : ¬ neg (ι i) := fun h => hi ((hι i).mp h)
      simp [signedAlg, hi, hd]
  rw [signedMap, renameMap, signedMap, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (congrArg AlgHom.toRingHom h)

/-- A coefficient index is selected when it belongs to the phase variable in the first coordinate. -/
abbrev phaseCoeffSign {m : ℕ} (B : Box (1 + m)) (i : Fin B.dim) : Prop :=
  (finSigmaFinEquiv.symm i).1.val = 0

/-- The polynomial substitution negating the coefficients of the phase variable. -/
def flipCoeffAlg {m : ℕ} (B : Box (1 + m)) :
    MvPolynomial (Fin B.dim) k →ₐ[k] MvPolynomial (Fin B.dim) k :=
  signedAlg k (phaseCoeffSign B)

/-- Negate the coefficients of the phase variable, leaving the other coefficients fixed. -/
def flipCoeff {m : ℕ} (B : Box (1 + m)) :
    ConsSet.Hom (coeffSpace (k := k) B) (coeffSpace B) :=
  ⟨signedMap k (phaseCoeffSign B), signedMap_over _, fun _ _ => Set.mem_univ _⟩

/-- Selecting a box coordinate by its variable and degree tests the sign of that variable. -/
theorem phaseCoeffSign_idx {m : ℕ} (B : Box (1 + m)) (i : Fin (1 + m))
    (j : Fin (B.hi i - B.lo i).toNat) : phaseCoeffSign B (B.idx i j) ↔ i.val = 0 := by
  simp only [phaseCoeffSign, Box.idx, Equiv.symm_apply_apply]

/-- Negating the phase coefficients preserves the projection to the other variables. -/
theorem flipCoeff_dropPhase {m : ℕ} (l H : ℤ) (hlH : l < H) (B : Box m) :
    (flipCoeff (k := k) (phaseBox l H hlH B)).hom ≫ (dropPhase (k := k) l H hlH B).hom =
      (dropPhase (k := k) l H hlH B).hom := by
  let P := Box.const 1 l H hlH
  have hsign (i : Fin B.dim) : ¬ phaseCoeffSign (phaseBox l H hlH B) (Box.appendRightIdx P B i) := by
    change ¬ phaseCoeffSign (P.append B) (Box.appendRightIdx P B i)
    rw [Box.appendRightIdx, phaseCoeffSign_idx, Fin.val_natAdd]
    omega
  have h : (flipCoeffAlg (k := k) (phaseBox l H hlH B)).comp
      (MvPolynomial.rename (Box.appendRightIdx P B)) = MvPolynomial.rename (Box.appendRightIdx P B) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, MvPolynomial.rename_X, flipCoeffAlg,
      signedAlg, MvPolynomial.aeval_X, ite_eq_right (hsign i)]
    exact (MvPolynomial.rename_X (R := k) (Box.appendRightIdx P B) i).symm
  change Spec.map (CommRingCat.ofHom (flipCoeffAlg (k := k) _).toRingHom) ≫
      renameMap (k := k) (Box.appendRightIdx P B) = renameMap (k := k) (Box.appendRightIdx P B)
  rw [renameMap, ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (congrArg AlgHom.toRingHom h)

private theorem polyGlobal_neg {d : ℕ} (p : MvPolynomial (Fin d) k) :
    polyGlobal (-p) = -polyGlobal p :=
  RingHom.map_neg _ _

/-- The degree-zero coefficient of the phase variable changes sign under phase negation. -/
theorem flipCoeff_degZeroPhase {m : ℕ} (l H : ℤ) (hlH : l < H) (hl : l ≤ 0) (hH : 0 < H)
    (B : Box m) :
    (flipCoeff (k := k) (phaseBox l H hlH B)).hom.appTop.hom
      (polyGlobal (degZeroPhase l H hlH hl hH B)) =
      -polyGlobal (degZeroPhase l H hlH hl hH B) := by
  change (signedMap k _).appTop.hom (polyGlobal _) = -polyGlobal _
  rw [signedMap_appTop_polyGlobal]
  have h (i : Fin (Box.const 1 l H hlH).dim) :
      phaseCoeffSign (phaseBox l H hlH B) (Box.appendLeftIdx (Box.const 1 l H hlH) B i) := by
    change phaseCoeffSign ((Box.const 1 l H hlH).append B) (Box.appendLeftIdx (Box.const 1 l H hlH) B i)
    rw [Box.appendLeftIdx, phaseCoeffSign_idx, Fin.val_castAdd]
    exact Nat.lt_one_iff.mp (finSigmaFinEquiv.symm i).1.isLt
  unfold degZeroPhase
  rw [signedAlg, MvPolynomial.aeval_X, ite_eq_left (h _), polyGlobal_neg]

end SpecializingHK.PaperIII.Section4.LaurentSetting
