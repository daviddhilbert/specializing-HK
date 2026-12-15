import SpecializingHK.PaperIII.Section4.BaseChangeKAux1

/-! Reduced pullbacks for restriction to a fibre of an affine base. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open AlgebraicGeometry CategoryTheory DiamondIntegral.Section5

namespace SpecializingHK.PaperIII.Section4

attribute [local instance] reducedPullback_isReduced
attribute [local simp] reducedPullbackLift_fst reducedPullbackLift_snd
  reducedPullbackLift_fst_assoc reducedPullbackLift_snd_assoc

section Fibre

variable {k F : Type} [Field k] [Field F] [Algebra k F] {m : ℕ}
variable {X D Q : Scheme.{0}} (f : X ⟶ Aff k m) (ρ : Aff k m ⟶ D)
variable (p : Spec (CommRingCat.of F) ⟶ D)

set_option maxHeartbeats 600000 in
/-- Inside the fibre over `p`, taking the reduced fibre over an affine point is equivalent to
taking the reduced fibre over its composite with the affine base change. -/
theorem reducedFibre_affBaseChange
    (a : reducedPullback (f ≫ ρ) p ⟶ Aff F m) (q : Q ⟶ Aff F m)
    (ha : a ≫ affBaseChange F m = reducedPullbackFst (f ≫ ρ) p ≫ f)
    (has : a ≫ affStr F m = reducedPullbackSnd (f ≫ ρ) p)
    (hq : q ≫ affBaseChange F m ≫ ρ = q ≫ affStr F m ≫ p) :
    ∃ j : reducedPullback a q ≅ reducedPullback f (q ≫ affBaseChange F m),
      j.hom ≫ reducedPullbackFst f (q ≫ affBaseChange F m) =
        reducedPullbackFst a q ≫ reducedPullbackFst (f ≫ ρ) p ∧
      j.hom ≫ reducedPullbackSnd f (q ≫ affBaseChange F m) = reducedPullbackSnd a q := by
  let b := affBaseChange (k := k) F m
  let s := affStr F m
  let f₁ := reducedPullbackFst (f ≫ ρ) p
  let f₂ := reducedPullbackSnd (f ≫ ρ) p
  let a₁ := reducedPullbackFst a q
  let a₂ := reducedPullbackSnd a q
  let x₁ := reducedPullbackFst f (q ≫ b)
  let x₂ := reducedPullbackSnd f (q ≫ b)
  have ha₁ : a₁ ≫ f₁ ≫ f = a₂ ≫ q ≫ b := by
    rw [← ha, ← Category.assoc a₁, reducedPullback_condition a q, Category.assoc]
  have ha₂ : a₁ ≫ f₂ = a₂ ≫ q ≫ s := by
    change a₁ ≫ reducedPullbackSnd (f ≫ ρ) p = a₂ ≫ q ≫ affStr F m
    rw [← has, ← Category.assoc a₁, reducedPullback_condition a q, Category.assoc]
  let u := reducedPullbackLift f (q ≫ b) (a₁ ≫ f₁) a₂ (by simpa only [Category.assoc] using ha₁)
  have hx : x₁ ≫ f = x₂ ≫ q ≫ b := reducedPullback_condition f (q ≫ b)
  let w := reducedPullbackLift (f ≫ ρ) p x₁ (x₂ ≫ q ≫ s) (by
    simp only [← Category.assoc x₁, hx]
    simpa only [Category.assoc, b, s] using congrArg (fun z => x₂ ≫ z) hq)
  have hw : w ≫ a = x₂ ≫ q := by
    apply affBaseChange_hom_ext (k := k) F m
    · simp only [Category.assoc, has, w, reducedPullbackLift_snd, s]
    · simp only [Category.assoc, ha, w, reducedPullbackLift_fst_assoc, hx, b]
  let v := reducedPullbackLift a q w x₂ hw
  refine ⟨⟨u, v, ?_, ?_⟩, ?_, ?_⟩
  · apply reducedPullback_hom_ext a q
    · change (u ≫ v) ≫ a₁ = 𝟙 _ ≫ a₁
      simp only [Category.assoc, v, a₁, reducedPullbackLift_fst, Category.id_comp]
      apply reducedPullback_hom_ext (f ≫ ρ) p
      · change (u ≫ w) ≫ f₁ = a₁ ≫ f₁
        simp [Category.assoc, w, f₁, u, x₁]
      · change (u ≫ w) ≫ f₂ = a₁ ≫ f₂
        simpa only [Category.assoc, w, f₂, u, x₂, reducedPullbackLift_snd,
          reducedPullbackLift_snd_assoc] using ha₂.symm
    · change (u ≫ v) ≫ a₂ = 𝟙 _ ≫ a₂
      simp [Category.assoc, v, u, a₂, x₂]
  · apply reducedPullback_hom_ext f (q ≫ b)
    · change (v ≫ u) ≫ x₁ = 𝟙 _ ≫ x₁
      simp [Category.assoc, u, v, w, a₁, f₁, x₁]
    · change (v ≫ u) ≫ x₂ = 𝟙 _ ≫ x₂
      simp [Category.assoc, v, u, a₂, x₂]
  · change u ≫ x₁ = a₁ ≫ f₁
    exact reducedPullbackLift_fst _ _ _ _ _
  · change u ≫ x₂ = a₂
    exact reducedPullbackLift_snd _ _ _ _ _

end Fibre

section Piece

variable {k F : Type} [Field k] [Field F] [Algebra k F] {m : ℕ}
variable {X W D : Scheme.{0}} [IsReduced W]
variable (f : X ⟶ Aff k m) [IsImmersion f] (ρ : Aff k m ⟶ D)
variable (p : Spec (CommRingCat.of F) ⟶ D)

set_option maxHeartbeats 500000 in
/-- Restricting an immersed piece to a fibre gives its inverse image piece in the affine space
over the residue field. -/
theorem reducedPiece_affBaseChange
    [IsReduced X] (a : reducedPullback (f ≫ ρ) p ⟶ Aff F m) (i : W ⟶ Aff F m) [IsImmersion i]
    (ha : a ≫ affBaseChange F m = reducedPullbackFst (f ≫ ρ) p ≫ f)
    (has : a ≫ affStr F m = reducedPullbackSnd (f ≫ ρ) p)
    (hi : i ≫ affBaseChange F m ≫ ρ = i ≫ affStr F m ≫ p)
    (hin : Set.range a ⊆ Set.range i)
    (hout : Set.range (i ≫ affBaseChange F m) ⊆ Set.range f) :
    ∃ j : reducedPullback (f ≫ ρ) p ≅ W, j.hom ≫ i = a := by
  let b := affBaseChange (k := k) F m
  let s := affStr F m
  let f₁ := reducedPullbackFst (f ≫ ρ) p
  let f₂ := reducedPullbackSnd (f ≫ ρ) p
  let u := reducedImmersionLift i a hin
  have hu : u ≫ i = a := reducedImmersionLift_fac i a hin
  let w := reducedImmersionLift f (i ≫ b) hout
  have hw : w ≫ f = i ≫ b := reducedImmersionLift_fac f (i ≫ b) hout
  let v := reducedPullbackLift (f ≫ ρ) p w (i ≫ s) (by
    rw [← Category.assoc w, hw]
    simpa only [Category.assoc, b, s] using hi)
  have hv : v ≫ a = i := by
    apply affBaseChange_hom_ext (k := k) F m
    · simp only [Category.assoc, has, v, reducedPullbackLift_snd, s]
    · simp only [Category.assoc, ha, v, reducedPullbackLift_fst_assoc, hw, b]
  refine ⟨⟨u, v, ?_, ?_⟩, hu⟩
  · apply reducedPullback_hom_ext (f ≫ ρ) p
    · change (u ≫ v) ≫ f₁ = 𝟙 _ ≫ f₁
      apply (cancel_mono f).mp
      simp only [Category.assoc, v, f₁, reducedPullbackLift_fst_assoc, Category.id_comp]
      rw [hw, ← Category.assoc, hu, ha]
    · change (u ≫ v) ≫ f₂ = 𝟙 _ ≫ f₂
      simp only [Category.assoc, v, f₂, reducedPullbackLift_snd, Category.id_comp]
      rw [← Category.assoc, hu, has]
  · apply (cancel_mono i).mp
    rw [Category.assoc, hu, hv, Category.id_comp]

end Piece

section Product

variable {k F : Type} [Field k] [Field F] [Algebra k F] {m : ℕ}
variable {X Y D : Scheme.{0}} (f : X ⟶ Aff k m) (g : Y ⟶ Aff k m)
variable (ρ : Aff k m ⟶ D) (p : Spec (CommRingCat.of F) ⟶ D)

set_option maxHeartbeats 800000 in
/-- The product of two restricted schemes over the new affine base is the restriction of their
product over the original affine base. The isomorphism respects both projections and the map to
the new base. -/
theorem reducedProd_affBaseChange
    (a : reducedPullback (f ≫ ρ) p ⟶ Aff F m)
    (b : reducedPullback (g ≫ ρ) p ⟶ Aff F m)
    (c : reducedPullback ((reducedPullbackFst f g ≫ f) ≫ ρ) p ⟶ Aff F m)
    (ha : a ≫ affBaseChange F m = reducedPullbackFst (f ≫ ρ) p ≫ f)
    (hb : b ≫ affBaseChange F m = reducedPullbackFst (g ≫ ρ) p ≫ g)
    (hc : c ≫ affBaseChange F m =
      reducedPullbackFst ((reducedPullbackFst f g ≫ f) ≫ ρ) p ≫ reducedPullbackFst f g ≫ f)
    (has : a ≫ affStr F m = reducedPullbackSnd (f ≫ ρ) p)
    (hbs : b ≫ affStr F m = reducedPullbackSnd (g ≫ ρ) p)
    (hcs : c ≫ affStr F m = reducedPullbackSnd ((reducedPullbackFst f g ≫ f) ≫ ρ) p) :
    ∃ j : reducedPullback ((reducedPullbackFst f g ≫ f) ≫ ρ) p ≅ reducedPullback a b,
      j.hom ≫ reducedPullbackFst a b ≫ reducedPullbackFst (f ≫ ρ) p =
        reducedPullbackFst ((reducedPullbackFst f g ≫ f) ≫ ρ) p ≫ reducedPullbackFst f g ∧
      j.hom ≫ reducedPullbackSnd a b ≫ reducedPullbackFst (g ≫ ρ) p =
        reducedPullbackFst ((reducedPullbackFst f g ≫ f) ≫ ρ) p ≫ reducedPullbackSnd f g ∧
      j.hom ≫ reducedPullbackFst a b ≫ a = c := by
  let z := (reducedPullbackFst f g ≫ f) ≫ ρ
  let z₁ := reducedPullbackFst z p
  let z₂ := reducedPullbackSnd z p
  let a₁ := reducedPullbackFst (f ≫ ρ) p
  let a₂ := reducedPullbackSnd (f ≫ ρ) p
  let b₁ := reducedPullbackFst (g ≫ ρ) p
  let b₂ := reducedPullbackSnd (g ≫ ρ) p
  let l := reducedPullbackFst a b
  let r := reducedPullbackSnd a b
  have hz : z₁ ≫ z = z₂ ≫ p := reducedPullback_condition z p
  have hlr : l ≫ a = r ≫ b := reducedPullback_condition a b
  have hx : l ≫ a₁ ≫ f = r ≫ b₁ ≫ g := by
    rw [← ha, ← hb, ← Category.assoc l, ← Category.assoc r, hlr]
  have hs : l ≫ a₂ = r ≫ b₂ := by
    change l ≫ reducedPullbackSnd (f ≫ ρ) p = r ≫ reducedPullbackSnd (g ≫ ρ) p
    rw [← has, ← hbs, ← Category.assoc l, ← Category.assoc r, hlr]
  let u₁ := reducedPullbackLift (f ≫ ρ) p (z₁ ≫ reducedPullbackFst f g) z₂ (by
    simpa only [z, Category.assoc] using hz)
  let u₂ := reducedPullbackLift (g ≫ ρ) p (z₁ ≫ reducedPullbackSnd f g) z₂ (by
    rw [Category.assoc, ← Category.assoc (reducedPullbackSnd f g), ← reducedPullback_condition f g]
    exact hz)
  have hu₁ : u₁ ≫ a = c := by
    apply affBaseChange_hom_ext (k := k) F m
    · simp only [Category.assoc, has, hcs, u₁, reducedPullbackLift_snd, z₂, z]
    · simp only [Category.assoc, ha, hc, u₁, reducedPullbackLift_fst_assoc, z₁, z]
  have hu₂ : u₂ ≫ b = c := by
    apply affBaseChange_hom_ext (k := k) F m
    · simp only [Category.assoc, hbs, hcs, u₂, reducedPullbackLift_snd, z₂, z]
    · simp only [Category.assoc, hb, hc, u₂, reducedPullbackLift_fst_assoc]
      change (z₁ ≫ reducedPullbackSnd f g) ≫ g = z₁ ≫ reducedPullbackFst f g ≫ f
      rw [Category.assoc, ← reducedPullback_condition f g]
  let u := reducedPullbackLift a b u₁ u₂ (hu₁.trans hu₂.symm)
  let w := reducedPullbackLift f g (l ≫ a₁) (r ≫ b₁) (by simpa only [Category.assoc] using hx)
  let v := reducedPullbackLift z p w (l ≫ a₂) (by
    change w ≫ (reducedPullbackFst f g ≫ f) ≫ ρ = (l ≫ a₂) ≫ p
    simp only [Category.assoc, w, reducedPullbackLift_fst_assoc]
    change l ≫ (a₁ ≫ f) ≫ ρ = l ≫ a₂ ≫ p
    simpa only [Category.assoc] using congrArg (fun v => l ≫ v) (reducedPullback_condition (f ≫ ρ) p))
  refine ⟨⟨u, v, ?_, ?_⟩, ?_, ?_, ?_⟩
  · apply reducedPullback_hom_ext z p
    · change (u ≫ v) ≫ z₁ = 𝟙 _ ≫ z₁
      simp only [Category.assoc, v, z₁, reducedPullbackLift_fst, Category.id_comp]
      apply reducedPullback_hom_ext f g
      · simp [Category.assoc, w, l, a₁, u, u₁, z₁]
      · simp [Category.assoc, w, r, b₁, u, u₂, z₁]
    · simp [Category.assoc, v, l, a₂, u, u₁, z₂]
  · apply reducedPullback_hom_ext a b
    · change (v ≫ u) ≫ l = 𝟙 _ ≫ l
      simp only [Category.assoc, u, l, reducedPullbackLift_fst, Category.id_comp]
      apply reducedPullback_hom_ext (f ≫ ρ) p
      · simp [Category.assoc, u₁, v, z₁, w, a₁, l]
      · simp [Category.assoc, u₁, v, z₂, a₂, l]
    · change (v ≫ u) ≫ r = 𝟙 _ ≫ r
      simp only [Category.assoc, u, r, reducedPullbackLift_snd, Category.id_comp]
      apply reducedPullback_hom_ext (g ≫ ρ) p
      · simp [Category.assoc, u₂, v, z₁, w, b₁, r]
      · simpa [Category.assoc, u₂, v, z₂, b₂, r] using hs
  · simp [u, u₁, z₁, z]
  · simp [u, u₂, z₁, z]
  · simpa only [u, reducedPullbackLift_fst_assoc] using hu₁

end Product

end SpecializingHK.PaperIII.Section4
