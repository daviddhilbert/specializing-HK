import SpecializingHK.PaperIII.Section4.Varieties

/-!
# Paper III, Section 4: constructions of varieties over constructible sets

* `Variety.ofImmersion`: a reduced scheme with an immersion into a variety is a variety;
  `RelVar.ofImmersion`: it is a variety over `D` with the restricted map and phase.
* `RelVar.prod`: the product in `K_0(Var_D)`, the reduced fibre product over the ambient affine
  space, with the sum of the phases.
* `RelVar.timesLine`: `Y × 𝔸^1` with the phase `g ∘ pr₁ + pr₂`, for the relation
  `[Y × 𝔸^1, g ∘ pr₁ + pr₂] = 0` of `K_0^exp(Var_D)`.
* `RelVar.push`: the push-forward along a morphism of constructible sets.
* `RelVar.fibre`: the fibre over a scheme point `p` of `D`, the **reduced** fibre product with
  `Spec κ(p)` (the plain fibre product can be non-reduced), a variety over `κ(p)`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open DiamondIntegral.Section5

namespace SpecializingHK.PaperIII.Section4

attribute [local instance] schemeReduction_isReduced schemeReductionMap_isClosedImmersion

variable {k : Type} [Field k]

/-! ### Varieties from immersions and fibre products -/

namespace Variety

/-- A variety is a Noetherian topological space. -/
theorem noetherianSpace (V : Variety k) : TopologicalSpace.NoetherianSpace V.X := by
  have : IsLocallyNoetherian V.X := LocallyOfFiniteType.isLocallyNoetherian V.str
  have : IsNoetherian V.X := ⟨⟩
  infer_instance

/-- A reduced scheme with an immersion into a variety is a variety. -/
def ofImmersion (V : Variety k) {Y : Scheme.{0}} [IsReduced Y] (f : Y ⟶ V.X) [IsImmersion f] :
    Variety k where
  X := Y
  str := f ≫ V.str
  lft := inferInstance
  compact := by
    have := V.noetherianSpace
    have : TopologicalSpace.NoetherianSpace Y := f.isEmbedding.isInducing.noetherianSpace
    infer_instance
  sep := inferInstance
  red := inferInstance

/-- The reduced fibre product of two varieties over an affine `k`-scheme `Z` (in the paper: the
affine space `𝔸^m_k`, or `Spec k`), along `k`-morphisms, is a variety, with the structure morphism
through the first factor. -/
def reducedProd (V W : Variety k) {Z : Scheme.{0}} [IsAffine Z] (s : Z ⟶ Spec (CommRingCat.of k))
    (f : V.X ⟶ Z) (g : W.X ⟶ Z) (hf : f ≫ s = V.str) (hg : g ≫ s = W.str) : Variety k where
  X := reducedPullback f g
  str := reducedPullbackFst f g ≫ V.str
  lft := by
    have : LocallyOfFiniteType (g ≫ s) := hg.symm ▸ W.lft
    have : LocallyOfFiniteType g := locallyOfFiniteType_of_comp g s
    unfold reducedPullbackFst
    infer_instance
  compact := by
    have := W.noetherianSpace
    exact QuasiCompact.compactSpace_of_compactSpace (schemeReductionMap (pullback f g))
  sep := by
    have : IsSeparated (f ≫ s) := hf.symm ▸ V.sep
    have : IsSeparated f := IsSeparated.of_comp f s
    rw [← hf, ← Category.assoc, reducedPullback_condition, Category.assoc, hg]
    unfold reducedPullbackSnd
    infer_instance
  red := reducedPullback_isReduced f g

end Variety

/-! ### The affine line and its coordinate -/

/-- The coordinate `T` of `𝔸^1_k`, a global function. -/
def lineCoord : Γ(Aff k 1, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 1) k))).inv.hom (MvPolynomial.X 0)

/-- `𝔸^1_k` as a variety. -/
def Variety.line : Variety k where
  X := Aff k 1
  str := affStr k 1
  lft := by
    unfold affStr
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  compact := inferInstance
  sep := by
    unfold affStr
    infer_instance
  red := by
    have : _root_.IsReduced (CommRingCat.of (MvPolynomial (Fin 1) k)) :=
      inferInstanceAs (_root_.IsReduced (MvPolynomial (Fin 1) k))
    infer_instance

namespace RelVar

variable {D : ConsSet k}

/-- A reduced scheme with an immersion into a variety over `D` is a variety over `D`, with the
restricted map and phase. -/
def ofImmersion (Y : RelVar D) {Z : Scheme.{0}} [IsReduced Z] (f : Z ⟶ Y.Y.X) [IsImmersion f] :
    RelVar D where
  Y := Y.Y.ofImmersion f
  map := f ≫ Y.map
  over := by
    change (f ≫ Y.map) ≫ affStr k D.dim = f ≫ Y.Y.str
    rw [Category.assoc, Y.over]
  mem := fun z => Y.mem (f z)
  phase := (f.appTop).hom Y.phase

/-- The inclusion of `ofImmersion` as a morphism over `D`. -/
def ofImmersionHom (Y : RelVar D) {Z : Scheme.{0}} [IsReduced Z] (f : Z ⟶ Y.Y.X)
    [IsImmersion f] : Hom (Y.ofImmersion f) Y where
  hom := f
  over := rfl
  phase := rfl

/-- The **product** of two varieties over `D`: the reduced fibre product over the ambient affine
space (equivalently over `D`), with the phase `g ∘ pr₁ + g' ∘ pr₂`. -/
def prod (Y Y' : RelVar D) : RelVar D where
  Y := Variety.reducedProd Y.Y Y'.Y (affStr k D.dim) Y.map Y'.map Y.over Y'.over
  map := reducedPullbackFst Y.map Y'.map ≫ Y.map
  over := by
    change (reducedPullbackFst Y.map Y'.map ≫ Y.map) ≫ affStr k D.dim =
      reducedPullbackFst Y.map Y'.map ≫ Y.Y.str
    rw [Category.assoc, Y.over]
  mem := fun z => Y.mem _
  phase := ((reducedPullbackFst Y.map Y'.map).appTop).hom Y.phase +
    ((reducedPullbackSnd Y.map Y'.map).appTop).hom Y'.phase

/-- `Y × 𝔸^1` over `D` (through the first factor), with the phase `g ∘ pr₁ + pr₂`. The relation
`[Y × 𝔸^1, g ∘ pr₁ + pr₂] = 0` of `K_0^exp(Var_D)` is on these. -/
def timesLine (Y : RelVar D) : RelVar D where
  Y := Variety.reducedProd Y.Y (Variety.line (k := k)) (𝟙 _) Y.Y.str (affStr k 1)
    (Category.comp_id _) (Category.comp_id _)
  map := reducedPullbackFst Y.Y.str (affStr k 1) ≫ Y.map
  over := by
    change (reducedPullbackFst Y.Y.str (affStr k 1) ≫ Y.map) ≫ affStr k D.dim =
      reducedPullbackFst Y.Y.str (affStr k 1) ≫ Y.Y.str
    rw [Category.assoc, Y.over]
  mem := fun z => Y.mem _
  phase := ((reducedPullbackFst Y.Y.str (affStr k 1)).appTop).hom Y.phase +
    ((reducedPullbackSnd Y.Y.str (affStr k 1)).appTop).hom lineCoord

end RelVar

/-! ### Morphisms of constructible sets and push-forward -/

/-- A **morphism of constructible sets** `D' → D` over `k`: a `k`-morphism of the ambient affine
spaces that maps `D'` into `D` (truncations, zero-paddings, projections and affine maps of the
coefficient spaces in the paper are of this form). -/
structure ConsSet.Hom (D' D : ConsSet k) where
  /-- the morphism of the ambient affine spaces -/
  hom : Aff k D'.dim ⟶ Aff k D.dim
  over : hom ≫ affStr k D.dim = affStr k D'.dim
  mapsTo : ∀ x ∈ D'.carrier, hom x ∈ D.carrier

/-- The push-forward of a variety over `D'` along a morphism `ρ : D' → D`: the same variety and
phase, with the map composed with `ρ`. -/
def RelVar.push {D' D : ConsSet k} (ρ : ConsSet.Hom D' D) (Y : RelVar D') : RelVar D where
  Y := Y.Y
  map := Y.map ≫ ρ.hom
  over := by rw [Category.assoc, ρ.over, Y.over]
  mem := fun y => ρ.mapsTo _ (Y.mem y)
  phase := Y.phase

/-! ### Residue fields and fibres at scheme points -/

/-- The residue field `κ(p)` of a scheme point `p` of `𝔸^m_k` (Mathlib's `Scheme.residueField`). -/
abbrev ResField (m : ℕ) (p : Aff k m) : Type := (Aff k m).residueField p

/-- The `k`-algebra structure of `κ(p)`. -/
instance (m : ℕ) (p : Aff k m) : Algebra k (ResField m p) :=
  RingHom.toAlgebra (((Aff k m).Γevaluation p).hom.comp
    ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin m) k))).inv.hom.comp
      (algebraMap k (MvPolynomial (Fin m) k))))

/-- `Spec κ(p) → 𝔸^m_k` is a morphism over `k`. -/
theorem fromSpecResidueField_over (m : ℕ) (p : Aff k m) :
    (Aff k m).fromSpecResidueField p ≫ affStr k m =
      Spec.map (CommRingCat.ofHom (algebraMap k (ResField m p))) := by
  let R : CommRingCat := CommRingCat.of (MvPolynomial (Fin m) k)
  unfold affStr
  rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField R p, Category.assoc,
    ← Spec.map_comp, ← Spec.map_comp, Category.assoc,
    Scheme.Spec.algebraMap_residueFieldIso_inv R p]
  rfl

/-- `𝔸^0_F → Spec F` is an isomorphism. -/
instance (F : Type) [Field F] : IsIso (affStr F 0) := by
  let e : CommRingCat.of F ≅ CommRingCat.of (MvPolynomial (Fin 0) F) :=
    (MvPolynomial.isEmptyAlgEquiv F (Fin 0)).symm.toRingEquiv.toCommRingCatIso
  have he : CommRingCat.ofHom (algebraMap F (MvPolynomial (Fin 0) F)) = e.hom := by
    ext x
    simp [e, MvPolynomial.algebraMap_eq]
  unfold affStr
  rw [he]
  infer_instance

/-- The **fibre** of a variety over `D` at a scheme point `p` of `𝔸^m_k` (in the paper, `p ∈ D`):
the reduced fibre product `(Y ×_{𝔸^m} Spec κ(p))_red`, a variety over `κ(p)`, with the pulled-back
phase. The plain fibre product can be non-reduced; reducing it does not change the class. -/
def RelVar.fibre {D : ConsSet k} (Y : RelVar D) (p : Aff k D.dim) :
    RelVar (ConsSet.pt (ResField D.dim p)) where
  Y :=
    { X := reducedPullback Y.map ((Aff k D.dim).fromSpecResidueField p)
      str := reducedPullbackSnd Y.map ((Aff k D.dim).fromSpecResidueField p)
      lft := by
        have : LocallyOfFiniteType (Y.map ≫ affStr k D.dim) := Y.over.symm ▸ Y.Y.lft
        have : LocallyOfFiniteType Y.map := locallyOfFiniteType_of_comp Y.map (affStr k D.dim)
        unfold reducedPullbackSnd
        infer_instance
      compact := by
        have := Y.Y.noetherianSpace
        exact QuasiCompact.compactSpace_of_compactSpace (schemeReductionMap _)
      sep := by
        have : IsSeparated (Y.map ≫ affStr k D.dim) := Y.over.symm ▸ Y.Y.sep
        have : IsSeparated Y.map := IsSeparated.of_comp Y.map (affStr k D.dim)
        unfold reducedPullbackSnd
        infer_instance
      red := reducedPullback_isReduced _ _ }
  map := reducedPullbackSnd Y.map ((Aff k D.dim).fromSpecResidueField p) ≫
    inv (affStr (ResField D.dim p) 0)
  over := by simp only [ConsSet.pt, ConsSet.univ, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  mem := fun _ => Set.mem_univ _
  phase := ((reducedPullbackFst Y.map ((Aff k D.dim).fromSpecResidueField p)).appTop).hom Y.phase

/-- A variety over the point `Spec k`, from a variety over `k` and a phase. -/
def RelVar.ofVariety (V : Variety k) (g : Γ(V.X, ⊤)) : RelVar (ConsSet.pt k) where
  Y := V
  map := V.str ≫ inv (affStr k 0)
  over := by simp only [ConsSet.pt, ConsSet.univ, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  mem := fun _ => Set.mem_univ _
  phase := g

/-! ### Base change along a field extension -/

/-- The **base change** of a variety over the point `Spec k` along a field extension `k → k'`:
the reduced fibre product `(Y ×_k k')_red` (in characteristic zero `Y ×_k k'` is already reduced),
with the pulled-back phase. -/
def RelVar.baseChange (k' : Type) [Field k'] [Algebra k k'] (Y : RelVar (ConsSet.pt k)) :
    RelVar (ConsSet.pt k') :=
  RelVar.ofVariety
    { X := reducedPullback Y.Y.str (Spec.map (CommRingCat.ofHom (algebraMap k k')))
      str := reducedPullbackSnd Y.Y.str (Spec.map (CommRingCat.ofHom (algebraMap k k')))
      lft := by
        unfold reducedPullbackSnd
        infer_instance
      compact := by
        have := Y.Y.noetherianSpace
        exact QuasiCompact.compactSpace_of_compactSpace (schemeReductionMap _)
      sep := by
        unfold reducedPullbackSnd
        infer_instance
      red := reducedPullback_isReduced _ _ }
    (((reducedPullbackFst Y.Y.str (Spec.map (CommRingCat.ofHom (algebraMap k k')))).appTop).hom
      Y.phase)

end SpecializingHK.PaperIII.Section4
