import FubiniTheorems.Decomposition.ReducedSchemeProducts
import FubiniTheorems.Decomposition.ReducedInducedSchemes
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.Topology.Constructible

/-!
# Paper III, Section 4: varieties over constructible sets

Section 4 of paper III uses the Grothendieck rings `K_0(Var_D)` of varieties over a constructible
set `D` over a field `k` of characteristic zero, and their exponential versions `K_0^exp(Var_D)`,
whose generators carry a morphism to the affine line.

* A **variety** over `k` is a reduced, separated, quasi-compact scheme locally of finite type over
  `Spec k` (`Variety`).
* A **constructible set over `k`** is a constructible subset of an affine space `𝔸^m_k`
  (`ConsSet`), as in Lemma 4.1 (1) of the paper. Its points are scheme points, not necessarily
  closed.
* A **variety over `D`** (`RelVar`) is a variety `Y` with a `k`-morphism `Y → 𝔸^m_k` whose image
  lies in `D`, together with a phase `g`, a global function on `Y`, that is, a morphism
  `g : Y → 𝔸^1_k` over `k` (`RelVar.phase`). For the ring without exponentials only the phase `0`
  is used.

Morphisms over `D` that preserve the phases (`RelVar.Hom`) give the relations of the Grothendieck
rings (`Section4.K0`): isomorphisms, the empty variety, and the cut-and-paste relations along a
closed immersion and the complementary open immersion.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open AlgebraicGeometry CategoryTheory Topology
open DiamondIntegral.Section5

namespace SpecializingHK.PaperIII.Section4

variable (k : Type) [Field k]

/-! ### Affine spaces -/

/-- The affine space `𝔸^m_k = Spec k[X_0, …, X_{m-1}]`. -/
abbrev Aff (m : ℕ) : Scheme.{0} := Spec (CommRingCat.of (MvPolynomial (Fin m) k))

/-- The structure morphism `𝔸^m_k → Spec k`. -/
def affStr (m : ℕ) : Aff k m ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin m) k)))

/-- A **constructible set over `k`**: a constructible subset of the affine space `𝔸^m_k`. Its points
are the scheme points of `𝔸^m_k` (prime ideals of `k[X]`) that lie in it. -/
structure ConsSet where
  /-- the dimension `m` of the ambient affine space -/
  dim : ℕ
  /-- the subset of `𝔸^m_k` -/
  carrier : Set (Aff k dim)
  isConstructible : IsConstructible carrier

/-- The whole affine space `𝔸^m_k` as a constructible set. -/
def ConsSet.univ (m : ℕ) : ConsSet k where
  dim := m
  carrier := Set.univ
  isConstructible := IsConstructible.univ

/-- The point `Spec k = 𝔸^0_k` as a constructible set. -/
abbrev ConsSet.pt : ConsSet k := ConsSet.univ k 0

/-! ### Varieties -/

/-- A **variety** over `k`: a reduced, separated, quasi-compact scheme, locally of finite type over
`Spec k`. -/
structure Variety where
  /-- the scheme -/
  X : Scheme.{0}
  /-- its structure morphism -/
  str : X ⟶ Spec (CommRingCat.of k)
  lft : LocallyOfFiniteType str
  compact : CompactSpace X
  sep : IsSeparated str
  red : IsReduced X

attribute [instance] Variety.lft Variety.compact Variety.sep Variety.red

variable {k}

/-- A **variety over the constructible set `D`**, with a phase: a variety `Y`, a `k`-morphism
`Y → 𝔸^m_k` whose image lies in `D`, and a global function `g` on `Y` (a morphism `Y → 𝔸^1_k`
over `k`). -/
structure RelVar (D : ConsSet k) where
  /-- the variety -/
  Y : Variety k
  /-- the morphism to the ambient affine space of `D` -/
  map : Y.X ⟶ Aff k D.dim
  over : map ≫ affStr k D.dim = Y.str
  mem : ∀ y, map y ∈ D.carrier
  /-- the phase `g : Y → 𝔸^1_k`, as a global function -/
  phase : Γ(Y.X, ⊤)

namespace RelVar

variable {D : ConsSet k}

/-- A morphism of varieties over `D` that preserves the phases. -/
structure Hom (Y Y' : RelVar D) where
  /-- the morphism of schemes -/
  hom : Y.Y.X ⟶ Y'.Y.X
  over : hom ≫ Y'.map = Y.map
  phase : (hom.appTop).hom Y'.phase = Y.phase

/-- An isomorphism of varieties over `D` that preserves the phases. -/
structure Iso (Y Y' : RelVar D) where
  /-- the isomorphism of schemes -/
  iso : Y.Y.X ≅ Y'.Y.X
  over : iso.hom ≫ Y'.map = Y.map
  phase : (iso.hom.appTop).hom Y'.phase = Y.phase

/-- A **scissor datum** for `X`: a closed immersion `Y → X` and an open immersion `Z → X` over `D`,
preserving the phases, with complementary images. It gives the relation `[X] = [Y] + [Z]`. -/
structure Scissor (X Y Z : RelVar D) where
  /-- the closed piece -/
  i : Hom Y X
  /-- the open piece -/
  j : Hom Z X
  closed : IsClosedImmersion i.hom
  open_ : IsOpenImmersion j.hom
  compl : Set.range j.hom = (Set.range i.hom)ᶜ

end RelVar

end SpecializingHK.PaperIII.Section4
