import SpecializingHK.PaperI.Section2.Paper

/-!
# Paper I, §3: traces and tuples

Notation used throughout Section 3, in the encodings of Section 2 (`Section2.Setting`):
`Mixed M n m = VF^n × RV_∞^m`, the trace `X(𝕄) = Section2.trace X 𝕄` of a set of mixed tuples.

* `vfTrace X N = X ∩ VF(N)^n` for `X ⊆ VF^n`, and `rvTrace U N = U ∩ RV_∞(N)^m` for `U ⊆ RV_∞^m`:
  the traces of sets with coordinates of one sort.
* `SameMixed p p'`, `SameRV u u'`: two tuples, possibly in ambient spaces of different arities, are
  the same tuple (same length, same coordinates). The paper compares traces `A(𝕄) = A'(𝕄)` of sets
  `A ⊆ VF^k × RV_∞^m`, `A' ⊆ VF^k × RV_∞^{m'}` "for some `m`, `m'`"; as sets of tuples they are
  equal iff every tuple of one is a tuple of the other.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV

namespace SpecializingHK.PaperI.Section3

open DiamondIntegral.Section2 (VF RVInfinity Mixed)

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- The trace `X(N) = X ∩ VF(N)^n` of a set `X ⊆ VF^n`. -/
def vfTrace {n : ℕ} (X : Set (Fin n → VF M)) (N : Set M) : Set (Fin n → VF M) :=
  {a | a ∈ X ∧ ∀ i, (a i).val ∈ N}

/-- The trace `U(N) = U ∩ RV_∞(N)^m` of a set `U ⊆ RV_∞^m`. -/
def rvTrace {m : ℕ} (U : Set (Fin m → RVInfinity M)) (N : Set M) : Set (Fin m → RVInfinity M) :=
  {u | u ∈ U ∧ ∀ j, (u j).val ∈ N}

/-- Two RV tuples are the same tuple: they have the same length and the same coordinates. -/
def SameRV {m m' : ℕ} (u : Fin m → RVInfinity M) (u' : Fin m' → RVInfinity M) : Prop :=
  m = m' ∧ ∀ (j : Fin m) (j' : Fin m'), j.val = j'.val → u j = u' j'

/-- Two mixed tuples with `n` coordinates in `VF` are the same tuple: they have the same length
and the same coordinates. -/
def SameMixed {n m m' : ℕ} (p : Mixed M n m) (p' : Mixed M n m') : Prop :=
  p.1 = p'.1 ∧ SameRV p.2 p'.2

theorem sameRV_iff_eq {m : ℕ} (u u' : Fin m → RVInfinity M) : SameRV u u' ↔ u = u' := by
  constructor
  · rintro ⟨-, h⟩
    exact funext fun j => h j j rfl
  · rintro rfl
    exact ⟨rfl, fun j j' h => congrArg u (Fin.ext h)⟩

theorem sameMixed_iff_eq {n m : ℕ} (p p' : Mixed M n m) : SameMixed p p' ↔ p = p' := by
  rw [SameMixed, sameRV_iff_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact Prod.ext h1 h2
  · rintro rfl
    exact ⟨rfl, rfl⟩

theorem SameRV.arity_eq {m m' : ℕ} {u : Fin m → RVInfinity M} {u' : Fin m' → RVInfinity M}
    (h : SameRV u u') : m = m' := h.1

theorem SameMixed.arity_eq {n m m' : ℕ} {p : Mixed M n m} {p' : Mixed M n m'}
    (h : SameMixed p p') : m = m' := h.2.1

end SpecializingHK.PaperI.Section3
