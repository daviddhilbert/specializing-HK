import SpecializingHK.PaperIII.Section4.FibreDetectionAux3
import SpecializingHK.PaperIII.Section4.FibreDetectionAux5

/-! The affine line relation for families obtained from phase graph formulas. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open AlgebraicGeometry Topology

namespace SpecializingHK.PaperIII.Section4

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing ParamModels.baseConstantsStructure

variable {k N : Type} [Field k] [CharZero k] [Field N] [IsAlgClosed N] [CharZero N] [Algebra k N]
  {D : ConsSet k} {n : ℕ}

/-- The definable family obtained by adding one line coordinate to the phase has zero class. -/
theorem FibreFormula.defClass_toDefOver_timesLine (φ : FibreFormula k D.dim (Fin (n + 1)))
    (S : Set (Aff k D.dim)) (hS : IsConstructible S) (hSD : S ⊆ D.carrier)
    (hφ : ∀ a : Fin D.dim → N, tuplePoint a ∈ S → φ.WellFormedAt true a) :
    defClass (φ.timesLine.toDefOver S hS hSD (fun a ha => (hφ a ha).timesLine)) = 0 := by
  let A := φ.toDefOver S hS hSD hφ
  let B := φ.timesLine.toDefOver S hS hSD (fun a ha => (hφ a ha).timesLine)
  have hZ : B.graphPresentation.Z = A.lineGraphPresentation.Z := by
    apply constructible_eq_of_tuplePoints (𝕂 := N) _
      _ B.graphPresentation.isConstructible A.lineGraphPresentation.isConstructible
    intro v
    let a : Fin D.dim → N := v ∘ Fin.castAdd (n + 1 + 1)
    let u : Fin (n + 1 + 1) → N := v ∘ Fin.natAdd D.dim
    let x : Fin (n + 1) → N := Fin.init u
    let z : N := u (Fin.last (n + 1))
    have hv : v = Fin.append a (Fin.snoc x z) := by
      change v = Fin.append _ (Fin.snoc (Fin.init u) (u (Fin.last _)))
      rw [Fin.snoc_init_self]
      exact Fin.append_castAdd_natAdd.symm
    rw [hv, DefOver.lineGraphPresentation_mem]
    change tuplePoint (Fin.append a (Fin.snoc x z)) ∈ B.graphCarrier ↔ _
    rw [FibreFormula.toDefOver_graphCarrier, FibreFormula.fibre_timesLine]
    let t : Fin (D.dim + n + 1 + 1) → N :=
      Fin.append (m := D.dim) (n := n + 1 + 1) a (Fin.snoc x z)
    let w : Fin (D.dim + n) → N := Fin.append (m := D.dim) (n := n) a (Fin.init x)
    have hxapp : Fin.append (m := D.dim) (n := n + 1) a x =
        Fin.snoc w (x (Fin.last n)) := by
      calc
        _ = Fin.append (m := D.dim) (n := n + 1) a (Fin.snoc (Fin.init x) (x (Fin.last n))) :=
          congrArg (Fin.append a) (Fin.snoc_init_self x).symm
        _ = _ := Fin.append_snoc a (Fin.init x) (x (Fin.last n))
    have ht : t = Fin.snoc (Fin.snoc w (x (Fin.last n))) z := by
      dsimp only [t]
      rw [Fin.append_snoc, hxapp]
    have he : Fin.snoc (Fin.init (Fin.init t))
        (t (Fin.last (D.dim + n + 1)) - t (Fin.last (D.dim + n)).castSucc) =
          Fin.append a (Fin.snoc (Fin.init x) (z - x (Fin.last n))) := by
      rw [ht, Fin.init_snoc, Fin.init_snoc, Fin.snoc_last, Fin.snoc_castSucc, Fin.snoc_last]
      exact (Fin.append_snoc a (Fin.init x) (z - x (Fin.last n))).symm
    refine (FibreFormula.toDefOver_graphCarrier φ S hS hSD hφ a (Fin.init x)
      (z - x (Fin.last n))).symm.trans ?_
    exact Iff.of_eq (congrArg (fun w : Fin (D.dim + n + 1) → N =>
      tuplePoint (k := k) w ∈ A.graphCarrier) he.symm)
  have hP : B.graphPresentation = A.lineGraphPresentation := by
    change ConsPres.mk (n + 1 + 1) B.graphPresentation.Z _ _
      (MvPolynomial.X (Fin.last (D.dim + n + 1))) _ =
      ConsPres.mk (n + 1 + 1) A.lineGraphPresentation.Z _ _
        (MvPolynomial.X (Fin.last (D.dim + n + 1))) _
    congr 1
  calc
    defClass B = B.graphPresentation.cls := B.graphPresentation_cls.symm
    _ = A.lineGraphPresentation.cls := congrArg ConsPres.cls hP
    _ = 0 := A.lineGraphPresentation_cls

end SpecializingHK.PaperIII.Section4
