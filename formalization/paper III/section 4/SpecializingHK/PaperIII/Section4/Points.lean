import SpecializingHK.PaperIII.Section4.Presentation
import SpecializingHK.PaperIII.Section4.DefRing
import SpecializingHK.PaperIII.Section4.PointsAux2

/-!
# Paper III, Section 4: from classes of varieties to classes of definable sets

For a field `F` of characteristic zero and an algebraically closed field `N ⊇ F`, there is an
additive map `K0.pts : K_0^{(exp)}(Var_F) → DefRing F N e` sending the class of a variety `Y` with a
phase `g` to the class of the `F`-definable set of its `N`-points with the phase `g` (computed in any
affine presentation of `Y`; `K0.pts_consPres`). Together with `Section4.Comparison` this identifies
the scheme-theoretic Grothendieck ring with the one of definable sets; here it is used to turn an
equality in `K_0(Var_{κ(p)})` into finitely many definable bijections (`Section4.FibreDetection`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open AlgebraicGeometry CategoryTheory Topology

namespace SpecializingHK.PaperIII.Section4

variable {F N : Type} [Field F] [CharZero F] [Field N] [IsAlgClosed N] [CharZero N] [Algebra F N]
  {e : Bool}

/-- The `N`-points of a constructible set `Z ⊆ 𝔸^n_F` with a polynomial phase, as an `F`-definable
set with a phase. -/
def consPoints {n : ℕ} (Z : Set (Aff F n)) (hZ : IsConstructible Z) (φ : MvPolynomial (Fin n) F)
    (hφ : e = false → φ = 0) : DefObj F N e where
  n := n
  carrier := {v | tuplePoint (k := F) v ∈ Z}
  definable := constructible_kdef (k := F) (𝕂 := N) Z hZ
  phase := fun v => MvPolynomial.aeval v φ
  phase_definable := consPoints_phase_definable Z hZ φ
  phase_zero := fun h v _ => by simp [hφ h]

variable (F N e)

/-- **The points map** `K0.pts : K_0(Var_F) → DefRing F N`: the class of a variety with a phase goes
to the class of its `N`-points with the phase. -/
def K0.pts : K0 (ConsSet.pt F) e →+ DefRing F N e :=
  K0.lift (admPts (N := N)) (admPts_rel (N := N))

variable {F N e}

/-- On the class of a constructible presentation, `pts` is the class of its `N`-points. -/
theorem K0.pts_consPres (P : ConsPres (ConsSet.pt F) e) :
    K0.pts F N e P.cls = DefRing.cls (consPoints P.Z P.isConstructible P.phase P.phase_zero) := by
  let Y (i : P.set.partition.index) : Adm P.set e :=
    ⟨{ P.set.pieceVar (P.set.partition.piece i) (P.set.partition.locallyClosed i)
        (P.set.partition_subset i) with
      phase := ((DiamondIntegral.Section5.reducedLocallyClosedInclusion _
        (P.set.partition.locallyClosed i)).appTop).hom (polyPhase P.phase) },
      by
        by_cases he : e = true
        · exact Or.inl he
        · right
          have hf : e = false := Bool.eq_false_iff.mpr he
          change ((DiamondIntegral.Section5.reducedLocallyClosedInclusion _
            (P.set.partition.locallyClosed i)).appTop).hom (polyPhase P.phase) = 0
          rw [P.phase_zero hf]
          unfold polyPhase
          rw [RingHom.map_zero, RingHom.map_zero]⟩
  have hphased : K0.phased P.set P.phase P.phase_zero = ∑ i, K0.cls (Y i) := rfl
  change K0.pts F N e (K0.push P.proj (K0.phased P.set P.phase P.phase_zero)) = _
  rw [hphased, map_sum, map_sum]
  let A : DefObj F N e := consPoints P.Z P.isConstructible P.phase P.phase_zero
  let S (i : P.set.partition.index) : Set (Fin ((ConsSet.pt F).dim + P.N) → N) :=
    {v | tuplePoint (k := F) v ∈ P.set.partition.piece i}
  have hS (i : P.set.partition.index) : FDef F N (S i) :=
    constructible_kdef (k := F) (𝕂 := N) (P.set.partition.piece i)
      (isConstructible_of_isLocallyClosed_aff (P.set.partition.locallyClosed i))
  have hsub (i : P.set.partition.index) : S i ⊆ A.carrier := fun v hv =>
    P.set.partition_subset i hv
  have hpart : ∀ v, v ∈ A.carrier ↔ ∃! i : P.set.partition.index, v ∈ S i := fun v =>
    P.set.partition.partition (tuplePoint (k := F) v)
  rw [defRing_cls_partition A S hS hsub hpart]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [K0.push_cls]
  change K0.lift (admPts (N := N)) (admPts_rel (N := N)) (K0.cls _) = _
  rw [K0.lift_cls]
  have : IsImmersion (DiamondIntegral.Section5.reducedLocallyClosedInclusion
      (P.set.partition.piece i) (P.set.partition.locallyClosed i)) :=
    DiamondIntegral.Section5.reducedLocallyClosedInclusion_isImmersion _ _
  rw [admPts_of_affImmersion _
    (DiamondIntegral.Section5.reducedLocallyClosedInclusion
      (P.set.partition.piece i) (P.set.partition.locallyClosed i))
    rfl P.phase P.phase_zero rfl]
  apply DefRing.cls_iso
  refine defObj_isoOfEq rfl (fun v => ?_) (fun _ _ => rfl)
  let w : Fin ((ConsSet.pt F).dim + P.N) → N := v
  change tuplePoint (k := F) w ∈ Set.range (DiamondIntegral.Section5.reducedLocallyClosedInclusion
      (P.set.partition.piece i) (P.set.partition.locallyClosed i)) ↔
    tuplePoint (k := F) w ∈ P.set.partition.piece i
  rw [DiamondIntegral.Section5.reducedLocallyClosedInclusion_range]

end SpecializingHK.PaperIII.Section4
