import SpecializingHK.PaperI.Section2.Presentations
import «section 3».GammaGroundMeasuredVFData
import Section9.SpecialJacobianGeneric
import Section4.RVAppend
import HilbertMathlib.Foundation.Definability.ProductBijections

/-! The presentation graph in Notation 2.9, with the same points in the two definability encodings. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option allowUnsafeReducibility true in
attribute [local reducible] SpecialTransformations.DefinableGeometry.Space.prod
  SpecialTransformations.DefinableGeometry.Space.ofEmbedding
  SpecialTransformations.Section4.rawMixedSpace
  SpecialTransformations.Section4.rawVFSpace SpecialTransformations.Section4.rawRVSpace

open FirstOrder FirstOrder.Language
open SpecialTransformations
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section4
open SpecialTransformations.Section9 (rawSpecialSet)
open DiamondIntegral.Section3

noncomputable section

namespace SpecializingHK.PaperI.Section2

variable {M : Type} [sM : LRV.Structure M] [hM : M ⊨ Axioms.ACVF]
variable {hc : CanonicalStructure.IsCanonical (M := M)}

/-- **Notation 2.9.** The ground with real part `S` and Γ-names `Γ(S)` defines exactly the
sets definable over `S`: each named value has an RV representative in `S`. -/
theorem gammaGroundDefinable_iff_real (S : PaperBase M) {Q : Space LRV M} {D : Set Q.Carrier} :
    GammaGroundDefinable hc S.toGammaGroundContext.base Q D ↔
      Q.Definable (S.base : Set M) D := by
  refine ⟨?_, fun h => GammaGroundDefinable.of_real (B := S.toGammaGroundContext.base) h⟩
  rintro ⟨m, γ, hγ, hD⟩
  classical
  have hrep (i : Fin m) : ∃ t : DiamondIntegral.Section2.RV M,
      t.val.val ∈ S.base ∧ DiamondIntegral.Section2.rvFiniteValue t = γ i := hγ i
  choose t ht hvalue using hrep
  let c : ((volumeGammaSpace hc).power (Fin m)).domain :=
    ⟨fun ij => (t ij.1).val.val, fun i =>
      ⟨(t i).val.property, fun he => (t i).property (Subtype.ext he)⟩⟩
  apply (hD.over_real_code c (funext hvalue)).mono
  rintro _ (hs | ⟨i, rfl⟩)
  · exact hs
  · exact ht i.1

/-- **Notation 2.9.** Interpret a ground-definable set over the real parameter set of `S`. -/
def realDomain (S : PaperBase M) {Q : Space LRV M}
    (D : GammaGroundDefSet hc S.toGammaGroundContext.base Q) : DefSet Q (S.base : Set M) :=
  ⟨D.carrier, (gammaGroundDefinable_iff_real S).mp D.definable⟩

/-- **Notation 2.9.** Interpret a ground-definable map over the real parameter set of `S`. -/
def realMap (S : PaperBase M) {Q R : Space LRV M}
    {D : GammaGroundDefSet hc S.toGammaGroundContext.base Q}
    {E : GammaGroundDefSet hc S.toGammaGroundContext.base R} (f : GammaGroundMap D E) :
    Map (realDomain S D) (realDomain S E) :=
  ⟨f.toFun, (relationDefinable_iff_product _).mpr
    ((gammaGroundDefinable_iff_real S).mp f.graph_definable)⟩

/-- **Notation 2.9.** A raw mixed definable set gives a Section 5 definable set with the same
carrier, using the canonical structure to transport definability. -/
def specialDomain (hc : CanonicalStructure.IsCanonical (M := M)) {R : Set M} {n r : ℕ}
    (D : DefSet (rawMixedSpace (M := M) n r) R) : Section5.DefSet R n r := by
  let N := CanonicalStructure.normalize (M := M)
  letI : LRV.Structure M := sM
  let W := @Section5.PresentedSet.univ M sM (@Section5.pointSpace M sM hM n r) R
  let f := @Section5.rawPointMap M sM hM R n r W
  let C := D.carrier
  let U := (rawMixedSpace n r).preimage C
  have hD : @Section5.SetDefinable M sM (@Section5.rawPointSpace M sM n r) R C := by
    change @Set.Definable M R LRV N (Fin n ⊕ Fin r) U
    exact Eq.mpr (congrArg (fun T : LRV.Structure M =>
      @Set.Definable M R LRV T (Fin n ⊕ Fin r) U)
      (SpecialTransformations.Section8.normalize_eq_of_isCanonical hc)) D.definable
  have hp := @Map.definable_preimage LRV M N _ _ R _ _ f _ hD
  refine @Section5.PresentedSet.mk M sM (@Section5.pointSpace M sM hM n r) R C ?_
  convert hp using 1
  ext p
  constructor
  · intro h
    exact ⟨⟨p, Set.mem_univ _⟩, rfl, h⟩
  · rintro ⟨a, rfl, ha⟩
    exact ha

variable {S : PaperBase M} {k : ℕ}
variable (A : GammaGroundMeasuredVFData hc S.toGammaGroundContext.base k)
variable (P : Presentation hc S A.domain A.form)

private def graphTauAmbient : Map (realDomain S A.domain)
    (DefSet.univ (rawMixedSpace (M := M) k (A.arity + 1)) (S.base : Set M)) :=
  let V := DefSet.univ (rawVFSpace (M := M) k) (S.base : Set M)
  let R := DefSet.univ (rawRVSpace (M := M) A.arity) (S.base : Set M)
  let Q := DefSet.univ (rawRVSpace (M := M) 1) (S.base : Set M)
  let a : Map (realDomain S A.domain) (V.prod R) := Map.inclusion (fun _ _ => ⟨trivial, trivial⟩)
  let p : Map (realDomain S A.domain) Q := realMap S P.map
  let append := (rvAppendMap (S.base : Set M) A.arity 1).restrict
    (A' := R.prod Q) (fun _ _ => Set.mem_univ _)
  ((Map.prodMap (Map.id V) append).comp
    ((Map.prodAssoc V R Q).comp (a.pair p))).toUniv

/-- **Notation 2.9.** The Section 5 set `A^τ` consists of the points of `A` with `τ` appended
as the final RV coordinate. -/
def graphTau : Section5.DefSet (S.base : Set M) k (A.arity + 1) :=
  specialDomain hc (graphTauAmbient A P).image

/-- **Notation 2.9.** The points of `A^τ` are exactly the tuples `(x, t, τ(x,t))`. -/
theorem graphTau_carrier : Section5.carrier (graphTau A P) =
    Set.range (fun p : A.domain => (p.val.1, Fin.append p.val.2 (P.map p).val)) := rfl

/-- **Notation 2.9.** Appending `τ` gives the definable map from `A` to `A^τ`. -/
def graphTauMap : Map (realDomain S A.domain) (rawSpecialSet hc (graphTau A P)) :=
  (graphTauAmbient A P).toImage

@[simp] theorem graphTauMap_value (p : realDomain S A.domain) :
    (graphTauMap A P p).val = (p.val.1, Fin.append p.val.2 (P.map p).val) := rfl

/-- **Notation 2.9.** Projecting away the final RV coordinate inverts the graph map. -/
theorem graphTauMap_bijective : Function.Bijective (graphTauMap A P) := by
  constructor
  · intro p q hpq
    have h := congrArg Subtype.val hpq
    rw [graphTauMap_value, graphTauMap_value] at h
    apply Subtype.ext
    refine Prod.ext (congrArg (fun x : Section5.Point (M := M) k (A.arity + 1) => x.1) h)
      (funext fun i => ?_)
    simpa only [Fin.append_left] using
      congrArg (fun x : Section5.Point (M := M) k (A.arity + 1) => x.2 (Fin.castAdd 1 i)) h
  · rintro ⟨_, p, rfl⟩
    exact ⟨p, rfl⟩

/-- **Notation 2.9.** Appending `τ` is a ground-definable bijection of `A` with its presentation
graph, preserving the VF tuple. -/
def graphTauBijection : GammaGroundBijection A.domain
    (GammaGroundDefSet.ofReal (ground := S.toGammaGroundContext.base) (hc := hc)
      (rawSpecialSet hc (graphTau A P))) where
  map := ⟨(graphTauMap A P).toFun, GammaGroundDefinable.of_real
    ((relationDefinable_iff_product _).mp (graphTauMap A P).graph_definable)⟩
  bijective := graphTauMap_bijective A P

@[simp] theorem graphTauBijection_value (p : A.domain) :
    ((graphTauBijection A P).map p).val = (p.val.1, Fin.append p.val.2 (P.map p).val) := rfl

end SpecializingHK.PaperI.Section2
