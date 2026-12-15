import SpecializingHK.PaperIII.Section4.Setting
import «section 6».TaggedGraphProjections
import Section5.GammaPolynomialSupport
import Section5.PolynomialPreparation

/-!
# Quantifier-free reduction to RV coordinates

Membership in a definable mixed set over the Laurent base depends on the RV classes of finitely
many valued-field polynomials and on the existing RV coordinates.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4
open SpecialTransformations.DefinableGeometry
open SpecializingHK.PaperI.Section2
open DiamondIntegral.Section2 DiamondIntegral.Section6

namespace SpecializingHK.PaperIII.Section4.LaurentSetting

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)

private theorem polynomialSupport_exists {n m : ℕ}
    (A : DefSet (rawMixedSpace (M := M) n m) (L.S.base : Set M)) :
    ∃ d : ℕ, ∃ p : Fin d → MvPolynomial (Fin n) (VF M),
      (∀ i e, ((p i).coeff e).val ∈ L.S.base) ∧
      ∀ x y : Mixed M n m, x.2 = y.2 →
        (∀ i, rv M (MvPolynomial.eval x.1 (p i)) = rv M (MvPolynomial.eval y.1 (p i))) →
        (x ∈ A.carrier ↔ y ∈ A.carrier) := by
  let r (p : SpecialTransformations.Section5.Point (M := M) n m)
      (_ : SpecialTransformations.Section5.Point (M := M) 0 0) := p ∈ A.carrier
  let B : GammaParameters.Base (M := M) := ⟨(L.S.base : Set M), ∅⟩
  have hr : SpecialTransformations.Section5.GammaGraphDefinable B r := by
    let T := {z : Fin (n + m + (0 + 0)) → M | ∃ p q,
      r p q ∧ Fin.append (SpecialTransformations.Section5.gammaPointCode p)
        (SpecialTransformations.Section5.gammaPointCode q) = z}
    have he : T = mixedTuple '' A.carrier := by
      ext z
      have htail (p : SpecialTransformations.Section5.Point (M := M) n m)
          (q : SpecialTransformations.Section5.Point (M := M) 0 0) :
          Fin.append (SpecialTransformations.Section5.gammaPointCode p)
            (SpecialTransformations.Section5.gammaPointCode q) = mixedTuple p := by
        funext i
        have hi : Fin.castAdd (0 + 0) i = i := Fin.ext rfl
        change Fin.append (SpecialTransformations.Section5.gammaPointCode p)
          (SpecialTransformations.Section5.gammaPointCode q) i =
            SpecialTransformations.Section5.gammaPointCode p i
        simpa only [hi] using Fin.append_left (SpecialTransformations.Section5.gammaPointCode p)
          (SpecialTransformations.Section5.gammaPointCode q) i
      constructor
      · rintro ⟨p, q, hp, rfl⟩
        exact ⟨p, hp, (htail p q).symm⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p, (Fin.elim0, Fin.elim0), hp, htail _ _⟩
    apply GammaParameters.real_definableOverBase
    change DefinableOver (L.S.base : Set M) _ T
    apply (definableOver_iff_normalized_raw _ _ _).mpr
    refine ⟨?_, ?_⟩
    · rw [canonical_normalize_eq L.hc, he]
      exact mixed_tuple_image_definable _ _ A.definable
    · rintro z ⟨p, q, _, rfl⟩ i
      refine Fin.addCases (fun j => ?_) (fun j => Fin.elim0 j) i
      rw [Fin.append_left, Fin.append_left]
      refine Fin.addCases (fun t => ?_) (fun t => ?_) j
      · simp only [SpecialTransformations.Section5.gammaPointCode,
          SpecialTransformations.Section5.gammaPointSort, Fin.append_left]
        exact (p.1 t).property
      · simp only [SpecialTransformations.Section5.gammaPointCode,
          SpecialTransformations.Section5.gammaPointSort, Fin.append_right]
        exact (p.2 t).property
  obtain ⟨d, p, hp, hR⟩ := SpecialTransformations.Section5.gammaPolynomialSupportInput_of_fieldBase
    B L.S.fieldBase.toVFFieldBase r hr
  refine ⟨d, p, hp, fun x y hxy h => ?_⟩
  exact hR x y hxy (fun i => Subtype.ext (congrArg Subtype.val (h i))) (Fin.elim0, Fin.elim0)

/-- Every definable mixed set over the Laurent base is pulled back from an RV-only definable set
by finitely many leading terms of polynomials over the Laurent field, together with the original
RV coordinates. -/
theorem exists_polynomial_rv_pullback {n m : ℕ}
    (A : DefSet (rawMixedSpace (M := M) n m) (L.S.base : Set M)) :
    ∃ (d : ℕ) (P : Fin d → MvPolynomial (Fin n) (LaurentSeries k))
      (V : Set (Fin d ⊕ Fin m → M)),
      (L.S.base : Set M).Definable LRV V ∧
      ∀ x : Mixed M n m, x ∈ A.carrier ↔
        Sum.elim (fun i => iRv (MvPolynomial.eval₂ L.ι x.1 (P i)).val)
          (fun j => (x.2 j).val) ∈ V := by
  obtain ⟨d, p, hp, hs⟩ := polynomialSupport_exists L A
  have hLift (i : Fin d) : ∃ P : MvPolynomial (Fin n) (LaurentSeries k), P.map L.ι = p i := by
    apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
    intro a ha
    obtain ⟨e, _, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp ha
    exact (L.base_vf _).mp (hp i e)
  choose P hP using hLift
  let u (z : Fin n ⊕ Fin m → M) : Fin d ⊕ Fin m → M :=
    Sum.elim (fun i => iRv (SpecialTransformations.Section5.mvPolynomialCode (p i) z))
      (fun j => z (.inr j))
  have hu : (L.S.base : Set M).DefinableMap LRV u := by
    rintro (i | j)
    · have hp' := SpecialTransformations.Section5.mvPolynomialCode_definable
        (m := m) (p i) (hp i)
      change @Set.DefinableFun M LRV (CanonicalStructure.normalize (M := M))
        (Fin n ⊕ Fin m) (L.S.base : Set M) (SpecialTransformations.Section5.mvPolynomialCode (p i)) at hp'
      rw [canonical_normalize_eq L.hc] at hp'
      exact (Set.DefinableFun.of_empty
        (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.rvMap)).comp
        (fun j : Fin 1 => Fin.eq_zero j ▸ hp')
    · exact Set.DefinableFun.proj LRV
  let V := u '' (rawMixedSpace (M := M) n m).preimage A.carrier
  have huEval (x : Mixed M n m) :
      u (mixedValues x) =
        Sum.elim (fun i => iRv (MvPolynomial.eval x.1 (p i)).val) (fun j => (x.2 j).val) := by
    funext j
    cases j with
    | inl i =>
      exact congrArg iRv (SpecialTransformations.Section5.mvPolynomialCode_eq
        (p i) (mixedValues x) x.1 (fun _ => rfl))
    | inr i => rfl
  have hV : (L.S.base : Set M).Definable LRV V := by
    have hg : (L.S.base : Set M).Definable LRV
        {w : (Fin n ⊕ Fin m) ⊕ (Fin d ⊕ Fin m) → M |
          ∀ j, u (w ∘ Sum.inl) j = w (.inr j)} := by
      rw [Set.ofPred_forall]
      refine Set.definable_iInter_of_finite fun j => ?_
      simpa only [Function.tupleGraph] using!
        (hu j).preimage_comp (fun | none => Sum.inr j | some i => Sum.inl i)
    have hA := A.definable.preimage_comp
      (Sum.inl : Fin n ⊕ Fin m → (Fin n ⊕ Fin m) ⊕ (Fin d ⊕ Fin m))
    have h := (hA.inter hg).image_comp Sum.inr
    convert h using 1
    ext z
    constructor
    · rintro ⟨w, hw, hEq⟩
      exact ⟨Sum.elim w z, ⟨hw, congrFun hEq⟩, rfl⟩
    · rintro ⟨w, ⟨hw, hEq⟩, rfl⟩
      exact ⟨w ∘ Sum.inl, hw, funext hEq⟩
  refine ⟨d, P, V, hV, fun x => ?_⟩
  have he : (fun i => MvPolynomial.eval₂ L.ι x.1 (P i)) =
      fun i => MvPolynomial.eval x.1 (p i) := by
    funext i
    rw [← hP i, MvPolynomial.eval_map]
  rw [show (fun i => iRv (MvPolynomial.eval₂ L.ι x.1 (P i)).val) =
      (fun i => iRv (MvPolynomial.eval x.1 (p i)).val) from
    congrArg (fun f => fun i => iRv (f i).val) he, ← huEval]
  constructor
  · intro hx
    exact ⟨mixedValues x, ⟨mixedValues_mem_domain x, by simpa only [decode_mixedValues] using hx⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hzA⟩, he⟩
    let y := (rawMixedSpace (M := M) n m).decode ⟨z, hz⟩
    have hy : mixedValues y = z := mixedValues_decode _
    rw [← hy, huEval, huEval] at he
    exact (hs y x (funext fun j => Subtype.ext (congrFun he (.inr j)))
      (fun i => Subtype.ext (congrFun he (.inl i)))).mp hzA

end SpecializingHK.PaperIII.Section4.LaurentSetting
