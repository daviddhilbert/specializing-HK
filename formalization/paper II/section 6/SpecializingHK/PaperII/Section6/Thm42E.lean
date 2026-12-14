import SpecializingHK.PaperII.Section6.EPoly

/-!
# Paper II, Section 6: Theorem 4.2, Corollary 4.3 and Remark 4.4 (1) over `𝕊_{E,ϖ}`

Theorem 4.2 over `B_C` (Section 4's `theorem_4_2` at `familyBaseE P C`, with the domain of `A`
guarded by `P(y) = 0`), Corollary 4.3 for polynomials over `E` (Section 4's `corollary_4_3` with
the root as an extra parameter), and Remark 4.4 (1) with the root of `L` the image of the root of
`F` (Section 4's `remark_4_4_1`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer

namespace SpecializingHK.PaperII.Section6

open SpecializingHK.PaperI
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section6
open SpecializingHK.PaperII.Section4 (absL igusaIntegral intPoints polyAt)

/-- **Theorem 4.2 over `𝕊_{E,ϖ}`** (Remark 6.1 (2)). -/
theorem thm42E (P : Polynomial ℤ) : Thm42E P := by
  intro p k l C A G h
  obtain ⟨hC, hA, hG, hE⟩ := h
  have hGuard : Section4.UnifHyp (familyBaseE P C) (guardRootVF P A) G := by
    refine ⟨familyBaseE_isQF P hC, guardRootVF_isQF P hA, hG, ?_⟩
    intro K _ ϖ hK
    refine ⟨(isFamily_guardRootVF_familyBaseE_iff_forall_roots P C A).mpr
      (fun y hy => (hE K ϖ hK y hy).1), ?_⟩
    refine onRootFibres_iff.mp ?_
    intro y hy b hb hCb x hx hdom
    exact (hE K ϖ hK y hy).2 b hb hCb x hx
      ((holds_guardRootVF_dom_iff ϖ P A (pack y b) x).mp hdom).2
  obtain ⟨N, r, β, Dt, hβ, hDt, hN⟩ :=
    theorem_4_2 (familyBaseE P C) (guardRootVF P A) G hGuard
  refine ⟨r, β, Dt, hβ, hDt, eventuallyOnRoots_iff.mpr ⟨N, ?_⟩⟩
  intro L hp u c hB
  have hc : c = Fin.elim0 := funext fun i => Fin.elim0 i
  subst c
  rw [← Fin.cons_self_tail u] at hB ⊢
  have hroot := ((holdsAt_familyBaseE_iff L P C (u 0) (Fin.tail u) Fin.elim0).mp hB).1
  let T : RootedLocalField P := ⟨L, u 0, hroot⟩
  have hFibre (t : Fin A.m → L.RV) :
      (guardRootVF P A).fibreL L (Fin.cons (u 0) (Fin.tail u)) Fin.elim0 t =
        A.fibreL L (Fin.cons (u 0) (Fin.tail u)) Fin.elim0 t :=
    guardRootVF_fibreL P A T (Fin.tail u) Fin.elim0 t
  obtain ⟨hc, hV, hGraph, hExp, hInt⟩ := hN L hp _ hB
  refine ⟨hc, hV, ?_, ?_, ?_⟩
  · intro t x hx
    exact hGraph t x ((hFibre t).symm ▸ hx)
  · intro i hi
    have h := hExp i hi
    unfold Section4.ExpWitness at h ⊢
    intro hNonempty γ hγ
    obtain ⟨t, x, n, hx, he, hz⟩ := h hNonempty γ hγ
    exact ⟨t, x, n, hFibre t ▸ hx, he, hz⟩
  · intro s hs
    rw [← hInt s hs]
    unfold Section4.unifLHS
    refine tsum_congr fun t => ?_
    rw [hFibre t]
    rfl

/-- Regard the root variable of the numerator as the first valued-field parameter. -/
private def rootNumerator {D : PrimitivePolynomial} {n₀ k : ℕ}
    (F : EPoly D (Fin (n₀ + k))) : MvPolynomial (Fin ((n₀ + 1) + k)) ℤ :=
  MvPolynomial.rename
    (Fin.cast (Nat.add_right_comm n₀ 1 k).symm ∘ Option.elim' 0 Fin.succ) F.G

private theorem evalAt_eq_rootNumerator_div {D : PrimitivePolynomial} {n₀ k : ℕ}
    (F : EPoly D (Fin (n₀ + k))) (L : PointedLocalField) (θ : L.carrier)
    (b : Fin n₀ → L.carrier) (x : Fin k → L.carrier) :
    F.evalAt θ (Fin.append b x) = polyAt L (rootNumerator F) (Fin.cons θ b) x /
      (F.d : L.carrier) := by
  rw [EPoly.evalAt, polyAt, rootNumerator, MvPolynomial.aeval_rename, Fin.append_cons]
  congr 3
  funext i
  cases i <;> rfl

/-- **Corollary 4.3 over `𝕊_{E,ϖ}`** (Remark 6.1 (2)). -/
theorem cor43E (D : PrimitivePolynomial) : Cor43E D := by
  intro n₀ k l F
  let G : Fin l → MvPolynomial (Fin ((n₀ + 1) + k)) ℤ := fun j => rootNumerator (F j)
  obtain ⟨N, r, β, Dt, hβ, hDt, hdata⟩ := corollary_4_3 (n₀ := n₀ + 1) (k := k) G
  let M := Finset.univ.sup fun j : Fin l => (F j).d.natAbs
  refine ⟨max N M, r, β, Dt, hβ, hDt, ?_⟩
  intro T hp b
  let L := T.toPointedLocalField
  let u : Fin (n₀ + 1) → L.carrier := Fin.cons T.theta b
  have heval (x : Fin k → L.carrier) (j : Fin l) :
      (F j).evalAt T.theta (Fin.append b x) = polyAt L (G j) u x / ((F j).d : L.carrier) :=
    evalAt_eq_rootNumerator_div (F j) L T.theta b x
  have hunit (j : Fin l) :
      ((F j).d : L.carrier) ≠ 0 ∧ absL L ((F j).d : L.carrier) = 1 ∧
        ordZ L.carrier ((F j).d : L.carrier) = 0 :=
    intCast_unit_of_natAbs_lt _ (F j).d_ne_zero L
      (lt_of_le_of_lt (Finset.le_sup (f := fun i : Fin l => (F i).d.natAbs)
        (Finset.mem_univ j)) ((le_max_right N M).trans_lt hp))
  have hne (x : Fin k → L.carrier) (j : Fin l) :
      (F j).evalAt T.theta (Fin.append b x) ≠ 0 ↔ polyAt L (G j) u x ≠ 0 := by
    rw [heval x j, div_ne_zero_iff]
    exact and_iff_left (hunit j).1
  obtain ⟨hc, hV, hexp, hI⟩ := hdata L ((le_max_left N M).trans_lt hp) u
  refine ⟨hc, hV, ?_, ?_⟩
  · intro i hi hVi γ hγ
    obtain ⟨hh, x, hx, hxne, hval⟩ := hexp i hi hVi γ hγ
    refine ⟨hh, x, hx, fun j => (hne x j).2 (hxne j), ?_⟩
    intro j
    rw [heval x j, ordZ_div_of_ordZ_eq_zero L _ _ (hxne j) (hunit j).1 (hunit j).2.2]
    exact hval j
  · intro s hs
    have hset :
        {x | x ∈ intPoints L k ∧ ∀ j, (F j).evalAt T.theta (Fin.append b x) ≠ 0} =
          {x | x ∈ intPoints L k ∧ ∀ j, polyAt L (G j) u x ≠ 0} := by
      ext x
      simp only [Set.mem_ofPred_eq, hne]
    have habs (x : Fin k → L.carrier) (j : Fin l) :
        absL L ((F j).evalAt T.theta (Fin.append b x)) = absL L (polyAt L (G j) u x) := by
      rw [heval x j, absL_div_of_absL_eq_one L _ _ (hunit j).2.1]
    calc
      igusaIntegralE T F b s = igusaIntegral L G u s := by
        unfold igusaIntegralE igusaIntegral
        dsimp only [L, u] at hset habs ⊢
        simp only [hset, habs]
      _ = _ := hI s hs

/-- **Remark 6.1 (5).** -/
theorem rem61_5 (P : Polynomial ℤ) : Rem61_5 P := by
  constructor
  · intro F L ι
    have hcast : ι.ι.comp (Int.castRingHom F.toPointedLocalField.carrier) =
        Int.castRingHom L.carrier := Subsingleton.elim _ _
    rw [← hcast, ← Polynomial.hom_eval₂, F.root_eq, map_zero]
  · intro F L ι hθ
    have hcons {n : ℕ} (x : Fin n → F.toPointedLocalField.carrier) :
        ι.ι ∘ Fin.cons F.theta x = Fin.cons L.theta (ι.ι ∘ x) := by
      funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · simpa only [Function.comp_apply, Fin.cons_zero] using hθ
      · simp only [Function.comp_apply, Fin.cons_succ]
    obtain ⟨he, hqf⟩ := remark_4_4_1.1 F.toPointedLocalField L.toPointedLocalField ι
    refine ⟨he, ?_, ?_⟩
    · intro n φ hφ x
      simpa only [hcons] using hqf φ hφ (Fin.cons F.theta x)
    · intro e he' p l r β Dt hβ hc b
      simpa only [hcons] using
        remark_4_4_1.2 F.toPointedLocalField L.toPointedLocalField ι e he' β Dt hβ hc
          (Fin.cons F.theta b)

end SpecializingHK.PaperII.Section6
