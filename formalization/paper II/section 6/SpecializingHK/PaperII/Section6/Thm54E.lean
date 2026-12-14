import SpecializingHK.PaperII.Section6.Statements

/-!
# Paper II, Section 6: Theorem 5.4 over `𝕊_{E,ϖ}`, and Theorems 5.6 and 5.7

Theorem 5.4 and the sentence before it over `B_C` (Section 5's `theorem_5_4` and
`theorem_5_4_well_defined` at `familyBaseE P C`, with the domains guarded by `P(y) = 0`);
Theorem 5.6 over `𝕊_{E,ϖ}` and Theorem 5.7 for the members of `𝔏_E`, applied as they are.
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

/-- Recover a parameter tuple by packing its first `VF` coordinate onto the remaining coordinates. -/
private theorem pack_head_tail {M : Type} {p q : ℕ} (a : Params (p + 1) q → M) :
    pack (a (Sum.inl 0)) (a ∘ Sum.map Fin.succ id) = a := by
  funext i
  rcases i with i | i
  · exact Fin.cases rfl (fun _ => rfl) i
  · rfl

/-- Guard the domain of an exponential code by `P(y) = 0` on the first `VF` parameter. -/
private def guardRootExp (P : Polynomial ℤ) {p q k : ℕ}
    (E : Section5.ExpCode (p + 1) q k) : Section5.ExpCode (p + 1) q k where
  A := guardRootVF P E.A
  ξ := E.ξ

/-- A definable family of exponential data over `C` at the roots of `P` becomes a definable family
over `B_C` after guarding the domain by `P(y) = 0`. -/
private theorem guardRootExp_isFamily {P : Polynomial ℤ} {p q k : ℕ}
    {C : LRVpt.Formula (Params (p + 1) q)} {E : Section5.ExpCode (p + 1) q k}
    (h : ExpIsFamilyE P C E) :
    (guardRootExp P E).IsFamily (familyBaseE P C) := by
  obtain ⟨hC, hA, hξ, hACVF, hBdd⟩ := h
  refine ⟨familyBaseE_isQF P hC, guardRootVF_isQF P hA, hξ, ?_, ?_⟩
  · intro K _ ϖ hK
    refine ⟨(isFamily_guardRootVF_familyBaseE_iff_forall_roots P C E.A).mpr
      (fun y hy => (hACVF K ϖ hK y hy).1), ?_⟩
    refine onRootFibres_iff.mp ?_
    intro y hy s hs hCs x hx hdom
    exact (hACVF K ϖ hK y hy).2 s hs hCs x hx
      ((holds_guardRootVF_dom_iff ϖ P E.A (pack y s) x).mp hdom).2
  · have hBdd' := (onRootFibres_realization_iff
      (Q := fun R a => ∀ W : VFCode.Obj R k, E.A.Realizes R a W →
        Section5.IsBounded R.hc R.S W) hC).mp hBdd
    intro R a ha hmem hB W hW
    rw [← pack_head_tail a] at ha hmem hB hW
    have hy : IsRootAt R.ϖ P (a (Sum.inl 0)) :=
      ((holds_familyBaseE_pack_iff R.ϖ P C _ _).mp hB).1
    exact hBdd' R _ ha hmem hB W
      ((guardRootVF_realizesIn_iff R.hc R.S.toGammaGroundContext.base R.ϖ P E.A hy _ W).mp hW)

/-- At a root of `P`, the root-guarded exponential code realizes the same exponential data as the
original code. -/
private theorem guardRootExp_realizesIn_iff {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {hc : CanonicalStructure.IsCanonical (M := M)} {p q k : ℕ}
    (T : PaperBase M) (ϖ : M) (P : Polynomial ℤ) (E : Section5.ExpCode (p + 1) q k)
    {y : M} (hy : IsRootAt ϖ P y) (s : Params p q → M)
    (D : Section5.ExpDatum hc T k) :
    (guardRootExp P E).RealizesIn T ϖ (pack y s) D ↔ E.RealizesIn T ϖ (pack y s) D := by
  have hiff := guardRootVF_realizesIn_iff hc T.toGammaGroundContext.base ϖ P E.A hy s D.obj.1
  constructor
  · rintro ⟨h, hξ⟩
    exact ⟨hiff.mp h, hξ⟩
  · rintro ⟨h, hξ⟩
    exact ⟨hiff.mpr h, hξ⟩

/-- On a rooted local field at `Fin.cons T.theta b`, the root-guarded exponential code is well
defined iff the original code is. -/
private theorem guardRootExp_wellDefinedL_iff (P : Polynomial ℤ) {p q k : ℕ}
    (E : Section5.ExpCode (p + 1) q k) (T : RootedLocalField P)
    (b : Fin p → T.toPointedLocalField.carrier) (c : Fin q → T.toPointedLocalField.RV) :
    (guardRootExp P E).WellDefinedL T.toPointedLocalField (Fin.cons T.theta b) c ↔
      E.WellDefinedL T.toPointedLocalField (Fin.cons T.theta b) c := by
  unfold Section5.ExpCode.WellDefinedL guardRootExp
  dsimp only
  rw [guardRootVF_volL P E.A T b c]
  refine and_congr_right fun _ => and_congr ?_ ?_
  · refine forall_congr' fun (t : Fin E.A.m → T.toPointedLocalField.RV) =>
      forall_congr' fun x => ?_
    rw [guardRootVF_fibreL P E.A T b c t]
    rfl
  · refine forall_congr' fun (t : Fin E.A.m → T.toPointedLocalField.RV) => ?_
    have hF := guardRootVF_fibreL P E.A T b c t
    change MeasurableSet ((guardRootVF P E.A).fibreL T.toPointedLocalField (Fin.cons T.theta b) c t) ∧
      (∀ ψ ∈ Section5.Psi T.toPointedLocalField.carrier,
        Measurable (fun x : (guardRootVF P E.A).fibreL T.toPointedLocalField (Fin.cons T.theta b) c t =>
          E.integrandL T.toPointedLocalField ψ (Fin.cons T.theta b) c t x.1)) ↔ _
    rw [hF]

/-- On a rooted local field at `Fin.cons T.theta b`, the root-guarded exponential code has the same
exponential integral as the original code. -/
private theorem guardRootExp_expIntL (P : Polynomial ℤ) {p q k : ℕ}
    (E : Section5.ExpCode (p + 1) q k) (T : RootedLocalField P)
    (ψ : AddChar T.toPointedLocalField.carrier ℂ)
    (b : Fin p → T.toPointedLocalField.carrier) (c : Fin q → T.toPointedLocalField.RV) :
    (guardRootExp P E).expIntL T.toPointedLocalField ψ (Fin.cons T.theta b) c =
      E.expIntL T.toPointedLocalField ψ (Fin.cons T.theta b) c := by
  unfold Section5.ExpCode.expIntL guardRootExp
  dsimp only
  refine tsum_congr fun (t : Fin E.A.m → T.toPointedLocalField.RV) => ?_
  rw [guardRootVF_fibreL P E.A T b c t]
  rfl

/-- **Theorem 5.4 over `𝕊_{E,ϖ}`** (Remark 6.1 (4)). -/
theorem thm54E (P : Polynomial ℤ) : Thm54E P := by
  intro p q k r C E n hFam hNeg
  rcases r with _ | r
  · exact ⟨0, fun _ _ _ _ _ => ⟨fun i => i.elim0, fun _ _ => Finset.sum_empty⟩⟩
  have hC : C.IsQF := (hFam 0).1
  let E' : Fin (r + 1) → Section5.ExpCode (p + 1) q k := fun i => guardRootExp P (E i)
  have hFam' : ∀ i, (E' i).IsFamily (familyBaseE P C) := fun i => guardRootExp_isFamily (hFam i)
  have hNeg' : ∀ (R : HenRealization) (b : Params (p + 1) q → R.M),
      IsSorted b → (∀ i, b i ∈ R.S.base) → Holds R.ϖ (familyBaseE P C) b →
        ∀ Dd : Fin (r + 1) → Section5.ExpDatum R.hc R.S k,
          (∀ i, (E' i).RealizesIn R.S R.ϖ b (Dd i)) →
            Section5.StablyNegligible R.hc R.hv R.S Dd n := by
    have hNegBase := (onRootFibres_realization_iff
      (Q := fun R b => ∀ Dd : Fin (r + 1) → Section5.ExpDatum R.hc R.S k,
        (∀ i, (E i).RealizesIn R.S R.ϖ b (Dd i)) →
          Section5.StablyNegligible R.hc R.hv R.S Dd n) hC).mp hNeg
    intro R b hb hmem hB Dd hDd
    rw [← pack_head_tail b] at hb hmem hB hDd
    have hy : IsRootAt R.ϖ P (b (Sum.inl 0)) :=
      ((holds_familyBaseE_pack_iff R.ϖ P C _ _).mp hB).1
    exact hNegBase R _ hb hmem hB Dd fun i =>
      (guardRootExp_realizesIn_iff R.S R.ϖ P (E i) hy _ (Dd i)).mp (hDd i)
  obtain ⟨N, hN⟩ := theorem_5_4 (familyBaseE P C) E' n hFam' hNeg'
  refine ⟨N, fun T hp b c hCb => ?_⟩
  have hB := (holdsAt_familyBaseE_iff T.toPointedLocalField P C T.theta b c).mpr ⟨T.root_eq, hCb⟩
  obtain ⟨hWD, hSum⟩ := hN T.toPointedLocalField hp (Fin.cons T.theta b) c hB
  refine ⟨fun i => (guardRootExp_wellDefinedL_iff P (E i) T b c).mp (hWD i), ?_⟩
  intro ψ hψ
  rw [← hSum ψ hψ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [guardRootExp_expIntL P (E i) T ψ b c]

/-- **The sentence before Theorem 5.4, over `𝕊_{E,ϖ}`.** -/
theorem expWellDefinedE (P : Polynomial ℤ) : ExpWellDefinedE P := by
  intro p q k C E hFam
  obtain ⟨N, hN⟩ := theorem_5_4_well_defined (familyBaseE P C) (guardRootExp P E)
    (guardRootExp_isFamily hFam)
  refine ⟨N, fun T hp b c hCb => ?_⟩
  have hB := (holdsAt_familyBaseE_iff T.toPointedLocalField P C T.theta b c).mpr ⟨T.root_eq, hCb⟩
  exact (guardRootExp_wellDefinedL_iff P E T b c).mp
    (hN T.toPointedLocalField hp (Fin.cons T.theta b) c hB)

/-- **Theorem 5.7 for the members of `𝔏_E`** (Remark 6.1 (6)). -/
theorem thm57E (P : Polynomial ℤ) : Thm57E P := by
  intro n d hn hd
  obtain ⟨N, hN⟩ := theorem_5_7 n d hn hd
  exact ⟨N, fun T hp _ _ ψ hψ G hG hdeg => hN T.toPointedLocalField.carrier hp ψ hψ G hG hdeg⟩

end SpecializingHK.PaperII.Section6
