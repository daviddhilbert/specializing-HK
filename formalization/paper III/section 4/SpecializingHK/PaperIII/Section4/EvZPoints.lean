import SpecializingHK.PaperIII.Section4.EvZ

set_option autoImplicit false

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section4 SpecialTransformations.Section4.ResiduePurity
open DiamondIntegral.Section4.RVBoundedCharts

namespace SpecializingHK.PaperIII.Section4

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {k : Type} [Field k] [CharZero k] (L : LaurentSetting k M)

/-- **Definition 4.2, the paragraph after it.** Suppose (i) `L` is the Laurent setting
with `K = k((t))` and `K' = k^a((t))`, (ii) `a` is the bounded chart for `𝐔` over `K`,
and (iii) `γ` is an integer valuation tuple and `w` is a rational weight. Normalization
`u ↦ u rv(t)^{-γ}` gives a bijection

  `{u ∈ U(K') | vrv(u) = γ, ω_f(u) = w} ≃ U_{γ,w}(k^a)`,

with inverse `ξ ↦ ξ rv(t)^γ`.

The `K'`-points are RV tuples whose coordinate codes belong to `L.S'`. The valuation condition
uses `matchesPattern`, and the weight condition compares `correctedWeight` to `L.ratValue w`.
The `k^a`-points are the elements of `evSet` with coordinates in `residueParameterField L.S'`,
the embedded `k^a` by `LaurentSetting.residueParameterField_S'_eq_range`. Casting `γ` to
`WithTop ℤ` for `evSet` gives only finite coordinates, so the residue coordinates are nonzero.
`residuePart` reads the normalized coordinates in the residue field, and `residueRV` embeds
them back into RV. -/
theorem evSet_points_bijOn {n : ℕ} (a : BoundedChart L.baseRV n)
    (γ : Fin a.arity → ℤ) (w : ℚ) :
    let valuation : Fin a.arity → WithTop ℤ := fun i => γ i
    let source : Set (Fin a.arity → CanonicalRV.RVSort M) :=
      {u | rvValues u ∈ a.domain ∧ L.matchesPattern valuation (rvValues u) ∧
        a.correctedWeight (rvValues u) = L.ratValue w ∧ ∀ i, (u i).val ∈ L.S'}
    let target : Set (Fin a.arity → Res M) :=
      {x | x ∈ L.evSet a valuation w ∧ ∀ i, x i ∈ residueParameterField L.S'}
    let normalize : (Fin a.arity → CanonicalRV.RVSort M) → (Fin a.arity → Res M) :=
      fun u i => residuePart (u i * L.rvt ^ (-γ i))
    let scale : (Fin a.arity → Res M) → (Fin a.arity → CanonicalRV.RVSort M) :=
      fun x i => L.rvt ^ γ i * residueRV (x i)
    Set.BijOn normalize source target ∧ Set.InvOn scale normalize source target := by
  intro valuation source target normalize scale
  have hnormalize (u : Fin a.arity → CanonicalRV.RVSort M) :
      normalize u = L.strictNormalize valuation (u := rvValues u) (fun i => (u i).property) := by
    funext i
    change residuePart (u i * L.rvt ^ (-γ i)) = residuePart (u i / L.rvt ^ γ i)
    rw [zpow_neg, div_eq_mul_inv]
  have hspec (u : Fin a.arity → CanonicalRV.RVSort M)
      (hu : L.matchesPattern valuation (rvValues u)) :
      (∀ i, valuation i ≠ ⊤ → normalize u i ≠ 0) ∧
        (∀ i, valuation i = ⊤ → normalize u i = 0) ∧ scale (normalize u) = u := by
    rw [hnormalize]
    obtain ⟨hnonzero, hzero, hscale⟩ := L.strictNormalize_spec valuation
      (u := rvValues u) (fun i => (u i).property) hu
    exact ⟨hnonzero, hzero, rvValues_injective hscale⟩
  have hmaps : Set.MapsTo normalize source target := by
    intro u hu
    obtain ⟨hdomain, hvaluation, hweight, hpoint⟩ := hu
    obtain ⟨hnonzero, hzero, hscale⟩ := hspec u hvaluation
    refine ⟨⟨hnonzero, hzero, ?_⟩, ?_⟩
    · change ∃ _ : rvValues (scale (normalize u)) ∈ a.domain,
        a.correctedWeight (rvValues (scale (normalize u))) = L.ratValue w
      rw [hscale]
      exact ⟨hdomain, hweight⟩
    · intro i
      exact residuePart_mem L.S' _ (rv_mul_mem_base L.S' (hpoint i)
        (L.base_le_S' (L.rvtPowAux_mem_base (-γ i : ℤ))))
  have hmapsInv : Set.MapsTo scale target source := by
    intro x hx
    obtain ⟨⟨hnonzero, _, hdomain, hweight⟩, hpoint⟩ := hx
    exact ⟨hdomain, L.matchesPattern_scale valuation x hnonzero, hweight, fun i =>
      rv_mul_mem_base L.S' (L.base_le_S' (L.rvtPowAux_mem_base (valuation i))) (hpoint i)⟩
  have hleft : Set.LeftInvOn scale normalize source := fun u hu => (hspec u hu.2.1).2.2
  have hright : Set.RightInvOn scale normalize target := by
    intro x hx
    rw [hnormalize]
    exact L.strictNormalize_scale valuation (x := x) hx.1.2.1 _
  exact ⟨⟨hmaps, hleft.injOn, hright.surjOn hmapsInv⟩, ⟨hleft, hright⟩⟩

end SpecializingHK.PaperIII.Section4
