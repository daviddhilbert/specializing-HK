import SpecializingHK.PaperII.Section5.Interfaces

/-!
# Paper II, Theorem 5.4 from its two parts

Theorem 5.4 follows from the certificates (`Thm54Cert`) and the computation in `L` (`Thm54Comp`)
by Lemma I.4.6 (1); the sentence before the theorem (`ExpWellDefined`) is the case of the zero
combination.
-/

set_option autoImplicit false

namespace SpecializingHK.PaperII.Section5

open SpecializingHK.PaperI.Section4

/-- **Theorem 5.4** from its certificate part and its computation part. -/
theorem thm54_of (hcert : Thm54Cert) (hcomp : Thm54Comp) : Thm54 := by
  intro p q k r B E n hE hneg
  obtain ⟨N, hN⟩ := certified_eventually (fun L b c => P1 E L b c ∧ P2 E L b c ∧ P3 E n L b c) B
    (fun K _ ϖ hK hsat s hs hB => hcert B E n hE hneg K ϖ hK hsat s hs hB)
  refine ⟨N, fun L hL b c hB => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hN L hL b c hB
  exact hcomp E n (fun i => (hE i).2.1) L b c h1 h2 h3

/-- **The sentence before Theorem 5.4**, from Theorem 5.4 applied to the combination `0 · 𝐄`. -/
theorem expWellDefined_of_thm54 (h : Thm54) : ExpWellDefined := by
  intro p q k B E hE
  obtain ⟨N, hN⟩ := h B ![E] ![0] (fun i => by fin_cases i; exact hE)
    (fun R b _ _ _ D _ c t _ => ⟨0, fun Wc Wct _ _ => by simp⟩)
  exact ⟨N, fun L hL b c hB => (hN L hL b c hB).1 0⟩

end SpecializingHK.PaperII.Section5
