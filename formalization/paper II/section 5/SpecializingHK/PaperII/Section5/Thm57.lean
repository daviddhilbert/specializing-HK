import SpecializingHK.PaperII.Section5.Thm57Comp
import SpecializingHK.PaperII.Section5.Thm57Cert

/-!
# Paper II, Theorem 5.7 from its two parts

Theorem 5.7 follows from the certificates (`Thm57Cert`, for the members of `𝔏`) and the computation
in `L` (`Thm57Comp`). A nonarchimedean local field `K` becomes a member of `𝔏` by the choice of a
point `ϖ ∈ 𝔪_K \ 0`; the property does not depend on the choice (proof of Theorem 5.7), and the
measurable structure of `K` is its Borel σ-algebra, as for the members of `𝔏`.
-/

set_option autoImplicit false

namespace SpecializingHK.PaperII.Section5

open SpecializingHK.PaperI.Section2

/-- **Theorem 5.7** from its certificate part and its computation part. -/
theorem thm57_of (hcert : Thm57Cert) (hcomp : Thm57Comp) : Thm57 := by
  intro n d hn hd
  obtain ⟨N, hN⟩ := hcert n d hn hd
  refine ⟨N, fun K _ _ _ _ m _ hp ψ hψ G hG hdeg => ?_⟩
  obtain rfl : m = borel K := BorelSpace.measurable_eq
  letI : MeasurableSpace K := borel K
  obtain ⟨ϖ, hϖ, -⟩ := exists_isPoint_ordZ_eq_two (L := K)
  let L : PointedLocalField := { carrier := K, point := ϖ, isPoint := hϖ }
  obtain ⟨P, V, ρ, hyp⟩ := hN L hp G hG hdeg
  obtain ⟨g, hg, hag⟩ := hcomp K G P V ρ hG hyp ψ hψ
  exact ⟨P, g, hyp.1, hg, hag⟩

end SpecializingHK.PaperII.Section5
