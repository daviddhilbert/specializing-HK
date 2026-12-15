import SpecializingHK.PaperIII.Section4.FibreDetectionAux8

/-!
# Paper III, Section 4: classes are determined by their fibres (Lemmas 4.8 (1) and 4.14)

Let `D ⊆ 𝔸^m_k` be constructible, `k` of characteristic zero. If an element `x` of `K_0(Var_D)` or
`K_0^exp(Var_D)` has, at every scheme point `p` of `D`, a fibre killed by a power of `𝕃` in
`K_0(Var_{κ(p)})`, then `x` is killed by a power of `𝕃` (`fibreDetection0`). Consequently two
elements of `𝐊_D` (or `𝐊^exp_D`) with the same fibres at all points of `D` are equal
(`KVar.eq_of_fibre`, `KExp.eq_of_fibre`; Lemmas 4.8 (1) and 4.14 of the paper).

The proof replaces the spreading out of the paper (EGA IV₃ §8) by the comparison with definable
sets and compactness:
* `x = [P] - [Q]` for constructible presentations (`K0.exists_cons_sub`);
* at a point `p`, realized by a tuple `a` in an algebraically closed field `N ⊇ k`, the fibre of
  `[P]` is the class of the fibre of `P` over `κ(p) ≅ k(a)`, and `K0.pts` turns the vanishing of
  `𝕃^n([P_p] - [Q_p])` into a phase-preserving definable bijection over `k(a)` between explicit
  definable sets (`DefRing.cls_eq_cls_iff`), that is, finitely many formulas over `k` in `a`;
* by compactness (`finite_formula_cover`, for the models of the complete theory of an
  algebraically closed field with constants for `k`) finitely many formulas suffice for all `a`;
  they cut `D` into constructible pieces over each of which the witness is a definable family of
  bijections over the piece, which gives the vanishing over the piece (`defClass_iso`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open AlgebraicGeometry CategoryTheory Topology

namespace SpecializingHK.PaperIII.Section4

variable {k : Type} [Field k] [CharZero k]

/-- **Fibre detection in `K0`, up to `𝕃`-torsion.** -/
theorem fibreDetection0 (D : ConsSet k) (e : Bool) : FibreDetection0 D e :=
  fibreDetection0_of_compactness D e

/-- **Lemma 4.8 (1).** Two elements of `𝐊_D` whose fibres agree at every point `p` of `D` are
equal. -/
theorem KVar.eq_of_fibre (D : ConsSet k) (x y : KVar D)
    (h : ∀ p : D.carrier, KR.fibre p x = KR.fibre p y) : x = y :=
  KR.eq_of_fibre D (fibreDetection0 D false) x y h

/-- **Lemma 4.14.** Two elements of `𝐊^exp_D` whose fibres agree at every point `p` of `D` are
equal. -/
theorem KExp.eq_of_fibre (D : ConsSet k) (x y : KExp D)
    (h : ∀ p : D.carrier, KR.fibre p x = KR.fibre p y) : x = y :=
  KR.eq_of_fibre D (fibreDetection0 D true) x y h

end SpecializingHK.PaperIII.Section4
