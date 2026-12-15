import SpecializingHK.PaperIII.Section3.FnPrE
import SpecializingHK.PaperIII.Section3.FamilyKRCClosure

/-!
# Paper III, Corollary 3.4 (2): partial integrals on a definable domain

Corollary 3.4 (2) of paper III (`\label{sp:fn}`) states that for a definable set `A ⊆ VF^N` over `𝕊_ϖ`, a
coordinate subset `E ⊆ [N]`, and `f ∈ fn(A, KRC)`, the partial integral `pr_E(f) : a ↦ ∫_{A_a} f` of `[F, §2]`
lies in `fn(pr_E(A), KRC)` and specializes, for `p_L` large, to `a ↦ ∫_{A_a(L)} f_L dx`, where `A_a` is the
fibre of `A` over `a`; and the same holds over `𝕊_ϖ⟨c⟩` for definable families over a set `C` of parameters,
uniformly in `c ∈ C(L)`.

This module complements `Fn`, `FnPrE`, `FamilyKRC` and `FamilyKRCLaws` (which treat partial integrals over all
of `L^m`) by incorporating the domain `A` (given by a quantifier-free code `α`) and the fibres `A_a(L)`:

* **Encoding of projections and fibres.** A definable set `A ⊆ VF^N` is given by a quantifier-free formula `α`,
  so `A(L)` is the set defined by `α` in `L` and the fibre `A_a(L)` is its slice over `a`. The projected
  domain `pr_E(A)` is definable over `𝕊_ϖ` by a quantifier-free formula `β` (by quantifier elimination), and
  the specialization equalities hold uniformly for all `a ∈ L^{|E|}` (hence in particular on `𝔓_{pr_E(A)}`,
  including at points `a` where `A_a(L)` is empty, where both sides vanish).
* **Domain projections**: `pintDomain` (for the first `n` of `n + m` coordinates), `prPermDomain` (for a
  permutation `σ` of `n + m` coordinates, keeping `σ(0), …, σ(n - 1)`), and `prEDomain` (for an arbitrary
  subset `E : Finset (Fin N)`, matching Fourier-ACVF's `Setting.Fun.prE`), together with quantifier-free codes
  for the projected domains (`exists_qf_prPermDomain`, `exists_qf_pintDomain`, `exists_qf_prEDomain`,
  `exists_qf_family_prPermDomain`, `exists_qf_family_pintDomain`, `exists_qf_family_prEDomain`);
* **Membership in `fn(pr_E(A), KRC)`**: `insideOn_prPerm`, `insideOn_prE`, `pint_mem_funOnSubring`,
  `prPerm_mem_funOnSubring`, `prE_mem_funOnSubring`;
* **Specialization over the fibres `A_a(L)`**: `corollary_3_4_2_pint_domain`, `corollary_3_4_2_prPerm_domain`,
  `corollary_3_4_2_prPerm_domain_germ`, `corollary_3_4_2_prE_domain`, `corollary_3_4_2_prE_domain_germ` (the
  germ equalities in `ℝ^{𝔓_{pr_E(A)}}/𝔉` for the homomorphism of `corollary_3_4_1`);
* **Definable families over `𝕊_ϖ⟨c⟩`, uniformly in `c ∈ C(L)`**: `corollary_3_4_2_family_pint_domain`,
  `corollary_3_4_2_family_pint_domain_self`, `corollary_3_4_2_family_prPerm_domain`,
  `corollary_3_4_2_family_prPerm_domain_closed`, `KRCFamily.exists_prE`,
  `corollary_3_4_2_family_prE_domain`, and `corollary_3_4_2_family_prE_domain_closed`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language MeasureTheory
open scoped Matrix
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section2 (VF)
open FourierSection2

namespace SpecializingHK.PaperIII.Section3

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5

open private KRCFamily.loc_eq_zero_off_domain KRCFamily.RepresentsAt.pint
  from SpecializingHK.PaperIII.Section3.FamilyKRCLaws

/-! ### Coordinate projections of domains -/

section Projections

/-- The projection of `A ⊆ K^{n + m}` onto the first `n` coordinates (forgetting the last `m` coordinates). -/
def pintDomain {K : Type*} {n m : ℕ} (A : Set (Fin (n + m) → K)) : Set (Fin n → K) :=
  {a | ∃ y : Fin m → K, Fin.append a y ∈ A}

/-- `pintDomain A` is the image of `A` under the projection to the first `n` coordinates. -/
theorem pintDomain_eq_image {K : Type*} {n m : ℕ} (A : Set (Fin (n + m) → K)) :
    pintDomain A = (fun x : Fin (n + m) → K => x ∘ Fin.castAdd m) '' A := by
  ext a
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨Fin.append a y, hy, ?_⟩
    funext i
    simp
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x ∘ Fin.natAdd n, ?_⟩
    have hcomp : Fin.append (x ∘ Fin.castAdd m) (x ∘ Fin.natAdd n) = x :=
      Fin.append_castAdd_natAdd (f := x)
    exact hcomp.symm ▸ hx

/-- The projection of `A ⊆ K^{n + m}` onto the coordinates `σ(0), …, σ(n - 1)` (forgetting the remaining `m`
coordinates `σ(n), …, σ(n + m - 1)`), matching Fourier-ACVF's `Setting.Fun.prPerm σ`. -/
def prPermDomain {K : Type*} {n m : ℕ} (σ : Equiv.Perm (Fin (n + m)))
    (A : Set (Fin (n + m) → K)) : Set (Fin n → K) :=
  {a | ∃ y : Fin m → K, (Fin.append a y) ∘ σ.symm ∈ A}

/-- `prPermDomain σ A` is the image of `A` under the coordinate projection `x ↦ (i ↦ x (σ i))` onto the
first `n` coordinates under `σ`. -/
theorem prPermDomain_eq_image {K : Type*} {n m : ℕ} (σ : Equiv.Perm (Fin (n + m)))
    (A : Set (Fin (n + m) → K)) :
    prPermDomain σ A = (fun x : Fin (n + m) → K => x ∘ σ ∘ Fin.castAdd m) '' A := by
  ext a
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨(Fin.append a y) ∘ σ.symm, hy, ?_⟩
    funext i
    simp
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x ∘ σ ∘ Fin.natAdd n, ?_⟩
    have hcomp : (Fin.append (x ∘ σ ∘ Fin.castAdd m) (x ∘ σ ∘ Fin.natAdd n)) ∘ σ.symm = x := by
      have h : Fin.append (x ∘ σ ∘ Fin.castAdd m) (x ∘ σ ∘ Fin.natAdd n) = x ∘ σ :=
        Fin.append_castAdd_natAdd (f := x ∘ σ)
      rw [h]
      funext k
      simp
    rwa [hcomp]

/-- The permutation of `Fin (E.card + (N - E.card))` used by Fourier-ACVF's `Setting.Fun.prE`,
sending the first `E.card` coordinates into `E` (reindexed along `Setting.dimSplit E`). -/
def prEPerm {N : ℕ} (E : Finset (Fin N)) : Equiv.Perm (Fin (E.card + (N - E.card))) :=
  Setting.permOf (E.map (finCongr (Setting.dimSplit E)).toEmbedding) (by rw [Finset.card_map])

/-- The `i`-th coordinate index in `E` selected by `prEPerm E` belongs to `E`. -/
theorem prEPerm_coord_mem {N : ℕ} (E : Finset (Fin N)) (i : Fin E.card) :
    (finCongr (Setting.dimSplit E)).symm (prEPerm E (Fin.castAdd (N - E.card) i)) ∈ E := by
  have hmem := Setting.permOf_mem (E.map (finCongr (Setting.dimSplit E)).toEmbedding)
    (by rw [Finset.card_map]) i
  rw [Finset.mem_map] at hmem
  rcases hmem with ⟨k, hk, heq⟩
  have hk' : (finCongr (Setting.dimSplit E)).symm (prEPerm E (Fin.castAdd (N - E.card) i)) = k := by
    unfold prEPerm
    rw [← heq]
    exact (finCongr (Setting.dimSplit E)).symm_apply_apply k
  rwa [hk']

/-- Combine coordinates `a` on `E` and `y` on `Eᶜ` into a point of `K^N`, matching `Setting.Fun.prE`. -/
def prECombine {K : Type*} {N : ℕ} (E : Finset (Fin N))
    (a : Fin E.card → K) (y : Fin (N - E.card) → K) : Fin N → K :=
  ((Fin.append a y) ∘ (prEPerm E).symm) ∘ finCongr (Setting.dimSplit E)

/-- The projection `pr_E(A) ⊆ K^{|E|}` of `A ⊆ K^N` onto `E ⊆ [N]`, matching Fourier-ACVF's `Setting.Fun.prE`. -/
def prEDomain {K : Type*} {N : ℕ} (E : Finset (Fin N)) (A : Set (Fin N → K)) :
    Set (Fin E.card → K) :=
  {a | ∃ y : Fin (N - E.card) → K, prECombine E a y ∈ A}

/-- `prEDomain E A` is the image of `A` under the coordinate projection onto `E` (ordered by `prEPerm E`). -/
theorem prEDomain_eq_image {K : Type*} {N : ℕ} (E : Finset (Fin N)) (A : Set (Fin N → K)) :
    prEDomain E A =
      (fun x : Fin N → K =>
        x ∘ (finCongr (Setting.dimSplit E)).symm ∘ prEPerm E ∘ Fin.castAdd (N - E.card)) '' A := by
  let e : Fin N ≃ Fin (E.card + (N - E.card)) := finCongr (Setting.dimSplit E)
  let A' : Set (Fin (E.card + (N - E.card)) → K) := {z | z ∘ e ∈ A}
  have h1 : prEDomain E A = prPermDomain (prEPerm E) A' := rfl
  rw [h1, prPermDomain_eq_image]
  ext a
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z ∘ e, hz, ?_⟩
    funext i
    simp only [Function.comp_apply, e, Equiv.apply_symm_apply]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x ∘ e.symm, ?_, rfl⟩
    change (x ∘ e.symm) ∘ e ∈ A
    simpa only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] using hx

end Projections

/-! ### Membership `pr_E(f) ∈ fn(pr_E(A), KRC)` -/

section InsideOn

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- Permuting the coordinates of a function on `A` gives a function on the permuted domain `{y | y ∘ σ⁻¹ ∈ A}`. -/
theorem insideOn_permute {T : Setting M} {n : ℕ} (σ : Equiv.Perm (Fin n))
    {A : Set (Fin n → VF M)} {f : T.Fun n} (hf : Setting.Fun.InsideOn T A f) :
    Setting.Fun.InsideOn T {y | y ∘ σ.symm ∈ A} (Setting.Fun.permute T σ f) := by
  refine (hf.affine (σ.permMatrix (VF M)) (T.permMatrix_mem σ) (Setting.permMatrix_det_ne σ)
    0 (fun _ => T.zero_mem_base)).mono ?_
  rintro y ⟨x, hx, rfl⟩
  have hcomp : (σ.permMatrix (VF M) *ᵥ x + 0) ∘ σ.symm = x := by
    funext i
    simp only [add_zero, Function.comp_apply, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_toPEquiv_mulVec, Equiv.apply_symm_apply]
  simpa only [Set.mem_ofPred_eq, hcomp] using hx

/-- **Corollary 3.4 (2), domain of `pr_E(f)` (via `prPerm`, over any base `T`).**
If `f ∈ fn(A, KRC)` over `T`, then `Setting.Fun.prPerm T σ f ∈ fn(prPermDomain σ A, KRC)`. -/
theorem insideOn_prPerm {T : Setting M} {n m : ℕ} (σ : Equiv.Perm (Fin (n + m)))
    {A : Set (Fin (n + m) → VF M)} {f : T.Fun (n + m)} (hf : Setting.Fun.InsideOn T A f) :
    Setting.Fun.InsideOn T (prPermDomain σ A) (Setting.Fun.prPerm T σ f) :=
  (insideOn_permute σ hf).pint

/-- Casting the dimension of a function on `A` gives a function on `{x | x ∘ finCongr h ∈ A}`. -/
theorem insideOn_castDim {T : Setting M} {N N' : ℕ} (h : N = N')
    {A : Set (Fin N → VF M)} {f : T.Fun N} (hf : Setting.Fun.InsideOn T A f) :
    Setting.Fun.InsideOn T {x : Fin N' → VF M | x ∘ finCongr h ∈ A} (Setting.Fun.castDim T h f) := by
  subst h
  exact hf

/-- **Corollary 3.4 (2), domain of `pr_E(f)` (for `E ⊆ [N]`, over any base `T`).**
If `f ∈ fn(A, KRC)` over `T`, then `Setting.Fun.prE T E f ∈ fn(prEDomain E A, KRC)`. -/
theorem insideOn_prE {T : Setting M} {N : ℕ} (E : Finset (Fin N))
    {A : Set (Fin N → VF M)} {f : T.Fun N} (hf : Setting.Fun.InsideOn T A f) :
    Setting.Fun.InsideOn T (prEDomain E A) (Setting.Fun.prE T E f) :=
  insideOn_prPerm (prEPerm E) (insideOn_castDim (Setting.dimSplit E) hf)

variable (hc : CanonicalStructure.IsCanonical (M := M)) (S : PaperBase M)

/-- **Corollary 3.4 (2), `pr_E(f) ∈ fn(pr_E(A), KRC)` for the first `n` coordinates.**
Over `𝕊_ϖ`, if `f ∈ fn(A, KRC)` (`funOnSubring`), then its partial integral over the last `m` coordinates lies
in `fn(pintDomain A, KRC)`. -/
theorem pint_mem_funOnSubring {n m : ℕ} {A : Set (Fin (n + m) → VF M)}
    {f : (fourierSetting hc S).Fun (n + m)} (hf : f ∈ funOnSubring hc S A) :
    Setting.Fun.pint (fourierSetting hc S) f ∈ funOnSubring hc S (pintDomain A) :=
  hf.pint

/-- **Corollary 3.4 (2), `pr_E(f) ∈ fn(pr_E(A), KRC)` via a permutation `σ`.**
Over `𝕊_ϖ`, if `f ∈ fn(A, KRC)`, then `Setting.Fun.prPerm _ σ f ∈ fn(prPermDomain σ A, KRC)`. -/
theorem prPerm_mem_funOnSubring {n m : ℕ} (σ : Equiv.Perm (Fin (n + m)))
    {A : Set (Fin (n + m) → VF M)} {f : (fourierSetting hc S).Fun (n + m)}
    (hf : f ∈ funOnSubring hc S A) :
    Setting.Fun.prPerm (fourierSetting hc S) σ f ∈ funOnSubring hc S (prPermDomain σ A) :=
  insideOn_prPerm σ hf

/-- **Corollary 3.4 (2), `pr_E(f) ∈ fn(pr_E(A), KRC)` for `E ⊆ [N]`.**
Over `𝕊_ϖ`, if `f ∈ fn(A, KRC)`, then `Setting.Fun.prE _ E f ∈ fn(prEDomain E A, KRC)`. -/
theorem prE_mem_funOnSubring {N : ℕ} (E : Finset (Fin N))
    {A : Set (Fin N → VF M)} {f : (fourierSetting hc S).Fun N}
    (hf : f ∈ funOnSubring hc S A) :
    Setting.Fun.prE (fourierSetting hc S) E f ∈ funOnSubring hc S (prEDomain E A) :=
  insideOn_prE E hf

end InsideOn

/-! ### Quantifier-free codes for projected domains -/

section QFCodes

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) (ϖ : M)

include hc in
/-- The projection `prPermDomain σ A` of a definable set `A ⊆ VF^{n + m}` over `𝕊_ϖ` is defined by a
quantifier-free formula over `𝕊_ϖ`. -/
theorem exists_qf_prPermDomain {n m : ℕ} (σ : Equiv.Perm (Fin (n + m)))
    (α : LRVpt.Formula (Fin (n + m) ⊕ Fin 0))
    (A : Set (Fin (n + m) → VF M)) (hA : A = {x | Holds ϖ α (vfAssign x)}) :
    ∃ β : LRVpt.Formula (Fin n ⊕ Fin 0), β.IsQF ∧
      prPermDomain σ A = {a : Fin n → VF M | Holds ϖ β (vfAssign a)} := by
  let I := (Fin n ⊕ Fin 0) ⊕ Fin m
  let rel : Fin (n + m) ⊕ Fin 0 → I :=
    Sum.elim
      (fun k => Fin.addCases (fun i : Fin n => Sum.inl (Sum.inl i)) (fun j : Fin m => Sum.inr j) (σ.symm k))
      Fin.elim0
  let sorts : LRVpt.Formula I := Formula.iInf fun j : Fin m => PtTerm.isVF (Term.var (Sum.inr j))
  let χ : LRVpt.Formula (Fin n ⊕ Fin 0) := Formula.iExs (Fin m) (sorts ⊓ α.relabel rel)
  obtain ⟨β, hβq, hβeq⟩ := AffineAux.pointed_qe hc ϖ χ
  have hcomp (a : Fin n → VF M) (y : Fin m → VF M) :
      Sum.elim (vfAssign a) (Subtype.val ∘ y) ∘ rel = vfAssign ((Fin.append a y) ∘ σ.symm) := by
    funext u
    rcases u with k | k
    · change Sum.elim (vfAssign a) (Subtype.val ∘ y)
          (Fin.addCases (fun i : Fin n => Sum.inl (Sum.inl i)) (fun j : Fin m => Sum.inr j) (σ.symm k)) =
        (Fin.append a y (σ.symm k)).val
      refine Fin.addCases (fun i => ?_) (fun j => ?_) (σ.symm k) <;>
        simp [vfAssign]
    · exact k.elim0
  refine ⟨β, hβq, ?_⟩
  ext a
  rw [Set.mem_ofPred_eq, hβeq (vfAssign a)]
  change a ∈ prPermDomain σ A ↔ χ.Realize (M := Pointed M ϖ) (vfAssign a)
  rw [Formula.realize_iExs]
  constructor
  · rintro ⟨y, hy⟩
    rw [hA] at hy
    refine ⟨Subtype.val ∘ y, Formula.realize_inf.mpr ⟨?_, ?_⟩⟩
    · exact Formula.realize_iInf.mpr fun j => Formula.realize_rel₁.mpr (y j).property
    · rw [Formula.realize_relabel, hcomp a y]
      exact hy
  · rintro ⟨t, ht⟩
    obtain ⟨hs, hαt⟩ := Formula.realize_inf.mp ht
    have hvf (j : Fin m) : iVF (t j) :=
      Formula.realize_rel₁.mp (Formula.realize_iInf.mp hs j)
    let y : Fin m → VF M := fun j => ⟨t j, hvf j⟩
    have hty : t = Subtype.val ∘ y := rfl
    rw [Formula.realize_relabel, hty, hcomp a y] at hαt
    exact ⟨y, hA.symm ▸ hαt⟩

include hc in
/-- The projection `pintDomain A` of a definable set `A ⊆ VF^{n + m}` over `𝕊_ϖ` is defined by a
quantifier-free formula over `𝕊_ϖ`. -/
theorem exists_qf_pintDomain {n m : ℕ}
    (α : LRVpt.Formula (Fin (n + m) ⊕ Fin 0))
    (A : Set (Fin (n + m) → VF M)) (hA : A = {x | Holds ϖ α (vfAssign x)}) :
    ∃ β : LRVpt.Formula (Fin n ⊕ Fin 0), β.IsQF ∧
      pintDomain A = {a : Fin n → VF M | Holds ϖ β (vfAssign a)} :=
  exists_qf_prPermDomain hc ϖ (Equiv.refl _) α A hA

include hc in
/-- The projection `prEDomain E A` of a definable set `A ⊆ VF^N` over `𝕊_ϖ` is defined by a
quantifier-free formula over `𝕊_ϖ`. -/
theorem exists_qf_prEDomain {N : ℕ} (E : Finset (Fin N))
    (α : LRVpt.Formula (Fin N ⊕ Fin 0))
    (A : Set (Fin N → VF M)) (hA : A = {x | Holds ϖ α (vfAssign x)}) :
    ∃ β : LRVpt.Formula (Fin E.card ⊕ Fin 0), β.IsQF ∧
      prEDomain E A = {a : Fin E.card → VF M | Holds ϖ β (vfAssign a)} := by
  let e : Fin N ≃ Fin (E.card + (N - E.card)) := finCongr (Setting.dimSplit E)
  let α' : LRVpt.Formula (Fin (E.card + (N - E.card)) ⊕ Fin 0) := α.relabel (Sum.map e id)
  let A' : Set (Fin (E.card + (N - E.card)) → VF M) := {z | z ∘ e ∈ A}
  have hA' : A' = {z | Holds ϖ α' (vfAssign z)} := by
    ext z
    change z ∘ e ∈ A ↔ Holds ϖ (α.relabel (Sum.map e id)) (vfAssign z)
    rw [hA, Set.mem_ofPred_eq, AffineAux.holds_relabel]
    have hcomp : vfAssign z ∘ Sum.map e id = vfAssign (z ∘ e) := by
      funext u; rcases u with k | k
      · rfl
      · exact k.elim0
    rw [hcomp]
  exact exists_qf_prPermDomain hc ϖ (prEPerm E) α' A' hA'

include hc in
/-- For a definable family `A_c = {x | α(c, x)} ⊆ VF^{n + m}` over `VF^p`, the projected family
`prPermDomain σ A_c ⊆ VF^n` is defined by a quantifier-free formula `β(c, a)`. -/
theorem exists_qf_family_prPermDomain {p n m : ℕ} (σ : Equiv.Perm (Fin (n + m)))
    (α : LRVpt.Formula (Fin (p + (n + m)) ⊕ Fin 0)) :
    ∃ β : LRVpt.Formula (Fin (p + n) ⊕ Fin 0), β.IsQF ∧
      ∀ c : Fin p → VF M,
        prPermDomain σ {x : Fin (n + m) → VF M | Holds ϖ α (vfAssign (Fin.append c x))} =
          {a : Fin n → VF M | Holds ϖ β (vfAssign (Fin.append c a))} := by
  let I := (Fin (p + n) ⊕ Fin 0) ⊕ Fin m
  let rel : Fin (p + (n + m)) ⊕ Fin 0 → I :=
    Sum.elim
      (Fin.addCases
        (fun l : Fin p => Sum.inl (Sum.inl (Fin.castAdd n l)))
        (fun k : Fin (n + m) =>
          Fin.addCases
            (fun i : Fin n => Sum.inl (Sum.inl (Fin.natAdd p i)))
            (fun j : Fin m => Sum.inr j)
            (σ.symm k)))
      Fin.elim0
  let sorts : LRVpt.Formula I := Formula.iInf fun j : Fin m => PtTerm.isVF (Term.var (Sum.inr j))
  let χ : LRVpt.Formula (Fin (p + n) ⊕ Fin 0) := Formula.iExs (Fin m) (sorts ⊓ α.relabel rel)
  obtain ⟨β, hβq, hβeq⟩ := AffineAux.pointed_qe hc ϖ χ
  have hcomp (c : Fin p → VF M) (a : Fin n → VF M) (y : Fin m → VF M) :
      Sum.elim (vfAssign (Fin.append c a)) (Subtype.val ∘ y) ∘ rel =
        vfAssign (Fin.append c ((Fin.append a y) ∘ σ.symm)) := by
    funext u
    rcases u with k | k
    · refine Fin.addCases (fun l => ?_) (fun k' => ?_) k
      · simp [rel, vfAssign]
      · simp only [Function.comp_apply, rel, Sum.elim_inl, Fin.addCases_right]
        change Sum.elim (vfAssign (Fin.append c a)) (Subtype.val ∘ y)
            (Fin.addCases (fun i : Fin n => Sum.inl (Sum.inl (Fin.natAdd p i)))
              (fun j : Fin m => Sum.inr j) (σ.symm k')) =
          (Fin.append c ((Fin.append a y) ∘ σ.symm) (Fin.natAdd p k')).val
        rw [Fin.append_right, Function.comp_apply]
        refine Fin.addCases (fun i => ?_) (fun j => ?_) (σ.symm k') <;>
          simp [vfAssign]
    · exact k.elim0
  refine ⟨β, hβq, fun c => ?_⟩
  ext a
  rw [Set.mem_ofPred_eq, hβeq (vfAssign (Fin.append c a))]
  change a ∈ prPermDomain σ {x | Holds ϖ α (vfAssign (Fin.append c x))} ↔
    χ.Realize (M := Pointed M ϖ) (vfAssign (Fin.append c a))
  rw [Formula.realize_iExs]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨Subtype.val ∘ y, Formula.realize_inf.mpr ⟨?_, ?_⟩⟩
    · exact Formula.realize_iInf.mpr fun j => Formula.realize_rel₁.mpr (y j).property
    · rw [Formula.realize_relabel, hcomp c a y]
      exact hy
  · rintro ⟨t, ht⟩
    obtain ⟨hs, hαt⟩ := Formula.realize_inf.mp ht
    have hvf (j : Fin m) : iVF (t j) :=
      Formula.realize_rel₁.mp (Formula.realize_iInf.mp hs j)
    let y : Fin m → VF M := fun j => ⟨t j, hvf j⟩
    have hty : t = Subtype.val ∘ y := rfl
    rw [Formula.realize_relabel, hty, hcomp c a y] at hαt
    exact ⟨y, hαt⟩

include hc in
/-- For a definable family `A_c = {x | α(c, x)} ⊆ VF^{n + m}` over `VF^p`, the projected family
`pintDomain A_c ⊆ VF^n` is defined by a quantifier-free formula `β(c, a)`. -/
theorem exists_qf_family_pintDomain {p n m : ℕ}
    (α : LRVpt.Formula (Fin (p + (n + m)) ⊕ Fin 0)) :
    ∃ β : LRVpt.Formula (Fin (p + n) ⊕ Fin 0), β.IsQF ∧
      ∀ c : Fin p → VF M,
        pintDomain {x : Fin (n + m) → VF M | Holds ϖ α (vfAssign (Fin.append c x))} =
          {a : Fin n → VF M | Holds ϖ β (vfAssign (Fin.append c a))} :=
  exists_qf_family_prPermDomain hc ϖ (Equiv.refl _) α

include hc in
/-- For a definable family `A_c = {x | α(c, x)} ⊆ VF^N` over `VF^p` and `E ⊆ [N]`, the projected family
`prEDomain E A_c ⊆ VF^{|E|}` is defined by a quantifier-free formula `β(c, a)`. -/
theorem exists_qf_family_prEDomain {p N : ℕ} (E : Finset (Fin N))
    (α : LRVpt.Formula (Fin (p + N) ⊕ Fin 0)) :
    ∃ β : LRVpt.Formula (Fin (p + E.card) ⊕ Fin 0), β.IsQF ∧
      ∀ c : Fin p → VF M,
        prEDomain E {x : Fin N → VF M | Holds ϖ α (vfAssign (Fin.append c x))} =
          {a : Fin E.card → VF M | Holds ϖ β (vfAssign (Fin.append c a))} := by
  let e : Fin N ≃ Fin (E.card + (N - E.card)) := finCongr (Setting.dimSplit E)
  let e' : Fin (p + N) ≃ Fin (p + (E.card + (N - E.card))) :=
    finCongr (congrArg (p + ·) (Setting.dimSplit E))
  let α' : LRVpt.Formula (Fin (p + (E.card + (N - E.card))) ⊕ Fin 0) := α.relabel (Sum.map e' id)
  obtain ⟨β, hβq, hβ⟩ := exists_qf_family_prPermDomain hc ϖ (prEPerm E) α'
  refine ⟨β, hβq, fun c => ?_⟩
  have hset :
      prEDomain E {x : Fin N → VF M | Holds ϖ α (vfAssign (Fin.append c x))} =
        prPermDomain (prEPerm E)
          {z : Fin (E.card + (N - E.card)) → VF M | Holds ϖ α' (vfAssign (Fin.append c z))} := by
    ext a
    refine exists_congr fun y => ?_
    change Holds ϖ α (vfAssign (Fin.append c (((Fin.append a y) ∘ (prEPerm E).symm) ∘ e))) ↔
      Holds ϖ (α.relabel (Sum.map e' id)) (vfAssign (Fin.append c ((Fin.append a y) ∘ (prEPerm E).symm)))
    rw [AffineAux.holds_relabel]
    have hcomp (z : Fin (E.card + (N - E.card)) → VF M) :
        vfAssign (Fin.append c z) ∘ Sum.map e' id = vfAssign (Fin.append c (z ∘ e)) := by
      funext u
      rcases u with k | k
      · refine Fin.addCases (fun l => ?_) (fun j => ?_) k
        · have hl : e' (Fin.castAdd N l) = Fin.castAdd (E.card + (N - E.card)) l := by ext; rfl
          simp [vfAssign, hl]
        · have hj : e' (Fin.natAdd p j) = Fin.natAdd p (e j) := by ext; rfl
          simp [vfAssign, hj]
      · exact k.elim0
    rw [hcomp]
  exact hset.trans (hβ c)

end QFCodes

/-! ### Corollary 3.4 (2) over `𝕊_ϖ`: specialization of `pr_E(f)` over the fibres `A_a(L)` -/

section Pointed

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M)) [CharZero (VF M)]
  (ϖ : M) (hU : ModelsTheory ϖ ACVFpt) (S : PaperBase M) (hS : S.base = pointedBase hc ϖ)

include hU hS in
/-- Any representative `R` of a function `f ∈ fn(A, KRC)` vanishes locally outside `A(L)` for `p_L` large,
uniformly in the point. -/
theorem repLocal_eq_zero_off_domain {n : ℕ}
    (α : LRVpt.Formula (Fin n ⊕ Fin 0)) (hα : α.IsQF)
    (A : Set (Fin n → VF M)) (hA : A = {a | Holds ϖ α (vfAssign a)})
    (R : Bounded.Rep (M := M) (S.base : Set M) n)
    (hf : (Quotient.mk _ R : (fourierSetting hc S).Fun n) ∈ funOnSubring hc S A) :
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ a : Fin n → L.carrier,
      ¬ L.HoldsAt α a Fin.elim0 → repLocal hc ϖ hU S hS R L a = 0 := by
  obtain ⟨N, hN⟩ := SchwartzAux.repLocal_eq_zero_of_value_eq_zero hc ϖ hU S hS α.not hα.not R
    (fun a ha => by
      have ha' : a ∉ A := by
        rw [hA]
        exact (Formula.realize_not (M := Pointed M ϖ)).mp ha
      exact Setting.Fun.InsideOn.value_eq_zero hf a ha')
  refine ⟨N, fun L hL a ha => hN L hL a ?_⟩
  exact (Formula.realize_not (M := Pointed L.K L.pt)).mpr ha

include hU hS in
/-- **Corollary 3.4 (2), `pr_E(f)` on a definable domain `A`, for the last `m` coordinates.**
Assume:
(i) `A ⊆ VF^{n + m}` is defined over `𝕊_ϖ` by the quantifier-free formula `α`;
(ii) `f ∈ fn(A, KRC)` (`funOnSubring hc S A`), with representative `R` (for instance, one over `A`);
(iii) `R'` is any representative of `Setting.Fun.pint _ f` (for instance, one over `pintDomain A`).

Then:
1. `pr_E(f) ∈ fn(pr_E(A), KRC)` (with `pr_E(A) = pintDomain A`, the projection to the first `n` coordinates);
2. for `p_L` large, uniformly in `a ∈ L^n`,
   ```
   (pr_E f)_L(a) = ∫_{A_a(L)} f_L(a, y) dy,
   ```
   where the fibre of `A(L)` over `a` is
   ```
   A_a(L) = {y ∈ L^m | L ⊨ α(a, y)}.
   ``` -/
theorem corollary_3_4_2_pint_domain {n m : ℕ}
    (α : LRVpt.Formula (Fin (n + m) ⊕ Fin 0)) (hα : α.IsQF)
    (A : Set (Fin (n + m) → VF M)) (hA : A = {x | Holds ϖ α (vfAssign x)})
    (f : funOnSubring hc S A)
    (R : Bounded.Rep (M := M) (S.base : Set M) (n + m))
    (hR : (Quotient.mk _ R : (fourierSetting hc S).Fun (n + m)) = f.val)
    (R' : Bounded.Rep (M := M) (S.base : Set M) n)
    (hR' : (Quotient.mk _ R' : (fourierSetting hc S).Fun n) =
      Setting.Fun.pint (fourierSetting hc S) f.val) :
    Setting.Fun.pint (fourierSetting hc S) f.val ∈ funOnSubring hc S (pintDomain A) ∧
      ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ a : Fin n → L.carrier,
        repLocal hc ϖ hU S hS R' L a =
          ∫ y in {y : Fin m → L.carrier | L.HoldsAt α (Fin.append a y) Fin.elim0},
            repLocal hc ϖ hU S hS R L (Fin.append a y) ∂(dxMeasure L.carrier m) := by
  refine ⟨pint_mem_funOnSubring hc S f.property, ?_⟩
  have hmk : (Quotient.mk _ R' : (fourierSetting hc S).Fun n) = Quotient.mk _ (Bounded.Rep.pint R) := by
    rw [hR', ← hR]; rfl
  obtain ⟨N₁, hN₁⟩ := SchwartzAux.repLocal_eq_of_mk_eq hc ϖ hU S hS R' (Bounded.Rep.pint R) hmk
  obtain ⟨N₂, hN₂⟩ := corollary_3_4_2_pint hc ϖ hU S hS R
  obtain ⟨N₃, hN₃⟩ := repLocal_eq_zero_off_domain hc ϖ hU S hS α hα A hA R (hR.symm ▸ f.property)
  refine ⟨max N₁ (max N₂ N₃), fun L hL a => ?_⟩
  obtain ⟨hL₁, hL'⟩ := max_lt_iff.mp hL
  obtain ⟨hL₂, hL₃⟩ := max_lt_iff.mp hL'
  have hfull := setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    (t := Set.univ) (f := fun y => repLocal hc ϖ hU S hS R L (Fin.append a y))
    (μ := dxMeasure L.carrier m) MeasurableSet.univ.nullMeasurableSet
    (Set.subset_univ {y : Fin m → L.carrier | L.HoldsAt α (Fin.append a y) Fin.elim0})
    (Filter.Eventually.of_forall fun y hy => hN₃ L hL₃ (Fin.append a y) hy.2)
  rw [Measure.restrict_univ] at hfull
  rw [hN₁ L hL₁ a, hN₂ L hL₂ a, ← hfull]

include hU hS in
/-- **Corollary 3.4 (2), `pr_E(f)` on a definable domain `A`, for any set of coordinates via a permutation.**
Assume:
(i) `σ` is a permutation of `Fin (n + m)`, selecting `E = σ({0, …, n - 1})`;
(ii) `A ⊆ VF^{n + m}` is defined over `𝕊_ϖ` by the quantifier-free formula `α`;
(iii) `f ∈ fn(A, KRC)` (`funOnSubring hc S A`), with representative `R`;
(iv) `R'` is any representative of `Setting.Fun.prPerm _ σ f`.

Then:
1. `pr_E(f) ∈ fn(pr_E(A), KRC)` (with `pr_E(A) = prPermDomain σ A`, the projection onto `σ(0), …, σ(n - 1)`);
2. for `p_L` large, uniformly in `a ∈ L^n`,
   ```
   (pr_E f)_L(a) = ∫_{A_a(L)} f_L((a, y) ∘ σ⁻¹) dy,
   ```
   where the fibre of `A(L)` over `a` is
   ```
   A_a(L) = {y ∈ L^m | L ⊨ α((a, y) ∘ σ⁻¹)}.
   ``` -/
theorem corollary_3_4_2_prPerm_domain {n m : ℕ} (σ : Equiv.Perm (Fin (n + m)))
    (α : LRVpt.Formula (Fin (n + m) ⊕ Fin 0)) (hα : α.IsQF)
    (A : Set (Fin (n + m) → VF M)) (hA : A = {x | Holds ϖ α (vfAssign x)})
    (f : funOnSubring hc S A)
    (R : Bounded.Rep (M := M) (S.base : Set M) (n + m))
    (hR : (Quotient.mk _ R : (fourierSetting hc S).Fun (n + m)) = f.val)
    (R' : Bounded.Rep (M := M) (S.base : Set M) n)
    (hR' : (Quotient.mk _ R' : (fourierSetting hc S).Fun n) =
      Setting.Fun.prPerm (fourierSetting hc S) σ f.val) :
    Setting.Fun.prPerm (fourierSetting hc S) σ f.val ∈ funOnSubring hc S (prPermDomain σ A) ∧
      ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ a : Fin n → L.carrier,
        repLocal hc ϖ hU S hS R' L a =
          ∫ y in {y : Fin m → L.carrier | L.HoldsAt α ((Fin.append a y) ∘ σ.symm) Fin.elim0},
            repLocal hc ϖ hU S hS R L ((Fin.append a y) ∘ σ.symm) ∂(dxMeasure L.carrier m) := by
  refine ⟨prPerm_mem_funOnSubring hc S σ f.property, ?_⟩
  obtain ⟨N₁, hN₁⟩ := corollary_3_4_2_prPerm hc ϖ hU S hS σ R R' (by rw [hR', hR])
  obtain ⟨N₂, hN₂⟩ := repLocal_eq_zero_off_domain hc ϖ hU S hS α hα A hA R (hR.symm ▸ f.property)
  refine ⟨max N₁ N₂, fun L hL a => ?_⟩
  obtain ⟨hL₁, hL₂⟩ := max_lt_iff.mp hL
  have hfull := setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    (t := Set.univ) (f := fun y => repLocal hc ϖ hU S hS R L ((Fin.append a y) ∘ σ.symm))
    (μ := dxMeasure L.carrier m) MeasurableSet.univ.nullMeasurableSet
    (Set.subset_univ {y : Fin m → L.carrier | L.HoldsAt α ((Fin.append a y) ∘ σ.symm) Fin.elim0})
    (Filter.Eventually.of_forall fun y hy => hN₂ L hL₂ ((Fin.append a y) ∘ σ.symm) hy.2)
  rw [Measure.restrict_univ] at hfull
  rw [hN₁ L hL₁ a, ← hfull]

include hU hS in
/-- **Corollary 3.4 (2), germ form in `ℝ^{𝔓_{pr_E(A)}}/𝔉`.**
Assume:
(i) `σ`, `α`, `A`, `f ∈ fn(A, KRC)`, and a representative `R` of `f` are as in `corollary_3_4_2_prPerm_domain`;
(ii) `β` is a quantifier-free code of `prPermDomain σ A` (which exists by `exists_qf_prPermDomain`);
(iii) `Φ : fn(prPermDomain σ A, KRC) → ℝ^{𝔓_{pr_E(A)}}/𝔉` is the specialization homomorphism of
      `corollary_3_4_1`.

Then `Φ(pr_E(f))` is the germ of
```
(L, a) ↦ ∫_{A_a(L)} f_L((a, y) ∘ σ⁻¹) dy
```
on `𝔓_{pr_E(A)}`. -/
theorem corollary_3_4_2_prPerm_domain_germ {n m : ℕ} (σ : Equiv.Perm (Fin (n + m)))
    (α : LRVpt.Formula (Fin (n + m) ⊕ Fin 0)) (hα : α.IsQF)
    (A : Set (Fin (n + m) → VF M)) (hA : A = {x | Holds ϖ α (vfAssign x)})
    (β : LRVpt.Formula (Fin n ⊕ Fin 0))
    (Φ : funOnSubring hc S (prPermDomain σ A) →ₙ+* Filter.Germ (largePA β) ℝ)
    (hΦ : ∀ (g : funOnSubring hc S (prPermDomain σ A)) (R' : Bounded.Rep (M := M) (S.base : Set M) n),
      R'.Inside (prPermDomain σ A) → Quotient.mk _ R' = (g : (fourierSetting hc S).Fun n) →
        Φ g = ↑(fun x : PtsA β => repLocal hc ϖ hU S hS R' x.1.1 x.1.2))
    (f : funOnSubring hc S A)
    (R : Bounded.Rep (M := M) (S.base : Set M) (n + m))
    (hR : (Quotient.mk _ R : (fourierSetting hc S).Fun (n + m)) = f.val) :
    Φ ⟨Setting.Fun.prPerm (fourierSetting hc S) σ f.val, prPerm_mem_funOnSubring hc S σ f.property⟩ =
      ↑(fun x : PtsA β =>
        ∫ y in {y : Fin m → x.1.1.carrier |
            x.1.1.HoldsAt α ((Fin.append x.1.2 y) ∘ σ.symm) Fin.elim0},
          repLocal hc ϖ hU S hS R x.1.1 ((Fin.append x.1.2 y) ∘ σ.symm)
            ∂(dxMeasure x.1.1.carrier m)) := by
  let g : funOnSubring hc S (prPermDomain σ A) :=
    ⟨Setting.Fun.prPerm (fourierSetting hc S) σ f.val, prPerm_mem_funOnSubring hc S σ f.property⟩
  obtain ⟨R', hR'in, hR'eq⟩ := g.property
  rw [hΦ g R' hR'in hR'eq]
  obtain ⟨_, N, hN⟩ := corollary_3_4_2_prPerm_domain hc ϖ hU S hS σ α hα A hA f R hR R' hR'eq
  apply Filter.Germ.coe_eq.mpr
  apply Filter.mem_comap.mpr
  exact ⟨{L | N < L.p}, (eventually_largeP_iff _).mpr ⟨N, fun _ h => h⟩,
    fun x hx => hN x.1.1 hx x.1.2⟩

include hU hS in
private theorem corollary_3_4_2_prPerm_castDim_domain {N n m : ℕ} (h : N = n + m)
    (σ : Equiv.Perm (Fin (n + m)))
    (α : LRVpt.Formula (Fin N ⊕ Fin 0)) (hα : α.IsQF)
    (A : Set (Fin N → VF M)) (hA : A = {x | Holds ϖ α (vfAssign x)})
    (f : funOnSubring hc S A)
    (R : Bounded.Rep (M := M) (S.base : Set M) N)
    (hR : (Quotient.mk _ R : (fourierSetting hc S).Fun N) = f.val)
    (R' : Bounded.Rep (M := M) (S.base : Set M) n)
    (hR' : (Quotient.mk _ R' : (fourierSetting hc S).Fun n) =
      Setting.Fun.prPerm (fourierSetting hc S) σ (Setting.Fun.castDim (fourierSetting hc S) h f.val)) :
    ∃ N₀ : ℕ, ∀ L : PointedLocalField, N₀ < L.p → ∀ a : Fin n → L.carrier,
      repLocal hc ϖ hU S hS R' L a =
        ∫ y in {y : Fin m → L.carrier |
            L.HoldsAt α (((Fin.append a y) ∘ σ.symm) ∘ finCongr h) Fin.elim0},
          repLocal hc ϖ hU S hS R L (((Fin.append a y) ∘ σ.symm) ∘ finCongr h)
            ∂(dxMeasure L.carrier m) := by
  subst h
  exact (corollary_3_4_2_prPerm_domain hc ϖ hU S hS σ α hα A hA f R hR R' hR').2

include hU hS in
/-- **Corollary 3.4 (2), `pr_E(f)` on a definable domain `A`, for any `E ⊆ [N]`.**
Assume:
(i) `E : Finset (Fin N)` is a subset of coordinates;
(ii) `A ⊆ VF^N` is defined over `𝕊_ϖ` by the quantifier-free formula `α`;
(iii) `f ∈ fn(A, KRC)` (`funOnSubring hc S A`), with representative `R`;
(iv) `R'` is any representative of `Setting.Fun.prE _ E f`.

Then:
1. `pr_E(f) ∈ fn(pr_E(A), KRC)` (with `pr_E(A) = prEDomain E A`, the projection of `A` onto `E`);
2. for `p_L` large, uniformly in `a ∈ L^{|E|}`,
   ```
   (pr_E f)_L(a) = ∫_{A_a(L)} f_L(prECombine E a y) dy,
   ```
   where the fibre of `A(L)` over `a` is
   ```
   A_a(L) = {y ∈ L^{N - |E|} | L ⊨ α(prECombine E a y)}.
   ``` -/
theorem corollary_3_4_2_prE_domain {N : ℕ} (E : Finset (Fin N))
    (α : LRVpt.Formula (Fin N ⊕ Fin 0)) (hα : α.IsQF)
    (A : Set (Fin N → VF M)) (hA : A = {x | Holds ϖ α (vfAssign x)})
    (f : funOnSubring hc S A)
    (R : Bounded.Rep (M := M) (S.base : Set M) N)
    (hR : (Quotient.mk _ R : (fourierSetting hc S).Fun N) = f.val)
    (R' : Bounded.Rep (M := M) (S.base : Set M) E.card)
    (hR' : (Quotient.mk _ R' : (fourierSetting hc S).Fun E.card) =
      Setting.Fun.prE (fourierSetting hc S) E f.val) :
    Setting.Fun.prE (fourierSetting hc S) E f.val ∈ funOnSubring hc S (prEDomain E A) ∧
      ∃ N₀ : ℕ, ∀ L : PointedLocalField, N₀ < L.p → ∀ a : Fin E.card → L.carrier,
        repLocal hc ϖ hU S hS R' L a =
          ∫ y in {y : Fin (N - E.card) → L.carrier | L.HoldsAt α (prECombine E a y) Fin.elim0},
            repLocal hc ϖ hU S hS R L (prECombine E a y) ∂(dxMeasure L.carrier (N - E.card)) :=
  ⟨prE_mem_funOnSubring hc S E f.property,
    corollary_3_4_2_prPerm_castDim_domain hc ϖ hU S hS (Setting.dimSplit E) (prEPerm E)
      α hα A hA f R hR R' hR'⟩

include hU hS in
/-- **Corollary 3.4 (2), germ form in `ℝ^{𝔓_{pr_E(A)}}/𝔉` for `E ⊆ [N]`.**
Assume:
(i) `E : Finset (Fin N)`, `α`, `A`, `f ∈ fn(A, KRC)`, and a representative `R` of `f` are as in
    `corollary_3_4_2_prE_domain`;
(ii) `β` is a quantifier-free code of `prEDomain E A` (which exists by `exists_qf_prEDomain`);
(iii) `Φ : fn(prEDomain E A, KRC) → ℝ^{𝔓_{pr_E(A)}}/𝔉` is the specialization homomorphism of
      `corollary_3_4_1`.

Then `Φ(pr_E(f))` is the germ of
```
(L, a) ↦ ∫_{A_a(L)} f_L(prECombine E a y) dy
```
on `𝔓_{pr_E(A)}`. -/
theorem corollary_3_4_2_prE_domain_germ {N : ℕ} (E : Finset (Fin N))
    (α : LRVpt.Formula (Fin N ⊕ Fin 0)) (hα : α.IsQF)
    (A : Set (Fin N → VF M)) (hA : A = {x | Holds ϖ α (vfAssign x)})
    (β : LRVpt.Formula (Fin E.card ⊕ Fin 0))
    (Φ : funOnSubring hc S (prEDomain E A) →ₙ+* Filter.Germ (largePA β) ℝ)
    (hΦ : ∀ (g : funOnSubring hc S (prEDomain E A)) (R' : Bounded.Rep (M := M) (S.base : Set M) E.card),
      R'.Inside (prEDomain E A) → Quotient.mk _ R' = (g : (fourierSetting hc S).Fun E.card) →
        Φ g = ↑(fun x : PtsA β => repLocal hc ϖ hU S hS R' x.1.1 x.1.2))
    (f : funOnSubring hc S A)
    (R : Bounded.Rep (M := M) (S.base : Set M) N)
    (hR : (Quotient.mk _ R : (fourierSetting hc S).Fun N) = f.val) :
    Φ ⟨Setting.Fun.prE (fourierSetting hc S) E f.val, prE_mem_funOnSubring hc S E f.property⟩ =
      ↑(fun x : PtsA β =>
        ∫ y in {y : Fin (N - E.card) → x.1.1.carrier |
            x.1.1.HoldsAt α (prECombine E x.1.2 y) Fin.elim0},
          repLocal hc ϖ hU S hS R x.1.1 (prECombine E x.1.2 y)
            ∂(dxMeasure x.1.1.carrier (N - E.card))) := by
  let g : funOnSubring hc S (prEDomain E A) :=
    ⟨Setting.Fun.prE (fourierSetting hc S) E f.val, prE_mem_funOnSubring hc S E f.property⟩
  obtain ⟨R', hR'in, hR'eq⟩ := g.property
  rw [hΦ g R' hR'in hR'eq]
  obtain ⟨_, N₀, hN₀⟩ := corollary_3_4_2_prE_domain hc ϖ hU S hS E α hα A hA f R hR R' hR'eq
  apply Filter.Germ.coe_eq.mpr
  apply Filter.mem_comap.mpr
  exact ⟨{L | N₀ < L.p}, (eventually_largeP_iff _).mpr ⟨N₀, fun _ h => h⟩,
    fun x hx => hN₀ x.1.1 hx x.1.2⟩

/-! ### Corollary 3.4 (2) for definable families over `𝕊_ϖ⟨c⟩`, uniformly in `c ∈ C(L)` -/

include hU hS in
/-- **Corollary 3.4 (2) for families, `pr_E(f_c)` on a definable family of domains `A_c`, for the last `m`
coordinates.**
Assume:
(i) `C = {c | γ(c)} ⊆ VF^p` and `A_c = {x | α(c, x)} ⊆ VF^{n + m}` are defined by quantifier-free formulas `γ`, `α`;
(ii) for each `c ∈ C`, `f_c ∈ fn(A_c, KRC)` over `𝕊_ϖ⟨c⟩`;
(iii) `H` represents `f_c` and `G` represents `Setting.Fun.pint _ (f_c)` over `𝕊_ϖ⟨c⟩` for `c ∈ C` (for instance,
      `G = H.pint`).

Then:
1. for each `c ∈ C`, `pr_E(f_c) ∈ fn(pintDomain A_c, KRC)` over `𝕊_ϖ⟨c⟩`;
2. for `p_L` large, uniformly in `c ∈ C(L)` and `a ∈ L^n`,
   ```
   G.loc L c a = ∫_{(A_c)_a(L)} H.loc L c (a, y) dy,
   ```
   where the fibre of `A_c(L)` over `a` is
   ```
   (A_c)_a(L) = {y ∈ L^m | L ⊨ α(c, a, y)}.
   ``` -/
theorem corollary_3_4_2_family_pint_domain {p n m : ℕ}
    (γ : LRVpt.Formula (Fin p ⊕ Fin 0)) (hγ : γ.IsQF)
    (α : LRVpt.Formula (Fin (p + (n + m)) ⊕ Fin 0)) (hα : α.IsQF)
    (f : (c : Fin p → VF M) → (settingAt hc S c).Fun (n + m))
    (hf : ∀ c, Holds ϖ γ (vfAssign c) → Setting.Fun.InsideOn (settingAt hc S c)
      {x : Fin (n + m) → VF M | Holds ϖ α (vfAssign (Fin.append c x))} (f c))
    (H : KRCFamily p (n + m)) (G : KRCFamily p n)
    (hH : ∀ c, Holds ϖ γ (vfAssign c) → H.RepresentsAt hc ϖ c (settingAt hc S c) (f c))
    (hG : ∀ c, Holds ϖ γ (vfAssign c) →
      G.RepresentsAt hc ϖ c (settingAt hc S c) (Setting.Fun.pint (settingAt hc S c) (f c))) :
    (∀ c, Holds ϖ γ (vfAssign c) → Setting.Fun.InsideOn (settingAt hc S c)
      (pintDomain {x : Fin (n + m) → VF M | Holds ϖ α (vfAssign (Fin.append c x))})
      (Setting.Fun.pint (settingAt hc S c) (f c))) ∧
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ c : Fin p → L.carrier, L.HoldsAt γ c Fin.elim0 →
      ∀ a : Fin n → L.carrier,
        G.loc L c a =
          ∫ y in {y : Fin m → L.carrier | L.HoldsAt α (Fin.append c (Fin.append a y)) Fin.elim0},
            H.loc L c (Fin.append a y) ∂(dxMeasure L.carrier m) := by
  refine ⟨fun c hcγ => (hf c hcγ).pint, ?_⟩
  have hHpint : ∀ c, Holds ϖ γ (vfAssign c) →
      H.pint.RepresentsAt hc ϖ c (settingAt hc S c) (Setting.Fun.pint (settingAt hc S c) (f c)) :=
    fun c hcγ => KRCFamily.RepresentsAt.pint hc ϖ (hH c hcγ)
  obtain ⟨N₁, hN₁⟩ := corollary_3_4_1_family_indep hc ϖ hU S hS γ hγ
    (fun c => Setting.Fun.pint (settingAt hc S c) (f c)) G H.pint hG hHpint
  obtain ⟨N₂, hN₂⟩ := corollary_3_4_2_family hc ϖ hU S hS γ hγ H (fun c hcγ => ⟨_, hH c hcγ⟩)
  obtain ⟨N₃, hN₃⟩ := KRCFamily.loc_eq_zero_off_domain hc ϖ hU S hS γ hγ α hα f hf H hH
  refine ⟨max N₁ (max N₂ N₃), fun L hL c hcL a => ?_⟩
  obtain ⟨hL₁, hL'⟩ := max_lt_iff.mp hL
  obtain ⟨hL₂, hL₃⟩ := max_lt_iff.mp hL'
  have hfull := setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    (t := Set.univ) (f := fun y => H.loc L c (Fin.append a y))
    (μ := dxMeasure L.carrier m) MeasurableSet.univ.nullMeasurableSet
    (Set.subset_univ
      {y : Fin m → L.carrier | L.HoldsAt α (Fin.append c (Fin.append a y)) Fin.elim0})
    (Filter.Eventually.of_forall fun y hy => hN₃ L hL₃ c hcL (Fin.append a y) hy.2)
  rw [Measure.restrict_univ] at hfull
  rw [hN₁ L hL₁ c hcL a, hN₂ L hL₂ c hcL a, ← hfull]

include hU hS in
/-- **Corollary 3.4 (2) for families, `pr_E(f_c)` on `A_c` for the last `m` coordinates, using `H.pint`.**
Special case of `corollary_3_4_2_family_pint_domain` taking `G = H.pint`, requiring no separate family of
representatives for the partial integral. -/
theorem corollary_3_4_2_family_pint_domain_self {p n m : ℕ}
    (γ : LRVpt.Formula (Fin p ⊕ Fin 0)) (hγ : γ.IsQF)
    (α : LRVpt.Formula (Fin (p + (n + m)) ⊕ Fin 0)) (hα : α.IsQF)
    (f : (c : Fin p → VF M) → (settingAt hc S c).Fun (n + m))
    (hf : ∀ c, Holds ϖ γ (vfAssign c) → Setting.Fun.InsideOn (settingAt hc S c)
      {x : Fin (n + m) → VF M | Holds ϖ α (vfAssign (Fin.append c x))} (f c))
    (H : KRCFamily p (n + m))
    (hH : ∀ c, Holds ϖ γ (vfAssign c) → H.RepresentsAt hc ϖ c (settingAt hc S c) (f c)) :
    (∀ c, Holds ϖ γ (vfAssign c) → Setting.Fun.InsideOn (settingAt hc S c)
      (pintDomain {x : Fin (n + m) → VF M | Holds ϖ α (vfAssign (Fin.append c x))})
      (Setting.Fun.pint (settingAt hc S c) (f c))) ∧
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ c : Fin p → L.carrier, L.HoldsAt γ c Fin.elim0 →
      ∀ a : Fin n → L.carrier,
        H.pint.loc L c a =
          ∫ y in {y : Fin m → L.carrier | L.HoldsAt α (Fin.append c (Fin.append a y)) Fin.elim0},
            H.loc L c (Fin.append a y) ∂(dxMeasure L.carrier m) :=
  corollary_3_4_2_family_pint_domain hc ϖ hU S hS γ hγ α hα f hf H H.pint hH
    (fun c hcγ => KRCFamily.RepresentsAt.pint hc ϖ (hH c hcγ))

include hU hS in
/-- **Corollary 3.4 (2) for families, `pr_E(f_c)` on a definable family of domains `A_c`, via a permutation.**
Assume:
(i) `C = {c | γ(c)} ⊆ VF^p` and `A_c = {x | α(c, x)} ⊆ VF^{n + m}` are defined by quantifier-free formulas `γ`, `α`;
(ii) `σ` is a permutation of `Fin (n + m)`, selecting `E = σ({0, …, n - 1})`;
(iii) for each `c ∈ C`, `f_c ∈ fn(A_c, KRC)` over `𝕊_ϖ⟨c⟩`;
(iv) `H` represents `f_c` and `G` represents `Setting.Fun.prPerm _ σ (f_c)` over `𝕊_ϖ⟨c⟩` for `c ∈ C`.

Then:
1. for each `c ∈ C`, `pr_E(f_c) ∈ fn(prPermDomain σ A_c, KRC)` over `𝕊_ϖ⟨c⟩`;
2. for `p_L` large, uniformly in `c ∈ C(L)` and `a ∈ L^n`,
   ```
   G.loc L c a = ∫_{(A_c)_a(L)} H.loc L c ((a, y) ∘ σ⁻¹) dy,
   ```
   where the fibre of `A_c(L)` over `a` is
   ```
   (A_c)_a(L) = {y ∈ L^m | L ⊨ α(c, (a, y) ∘ σ⁻¹)}.
   ``` -/
theorem corollary_3_4_2_family_prPerm_domain {p n m : ℕ}
    (γ : LRVpt.Formula (Fin p ⊕ Fin 0)) (hγ : γ.IsQF)
    (α : LRVpt.Formula (Fin (p + (n + m)) ⊕ Fin 0)) (hα : α.IsQF)
    (σ : Equiv.Perm (Fin (n + m)))
    (f : (c : Fin p → VF M) → (settingAt hc S c).Fun (n + m))
    (hf : ∀ c, Holds ϖ γ (vfAssign c) → Setting.Fun.InsideOn (settingAt hc S c)
      {x : Fin (n + m) → VF M | Holds ϖ α (vfAssign (Fin.append c x))} (f c))
    (H : KRCFamily p (n + m)) (G : KRCFamily p n)
    (hH : ∀ c, Holds ϖ γ (vfAssign c) → H.RepresentsAt hc ϖ c (settingAt hc S c) (f c))
    (hG : ∀ c, Holds ϖ γ (vfAssign c) →
      G.RepresentsAt hc ϖ c (settingAt hc S c) (Setting.Fun.prPerm (settingAt hc S c) σ (f c))) :
    (∀ c, Holds ϖ γ (vfAssign c) → Setting.Fun.InsideOn (settingAt hc S c)
      (prPermDomain σ {x : Fin (n + m) → VF M | Holds ϖ α (vfAssign (Fin.append c x))})
      (Setting.Fun.prPerm (settingAt hc S c) σ (f c))) ∧
    ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ c : Fin p → L.carrier, L.HoldsAt γ c Fin.elim0 →
      ∀ a : Fin n → L.carrier,
        G.loc L c a =
          ∫ y in {y : Fin m → L.carrier |
              L.HoldsAt α (Fin.append c ((Fin.append a y) ∘ σ.symm)) Fin.elim0},
            H.loc L c ((Fin.append a y) ∘ σ.symm) ∂(dxMeasure L.carrier m) := by
  refine ⟨fun c hcγ => insideOn_prPerm σ (hf c hcγ), ?_⟩
  obtain ⟨N₁, hN₁⟩ := corollary_3_4_2_family_prPerm hc ϖ hU S hS γ hγ σ f H G hH hG
  obtain ⟨N₂, hN₂⟩ := KRCFamily.loc_eq_zero_off_domain hc ϖ hU S hS γ hγ α hα f hf H hH
  refine ⟨max N₁ N₂, fun L hL c hcL a => ?_⟩
  obtain ⟨hL₁, hL₂⟩ := max_lt_iff.mp hL
  have hfull := setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    (t := Set.univ) (f := fun y => H.loc L c ((Fin.append a y) ∘ σ.symm))
    (μ := dxMeasure L.carrier m) MeasurableSet.univ.nullMeasurableSet
    (Set.subset_univ
      {y : Fin m → L.carrier | L.HoldsAt α (Fin.append c ((Fin.append a y) ∘ σ.symm)) Fin.elim0})
    (Filter.Eventually.of_forall fun y hy => hN₂ L hL₂ c hcL ((Fin.append a y) ∘ σ.symm) hy.2)
  rw [Measure.restrict_univ] at hfull
  rw [hN₁ L hL₁ c hcL a, ← hfull]

include hU hS in
/-- **Corollary 3.4 (2) for families, `pr_E(f_c)` on `A_c` (via `prPerm`, closed form).**
Assume:
(i) `C = {c | γ(c)} ⊆ VF^p` and `A_c = {x | α(c, x)} ⊆ VF^{n + m}` are defined by quantifier-free formulas `γ`, `α`;
(ii) `σ` is a permutation of `Fin (n + m)`, selecting `E = σ({0, …, n - 1})`;
(iii) for each `c ∈ C`, `f_c ∈ fn(A_c, KRC)` over `𝕊_ϖ⟨c⟩`, represented by the definable family `H`.

Then there is a definable family `G` representing `pr_E(f_c)` over `𝕊_ϖ⟨c⟩` for `c ∈ C` such that
`pr_E(f_c) ∈ fn(prPermDomain σ A_c, KRC)` and, for `p_L` large, uniformly in `c ∈ C(L)` and `a ∈ L^n`,
```
G.loc L c a = ∫_{(A_c)_a(L)} H.loc L c ((a, y) ∘ σ⁻¹) dy.
``` -/
theorem corollary_3_4_2_family_prPerm_domain_closed {p n m : ℕ}
    (γ : LRVpt.Formula (Fin p ⊕ Fin 0)) (hγ : γ.IsQF)
    (α : LRVpt.Formula (Fin (p + (n + m)) ⊕ Fin 0)) (hα : α.IsQF)
    (σ : Equiv.Perm (Fin (n + m)))
    (f : (c : Fin p → VF M) → (settingAt hc S c).Fun (n + m))
    (hf : ∀ c, Holds ϖ γ (vfAssign c) → Setting.Fun.InsideOn (settingAt hc S c)
      {x : Fin (n + m) → VF M | Holds ϖ α (vfAssign (Fin.append c x))} (f c))
    (H : KRCFamily p (n + m))
    (hH : ∀ c, Holds ϖ γ (vfAssign c) → H.RepresentsAt hc ϖ c (settingAt hc S c) (f c)) :
    ∃ G : KRCFamily p n,
      (∀ c, Holds ϖ γ (vfAssign c) →
        G.RepresentsAt hc ϖ c (settingAt hc S c) (Setting.Fun.prPerm (settingAt hc S c) σ (f c))) ∧
      (∀ c, Holds ϖ γ (vfAssign c) → Setting.Fun.InsideOn (settingAt hc S c)
        (prPermDomain σ {x : Fin (n + m) → VF M | Holds ϖ α (vfAssign (Fin.append c x))})
        (Setting.Fun.prPerm (settingAt hc S c) σ (f c))) ∧
      ∃ N : ℕ, ∀ L : PointedLocalField, N < L.p → ∀ c : Fin p → L.carrier, L.HoldsAt γ c Fin.elim0 →
        ∀ a : Fin n → L.carrier,
          G.loc L c a =
            ∫ y in {y : Fin m → L.carrier |
                L.HoldsAt α (Fin.append c ((Fin.append a y) ∘ σ.symm)) Fin.elim0},
              H.loc L c ((Fin.append a y) ∘ σ.symm) ∂(dxMeasure L.carrier m) := by
  obtain ⟨G, hG⟩ := KRCFamily.exists_prPerm hc ϖ hU S hS γ σ f H hH
  obtain ⟨hin, hspec⟩ :=
    corollary_3_4_2_family_prPerm_domain hc ϖ hU S hS γ hγ α hα σ f hf H G hH hG
  exact ⟨G, hG, hin, hspec⟩

include hU hS in
private theorem exists_prPerm_castDim {p N n m : ℕ} (h : N = n + m)
    (γ : LRVpt.Formula (Fin p ⊕ Fin 0)) (σ : Equiv.Perm (Fin (n + m)))
    (f : (c : Fin p → VF M) → (settingAt hc S c).Fun N) (H : KRCFamily p N)
    (hH : ∀ c, Holds ϖ γ (vfAssign c) → H.RepresentsAt hc ϖ c (settingAt hc S c) (f c)) :
    ∃ G : KRCFamily p n, ∀ c, Holds ϖ γ (vfAssign c) →
      G.RepresentsAt hc ϖ c (settingAt hc S c)
        (Setting.Fun.prPerm (settingAt hc S c) σ (Setting.Fun.castDim (settingAt hc S c) h (f c))) := by
  subst h
  exact KRCFamily.exists_prPerm hc ϖ hU S hS γ σ f H hH

include hU hS in
/-- **`pr_E` of a definable family is a definable family**, for any coordinate subset `E : Finset (Fin N)`. -/
theorem KRCFamily.exists_prE {p N : ℕ} (E : Finset (Fin N))
    (γ : LRVpt.Formula (Fin p ⊕ Fin 0))
    (f : (c : Fin p → VF M) → (settingAt hc S c).Fun N) (H : KRCFamily p N)
    (hH : ∀ c, Holds ϖ γ (vfAssign c) → H.RepresentsAt hc ϖ c (settingAt hc S c) (f c)) :
    ∃ G : KRCFamily p E.card, ∀ c, Holds ϖ γ (vfAssign c) →
      G.RepresentsAt hc ϖ c (settingAt hc S c) (Setting.Fun.prE (settingAt hc S c) E (f c)) :=
  exists_prPerm_castDim hc ϖ hU S hS (Setting.dimSplit E) γ (prEPerm E) f H hH

include hU hS in
private theorem corollary_3_4_2_family_prPerm_castDim_domain {p N n m : ℕ} (h : N = n + m)
    (γ : LRVpt.Formula (Fin p ⊕ Fin 0)) (hγ : γ.IsQF)
    (α : LRVpt.Formula (Fin (p + N) ⊕ Fin 0)) (hα : α.IsQF)
    (σ : Equiv.Perm (Fin (n + m)))
    (f : (c : Fin p → VF M) → (settingAt hc S c).Fun N)
    (hf : ∀ c, Holds ϖ γ (vfAssign c) → Setting.Fun.InsideOn (settingAt hc S c)
      {x : Fin N → VF M | Holds ϖ α (vfAssign (Fin.append c x))} (f c))
    (H : KRCFamily p N) (G : KRCFamily p n)
    (hH : ∀ c, Holds ϖ γ (vfAssign c) → H.RepresentsAt hc ϖ c (settingAt hc S c) (f c))
    (hG : ∀ c, Holds ϖ γ (vfAssign c) →
      G.RepresentsAt hc ϖ c (settingAt hc S c)
        (Setting.Fun.prPerm (settingAt hc S c) σ (Setting.Fun.castDim (settingAt hc S c) h (f c)))) :
    ∃ N₀ : ℕ, ∀ L : PointedLocalField, N₀ < L.p → ∀ c : Fin p → L.carrier, L.HoldsAt γ c Fin.elim0 →
      ∀ a : Fin n → L.carrier,
        G.loc L c a =
          ∫ y in {y : Fin m → L.carrier |
              L.HoldsAt α (Fin.append c (((Fin.append a y) ∘ σ.symm) ∘ finCongr h)) Fin.elim0},
            H.loc L c (((Fin.append a y) ∘ σ.symm) ∘ finCongr h) ∂(dxMeasure L.carrier m) := by
  subst h
  exact (corollary_3_4_2_family_prPerm_domain hc ϖ hU S hS γ hγ α hα σ f hf H G hH hG).2

include hU hS in
/-- **Corollary 3.4 (2) for families, `pr_E(f_c)` on `A_c`, for any `E ⊆ [N]`.**
Assume:
(i) `E : Finset (Fin N)` is a subset of coordinates;
(ii) `C = {c | γ(c)} ⊆ VF^p` and `A_c = {x | α(c, x)} ⊆ VF^N` are defined by quantifier-free formulas `γ`, `α`;
(iii) for each `c ∈ C`, `f_c ∈ fn(A_c, KRC)` over `𝕊_ϖ⟨c⟩`;
(iv) `H` represents `f_c` and `G` represents `Setting.Fun.prE _ E (f_c)` over `𝕊_ϖ⟨c⟩` for `c ∈ C`.

Then:
1. for each `c ∈ C`, `pr_E(f_c) ∈ fn(prEDomain E A_c, KRC)` over `𝕊_ϖ⟨c⟩`;
2. for `p_L` large, uniformly in `c ∈ C(L)` and `a ∈ L^{|E|}`,
   ```
   G.loc L c a = ∫_{(A_c)_a(L)} H.loc L c (prECombine E a y) dy,
   ```
   where the fibre of `A_c(L)` over `a` is
   ```
   (A_c)_a(L) = {y ∈ L^{N - |E|} | L ⊨ α(c, prECombine E a y)}.
   ``` -/
theorem corollary_3_4_2_family_prE_domain {p N : ℕ} (E : Finset (Fin N))
    (γ : LRVpt.Formula (Fin p ⊕ Fin 0)) (hγ : γ.IsQF)
    (α : LRVpt.Formula (Fin (p + N) ⊕ Fin 0)) (hα : α.IsQF)
    (f : (c : Fin p → VF M) → (settingAt hc S c).Fun N)
    (hf : ∀ c, Holds ϖ γ (vfAssign c) → Setting.Fun.InsideOn (settingAt hc S c)
      {x : Fin N → VF M | Holds ϖ α (vfAssign (Fin.append c x))} (f c))
    (H : KRCFamily p N) (G : KRCFamily p E.card)
    (hH : ∀ c, Holds ϖ γ (vfAssign c) → H.RepresentsAt hc ϖ c (settingAt hc S c) (f c))
    (hG : ∀ c, Holds ϖ γ (vfAssign c) →
      G.RepresentsAt hc ϖ c (settingAt hc S c) (Setting.Fun.prE (settingAt hc S c) E (f c))) :
    (∀ c, Holds ϖ γ (vfAssign c) → Setting.Fun.InsideOn (settingAt hc S c)
      (prEDomain E {x : Fin N → VF M | Holds ϖ α (vfAssign (Fin.append c x))})
      (Setting.Fun.prE (settingAt hc S c) E (f c))) ∧
    ∃ N₀ : ℕ, ∀ L : PointedLocalField, N₀ < L.p → ∀ c : Fin p → L.carrier, L.HoldsAt γ c Fin.elim0 →
      ∀ a : Fin E.card → L.carrier,
        G.loc L c a =
          ∫ y in {y : Fin (N - E.card) → L.carrier |
              L.HoldsAt α (Fin.append c (prECombine E a y)) Fin.elim0},
            H.loc L c (prECombine E a y) ∂(dxMeasure L.carrier (N - E.card)) :=
  ⟨fun c hcγ => insideOn_prE E (hf c hcγ),
    corollary_3_4_2_family_prPerm_castDim_domain hc ϖ hU S hS (Setting.dimSplit E)
      γ hγ α hα (prEPerm E) f hf H G hH hG⟩

include hU hS in
/-- **Corollary 3.4 (2) for families, `pr_E(f_c)` on `A_c`, for any `E ⊆ [N]` (closed form).**
Assume:
(i) `E : Finset (Fin N)` is a subset of coordinates;
(ii) `C = {c | γ(c)} ⊆ VF^p` and `A_c = {x | α(c, x)} ⊆ VF^N` are defined by quantifier-free formulas `γ`, `α`;
(iii) for each `c ∈ C`, `f_c ∈ fn(A_c, KRC)` over `𝕊_ϖ⟨c⟩`, represented by the definable family `H`.

Then there is a definable family `G` representing `pr_E(f_c)` over `𝕊_ϖ⟨c⟩` for `c ∈ C` such that
`pr_E(f_c) ∈ fn(prEDomain E A_c, KRC)` and, for `p_L` large, uniformly in `c ∈ C(L)` and `a ∈ L^{|E|}`,
```
G.loc L c a = ∫_{(A_c)_a(L)} H.loc L c (prECombine E a y) dy.
``` -/
theorem corollary_3_4_2_family_prE_domain_closed {p N : ℕ} (E : Finset (Fin N))
    (γ : LRVpt.Formula (Fin p ⊕ Fin 0)) (hγ : γ.IsQF)
    (α : LRVpt.Formula (Fin (p + N) ⊕ Fin 0)) (hα : α.IsQF)
    (f : (c : Fin p → VF M) → (settingAt hc S c).Fun N)
    (hf : ∀ c, Holds ϖ γ (vfAssign c) → Setting.Fun.InsideOn (settingAt hc S c)
      {x : Fin N → VF M | Holds ϖ α (vfAssign (Fin.append c x))} (f c))
    (H : KRCFamily p N)
    (hH : ∀ c, Holds ϖ γ (vfAssign c) → H.RepresentsAt hc ϖ c (settingAt hc S c) (f c)) :
    ∃ G : KRCFamily p E.card,
      (∀ c, Holds ϖ γ (vfAssign c) →
        G.RepresentsAt hc ϖ c (settingAt hc S c) (Setting.Fun.prE (settingAt hc S c) E (f c))) ∧
      (∀ c, Holds ϖ γ (vfAssign c) → Setting.Fun.InsideOn (settingAt hc S c)
        (prEDomain E {x : Fin N → VF M | Holds ϖ α (vfAssign (Fin.append c x))})
        (Setting.Fun.prE (settingAt hc S c) E (f c))) ∧
      ∃ N₀ : ℕ, ∀ L : PointedLocalField, N₀ < L.p → ∀ c : Fin p → L.carrier, L.HoldsAt γ c Fin.elim0 →
        ∀ a : Fin E.card → L.carrier,
          G.loc L c a =
            ∫ y in {y : Fin (N - E.card) → L.carrier |
                L.HoldsAt α (Fin.append c (prECombine E a y)) Fin.elim0},
              H.loc L c (prECombine E a y) ∂(dxMeasure L.carrier (N - E.card)) := by
  obtain ⟨G, hG⟩ := KRCFamily.exists_prE hc ϖ hU S hS E γ f H hH
  obtain ⟨hin, hspec⟩ :=
    corollary_3_4_2_family_prE_domain hc ϖ hU S hS E γ hγ α hα f hf H G hH hG
  exact ⟨G, hG, hin, hspec⟩

end Pointed

end SpecializingHK.PaperIII.Section3
