import SpecializingHK.PaperIII.Section5.Basic

/-!
# Paper III, Section 5: homomorphisms on finitely generated groups of leading terms

In the proof of Proposition 5.1 the group `RV(F₀)^×` of leading terms of `F₀ = ℚ(ϖ, b)` is an
extension of its value group by the multiplicative group of its residue field. On a finitely
generated subgroup `G` the extension splits, since the value group is torsion free: so a
homomorphism on the residue part and a homomorphism on the value part combine into a homomorphism on
`G`. The ultraproduct of these homomorphisms replaces the cross-section that the paper constructs by
saturation.
-/

set_option autoImplicit false

noncomputable section

namespace SpecializingHK.PaperIII.Section5

private lemma exists_section_of_fg_torsionFree {G V : Type*} [CommGroup G] [CommGroup V]
    (π : G →* V) (hG : Group.FG G) (htf : ∀ (x : V) (n : ℕ), n ≠ 0 → x ^ n = 1 → x = 1) :
    ∃ s : π.range →* G, ∀ y : π.range, π.rangeRestrict (s y) = y := by
  have : Group.FG G := hG
  have : Module.Finite ℤ (Additive π.range) :=
    Module.Finite.iff_addGroup_fg.mpr (GroupFG.iff_add_fg.mp inferInstance)
  have : HasUniqueDiv (Additive π.range) := ⟨fun n hn a b hab => by
    apply Additive.toMul.injective
    apply Subtype.ext
    have hpow : ((a.toMul : π.range) : V) ^ n = ((b.toMul : π.range) : V) ^ n := by
      have := congrArg (fun z : Additive π.range => ((z.toMul : π.range) : V)) hab
      simpa [toMul_nsmul] using this
    have h1 : (((a.toMul : π.range) : V) * ((b.toMul : π.range) : V)⁻¹) ^ n = 1 := by
      rw [mul_pow, inv_pow, hpow, mul_inv_cancel]
    exact mul_inv_eq_one.mp (htf _ n hn h1)⟩
  obtain ⟨n, b⟩ : Σ n : ℕ, Module.Basis (Fin n) ℤ (Additive π.range) :=
    Module.basisOfFiniteTypeTorsionFree'
  let lift : Fin n → Additive G := fun i =>
    Additive.ofMul (π.rangeRestrict_surjective (b i).toMul).choose
  let sₗ : Additive π.range →ₗ[ℤ] Additive G := b.constr ℤ lift
  have hcomp : (MonoidHom.toAdditive π.rangeRestrict).toIntLinearMap.comp sₗ = LinearMap.id := by
    apply b.ext
    intro i
    simp only [LinearMap.comp_apply, LinearMap.id_apply, sₗ, Module.Basis.constr_basis,
      AddMonoidHom.coe_toIntLinearMap, MonoidHom.toAdditive_apply_apply, lift,
      toMul_ofMul, (π.rangeRestrict_surjective (b i).toMul).choose_spec, ofMul_toMul]
  refine ⟨MonoidHom.toAdditive.symm sₗ.toAddMonoidHom, fun y => ?_⟩
  apply Additive.ofMul.injective
  have h := LinearMap.congr_fun hcomp (Additive.ofMul y)
  simpa [MonoidHom.toAdditive_apply_apply, MonoidHom.toAdditive_symm_apply_apply] using h

/-- Let `π : G → V` be a homomorphism from a finitely generated abelian group to a torsion-free
abelian group. Homomorphisms `α` on the kernel and `β` on the image combine into a homomorphism
`g : G → A` that agrees with `α` on the kernel and satisfies `g x ∈ α(ker π) · β(π x)`. -/
theorem exists_monoidHom_of_ker_range {G V A : Type*} [CommGroup G] [CommGroup V] [CommGroup A]
    (π : G →* V) (hG : Group.FG G) (htf : ∀ (x : V) (n : ℕ), n ≠ 0 → x ^ n = 1 → x = 1)
    (α : π.ker →* A) (β : π.range →* A) :
    ∃ g : G →* A, (∀ h : π.ker, g h = α h) ∧
      ∀ x : G, ∃ h : π.ker, g x = α h * β (π.rangeRestrict x) := by
  obtain ⟨s, hs⟩ := exists_section_of_fg_torsionFree π hG htf
  have hp_mem : ∀ x : G, x * (s (π.rangeRestrict x))⁻¹ ∈ π.ker := fun x => by
    rw [MonoidHom.mem_ker, map_mul, map_inv]
    have hπs : π (s (π.rangeRestrict x)) = π x := by
      have := congrArg Subtype.val (hs (π.rangeRestrict x))
      simpa using this
    rw [hπs, mul_inv_cancel]
  let p : G →* π.ker :=
    { toFun := fun x => ⟨x * (s (π.rangeRestrict x))⁻¹, hp_mem x⟩
      map_one' := by
        apply Subtype.ext
        simp
      map_mul' := fun x y => by
        apply Subtype.ext
        simp only [Subgroup.coe_mul, map_mul, mul_inv]
        exact mul_mul_mul_comm _ _ _ _ }
  let g : G →* A :=
    { toFun := fun x => α (p x) * β (π.rangeRestrict x)
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [map_mul]
        exact mul_mul_mul_comm _ _ _ _ }
  refine ⟨g, fun h => ?_, fun x => ⟨p x, rfl⟩⟩
  have hr : π.rangeRestrict (h : G) = 1 := Subtype.ext h.2
  have hp : p (h : G) = h := by
    apply Subtype.ext
    simp [p, hr]
  simp [g, hp, hr]

end SpecializingHK.PaperIII.Section5
