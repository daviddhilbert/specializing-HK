# Stage-1 blueprint

The tables keep the paper's numbering. Quoted inputs have their own rows. The full statements and proof outlines are in the node registry and the Lean blueprint source.

## 1. Introduction

This stage-1 blueprint covers paper I, Yimu Yin, Specialization of the Hrushovski–Kazhdan integral to local fields (Sections 2–5), and Section 3 of paper III, The motivic Fourier transform over local fields and over fields of Laurent series. Proposition III.5.1 is marked later; paper II and Section 4 of paper III belong to later stages. Provided entries refer to provider declarations that give a quoted input. An adapter translates an available result to the paper's interface. Cited results enter as explicit hypotheses. Planned entries need declarations in this package. The numbered entries keep the numbering of their paper.

## I.2. Preliminaries

| Number | Title | Status | Lean target or provider declaration | Note |
| --- | --- | --- | --- | --- |
| Notation I.2.1 | Setting, fibres, hulls and cubes | planned | `SpecializingHK.PaperI.notation_2_1` | Use the paper’s actual value group of the real base and distinguish it from its divisible hull. Logic/Presentations.lean supplies trace and graph codes. |
| Lemma I.2.2 | Presenting a value-group function | planned | `SpecializingHK.PaperI.lemma_2_2` | — |
| Lemma I.2.3 | Polynomial vanishing on a small set | planned | `SpecializingHK.PaperI.lemma_2_3` | — |
| Definition I.2.4 | Measured categories and positive classes | planned | `SpecializingHK.PaperI.definition_2_4` | Expose the Γ-ground measured category operations and the degree-zero convention. |
| Notation I.2.5 | Lift and the point/cone congruence | planned | `SpecializingHK.PaperI.notation_2_5` | — |
| Theorem I.2.6 | The positive HK integral | adapter | `SpecializingHK.PaperI.theorem_2_6` | Hrushovski–Kazhdan, Integration in valued fields, Theorem 8.29. Compare the named-base common-blowup presentation with the literal positive homogeneous congruence and transport the VF object operations. Use the positive descent before groupification. |
| Definition I.2.7 | Special bijections | planned | `SpecializingHK.PaperI.definition_2_7` | — |
| Fact I.2.8 | Special deformation to a pullback | provided | `SpecialTransformations.Section5.IsDeformedRVPullback`, `SpecialTransformations.Section5.Paper.corollary_5_6`, `SpecialTransformations.Section5.Paper.corollary_5_6_gamma` | Yin, Special transformations, Corollary 5.6. Apply the real-base result to the regularized set. |
| Notation I.2.9 | Resolution and contraction | planned | `SpecializingHK.PaperI.notation_2_9` | — |
| Fact I.2.10 | Computing the integral by resolution | adapter | `SpecializingHK.PaperI.fact_2_10` | Retain the actual chain on the graph of the chosen RV presentation. Append the final regularization, show smallness of the degenerate preimage, and identify the resulting essential lift with the integral class. |
| Proposition I.2.11 | Measured tensor presentation | adapter | `SpecializingHK.PaperI.proposition_2_11` | Forey–Yin, Bounded integral and motivic Milnor fiber, Proposition 3.18. Translate the measured tensor context and coefficient shifts using the combined weight and named value group. |
| Remark I.2.12 | When the tensor presentation fails | planned | `SpecializingHK.PaperI.remark_2_12` | — |
| Fact I.2.13 | Monomial decomposition | provided | `DiamondIntegral.Section5.monomial_decomposition_5_12`, `DiamondIntegral.Section5.GroundMonomialPiece.matrix_image` | Forey–Yin, Fubini theorems for motivic volume, Lemma 2.1. |
| Fact I.2.14 | Residue orthogonality and value-group structure | adapter | `SpecializingHK.PaperI.fact_2_14` | Hrushovski–Kazhdan, Integration in valued fields, §§2.1, 3.1 and Lemma 3.10. Apply finite columns to function graphs, and derive the all-arity rational-linear presentation from half-space codes on graphs. |
| Lemma I.2.15 | Monomial decomposition adapted to a map | planned | `SpecializingHK.PaperI.lemma_2_15` | — |
| Input | Quantifier elimination for ACVF | provided | `SpecialTransformations.Milestone0.theorem_2_3_quantifier_elimination` | Yin, Special transformations, Theorem 2.3. Use canonical interpretations and the sorted interface on the tagged carrier. |
| Input | First-order compactness | provided | `FirstOrder.Language.Theory.isSatisfiable_iff_isFinitelySatisfiable`, `FirstOrder.Language.Theory.models_iff_finset_models` | — |
| Input | Pointwise divisible-hull bound | adapter | `SpecializingHK.PaperI.input_divisible_hull` | Forey–Yin, Bounded integral and motivic Milnor fiber, Remark 3.14. Extend the field-generated hull result to the real dcl of a mixed tuple using stable embedding and the singleton case of the half-space description. |
| Input | VF-dimension and invariance | provided | `DiamondIntegral.Section2.vfDimension`, `SpecialTransformations.Section4.vfDim_eq_of_bijective` | Forey–Yin, Bounded integral and motivic Milnor fiber, §2, and Hrushovski–Kazhdan, Integration in valued fields, §3.8. |
| Input | Zariski-closure dimension | adapter | `SpecializingHK.PaperI.input_zariski_dimension` | Identify the dimension of the closure with the Krull dimension of the coordinate-ring quotient and combine the two inequalities. Treat the empty set directly in Lemma I.2.3. |
| Input | Generic VF Jacobian | adapter | `SpecializingHK.PaperI.input_vf_jacobian` | Use the mixed-map generic good locus and restrict the total determinant graph to that locus. Include the empty VF tuple convention. |
| Input | Preservation of finite RV fibres | provided | `SpecialTransformations.Section4.Paper.lemma_4_13`, `SpecialTransformations.Section4.rvFibreDim_eq_zero_iff_finite_fibres` | Yin, Special transformations, Lemma 4.13, with the dimension-zero characterization of finite fibres. |
| Input | Tensor-product counterexamples | adapter | `SpecializingHK.PaperI.input_tensor_counterexamples` | Instantiate the noncube witness at the Laurent-series generator and identify the unmeasured presentations. For the squared structural map, extract the finite-weight part and the finite residue factors of a proposed tensor image. |

## I.3. Henselian substructures and rational points

| Number | Title | Status | Lean target or provider declaration | Note |
| --- | --- | --- | --- | --- |
| Definition I.3.1 | Henselian substructures | planned | `SpecializingHK.PaperI.definition_3_1` | — |
| Fact I.3.2 | Henselian definable and functional closure | provided | `SpecialTransformations.Section6.Paper.lemma_6_2`, `SpecialTransformations.Section6.functionallyClosed_iff_dclClosed` | Yin, Special transformations, Lemma 6.2. Apply the functional-closure equivalence to the real sorts. Read imaginary values using Lemma I.2.2. |
| Lemma I.3.3 | Bijections and polydiscs on rational points | planned | `SpecializingHK.PaperI.lemma_3_3` | — |
| Definition I.3.4 | Rational-trace congruences | planned | `SpecializingHK.PaperI.definition_3_4` | — |
| Proposition I.3.5 | The integral on rational-trace quotients | planned | `SpecializingHK.PaperI.proposition_3_5` | — |

## I.4. Local fields

| Number | Title | Status | Lean target or provider declaration | Note |
| --- | --- | --- | --- | --- |
| Local field setup | Pointed local fields and normalized Haar measure | planned | `SpecializingHK.PaperI.setup_local` | — |
| Lemma I.4.1 | Pointed completeness and henselian embedding | planned | `SpecializingHK.PaperI.lemma_4_1` | — |
| Ambient replacement | Transport into a common saturated ambient | planned | `SpecializingHK.PaperI.setup_replace_U` | Choose the ambient cardinal after the size of the given model is known. |
| Convention I.4.2 | Quantifier-free codes and local interpretation | planned | `SpecializingHK.PaperI.convention_4_2` | Use WithTop ℚ for forms. Specify a default for failure of a structural RV graph and distinguish unconditional constructed-code identities from certificate-guarded ones. |
| Definition I.4.3 | Definable families of measured objects | planned | `SpecializingHK.PaperI.definition_4_3` | — |
| Lemma I.4.4 | Finite certificate cover at large primes | planned | `SpecializingHK.PaperI.lemma_4_4` | — |
| Definition I.4.5 | Certificates | planned | `SpecializingHK.PaperI.definition_4_5` | — |
| Lemma I.4.6 | Certificate calculus | planned | `SpecializingHK.PaperI.lemma_4_6` | — |
| Lemma I.4.7 | Specializing the pointed base and coded functions | planned | `SpecializingHK.PaperI.lemma_4_7` | Use the dependent Filter.Product for the varying fields. Extend singleton evaluations arbitrarily where uniqueness fails and prove independence in the filter product. |
| Lemma I.4.8 | Quantifier-free guards for certificates | planned | `SpecializingHK.PaperI.lemma_4_8` | — |
| Lemma I.4.9 | Borel quantifier-free VF fibres | planned | `SpecializingHK.PaperI.lemma_4_9` | — |
| Definition I.4.10 | Local RV evaluation and VF volume | planned | `SpecializingHK.PaperI.definition_4_10` | — |
| Theorem I.4.11 | Specializing the positive RV congruence | planned | `SpecializingHK.PaperI.theorem_4_11` | — |
| Lemma I.4.12 | Certifying the volume of a resolution | planned | `SpecializingHK.PaperI.lemma_4_12` | — |
| Theorem I.4.13 | Specializing the positive HK integral | planned | `SpecializingHK.PaperI.theorem_4_13` | — |
| Remark I.4.14 | Relations proved over smaller bases | planned | `SpecializingHK.PaperI.remark_4_14` | — |
| Corollary I.4.15 | Change of variables | planned | `SpecializingHK.PaperI.corollary_4_15` | For the integrand identity, interpret the ambient determinant-value graph in the local model. Comparison with an analytic derivative would require an additional theorem. |
| Corollary I.4.16 | Lower-dimensional fibres have measure zero | planned | `SpecializingHK.PaperI.corollary_4_16` | — |
| Corollary I.4.17 | Semiring specialization to germs | planned | `SpecializingHK.PaperI.corollary_4_17` | Use Filter.Germ largeP ℝ≥0∞ for the fixed target. |
| Input | Henselization of the pointed base | cited | — | special_transformations carries the same premise as its assumption 'Immediate henselization' (Engler–Prestel, Theorems 4.1.3, 5.2.2 and 5.2.5); reuse that hypothesis package where possible, and check whether its Section9 henselization constructions discharge it. |
| Input | Algebraically closed envelope of a henselian field | provided | `SpecialTransformations.Section6.UniformNormalizedElimination.nativeEnvelope` | Use the canonical native hypotheses on the reduct and transport the distinguished constant along the embedding in Lemma I.4.1. |
| Input | Saturated elementary extension | provided | `CountableSaturatedExtension.exists_saturated_elementary_extension` | — |
| Input | Tonelli and Fubini for product measures | provided | `MeasureTheory.lintegral_prod`, `MeasureTheory.integral_prod` | — |
| Input | Translation invariance of additive Haar measure | provided | `MeasureTheory.measure_preimage_add` | The additive declaration is generated from measure_preimage_mul by to_additive. |

## I.5. Rings of bounded objects

| Number | Title | Status | Lean target or provider declaration | Note |
| --- | --- | --- | --- | --- |
| Definition I.5.1 | Bounded measured VF objects | planned | `SpecializingHK.PaperI.definition_5_1` | — |
| Remark I.5.2 | Collapse after unbounded groupification | planned | `SpecializingHK.PaperI.remark_5_2` | — |
| Lemma I.5.3 | Certifying equality of finite bounded volumes | planned | `SpecializingHK.PaperI.lemma_5_3` | — |
| Corollary I.5.4 | Real-valued specialization on bounded classes | planned | `SpecializingHK.PaperI.corollary_5_4` | — |
| Remark I.5.5 | Forgetting RV volume forms | planned | `SpecializingHK.PaperI.remark_5_5` | — |
| Theorem I.5.6 | The bounded motivic integral | adapter | `SpecializingHK.PaperI.theorem_5_6` | Forey–Yin, Bounded integral and motivic Milnor fiber, Theorem 7.26 and Remark 7.25. Identify the presentations by object generators and relations, their degree pieces, lift and homogeneous kernel with the paper’s measured categories. |
| Corollary I.5.7 | Specialization of the bounded motivic integral | planned | `SpecializingHK.PaperI.corollary_5_7` | — |
| Input | Forgetful maps from bounded measured categories | adapter | `SpecializingHK.PaperI.input_diamond_forgetful` | Compare the measured Section 3 targets and named-base HK classes. Reconcile the provider bound on the structural image with the paper's bound on the domain, including extended RV coordinates. |
| Input | Diamond objects have a base-valued bound | adapter | `SpecializingHK.PaperI.input_diamond_boundedness` | Forey–Yin, Bounded integral and motivic Milnor fiber, Corollary 6.23. Extract the ambient bounds and use definable endpoints and nontriviality to choose a common lower bound in the actual base value group. |
| Input | Retractions in the unbounded RV ring | adapter | `SpecializingHK.PaperI.input_unbounded_retraction` | Forey–Yin, Bounded integral and motivic Milnor fiber, Proposition 4.7. Identify the provider's residue quotient and its affine-line class in the measured RV presentation. |

## III.3. The coefficient rings of the Fourier transform

| Number | Title | Status | Lean target or provider declaration | Note |
| --- | --- | --- | --- | --- |
| Fourier coefficient rings | Coefficient rings, functions and representatives | adapter | `SpecializingHK.PaperIII.defn_F_rings` | Assemble the normalization and representative comparisons in the paper's notation. For functions on general A, use the nonunital ring interface. |
| Base change | Enlarging the coefficient base | adapter | `SpecializingHK.PaperIII.base_change` | Use inclusion in a common ambient, keeping each radius witness and each point-adjoined base change. Compare the representative and quotient maps with the provider inclusion maps. |
| Local Fourier measure | Character pairs and self-dual measure | planned | `SpecializingHK.PaperIII.defn_dx` | — |
| Proposition III.3.1 | Specialization of real coefficients | planned | `SpecializingHK.PaperIII.proposition_3_1` | — |
| Proposition III.3.2 | Normalized discs, spheres and residue counts | planned | `SpecializingHK.PaperIII.proposition_3_2` | — |
| Proposition III.3.3 | Bridge lemma for signed families | planned | `SpecializingHK.PaperIII.proposition_3_3` | — |
| Corollary III.3.4 | Real functions, integration and affine maps | planned | `SpecializingHK.PaperIII.corollary_3_4` | Use a nonunital homomorphism on arbitrary function domains and total real-valued codes at exceptional primes. |
| Proposition III.3.5 | Complex coefficients, functions and character sums | planned | `SpecializingHK.PaperIII.proposition_3_5` | For functions on arbitrary A use a nonunital ring homomorphism. Retain the character support witness uniformly over integration variables. |
| Proposition III.3.6 | Schwartz functions, Fourier transform and convolution | planned | `SpecializingHK.PaperIII.proposition_3_6` | Choose bounds in the actual value group by enlarging a support ball and shrinking a constancy ball when starting with a definable radius in its divisible hull. |
| Uniformity | Uniform almost integrable functions and distributions | planned | `SpecializingHK.PaperIII.defn_uniform` | Each fibre has an admissible bounded representative. The total family may have unbounded support as the box and cube radii vary. |
| Proposition III.3.7 | Uniform functions and distributions | planned | `SpecializingHK.PaperIII.proposition_3_7` | — |
| Proposition III.3.8 | Specialization over a local-field ultraproduct | planned | `SpecializingHK.PaperIII.proposition_3_8` | — |
| Input | Bounded real coefficient ring and standard classes | adapter | `SpecializingHK.PaperIII.input_krc_normalization` | Compare Fourier's dehomogenization at u = 1 to the literal degree-zero localization by the square root. Preserve the images of homogeneous generators and the parity decomposition. |
| Input | Products of opposite-radius disc classes | adapter | `SpecializingHK.PaperIII.input_opposite_radius_units` | Fourier, Corollary 6.8(1). Use the named-radius product identity in the normalized presentation and transport it through the comparison, including fractional radii. |
| Input | Real function representatives and pointwise products | adapter | `SpecializingHK.PaperIII.input_real_representatives` | Fourier, §2. Identify the two-list representatives and the support-over-A condition. Combine the submodule presentation with the pointwise multiplication law. |
| Input | Integration of real representatives and fibres | adapter | `SpecializingHK.PaperIII.input_real_integration` | Fourier, §2 and Lemma A. Match the permutation-based fibre formula and the two point-adjoined bases with the coordinate-subset formulation. |
| Input | Motivic affine substitution | provided | `FourierSection2.Setting.Fun.integral_affine`, `FourierSection2.Setting.Fun.InsideOn.affine`, `FourierSection2.Setting.jj` | Fourier, §2. |
| Input | Complex coefficients and normalized convolution | provided | `FourierSection3.Bdd.Inv`, `FourierSection3.Bdd.convFun`, `FourierSection3.Bdd.starFun`, `FourierSection3.Bdd.FnOmega`, `FourierSection3.Bdd.fnVOIdeal`, `FourierSection3.Bdd.KCC`, `FourierSection3.Bdd.theorem_3_5_antiDiag`, `FourierSection3.Bdd.theorem_3_5_antiDiag_mul` | Fourier, Definition 3.2 and Theorem 3.5. |
| Input | Invariant representatives for coset functions | provided | `FourierSection3.Bdd.lemma_3_3_MM_obj`, `FourierSection3.Bdd.lemma_3_3_OO_obj`, `FourierSection3.Bdd.exists_mm_rep` | Fourier, Lemma 3.3. |
| Input | Coefficient inclusion and exponential | provided | `FourierSection3.Bdd.toKCC`, `FourierSection3.Bdd.toKCC_injective`, `FourierSection3.Bdd.kccExp`, `FourierSection3.Bdd.kccExp_add` | Fourier, Notation 3.6. |
| Input | Representatives and products for complex functions | adapter | `SpecializingHK.PaperIII.input_complex_representatives` | Fourier, Definition 3.7 and Notation 3.8. Move the provider's first character coordinate to the last and compare extension by zero and the reduced point extensions. |
| Input | Integration of complex representatives | provided | `FourierSection3.Bdd.leb`, `FourierSection3.Bdd.integralIFn`, `FourierSection3.Bdd.integralIFn_mk`, `FourierSection3.Bdd.integralIFnKCC` | Fourier, Proposition 3.9. |
| Input | Base change for Fourier coefficients and functions | adapter | `SpecializingHK.PaperIII.input_fourier_base_change` | Transport the two paper bases into the same ambient and compare their real-part inclusions with the provider settings. Retain the same representatives and the maps on point extensions. |
| Input | Finite character orthogonality | provided | `AddChar.sum_eq_zero_of_ne_one` | Apply the theorem to the additive group of the residue field with values in ℂ. |
| Input | Schwartz space and uniform radii | provided | `FourierSection4.Bdd.schwartzSpace`, `FourierSection4.Bdd.schwartzSpace_eq_univ`, `FourierSection4.Bdd.exists_support_radius`, `FourierSection3.Bdd.exists_uniform_radius` | Fourier, §4. |
| Input | Motivic Fourier transform and dual support | provided | `FourierSection4.Bdd.fourierIFn`, `FourierSection4.Bdd.valueKCC_fourierIFn`, `FourierSection4.Bdd.fourierAt`, `FourierSection4.Bdd.lastSlice_twist`, `FourierSection4.Bdd.fourierRep`, `FourierSection4.Bdd.fourier_vanishes_outside` | Fourier, Definition 4.1, Lemma 4.2 and Remark 4.3. Enlarge the closed dual ball to the open frequency box used in the specialization proof. |
| Input | Motivic transform of the maximal-ideal indicator | adapter | `SpecializingHK.PaperIII.input_fourier_ball` | Fourier, Lemma 3.14. Use the coded open unit ball, extend the base by the frequency, and combine the inside and outside formulas by extensionality. |
| Input | Full motivic convolution | provided | `FourierSection3.Bdd.convIFn`, `FourierSection3.Bdd.convIFnA` | Fourier, Proposition 3.16. |
| Input | Fourier operations in selected coordinates | adapter | `SpecializingHK.PaperIII.input_selected_coordinates` | Assemble block twists, coordinate permutations and partial integration into a coordinate-subset interface. |
| Input | Motivic almost integrable functions and distributions | provided | `FourierSection5.Bdd.AlmostInt`, `FourierSection5.Bdd.AlmostInt.dist`, `FourierSection5.Bdd.AlmostInt.funct_dist`, `FourierSection5.Bdd.Dist`, `FourierSection5.Bdd.Dist.val`, `FourierSection5.Bdd.Dist.funct`, `FourierSection5.Bdd.fourierDist`, `FourierSection5.Bdd.funct_fourierDist`, `FourierSection5.Bdd.val_fourierDist` | Fourier, Definitions 5.1, 5.5 and 5.9, Lemma 5.8 and Theorem 5.10. The provider includes bounded-range uniformity; the paper’s single global family of representatives is an additional condition. |
| Input | Łoś’s theorem | provided | `FirstOrder.Language.Ultraproduct.realize_formula_cast`, `FirstOrder.Language.Ultraproduct.sentence_realize` | — |
| Input | Saturation of a countably incomplete ultraproduct | cited | — | First try generalizing CountableSaturatedExtension.CountableUltrapower.satAt in hilbert_mathlib from its fixed ultrapower to varying factors and an arbitrary countably incomplete ultrafilter. |

## III.5. Points with large residue characteristic

| Number | Title | Status | Lean target or provider declaration | Note |
| --- | --- | --- | --- | --- |
| Proposition III.5.1 | Local points at large residue characteristic | later | — | Outside stage 1. Included to retain the paper's number. |

## Cited inputs

- **Henselization of the pointed base.** Antonio J. Engler and Alexander Prestel, Valued Fields, Springer Monographs in Mathematics, Springer, Berlin, 2005, Theorems 5.2.2 and 5.2.5 (the henselization and its immediacy) and §3.2 (conjugacy of extensions of valuations). Explicit hypotheses of the construction of the pointed base (setup-local). The identification of the field sort of dcl of the point with the henselization of the rational function field is then proved from them and Fact I.3.2, as in paper I, and used in Lemma I.4.7 and Proposition III.3.2.
- **Saturation of a countably incomplete ultraproduct.** Chen Chung Chang and H. Jerome Keisler, Model Theory, 3rd ed., Studies in Logic and the Foundations of Mathematics 73, North-Holland, Amsterdam, 1990, Theorem 6.1.1. Pass saturation of the actual varying local-field ultraproduct, via the countably incomplete ultraproduct theorem, as an explicit hypothesis of Proposition III.3.8.

## Node counts

| Status | Nodes |
| --- | ---: |
| provided | 22 |
| adapter | 22 |
| cited | 2 |
| planned | 48 |
| later | 1 |
| **Total** | **95** |
