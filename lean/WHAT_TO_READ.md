# Reading the Formalization

Theorem numbers refer to version 4 of *Unions of Zero-Length 3-Plane Sections Typically Have Dimension Below Codimension Plus 5/4* (Zenodo DOI `10.5281/zenodo.25881030`; concept DOI `10.5281/zenodo.25838393`).

Start with [RegistryChallenge.lean](RegistryChallenge.lean) for the self-contained definitions and the 5 compared theorem statements (with `sorry` proof bodies for `lake comparator`), and [NullAffineSections/CodimensionReduction.lean](NullAffineSections/CodimensionReduction.lean) together with [NullAffineSections/Frostman.lean](NullAffineSections/Frostman.lean) for the main proofs. The file [RegistrySolution.lean](RegistrySolution.lean) imports the complete solution library `NullAffineSections`.

The comments above the compared theorems summarize them; see each Lean signature for exact hypotheses. All other comments in the library, including file headers, are short descriptions and do not repeat every hypothesis. What is proved is the Lean statement below each comment.

## File Guide

- `NullAffineSections/Defs.lean`: Core definitions — Euclidean space `Euc n`, affine sections `sectionSet`, singleton-section sets `singletonSections`, `j`-null-section sets `nullSections`, ball cover count `ballCoverCount`, upper box dimension `upperBoxDim`, packing dimension `dimP`, orthogonal group `OrthoGroup n` with its compact topological-group structure and normalized Haar probability measure `orthoHaar n`, linear isometry action `orthoLinearEquiv`, Grassmannian almost-everywhere quantifier `aeGrassmann`, `BorelFrostmanHypothesis`, `SatisfiesSizeCaps`, `SingletonBoundAt`, and `NullBoundAt`.
- `NullAffineSections/MeasureGMT.lean`: Borel measurability of `singletonSections` and `nullSections` for compact sets `K`, the mass distribution principle, and the lower local-dimension Hausdorff lower bound `dimH_ge_of_ae_lower_local_dim`.
- `NullAffineSections/ProductAndSlicing.lean`: Coordinate splits (`projLeft`, `projRight`, `joinVec`, `embedLeft`, `splitHomeo`), unit cube products `prodCube`, Hausdorff and packing dimension product inequalities (`dimH_prodCube_le`, `dimH_prodCube_ge`, `dimP_prodCube_le`), and Marstrand-type slicing upper bounds (`ae_dimH_sliceAt_le`, `ae_dimP_sliceAt_le`).
- `NullAffineSections/Grassmannian.lean`: Block-diagonal embeddings `blockDiagOrtho` into `O(n)`, orthogonal-group flag disintegrations (`orthoHaar_prod_eq_zero_of_ae_right_blockLeft`, `ae_right_blockRight_of_prod_eq_zero`), Grassmannian transfer lemmas (`aeGrassmann_of_aeGrassmann_add_right`, `aeGrassmann_of_aeGrassmann_larger_plane`), and the Gaussian spherical projection estimate (`orthoHaar_spherical_proj_bound`).
- `NullAffineSections/AnalyticMeasurability.lean`: Suslin's theorem (`analyticSet_nullMeasurableSet`, proving continuous images of Borel sets in Polish spaces are universally null-measurable), joint Borel measurability of the good singleton/null-section sets (`measurableSet_goodSingletonJoint`, `measurableSet_goodNullJoint`), and analyticity/null-measurability of the bad-slice set (`nullMeasurableSet_badSlice`).
- `NullAffineSections/Frostman.lean`: Complete unconditional proof of **Borel Frostman's Lemma in `ℝⁿ`** (`borelFrostman`), built via dyadic net Hausdorff content, Davies's increasing-union continuity (`dyadicContent_iUnion_mono`), analytic-to-compact content reduction (`exists_isCompact_subset_dyadicContent_pos`), and downward dyadic tree truncation with Prokhorov weak compactness (`compact_frostman_unitCube`).
- `NullAffineSections/SlicingReduction.lean`: The projection-slice Frostman kernel estimate (`frostman_kernel_bound`), master Tonelli–projection estimate (`lintegral_projSlice_ball_ratio_le`), Besicovitch differentiation absolute continuity (`ae_projSlice_map_absolutelyContinuous`), and conditional kernel disintegration producing a positive-volume slice with lower Hausdorff dimension bound (`ae_exists_pos_volume_slice_dimH_ge`).
- `NullAffineSections/CodimensionReduction.lean`: Downward codimension reduction (via unit-cube product `K × [0,1]^ℓ`), upward codimension reduction (via Frostman slicing + Suslin null-measurability + Grassmannian flag disintegration), plane-dimension descent (`plane_dim_descent_core`), and all four compared parts of **Theorem 1.4** (`theorem_1_4_singleton`, `theorem_1_4_null`, `theorem_1_4_unbounded_k_singleton`, `theorem_1_4_unbounded_k_null`).
- `NullAffineSections.lean`: Library root re-exporting all eight modules.
- `RegistryChallenge.lean` and `RegistrySolution.lean`: Standalone comparison interface and solution module checked by Comparator (`comparator.json`).
- `PrintAxioms.lean`: Checks `#check` and `#print axioms` for all 5 compared theorems.
- `scripts/check.sh`: Reproduces the full build, axiom check, and Comparator + `nanoda` check.

## Scope and Axioms

All 5 compared theorems (`borelFrostman`, `theorem_1_4_singleton`, `theorem_1_4_null`, `theorem_1_4_unbounded_k_singleton`, `theorem_1_4_unbounded_k_null`) are proved unconditionally using only Lean's three standard axioms, with zero custom Lean axioms and zero `sorry` outside `RegistryChallenge.lean`.

The other main theorems of version 4 of the paper (Theorems 1.1, 1.2, 1.3, 1.5, and 1.6) are not yet formalized in this deposit; see [README.md](README.md) and [CLAIM_MAP.tsv](CLAIM_MAP.tsv) for the exact scope boundary.

Copyright (C) Dave Goel 2026–now. All rights reserved. See `../LICENSE`.
