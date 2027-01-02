-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullAffineSections.Defs
public import NullAffineSections.MeasureGMT
public import NullAffineSections.ProductAndSlicing
public import NullAffineSections.Grassmannian
public import NullAffineSections.AnalyticMeasurability
public import NullAffineSections.Frostman
public import NullAffineSections.SlicingReduction

@[expose] public section

namespace NullAffineSections

open MeasureTheory Filter Topology
open scoped ENNReal NNReal Matrix

/-! ### 1. Dimension casts, linear isometries, and nonnegativity of size caps -/

/-- Optional ambient-size cap `cap : Option ℝ` is nonnegative when present. -/
def NonnegCap (cap : Option ℝ) : Prop :=
  ∀ c, cap = some c → 0 ≤ c

/-- Canonical linear isometry `ℝ^{n₁} ≃ₗᵢ ℝ^{n₂}` from an equality `n₁ = n₂`. -/
noncomputable def eucCongr {n₁ n₂ : ℕ} (he : n₁ = n₂) : Euc n₁ ≃ₗᵢ[ℝ] Euc n₂ :=
  he ▸ LinearIsometryEquiv.refl ℝ (Euc n₁)

lemma eucCongr_dimH {n₁ n₂ : ℕ} (he : n₁ = n₂) (S : Set (Euc n₁)) :
    dimH (eucCongr he '' S) = dimH S := by
  subst he; simp [eucCongr]

lemma eucCongr_dimP {n₁ n₂ : ℕ} (he : n₁ = n₂) (S : Set (Euc n₁)) :
    dimP (eucCongr he '' S) = dimP S := by
  subst he; simp [eucCongr]

lemma eucCongr_isCompact {n₁ n₂ : ℕ} (he : n₁ = n₂) {K : Set (Euc n₁)} (hK : IsCompact K) :
    IsCompact (eucCongr he '' K) := by
  subst he; simpa [eucCongr] using hK

lemma eucCongr_singletonSections {n₁ n₂ : ℕ} (he : n₁ = n₂)
    (V : Submodule ℝ (Euc n₁)) (K : Set (Euc n₁)) :
    singletonSections (V.map (eucCongr he).toLinearMap) (eucCongr he '' K) =
      eucCongr he '' singletonSections V K := by
  subst he; simp [eucCongr]

lemma eucCongr_nullSections {n₁ n₂ : ℕ} (he : n₁ = n₂) (j : ℝ)
    (V : Submodule ℝ (Euc n₁)) (K : Set (Euc n₁)) :
    nullSections j (V.map (eucCongr he).toLinearMap) (eucCongr he '' K) =
      eucCongr he '' nullSections j V K := by
  subst he; simp [eucCongr]

lemma eucCongr_aeGrassmann {n₁ n₂ : ℕ} (he : n₁ = n₂) (k : ℕ)
    {P : Submodule ℝ (Euc n₂) → Prop} :
    aeGrassmann n₂ k P ↔ aeGrassmann n₁ k (fun V => P (V.map (eucCongr he).toLinearMap)) := by
  subst he; simp [eucCongr, aeGrassmann]

/-- Any isometry `f : ℝ^{n₁} → ℝ^{n₂}` preserves `dimH`. -/
lemma dimH_isometry_image {n₁ n₂ : ℕ} {f : Euc n₁ → Euc n₂} (hf : Isometry f)
    (S : Set (Euc n₁)) :
    dimH (f '' S) = dimH S := by
  apply le_antisymm
  · exact hf.lipschitzWith.dimH_image_le S
  · rw [dimH_eq_iInf, dimH_eq_iInf]
    refine le_iInf fun d => le_iInf fun hd => ?_
    refine iInf₂_le d ?_
    have hle := hf.antilipschitzWith.le_hausdorffMeasure_image d.coe_nonneg S
    rw [hd] at hle
    have h1 : ((1 : ℝ≥0) : ℝ≥0∞) ^ (d : ℝ) = 1 := by simp
    rw [h1, one_mul] at hle
    exact le_antisymm hle bot_le

/-- A `1`-Lipschitz map does not increase `ballCoverCount`, `upperBoxDim`, or `dimP`. -/
lemma ballCoverCount_lipschitzOne_image {n₁ n₂ : ℕ} {f : Euc n₁ → Euc n₂}
    (hf : LipschitzWith 1 f) (A : Set (Euc n₁)) {r : ℝ} (_hr : 0 ≤ r) :
    ballCoverCount (f '' A) r ≤ ballCoverCount A r := by
  classical
  refine le_iInf₂ fun s hs => ?_
  refine (iInf₂_le (s.image f) ?_).trans ?_
  · rintro _ ⟨x, hxA, rfl⟩
    obtain ⟨c, hc, hdist⟩ := Set.mem_iUnion₂.mp (hs hxA)
    refine Set.mem_iUnion₂.mpr ⟨f c, Finset.mem_image_of_mem f hc, ?_⟩
    rw [Metric.mem_closedBall] at hdist ⊢
    calc dist (f x) (f c) ≤ 1 * dist x c := by simpa using hf.dist_le_mul x c
      _ ≤ r := by linarith
  · exact_mod_cast Finset.card_image_le

lemma upperBoxDim_lipschitzOne_image {n₁ n₂ : ℕ} {f : Euc n₁ → Euc n₂}
    (hf : LipschitzWith 1 f) (A : Set (Euc n₁)) :
    upperBoxDim (f '' A) ≤ upperBoxDim A := by
  refine le_iInf₂ fun t ht => ?_
  rcases ht with ⟨C, hC⟩
  refine iInf₂_le t ⟨C, fun r hr0 hr1 => ?_⟩
  calc ((ballCoverCount (f '' A) r : ℕ∞) : ℝ≥0∞)
      ≤ ((ballCoverCount A r : ℕ∞) : ℝ≥0∞) := by
        exact_mod_cast ballCoverCount_lipschitzOne_image hf A (le_of_lt hr0)
    _ ≤ (C : ℝ≥0∞) * ENNReal.ofReal (r ^ (-(t : ℝ))) := hC r hr0 hr1

lemma dimP_lipschitzOne_image {n₁ n₂ : ℕ} {f : Euc n₁ → Euc n₂}
    (hf : LipschitzWith 1 f) (A : Set (Euc n₁)) :
    dimP (f '' A) ≤ dimP A := by
  refine le_iInf₂ fun g hg => ?_
  refine (iInf₂_le (fun i => f '' g i) ?_).trans ?_
  · rw [← Set.image_iUnion]; exact Set.image_mono hg
  · exact iSup_mono fun i => upperBoxDim_lipschitzOne_image hf (g i)

/-- Inverse of a block-diagonal orthogonal matrix. -/
lemma blockDiagOrtho_inv {a b : ℕ} (g₁ : OrthoGroup a) (g₂ : OrthoGroup b) :
    (blockDiagOrtho g₁ g₂)⁻¹ = blockDiagOrtho g₁⁻¹ g₂⁻¹ := by
  apply Subtype.ext
  change (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks g₁.1 0 0 g₂.1))ᵀ =
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks g₁.1ᵀ 0 0 g₂.1ᵀ)
  ext i j
  simp only [Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  cases h1 : finSumFinEquiv.symm i <;> cases h2 : finSumFinEquiv.symm j <;>
    simp [Matrix.fromBlocks]

/-- Any linear isometry `f : ℝ^{n₁} ≃ₗᵢ ℝ^{n₂}` commutes with `sectionSet`, `singletonSections`,
and `nullSections`. -/
lemma sectionSet_linearIsometryEquiv {n₁ n₂ : ℕ} (f : Euc n₁ ≃ₗᵢ[ℝ] Euc n₂)
    (V : Submodule ℝ (Euc n₁)) (K : Set (Euc n₁)) (x : Euc n₁) :
    sectionSet (V.map f.toLinearMap) (f '' K) (f x) = f '' sectionSet V K x := by
  ext y
  constructor
  · rintro ⟨⟨u, huK, rfl⟩, hsub⟩
    change f u - f x ∈ V.map f.toLinearMap at hsub
    rw [← map_sub] at hsub
    rcases Submodule.mem_map.mp hsub with ⟨v, hvV, hfv⟩
    have huv : u - x = v := f.injective hfv.symm
    exact ⟨u, ⟨huK, by change u - x ∈ V; rw [huv]; exact hvV⟩, rfl⟩
  · rintro ⟨u, ⟨huK, huv⟩, rfl⟩
    refine ⟨⟨u, huK, rfl⟩, ?_⟩
    change f u - f x ∈ V.map f.toLinearMap
    rw [← map_sub]
    exact Submodule.mem_map_of_mem huv

lemma singletonSections_linearIsometryEquiv {n₁ n₂ : ℕ} (f : Euc n₁ ≃ₗᵢ[ℝ] Euc n₂)
    (V : Submodule ℝ (Euc n₁)) (K : Set (Euc n₁)) :
    singletonSections (V.map f.toLinearMap) (f '' K) = f '' singletonSections V K := by
  ext y
  constructor
  · rintro ⟨⟨x, hxK, rfl⟩, hsec⟩
    refine ⟨x, ⟨hxK, ?_⟩, rfl⟩
    rw [sectionSet_linearIsometryEquiv] at hsec
    ext u
    constructor
    · intro hu
      have hfu : f u ∈ ({f x} : Set (Euc n₂)) := hsec ▸ ⟨u, hu, rfl⟩
      exact f.injective (Set.mem_singleton_iff.mp hfu)
    · intro hu
      rw [Set.mem_singleton_iff.mp hu]
      exact ⟨hxK, by simp⟩
  · rintro ⟨x, ⟨hxK, hsec⟩, rfl⟩
    refine ⟨⟨x, hxK, rfl⟩, ?_⟩
    rw [sectionSet_linearIsometryEquiv, hsec, Set.image_singleton]

lemma nullSections_linearIsometryEquiv {n₁ n₂ : ℕ} (f : Euc n₁ ≃ₗᵢ[ℝ] Euc n₂)
    (j : ℝ) (V : Submodule ℝ (Euc n₁)) (K : Set (Euc n₁)) :
    nullSections j (V.map f.toLinearMap) (f '' K) = f '' nullSections j V K := by
  ext y
  constructor
  · rintro ⟨⟨x, hxK, rfl⟩, hsec⟩
    refine ⟨x, ⟨hxK, ?_⟩, rfl⟩
    rw [sectionSet_linearIsometryEquiv, f.isometry.hausdorffMeasure_image (Or.inr f.surjective)] at hsec
    exact hsec
  · rintro ⟨x, ⟨hxK, hsec⟩, rfl⟩
    refine ⟨⟨x, hxK, rfl⟩, ?_⟩
    rw [sectionSet_linearIsometryEquiv, f.isometry.hausdorffMeasure_image (Or.inr f.surjective)]
    exact hsec

/-- `Isometry` of `u ↦ joinVec a ℓ u z` for fixed `z : Euc ℓ`. -/
lemma isometry_joinVec_right (a ℓ : ℕ) (z : Euc ℓ) :
    Isometry (fun u : Euc a => joinVec a ℓ u z) := by
  refine Isometry.of_dist_eq fun u₁ u₂ => ?_
  have hsq : dist (joinVec a ℓ u₁ z) (joinVec a ℓ u₂ z) ^ 2 = dist u₁ u₂ ^ 2 := by
    rw [dist_sq_eq_proj, projLeft_joinVec, projLeft_joinVec, projRight_joinVec, projRight_joinVec,
      dist_self]
    ring
  nlinarith [dist_nonneg (x := joinVec a ℓ u₁ z) (y := joinVec a ℓ u₂ z),
    dist_nonneg (x := u₁) (y := u₂)]

/-! ### 2. Slicing identities for Case `m > m₀` -/

/-- The `a`-dimensional base projection of the slice `sliceAt a ℓ K z`. -/
noncomputable def sliceBase (a ℓ : ℕ) (K : Set (Euc (a + ℓ))) (z : Euc ℓ) : Set (Euc a) :=
  projLeft a ℓ '' sliceAt a ℓ K z

lemma mem_sliceBase_iff {a ℓ : ℕ} {K : Set (Euc (a + ℓ))} {z : Euc ℓ} {u : Euc a} :
    u ∈ sliceBase a ℓ K z ↔ joinVec a ℓ u z ∈ K := by
  constructor
  · rintro ⟨x, ⟨hxK, hxz⟩, rfl⟩
    rw [← hxz, joinVec_proj]; exact hxK
  · intro huK
    exact ⟨joinVec a ℓ u z, ⟨huK, projRight_joinVec a ℓ u z⟩, projLeft_joinVec a ℓ u z⟩

lemma sliceAt_eq_image_sliceBase (a ℓ : ℕ) (K : Set (Euc (a + ℓ))) (z : Euc ℓ) :
    sliceAt a ℓ K z = (fun u : Euc a => joinVec a ℓ u z) '' sliceBase a ℓ K z := by
  ext x
  constructor
  · rintro ⟨hxK, hxz⟩
    exact ⟨projLeft a ℓ x, mem_sliceBase_iff.mpr (by rw [← hxz, joinVec_proj]; exact hxK),
      by dsimp only; rw [← hxz, joinVec_proj]⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨mem_sliceBase_iff.mp hu, projRight_joinVec a ℓ u z⟩

lemma isCompact_sliceBase {a ℓ : ℕ} {K : Set (Euc (a + ℓ))} (hK : IsCompact K) (z : Euc ℓ) :
    IsCompact (sliceBase a ℓ K z) := by
  have hclosed : IsClosed {x : Euc (a + ℓ) | projRight a ℓ x = z} :=
    isClosed_eq (lipschitzWith_projRight a ℓ).continuous continuous_const
  have hsl_comp : IsCompact (sliceAt a ℓ K z) := hK.inter_right hclosed
  exact hsl_comp.image (lipschitzWith_projLeft a ℓ).continuous

lemma dimH_sliceBase (a ℓ : ℕ) (K : Set (Euc (a + ℓ))) (z : Euc ℓ) :
    dimH (sliceBase a ℓ K z) = dimH (sliceAt a ℓ K z) := by
  rw [sliceAt_eq_image_sliceBase, dimH_isometry_image (isometry_joinVec_right a ℓ z)]

lemma dimP_sliceBase_le (a ℓ : ℕ) (K : Set (Euc (a + ℓ))) (z : Euc ℓ) :
    dimP (sliceBase a ℓ K z) ≤ dimP (sliceAt a ℓ K z) :=
  dimP_lipschitzOne_image (lipschitzWith_projLeft a ℓ) (sliceAt a ℓ K z)

/-- If `V = V_a.map (embedLeft a ℓ)`, then slicing `sectionSet V K (joinVec a ℓ u z)` produces
the isometric copy of `sectionSet V_a (sliceBase a ℓ K z) u`. -/
lemma sectionSet_embedLeft_joinVec {a ℓ : ℕ} (V_a : Submodule ℝ (Euc a))
    (K : Set (Euc (a + ℓ))) (u : Euc a) (z : Euc ℓ) :
    sectionSet (V_a.map (embedLeft a ℓ).toLinearMap) K (joinVec a ℓ u z) =
      (fun v : Euc a => joinVec a ℓ v z) '' sectionSet V_a (sliceBase a ℓ K z) u := by
  ext y
  constructor
  · rintro ⟨hyK, hyV⟩
    change y - joinVec a ℓ u z ∈ V_a.map (embedLeft a ℓ).toLinearMap at hyV
    rcases Submodule.mem_map.mp hyV with ⟨w, hwV, hweq⟩
    have hweq' : joinVec a ℓ w 0 = y - joinVec a ℓ u z := hweq
    have hright : projRight a ℓ y = z := by
      have h1 := congrArg (projRight a ℓ) hweq'
      rw [projRight_joinVec, map_sub, projRight_joinVec] at h1
      exact sub_eq_zero.mp h1.symm
    have hleft : projLeft a ℓ y - u = w := by
      have h1 := congrArg (projLeft a ℓ) hweq'
      rw [projLeft_joinVec, map_sub, projLeft_joinVec] at h1
      exact h1.symm
    refine ⟨projLeft a ℓ y, ⟨?_, ?_⟩, ?_⟩
    · rw [mem_sliceBase_iff, ← hright, joinVec_proj]; exact hyK
    · change projLeft a ℓ y - u ∈ V_a; rw [hleft]; exact hwV
    · dsimp only; rw [← hright, joinVec_proj]
  · rintro ⟨v, ⟨hvK, hvV⟩, rfl⟩
    refine ⟨mem_sliceBase_iff.mp hvK, Submodule.mem_map.mpr ⟨v - u, hvV, ?_⟩⟩
    change joinVec a ℓ (v - u) 0 = joinVec a ℓ v z - joinVec a ℓ u z
    conv_rhs => rw [← joinVec_proj a ℓ (joinVec a ℓ v z - joinVec a ℓ u z)]
    rw [map_sub, map_sub, projLeft_joinVec, projLeft_joinVec, projRight_joinVec,
      projRight_joinVec, sub_self]

lemma slice_singletonSections_embedLeft {a ℓ : ℕ} (V_a : Submodule ℝ (Euc a))
    (K : Set (Euc (a + ℓ))) (z : Euc ℓ) :
    {x ∈ K | x ∈ singletonSections (V_a.map (embedLeft a ℓ).toLinearMap) K ∧
        projRight a ℓ x = z} =
      (fun u : Euc a => joinVec a ℓ u z) '' singletonSections V_a (sliceBase a ℓ K z) := by
  ext x
  constructor
  · rintro ⟨hxK, ⟨_, hsec⟩, hxz⟩
    refine ⟨projLeft a ℓ x, ⟨?_, ?_⟩, ?_⟩
    · rw [mem_sliceBase_iff, ← hxz, joinVec_proj]; exact hxK
    · have hx_eq : x = joinVec a ℓ (projLeft a ℓ x) z := by rw [← hxz, joinVec_proj]
      rw [hx_eq, sectionSet_embedLeft_joinVec] at hsec
      ext v
      constructor
      · intro hv
        have h1 : joinVec a ℓ v z ∈ ({joinVec a ℓ (projLeft a ℓ x) z} : Set (Euc (a + ℓ))) :=
          hsec ▸ ⟨v, hv, rfl⟩
        have h2 := Set.mem_singleton_iff.mp h1
        have h3 := congrArg (projLeft a ℓ) h2
        simpa [projLeft_joinVec] using h3
      · intro hv
        rw [Set.mem_singleton_iff.mp hv]
        refine ⟨?_, by simp⟩
        rw [mem_sliceBase_iff, ← hxz, joinVec_proj]; exact hxK
    · dsimp only; rw [← hxz, joinVec_proj]
  · rintro ⟨u, ⟨huK, hsec⟩, rfl⟩
    refine ⟨mem_sliceBase_iff.mp huK, ⟨mem_sliceBase_iff.mp huK, ?_⟩, projRight_joinVec a ℓ u z⟩
    rw [sectionSet_embedLeft_joinVec, hsec, Set.image_singleton]

lemma slice_nullSections_embedLeft {a ℓ : ℕ} {j : ℝ} (hj : 0 ≤ j) (V_a : Submodule ℝ (Euc a))
    (K : Set (Euc (a + ℓ))) (z : Euc ℓ) :
    {x ∈ K | x ∈ nullSections j (V_a.map (embedLeft a ℓ).toLinearMap) K ∧
        projRight a ℓ x = z} =
      (fun u : Euc a => joinVec a ℓ u z) '' nullSections j V_a (sliceBase a ℓ K z) := by
  ext x
  constructor
  · rintro ⟨hxK, ⟨_, hsec⟩, hxz⟩
    refine ⟨projLeft a ℓ x, ⟨?_, ?_⟩, ?_⟩
    · rw [mem_sliceBase_iff, ← hxz, joinVec_proj]; exact hxK
    · have hx_eq : x = joinVec a ℓ (projLeft a ℓ x) z := by rw [← hxz, joinVec_proj]
      rw [hx_eq, sectionSet_embedLeft_joinVec,
        (isometry_joinVec_right a ℓ z).hausdorffMeasure_image (Or.inl hj)] at hsec
      exact hsec
    · dsimp only; rw [← hxz, joinVec_proj]
  · rintro ⟨u, ⟨huK, hsec⟩, rfl⟩
    refine ⟨mem_sliceBase_iff.mp huK, ⟨mem_sliceBase_iff.mp huK, ?_⟩, projRight_joinVec a ℓ u z⟩
    rw [sectionSet_embedLeft_joinVec,
      (isometry_joinVec_right a ℓ z).hausdorffMeasure_image (Or.inl hj)]
    exact hsec

/-- Under `g' = g * blockDiagOrtho h' 1`, `applyOrtho g' (stdSubspace (a + ℓ) k)` pulls back via
`g⁻¹` to `(applyOrtho h' (stdSubspace a k)).map (embedLeft a ℓ)` when `k ≤ a`. -/
lemma applyOrtho_blockDiagOrtho_left_eq_map_embedLeft {a ℓ k : ℕ} (hk : k ≤ a)
    (h' : OrthoGroup a) :
    applyOrtho (blockDiagOrtho h' (1 : OrthoGroup ℓ)) (stdSubspace (a + ℓ) k) =
      (applyOrtho h' (stdSubspace a k)).map (embedLeft a ℓ).toLinearMap := by
  ext y
  simp only [applyOrtho, Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hxr : projRight a ℓ x = 0 := by
      ext i
      change x (Fin.natAdd a i) = 0
      exact hx (Fin.natAdd a i) (by simp; omega)
    have hxl : projLeft a ℓ x ∈ stdSubspace a k := fun i hi =>
      hx (Fin.castAdd ℓ i) (by simpa using hi)
    refine ⟨orthoLinearEquiv h' (projLeft a ℓ x), ⟨projLeft a ℓ x, hxl, rfl⟩, ?_⟩
    have hx_eq : x = embedLeft a ℓ (projLeft a ℓ x) := by
      change x = joinVec a ℓ (projLeft a ℓ x) 0
      rw [← hxr, joinVec_proj]
    conv_rhs => rw [hx_eq]
    exact (orthoLinearEquiv_blockDiagOrtho_embedLeft h' 1 (projLeft a ℓ x)).symm
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨embedLeft a ℓ u, ?_, orthoLinearEquiv_blockDiagOrtho_embedLeft h' 1 u⟩
    intro i hi
    refine Fin.addCases (motive := fun i => k ≤ i.1 → (embedLeft a ℓ u) i = 0) ?_ ?_ i hi
    · intro j hj
      change (projLeft a ℓ (joinVec a ℓ u 0)) j = 0
      rw [projLeft_joinVec]
      exact hu j hj
    · intro j _
      change (projRight a ℓ (joinVec a ℓ u 0)) j = 0
      rw [projRight_joinVec]
      rfl

/-- For `g : O(a + ℓ)` and `h' : O(a)`, the slice of `singletonSections (g * diag(h', 1) V₀) K`
at offset `z` under `(g * diag(h', 1))⁻¹` has the same Hausdorff dimension as
`singletonSections (h' V₀') (sliceBase a ℓ (g⁻¹ '' K) z)`. -/
lemma dimH_slice_blockLeft_singleton {a ℓ k : ℕ} (hk : k ≤ a)
    (K : Set (Euc (a + ℓ))) (g : OrthoGroup (a + ℓ)) (h' : OrthoGroup a) (z : Euc ℓ) :
    dimH {x ∈ K | x ∈ singletonSections
        (applyOrtho (g * blockDiagOrtho h' 1) (stdSubspace (a + ℓ) k)) K ∧
        projRight a ℓ (orthoLinearEquiv (g * blockDiagOrtho h' 1)⁻¹ x) = z} =
      dimH (singletonSections (applyOrtho h' (stdSubspace a k))
        (sliceBase a ℓ (orthoLinearEquiv g⁻¹ '' K) z)) := by
  let K_g : Set (Euc (a + ℓ)) := orthoLinearEquiv g⁻¹ '' K
  let V_a : Submodule ℝ (Euc a) := applyOrtho h' (stdSubspace a k)
  have hV_eq : applyOrtho (g * blockDiagOrtho h' 1) (stdSubspace (a + ℓ) k) =
      (V_a.map (embedLeft a ℓ).toLinearMap).map (orthoLinearEquiv g).toLinearMap := by
    rw [← applyOrtho_blockDiagOrtho_left_eq_map_embedLeft hk h']
    ext y
    simp only [applyOrtho, Submodule.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨orthoLinearEquiv (blockDiagOrtho h' 1) x, ⟨x, hx, rfl⟩,
        (orthoLinearEquiv_mul g (blockDiagOrtho h' 1) x).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, orthoLinearEquiv_mul g (blockDiagOrtho h' 1) x⟩
  have hK_eq : K = orthoLinearEquiv g '' K_g := by
    ext x
    simp only [K_g, Set.mem_image]
    constructor
    · intro hx; exact ⟨orthoLinearEquiv g⁻¹ x, ⟨x, hx, rfl⟩, (orthoLinearEquiv g).apply_symm_apply x⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have : orthoLinearEquiv g (orthoLinearEquiv g⁻¹ y) = y := (orthoLinearEquiv g).apply_symm_apply y
      rwa [this]
  have hproj_eq : ∀ x : Euc (a + ℓ),
      projRight a ℓ (orthoLinearEquiv (g * blockDiagOrtho h' 1)⁻¹ x) =
        projRight a ℓ (orthoLinearEquiv g⁻¹ x) := fun x => by
    rw [mul_inv_rev, blockDiagOrtho_inv, inv_one, orthoLinearEquiv_mul,
      projRight_orthoLinearEquiv_blockDiagOrtho]
    ext i; simp [orthoLinearEquiv, orthoMulVec]
  have hset_eq : {x ∈ K | x ∈ singletonSections
        (applyOrtho (g * blockDiagOrtho h' 1) (stdSubspace (a + ℓ) k)) K ∧
        projRight a ℓ (orthoLinearEquiv (g * blockDiagOrtho h' 1)⁻¹ x) = z} =
      orthoLinearEquiv g '' {y ∈ K_g | y ∈ singletonSections (V_a.map (embedLeft a ℓ).toLinearMap) K_g ∧
        projRight a ℓ y = z} := by
    ext x
    simp_rw [hproj_eq]
    rw [hV_eq]
    conv_lhs => rw [hK_eq]
    rw [singletonSections_linearIsometryEquiv (orthoLinearEquiv g)]
    constructor
    · rintro ⟨⟨y, hyKg, rfl⟩, ⟨y', hy'S, hy'eq⟩, hpr⟩
      have hyy' : y' = y := (orthoLinearEquiv g).injective hy'eq
      rw [hyy'] at hy'S
      have hpr' : projRight a ℓ y = z := by
        have hgy : orthoLinearEquiv g⁻¹ (orthoLinearEquiv g y) = y :=
          (orthoLinearEquiv g).symm_apply_apply y
        rwa [hgy] at hpr
      exact ⟨y, ⟨hyKg, hy'S, hpr'⟩, rfl⟩
    · rintro ⟨y, ⟨hyKg, hyS, hpr⟩, rfl⟩
      have hgy : orthoLinearEquiv g⁻¹ (orthoLinearEquiv g y) = y :=
        (orthoLinearEquiv g).symm_apply_apply y
      exact ⟨⟨y, hyKg, rfl⟩, ⟨y, hyS, rfl⟩, by rw [hgy]; exact hpr⟩
  rw [hset_eq, dimH_isometry_image (orthoLinearEquiv g).isometry,
    slice_singletonSections_embedLeft, dimH_isometry_image (isometry_joinVec_right a ℓ z)]

/-- Null-section version of `dimH_slice_blockLeft_singleton`. -/
lemma dimH_slice_blockLeft_null {a ℓ k : ℕ} (hk : k ≤ a) {j : ℝ} (hj : 0 ≤ j)
    (K : Set (Euc (a + ℓ))) (g : OrthoGroup (a + ℓ)) (h' : OrthoGroup a) (z : Euc ℓ) :
    dimH {x ∈ K | x ∈ nullSections j
        (applyOrtho (g * blockDiagOrtho h' 1) (stdSubspace (a + ℓ) k)) K ∧
        projRight a ℓ (orthoLinearEquiv (g * blockDiagOrtho h' 1)⁻¹ x) = z} =
      dimH (nullSections j (applyOrtho h' (stdSubspace a k))
        (sliceBase a ℓ (orthoLinearEquiv g⁻¹ '' K) z)) := by
  let K_g : Set (Euc (a + ℓ)) := orthoLinearEquiv g⁻¹ '' K
  let V_a : Submodule ℝ (Euc a) := applyOrtho h' (stdSubspace a k)
  have hV_eq : applyOrtho (g * blockDiagOrtho h' 1) (stdSubspace (a + ℓ) k) =
      (V_a.map (embedLeft a ℓ).toLinearMap).map (orthoLinearEquiv g).toLinearMap := by
    rw [← applyOrtho_blockDiagOrtho_left_eq_map_embedLeft hk h']
    ext y
    simp only [applyOrtho, Submodule.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨orthoLinearEquiv (blockDiagOrtho h' 1) x, ⟨x, hx, rfl⟩,
        (orthoLinearEquiv_mul g (blockDiagOrtho h' 1) x).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, orthoLinearEquiv_mul g (blockDiagOrtho h' 1) x⟩
  have hK_eq : K = orthoLinearEquiv g '' K_g := by
    ext x
    simp only [K_g, Set.mem_image]
    constructor
    · intro hx; exact ⟨orthoLinearEquiv g⁻¹ x, ⟨x, hx, rfl⟩, (orthoLinearEquiv g).apply_symm_apply x⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have : orthoLinearEquiv g (orthoLinearEquiv g⁻¹ y) = y := (orthoLinearEquiv g).apply_symm_apply y
      rwa [this]
  have hproj_eq : ∀ x : Euc (a + ℓ),
      projRight a ℓ (orthoLinearEquiv (g * blockDiagOrtho h' 1)⁻¹ x) =
        projRight a ℓ (orthoLinearEquiv g⁻¹ x) := fun x => by
    rw [mul_inv_rev, blockDiagOrtho_inv, inv_one, orthoLinearEquiv_mul,
      projRight_orthoLinearEquiv_blockDiagOrtho]
    ext i; simp [orthoLinearEquiv, orthoMulVec]
  have hset_eq : {x ∈ K | x ∈ nullSections j
        (applyOrtho (g * blockDiagOrtho h' 1) (stdSubspace (a + ℓ) k)) K ∧
        projRight a ℓ (orthoLinearEquiv (g * blockDiagOrtho h' 1)⁻¹ x) = z} =
      orthoLinearEquiv g '' {y ∈ K_g | y ∈ nullSections j (V_a.map (embedLeft a ℓ).toLinearMap) K_g ∧
        projRight a ℓ y = z} := by
    ext x
    simp_rw [hproj_eq]
    rw [hV_eq]
    conv_lhs => rw [hK_eq]
    rw [nullSections_linearIsometryEquiv (orthoLinearEquiv g)]
    constructor
    · rintro ⟨⟨y, hyKg, rfl⟩, ⟨y', hy'S, hy'eq⟩, hpr⟩
      have hyy' : y' = y := (orthoLinearEquiv g).injective hy'eq
      rw [hyy'] at hy'S
      have hpr' : projRight a ℓ y = z := by
        have hgy : orthoLinearEquiv g⁻¹ (orthoLinearEquiv g y) = y :=
          (orthoLinearEquiv g).symm_apply_apply y
        rwa [hgy] at hpr
      exact ⟨y, ⟨hyKg, hy'S, hpr'⟩, rfl⟩
    · rintro ⟨y, ⟨hyKg, hyS, hpr⟩, rfl⟩
      have hgy : orthoLinearEquiv g⁻¹ (orthoLinearEquiv g y) = y :=
        (orthoLinearEquiv g).symm_apply_apply y
      exact ⟨⟨y, hyKg, rfl⟩, ⟨y, hyS, rfl⟩, by rw [hgy]; exact hpr⟩
  rw [hset_eq, dimH_isometry_image (orthoLinearEquiv g).isometry,
    slice_nullSections_embedLeft hj, dimH_isometry_image (isometry_joinVec_right a ℓ z)]

/-- Helper connecting `projSlice` on `Euc (k + (m₀ + ℓ))` with `projRight (k + m₀) ℓ` via
`eucCongr (add_assoc k m₀ ℓ).symm`. -/
lemma projRight_eucCongr_blockRight {k m₀ ℓ : ℕ}
    (g : OrthoGroup (k + (m₀ + ℓ))) (h : OrthoGroup (m₀ + ℓ)) (x : Euc (k + (m₀ + ℓ))) :
    projRight (k + m₀) ℓ
      (eucCongr (add_assoc k m₀ ℓ).symm
        (orthoLinearEquiv (g * blockDiagOrtho (1 : OrthoGroup k) h)⁻¹ x)) =
      projSlice k m₀ ℓ h (orthoLinearEquiv g⁻¹ x) := by
  rw [mul_inv_rev, blockDiagOrtho_inv, inv_one, orthoLinearEquiv_mul]
  set u : Euc (k + (m₀ + ℓ)) := orthoLinearEquiv g⁻¹ x
  rw [projSlice_def]
  have hright_u : projRight k (m₀ + ℓ) (orthoLinearEquiv (blockDiagOrtho (1 : OrthoGroup k) h⁻¹) u) =
      orthoLinearEquiv h⁻¹ (projRight k (m₀ + ℓ) u) :=
    projRight_orthoLinearEquiv_blockDiagOrtho (1 : OrthoGroup k) h⁻¹ u
  rw [← hright_u]
  set v : Euc (k + (m₀ + ℓ)) := orthoLinearEquiv (blockDiagOrtho (1 : OrthoGroup k) h⁻¹) u
  ext i
  change (eucCongr (add_assoc k m₀ ℓ).symm v) (Fin.natAdd (k + m₀) i) =
    v (Fin.natAdd k (Fin.natAdd m₀ i))
  have hcongr_apply : ∀ (n₁ n₂ : ℕ) (he : n₁ = n₂) (w : Euc n₁) (idx : Fin n₂),
      (eucCongr he w) idx = w ⟨idx.1, he ▸ idx.2⟩ := by
    intro n₁ n₂ he w idx; subst he; rfl
  rw [hcongr_apply]
  exact congrArg v (Fin.ext (by simp [add_assoc]))

/-- Action of `g * blockDiagOrtho 1 h` on `stdSubspace (k + m) k` equals that of `g`. -/
lemma applyOrtho_mul_blockDiagOrtho_one {k m : ℕ}
    (g : OrthoGroup (k + m)) (h : OrthoGroup m) :
    applyOrtho (g * blockDiagOrtho (1 : OrthoGroup k) h) (stdSubspace (k + m) k) =
      applyOrtho g (stdSubspace (k + m) k) := by
  have h1 : applyOrtho (g * blockDiagOrtho (1 : OrthoGroup k) h) (stdSubspace (k + m) k) =
      (applyOrtho (blockDiagOrtho (1 : OrthoGroup k) h) (stdSubspace (k + m) k)).map
        (orthoLinearEquiv g).toLinearMap := by
    ext y
    simp only [applyOrtho, Submodule.mem_map]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨_, ⟨v, hv, rfl⟩, (orthoLinearEquiv_mul g (blockDiagOrtho 1 h) v).symm⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨v, hv, orthoLinearEquiv_mul g (blockDiagOrtho 1 h) v⟩
  rw [h1, applyOrtho_blockDiagOrtho_one_stdSubspace k m h]
  rfl

/-! ### 3. Case `m > m₀` (Slicing reduction) -/

/-- Unified core engine for Case `m = m₀ + ℓ > m₀`: works identically for singleton sections
and `j`-null sections via a common interface. -/
private theorem codim_reduction_up_core {k m₀ ℓ : ℕ} (hℓ : 0 < ℓ)
    (hFrost : BorelFrostmanHypothesis)
    {d : ℝ} (hd : 0 ≤ d) (hthresh : (k : ℝ) ≤ (m₀ : ℝ) + d)
    {h h' : Option ℝ} (hh : NonnegCap h) (hh' : NonnegCap h')
    (good : ∀ {n : ℕ}, Submodule ℝ (Euc n) → Set (Euc n) → Set (Euc n))
    (hgood_sub : ∀ {n : ℕ} (V : Submodule ℝ (Euc n)) (K : Set (Euc n)), good V K ⊆ K)
    (hgood_meas : ∀ {n : ℕ} (V : Submodule ℝ (Euc n)) {K : Set (Euc n)},
      IsCompact K → MeasurableSet (good V K))
    (hgood_joint : ∀ (n k' : ℕ) {K : Set (Euc n)}, IsCompact K →
      MeasurableSet {p : OrthoGroup n × Euc n | p.2 ∈ good (applyOrtho p.1 (stdSubspace n k')) K})
    (hgood_congr : ∀ {n₁ n₂ : ℕ} (he : n₁ = n₂) (V : Submodule ℝ (Euc n₁)) (K : Set (Euc n₁)),
      good (V.map (eucCongr he).toLinearMap) (eucCongr he '' K) = eucCongr he '' good V K)
    (hgood_slice_blockLeft : ∀ (K : Set (Euc ((k + m₀) + ℓ))) (g : OrthoGroup ((k + m₀) + ℓ))
      (h_a : OrthoGroup (k + m₀)) (z : Euc ℓ),
      dimH {x ∈ K | x ∈ good (applyOrtho (g * blockDiagOrtho h_a 1) (stdSubspace ((k + m₀) + ℓ) k)) K ∧
          projRight (k + m₀) ℓ (orthoLinearEquiv (g * blockDiagOrtho h_a 1)⁻¹ x) = z} =
        dimH (good (applyOrtho h_a (stdSubspace (k + m₀) k))
          (sliceBase (k + m₀) ℓ (orthoLinearEquiv g⁻¹ '' K) z)))
    (hbase : ∀ K : Set (Euc (m₀ + k)), SatisfiesSizeCaps m₀ k h h' K →
      aeGrassmann (m₀ + k) k (fun V => dimH (good V K) ≤ ENNReal.ofReal ((m₀ : ℝ) + d))) :
    ∀ K : Set (Euc ((m₀ + ℓ) + k)), SatisfiesSizeCaps (m₀ + ℓ) k h h' K →
      aeGrassmann ((m₀ + ℓ) + k) k
        (fun V => dimH (good V K) ≤ ENNReal.ofReal (((m₀ + ℓ : ℕ) : ℝ) + d)) := by
  intro K ⟨hK_comp, hK_H, hK_P⟩
  have he1 : (m₀ + ℓ) + k = (k + m₀) + ℓ := by omega
  rw [eucCongr_aeGrassmann he1.symm]
  let K1 : Set (Euc ((k + m₀) + ℓ)) := eucCongr he1 '' K
  have hK1_comp : IsCompact K1 := eucCongr_isCompact he1 hK_comp
  have hK1_H : ∀ h₀, h = some h₀ → dimH K1 ≤ ENNReal.ofReal ((((m₀ + ℓ : ℕ) : ℝ)) + h₀) :=
    fun h₀ hh₀ => by rw [eucCongr_dimH]; exact hK_H h₀ hh₀
  have hK1_P : ∀ h₀', h' = some h₀' → dimP K1 ≤ ENNReal.ofReal ((((m₀ + ℓ : ℕ) : ℝ)) + h₀') :=
    fun h₀' hh₀' => by rw [eucCongr_dimP]; exact hK_P h₀' hh₀'
  let G1 : Set (OrthoGroup ((k + m₀) + ℓ) × Euc ((k + m₀) + ℓ)) :=
    {p | p.2 ∈ good (applyOrtho p.1 (stdSubspace ((k + m₀) + ℓ) k)) K1}
  have hG1_meas : MeasurableSet G1 := hgood_joint ((k + m₀) + ℓ) k hK1_comp
  let Bad1 : Set (OrthoGroup ((k + m₀) + ℓ) × Euc ℓ) :=
    {p | ENNReal.ofReal ((m₀ : ℝ) + d) < dimH {x ∈ K1 | (p.1, x) ∈ G1 ∧
      projRight (k + m₀) ℓ (orthoLinearEquiv p.1⁻¹ x) = p.2}}
  have hBad1_nullMeas : NullMeasurableSet Bad1
      ((orthoHaar ((k + m₀) + ℓ)).prod (volume : Measure (Euc ℓ))) :=
    nullMeasurableSet_badSlice hFrost hK1_comp hG1_meas (by positivity)
  have hBad1_zero : ((orthoHaar ((k + m₀) + ℓ)).prod (volume : Measure (Euc ℓ))) Bad1 = 0 := by
    refine orthoHaar_prod_eq_zero_of_ae_right_blockLeft hBad1_nullMeas fun g => ?_
    let K_g : Set (Euc ((k + m₀) + ℓ)) := orthoLinearEquiv g⁻¹ '' K1
    have hKg_comp : IsCompact K_g := hK1_comp.image (orthoLinearEquiv g⁻¹).continuous
    have hKg_H_ae : ∀ᵐ z ∂(volume : Measure (Euc ℓ)),
        ∀ h₀, h = some h₀ → dimH (sliceBase (k + m₀) ℓ K_g z) ≤ ENNReal.ofReal ((m₀ : ℝ) + h₀) := by
      cases hh_eq : h with
      | none => exact Eventually.of_forall fun _ _ hno => absurd hno (by simp)
      | some h₀ =>
        have hh₀ : 0 ≤ h₀ := hh h₀ hh_eq
        have hdimKg : dimH K_g ≤ ENNReal.ofReal (((m₀ : ℝ) + h₀) + (ℓ : ℝ)) := by
          rw [dimH_isometry_image (orthoLinearEquiv g⁻¹).isometry]
          refine (hK1_H h₀ hh_eq).trans_eq ?_
          congr 1; push_cast; ring
        filter_upwards [ae_dimH_sliceAt_le (k + m₀) ℓ K_g (by positivity) hdimKg] with z hz c hc
        have hceq : c = h₀ := Option.some.inj hc.symm
        subst hceq; rw [dimH_sliceBase]; exact hz
    have hKg_P_ae : ∀ᵐ z ∂(volume : Measure (Euc ℓ)),
        ∀ h₀', h' = some h₀' → dimP (sliceBase (k + m₀) ℓ K_g z) ≤ ENNReal.ofReal ((m₀ : ℝ) + h₀') := by
      cases hh'_eq : h' with
      | none => exact Eventually.of_forall fun _ _ hno => absurd hno (by simp)
      | some h₀' =>
        have hh₀' : 0 ≤ h₀' := hh' h₀' hh'_eq
        have hdimKg : dimP K_g ≤ ENNReal.ofReal (((m₀ : ℝ) + h₀') + (ℓ : ℝ)) := by
          refine (dimP_isometry_image (orthoLinearEquiv g⁻¹).isometry K1).trans ?_
          refine (hK1_P h₀' hh'_eq).trans_eq ?_
          congr 1; push_cast; ring
        filter_upwards [ae_dimP_sliceAt_le (k + m₀) ℓ K_g (by positivity) hdimKg] with z hz c hc
        have hceq : c = h₀' := Option.some.inj hc.symm
        subst hceq; exact (dimP_sliceBase_le (k + m₀) ℓ K_g z).trans hz
    filter_upwards [hKg_H_ae, hKg_P_ae] with z hzH hzP
    have hslice_comp : IsCompact (sliceBase (k + m₀) ℓ K_g z) := isCompact_sliceBase hKg_comp z
    have he_m0 : k + m₀ = m₀ + k := add_comm k m₀
    let K_sl : Set (Euc (m₀ + k)) := eucCongr he_m0 '' sliceBase (k + m₀) ℓ K_g z
    have hcaps_sl : SatisfiesSizeCaps m₀ k h h' K_sl :=
      ⟨eucCongr_isCompact he_m0 hslice_comp,
        fun h₀ hh₀ => by rw [eucCongr_dimH]; exact hzH h₀ hh₀,
        fun h₀' hh₀' => by rw [eucCongr_dimP]; exact hzP h₀' hh₀'⟩
    have hbase_sl := (eucCongr_aeGrassmann he_m0 k).mp (hbase K_sl hcaps_sl)
    filter_upwards [hbase_sl] with h_a hh_a
    intro hbad
    change ENNReal.ofReal ((m₀ : ℝ) + d) < dimH {x ∈ K1 |
      x ∈ good (applyOrtho (g * blockDiagOrtho h_a 1) (stdSubspace ((k + m₀) + ℓ) k)) K1 ∧
      projRight (k + m₀) ℓ (orthoLinearEquiv (g * blockDiagOrtho h_a 1)⁻¹ x) = z} at hbad
    rw [hgood_slice_blockLeft K1 g h_a z] at hbad
    have hh_a' : dimH (good (applyOrtho h_a (stdSubspace (k + m₀) k))
        (sliceBase (k + m₀) ℓ K_g z)) ≤ ENNReal.ofReal ((m₀ : ℝ) + d) := by
      have h1 := hgood_congr he_m0 (applyOrtho h_a (stdSubspace (k + m₀) k)) (sliceBase (k + m₀) ℓ K_g z)
      have hh_a2 : dimH (good ((applyOrtho h_a (stdSubspace (k + m₀) k)).map
          (eucCongr he_m0).toLinearMap) (eucCongr he_m0 '' sliceBase (k + m₀) ℓ K_g z)) ≤
          ENNReal.ofReal ((m₀ : ℝ) + d) := hh_a
      rw [h1, eucCongr_dimH] at hh_a2
      exact hh_a2
    exact not_lt_of_ge hh_a' hbad
  have he2 : k + (m₀ + ℓ) = (k + m₀) + ℓ := (add_assoc k m₀ ℓ).symm
  have hgoal_k : aeGrassmann (k + (m₀ + ℓ)) k
      (fun V => dimH (good (V.map (eucCongr he2).toLinearMap) K1) ≤
        ENNReal.ofReal (((m₀ + ℓ : ℕ) : ℝ) + d)) := by
    have hdis2 : ∀ᵐ g ∂(orthoHaar (k + (m₀ + ℓ))),
        ∀ᵐ h_o ∂(orthoHaar (m₀ + ℓ)),
        ∀ᵐ z ∂(volume : Measure (Euc ℓ)),
          ENNReal.ofReal ((m₀ : ℝ) + d) ≥
            dimH {x ∈ eucCongr he2.symm '' K1 |
              x ∈ good (applyOrtho (g * blockDiagOrtho 1 h_o) (stdSubspace (k + (m₀ + ℓ)) k))
                (eucCongr he2.symm '' K1) ∧
              projRight (k + m₀) ℓ
                (eucCongr he2 (orthoLinearEquiv (g * blockDiagOrtho 1 h_o)⁻¹ x)) = z} := by
      have htransfer : ∀ {n₁ n₂ : ℕ} (he : n₁ = n₂)
          (S : Set (OrthoGroup n₂ × Euc ℓ)),
          ((orthoHaar n₂).prod (volume : Measure (Euc ℓ))) S = 0 →
          ((orthoHaar n₁).prod (volume : Measure (Euc ℓ)))
            {p : OrthoGroup n₁ × Euc ℓ | (he ▸ p.1, p.2) ∈ S} = 0 := by
        intro n₁ n₂ he S hS; subst he; exact hS
      let Bad2 : Set (OrthoGroup (k + (m₀ + ℓ)) × Euc ℓ) :=
        {p | (he2 ▸ p.1, p.2) ∈ Bad1}
      have hBad2_zero : ((orthoHaar (k + (m₀ + ℓ))).prod (volume : Measure (Euc ℓ))) Bad2 = 0 :=
        htransfer he2 Bad1 hBad1_zero
      filter_upwards [ae_right_blockRight_of_prod_eq_zero hBad2_zero] with g hg
      filter_upwards [hg] with h_o hh_o
      filter_upwards [hh_o] with z hz
      have hnot : ¬ (he2 ▸ (g * blockDiagOrtho 1 h_o), z) ∈ Bad1 := hz
      have hle : dimH {x ∈ K1 | (he2 ▸ (g * blockDiagOrtho 1 h_o), x) ∈ G1 ∧
          projRight (k + m₀) ℓ (orthoLinearEquiv (he2 ▸ (g * blockDiagOrtho 1 h_o))⁻¹ x) = z} ≤
          ENNReal.ofReal ((m₀ : ℝ) + d) := not_lt.mp hnot
      have hdim_eq : dimH {x ∈ eucCongr he2.symm '' K1 |
            x ∈ good (applyOrtho (g * blockDiagOrtho 1 h_o) (stdSubspace (k + (m₀ + ℓ)) k))
              (eucCongr he2.symm '' K1) ∧
            projRight (k + m₀) ℓ
              (eucCongr he2 (orthoLinearEquiv (g * blockDiagOrtho 1 h_o)⁻¹ x)) = z} =
          dimH {x ∈ K1 | (he2 ▸ (g * blockDiagOrtho 1 h_o), x) ∈ G1 ∧
            projRight (k + m₀) ℓ (orthoLinearEquiv (he2 ▸ (g * blockDiagOrtho 1 h_o))⁻¹ x) = z} := by
        have hgen : ∀ {n₁ n₂ : ℕ} (he : n₁ = n₂) (K' : Set (Euc n₂))
            (g' : OrthoGroup n₁) (p_fn : Euc n₂ → Euc ℓ),
            dimH {x ∈ eucCongr he.symm '' K' |
              x ∈ good (applyOrtho g' (stdSubspace n₁ k)) (eucCongr he.symm '' K') ∧
              p_fn (eucCongr he (orthoLinearEquiv g'⁻¹ x)) = z} =
            dimH {x ∈ K' | x ∈ good (applyOrtho (he ▸ g') (stdSubspace n₂ k)) K' ∧
              p_fn (orthoLinearEquiv (he ▸ g')⁻¹ x) = z} := by
          intro n₁ n₂ he K' g' p_fn; subst he; simp [eucCongr]
        exact hgen he2 K1 (g * blockDiagOrtho 1 h_o) (projRight (k + m₀) ℓ)
      rw [hdim_eq]; exact hle
    let K2 : Set (Euc (k + (m₀ + ℓ))) := eucCongr he2.symm '' K1
    have hK2_comp : IsCompact K2 := eucCongr_isCompact he2.symm hK1_comp
    have hK1_from_K2 : K1 = eucCongr he2 '' K2 := by
      have : ∀ {n₁ n₂ : ℕ} (he : n₁ = n₂) (S : Set (Euc n₂)),
          S = eucCongr he '' (eucCongr he.symm '' S) := by
        intro n₁ n₂ he S; subst he; simp [eucCongr]
      exact this he2 K1
    filter_upwards [hdis2] with g hg
    have hdim_congr : dimH (good ((applyOrtho g (stdSubspace (k + (m₀ + ℓ)) k)).map
        (eucCongr he2).toLinearMap) K1) =
        dimH (good (applyOrtho g (stdSubspace (k + (m₀ + ℓ)) k)) K2) := by
      rw [hK1_from_K2, hgood_congr he2, eucCongr_dimH]
    rw [hdim_congr]
    by_contra hgt
    push Not at hgt
    let E : Set (Euc (k + (m₀ + ℓ))) := good (applyOrtho g (stdSubspace (k + (m₀ + ℓ)) k)) K2
    have hE_meas : MeasurableSet E := hgood_meas _ hK2_comp
    have hE_sub : E ⊆ K2 := hgood_sub _ K2
    have hex_s : ∃ s : ℝ, (((m₀ + ℓ : ℕ) : ℝ) + d) < s ∧ ENNReal.ofReal s < dimH E := by
      by_cases htop : dimH E = ⊤
      · exact ⟨(((m₀ + ℓ : ℕ) : ℝ) + d) + 1, by linarith, by rw [htop]; exact ENNReal.ofReal_lt_top⟩
      · have hreal : (((m₀ + ℓ : ℕ) : ℝ) + d) < (dimH E).toReal := by
          rw [← ENNReal.toReal_ofReal (show 0 ≤ (((m₀ + ℓ : ℕ) : ℝ) + d) by positivity)]
          exact (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top htop).mpr hgt
        refine ⟨((((m₀ + ℓ : ℕ) : ℝ) + d) + (dimH E).toReal) / 2, by linarith, ?_⟩
        rw [← ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top htop,
          ENNReal.toReal_ofReal (by linarith [show (0 : ℝ) ≤ (((m₀ + ℓ : ℕ) : ℝ) + d) by positivity])]
        linarith
    obtain ⟨s, hs_gt, hs_dim⟩ := hex_s
    have hs_kl : (k : ℝ) + (ℓ : ℝ) < s := by push_cast at hs_gt; linarith
    have hs_nonneg : 0 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) ℓ]
    let E' : Set (Euc (k + (m₀ + ℓ))) := orthoLinearEquiv g⁻¹ '' E
    have hE'_meas : MeasurableSet E' :=
      (orthoLinearEquiv g⁻¹).toHomeomorph.measurableEmbedding.measurableSet_image.mpr hE_meas
    have hE'_dim : ENNReal.ofReal s < dimH E' := by
      rwa [dimH_isometry_image (orthoLinearEquiv g⁻¹).isometry]
    have hE'_bdd : ∃ R : ℝ, 0 < R ∧ E' ⊆ Metric.closedBall 0 R := by
      have hK2'_comp : IsCompact (orthoLinearEquiv g⁻¹ '' K2) :=
        hK2_comp.image (orthoLinearEquiv g⁻¹).continuous
      obtain ⟨R₀, hR₀⟩ := hK2'_comp.isBounded.subset_closedBall (0 : Euc (k + (m₀ + ℓ)))
      refine ⟨max R₀ 1, by positivity, ?_⟩
      exact (Set.image_mono hE_sub).trans (hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _)))
    obtain ⟨R, hR, hE'_R⟩ := hE'_bdd
    obtain ⟨μ, hμ_prob, C, hμE', hμ_ball⟩ := hFrost (k + (m₀ + ℓ)) E' hE'_meas s hs_nonneg hE'_dim
    have hslicing := ae_exists_pos_volume_slice_dimH_ge (m₀ := m₀) hℓ hE'_meas hμE' hR hE'_R hs_kl hμ_ball
    have hboth : ∀ᵐ h_o ∂(orthoHaar (m₀ + ℓ)),
        (∀ᵐ z ∂(volume : Measure (Euc ℓ)),
          ENNReal.ofReal ((m₀ : ℝ) + d) ≥
            dimH {x ∈ K2 | x ∈ good (applyOrtho (g * blockDiagOrtho 1 h_o)
                (stdSubspace (k + (m₀ + ℓ)) k)) K2 ∧
              projRight (k + m₀) ℓ
                (eucCongr he2 (orthoLinearEquiv (g * blockDiagOrtho 1 h_o)⁻¹ x)) = z}) ∧
        (∃ Z : Set (Euc ℓ), MeasurableSet Z ∧ 0 < volume Z ∧
          ∀ z ∈ Z, ENNReal.ofReal (s - (ℓ : ℝ)) ≤ dimH {x' ∈ E' | projSlice k m₀ ℓ h_o x' = z}) :=
      hg.and hslicing
    obtain ⟨h_o, hh_bad, Z, hZ_meas, hZ_pos, hZ_dim⟩ := hboth.exists
    have hz_ex : ∃ z ∈ Z, ENNReal.ofReal ((m₀ : ℝ) + d) ≥
        dimH {x ∈ K2 | x ∈ good (applyOrtho (g * blockDiagOrtho 1 h_o)
            (stdSubspace (k + (m₀ + ℓ)) k)) K2 ∧
          projRight (k + m₀) ℓ
            (eucCongr he2 (orthoLinearEquiv (g * blockDiagOrtho 1 h_o)⁻¹ x)) = z} := by
      by_contra hnone
      push Not at hnone
      have hsub_null : Z ⊆ {z : Euc ℓ | ¬ (ENNReal.ofReal ((m₀ : ℝ) + d) ≥
          dimH {x ∈ K2 | x ∈ good (applyOrtho (g * blockDiagOrtho 1 h_o)
              (stdSubspace (k + (m₀ + ℓ)) k)) K2 ∧
            projRight (k + m₀) ℓ
              (eucCongr he2 (orthoLinearEquiv (g * blockDiagOrtho 1 h_o)⁻¹ x)) = z})} :=
        fun z hz => not_le.mpr (hnone z hz)
      have hZ0 : volume Z = 0 := measure_mono_null hsub_null (ae_iff.mp hh_bad)
      exact (ne_of_gt hZ_pos) hZ0
    obtain ⟨z, hzZ, hz_le⟩ := hz_ex
    have hslice_eq : orthoLinearEquiv g '' {x' ∈ E' | projSlice k m₀ ℓ h_o x' = z} =
        {x ∈ K2 | x ∈ good (applyOrtho (g * blockDiagOrtho 1 h_o)
            (stdSubspace (k + (m₀ + ℓ)) k)) K2 ∧
          projRight (k + m₀) ℓ
            (eucCongr he2 (orthoLinearEquiv (g * blockDiagOrtho 1 h_o)⁻¹ x)) = z} := by
      rw [applyOrtho_mul_blockDiagOrtho_one g h_o]
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, E']
      constructor
      · rintro ⟨x', ⟨⟨u, huE, rfl⟩, hpr⟩, rfl⟩
        have hgu : orthoLinearEquiv g (orthoLinearEquiv g⁻¹ u) = u :=
          (orthoLinearEquiv g).apply_symm_apply u
        rw [hgu]
        refine ⟨hE_sub huE, huE, ?_⟩
        rw [projRight_eucCongr_blockRight]
        exact hpr
      · rintro ⟨_, hxE, hpr⟩
        refine ⟨orthoLinearEquiv g⁻¹ x, ⟨⟨x, hxE, rfl⟩, ?_⟩, (orthoLinearEquiv g).apply_symm_apply x⟩
        rw [← projRight_eucCongr_blockRight]
        exact hpr
    have hdim_ge : ENNReal.ofReal (s - (ℓ : ℝ)) ≤
        dimH {x ∈ K2 | x ∈ good (applyOrtho (g * blockDiagOrtho 1 h_o)
            (stdSubspace (k + (m₀ + ℓ)) k)) K2 ∧
          projRight (k + m₀) ℓ
            (eucCongr he2 (orthoLinearEquiv (g * blockDiagOrtho 1 h_o)⁻¹ x)) = z} := by
      rw [← hslice_eq, dimH_isometry_image (orthoLinearEquiv g).isometry]
      exact hZ_dim z hzZ
    have hlt_s : ENNReal.ofReal ((m₀ : ℝ) + d) < ENNReal.ofReal (s - (ℓ : ℝ)) := by
      rw [ENNReal.ofReal_lt_ofReal_iff (by linarith)]
      push_cast at hs_gt; linarith
    exact not_lt_of_ge (hdim_ge.trans hz_le) hlt_s
  have hgoal_1 := (eucCongr_aeGrassmann he2 k (P := fun V =>
      dimH (good V K1) ≤ ENNReal.ofReal (((m₀ + ℓ : ℕ) : ℝ) + d))).mpr hgoal_k
  have hK_eq : K = eucCongr he1.symm '' K1 := by
    have : ∀ {n₁ n₂ : ℕ} (he : n₁ = n₂) (S : Set (Euc n₁)),
        S = eucCongr he.symm '' (eucCongr he '' S) := by
      intro n₁ n₂ he S; subst he; simp [eucCongr]
    exact this he1 K
  filter_upwards [hgoal_1] with g hg
  have hdim_back : dimH (good ((applyOrtho g (stdSubspace ((k + m₀) + ℓ) k)).map
      (eucCongr he1.symm).toLinearMap) K) =
      dimH (good (applyOrtho g (stdSubspace ((k + m₀) + ℓ) k)) K1) := by
    rw [hK_eq, hgood_congr he1.symm, eucCongr_dimH]
  rw [hdim_back]
  exact hg

/-! ### 4. Case `m < m₀` (Product-cube embedding) -/

/-- If `projLeft a ℓ` is injective on a linear subspace `W ⊆ ℝ^{a+ℓ}`, then there is a global
continuous linear map `L : ℝ^a →ₗ[ℝ] ℝ^{a+ℓ}` inverting `projLeft a ℓ` on `W`. -/
lemma exists_lipschitz_section_of_injOn_projLeft {a ℓ : ℕ}
    (W : Submodule ℝ (Euc (a + ℓ)))
    (hinj : Set.InjOn (projLeft a ℓ) (W : Set (Euc (a + ℓ)))) :
    ∃ (C : ℝ≥0) (L : Euc a →ₗ[ℝ] Euc (a + ℓ)),
      LipschitzWith C L ∧ ∀ w ∈ W, L (projLeft a ℓ w) = w := by
  let f : W →ₗ[ℝ] Euc a := (projLeft a ℓ).comp W.subtype
  have hf_inj : Function.Injective f := fun u v huv =>
    Subtype.ext (hinj u.2 v.2 huv)
  obtain ⟨L_W, hL_W⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf_inj)
  let L : Euc a →ₗ[ℝ] Euc (a + ℓ) := W.subtype.comp L_W
  let Lc : Euc a →L[ℝ] Euc (a + ℓ) := L.toContinuousLinearMap
  refine ⟨‖Lc‖₊, L, Lc.lipschitzWith, fun w hw => ?_⟩
  have h1 : L_W (f ⟨w, hw⟩) = ⟨w, hw⟩ := LinearMap.congr_fun hL_W ⟨w, hw⟩
  exact congrArg Subtype.val h1

/-- Product inclusion for singleton sections when `projLeft (m + k) ℓ` is injective on `W`. -/
lemma prodCube_subset_singletonSections {a ℓ : ℕ} (W : Submodule ℝ (Euc (a + ℓ)))
    (hinj : Set.InjOn (projLeft a ℓ) (W : Set (Euc (a + ℓ)))) (K : Set (Euc a)) :
    prodCube a ℓ (singletonSections (W.map (projLeft a ℓ)) K) ⊆
      singletonSections W (prodCube a ℓ K) := by
  intro p ⟨⟨hpK, hpsec⟩, hpU⟩
  refine ⟨⟨hpK, hpU⟩, ?_⟩
  ext q
  constructor
  · rintro ⟨⟨hqK, _⟩, hqpW⟩
    change q - p ∈ W at hqpW
    have hq_in : projLeft a ℓ q ∈ sectionSet (W.map (projLeft a ℓ)) K (projLeft a ℓ p) := by
      refine ⟨hqK, ?_⟩
      change projLeft a ℓ q - projLeft a ℓ p ∈ W.map (projLeft a ℓ)
      rw [← map_sub]; exact Submodule.mem_map_of_mem hqpW
    have hq_eq : projLeft a ℓ q = projLeft a ℓ p := by
      rw [hpsec] at hq_in; exact Set.mem_singleton_iff.mp hq_in
    have hdiff_zero : projLeft a ℓ (q - p) = 0 := by rw [map_sub, hq_eq, sub_self]
    have hqp0 : q - p = 0 := hinj hqpW W.zero_mem (by rw [hdiff_zero, map_zero])
    exact Set.mem_singleton_iff.mpr (sub_eq_zero.mp hqp0)
  · intro hqp
    rw [Set.mem_singleton_iff.mp hqp]
    exact ⟨⟨hpK, hpU⟩, by simp⟩

/-- Product inclusion for `j`-null sections when `projLeft (m + k) ℓ` is injective on `W`. -/
lemma prodCube_subset_nullSections {a ℓ : ℕ} {j : ℝ} (hj : 0 ≤ j)
    (W : Submodule ℝ (Euc (a + ℓ)))
    (hinj : Set.InjOn (projLeft a ℓ) (W : Set (Euc (a + ℓ)))) (K : Set (Euc a)) :
    prodCube a ℓ (nullSections j (W.map (projLeft a ℓ)) K) ⊆
      nullSections j W (prodCube a ℓ K) := by
  obtain ⟨C, L, hL_lip, hL_inv⟩ := exists_lipschitz_section_of_injOn_projLeft W hinj
  intro p ⟨⟨hpK, hpnull⟩, hpU⟩
  refine ⟨⟨hpK, hpU⟩, ?_⟩
  let φ : Euc a → Euc (a + ℓ) := fun u => p + L (u - projLeft a ℓ p)
  have hφ_lip : LipschitzWith C φ := by
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    change dist (p + L (u - projLeft a ℓ p)) (p + L (v - projLeft a ℓ p)) ≤ C * dist u v
    rw [dist_add_left]
    have h1 := hL_lip.dist_le_mul (u - projLeft a ℓ p) (v - projLeft a ℓ p)
    simpa [dist_sub_right] using h1
  have hsub : sectionSet W (prodCube a ℓ K) p ⊆
      φ '' sectionSet (W.map (projLeft a ℓ)) K (projLeft a ℓ p) := by
    intro q ⟨⟨hqK, _⟩, hqpW⟩
    change q - p ∈ W at hqpW
    refine ⟨projLeft a ℓ q, ⟨hqK, ?_⟩, ?_⟩
    · change projLeft a ℓ q - projLeft a ℓ p ∈ W.map (projLeft a ℓ)
      rw [← map_sub]; exact Submodule.mem_map_of_mem hqpW
    · dsimp [φ]
      rw [← map_sub, hL_inv (q - p) hqpW, add_sub_cancel]
  refine le_antisymm ?_ bot_le
  calc Measure.hausdorffMeasure j (sectionSet W (prodCube a ℓ K) p)
      ≤ Measure.hausdorffMeasure j (φ '' sectionSet (W.map (projLeft a ℓ)) K (projLeft a ℓ p)) :=
        measure_mono hsub
    _ ≤ (C : ℝ≥0∞) ^ j *
          Measure.hausdorffMeasure j (sectionSet (W.map (projLeft a ℓ)) K (projLeft a ℓ p)) :=
        hφ_lip.hausdorffMeasure_image_le hj _
    _ = 0 := by rw [hpnull, mul_zero]

/-- Case `m < m₀`: embedding `K ↦ K × [0, 1]^{m₀ - m}` transfers any bound at `m₀` down to `m`. -/
private theorem codim_reduction_down_core {m m₀ k : ℕ} (hm : m < m₀)
    (hFrost : BorelFrostmanHypothesis)
    {d : ℝ} (hd : 0 ≤ d) {h h' : Option ℝ} (hh : NonnegCap h) (hh' : NonnegCap h')
    (good : ∀ {n : ℕ}, Submodule ℝ (Euc n) → Set (Euc n) → Set (Euc n))
    (hgood_meas : ∀ {n : ℕ} (V : Submodule ℝ (Euc n)) {K : Set (Euc n)},
      IsCompact K → MeasurableSet (good V K))
    (hgood_congr : ∀ {n₁ n₂ : ℕ} (he : n₁ = n₂) (V : Submodule ℝ (Euc n₁)) (K : Set (Euc n₁)),
      good (V.map (eucCongr he).toLinearMap) (eucCongr he '' K) = eucCongr he '' good V K)
    (hgood_prod : ∀ (W : Submodule ℝ (Euc (m + k + (m₀ - m)))) (K : Set (Euc (m + k))),
      Set.InjOn (projLeft (m + k) (m₀ - m)) (W : Set (Euc (m + k + (m₀ - m)))) →
      prodCube (m + k) (m₀ - m) (good (W.map (projLeft (m + k) (m₀ - m))) K) ⊆
        good W (prodCube (m + k) (m₀ - m) K))
    (hbase : ∀ K : Set (Euc (m₀ + k)), SatisfiesSizeCaps m₀ k h h' K →
      aeGrassmann (m₀ + k) k (fun V => dimH (good V K) ≤ ENNReal.ofReal ((m₀ : ℝ) + d))) :
    ∀ K : Set (Euc (m + k)), SatisfiesSizeCaps m k h h' K →
      aeGrassmann (m + k) k (fun V => dimH (good V K) ≤ ENNReal.ofReal ((m : ℝ) + d)) := by
  intro K ⟨hK_comp, hK_H, hK_P⟩
  set ℓ : ℕ := m₀ - m
  have hm₀_eq : m + ℓ = m₀ := by omega
  have he : m + k + ℓ = m₀ + k := by omega
  let K_up : Set (Euc (m + k + ℓ)) := prodCube (m + k) ℓ K
  have hKup_comp : IsCompact K_up := isCompact_prodCube hK_comp
  let K_m0 : Set (Euc (m₀ + k)) := eucCongr he '' K_up
  have hcaps : SatisfiesSizeCaps m₀ k h h' K_m0 := by
    refine ⟨eucCongr_isCompact he hKup_comp, fun h₀ hh₀ => ?_, fun h₀' hh₀' => ?_⟩
    · rw [eucCongr_dimH]
      have hh₀_nn : 0 ≤ h₀ := hh h₀ hh₀
      calc dimH K_up ≤ dimH K + (ℓ : ℝ≥0∞) := dimH_prodCube_le (m + k) ℓ K
        _ ≤ ENNReal.ofReal ((m : ℝ) + h₀) + ENNReal.ofReal (ℓ : ℝ) := by
            rw [ENNReal.ofReal_natCast]; gcongr; exact hK_H h₀ hh₀
        _ = ENNReal.ofReal ((m₀ : ℝ) + h₀) := by
            rw [← ENNReal.ofReal_add (by positivity) (Nat.cast_nonneg ℓ)]
            congr 1; have : (m : ℝ) + (ℓ : ℝ) = (m₀ : ℝ) := by exact_mod_cast hm₀_eq
            linarith
    · rw [eucCongr_dimP]
      have hh₀'_nn : 0 ≤ h₀' := hh' h₀' hh₀'
      calc dimP K_up ≤ dimP K + (ℓ : ℝ≥0∞) := dimP_prodCube_le (m + k) ℓ K
        _ ≤ ENNReal.ofReal ((m : ℝ) + h₀') + ENNReal.ofReal (ℓ : ℝ) := by
            rw [ENNReal.ofReal_natCast]; gcongr; exact hK_P h₀' hh₀'
        _ = ENNReal.ofReal ((m₀ : ℝ) + h₀') := by
            rw [← ENNReal.ofReal_add (by positivity) (Nat.cast_nonneg ℓ)]
            congr 1; have : (m : ℝ) + (ℓ : ℝ) = (m₀ : ℝ) := by exact_mod_cast hm₀_eq
            linarith
  have hup := (eucCongr_aeGrassmann he k).mp (hbase K_m0 hcaps)
  refine aeGrassmann_of_aeGrassmann_add_right hup fun W hinj hW => ?_
  rw [hgood_congr he, eucCongr_dimH] at hW
  by_cases hne : (good (W.map (projLeft (m + k) ℓ)) K).Nonempty
  · have hsub := hgood_prod W K hinj
    have hsum_le : dimH (good (W.map (projLeft (m + k) ℓ)) K) + (ℓ : ℝ≥0∞) ≤
        ENNReal.ofReal ((m : ℝ) + d) + (ℓ : ℝ≥0∞) := by
      calc dimH (good (W.map (projLeft (m + k) ℓ)) K) + (ℓ : ℝ≥0∞)
          ≤ dimH (prodCube (m + k) ℓ (good (W.map (projLeft (m + k) ℓ)) K)) :=
            dimH_prodCube_ge hFrost (m + k) ℓ (hgood_meas _ hK_comp) hne
        _ ≤ dimH (good W K_up) := dimH_mono hsub
        _ ≤ ENNReal.ofReal ((m₀ : ℝ) + d) := hW
        _ = ENNReal.ofReal ((m : ℝ) + d) + (ℓ : ℝ≥0∞) := by
            rw [← ENNReal.ofReal_natCast ℓ, ← ENNReal.ofReal_add (by positivity) (Nat.cast_nonneg ℓ)]
            congr 1; have : (m : ℝ) + (ℓ : ℝ) = (m₀ : ℝ) := by exact_mod_cast hm₀_eq
            linarith
    exact (ENNReal.add_le_add_iff_right (ENNReal.natCast_ne_top ℓ)).mp hsum_le
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, dimH_empty]
    exact bot_le

/-! ### 5. Plane-dimension descent (`k < k'` at fixed codimension `m`) -/

lemma sectionSet_embedLeft_image {a r : ℕ} (W : Submodule ℝ (Euc (a + r)))
    (K : Set (Euc a)) (x : Euc a) :
    sectionSet W (embedLeft a r '' K) (embedLeft a r x) =
      embedLeft a r '' sectionSet (W.comap (embedLeft a r).toLinearMap) K x := by
  ext y
  constructor
  · rintro ⟨⟨u, huK, rfl⟩, hsub⟩
    change embedLeft a r u - embedLeft a r x ∈ W at hsub
    rw [← map_sub] at hsub
    exact ⟨u, ⟨huK, hsub⟩, rfl⟩
  · rintro ⟨u, ⟨huK, hsub⟩, rfl⟩
    refine ⟨⟨u, huK, rfl⟩, ?_⟩
    change embedLeft a r u - embedLeft a r x ∈ W
    rw [← map_sub]; exact hsub

lemma singletonSections_embedLeft_image {a r : ℕ} (W : Submodule ℝ (Euc (a + r)))
    (K : Set (Euc a)) :
    singletonSections W (embedLeft a r '' K) =
      embedLeft a r '' singletonSections (W.comap (embedLeft a r).toLinearMap) K := by
  ext y
  constructor
  · rintro ⟨⟨x, hxK, rfl⟩, hsec⟩
    refine ⟨x, ⟨hxK, ?_⟩, rfl⟩
    rw [sectionSet_embedLeft_image] at hsec
    ext u
    constructor
    · intro hu
      have h1 : embedLeft a r u ∈ ({embedLeft a r x} : Set (Euc (a + r))) := hsec ▸ ⟨u, hu, rfl⟩
      exact (embedLeft a r).injective (Set.mem_singleton_iff.mp h1)
    · intro hu
      rw [Set.mem_singleton_iff.mp hu]; exact ⟨hxK, by simp⟩
  · rintro ⟨x, ⟨hxK, hsec⟩, rfl⟩
    refine ⟨⟨x, hxK, rfl⟩, ?_⟩
    rw [sectionSet_embedLeft_image, hsec, Set.image_singleton]

lemma nullSections_embedLeft_image {a r : ℕ} {j : ℝ} (hj : 0 ≤ j)
    (W : Submodule ℝ (Euc (a + r))) (K : Set (Euc a)) :
    nullSections j W (embedLeft a r '' K) =
      embedLeft a r '' nullSections j (W.comap (embedLeft a r).toLinearMap) K := by
  ext y
  constructor
  · rintro ⟨⟨x, hxK, rfl⟩, hsec⟩
    refine ⟨x, ⟨hxK, ?_⟩, rfl⟩
    rw [sectionSet_embedLeft_image, (embedLeft a r).isometry.hausdorffMeasure_image (Or.inl hj)] at hsec
    exact hsec
  · rintro ⟨x, ⟨hxK, hsec⟩, rfl⟩
    refine ⟨⟨x, hxK, rfl⟩, ?_⟩
    rw [sectionSet_embedLeft_image, (embedLeft a r).isometry.hausdorffMeasure_image (Or.inl hj)]
    exact hsec

private theorem plane_dim_descent_core {m k r : ℕ} {d : ℝ} {h h' : Option ℝ}
    (good : ∀ {n : ℕ}, Submodule ℝ (Euc n) → Set (Euc n) → Set (Euc n))
    (hgood_congr : ∀ {n₁ n₂ : ℕ} (he : n₁ = n₂) (V : Submodule ℝ (Euc n₁)) (K : Set (Euc n₁)),
      good (V.map (eucCongr he).toLinearMap) (eucCongr he '' K) = eucCongr he '' good V K)
    (hgood_embed : ∀ (W : Submodule ℝ (Euc (m + k + r))) (K : Set (Euc (m + k))),
      good W (embedLeft (m + k) r '' K) =
        embedLeft (m + k) r '' good (W.comap (embedLeft (m + k) r).toLinearMap) K)
    (hbase : ∀ K : Set (Euc (m + (k + r))), SatisfiesSizeCaps m (k + r) h h' K →
      aeGrassmann (m + (k + r)) (k + r) (fun V => dimH (good V K) ≤ ENNReal.ofReal ((m : ℝ) + d))) :
    ∀ K : Set (Euc (m + k)), SatisfiesSizeCaps m k h h' K →
      aeGrassmann (m + k) k (fun V => dimH (good V K) ≤ ENNReal.ofReal ((m : ℝ) + d)) := by
  intro K ⟨hK_comp, hK_H, hK_P⟩
  have he : m + k + r = m + (k + r) := add_assoc m k r
  let K_emb : Set (Euc (m + k + r)) := embedLeft (m + k) r '' K
  let K_up : Set (Euc (m + (k + r))) := eucCongr he '' K_emb
  have hcaps : SatisfiesSizeCaps m (k + r) h h' K_up := by
    refine ⟨eucCongr_isCompact he (hK_comp.image (embedLeft (m + k) r).continuous),
      fun h₀ hh₀ => ?_, fun h₀' hh₀' => ?_⟩
    · rw [eucCongr_dimH, dimH_isometry_image (embedLeft (m + k) r).isometry]; exact hK_H h₀ hh₀
    · rw [eucCongr_dimP]
      exact (dimP_isometry_image (embedLeft (m + k) r).isometry K).trans (hK_P h₀' hh₀')
  have hup := (eucCongr_aeGrassmann he (k + r)).mp (hbase K_up hcaps)
  refine aeGrassmann_of_aeGrassmann_larger_plane hup fun W _ hW => ?_
  rw [hgood_congr he, eucCongr_dimH, hgood_embed W K,
    dimH_isometry_image (embedLeft (m + k) r).isometry] at hW
  exact hW

/-! ### 6. Main Theorem 1.4 (`thm:red` / `A2:aj:reduction`) -/

/-- **Theorem 1.4 (Unconditional codimension reduction — singleton-section version).**
Fix integers `k ≥ 2`, `m₀ ≥ 1`, and a real number `d ≥ 0` with `m₀ + d ≥ k`. If at codimension
`m₀` every compact set `K ⊆ ℝ^{m₀ + k}` (with optional nonnegative Hausdorff/packing size caps
`h, h'`) satisfies `dim_H S_V(K) ≤ m₀ + d` for a.e. `V ∈ G(m₀ + k, k)`, then the same bound
holds at every integer codimension `m ≥ 1`. Proved unconditionally from Lean's three standard
axioms via Borel Frostman's Lemma (`borelFrostman`). -/
theorem theorem_1_4_singleton
    {k m₀ : ℕ} (_hk : 2 ≤ k) (_hm₀ : 1 ≤ m₀) {d : ℝ} (hd : 0 ≤ d)
    (hthresh : (k : ℝ) ≤ (m₀ : ℝ) + d)
    {h h' : Option ℝ} (hh : NonnegCap h) (hh' : NonnegCap h')
    (hbase : SingletonBoundAt m₀ k d h h') :
    ∀ m : ℕ, 1 ≤ m → SingletonBoundAt m k d h h' := by
  intro m _hm
  rcases lt_trichotomy m m₀ with hlt | rfl | hgt
  · exact codim_reduction_down_core hlt borelFrostman hd hh hh'
      (fun V K => singletonSections V K)
      (fun V _ hK => measurableSet_singletonSections V hK)
      (fun he V K => eucCongr_singletonSections he V K)
      (fun W K hinj => prodCube_subset_singletonSections W hinj K)
      hbase
  · exact hbase
  · obtain ⟨ℓ, hℓ, rfl⟩ : ∃ ℓ, 0 < ℓ ∧ m = m₀ + ℓ := ⟨m - m₀, by omega, by omega⟩
    exact codim_reduction_up_core hℓ borelFrostman hd hthresh hh hh'
      (fun V K => singletonSections V K)
      (fun _ _ _ hx => hx.1)
      (fun V _ hK => measurableSet_singletonSections V hK)
      (fun n k' _ hK => measurableSet_goodSingletonJoint n k' hK)
      (fun he V K => eucCongr_singletonSections he V K)
      (fun K g h_a z => dimH_slice_blockLeft_singleton (Nat.le_add_right k m₀) K g h_a z)
      hbase

/-- **Theorem 1.4 (Unconditional codimension reduction — `j`-null-section version).**
Identical implication with `S^j_V(K)` in place of `S_V(K)` for any fixed real `0 < j ≤ k`. -/
theorem theorem_1_4_null
    {k m₀ : ℕ} (_hk : 2 ≤ k) (_hm₀ : 1 ≤ m₀) {j d : ℝ} (hj0 : 0 < j) (_hjk : j ≤ (k : ℝ))
    (hd : 0 ≤ d) (hthresh : (k : ℝ) ≤ (m₀ : ℝ) + d)
    {h h' : Option ℝ} (hh : NonnegCap h) (hh' : NonnegCap h')
    (hbase : NullBoundAt m₀ k j d h h') :
    ∀ m : ℕ, 1 ≤ m → NullBoundAt m k j d h h' := by
  intro m _hm
  rcases lt_trichotomy m m₀ with hlt | rfl | hgt
  · exact codim_reduction_down_core hlt borelFrostman hd hh hh'
      (fun V K => nullSections j V K)
      (fun V _ hK => measurableSet_nullSections hj0 V hK)
      (fun he V K => eucCongr_nullSections he j V K)
      (fun W K hinj => prodCube_subset_nullSections (le_of_lt hj0) W hinj K)
      hbase
  · exact hbase
  · obtain ⟨ℓ, hℓ, rfl⟩ : ∃ ℓ, 0 < ℓ ∧ m = m₀ + ℓ := ⟨m - m₀, by omega, by omega⟩
    exact codim_reduction_up_core hℓ borelFrostman hd hthresh hh hh'
      (fun V K => nullSections j V K)
      (fun _ _ _ hx => hx.1)
      (fun V _ hK => measurableSet_nullSections hj0 V hK)
      (fun n k' _ hK => measurableSet_goodNullJoint n k' hj0 hK)
      (fun he V K => eucCongr_nullSections he j V K)
      (fun K g h_a z => dimH_slice_blockLeft_null (Nat.le_add_right k m₀) (le_of_lt hj0) K g h_a z)
      hbase

/-- **Theorem 1.4 (Unbounded sequence of plane dimensions — singleton-section version).**
For fixed `d ≥ 0` and nonnegative ambient-dimension caps `h, h'`, proving the singleton-section
bound at one integer `m₀ = m₀(k) ≥ max 1 (k - d)` along an unbounded sequence of plane dimensions
`k` yields it for all `m ≥ 1` and `k ≥ 2`. -/
theorem theorem_1_4_unbounded_k_singleton
    {d : ℝ} (hd : 0 ≤ d) {h h' : Option ℝ} (hh : NonnegCap h) (hh' : NonnegCap h')
    (hunb : ∀ N : ℕ, ∃ k m₀ : ℕ,
      N ≤ k ∧ 1 ≤ m₀ ∧ (k : ℝ) ≤ (m₀ : ℝ) + d ∧ SingletonBoundAt m₀ k d h h') :
    ∀ m k : ℕ, 1 ≤ m → 2 ≤ k → SingletonBoundAt m k d h h' := by
  intro m k hm hk
  obtain ⟨k', m₀, hk', hm₀, hthresh, hbase⟩ := hunb k
  have hk'_ge2 : 2 ≤ k' := le_trans hk hk'
  have hm_k' : SingletonBoundAt m k' d h h' :=
    theorem_1_4_singleton hk'_ge2 hm₀ hd hthresh hh hh' hbase m hm
  obtain ⟨r, rfl⟩ : ∃ r, k' = k + r := ⟨k' - k, by omega⟩
  exact plane_dim_descent_core
    (fun V K => singletonSections V K)
    (fun he V K => eucCongr_singletonSections he V K)
    (fun W K => singletonSections_embedLeft_image W K)
    hm_k'

/-- **Theorem 1.4 (Unbounded sequence of plane dimensions — `j`-null-section version).**
Identical implication for `S^j_V(K)` across all `m ≥ 1`, `k ≥ 2` with `k ≥ j`. -/
theorem theorem_1_4_unbounded_k_null
    {j d : ℝ} (hj0 : 0 < j) (hd : 0 ≤ d)
    {h h' : Option ℝ} (hh : NonnegCap h) (hh' : NonnegCap h')
    (hunb : ∀ N : ℕ, ∃ k m₀ : ℕ,
      N ≤ k ∧ 1 ≤ m₀ ∧ (k : ℝ) ≤ (m₀ : ℝ) + d ∧ NullBoundAt m₀ k j d h h') :
    ∀ m k : ℕ, 1 ≤ m → 2 ≤ k → j ≤ (k : ℝ) → NullBoundAt m k j d h h' := by
  intro m k hm hk hjk
  obtain ⟨k', m₀, hk', hm₀, hthresh, hbase⟩ := hunb k
  have hk'_ge2 : 2 ≤ k' := le_trans hk hk'
  have hjk' : j ≤ (k' : ℝ) := hjk.trans (by exact_mod_cast hk')
  have hm_k' : NullBoundAt m k' j d h h' :=
    theorem_1_4_null hk'_ge2 hm₀ hj0 hjk' hd hthresh hh hh' hbase m hm
  obtain ⟨r, rfl⟩ : ∃ r, k' = k + r := ⟨k' - k, by omega⟩
  exact plane_dim_descent_core
    (fun V K => nullSections j V K)
    (fun he V K => eucCongr_nullSections he j V K)
    (fun W K => nullSections_embedLeft_image (le_of_lt hj0) W K)
    hm_k'

end NullAffineSections
end
