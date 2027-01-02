-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullAffineSections.ProductAndSlicing
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

namespace NullAffineSections

open MeasureTheory Filter Topology
open scoped ENNReal NNReal Matrix

instance instSecondCountableTopologyOrthoGroup (n : ℕ) :
    SecondCountableTopology (OrthoGroup n) := by
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

/-! ### 1. Block-diagonal orthogonal matrices -/

/-- Block-diagonal matrix `diag(A, B)` on `Fin (a + b)` via `finSumFinEquiv`. -/
def blockDiagMat {a b : ℕ} (A : Matrix (Fin a) (Fin a) ℝ) (B : Matrix (Fin b) (Fin b) ℝ) :
    Matrix (Fin (a + b)) (Fin (a + b)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B)

lemma blockDiagMat_mul {a b : ℕ} (A₁ A₂ : Matrix (Fin a) (Fin a) ℝ)
    (B₁ B₂ : Matrix (Fin b) (Fin b) ℝ) :
    blockDiagMat A₁ B₁ * blockDiagMat A₂ B₂ = blockDiagMat (A₁ * A₂) (B₁ * B₂) := by
  simp only [blockDiagMat, Matrix.reindex_apply]
  rw [Matrix.submatrix_mul_equiv]
  congr 1
  rw [Matrix.fromBlocks_multiply]
  simp

lemma blockDiagMat_transpose {a b : ℕ} (A : Matrix (Fin a) (Fin a) ℝ)
    (B : Matrix (Fin b) (Fin b) ℝ) :
    (blockDiagMat A B)ᵀ = blockDiagMat Aᵀ Bᵀ := by
  simp only [blockDiagMat, Matrix.reindex_apply]
  rw [Matrix.transpose_submatrix, Matrix.fromBlocks_transpose]
  simp

lemma blockDiagMat_one (a b : ℕ) :
    blockDiagMat (1 : Matrix (Fin a) (Fin a) ℝ) (1 : Matrix (Fin b) (Fin b) ℝ) = 1 := by
  simp only [blockDiagMat, Matrix.reindex_apply, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]

/-- Block-diagonal orthogonal matrix `diag(g₁, g₂) ∈ O(a + b)`. -/
def blockDiagOrtho {a b : ℕ} (g₁ : OrthoGroup a) (g₂ : OrthoGroup b) : OrthoGroup (a + b) :=
  ⟨blockDiagMat g₁.1 g₂.1, by
    rw [Matrix.mem_orthogonalGroup_iff]
    rw [blockDiagMat_transpose, blockDiagMat_mul]
    have h₁ : g₁.1 * g₁.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin a) ℝ).mp g₁.2
    have h₂ : g₂.1 * g₂.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin b) ℝ).mp g₂.2
    rw [h₁, h₂, blockDiagMat_one]⟩

lemma blockDiagOrtho_one (a b : ℕ) :
    blockDiagOrtho (1 : OrthoGroup a) (1 : OrthoGroup b) = 1 := by
  apply Subtype.ext
  exact blockDiagMat_one a b

lemma blockDiagOrtho_mul {a b : ℕ} (g₁ h₁ : OrthoGroup a) (g₂ h₂ : OrthoGroup b) :
    blockDiagOrtho g₁ g₂ * blockDiagOrtho h₁ h₂ = blockDiagOrtho (g₁ * h₁) (g₂ * h₂) := by
  apply Subtype.ext
  exact blockDiagMat_mul g₁.1 h₁.1 g₂.1 h₂.1

lemma continuous_blockDiagOrtho (a b : ℕ) :
    Continuous (fun p : OrthoGroup a × OrthoGroup b => blockDiagOrtho p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun i => continuous_pi fun j => ?_
  change Continuous (fun p : OrthoGroup a × OrthoGroup b =>
    (Matrix.fromBlocks p.1.1 0 0 p.2.1) (finSumFinEquiv.symm i) (finSumFinEquiv.symm j))
  rcases finSumFinEquiv.symm i with i₁ | i₂ <;> rcases finSumFinEquiv.symm j with j₁ | j₂
  · change Continuous (fun p : OrthoGroup a × OrthoGroup b => p.1.1 i₁ j₁)
    have h1 : Continuous (fun g : OrthoGroup a => (g : Matrix (Fin a) (Fin a) ℝ)) :=
      continuous_subtypeVal
    exact ((continuous_apply j₁).comp (continuous_apply i₁)).comp
      (h1.comp (continuous_fst : Continuous (fun p : OrthoGroup a × OrthoGroup b => p.1)))
  · change Continuous (fun _ : OrthoGroup a × OrthoGroup b => (0 : ℝ))
    exact continuous_const
  · change Continuous (fun _ : OrthoGroup a × OrthoGroup b => (0 : ℝ))
    exact continuous_const
  · change Continuous (fun p : OrthoGroup a × OrthoGroup b => p.2.1 i₂ j₂)
    have h2 : Continuous (fun g : OrthoGroup b => (g : Matrix (Fin b) (Fin b) ℝ)) :=
      continuous_subtypeVal
    exact ((continuous_apply j₂).comp (continuous_apply i₂)).comp
      (h2.comp (continuous_snd : Continuous (fun p : OrthoGroup a × OrthoGroup b => p.2)))

lemma finSumFinEquiv_symm_castAdd' {a b : ℕ} (i : Fin a) :
    finSumFinEquiv.symm (Fin.castAdd b i) = Sum.inl i := by
  rw [← finSumFinEquiv_apply_left (m := a) (n := b) i, Equiv.symm_apply_apply]

lemma finSumFinEquiv_symm_natAdd' {a b : ℕ} (j : Fin b) :
    finSumFinEquiv.symm (Fin.natAdd a j) = Sum.inr j := by
  rw [← finSumFinEquiv_apply_right (m := a) (n := b) j, Equiv.symm_apply_apply]

lemma orthoLinearEquiv_mul {n : ℕ} (g h : OrthoGroup n) (x : Euc n) :
    orthoLinearEquiv (g * h) x = orthoLinearEquiv g (orthoLinearEquiv h x) := by
  ext i
  simp [orthoLinearEquiv, orthoMulVec, Matrix.mulVec_mulVec]

lemma orthoLinearEquiv_one {n : ℕ} (x : Euc n) :
    orthoLinearEquiv (1 : OrthoGroup n) x = x := by
  ext i
  simp [orthoLinearEquiv, orthoMulVec]

lemma orthoLinearEquiv_inv {n : ℕ} (g : OrthoGroup n) (x : Euc n) :
    orthoLinearEquiv g⁻¹ x = (orthoLinearEquiv g).symm x := rfl

lemma applyOrtho_mul {n : ℕ} (g h : OrthoGroup n) (V : Submodule ℝ (Euc n)) :
    applyOrtho (g * h) V = applyOrtho g (applyOrtho h V) := by
  ext x
  simp only [applyOrtho, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨orthoLinearEquiv h y, ⟨y, hy, rfl⟩, (orthoLinearEquiv_mul g h y).symm⟩
  · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, orthoLinearEquiv_mul g h y⟩

lemma orthoLinearEquiv_blockDiagOrtho_joinVec {a b : ℕ} (g₁ : OrthoGroup a) (g₂ : OrthoGroup b)
    (x : Euc a) (y : Euc b) :
    orthoLinearEquiv (blockDiagOrtho g₁ g₂) (joinVec a b x y) =
      joinVec a b (orthoLinearEquiv g₁ x) (orthoLinearEquiv g₂ y) := by
  ext k
  change (blockDiagMat g₁.1 g₂.1 *ᵥ (joinVec a b x y).ofLp) k = _
  rw [Matrix.mulVec, dotProduct]
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · rw [Fin.sum_univ_add]
    have h1 : ∑ i' : Fin a, blockDiagMat g₁.1 g₂.1 (Fin.castAdd b i) (Fin.castAdd b i') *
        (joinVec a b x y).ofLp (Fin.castAdd b i') =
        ∑ i' : Fin a, g₁.1 i i' * x.ofLp i' := by
      refine Finset.sum_congr rfl fun i' _ => ?_
      simp [blockDiagMat, joinVec]
    have h2 : ∑ j' : Fin b, blockDiagMat g₁.1 g₂.1 (Fin.castAdd b i) (Fin.natAdd a j') *
        (joinVec a b x y).ofLp (Fin.natAdd a j') = 0 := by
      refine Finset.sum_eq_zero fun j' _ => ?_
      simp [blockDiagMat]
    rw [h1, h2, add_zero]
    simp [joinVec, orthoLinearEquiv, orthoMulVec, Matrix.mulVec, dotProduct]
  · rw [Fin.sum_univ_add]
    have h1 : ∑ i' : Fin a, blockDiagMat g₁.1 g₂.1 (Fin.natAdd a j) (Fin.castAdd b i') *
        (joinVec a b x y).ofLp (Fin.castAdd b i') = 0 := by
      refine Finset.sum_eq_zero fun i' _ => ?_
      simp [blockDiagMat]
    have h2 : ∑ j' : Fin b, blockDiagMat g₁.1 g₂.1 (Fin.natAdd a j) (Fin.natAdd a j') *
        (joinVec a b x y).ofLp (Fin.natAdd a j') =
        ∑ j' : Fin b, g₂.1 j j' * y.ofLp j' := by
      refine Finset.sum_congr rfl fun j' _ => ?_
      simp [blockDiagMat, joinVec]
    rw [h1, h2, zero_add]
    simp [joinVec, orthoLinearEquiv, orthoMulVec, Matrix.mulVec, dotProduct]

lemma projLeft_orthoLinearEquiv_blockDiagOrtho {a b : ℕ} (g₁ : OrthoGroup a) (g₂ : OrthoGroup b)
    (z : Euc (a + b)) :
    projLeft a b (orthoLinearEquiv (blockDiagOrtho g₁ g₂) z) =
      orthoLinearEquiv g₁ (projLeft a b z) := by
  have hz : z = joinVec a b (projLeft a b z) (projRight a b z) := (joinVec_proj a b z).symm
  conv_lhs => rw [hz, orthoLinearEquiv_blockDiagOrtho_joinVec, projLeft_joinVec]

lemma projRight_orthoLinearEquiv_blockDiagOrtho {a b : ℕ} (g₁ : OrthoGroup a) (g₂ : OrthoGroup b)
    (z : Euc (a + b)) :
    projRight a b (orthoLinearEquiv (blockDiagOrtho g₁ g₂) z) =
      orthoLinearEquiv g₂ (projRight a b z) := by
  have hz : z = joinVec a b (projLeft a b z) (projRight a b z) := (joinVec_proj a b z).symm
  conv_lhs => rw [hz, orthoLinearEquiv_blockDiagOrtho_joinVec, projRight_joinVec]

lemma orthoLinearEquiv_blockDiagOrtho_embedLeft {a b : ℕ} (g₁ : OrthoGroup a) (g₂ : OrthoGroup b)
    (x : Euc a) :
    orthoLinearEquiv (blockDiagOrtho g₁ g₂) (embedLeft a b x) =
      embedLeft a b (orthoLinearEquiv g₁ x) := by
  change orthoLinearEquiv (blockDiagOrtho g₁ g₂) (joinVec a b x 0) =
    joinVec a b (orthoLinearEquiv g₁ x) 0
  rw [orthoLinearEquiv_blockDiagOrtho_joinVec, map_zero]

lemma stdSubspace_eq_map_embedLeft {a b k : ℕ} (hk : k ≤ a) :
    stdSubspace (a + b) k = (stdSubspace a k).map (embedLeft a b).toLinearMap := by
  ext z
  simp only [Submodule.mem_map, stdSubspace, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
  constructor
  · intro hz
    refine ⟨projLeft a b z, fun i hi => hz (Fin.castAdd b i) (by simpa using hi), ?_⟩
    change joinVec a b (projLeft a b z) 0 = z
    ext idx
    refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
    · simp [joinVec, projLeft]
    · simp only [joinVec, Fin.addCases_right, PiLp.zero_apply]
      symm
      exact hz (Fin.natAdd a j) (by simp; omega)
  · rintro ⟨x, hx, rfl⟩ idx hidx
    refine Fin.addCases (fun i => ?_) (fun j => ?_) idx hidx
    · intro hi
      change (joinVec a b x 0) (Fin.castAdd b i) = 0
      simp only [joinVec, Fin.addCases_left]
      exact hx i (by simpa using hi)
    · intro _
      change (joinVec a b x 0) (Fin.natAdd a j) = 0
      simp [joinVec]

lemma applyOrtho_blockDiagOrtho_stdSubspace_of_le {a b k : ℕ} (hk : k ≤ a)
    (g₁ : OrthoGroup a) (g₂ : OrthoGroup b) :
    applyOrtho (blockDiagOrtho g₁ g₂) (stdSubspace (a + b) k) =
      (applyOrtho g₁ (stdSubspace a k)).map (embedLeft a b).toLinearMap := by
  rw [stdSubspace_eq_map_embedLeft hk]
  ext z
  simp only [applyOrtho, Submodule.mem_map]
  constructor
  · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨orthoLinearEquiv g₁ x, ⟨x, hx, rfl⟩,
      (orthoLinearEquiv_blockDiagOrtho_embedLeft g₁ g₂ x).symm⟩
  · rintro ⟨w, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨embedLeft a b x, ⟨x, hx, rfl⟩,
      orthoLinearEquiv_blockDiagOrtho_embedLeft g₁ g₂ x⟩

lemma applyOrtho_blockDiagOrtho_one_stdSubspace (k m : ℕ) (h : OrthoGroup m) :
    applyOrtho (blockDiagOrtho (1 : OrthoGroup k) h) (stdSubspace (k + m) k) =
      stdSubspace (k + m) k := by
  rw [applyOrtho_blockDiagOrtho_stdSubspace_of_le le_rfl, stdSubspace_eq_map_embedLeft le_rfl]
  congr 1
  ext x
  simp only [applyOrtho, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [orthoLinearEquiv_one] using hy
  · intro hx
    exact ⟨x, hx, orthoLinearEquiv_one x⟩

/-! ### 2. Orthonormal bases and `OrthoGroup` transitivity -/

/-- Build an orthogonal matrix `Q ∈ O(n)` whose columns are an orthonormal basis `b`. -/
noncomputable def orthoOfOrthonormalBasis {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ (Euc n)) :
    OrthoGroup n :=
  ⟨Matrix.of fun i j => b j i, by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    have hinner : inner ℝ (b j₁) (b j₂) = if j₁ = j₂ then (1 : ℝ) else 0 := by
      have h := b.orthonormal.2
      by_cases heq : j₁ = j₂
      · subst heq
        simp [b.orthonormal.1 j₁]
      · simp [heq, h heq]
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
    simpa [dotProduct, mul_comm] using hinner⟩

lemma single_apply_euc {n : ℕ} (j i : Fin n) (c : ℝ) :
    (EuclideanSpace.single j c : Euc n) i = if i = j then c else 0 := by
  simp [EuclideanSpace.single]

lemma orthoLinearEquiv_orthoOfOrthonormalBasis_single {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (Euc n)) (j : Fin n) :
    orthoLinearEquiv (orthoOfOrthonormalBasis b) (EuclideanSpace.single j (1 : ℝ)) = b j := by
  ext i
  change (Matrix.of (fun r c => b c r) *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp) i = b j i
  rw [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single j]
  · have h1 : (EuclideanSpace.single j (1 : ℝ) : Euc n) j = 1 := by
      rw [single_apply_euc]; simp
    change b j i * (EuclideanSpace.single j (1 : ℝ) : Euc n) j = b j i
    rw [h1, mul_one]
  · intro c _ hcj
    have h0 : (EuclideanSpace.single j (1 : ℝ) : Euc n) c = 0 := by
      rw [single_apply_euc, ite_eq_right_iff]; exact fun h => absurd h hcj
    change b c i * (EuclideanSpace.single j (1 : ℝ) : Euc n) c = 0
    rw [h0, mul_zero]
  · intro h; exact absurd (Finset.mem_univ j) h

lemma stdSubspace_eq_span_single {n k : ℕ} (hk : k ≤ n) :
    stdSubspace n k = Submodule.span ℝ (Set.range fun j : Fin k =>
      EuclideanSpace.single (Fin.castLE hk j) (1 : ℝ)) := by
  apply le_antisymm
  · intro x hx
    have hsum : x = ∑ j : Fin k, x (Fin.castLE hk j) •
        EuclideanSpace.single (Fin.castLE hk j) (1 : ℝ) := by
      ext i
      change x i = (EuclideanSpace.proj i) (∑ j : Fin k, x (Fin.castLE hk j) •
        EuclideanSpace.single (Fin.castLE hk j) (1 : ℝ))
      rw [map_sum]
      by_cases hi : i.1 < k
      · rw [Finset.sum_eq_single ⟨i.1, hi⟩]
        · have heq : Fin.castLE hk ⟨i.1, hi⟩ = i := Fin.ext rfl
          simp [heq]
        · intro j _ hji
          have hne : i ≠ Fin.castLE hk j := by
            intro h
            apply hji
            exact Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val h.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [hx i (not_lt.mp hi)]
        symm
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne : i ≠ Fin.castLE hk j := by
          intro h
          have : i.1 = j.1 := congrArg Fin.val h
          omega
        simp [hne]
    rw [hsum]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩ i hi
    have hne : i ≠ Fin.castLE hk j := by
      intro h
      have : i.1 = j.1 := congrArg Fin.val h
      omega
    change (EuclideanSpace.single (Fin.castLE hk j) (1 : ℝ) : Euc n) i = 0
    rw [single_apply_euc, ite_eq_right_iff]
    exact fun h => absurd h hne

/-- Any `k`-dimensional subspace `W ⊆ ℝⁿ` is the image of `stdSubspace n k` under some `Q ∈ O(n)`. -/
lemma exists_ortho_apply_stdSubspace {n k : ℕ} (W : Submodule ℝ (Euc n))
    (hW : Module.finrank ℝ W = k) :
    ∃ Q : OrthoGroup n, applyOrtho Q (stdSubspace n k) = W := by
  have hk : k ≤ n := by
    rw [← hW]
    calc Module.finrank ℝ W ≤ Module.finrank ℝ (Euc n) := Submodule.finrank_le W
      _ = n := finrank_euclideanSpace_fin
  let bW : OrthonormalBasis (Fin k) ℝ W :=
    stdOrthonormalBasis ℝ W |>.reindex (Fintype.equivOfCardEq (by simp [hW]))
  let bP : OrthonormalBasis (Fin (n - k)) ℝ Wᗮ :=
    stdOrthonormalBasis ℝ Wᗮ |>.reindex (Fintype.equivOfCardEq (by
      have hsum := Submodule.finrank_add_finrank_orthogonal W
      rw [finrank_euclideanSpace_fin, hW] at hsum
      simp; omega))
  let v : Fin n → Euc n := fun i =>
    if h : i.1 < k then (bW ⟨i.1, h⟩ : Euc n)
    else (bP ⟨i.1 - k, by omega⟩ : Euc n)
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hi : i.1 < k <;> by_cases hj : j.1 < k
    · simp only [v, hi, hj, ↓reduceDIte]
      have h := orthonormal_iff_ite.mp bW.orthonormal ⟨i.1, hi⟩ ⟨j.1, hj⟩
      have hinner : inner ℝ (bW ⟨i.1, hi⟩ : Euc n) (bW ⟨j.1, hj⟩ : Euc n) =
          inner ℝ (bW ⟨i.1, hi⟩) (bW ⟨j.1, hj⟩) := rfl
      rw [hinner, h]
      congr 1; simp [Fin.ext_iff]
    · simp only [v, hi, hj, ↓reduceDIte]
      have hne : i ≠ j := fun h => hj (h ▸ hi)
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]
      exact Submodule.inner_right_of_mem_orthogonal (bW ⟨i.1, hi⟩).2 (bP ⟨j.1 - k, by omega⟩).2
    · simp only [v, hi, hj, ↓reduceDIte]
      have hne : i ≠ j := fun h => hi (h ▸ hj)
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]
      exact Submodule.inner_left_of_mem_orthogonal (bW ⟨j.1, hj⟩).2 (bP ⟨i.1 - k, by omega⟩).2
    · simp only [v, hi, hj, ↓reduceDIte]
      have h := orthonormal_iff_ite.mp bP.orthonormal ⟨i.1 - k, by omega⟩ ⟨j.1 - k, by omega⟩
      have hinner : inner ℝ (bP ⟨i.1 - k, by omega⟩ : Euc n) (bP ⟨j.1 - k, by omega⟩ : Euc n) =
          inner ℝ (bP ⟨i.1 - k, by omega⟩) (bP ⟨j.1 - k, by omega⟩) := rfl
      rw [hinner, h]
      congr 1; simp [Fin.ext_iff]; omega
  let b : OrthonormalBasis (Fin n) ℝ (Euc n) :=
    OrthonormalBasis.mkOfOrthogonalEqBot hv_ortho (by
      rw [Submodule.eq_bot_iff]
      intro x hx
      have hxW : x ∈ Wᗮ := by
        rw [Submodule.mem_orthogonal]
        intro w hw
        have hw_eq : w = ∑ j : Fin k, (bW.repr ⟨w, hw⟩ j) • (bW j : Euc n) := by
          have := congrArg Subtype.val (bW.sum_repr ⟨w, hw⟩).symm
          simpa [Submodule.coe_sum, Submodule.coe_smul] using this
        rw [hw_eq, sum_inner]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [inner_smul_left]
        have hvj : v (Fin.castLE hk j) = (bW j : Euc n) := by
          simp [v, j.2]
        have hmem : (bW j : Euc n) ∈ Submodule.span ℝ (Set.range v) := by
          rw [← hvj]; exact Submodule.subset_span ⟨Fin.castLE hk j, rfl⟩
        rw [(Submodule.mem_orthogonal _ _).mp hx _ hmem, mul_zero]
      have hxP : x ∈ Wᗮᗮ := by
        rw [Submodule.mem_orthogonal]
        intro w hw
        have hw_eq : w = ∑ j : Fin (n - k), (bP.repr ⟨w, hw⟩ j) • (bP j : Euc n) := by
          have := congrArg Subtype.val (bP.sum_repr ⟨w, hw⟩).symm
          simpa [Submodule.coe_sum, Submodule.coe_smul] using this
        rw [hw_eq, sum_inner]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [inner_smul_left]
        have hvj : v ⟨k + j.1, by omega⟩ = (bP j : Euc n) := by
          have hnot : ¬ (k + j.1 < k) := by omega
          simp only [v, hnot, ↓reduceDIte]
          have hfin : (⟨k + j.1 - k, by omega⟩ : Fin (n - k)) = j := by
            apply Fin.ext; simp
          rw [hfin]
        have hmem : (bP j : Euc n) ∈ Submodule.span ℝ (Set.range v) := by
          rw [← hvj]; exact Submodule.subset_span ⟨⟨k + j.1, by omega⟩, rfl⟩
        rw [(Submodule.mem_orthogonal _ _).mp hx _ hmem, mul_zero]
      have h0 : inner ℝ x x = 0 := (Submodule.mem_orthogonal _ _).mp hxP x hxW
      exact inner_self_eq_zero.mp h0)
  refine ⟨orthoOfOrthonormalBasis b, ?_⟩
  rw [applyOrtho, stdSubspace_eq_span_single hk, Submodule.map_span]
  have himg : (orthoLinearEquiv (orthoOfOrthonormalBasis b)).toLinearMap ''
      Set.range (fun j : Fin k => EuclideanSpace.single (Fin.castLE hk j) (1 : ℝ)) =
      Set.range (fun j : Fin k => (bW j : Euc n)) := by
    ext y
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    constructor
    · rintro ⟨j, rfl⟩
      refine ⟨j, ?_⟩
      symm
      change orthoLinearEquiv (orthoOfOrthonormalBasis b)
        (EuclideanSpace.single (Fin.castLE hk j) 1) = (bW j : Euc n)
      rw [orthoLinearEquiv_orthoOfOrthonormalBasis_single]
      simp [b, v, j.2]
    · rintro ⟨j, rfl⟩
      refine ⟨j, ?_⟩
      change orthoLinearEquiv (orthoOfOrthonormalBasis b)
        (EuclideanSpace.single (Fin.castLE hk j) 1) = (bW j : Euc n)
      rw [orthoLinearEquiv_orthoOfOrthonormalBasis_single]
      simp [b, v, j.2]
  rw [himg]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact (bW j).2
  · intro w hw
    have hw_eq : w = ∑ j : Fin k, (bW.repr ⟨w, hw⟩ j) • (bW j : Euc n) := by
      have := congrArg Subtype.val (bW.sum_repr ⟨w, hw⟩).symm
      simpa [Submodule.coe_sum, Submodule.coe_smul] using this
    rw [hw_eq]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- `O(n)` acts transitively on the unit sphere of `ℝⁿ`. -/
lemma exists_ortho_map_unit {n : ℕ} {u v : Euc n} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ g : OrthoGroup n, orthoLinearEquiv g u = v := by
  have hn : 1 ≤ n := by
    by_contra h
    have hn0 : n = 0 := by omega
    subst hn0
    have : u = 0 := Subsingleton.elim u 0
    simp [this] at hu
  have hspan_u : Module.finrank ℝ (Submodule.span ℝ ({u} : Set (Euc n))) = 1 :=
    finrank_span_singleton (by intro h; simp [h] at hu)
  have hspan_v : Module.finrank ℝ (Submodule.span ℝ ({v} : Set (Euc n))) = 1 :=
    finrank_span_singleton (by intro h; simp [h] at hv)
  obtain ⟨Qu, hQu⟩ := exists_ortho_apply_stdSubspace (Submodule.span ℝ ({u} : Set (Euc n))) hspan_u
  obtain ⟨Qv, hQv⟩ := exists_ortho_apply_stdSubspace (Submodule.span ℝ ({v} : Set (Euc n))) hspan_v
  let e₀ : Euc n := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have he₀_mem : e₀ ∈ stdSubspace n 1 := by
    intro i hi
    have hne : i ≠ ⟨0, hn⟩ := by
      intro h
      have : i.1 = 0 := congrArg Fin.val h
      omega
    change (EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ) : Euc n) i = 0
    simp [hne]
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hQu_mem : orthoLinearEquiv Qu e₀ ∈ Submodule.span ℝ ({u} : Set (Euc n)) := by
    rw [← hQu]
    exact ⟨e₀, he₀_mem, rfl⟩
  have hQv_mem : orthoLinearEquiv Qv e₀ ∈ Submodule.span ℝ ({v} : Set (Euc n)) := by
    rw [← hQv]
    exact ⟨e₀, he₀_mem, rfl⟩
  rw [Submodule.mem_span_singleton] at hQu_mem hQv_mem
  rcases hQu_mem with ⟨cu, hcu⟩
  rcases hQv_mem with ⟨cv, hcv⟩
  have habs_u : |cu| = 1 := by
    have := congrArg norm hcu
    rw [norm_smul, Real.norm_eq_abs, hu, mul_one, (orthoLinearEquiv Qu).norm_map, he₀_norm] at this
    exact this
  have habs_v : |cv| = 1 := by
    have := congrArg norm hcv
    rw [norm_smul, Real.norm_eq_abs, hv, mul_one, (orthoLinearEquiv Qv).norm_map, he₀_norm] at this
    exact this
  have hsign : cu * cv = 1 ∨ cu * cv = -1 := by
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs_u with h1 | h1 <;>
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs_v with h2 | h2 <;>
    simp [h1, h2]
  rcases hsign with hpos | hneg
  · refine ⟨Qv * Qu⁻¹, ?_⟩
    rw [orthoLinearEquiv_mul]
    have hinv : orthoLinearEquiv Qu⁻¹ u = cu • e₀ := by
      apply (orthoLinearEquiv Qu).injective
      rw [← orthoLinearEquiv_mul, mul_inv_cancel, orthoLinearEquiv_one, map_smul, ← hcu,
        smul_smul]
      have hcu2 : cu * cu = 1 := by nlinarith [sq_abs cu]
      rw [hcu2, one_smul]
    rw [hinv, map_smul, ← hcv, smul_smul, hpos, one_smul]
  · let negI : OrthoGroup n := ⟨-1, by rw [Matrix.mem_orthogonalGroup_iff]; simp⟩
    refine ⟨negI * (Qv * Qu⁻¹), ?_⟩
    rw [orthoLinearEquiv_mul, orthoLinearEquiv_mul]
    have hinv : orthoLinearEquiv Qu⁻¹ u = cu • e₀ := by
      apply (orthoLinearEquiv Qu).injective
      rw [← orthoLinearEquiv_mul, mul_inv_cancel, orthoLinearEquiv_one, map_smul, ← hcu,
        smul_smul]
      have hcu2 : cu * cu = 1 := by nlinarith [sq_abs cu]
      rw [hcu2, one_smul]
    rw [hinv, map_smul, ← hcv, smul_smul, hneg, neg_one_smul]
    ext i
    simp [negI, orthoLinearEquiv, orthoMulVec, Matrix.neg_mulVec, Matrix.one_mulVec]

/-! ### 3. Flag disintegration lemmas on `O(n)` -/

/-- If a `NullMeasurableSet` `S ⊆ O(a + b) × ℝᵇ` misses `(g * diag(h', 1), z)` for every `g`,
a.e. `z`, and `orthoHaar a`-a.e. `h'`, then `((orthoHaar (a + b)).prod volume) S = 0`. -/
lemma orthoHaar_prod_eq_zero_of_ae_right_blockLeft {a b : ℕ}
    {S : Set (OrthoGroup (a + b) × Euc b)}
    (hS : NullMeasurableSet S ((orthoHaar (a + b)).prod (volume : Measure (Euc b))))
    (h_ae : ∀ g : OrthoGroup (a + b),
      ∀ᵐ z ∂(volume : Measure (Euc b)),
      ∀ᵐ h' ∂(orthoHaar a), (g * blockDiagOrtho h' 1, z) ∉ S) :
    ((orthoHaar (a + b)).prod (volume : Measure (Euc b))) S = 0 := by
  let μ : Measure (OrthoGroup (a + b) × Euc b) := (orthoHaar (a + b)).prod volume
  obtain ⟨T, hT_meas, hST⟩ := hS
  have hST_diff : μ (T \ S) = 0 := by
    have h1 : ∀ᵐ p ∂μ, p ∉ T \ S := by
      filter_upwards [hST] with p hp
      intro ⟨hpT, hpS⟩
      exact hpS (hp.mpr hpT)
    have h2 : μ {p | ¬ (p ∉ T \ S)} = 0 := ae_iff.mp h1
    rw [show T \ S = {p | ¬ (p ∉ T \ S)} by ext p; simp]
    exact h2
  let act : OrthoGroup a → (OrthoGroup (a + b) × Euc b) → (OrthoGroup (a + b) × Euc b) :=
    fun h' p => (p.1 * blockDiagOrtho h' 1, p.2)
  have hact_cont : Continuous (fun q : (OrthoGroup (a + b) × Euc b) × OrthoGroup a =>
      act q.2 q.1) := by
    refine Continuous.prodMk ?_ (continuous_snd.comp continuous_fst)
    exact (continuous_fst.comp continuous_fst).mul
      ((continuous_blockDiagOrtho a b).comp (continuous_snd.prodMk continuous_const))
  have hact_meas : Measurable (fun q : (OrthoGroup (a + b) × Euc b) × OrthoGroup a =>
      act q.2 q.1) := hact_cont.measurable
  have hact_mp : ∀ h' : OrthoGroup a, MeasurePreserving (act h') μ μ := by
    intro h'
    have h1 : MeasurePreserving (fun g : OrthoGroup (a + b) => g * blockDiagOrtho h' 1)
        (orthoHaar (a + b)) (orthoHaar (a + b)) :=
      ⟨(continuous_id.mul continuous_const).measurable,
        map_mul_right_eq_self (orthoHaar (a + b)) (blockDiagOrtho h' 1)⟩
    exact h1.prod (MeasurePreserving.id volume)
  let E : Set ((OrthoGroup (a + b) × Euc b) × OrthoGroup a) :=
    {q | act q.2 q.1 ∈ T}
  have hE_meas : MeasurableSet E := hact_meas hT_meas
  have h_lhs : (μ.prod (orthoHaar a)) E = μ T := by
    rw [Measure.prod_apply_symm hE_meas]
    have hslice : ∀ h' : OrthoGroup a, μ ((fun p => (p, h')) ⁻¹' E) = μ T := fun h' =>
      (hact_mp h').measure_preimage hT_meas.nullMeasurableSet
    simp [hslice]
  have h_rhs : (μ.prod (orthoHaar a)) E = 0 := by
    let E_diff : Set ((OrthoGroup (a + b) × Euc b) × OrthoGroup a) :=
      {q | act q.2 q.1 ∈ T \ S}
    have h_diff_zero : (μ.prod (orthoHaar a)) E_diff = 0 := by
      obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hST_diff
      refine measure_mono_null (t := (fun q => act q.2 q.1) ⁻¹' N)
        (fun q hq => hN_sub hq) ?_
      rw [Measure.prod_apply_symm (hact_meas hN_meas)]
      have hslice : ∀ h' : OrthoGroup a,
          μ ((fun p => (p, h')) ⁻¹' ((fun q => act q.2 q.1) ⁻¹' N)) = 0 := by
        intro h'
        change μ (act h' ⁻¹' N) = 0
        rw [(hact_mp h').measure_preimage hN_meas.nullMeasurableSet, hN_zero]
      simp [hslice]
    have h_ae_diff : ∀ᵐ p ∂μ, ∀ᵐ h' ∂(orthoHaar a), act h' p ∉ T \ S := by
      obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null h_diff_zero
      have h1 : ∀ᵐ q ∂(μ.prod (orthoHaar a)), q ∉ N := ae_iff.mpr (by simpa using hN_zero)
      have h2 := Measure.ae_ae_of_ae_prod h1
      filter_upwards [h2] with p hp
      filter_upwards [hp] with h' hh'
      intro hmem
      exact hh' (hN_sub hmem)
    have h_ae_diff_gz : ∀ᵐ g ∂(orthoHaar (a + b)),
        ∀ᵐ z ∂(volume : Measure (Euc b)),
        ∀ᵐ h' ∂(orthoHaar a), act h' (g, z) ∉ T \ S :=
      Measure.ae_ae_of_ae_prod h_ae_diff
    have h_ae_T_gz : ∀ᵐ g ∂(orthoHaar (a + b)),
        ∀ᵐ z ∂(volume : Measure (Euc b)),
        orthoHaar a (Prod.mk (g, z) ⁻¹' E) = 0 := by
      filter_upwards [h_ae_diff_gz] with g hg
      filter_upwards [hg, h_ae g] with z hz_diff hz_S
      have hnot : ∀ᵐ h' ∂(orthoHaar a), h' ∉ Prod.mk (g, z) ⁻¹' E := by
        filter_upwards [hz_diff, hz_S] with h' hh'_diff hh'_S hT
        exact hh'_diff ⟨hT, hh'_S⟩
      have h2 : orthoHaar a {h' | ¬ (h' ∉ Prod.mk (g, z) ⁻¹' E)} = 0 := ae_iff.mp hnot
      rw [show (Prod.mk (g, z) ⁻¹' E) = {h' | ¬ (h' ∉ Prod.mk (g, z) ⁻¹' E)} by ext h'; simp]
      exact h2
    rw [Measure.prod_apply hE_meas,
      MeasureTheory.lintegral_prod _ (measurable_measure_prodMk_left hE_meas).aemeasurable]
    refine (lintegral_eq_zero_iff (by
      exact (measurable_measure_prodMk_left hE_meas).lintegral_prod_right')).mpr ?_
    filter_upwards [h_ae_T_gz] with g hg
    exact (lintegral_eq_zero_iff' ((measurable_measure_prodMk_left hE_meas).comp
      (measurable_const.prodMk measurable_id)).aemeasurable).mpr hg
  rw [measure_congr hST, ← h_lhs, h_rhs]

/-- If `((orthoHaar (k + m)).prod volume) S = 0`, then for `orthoHaar (k + m)`-a.e. `g`,
`orthoHaar m`-a.e. `h`, and `volume`-a.e. `z`, `(g * diag(1, h), z) ∉ S`. -/
lemma ae_right_blockRight_of_prod_eq_zero {k m ℓ : ℕ}
    {S : Set (OrthoGroup (k + m) × Euc ℓ)}
    (hS : ((orthoHaar (k + m)).prod (volume : Measure (Euc ℓ))) S = 0) :
    ∀ᵐ g ∂(orthoHaar (k + m)),
    ∀ᵐ h ∂(orthoHaar m),
    ∀ᵐ z ∂(volume : Measure (Euc ℓ)), (g * blockDiagOrtho 1 h, z) ∉ S := by
  obtain ⟨N, hSN, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hS
  let μ := (orthoHaar (k + m)).prod (volume : Measure (Euc ℓ))
  let E : Set (OrthoGroup (k + m) × (OrthoGroup m × Euc ℓ)) :=
    {q | (q.1 * blockDiagOrtho 1 q.2.1, q.2.2) ∈ N}
  have hE_meas : MeasurableSet E := by
    have hcont : Continuous (fun q : OrthoGroup (k + m) × (OrthoGroup m × Euc ℓ) =>
        (q.1 * blockDiagOrtho 1 q.2.1, q.2.2)) :=
      (continuous_fst.mul ((continuous_blockDiagOrtho k m).comp
        (continuous_const.prodMk (continuous_fst.comp continuous_snd)))).prodMk
        (continuous_snd.comp continuous_snd)
    exact hN_meas.preimage hcont.measurable
  have hE_zero : ((orthoHaar (k + m)).prod ((orthoHaar m).prod (volume : Measure (Euc ℓ)))) E = 0 := by
    let E' : Set (OrthoGroup m × (OrthoGroup (k + m) × Euc ℓ)) :=
      {q | (q.2.1 * blockDiagOrtho 1 q.1, q.2.2) ∈ N}
    have hE'_meas : MeasurableSet E' := by
      have hcont : Continuous (fun q : OrthoGroup m × (OrthoGroup (k + m) × Euc ℓ) =>
          (q.2.1 * blockDiagOrtho 1 q.1, q.2.2)) :=
        ((continuous_fst.comp continuous_snd).mul ((continuous_blockDiagOrtho k m).comp
          (continuous_const.prodMk continuous_fst))).prodMk
          (continuous_snd.comp continuous_snd)
      exact hN_meas.preimage hcont.measurable
    have hE'_zero : ((orthoHaar m).prod μ) E' = 0 := by
      rw [Measure.prod_apply hE'_meas]
      have hslice : ∀ h : OrthoGroup m, μ (Prod.mk h ⁻¹' E') = 0 := by
        intro h
        have h1 : MeasurePreserving (fun g : OrthoGroup (k + m) => g * blockDiagOrtho 1 h)
            (orthoHaar (k + m)) (orthoHaar (k + m)) :=
          ⟨(continuous_id.mul continuous_const).measurable,
            map_mul_right_eq_self (orthoHaar (k + m)) (blockDiagOrtho 1 h)⟩
        have hmp : MeasurePreserving (fun p : OrthoGroup (k + m) × Euc ℓ =>
            (p.1 * blockDiagOrtho 1 h, p.2)) μ μ :=
          h1.prod (MeasurePreserving.id volume)
        rw [show (Prod.mk h ⁻¹' E') =
            (fun p : OrthoGroup (k + m) × Euc ℓ => (p.1 * blockDiagOrtho 1 h, p.2)) ⁻¹' N from rfl,
          hmp.measure_preimage hN_meas.nullMeasurableSet, hN_zero]
      simp [hslice]
    -- Compute directly by Fubini on both sides using lintegral_prod!
    rw [Measure.prod_apply hE_meas]
    -- Actually easier: compare E directly via Measure.prod_apply_symm!
    have h1 : ∫⁻ g : OrthoGroup (k + m),
        ((orthoHaar m).prod (volume : Measure (Euc ℓ))) (Prod.mk g ⁻¹' E) ∂(orthoHaar (k + m)) =
        ∫⁻ h : OrthoGroup m,
        ((orthoHaar (k + m)).prod (volume : Measure (Euc ℓ))) (Prod.mk h ⁻¹' E') ∂(orthoHaar m) := by
      have hL : ∀ g : OrthoGroup (k + m),
          ((orthoHaar m).prod (volume : Measure (Euc ℓ))) (Prod.mk g ⁻¹' E) =
            ∫⁻ h : OrthoGroup m, volume {z : Euc ℓ | (g * blockDiagOrtho 1 h, z) ∈ N}
              ∂(orthoHaar m) := fun g => Measure.prod_apply (hE_meas.preimage measurable_prodMk_left)
      have hR : ∀ h : OrthoGroup m,
          ((orthoHaar (k + m)).prod (volume : Measure (Euc ℓ))) (Prod.mk h ⁻¹' E') =
            ∫⁻ g : OrthoGroup (k + m), volume {z : Euc ℓ | (g * blockDiagOrtho 1 h, z) ∈ N}
              ∂(orthoHaar (k + m)) := fun h => Measure.prod_apply (hE'_meas.preimage measurable_prodMk_left)
      simp_rw [hL, hR]
      refine lintegral_lintegral_swap ?_
      have hE2 : MeasurableSet {p : (OrthoGroup (k + m) × OrthoGroup m) × Euc ℓ |
          (p.1.1 * blockDiagOrtho 1 p.1.2, p.2) ∈ N} := by
        have hcont : Continuous (fun p : (OrthoGroup (k + m) × OrthoGroup m) × Euc ℓ =>
            (p.1.1 * blockDiagOrtho 1 p.1.2, p.2)) :=
          ((continuous_fst.comp continuous_fst).mul ((continuous_blockDiagOrtho k m).comp
            (continuous_const.prodMk (continuous_snd.comp continuous_fst)))).prodMk continuous_snd
        exact hN_meas.preimage hcont.measurable
      exact (measurable_measure_prodMk_left hE2).aemeasurable
    rw [h1, ← Measure.prod_apply hE'_meas, hE'_zero]
  have hae1 : ∀ᵐ q ∂((orthoHaar (k + m)).prod ((orthoHaar m).prod (volume : Measure (Euc ℓ)))),
      q ∉ E := ae_iff.mpr (by simpa using hE_zero)
  have hae2 := Measure.ae_ae_of_ae_prod hae1
  filter_upwards [hae2] with g hg
  have hae3 := Measure.ae_ae_of_ae_prod hg
  filter_upwards [hae3] with h hh
  filter_upwards [hh] with z hz
  intro hmem
  exact hz (hSN hmem)

/-! ### 4. Grassmannian transfer lemmas (Cases `m < m₀` and `k' > k`) -/

/-- Auxiliary left-action Fubini lemma: if `P` holds for `orthoHaar (a + b)`-a.e. `h`, and
`U ⊆ O(a + b)` is open and nonempty, then there exists `h₀ ∈ U` such that
`P (diag(g, 1) * h₀)` holds for `orthoHaar a`-a.e. `g`. -/
lemma exists_mem_open_ae_left_blockDiag {a b : ℕ}
    {P : OrthoGroup (a + b) → Prop} (hP : ∀ᵐ h ∂(orthoHaar (a + b)), P h)
    {U : Set (OrthoGroup (a + b))} (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    ∃ h₀ ∈ U, ∀ᵐ g ∂(orthoHaar a), P (blockDiagOrtho g 1 * h₀) := by
  obtain ⟨N, hPN, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  let E : Set (OrthoGroup a × OrthoGroup (a + b)) := {p | blockDiagOrtho p.1 1 * p.2 ∈ N}
  have hE_meas : MeasurableSet E := by
    have hcont : Continuous (fun p : OrthoGroup a × OrthoGroup (a + b) =>
        blockDiagOrtho p.1 1 * p.2) :=
      ((continuous_blockDiagOrtho a b).comp (continuous_fst.prodMk continuous_const)).mul
        continuous_snd
    exact hN_meas.preimage hcont.measurable
  have hE_zero : ((orthoHaar a).prod (orthoHaar (a + b))) E = 0 := by
    rw [Measure.prod_apply hE_meas]
    have hslice : ∀ g : OrthoGroup a, orthoHaar (a + b) (Prod.mk g ⁻¹' E) = 0 := by
      intro g
      have hmp : MeasurePreserving (fun h : OrthoGroup (a + b) => blockDiagOrtho g 1 * h)
          (orthoHaar (a + b)) (orthoHaar (a + b)) :=
        ⟨(continuous_const.mul continuous_id).measurable,
          map_mul_left_eq_self (orthoHaar (a + b)) (blockDiagOrtho g 1)⟩
      rw [show (Prod.mk g ⁻¹' E) =
          (fun h : OrthoGroup (a + b) => blockDiagOrtho g 1 * h) ⁻¹' N from rfl,
        hmp.measure_preimage hN_meas.nullMeasurableSet, hN_zero]
    simp [hslice]
  have hae : ∀ᵐ h ∂(orthoHaar (a + b)), ∀ᵐ g ∂(orthoHaar a), blockDiagOrtho g 1 * h ∉ N := by
    rw [Measure.prod_apply_symm hE_meas, lintegral_eq_zero_iff
      (measurable_measure_prodMk_right hE_meas)] at hE_zero
    filter_upwards [hE_zero] with h hh
    exact ae_iff.mpr (by simpa [E] using hh)
  have hU_pos : orthoHaar (a + b) U ≠ 0 := by
    have hHaar : Measure.IsHaarMeasure (orthoHaar (a + b)) := by dsimp [orthoHaar]; infer_instance
    exact hU_open.measure_ne_zero (orthoHaar (a + b)) hU_ne
  have hex : ∃ h₀ ∈ U, ∀ᵐ g ∂(orthoHaar a), blockDiagOrtho g 1 * h₀ ∉ N := by
    by_contra hall
    push Not at hall
    have hsub : U ⊆ {h | ¬ ∀ᵐ g ∂(orthoHaar a), blockDiagOrtho g 1 * h ∉ N} := hall
    exact hU_pos (measure_mono_null hsub (ae_iff.mp hae))
  obtain ⟨h₀, hh₀U, hh₀_ae⟩ := hex
  refine ⟨h₀, hh₀U, ?_⟩
  filter_upwards [hh₀_ae] with g hg
  by_contra hnot
  exact hg (hPN hnot)

/-- Projection transfer (`m < m₀`): if a property holds for a.e. `k`-plane in `ℝ^{m+k+ℓ}` and
transfers under injective `projLeft (m + k) ℓ`, then it holds for a.e. `k`-plane in `ℝ^{m+k}`. -/
theorem aeGrassmann_of_aeGrassmann_add_right {m k ℓ : ℕ}
    {P_up : Submodule ℝ (Euc (m + k + ℓ)) → Prop}
    {P_down : Submodule ℝ (Euc (m + k)) → Prop}
    (h_up : aeGrassmann (m + k + ℓ) k P_up)
    (h_transfer : ∀ W : Submodule ℝ (Euc (m + k + ℓ)),
      Set.InjOn (projLeft (m + k) ℓ) (W : Set (Euc (m + k + ℓ))) →
      P_up W → P_down (W.map (projLeft (m + k) ℓ))) :
    aeGrassmann (m + k) k P_down := by
  have hk_le : k ≤ m + k := Nat.le_add_left k m
  have hk_le' : k ≤ m + k + ℓ := le_trans hk_le (Nat.le_add_right _ _)
  let topBlock : OrthoGroup (m + k + ℓ) → Matrix (Fin (m + k)) (Fin k) ℝ :=
    fun h i j => h.1 (Fin.castAdd ℓ i) (Fin.castLE hk_le' j)
  let U : Set (OrthoGroup (m + k + ℓ)) :=
    {h | Matrix.det ((topBlock h)ᵀ * topBlock h) ≠ 0}
  have hU_open : IsOpen U := by
    have hcont_top : Continuous topBlock := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      exact (continuous_apply (Fin.castLE hk_le' j)).comp
        ((continuous_apply (Fin.castAdd ℓ i)).comp continuous_subtypeVal)
    have hcont : Continuous (fun h : OrthoGroup (m + k + ℓ) =>
        Matrix.det ((topBlock h)ᵀ * topBlock h)) :=
      (hcont_top.matrix_transpose.matrix_mul hcont_top).matrix_det
    exact isOpen_ne.preimage hcont
  have h1_mem : (1 : OrthoGroup (m + k + ℓ)) ∈ U := by
    change Matrix.det ((topBlock 1)ᵀ * topBlock 1) ≠ 0
    have hprod : (topBlock 1)ᵀ * topBlock 1 = (1 : Matrix (Fin k) (Fin k) ℝ) := by
      ext j₁ j₂
      rw [Matrix.mul_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (Fin.castLE hk_le j₁)]
      · have h1 : Fin.castAdd ℓ (Fin.castLE hk_le j₁) = Fin.castLE hk_le' j₁ := by
          apply Fin.ext; simp
        change (if Fin.castAdd ℓ (Fin.castLE hk_le j₁) = Fin.castLE hk_le' j₁ then (1 : ℝ) else 0) *
            (if Fin.castAdd ℓ (Fin.castLE hk_le j₁) = Fin.castLE hk_le' j₂ then (1 : ℝ) else 0) =
            if j₁ = j₂ then 1 else 0
        rw [h1, ite_eq_left_iff.mpr (fun h => absurd rfl h), one_mul]
        by_cases hj : j₁ = j₂
        · subst hj; simp
        · have hne : Fin.castLE hk_le' j₁ ≠ Fin.castLE hk_le' j₂ := fun h =>
            hj (Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val h))
          simp [hj, hne]
      · intro i _ hi
        have hne : Fin.castAdd ℓ i ≠ Fin.castLE hk_le' j₁ := by
          intro h
          apply hi
          exact Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val h)
        change (if Fin.castAdd ℓ i = Fin.castLE hk_le' j₁ then (1 : ℝ) else 0) *
            (if Fin.castAdd ℓ i = Fin.castLE hk_le' j₂ then (1 : ℝ) else 0) = 0
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hprod, Matrix.det_one]
    exact one_ne_zero
  obtain ⟨h₀, hh₀U, hh₀_ae⟩ := exists_mem_open_ae_left_blockDiag h_up hU_open ⟨1, h1_mem⟩
  have hinj₀ : Set.InjOn (projLeft (m + k) ℓ)
      (applyOrtho h₀ (stdSubspace (m + k + ℓ) k) : Set (Euc (m + k + ℓ))) := by
    intro x hx y hy hxy
    have hsub_mem : x - y ∈ applyOrtho h₀ (stdSubspace (m + k + ℓ) k) :=
      Submodule.sub_mem _ hx hy
    have hproj0 : projLeft (m + k) ℓ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    rcases hsub_mem with ⟨v, hv, hveq⟩
    have hveq' : orthoLinearEquiv h₀ v = x - y := hveq
    let c : Fin k → ℝ := fun j => v (Fin.castLE hk_le' j)
    have hmul0 : (topBlock h₀) *ᵥ c = 0 := by
      ext i
      have hi0 : (projLeft (m + k) ℓ (orthoLinearEquiv h₀ v)) i = 0 := by
        rw [hveq', hproj0]; rfl
      change (h₀.1 *ᵥ v.ofLp) (Fin.castAdd ℓ i) = 0 at hi0
      change ((topBlock h₀) *ᵥ c) i = 0
      rw [Matrix.mulVec, dotProduct] at hi0 ⊢
      rw [← hi0]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hk_le')))]
      · rw [Finset.sum_image (fun a _ b _ hab => Fin.ext (by simpa [Fin.ext_iff] using hab))]
      · intro idx _ hnot
        have hge : k ≤ idx.1 := by
          by_contra hlt
          push Not at hlt
          exact hnot (Finset.mem_image.mpr ⟨⟨idx.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        change h₀.1 (Fin.castAdd ℓ i) idx * v idx = 0
        rw [hv idx hge, mul_zero]
    have hgram0 : ((topBlock h₀)ᵀ * topBlock h₀) *ᵥ c = 0 := by
      rw [← Matrix.mulVec_mulVec, hmul0, Matrix.mulVec_zero]
    have hc0 : c = 0 := by
      have hunit : IsUnit ((topBlock h₀)ᵀ * topBlock h₀).det := isUnit_iff_ne_zero.mpr hh₀U
      calc c = (1 : Matrix (Fin k) (Fin k) ℝ) *ᵥ c := (Matrix.one_mulVec c).symm
        _ = (((topBlock h₀)ᵀ * topBlock h₀)⁻¹ * ((topBlock h₀)ᵀ * topBlock h₀)) *ᵥ c := by
            rw [Matrix.nonsing_inv_mul _ hunit]
        _ = ((topBlock h₀)ᵀ * topBlock h₀)⁻¹ *ᵥ (((topBlock h₀)ᵀ * topBlock h₀) *ᵥ c) := by
            rw [← Matrix.mulVec_mulVec]
        _ = 0 := by rw [hgram0, Matrix.mulVec_zero]
    have hv0 : v = 0 := by
      ext idx
      by_cases hlt : idx.1 < k
      · have : v idx = c ⟨idx.1, hlt⟩ := rfl
        rw [this, hc0]; rfl
      · exact hv idx (not_lt.mp hlt)
    have : x - y = 0 := by rw [← hveq', hv0, map_zero]
    exact sub_eq_zero.mp this
  let W₀ : Submodule ℝ (Euc (m + k)) :=
    (applyOrtho h₀ (stdSubspace (m + k + ℓ) k)).map (projLeft (m + k) ℓ)
  have hfinrank_std : Module.finrank ℝ (stdSubspace (m + k + ℓ) k) = k := by
    rw [stdSubspace_eq_span_single hk_le']
    have hli : LinearIndependent ℝ (fun j : Fin k =>
        EuclideanSpace.single (Fin.castLE hk_le' j) (1 : ℝ)) := by
      rw [Fintype.linearIndependent_iff]
      intro f hf j
      have := congrArg (EuclideanSpace.proj (Fin.castLE hk_le' j)) hf
      rw [map_sum, map_zero] at this
      rw [Finset.sum_eq_single j] at this
      · simpa [single_apply_euc] using this
      · intro j' _ hj'
        have hne : Fin.castLE hk_le' j ≠ Fin.castLE hk_le' j' := fun h =>
          hj' (Fin.ext (by simpa [Fin.ext_iff] using h.symm))
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hfinrank_W₀ : Module.finrank ℝ W₀ = k := by
    have h1 : Module.finrank ℝ (applyOrtho h₀ (stdSubspace (m + k + ℓ) k)) = k := by
      rw [applyOrtho,
        (Submodule.equivMapOfInjective (orthoLinearEquiv h₀).toLinearMap
          (orthoLinearEquiv h₀).injective _).finrank_eq.symm,
        hfinrank_std]
    have hinj_lin : Function.Injective
        ((projLeft (m + k) ℓ).domRestrict (applyOrtho h₀ (stdSubspace (m + k + ℓ) k))) := by
      intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      exact Subtype.ext (hinj₀ hx hy hxy)
    have hrange : LinearMap.range
        ((projLeft (m + k) ℓ).domRestrict (applyOrtho h₀ (stdSubspace (m + k + ℓ) k))) = W₀ := by
      ext z; simp [W₀, Submodule.mem_map]
    rw [← hrange, LinearMap.finrank_range_of_inj hinj_lin, h1]
  obtain ⟨Q₀, hQ₀⟩ := exists_ortho_apply_stdSubspace W₀ hfinrank_W₀
  have hae_shift : ∀ᵐ g ∂(orthoHaar (m + k)),
      P_down (applyOrtho (g * Q₀) (stdSubspace (m + k) k)) := by
    filter_upwards [hh₀_ae] with g hg
    have hinj_g : Set.InjOn (projLeft (m + k) ℓ)
        (applyOrtho (blockDiagOrtho g 1 * h₀) (stdSubspace (m + k + ℓ) k) : Set _) := by
      intro x hx y hy hxy
      rw [applyOrtho_mul] at hx hy
      rcases hx with ⟨x', hx', rfl⟩
      rcases hy with ⟨y', hy', rfl⟩
      change projLeft (m + k) ℓ (orthoLinearEquiv (blockDiagOrtho g 1) x') =
        projLeft (m + k) ℓ (orthoLinearEquiv (blockDiagOrtho g 1) y') at hxy
      rw [projLeft_orthoLinearEquiv_blockDiagOrtho,
        projLeft_orthoLinearEquiv_blockDiagOrtho] at hxy
      have hxy' := (orthoLinearEquiv g).injective hxy
      rw [hinj₀ hx' hy' hxy']
    have hmap_eq : (applyOrtho (blockDiagOrtho g 1 * h₀) (stdSubspace (m + k + ℓ) k)).map
        (projLeft (m + k) ℓ) = applyOrtho (g * Q₀) (stdSubspace (m + k) k) := by
      rw [applyOrtho_mul, applyOrtho_mul, hQ₀]
      ext z
      simp only [applyOrtho, W₀, Submodule.mem_map]
      constructor
      · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨projLeft (m + k) ℓ y, ⟨y, hy, rfl⟩,
          (projLeft_orthoLinearEquiv_blockDiagOrtho g 1 y).symm⟩
      · rintro ⟨u, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨orthoLinearEquiv (blockDiagOrtho g 1) y, ⟨y, hy, rfl⟩,
          projLeft_orthoLinearEquiv_blockDiagOrtho g 1 y⟩
    rw [← hmap_eq]
    exact h_transfer _ hinj_g hg
  rw [aeGrassmann, ae_iff]
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hae_shift)
  have hmp_inv : MeasurePreserving (fun g : OrthoGroup (m + k) => g * Q₀⁻¹)
      (orthoHaar (m + k)) (orthoHaar (m + k)) :=
    ⟨(continuous_id.mul continuous_const).measurable,
      map_mul_right_eq_self (orthoHaar (m + k)) Q₀⁻¹⟩
  refine measure_mono_null (t := (fun g => g * Q₀⁻¹) ⁻¹' N) ?_ ?_
  · intro g hg
    apply hN_sub
    simpa [mul_assoc] using hg
  · rw [hmp_inv.measure_preimage hN_meas.nullMeasurableSet, hN_zero]

/-- Intersection transfer (`k' = k + r`): if a property holds for a.e. `(k + r)`-plane in
`ℝ^{m + k + r}` and transfers to `k`-dimensional intersections with `ℝ^{m+k} × {0}`, then it
holds for a.e. `k`-plane in `ℝ^{m+k}`. -/
theorem aeGrassmann_of_aeGrassmann_larger_plane {m k r : ℕ}
    {P_up : Submodule ℝ (Euc (m + k + r)) → Prop}
    {P_down : Submodule ℝ (Euc (m + k)) → Prop}
    (h_up : aeGrassmann (m + k + r) (k + r) P_up)
    (h_transfer : ∀ W : Submodule ℝ (Euc (m + k + r)),
      Module.finrank ℝ (W.comap (embedLeft (m + k) r).toLinearMap) = k →
      P_up W → P_down (W.comap (embedLeft (m + k) r).toLinearMap)) :
    aeGrassmann (m + k) k P_down := by
  have hkr_le : k + r ≤ m + k + r := by omega
  let botBlock : OrthoGroup (m + k + r) → Matrix (Fin r) (Fin (k + r)) ℝ :=
    fun h i j => h.1 (Fin.natAdd (m + k) i) (Fin.castLE hkr_le j)
  let U : Set (OrthoGroup (m + k + r)) :=
    {h | Matrix.det (botBlock h * (botBlock h)ᵀ) ≠ 0}
  have hU_open : IsOpen U := by
    have hcont_bot : Continuous botBlock := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      exact (continuous_apply (Fin.castLE hkr_le j)).comp
        ((continuous_apply (Fin.natAdd (m + k) i)).comp continuous_subtypeVal)
    have hcont : Continuous (fun h : OrthoGroup (m + k + r) =>
        Matrix.det (botBlock h * (botBlock h)ᵀ)) :=
      (hcont_bot.matrix_mul hcont_bot.matrix_transpose).matrix_det
    exact isOpen_ne.preimage hcont
  let σ_fun : Fin (m + k + r) → Fin (m + k + r) := fun idx =>
    if h1 : idx.1 < k then idx
    else if h2 : idx.1 < k + r then ⟨idx.1 + m, by omega⟩
    else ⟨idx.1 - r, by omega⟩
  let σ_inv : Fin (m + k + r) → Fin (m + k + r) := fun idx =>
    if h1 : idx.1 < k then idx
    else if h2 : idx.1 < m + k then ⟨idx.1 + r, by omega⟩
    else ⟨idx.1 - m, by omega⟩
  let σ : Equiv.Perm (Fin (m + k + r)) :=
    { toFun := σ_fun
      invFun := σ_inv
      left_inv := fun idx => by
        apply Fin.ext
        dsimp only [σ_fun, σ_inv]
        by_cases h1 : idx.1 < k
        · simp [h1]
        · by_cases h2 : idx.1 < k + r
          · simp only [h1, h2, ↓reduceDIte]
            have h1' : ¬ (idx.1 + m < k) := by omega
            have h2' : ¬ (idx.1 + m < m + k) := by omega
            simp only [h1', h2', ↓reduceDIte]; omega
          · simp only [h1, h2, ↓reduceDIte]
            have h1' : ¬ (idx.1 - r < k) := by omega
            have h2' : idx.1 - r < m + k := by omega
            simp only [h1', h2', ↓reduceDIte]; omega
      right_inv := fun idx => by
        apply Fin.ext
        dsimp only [σ_fun, σ_inv]
        by_cases h1 : idx.1 < k
        · simp [h1]
        · by_cases h2 : idx.1 < m + k
          · simp only [h1, h2, ↓reduceDIte]
            have h1' : ¬ (idx.1 + r < k) := by omega
            have h2' : ¬ (idx.1 + r < k + r) := by omega
            simp only [h1', h2', ↓reduceDIte]; omega
          · simp only [h1, h2, ↓reduceDIte]
            have h1' : ¬ (idx.1 - m < k) := by omega
            have h2' : idx.1 - m < k + r := by omega
            simp only [h1', h2', ↓reduceDIte]; omega }
  let h_perm : OrthoGroup (m + k + r) :=
    ⟨Matrix.of fun i j => if i = σ j then (1 : ℝ) else 0, by
      rw [Matrix.mem_orthogonalGroup_iff]
      ext i₁ i₂
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (σ.symm i₁)]
      · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul]
        by_cases h : i₁ = i₂
        · subst h; simp
        · simp [h, Ne.symm h]
      · intro j _ hj
        have hne : i₁ ≠ σ j := fun h => hj (by rw [h, Equiv.symm_apply_apply])
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h⟩
  have hperm_mem : h_perm ∈ U := by
    change Matrix.det (botBlock h_perm * (botBlock h_perm)ᵀ) ≠ 0
    have hprod : botBlock h_perm * (botBlock h_perm)ᵀ = (1 : Matrix (Fin r) (Fin r) ℝ) := by
      ext i₁ i₂
      rw [Matrix.mul_apply, Matrix.one_apply]
      let j₀ : Fin (k + r) := ⟨k + i₁.1, by omega⟩
      have hσj₀ : σ (Fin.castLE hkr_le j₀) = Fin.natAdd (m + k) i₁ := by
        apply Fin.ext
        change (σ_fun (Fin.castLE hkr_le j₀)).1 = m + k + i₁.1
        dsimp [σ_fun, j₀]
        split_ifs <;> simp <;> omega
      rw [Finset.sum_eq_single j₀]
      · change (if Fin.natAdd (m + k) i₁ = σ (Fin.castLE hkr_le j₀) then (1 : ℝ) else 0) *
            (if Fin.natAdd (m + k) i₂ = σ (Fin.castLE hkr_le j₀) then (1 : ℝ) else 0) =
            if i₁ = i₂ then 1 else 0
        rw [hσj₀, ite_eq_left_iff.mpr (fun h => absurd rfl h), one_mul]
        by_cases h : i₁ = i₂
        · subst h; simp
        · have hne : Fin.natAdd (m + k) i₂ ≠ Fin.natAdd (m + k) i₁ := fun heq =>
            h (Fin.ext (by have := congrArg Fin.val heq; simp at this; omega))
          simp [h, hne]
      · intro j _ hj
        have hne : Fin.natAdd (m + k) i₁ ≠ σ (Fin.castLE hkr_le j) := by
          intro h
          apply hj
          have h1 : Fin.castLE hkr_le j = σ.symm (Fin.natAdd (m + k) i₁) := by
            rw [h, Equiv.symm_apply_apply]
          have h2 : Fin.castLE hkr_le j₀ = σ.symm (Fin.natAdd (m + k) i₁) := by
            rw [← hσj₀, Equiv.symm_apply_apply]
          exact Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val (h1.trans h2.symm))
        simp [botBlock, h_perm, Matrix.of_apply, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hprod, Matrix.det_one]
    exact one_ne_zero
  obtain ⟨h₀, hh₀U, hh₀_ae⟩ := exists_mem_open_ae_left_blockDiag h_up hU_open ⟨h_perm, hperm_mem⟩
  let W_up : Submodule ℝ (Euc (m + k + r)) := applyOrtho h₀ (stdSubspace (m + k + r) (k + r))
  have hsurj₀ : Function.Surjective ((projRight (m + k) r).domRestrict W_up) := by
    intro y
    have hunit : IsUnit (botBlock h₀ * (botBlock h₀)ᵀ).det := isUnit_iff_ne_zero.mpr hh₀U
    let w : Fin r → ℝ := (botBlock h₀ * (botBlock h₀)ᵀ)⁻¹ *ᵥ y.ofLp
    have hw : (botBlock h₀ * (botBlock h₀)ᵀ) *ᵥ w = y.ofLp := by
      dsimp [w]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    let c : Fin (k + r) → ℝ := (botBlock h₀)ᵀ *ᵥ w
    let v : Euc (m + k + r) := WithLp.toLp 2 fun idx =>
      if h : idx.1 < k + r then c ⟨idx.1, h⟩ else 0
    have hv_mem : v ∈ stdSubspace (m + k + r) (k + r) := by
      intro idx hidx
      have hnot : ¬ (idx.1 < k + r) := not_lt.mpr hidx
      simp [v, hnot]
    refine ⟨⟨orthoLinearEquiv h₀ v, ⟨v, hv_mem, rfl⟩⟩, ?_⟩
    ext i
    change (h₀.1 *ᵥ v.ofLp) (Fin.natAdd (m + k) i) = y i
    have hcalc : (h₀.1 *ᵥ v.ofLp) (Fin.natAdd (m + k) i) = ((botBlock h₀) *ᵥ c) i := by
      rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hkr_le)))]
      · rw [Finset.sum_image (fun a _ b _ hab => Fin.ext (by simpa [Fin.ext_iff] using hab))]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [botBlock, v, j.2]
      · intro idx _ hnot
        have hge : ¬ (idx.1 < k + r) := fun hlt =>
          hnot (Finset.mem_image.mpr ⟨⟨idx.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [v, hge]
    rw [hcalc]
    have : (botBlock h₀) *ᵥ c = y.ofLp := by
      dsimp [c]
      rw [Matrix.mulVec_mulVec, hw]
    exact congrFun this i
  have hfinrank_std : Module.finrank ℝ (stdSubspace (m + k + r) (k + r)) = k + r := by
    rw [stdSubspace_eq_span_single hkr_le]
    have hli : LinearIndependent ℝ (fun j : Fin (k + r) =>
        EuclideanSpace.single (Fin.castLE hkr_le j) (1 : ℝ)) := by
      rw [Fintype.linearIndependent_iff]
      intro f hf j
      have := congrArg (EuclideanSpace.proj (Fin.castLE hkr_le j)) hf
      rw [map_sum, map_zero] at this
      rw [Finset.sum_eq_single j] at this
      · simpa [single_apply_euc] using this
      · intro j' _ hj'
        have hne : Fin.castLE hkr_le j ≠ Fin.castLE hkr_le j' := fun h =>
          hj' (Fin.ext (by simpa [Fin.ext_iff] using h.symm))
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hfinrank_Wup : Module.finrank ℝ W_up = k + r := by
    rw [show W_up = applyOrtho h₀ (stdSubspace (m + k + r) (k + r)) from rfl,
      applyOrtho,
      (Submodule.equivMapOfInjective (orthoLinearEquiv h₀).toLinearMap
        (orthoLinearEquiv h₀).injective _).finrank_eq.symm,
      hfinrank_std]
  let W₀ : Submodule ℝ (Euc (m + k)) := W_up.comap (embedLeft (m + k) r).toLinearMap
  have hfinrank_W₀ : Module.finrank ℝ W₀ = k := by
    have hrn := LinearMap.finrank_range_add_finrank_ker ((projRight (m + k) r).domRestrict W_up)
    rw [LinearMap.range_eq_top.mpr hsurj₀, finrank_top, finrank_euclideanSpace_fin,
      hfinrank_Wup] at hrn
    have hker_eq : Module.finrank ℝ (LinearMap.ker ((projRight (m + k) r).domRestrict W_up)) =
        Module.finrank ℝ W₀ := by
      let e : W₀ ≃ₗ[ℝ] LinearMap.ker ((projRight (m + k) r).domRestrict W_up) :=
        { toFun := fun ⟨x, hx⟩ => ⟨⟨embedLeft (m + k) r x, hx⟩, by
            change projRight (m + k) r (joinVec (m + k) r x 0) = 0
            exact projRight_joinVec _ _ _ _⟩
          invFun := fun ⟨⟨z, hz⟩, hker⟩ => ⟨projLeft (m + k) r z, by
            change embedLeft (m + k) r (projLeft (m + k) r z) ∈ W_up
            have h0 : projRight (m + k) r z = 0 := hker
            have heq : embedLeft (m + k) r (projLeft (m + k) r z) = z := by
              change joinVec (m + k) r (projLeft (m + k) r z) 0 = z
              rw [← h0, joinVec_proj]
            rwa [heq]⟩
          map_add' := fun _ _ => by ext; simp
          map_smul' := fun _ _ => by ext; simp
          left_inv := fun ⟨x, _⟩ => by
            apply Subtype.ext
            exact projLeft_joinVec (m + k) r x 0
          right_inv := fun ⟨⟨z, _⟩, hker⟩ => by
            apply Subtype.ext; apply Subtype.ext
            have h0 : projRight (m + k) r z = 0 := hker
            change joinVec (m + k) r (projLeft (m + k) r z) 0 = z
            rw [← h0, joinVec_proj] }
      exact e.finrank_eq.symm
    omega
  obtain ⟨Q₀, hQ₀⟩ := exists_ortho_apply_stdSubspace W₀ hfinrank_W₀
  have hae_shift : ∀ᵐ g ∂(orthoHaar (m + k)),
      P_down (applyOrtho (g * Q₀) (stdSubspace (m + k) k)) := by
    filter_upwards [hh₀_ae] with g hg
    have hcomap_eq : (applyOrtho (blockDiagOrtho g 1 * h₀)
        (stdSubspace (m + k + r) (k + r))).comap (embedLeft (m + k) r).toLinearMap =
        applyOrtho (g * Q₀) (stdSubspace (m + k) k) := by
      rw [applyOrtho_mul, applyOrtho_mul, hQ₀]
      ext x
      simp only [Submodule.mem_comap, applyOrtho, W₀, W_up, Submodule.mem_map]
      constructor
      · rintro ⟨w, hw, hweq⟩
        refine ⟨(orthoLinearEquiv g).symm x, ?_, by simp⟩
        change embedLeft (m + k) r ((orthoLinearEquiv g).symm x) ∈
          applyOrtho h₀ (stdSubspace (m + k + r) (k + r))
        have heq : orthoLinearEquiv (blockDiagOrtho g 1)
            (embedLeft (m + k) r ((orthoLinearEquiv g).symm x)) =
            orthoLinearEquiv (blockDiagOrtho g 1) w := by
          rw [orthoLinearEquiv_blockDiagOrtho_embedLeft, LinearIsometryEquiv.apply_symm_apply]
          exact hweq.symm
        rw [(orthoLinearEquiv (blockDiagOrtho g 1)).injective heq]
        exact hw
      · rintro ⟨y, hy, rfl⟩
        refine ⟨embedLeft (m + k) r y, hy, ?_⟩
        exact orthoLinearEquiv_blockDiagOrtho_embedLeft g 1 y
    have hfin : Module.finrank ℝ ((applyOrtho (blockDiagOrtho g 1 * h₀)
        (stdSubspace (m + k + r) (k + r))).comap (embedLeft (m + k) r).toLinearMap) = k := by
      rw [hcomap_eq, applyOrtho,
        (Submodule.equivMapOfInjective (orthoLinearEquiv _).toLinearMap
          (orthoLinearEquiv _).injective _).finrank_eq.symm]
      rw [stdSubspace_eq_span_single (Nat.le_add_left k m)]
      have hli : LinearIndependent ℝ (fun j : Fin k =>
          EuclideanSpace.single (Fin.castLE (Nat.le_add_left k m) j) (1 : ℝ)) := by
        rw [Fintype.linearIndependent_iff]
        intro f hf j
        have := congrArg (EuclideanSpace.proj (Fin.castLE (Nat.le_add_left k m) j)) hf
        rw [map_sum, map_zero] at this
        rw [Finset.sum_eq_single j] at this
        · simpa [single_apply_euc] using this
        · intro j' _ hj'
          have hne : Fin.castLE (Nat.le_add_left k m) j ≠ Fin.castLE (Nat.le_add_left k m) j' :=
            fun h => hj' (Fin.ext (by simpa [Fin.ext_iff] using h.symm))
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    rw [← hcomap_eq]
    exact h_transfer _ hfin hg
  rw [aeGrassmann, ae_iff]
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hae_shift)
  have hmp_inv : MeasurePreserving (fun g : OrthoGroup (m + k) => g * Q₀⁻¹)
      (orthoHaar (m + k)) (orthoHaar (m + k)) :=
    ⟨(continuous_id.mul continuous_const).measurable,
      map_mul_right_eq_self (orthoHaar (m + k)) Q₀⁻¹⟩
  refine measure_mono_null (t := (fun g => g * Q₀⁻¹) ⁻¹' N) ?_ ?_
  · intro g hg
    apply hN_sub
    simpa [mul_assoc] using hg
  · rw [hmp_inv.measure_preimage hN_meas.nullMeasurableSet, hN_zero]

/-! ### 5. Standard Gaussian measure and spherical projection bound -/

lemma measurePreserving_orthoLinearEquiv {n : ℕ} (g : OrthoGroup n) :
    MeasurePreserving (orthoLinearEquiv g) (volume : Measure (Euc n)) volume := by
  refine ⟨(orthoLinearEquiv g).continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (orthoLinearEquiv g).continuous.measurable hs]
  have hpre : (orthoLinearEquiv g) ⁻¹' s = (orthoLinearEquiv g⁻¹).toLinearMap '' s := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · intro hx
      refine ⟨orthoLinearEquiv g x, hx, ?_⟩
      change orthoLinearEquiv g⁻¹ (orthoLinearEquiv g x) = x
      rw [← orthoLinearEquiv_mul, inv_mul_cancel, orthoLinearEquiv_one]
    · rintro ⟨y, hy, rfl⟩
      change orthoLinearEquiv g (orthoLinearEquiv g⁻¹ y) ∈ s
      rwa [← orthoLinearEquiv_mul, mul_inv_cancel, orthoLinearEquiv_one]
  rw [hpre, Measure.addHaar_image_linearMap]
  have hdet : |(orthoLinearEquiv g⁻¹).toLinearMap.det| = 1 := by
    have hmat : (orthoLinearEquiv g⁻¹).toLinearMap.det = g⁻¹.1.det := by
      let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      rw [← LinearMap.det_toMatrix b]
      congr 1
      ext i j
      simp only [LinearMap.toMatrix_apply, b, OrthonormalBasis.coe_toBasis_repr_apply,
        EuclideanSpace.basisFun_repr, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
      change (g⁻¹.1 *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp) i = g⁻¹.1 i j
      rw [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single j]
      · have h1 : (EuclideanSpace.single j (1 : ℝ) : Euc n) j = 1 := by
          rw [single_apply_euc]; simp
        change g⁻¹.1 i j * (EuclideanSpace.single j (1 : ℝ) : Euc n) j = g⁻¹.1 i j
        rw [h1, mul_one]
      · intro c _ hcj
        have h0 : (EuclideanSpace.single j (1 : ℝ) : Euc n) c = 0 := by
          rw [single_apply_euc, ite_eq_right_iff]; exact fun h => absurd h hcj
        change g⁻¹.1 i c * (EuclideanSpace.single j (1 : ℝ) : Euc n) c = 0
        rw [h0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hmat]
    have hmul : g⁻¹.1 * g⁻¹.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp g⁻¹.2
    have hsq : (g⁻¹.1.det) ^ 2 = 1 := by
      calc (g⁻¹.1.det) ^ 2 = g⁻¹.1.det * (g⁻¹.1ᵀ).det := by rw [Matrix.det_transpose, sq]
        _ = (g⁻¹.1 * g⁻¹.1ᵀ).det := (Matrix.det_mul _ _).symm
        _ = 1 := by rw [hmul, Matrix.det_one]
    have hcases := sq_eq_one_iff.mp hsq
    rcases hcases with h1 | h1
    · rw [h1, abs_one]
    · rw [h1, abs_neg, abs_one]
  rw [hdet, ENNReal.ofReal_one, one_mul]

lemma measurePreserving_splitHomeo (a b : ℕ) :
    MeasurePreserving (splitHomeo a b) (volume : Measure (Euc (a + b)))
      ((volume : Measure (Euc a)).prod (volume : Measure (Euc b))) := by
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (a + b))
  have h2 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin a)).symm
  have h3 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin b)).symm
  let e_congr : (Fin a ⊕ Fin b → ℝ) ≃ᵐ (Fin (a + b) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin (a + b) => ℝ) (finSumFinEquiv (m := a) (n := b))
  let e_sum : (Fin (a + b) → ℝ) ≃ᵐ ((Fin a → ℝ) × (Fin b → ℝ)) :=
    e_congr.symm.trans (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => ℝ))
  have he_sum_mp : MeasurePreserving e_sum volume (volume.prod volume) := by
    have hA : MeasurePreserving e_congr.symm volume volume :=
      (volume_measurePreserving_piCongrLeft (fun _ : Fin (a + b) => ℝ)
        (finSumFinEquiv (m := a) (n := b))).symm
    have hB : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => ℝ))
        volume (volume.prod volume) :=
      volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => ℝ)
    exact hB.comp hA
  have hcomp : MeasurePreserving
      ((MeasurableEquiv.prodCongr (MeasurableEquiv.toLp 2 (Fin a → ℝ))
        (MeasurableEquiv.toLp 2 (Fin b → ℝ))) ∘ e_sum ∘
        (MeasurableEquiv.toLp 2 (Fin (a + b) → ℝ)).symm)
      volume (volume.prod volume) :=
    ((h2.prod h3).comp he_sum_mp).comp h1
  convert hcomp using 1
  funext z
  apply Prod.ext
  · ext i
    change z (Fin.castAdd b i) = _
    simp [e_sum, e_congr, MeasurableEquiv.piCongrLeft,
      MeasurableEquiv.sumPiEquivProdPi, MeasurableEquiv.prodCongr, finSumFinEquiv_apply_left]
  · ext j
    change z (Fin.natAdd a j) = _
    simp [e_sum, e_congr, MeasurableEquiv.piCongrLeft,
      MeasurableEquiv.sumPiEquivProdPi, MeasurableEquiv.prodCongr, finSumFinEquiv_apply_right]

/-- Standard Gaussian density on `ℝⁿ`. -/
noncomputable def stdGaussDensity (n : ℕ) (x : Euc n) : ℝ :=
  (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(‖x‖ ^ 2) / 2)

lemma stdGaussDensity_pos (n : ℕ) (x : Euc n) : 0 < stdGaussDensity n x := by
  dsimp [stdGaussDensity]
  positivity

lemma stdGaussDensity_le_one (n : ℕ) (x : Euc n) : stdGaussDensity n x ≤ 1 := by
  dsimp [stdGaussDensity]
  have h1 : (2 * Real.pi) ^ (-(n : ℝ) / 2) ≤ 1 := by
    have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hneg : -(n : ℝ) / 2 ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact Real.rpow_le_one_of_one_le_of_nonpos h2pi hneg
  have h2 : Real.exp (-(‖x‖ ^ 2) / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x‖])
  nlinarith [Real.exp_pos (-(‖x‖ ^ 2) / 2)]

lemma lintegral_exp_neg_c_norm_sq (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ∫⁻ x : Euc n, ENNReal.ofReal (Real.exp (-c * ‖x‖ ^ 2)) ∂volume =
      ENNReal.ofReal ((Real.pi / c) ^ ((n : ℝ) / 2)) := by
  induction n with
  | zero =>
    have hvol : (volume : Measure (Euc 0)) Set.univ = 1 := by
      have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 0)
      rw [← Set.preimage_univ (f := (MeasurableEquiv.toLp 2 (Fin 0 → ℝ)).symm),
        h1.measure_preimage MeasurableSet.univ.nullMeasurableSet]
      have hpi : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
        rw [show (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) by ext; simp]
        change (Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ))) (Set.univ.pi fun _ => Set.univ) = 1
        rw [Measure.pi_pi]; simp
      exact hpi
    have hconst : (fun x : Euc 0 => ENNReal.ofReal (Real.exp (-c * ‖x‖ ^ 2))) = fun _ => 1 := by
      ext x
      have hx0 : x = 0 := Subsingleton.elim x 0
      simp [hx0]
    rw [hconst, lintegral_const, hvol, one_mul]
    simp
  | succ n ih =>
    have hmp : MeasurePreserving (splitHomeo n 1).symm
        ((volume : Measure (Euc n)).prod (volume : Measure (Euc 1))) (volume : Measure (Euc (n + 1))) :=
      (measurePreserving_splitHomeo n 1).symm (splitHomeo n 1).toMeasurableEquiv
    have hmeas : Measurable (fun z : Euc (n + 1) => ENNReal.ofReal (Real.exp (-c * ‖z‖ ^ 2))) :=
      (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul (continuous_norm.pow 2)))).measurable
    rw [← hmp.lintegral_comp hmeas]
    have hprod_fn : (fun p : Euc n × Euc 1 =>
        ENNReal.ofReal (Real.exp (-c * ‖(splitHomeo n 1).symm p‖ ^ 2))) =
        fun p => ENNReal.ofReal (Real.exp (-c * ‖p.1‖ ^ 2)) *
          ENNReal.ofReal (Real.exp (-c * ‖p.2‖ ^ 2)) := by
      ext ⟨x, y⟩
      change ENNReal.ofReal (Real.exp (-c * ‖joinVec n 1 x y‖ ^ 2)) = _
      rw [norm_sq_joinVec, mul_add, Real.exp_add,
        ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _))]
    change ∫⁻ p : Euc n × Euc 1,
        ENNReal.ofReal (Real.exp (-c * ‖(splitHomeo n 1).symm p‖ ^ 2)) ∂(volume.prod volume) = _
    have hm1 : Measurable (fun x : Euc n => ENNReal.ofReal (Real.exp (-c * ‖x‖ ^ 2))) :=
      (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul (continuous_norm.pow 2)))).measurable
    have hm2 : Measurable (fun y : Euc 1 => ENNReal.ofReal (Real.exp (-c * ‖y‖ ^ 2))) :=
      (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul (continuous_norm.pow 2)))).measurable
    rw [hprod_fn, lintegral_prod_mul hm1.aemeasurable hm2.aemeasurable, ih]
    have h1 : ∫⁻ y : Euc 1, ENNReal.ofReal (Real.exp (-c * ‖y‖ ^ 2)) ∂volume =
        ENNReal.ofReal (Real.sqrt (Real.pi / c)) := by
      have hmp1 : MeasurePreserving
          ((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).trans (MeasurableEquiv.refl _)) volume volume :=
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).symm
      have hmp2 : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ).symm volume volume :=
        (volume_preserving_piUnique (fun _ : Fin 1 => ℝ)).symm
      have hmp12 := hmp1.comp hmp2
      rw [← hmp12.lintegral_comp hm2]
      have heq1 : (fun t : ℝ => ENNReal.ofReal (Real.exp (-c *
          ‖(MeasurableEquiv.toLp 2 (Fin 1 → ℝ)) ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm t)‖ ^ 2))) =
          fun t : ℝ => ENNReal.ofReal (Real.exp (-c * t ^ 2)) := by
        ext t
        have hnorm : ‖(MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
            ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm t)‖ ^ 2 = t ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
        rw [hnorm]
      change ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-c *
          ‖(MeasurableEquiv.toLp 2 (Fin 1 → ℝ)) ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm t)‖ ^ 2))
          ∂volume = _
      rw [heq1, ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq hc)
        (Filter.Eventually.of_forall fun t => le_of_lt (Real.exp_pos _)),
        integral_gaussian c]
    rw [h1, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity)]
    congr 1
    push_cast; ring

/-- Standard Gaussian probability measure `𝒩(0, I_n)` on `ℝⁿ`. -/
noncomputable def stdGaussMeasure (n : ℕ) : Measure (Euc n) :=
  volume.withDensity (fun x => ENNReal.ofReal (stdGaussDensity n x))

instance instIsProbabilityMeasureStdGauss (n : ℕ) :
    IsProbabilityMeasure (stdGaussMeasure n) := by
  constructor
  rw [stdGaussMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hrew : (fun x : Euc n => ENNReal.ofReal (stdGaussDensity n x)) =
      fun x => ENNReal.ofReal ((2 * Real.pi) ^ (-(n : ℝ) / 2)) *
        ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2)) := by
    ext x
    rw [stdGaussDensity, ENNReal.ofReal_mul (by positivity)]
    congr 1; congr 1; congr 1; ring
  rw [hrew, lintegral_const_mul _ (by
    refine (ENNReal.continuous_ofReal.comp ?_).measurable
    exact Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))),
    lintegral_exp_neg_c_norm_sq n (by positivity)]
  rw [← ENNReal.ofReal_mul (by positivity),
    show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring,
    ← Real.rpow_add (by positivity), show -(n : ℝ) / 2 + (n : ℝ) / 2 = 0 by ring,
    Real.rpow_zero, ENNReal.ofReal_one]

lemma measurePreserving_ortho_stdGauss {n : ℕ} (g : OrthoGroup n) :
    MeasurePreserving (orthoLinearEquiv g) (stdGaussMeasure n) (stdGaussMeasure n) := by
  refine ⟨(orthoLinearEquiv g).continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (orthoLinearEquiv g).continuous.measurable hs,
    stdGaussMeasure, withDensity_apply _ ((orthoLinearEquiv g).continuous.measurable hs),
    withDensity_apply _ hs]
  have hmp := measurePreserving_orthoLinearEquiv g
  have hmeas_d : Measurable (fun x : Euc n => ENNReal.ofReal (stdGaussDensity n x)) :=
    (ENNReal.continuous_ofReal.comp (continuous_const.mul
      (Real.continuous_exp.comp ((continuous_norm.pow 2).neg.div_const 2)))).measurable
  have hcongr : ∫⁻ x in (orthoLinearEquiv g) ⁻¹' s, ENNReal.ofReal (stdGaussDensity n x) ∂volume =
      ∫⁻ x in (orthoLinearEquiv g) ⁻¹' s,
        ENNReal.ofReal (stdGaussDensity n (orthoLinearEquiv g x)) ∂volume := by
    refine setLIntegral_congr_fun ((orthoLinearEquiv g).continuous.measurable hs) ?_
    intro x _
    simp [stdGaussDensity, (orthoLinearEquiv g).norm_map]
  rw [hcongr, ← setLIntegral_map hs hmeas_d (orthoLinearEquiv g).continuous.measurable, hmp.map_eq]

lemma measurePreserving_splitHomeo_stdGauss (a b : ℕ) :
    MeasurePreserving (splitHomeo a b) (stdGaussMeasure (a + b))
      ((stdGaussMeasure a).prod (stdGaussMeasure b)) := by
  refine ⟨(splitHomeo a b).continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (splitHomeo a b).continuous.measurable hs]
  have hdens_meas : ∀ m : ℕ, Measurable (fun x : Euc m => ENNReal.ofReal (stdGaussDensity m x)) :=
    fun m => (ENNReal.continuous_ofReal.comp (continuous_const.mul
      (Real.continuous_exp.comp ((continuous_norm.pow 2).neg.div_const 2)))).measurable
  have hprod : (stdGaussMeasure a).prod (stdGaussMeasure b) =
      ((volume : Measure (Euc a)).prod (volume : Measure (Euc b))).withDensity
        (fun p => ENNReal.ofReal (stdGaussDensity a p.1) *
          ENNReal.ofReal (stdGaussDensity b p.2)) := by
    rw [stdGaussMeasure, stdGaussMeasure, MeasureTheory.prod_withDensity
      (hdens_meas a) (hdens_meas b)]
  rw [hprod, withDensity_apply _ hs, stdGaussMeasure,
    withDensity_apply _ ((splitHomeo a b).continuous.measurable hs)]
  have hmp := measurePreserving_splitHomeo a b
  have hcongr : ∫⁻ z in (splitHomeo a b) ⁻¹' s, ENNReal.ofReal (stdGaussDensity (a + b) z) ∂volume =
      ∫⁻ z in (splitHomeo a b) ⁻¹' s,
        (fun p : Euc a × Euc b => ENNReal.ofReal (stdGaussDensity a p.1) *
          ENNReal.ofReal (stdGaussDensity b p.2)) (splitHomeo a b z) ∂volume := by
    refine setLIntegral_congr_fun ((splitHomeo a b).continuous.measurable hs) ?_
    intro z _
    change ENNReal.ofReal (stdGaussDensity (a + b) z) =
      ENNReal.ofReal (stdGaussDensity a (projLeft a b z)) *
        ENNReal.ofReal (stdGaussDensity b (projRight a b z))
    rw [← ENNReal.ofReal_mul (le_of_lt (stdGaussDensity_pos a _))]
    congr 1
    dsimp [stdGaussDensity]
    have hnorm : ‖z‖ ^ 2 = ‖projLeft a b z‖ ^ 2 + ‖projRight a b z‖ ^ 2 := by
      conv_lhs => rw [← joinVec_proj a b z]
      exact norm_sq_joinVec a b _ _
    have hcast : -((a + b : ℕ) : ℝ) / 2 = -(a : ℝ) / 2 + -(b : ℝ) / 2 := by push_cast; ring
    rw [hcast, Real.rpow_add (by positivity), hnorm,
      show -((‖projLeft a b z‖ ^ 2 + ‖projRight a b z‖ ^ 2)) / 2 =
        -(‖projLeft a b z‖ ^ 2) / 2 + -(‖projRight a b z‖ ^ 2) / 2 by ring,
      Real.exp_add]
    ring
  have hmeas_fg : Measurable (fun p : Euc a × Euc b =>
      ENNReal.ofReal (stdGaussDensity a p.1) * ENNReal.ofReal (stdGaussDensity b p.2)) :=
    ((hdens_meas a).comp measurable_fst).mul ((hdens_meas b).comp measurable_snd)
  rw [hcongr, ← setLIntegral_map hs hmeas_fg (splitHomeo a b).continuous.measurable, hmp.map_eq]

lemma stdGaussMeasure_le_volume (n : ℕ) (s : Set (Euc n)) :
    stdGaussMeasure n s ≤ volume s := by
  by_cases hs : MeasurableSet s
  · rw [stdGaussMeasure, withDensity_apply _ hs]
    calc ∫⁻ x in s, ENNReal.ofReal (stdGaussDensity n x) ∂volume
        ≤ ∫⁻ _x in s, (1 : ℝ≥0∞) ∂volume :=
          setLIntegral_mono' hs fun x _ =>
            ENNReal.ofReal_le_one.mpr (stdGaussDensity_le_one n x)
      _ = volume s := by simp
  · calc stdGaussMeasure n s ≤ stdGaussMeasure n (toMeasurable volume s) :=
        measure_mono (subset_toMeasurable volume s)
      _ ≤ volume (toMeasurable volume s) := by
          rw [stdGaussMeasure, withDensity_apply _ (measurableSet_toMeasurable volume s)]
          calc ∫⁻ x in toMeasurable volume s, ENNReal.ofReal (stdGaussDensity n x) ∂volume
              ≤ ∫⁻ _x in toMeasurable volume s, (1 : ℝ≥0∞) ∂volume :=
                setLIntegral_mono' (measurableSet_toMeasurable volume s) fun x _ =>
                  ENNReal.ofReal_le_one.mpr (stdGaussDensity_le_one n x)
            _ = volume (toMeasurable volume s) := by simp
      _ = volume s := measure_toMeasurable s

lemma lintegral_norm_pow_stdGauss_lt_top (a ℓ : ℕ) (hℓ : 0 < ℓ) :
    ∫⁻ y : Euc a, ENNReal.ofReal (‖y‖ ^ ℓ) ∂(stdGaussMeasure a) < ⊤ := by
  have hmeas_d : Measurable (fun x : Euc a => ENNReal.ofReal (stdGaussDensity a x)) :=
    (ENNReal.continuous_ofReal.comp (continuous_const.mul
      (Real.continuous_exp.comp ((continuous_norm.pow 2).neg.div_const 2)))).measurable
  have hmeas_p : Measurable (fun y : Euc a => ENNReal.ofReal (‖y‖ ^ ℓ)) :=
    (ENNReal.continuous_ofReal.comp (continuous_norm.pow ℓ)).measurable
  rw [stdGaussMeasure, lintegral_withDensity_eq_lintegral_mul _ hmeas_d hmeas_p]
  have hpoint : ∀ y : Euc a,
      ENNReal.ofReal (stdGaussDensity a y) * ENNReal.ofReal (‖y‖ ^ ℓ) ≤
        ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2)) +
        ENNReal.ofReal ((4 * (ℓ : ℝ)) ^ ℓ) *
          ENNReal.ofReal (Real.exp (-(1 / 4 : ℝ) * ‖y‖ ^ 2)) := by
    intro y
    rw [← ENNReal.ofReal_mul (le_of_lt (stdGaussDensity_pos a y)),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h2pi : (2 * Real.pi) ^ (-(a : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three])
        (by linarith [Nat.cast_nonneg (α := ℝ) a])
    have hbd : ‖y‖ ^ ℓ ≤ 1 + (4 * (ℓ : ℝ)) ^ ℓ * Real.exp (‖y‖ ^ 2 / 4) := by
      by_cases h1 : ‖y‖ ≤ 1
      · have : ‖y‖ ^ ℓ ≤ 1 := pow_le_one₀ (norm_nonneg y) h1
        linarith [show (0 : ℝ) ≤ (4 * (ℓ : ℝ)) ^ ℓ * Real.exp (‖y‖ ^ 2 / 4) by positivity]
      · push Not at h1
        have hsq : ‖y‖ ^ ℓ ≤ (‖y‖ ^ 2) ^ ℓ :=
          pow_le_pow_left₀ (norm_nonneg y) (by nlinarith) ℓ
        have hexp : (‖y‖ ^ 2 / (4 * (ℓ : ℝ))) ^ ℓ ≤ Real.exp (‖y‖ ^ 2 / 4) := by
          have hstep : ‖y‖ ^ 2 / (4 * (ℓ : ℝ)) ≤ Real.exp (‖y‖ ^ 2 / (4 * (ℓ : ℝ))) := by
            linarith [Real.add_one_le_exp (‖y‖ ^ 2 / (4 * (ℓ : ℝ)))]
          calc (‖y‖ ^ 2 / (4 * (ℓ : ℝ))) ^ ℓ
              ≤ (Real.exp (‖y‖ ^ 2 / (4 * (ℓ : ℝ)))) ^ ℓ :=
                pow_le_pow_left₀ (by positivity) hstep ℓ
            _ = Real.exp ((ℓ : ℝ) * (‖y‖ ^ 2 / (4 * (ℓ : ℝ)))) :=
                (Real.exp_natCast_mul ℓ (‖y‖ ^ 2 / (4 * (ℓ : ℝ)))).symm
            _ = Real.exp (‖y‖ ^ 2 / 4) := by
                congr 1; have hℓ0 : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hℓ)
                field_simp [hℓ0]
        have hmul : (‖y‖ ^ 2) ^ ℓ = (4 * (ℓ : ℝ)) ^ ℓ * (‖y‖ ^ 2 / (4 * (ℓ : ℝ))) ^ ℓ := by
          rw [← mul_pow]; congr 1
          have hℓ0 : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hℓ)
          field_simp [hℓ0]
        have h2 : ‖y‖ ^ ℓ ≤ (4 * (ℓ : ℝ)) ^ ℓ * Real.exp (‖y‖ ^ 2 / 4) := by
          calc ‖y‖ ^ ℓ ≤ (‖y‖ ^ 2) ^ ℓ := hsq
            _ = (4 * (ℓ : ℝ)) ^ ℓ * (‖y‖ ^ 2 / (4 * (ℓ : ℝ))) ^ ℓ := hmul
            _ ≤ (4 * (ℓ : ℝ)) ^ ℓ * Real.exp (‖y‖ ^ 2 / 4) :=
              mul_le_mul_of_nonneg_left hexp (by positivity)
        linarith
    have hmul_exp : Real.exp (-(‖y‖ ^ 2) / 2) * (1 + (4 * (ℓ : ℝ)) ^ ℓ * Real.exp (‖y‖ ^ 2 / 4)) =
        Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) +
          (4 * (ℓ : ℝ)) ^ ℓ * Real.exp (-(1 / 4 : ℝ) * ‖y‖ ^ 2) := by
      rw [mul_add, mul_one, mul_left_comm, ← Real.exp_add]
      congr 1
      · congr 1; ring
      · congr 1; congr 1; ring
    dsimp [stdGaussDensity]
    calc (2 * Real.pi) ^ (-(a : ℝ) / 2) * Real.exp (-(‖y‖ ^ 2) / 2) * ‖y‖ ^ ℓ
        ≤ 1 * Real.exp (-(‖y‖ ^ 2) / 2) * ‖y‖ ^ ℓ := by
          gcongr
      _ = Real.exp (-(‖y‖ ^ 2) / 2) * ‖y‖ ^ ℓ := by ring
      _ ≤ Real.exp (-(‖y‖ ^ 2) / 2) * (1 + (4 * (ℓ : ℝ)) ^ ℓ * Real.exp (‖y‖ ^ 2 / 4)) := by
          gcongr
      _ = _ := hmul_exp
  calc ∫⁻ y : Euc a, ENNReal.ofReal (stdGaussDensity a y) * ENNReal.ofReal (‖y‖ ^ ℓ) ∂volume
      ≤ ∫⁻ y : Euc a, (ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2)) +
          ENNReal.ofReal ((4 * (ℓ : ℝ)) ^ ℓ) *
            ENNReal.ofReal (Real.exp (-(1 / 4 : ℝ) * ‖y‖ ^ 2))) ∂volume :=
        lintegral_mono hpoint
    _ = (∫⁻ y : Euc a, ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2)) ∂volume) +
        ENNReal.ofReal ((4 * (ℓ : ℝ)) ^ ℓ) *
          (∫⁻ y : Euc a, ENNReal.ofReal (Real.exp (-(1 / 4 : ℝ) * ‖y‖ ^ 2)) ∂volume) := by
        rw [lintegral_add_left (by
          exact (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
            (continuous_const.mul (continuous_norm.pow 2)))).measurable),
          lintegral_const_mul _ (by
          exact (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
            (continuous_const.mul (continuous_norm.pow 2)))).measurable)]
    _ < ⊤ := by
        rw [lintegral_exp_neg_c_norm_sq a (by positivity),
          lintegral_exp_neg_c_norm_sq a (by positivity)]
        exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩

/-- Spherical projection bound: for `0 < ℓ` and any nonzero `u ∈ ℝ^{a + ℓ}`, the Haar probability
that `‖projRight a ℓ (h u)‖ ≤ t` is at most `C(a, ℓ) * (t / ‖u‖)^ℓ`. -/
theorem orthoHaar_spherical_proj_bound (a ℓ : ℕ) (hℓ : 0 < ℓ) :
    ∃ C : ℝ≥0, ∀ (u : Euc (a + ℓ)), u ≠ 0 → ∀ t : ℝ, 0 < t →
      orthoHaar (a + ℓ) {h : OrthoGroup (a + ℓ) | ‖projRight a ℓ (orthoLinearEquiv h u)‖ ≤ t} ≤
        (C : ℝ≥0∞) * ENNReal.ofReal ((t / ‖u‖) ^ ℓ) := by
  let M : ℝ≥0∞ := ∫⁻ y : Euc a, ENNReal.ofReal (‖y‖ ^ ℓ) ∂(stdGaussMeasure a)
  have hM_fin : M ≠ ⊤ := (lintegral_norm_pow_stdGauss_lt_top a ℓ hℓ).ne
  let c_ball : ℝ≥0∞ := volume (Metric.ball (0 : Euc ℓ) 1)
  have hc_fin : c_ball ≠ ⊤ := measure_ball_lt_top.ne
  let C_enn : ℝ≥0∞ := max (ENNReal.ofReal ((2 : ℝ) ^ ℓ)) (c_ball * ENNReal.ofReal ((2 : ℝ) ^ ℓ) * M)
  have hC_fin : C_enn ≠ ⊤ :=
    max_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top hc_fin ENNReal.ofReal_ne_top) hM_fin)
  refine ⟨C_enn.toNNReal, fun u hu t ht => ?_⟩
  have hC_coe : ((C_enn.toNNReal : ℝ≥0) : ℝ≥0∞) = C_enn := ENNReal.coe_toNNReal hC_fin
  rw [hC_coe]
  set s : ℝ := t / ‖u‖
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hs_pos : 0 < s := div_pos ht hu_pos
  by_cases hs_big : (1 / 2 : ℝ) ≤ s
  · calc orthoHaar (a + ℓ) {h | ‖projRight a ℓ (orthoLinearEquiv h u)‖ ≤ t}
        ≤ orthoHaar (a + ℓ) Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ℓ) * ENNReal.ofReal (s ^ ℓ) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (by linarith))
      _ ≤ C_enn * ENNReal.ofReal (s ^ ℓ) := by
          gcongr; exact le_max_left _ _
  · push Not at hs_big
    have h_indep : ∀ x : Euc (a + ℓ), x ≠ 0 →
        orthoHaar (a + ℓ) {h | ‖projRight a ℓ (orthoLinearEquiv h u)‖ ≤ t} =
        orthoHaar (a + ℓ) {h | ‖projRight a ℓ (orthoLinearEquiv h x)‖ ≤ s * ‖x‖} := by
      intro x hx
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hnu : ‖‖u‖⁻¹ • u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_pos),
          inv_mul_cancel₀ (ne_of_gt hu_pos)]
      have hnx : ‖‖x‖⁻¹ • x‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos),
          inv_mul_cancel₀ (ne_of_gt hx_pos)]
      obtain ⟨g, hg⟩ := exists_ortho_map_unit hnu hnx
      have hset : {h : OrthoGroup (a + ℓ) | ‖projRight a ℓ (orthoLinearEquiv h x)‖ ≤ s * ‖x‖} =
          (fun h => h * g) ⁻¹' {h | ‖projRight a ℓ (orthoLinearEquiv h u)‖ ≤ t} := by
        ext h
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        have hscaled : orthoLinearEquiv (h * g) (‖u‖⁻¹ • u) =
            orthoLinearEquiv h (‖x‖⁻¹ • x) := by
          rw [orthoLinearEquiv_mul, hg]
        have hnorm_eq : ‖u‖⁻¹ * ‖projRight a ℓ (orthoLinearEquiv (h * g) u)‖ =
            ‖x‖⁻¹ * ‖projRight a ℓ (orthoLinearEquiv h x)‖ := by
          have h1 := congrArg (fun v => ‖projRight a ℓ v‖) hscaled
          simp only [map_smul, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hu_pos), abs_of_pos (inv_pos.mpr hx_pos)] at h1
          exact h1
        constructor
        · intro hle
          have h1 : ‖x‖⁻¹ * ‖projRight a ℓ (orthoLinearEquiv h x)‖ ≤ s := by
            rw [inv_mul_le_iff₀ hx_pos]; linarith
          rw [← hnorm_eq, inv_mul_le_iff₀ hu_pos] at h1
          have : s * ‖u‖ = t := div_mul_cancel₀ t (ne_of_gt hu_pos)
          linarith
        · intro hle
          have h1 : ‖u‖⁻¹ * ‖projRight a ℓ (orthoLinearEquiv (h * g) u)‖ ≤ s := by
            rw [inv_mul_le_iff₀ hu_pos]
            have : s * ‖u‖ = t := div_mul_cancel₀ t (ne_of_gt hu_pos)
            linarith
          rw [hnorm_eq, inv_mul_le_iff₀ hx_pos] at h1
          linarith
      rw [hset]
      have hmeas_set : MeasurableSet {h : OrthoGroup (a + ℓ) |
          ‖projRight a ℓ (orthoLinearEquiv h u)‖ ≤ t} := by
        have hcont : Continuous (fun h : OrthoGroup (a + ℓ) =>
            ‖projRight a ℓ (orthoLinearEquiv h u)‖) := by
          refine continuous_norm.comp ((lipschitzWith_projRight a ℓ).continuous.comp ?_)
          refine (EuclideanSpace.equiv (Fin (a + ℓ)) ℝ).symm.continuous.comp ?_
          refine continuous_pi fun i => ?_
          change Continuous (fun h : OrthoGroup (a + ℓ) => ∑ j : Fin (a + ℓ), h.1 i j * u j)
          refine Finset.induction_on (Finset.univ : Finset (Fin (a + ℓ)))
            (by simpa using continuous_const) fun j s hj ih => ?_
          simp only [Finset.sum_insert hj]
          exact ((((continuous_apply j).comp (continuous_apply i)).comp
            (continuous_subtypeVal : Continuous (fun h : OrthoGroup (a + ℓ) => h.1))).mul
            continuous_const).add ih
        exact (isClosed_Iic.preimage hcont).measurableSet
      have hmp : MeasurePreserving (fun h : OrthoGroup (a + ℓ) => h * g)
          (orthoHaar (a + ℓ)) (orthoHaar (a + ℓ)) :=
        ⟨(continuous_id.mul continuous_const).measurable,
          map_mul_right_eq_self (orthoHaar (a + ℓ)) g⟩
      exact (hmp.measure_preimage hmeas_set.nullMeasurableSet).symm
    let E_cone : Set (OrthoGroup (a + ℓ) × Euc (a + ℓ)) :=
      {p | ‖projRight a ℓ (orthoLinearEquiv p.1 p.2)‖ ≤ s * ‖p.2‖}
    have hE_meas : MeasurableSet E_cone := by
      have hcont_lhs : Continuous (fun p : OrthoGroup (a + ℓ) × Euc (a + ℓ) =>
          ‖projRight a ℓ (orthoLinearEquiv p.1 p.2)‖) := by
        refine continuous_norm.comp ((lipschitzWith_projRight a ℓ).continuous.comp ?_)
        refine (EuclideanSpace.equiv (Fin (a + ℓ)) ℝ).symm.continuous.comp ?_
        refine continuous_pi fun i => ?_
        change Continuous (fun p : OrthoGroup (a + ℓ) × Euc (a + ℓ) =>
          ∑ j : Fin (a + ℓ), p.1.1 i j * p.2 j)
        refine Finset.induction_on (Finset.univ : Finset (Fin (a + ℓ)))
          (by simpa using continuous_const) fun j s hj ih => ?_
        simp only [Finset.sum_insert hj]
        exact (((((continuous_apply j).comp (continuous_apply i)).comp
          ((continuous_subtypeVal : Continuous (fun h : OrthoGroup (a + ℓ) => h.1)).comp
            continuous_fst))).mul
          ((EuclideanSpace.proj j).continuous.comp continuous_snd)).add ih
      have hcont_rhs : Continuous (fun p : OrthoGroup (a + ℓ) × Euc (a + ℓ) => s * ‖p.2‖) :=
        continuous_const.mul (continuous_norm.comp continuous_snd)
      exact (isClosed_le hcont_lhs hcont_rhs).measurableSet
    have h0_null : stdGaussMeasure (a + ℓ) ({0} : Set (Euc (a + ℓ))) = 0 := by
      refine le_antisymm ?_ bot_le
      calc stdGaussMeasure (a + ℓ) {0} ≤ volume ({0} : Set (Euc (a + ℓ))) :=
            stdGaussMeasure_le_volume _ _
        _ = 0 := by
            have hne : Nontrivial (Euc (a + ℓ)) := by
              have hpos : 0 < a + ℓ := by omega
              refine ⟨⟨0, EuclideanSpace.single ⟨0, hpos⟩ 1, fun h => ?_⟩⟩
              have := congrArg (fun x : Euc (a + ℓ) => x ⟨0, hpos⟩) h
              simp at this
            exact measure_singleton 0
    have hae_nz : ∀ᵐ x ∂(stdGaussMeasure (a + ℓ)), x ≠ 0 := by
      rw [ae_iff]
      simpa using h0_null
    have h_eq_cone : orthoHaar (a + ℓ) {h | ‖projRight a ℓ (orthoLinearEquiv h u)‖ ≤ t} =
        stdGaussMeasure (a + ℓ) {x | ‖projRight a ℓ x‖ ≤ s * ‖x‖} := by
      have h1 : orthoHaar (a + ℓ) {h | ‖projRight a ℓ (orthoLinearEquiv h u)‖ ≤ t} =
          ((orthoHaar (a + ℓ)).prod (stdGaussMeasure (a + ℓ))) E_cone := by
        rw [Measure.prod_apply_symm hE_meas]
        have hcongr : (fun x => orthoHaar (a + ℓ) ((fun h => (h, x)) ⁻¹' E_cone)) =ᵐ[stdGaussMeasure (a + ℓ)]
            fun _ => orthoHaar (a + ℓ) {h | ‖projRight a ℓ (orthoLinearEquiv h u)‖ ≤ t} := by
          filter_upwards [hae_nz] with x hx
          exact (h_indep x hx).symm
        rw [lintegral_congr_ae hcongr, lintegral_const, measure_univ, mul_one]
      have h2 : ((orthoHaar (a + ℓ)).prod (stdGaussMeasure (a + ℓ))) E_cone =
          stdGaussMeasure (a + ℓ) {x | ‖projRight a ℓ x‖ ≤ s * ‖x‖} := by
        rw [Measure.prod_apply hE_meas]
        have hslice : ∀ h : OrthoGroup (a + ℓ),
            stdGaussMeasure (a + ℓ) (Prod.mk h ⁻¹' E_cone) =
              stdGaussMeasure (a + ℓ) {x | ‖projRight a ℓ x‖ ≤ s * ‖x‖} := by
          intro h
          have hpre : (Prod.mk h ⁻¹' E_cone) =
              (orthoLinearEquiv h) ⁻¹' {x | ‖projRight a ℓ x‖ ≤ s * ‖x‖} := by
            ext x; simp [E_cone, (orthoLinearEquiv h).norm_map]
          have hcone_meas : MeasurableSet {x : Euc (a + ℓ) | ‖projRight a ℓ x‖ ≤ s * ‖x‖} :=
            (isClosed_le (continuous_norm.comp (lipschitzWith_projRight a ℓ).continuous)
              (continuous_const.mul continuous_norm)).measurableSet
          rw [hpre, (measurePreserving_ortho_stdGauss h).measure_preimage
            hcone_meas.nullMeasurableSet]
        simp [hslice]
      rw [h1, h2]
    rw [h_eq_cone]
    let B : Set (Euc a × Euc ℓ) := {p | ‖p.2‖ ≤ 2 * s * ‖p.1‖}
    have hB_meas : MeasurableSet B :=
      (isClosed_le (continuous_norm.comp continuous_snd)
        (continuous_const.mul (continuous_norm.comp continuous_fst))).measurableSet
    have hsub : {x : Euc (a + ℓ) | ‖projRight a ℓ x‖ ≤ s * ‖x‖} ⊆ (splitHomeo a ℓ) ⁻¹' B := by
      intro x hx
      change ‖projRight a ℓ x‖ ≤ 2 * s * ‖projLeft a ℓ x‖
      have hsq_x : ‖x‖ ^ 2 = ‖projLeft a ℓ x‖ ^ 2 + ‖projRight a ℓ x‖ ^ 2 := by
        conv_lhs => rw [← joinVec_proj a ℓ x]
        exact norm_sq_joinVec a ℓ _ _
      have hle_sq : ‖projRight a ℓ x‖ ^ 2 ≤ s ^ 2 * (‖projLeft a ℓ x‖ ^ 2 + ‖projRight a ℓ x‖ ^ 2) := by
        rw [← hsq_x, ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hx 2
      have hs2 : s ^ 2 ≤ 1 / 4 := by nlinarith
      have h34 : (3 / 4 : ℝ) * ‖projRight a ℓ x‖ ^ 2 ≤ s ^ 2 * ‖projLeft a ℓ x‖ ^ 2 := by
        nlinarith [sq_nonneg ‖projRight a ℓ x‖]
      have h4 : ‖projRight a ℓ x‖ ^ 2 ≤ (2 * s * ‖projLeft a ℓ x‖) ^ 2 := by
        nlinarith [sq_nonneg ‖projRight a ℓ x‖, sq_nonneg ‖projLeft a ℓ x‖]
      have hpos_rhs : 0 ≤ 2 * s * ‖projLeft a ℓ x‖ := by positivity
      nlinarith [norm_nonneg (projRight a ℓ x), hpos_rhs]
    calc stdGaussMeasure (a + ℓ) {x | ‖projRight a ℓ x‖ ≤ s * ‖x‖}
        ≤ stdGaussMeasure (a + ℓ) ((splitHomeo a ℓ) ⁻¹' B) := measure_mono hsub
      _ = ((stdGaussMeasure a).prod (stdGaussMeasure ℓ)) B :=
          (measurePreserving_splitHomeo_stdGauss a ℓ).measure_preimage hB_meas.nullMeasurableSet
      _ = ∫⁻ y : Euc a, stdGaussMeasure ℓ (Prod.mk y ⁻¹' B) ∂(stdGaussMeasure a) :=
          Measure.prod_apply hB_meas
      _ ≤ ∫⁻ y : Euc a, (c_ball * ENNReal.ofReal ((2 * s) ^ ℓ)) * ENNReal.ofReal (‖y‖ ^ ℓ)
            ∂(stdGaussMeasure a) := by
          refine lintegral_mono fun y => ?_
          have hball_eq : (Prod.mk y ⁻¹' B) = Metric.closedBall (0 : Euc ℓ) (2 * s * ‖y‖) := by
            ext z; simp [B, Metric.mem_closedBall, dist_zero_right]
          rw [hball_eq]
          calc stdGaussMeasure ℓ (Metric.closedBall (0 : Euc ℓ) (2 * s * ‖y‖))
              ≤ volume (Metric.closedBall (0 : Euc ℓ) (2 * s * ‖y‖)) :=
                stdGaussMeasure_le_volume ℓ _
            _ = ENNReal.ofReal (2 * s * ‖y‖) ^ Module.finrank ℝ (Euc ℓ) *
                  volume (Metric.ball (0 : Euc ℓ) 1) := by
                rw [Measure.addHaar_closedBall volume (0 : Euc ℓ) (by positivity),
                  ENNReal.ofReal_pow (by positivity)]
            _ = (c_ball * ENNReal.ofReal ((2 * s) ^ ℓ)) * ENNReal.ofReal (‖y‖ ^ ℓ) := by
                rw [finrank_euclideanSpace_fin, ← ENNReal.ofReal_pow (by positivity),
                  mul_pow, ENNReal.ofReal_mul (by positivity)]
                dsimp [c_ball]; ring
      _ = c_ball * ENNReal.ofReal ((2 : ℝ) ^ ℓ) * M * ENNReal.ofReal (s ^ ℓ) := by
          have hmeas_p : Measurable (fun y : Euc a => ENNReal.ofReal (‖y‖ ^ ℓ)) :=
            (ENNReal.continuous_ofReal.comp (continuous_norm.pow ℓ)).measurable
          rw [lintegral_const_mul _ hmeas_p, mul_pow, ENNReal.ofReal_mul (by positivity)]
          dsimp [M]; ring
      _ ≤ C_enn * ENNReal.ofReal (s ^ ℓ) := by
          gcongr; exact le_max_right _ _

end NullAffineSections
end
