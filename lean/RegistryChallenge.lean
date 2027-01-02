-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Orthogonal
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

namespace NullAffineSections

open MeasureTheory Filter Topology
open scoped ENNReal NNReal Matrix

/-- Real `n`-dimensional Euclidean space `ℝⁿ` with the standard `ℓ²` metric. -/
abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The parallel affine section `K ∩ (x + V)` through `x` along the linear subspace `V`. -/
def sectionSet {n : ℕ} (V : Submodule ℝ (Euc n)) (K : Set (Euc n)) (x : Euc n) : Set (Euc n) :=
  K ∩ {y : Euc n | y - x ∈ V}

/-- The singleton-section set `S_V(K) = {x ∈ K : K ∩ (x + V) = {x}}`. -/
def singletonSections {n : ℕ} (V : Submodule ℝ (Euc n)) (K : Set (Euc n)) : Set (Euc n) :=
  {x ∈ K | sectionSet V K x = {x}}

/-- The null-section set `S^j_V(K) = {x ∈ K : ℋ^j(K ∩ (x + V)) = 0}` of order `j`. -/
def nullSections {n : ℕ} (j : ℝ) (V : Submodule ℝ (Euc n)) (K : Set (Euc n)) : Set (Euc n) :=
  {x ∈ K | Measure.hausdorffMeasure j (sectionSet V K x) = 0}

/-- Minimum number of closed balls of radius `r` covering `E ⊆ ℝⁿ`. -/
noncomputable def ballCoverCount {n : ℕ} (E : Set (Euc n)) (r : ℝ) : ℕ∞ :=
  ⨅ (s : Finset (Euc n)) (_ : E ⊆ ⋃ x ∈ s, Metric.closedBall x r), (s.card : ℕ∞)

/-- Upper box-counting (Minkowski) dimension of `E ⊆ ℝⁿ` in `[0, ∞]`. -/
noncomputable def upperBoxDim {n : ℕ} (E : Set (Euc n)) : ℝ≥0∞ :=
  ⨅ (t : ℝ≥0)
    (_ : ∃ C : ℝ≥0, ∀ r : ℝ, 0 < r → r ≤ 1 →
      ((ballCoverCount E r : ℕ∞) : ℝ≥0∞) ≤ (C : ℝ≥0∞) * ENNReal.ofReal (r ^ (-(t : ℝ)))),
    (t : ℝ≥0∞)

/-- Packing dimension `dim_P(E)` of `E ⊆ ℝⁿ` via countable covers by sets of finite upper box
dimension (Mattila, Prop. 5.9 / Falconer, §3.4). -/
noncomputable def dimP {n : ℕ} (E : Set (Euc n)) : ℝ≥0∞ :=
  ⨅ (f : ℕ → Set (Euc n)) (_ : E ⊆ ⋃ i, f i), ⨆ i, upperBoxDim (f i)

/-- The orthogonal group `O(n)` acting on `ℝⁿ`. -/
abbrev OrthoGroup (n : ℕ) := Matrix.orthogonalGroup (Fin n) ℝ

/-- Orthogonal matrices form a closed subset of `Matrix (Fin n) (Fin n) ℝ`. -/
lemma isClosed_orthoGroup (n : ℕ) :
    IsClosed (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  have h1 : IsClosed {A : Matrix (Fin n) (Fin n) ℝ | A * Aᵀ = 1} :=
    isClosed_eq (continuous_id.mul continuous_id.matrix_transpose) continuous_const
  convert h1 using 1
  ext A
  exact Matrix.mem_orthogonalGroup_iff (Fin n) ℝ

/-- Every entry of an orthogonal matrix lies in `[-1, 1]`. -/
lemma orthoGroup_subset_box (n : ℕ) :
    (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) ⊆
      Set.pi Set.univ (fun _ : Fin n => Set.pi Set.univ (fun _ : Fin n => Set.Icc (-1 : ℝ) 1)) := by
  intro A hA i _ j _
  have hmul : A * Aᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hA
  have hrow : (A * Aᵀ) i i = 1 := by rw [hmul, Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at hrow
  have hsq : (A i j) ^ 2 ≤ 1 := by
    calc (A i j) ^ 2 = A i j * Aᵀ j i := by rw [sq, Matrix.transpose_apply]
      _ ≤ ∑ k : Fin n, A i k * Aᵀ k i :=
          Finset.single_le_sum (f := fun k => A i k * Aᵀ k i)
            (fun k _ => by rw [Matrix.transpose_apply]; exact mul_self_nonneg (A i k))
            (Finset.mem_univ j)
      _ = 1 := hrow
  constructor <;> nlinarith

instance instCompactSpaceOrthoGroup (n : ℕ) : CompactSpace (OrthoGroup n) := by
  rw [← isCompact_univ_iff]
  have hbox : IsCompact
      (Set.pi Set.univ (fun _ : Fin n => Set.pi Set.univ (fun _ : Fin n => Set.Icc (-1 : ℝ) 1))) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hcomp : IsCompact (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) :=
    hbox.of_isClosed_subset (isClosed_orthoGroup n) (orthoGroup_subset_box n)
  exact isCompact_iff_isCompact_univ.mp hcomp

instance instIsTopologicalGroupOrthoGroup (n : ℕ) : IsTopologicalGroup (OrthoGroup n) where
  continuous_mul := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_subtypeVal.comp continuous_fst).mul
      (continuous_subtypeVal.comp continuous_snd)
  continuous_inv := by
    refine Continuous.subtype_mk ?_ _
    have hfun : (fun a : OrthoGroup n => star a.1) = fun a : OrthoGroup n => a.1ᵀ := by
      ext a i j
      simp [Matrix.star_apply]
    rw [hfun]
    exact continuous_subtypeVal.matrix_transpose

instance instMeasurableSpaceOrthoGroup (n : ℕ) : MeasurableSpace (OrthoGroup n) :=
  borel (OrthoGroup n)

instance instBorelSpaceOrthoGroup (n : ℕ) : BorelSpace (OrthoGroup n) := ⟨rfl⟩

/-- The whole compact orthogonal group as a positive compact set. -/
def orthoGroupUniv (n : ℕ) : TopologicalSpace.PositiveCompacts (OrthoGroup n) where
  carrier := Set.univ
  isCompact' := isCompact_univ
  interior_nonempty' := by simp

/-- Normalized Haar probability measure on the compact orthogonal group `O(n)`. -/
noncomputable def orthoHaar (n : ℕ) : Measure (OrthoGroup n) :=
  Measure.haarMeasure (orthoGroupUniv n)

/-- The linear action of an orthogonal matrix `g ∈ O(n)` on `ℝⁿ`. -/
noncomputable def orthoMulVec {n : ℕ} (g : OrthoGroup n) : Euc n →ₗ[ℝ] Euc n where
  toFun x := WithLp.toLp 2 (g.1.mulVec x.ofLp)
  map_add' x y := by
    ext i
    simp [Matrix.mulVec_add]
  map_smul' c x := by
    ext i
    simp [Matrix.mulVec_smul]

/-- The linear isometry of `ℝⁿ` associated to an orthogonal matrix `g ∈ O(n)`. -/
noncomputable def orthoLinearEquiv {n : ℕ} (g : OrthoGroup n) : Euc n ≃ₗᵢ[ℝ] Euc n where
  toLinearEquiv :=
    { toLinearMap := orthoMulVec g
      invFun := orthoMulVec g⁻¹
      left_inv := fun x => by
        ext i
        simp [orthoMulVec, Matrix.mulVec_mulVec]
      right_inv := fun x => by
        ext i
        simp [orthoMulVec, Matrix.mulVec_mulVec] }
  norm_map' := fun x => by
    change ‖orthoMulVec g x‖ = ‖x‖
    have hmul : g.1ᵀ * g.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp g.2
    have hsq : ‖orthoMulVec g x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hdot : (g.1 *ᵥ x.ofLp) ⬝ᵥ (g.1 *ᵥ x.ofLp) = x.ofLp ⬝ᵥ x.ofLp := by
        calc (g.1 *ᵥ x.ofLp) ⬝ᵥ (g.1 *ᵥ x.ofLp)
            = ((g.1 *ᵥ x.ofLp) ᵥ* g.1) ⬝ᵥ x.ofLp := Matrix.dotProduct_mulVec _ _ _
          _ = (g.1ᵀ *ᵥ (g.1 *ᵥ x.ofLp)) ⬝ᵥ x.ofLp := by rw [Matrix.mulVec_transpose]
          _ = ((g.1ᵀ * g.1) *ᵥ x.ofLp) ⬝ᵥ x.ofLp := by rw [Matrix.mulVec_mulVec]
          _ = x.ofLp ⬝ᵥ x.ofLp := by rw [hmul, Matrix.one_mulVec]
      simpa [orthoMulVec, dotProduct, Real.norm_eq_abs, sq_abs, sq] using hdot
    nlinarith [norm_nonneg (orthoMulVec g x), norm_nonneg x]

/-- The standard `k`-dimensional coordinate subspace `span {e_0, ..., e_{k-1}} ⊆ ℝⁿ`. -/
def stdSubspace (n k : ℕ) : Submodule ℝ (Euc n) where
  carrier := {x : Euc n | ∀ i : Fin n, k ≤ i.1 → x i = 0}
  add_mem' hx hy i hi := by simp [hx i hi, hy i hi]
  zero_mem' i _ := by simp
  smul_mem' c x hx i hi := by simp [hx i hi]

/-- The image `g · V` of a linear subspace `V ⊆ ℝⁿ` under `g ∈ O(n)`. -/
noncomputable def applyOrtho {n : ℕ} (g : OrthoGroup n) (V : Submodule ℝ (Euc n)) :
    Submodule ℝ (Euc n) :=
  V.map (orthoLinearEquiv g).toLinearMap

/-- A property holds for almost every `k`-plane `V ∈ G(n, k)` under the rotation-invariant
probability measure on the Grassmannian (realized as the pushforward of Haar measure on `O(n)`). -/
def aeGrassmann (n k : ℕ) (P : Submodule ℝ (Euc n) → Prop) : Prop :=
  ∀ᵐ g ∂(orthoHaar n), P (applyOrtho g (stdSubspace n k))

/-- Classical Borel Frostman's Lemma in `ℝⁿ` (Frostman 1935; Davies 1952 / Howroyd 1995;
Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Theorem 8.17):
every Borel set `E ⊆ ℝⁿ` with `dim_H(E) > s` (`s ≥ 0`) supports a Borel probability measure `μ`
with `μ(E) = 1` and uniform `s`-ball bound `μ(closedBall x r) ≤ C * r^s`. -/
def BorelFrostmanHypothesis : Prop :=
  ∀ (n : ℕ) (E : Set (Euc n)) (_ : MeasurableSet E) (s : ℝ) (_ : 0 ≤ s),
    (ENNReal.ofReal s < dimH E) →
    ∃ (μ : Measure (Euc n)) (_ : IsProbabilityMeasure μ) (C : ℝ≥0),
      μ E = 1 ∧ ∀ (x : Euc n) (r : ℝ), 0 < r →
        μ (Metric.closedBall x r) ≤ (C : ℝ≥0∞) * ENNReal.ofReal (r ^ s)

/-- Optional ambient-size cap `cap : Option ℝ` is nonnegative when present. -/
def NonnegCap (cap : Option ℝ) : Prop :=
  ∀ c, cap = some c → 0 ≤ c

/-- Optional ambient-size restriction on a compact set `K ⊆ ℝ^{m+k}`:
`h = some h₀` imposes `dim_H(K) ≤ m + h₀`, and `h' = some h₀'` imposes `dim_P(K) ≤ m + h₀'`. -/
def SatisfiesSizeCaps (m k : ℕ) (h h' : Option ℝ) (K : Set (Euc (m + k))) : Prop :=
  IsCompact K ∧
  (∀ h₀, h = some h₀ → dimH K ≤ ENNReal.ofReal ((m : ℝ) + h₀)) ∧
  (∀ h₀', h' = some h₀' → dimP K ≤ ENNReal.ofReal ((m : ℝ) + h₀'))

/-- Singleton-section dimension bound `dim_H S_V(K) ≤ m + d` for a.e. `V ∈ G(m+k, k)`
across all compact sets `K ⊆ ℝ^{m+k}` satisfying optional size caps `(h, h')`. -/
def SingletonBoundAt (m k : ℕ) (d : ℝ) (h h' : Option ℝ) : Prop :=
  ∀ K : Set (Euc (m + k)), SatisfiesSizeCaps m k h h' K →
    aeGrassmann (m + k) k (fun V => dimH (singletonSections V K) ≤ ENNReal.ofReal ((m : ℝ) + d))

/-- Null-section dimension bound `dim_H S^j_V(K) ≤ m + d` for a.e. `V ∈ G(m+k, k)`
across all compact sets `K ⊆ ℝ^{m+k}` satisfying optional size caps `(h, h')`. -/
def NullBoundAt (m k : ℕ) (j d : ℝ) (h h' : Option ℝ) : Prop :=
  ∀ K : Set (Euc (m + k)), SatisfiesSizeCaps m k h h' K →
    aeGrassmann (m + k) k (fun V => dimH (nullSections j V K) ≤ ENNReal.ofReal ((m : ℝ) + d))

/-- **Borel Frostman's Lemma in `ℝⁿ`.** -/
theorem borelFrostman : BorelFrostmanHypothesis := by
  sorry

/-- **Theorem 1.4 (Unconditional codimension reduction — singleton-section version).** -/
theorem theorem_1_4_singleton
    {k m₀ : ℕ} (_hk : 2 ≤ k) (_hm₀ : 1 ≤ m₀) {d : ℝ} (hd : 0 ≤ d)
    (hthresh : (k : ℝ) ≤ (m₀ : ℝ) + d)
    {h h' : Option ℝ} (hh : NonnegCap h) (hh' : NonnegCap h')
    (hbase : SingletonBoundAt m₀ k d h h') :
    ∀ m : ℕ, 1 ≤ m → SingletonBoundAt m k d h h' := by
  sorry

/-- **Theorem 1.4 (Unconditional codimension reduction — `j`-null-section version).** -/
theorem theorem_1_4_null
    {k m₀ : ℕ} (_hk : 2 ≤ k) (_hm₀ : 1 ≤ m₀) {j d : ℝ} (hj0 : 0 < j) (_hjk : j ≤ (k : ℝ))
    (hd : 0 ≤ d) (hthresh : (k : ℝ) ≤ (m₀ : ℝ) + d)
    {h h' : Option ℝ} (hh : NonnegCap h) (hh' : NonnegCap h')
    (hbase : NullBoundAt m₀ k j d h h') :
    ∀ m : ℕ, 1 ≤ m → NullBoundAt m k j d h h' := by
  sorry

/-- **Theorem 1.4 (Unbounded sequence of plane dimensions — singleton-section version).** -/
theorem theorem_1_4_unbounded_k_singleton
    {d : ℝ} (hd : 0 ≤ d) {h h' : Option ℝ} (hh : NonnegCap h) (hh' : NonnegCap h')
    (hunb : ∀ N : ℕ, ∃ k m₀ : ℕ,
      N ≤ k ∧ 1 ≤ m₀ ∧ (k : ℝ) ≤ (m₀ : ℝ) + d ∧ SingletonBoundAt m₀ k d h h') :
    ∀ m k : ℕ, 1 ≤ m → 2 ≤ k → SingletonBoundAt m k d h h' := by
  sorry

/-- **Theorem 1.4 (Unbounded sequence of plane dimensions — `j`-null-section version).** -/
theorem theorem_1_4_unbounded_k_null
    {j d : ℝ} (hj0 : 0 < j) (hd : 0 ≤ d)
    {h h' : Option ℝ} (hh : NonnegCap h) (hh' : NonnegCap h')
    (hunb : ∀ N : ℕ, ∃ k m₀ : ℕ,
      N ≤ k ∧ 1 ≤ m₀ ∧ (k : ℝ) ≤ (m₀ : ℝ) + d ∧ NullBoundAt m₀ k j d h h') :
    ∀ m k : ℕ, 1 ≤ m → 2 ≤ k → j ≤ (k : ℝ) → NullBoundAt m k j d h h' := by
  sorry

end NullAffineSections
end
