-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.Compactness.Compact
public import NullAffineSections.Defs
public import NullAffineSections.AnalyticMeasurability

@[expose] public section

namespace NullAffineSections

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

/-! ### 1. Half-open dyadic cubes in `[0, 1)^n` and dyadic net Hausdorff content -/

/-- The half-open unit cube `[0, 1)^n ⊆ ℝⁿ`. -/
def halfOpenUnitCube (n : ℕ) : Set (Euc n) :=
  {x | ∀ i : Fin n, 0 ≤ x i ∧ x i < 1}

/-- A dyadic cube at level `j` with integer grid coordinates `c : Fin n → Fin (2 ^ j)`. -/
def dyadicCube (n j : ℕ) (c : Fin n → Fin (2 ^ j)) : Set (Euc n) :=
  {x | ∀ i : Fin n, ((c i : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ j ≤ x i ∧
    x i < (((c i : ℕ) : ℝ) + 1) * (2⁻¹ : ℝ) ^ j}

/-- A dyadic cube identifier in `[0, 1)^n`: level `j` and grid index `c : Fin n → Fin (2 ^ j)`. -/
abbrev DyadicIdx (n : ℕ) := Σ j : ℕ, Fin n → Fin (2 ^ j)

/-- The set of points in a dyadic cube `q : DyadicIdx n`. -/
def dyadicSet {n : ℕ} (q : DyadicIdx n) : Set (Euc n) :=
  dyadicCube n q.1 q.2

/-- The `s`-dimensional dyadic weight `(2^{-j})^s` of a dyadic cube at level `j`. -/
noncomputable def dyadicWeight (s : ℝ) (j : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (((2⁻¹ : ℝ) ^ j) ^ s)

lemma dyadicSet_subset_halfOpenUnitCube {n : ℕ} (q : DyadicIdx n) :
    dyadicSet q ⊆ halfOpenUnitCube n := by
  intro x hx i
  rcases hx i with ⟨hlo, hhi⟩
  have h1 : (0 : ℝ) ≤ ((q.2 i : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ q.1 := by positivity
  have h2 : (((q.2 i : ℕ) : ℝ) + 1) * (2⁻¹ : ℝ) ^ q.1 ≤ 1 := by
    have hlt : (q.2 i : ℕ) + 1 ≤ 2 ^ q.1 := Nat.succ_le_of_lt (q.2 i).2
    have hltR : ((q.2 i : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ q.1 := by exact_mod_cast hlt
    rw [inv_pow]
    calc (((q.2 i : ℕ) : ℝ) + 1) * ((2 : ℝ) ^ q.1)⁻¹
        ≤ (2 : ℝ) ^ q.1 * ((2 : ℝ) ^ q.1)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ (by positivity)
  exact ⟨h1.trans hlo, lt_of_lt_of_le hhi h2⟩

/-- For `x ∈ [0, 1)^n` and level `j`, the unique level-`j` dyadic cube index containing `x`. -/
noncomputable def dyadicCoord (n j : ℕ) (x : Euc n) (hx : x ∈ halfOpenUnitCube n) :
    Fin n → Fin (2 ^ j) := fun i =>
  ⟨Nat.floor (x i * (2 : ℝ) ^ j), by
    have hhi : x i * (2 : ℝ) ^ j < (2 : ℝ) ^ j := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
      nlinarith [(hx i).2]
    have hnat : Nat.floor (x i * (2 : ℝ) ^ j) < 2 ^ j :=
      (Nat.floor_lt (mul_nonneg (hx i).1 (by positivity))).mpr (by exact_mod_cast hhi)
    exact hnat⟩

lemma mem_dyadicCube_dyadicCoord {n j : ℕ} {x : Euc n} (hx : x ∈ halfOpenUnitCube n) :
    x ∈ dyadicCube n j (dyadicCoord n j x hx) := by
  intro i
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have hnonneg : 0 ≤ x i * (2 : ℝ) ^ j := mul_nonneg (hx i).1 (le_of_lt h2pos)
  have hfl1 : (Nat.floor (x i * (2 : ℝ) ^ j) : ℝ) ≤ x i * (2 : ℝ) ^ j := Nat.floor_le hnonneg
  have hfl2 : x i * (2 : ℝ) ^ j < (Nat.floor (x i * (2 : ℝ) ^ j) : ℝ) + 1 := Nat.lt_floor_add_one _
  change (Nat.floor (x i * (2 : ℝ) ^ j) : ℝ) * (2⁻¹ : ℝ) ^ j ≤ x i ∧
    x i < ((Nat.floor (x i * (2 : ℝ) ^ j) : ℝ) + 1) * (2⁻¹ : ℝ) ^ j
  rw [inv_pow]
  constructor
  · exact (mul_inv_le_iff₀ h2pos).mpr hfl1
  · exact (lt_mul_inv_iff₀ h2pos).mpr hfl2

/-- Ancestor of a level-`m` cube at level `j ≤ m`. -/
def dyadicAncestor {n : ℕ} {j m : ℕ} (hjm : j ≤ m) (c : Fin n → Fin (2 ^ m)) :
    Fin n → Fin (2 ^ j) := fun i =>
  ⟨(c i : ℕ) / 2 ^ (m - j), by
    have h1 : (c i : ℕ) < 2 ^ j * 2 ^ (m - j) := by
      rw [← pow_add, Nat.add_sub_of_le hjm]; exact (c i).2
    exact Nat.div_lt_of_lt_mul (by rwa [mul_comm] at h1)⟩

lemma dyadicCube_subset_ancestor {n j m : ℕ} (hjm : j ≤ m) (c : Fin n → Fin (2 ^ m)) :
    dyadicCube n m c ⊆ dyadicCube n j (dyadicAncestor hjm c) := by
  intro x hx i
  rcases hx i with ⟨hlo, hhi⟩
  set d : ℕ := m - j
  have hm_eq : j + d = m := Nat.add_sub_of_le hjm
  have hdiv_lo : ((c i : ℕ) / 2 ^ d) * 2 ^ d ≤ (c i : ℕ) := Nat.div_mul_le_self _ _
  have hdiv_hi : (c i : ℕ) + 1 ≤ ((c i : ℕ) / 2 ^ d + 1) * 2 ^ d := by
    rw [add_mul, one_mul]
    have := Nat.lt_div_mul_add (a := (c i : ℕ)) (b := 2 ^ d) (by positivity)
    omega
  have hpow : (2⁻¹ : ℝ) ^ j = (2 : ℝ) ^ d * (2⁻¹ : ℝ) ^ m := by
    rw [← hm_eq, pow_add, inv_pow, inv_pow]
    field_simp
  change (((c i : ℕ) / 2 ^ d : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ j ≤ x i ∧
    x i < ((((c i : ℕ) / 2 ^ d : ℕ) : ℝ) + 1) * (2⁻¹ : ℝ) ^ j
  rw [hpow]
  have hloR : (((c i : ℕ) / 2 ^ d : ℕ) : ℝ) * (2 : ℝ) ^ d ≤ ((c i : ℕ) : ℝ) := by
    exact_mod_cast hdiv_lo
  have hhiR : ((c i : ℕ) : ℝ) + 1 ≤ ((((c i : ℕ) / 2 ^ d : ℕ) : ℝ) + 1) * (2 : ℝ) ^ d := by
    exact_mod_cast hdiv_hi
  constructor
  · calc (((c i : ℕ) / 2 ^ d : ℕ) : ℝ) * ((2 : ℝ) ^ d * (2⁻¹ : ℝ) ^ m)
        = ((((c i : ℕ) / 2 ^ d : ℕ) : ℝ) * (2 : ℝ) ^ d) * (2⁻¹ : ℝ) ^ m := by ring
      _ ≤ ((c i : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ m := by gcongr
      _ ≤ x i := hlo
  · calc x i < (((c i : ℕ) : ℝ) + 1) * (2⁻¹ : ℝ) ^ m := hhi
      _ ≤ (((((c i : ℕ) / 2 ^ d : ℕ) : ℝ) + 1) * (2 : ℝ) ^ d) * (2⁻¹ : ℝ) ^ m := by gcongr
      _ = ((((c i : ℕ) / 2 ^ d : ℕ) : ℝ) + 1) * ((2 : ℝ) ^ d * (2⁻¹ : ℝ) ^ m) := by ring

lemma dyadicCube_disjoint_of_ne {n j : ℕ} {c₁ c₂ : Fin n → Fin (2 ^ j)} (hne : c₁ ≠ c₂) :
    Disjoint (dyadicCube n j c₁) (dyadicCube n j c₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne; ext i
  have h2pos : (0 : ℝ) < (2⁻¹ : ℝ) ^ j := by positivity
  rcases hx₁ i with ⟨h1lo, h1hi⟩
  rcases hx₂ i with ⟨h2lo, h2hi⟩
  have hlt1 : ((c₁ i : ℕ) : ℝ) < ((c₂ i : ℕ) : ℝ) + 1 := by
    have : ((c₁ i : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ j < (((c₂ i : ℕ) : ℝ) + 1) * (2⁻¹ : ℝ) ^ j :=
      lt_of_le_of_lt h1lo h2hi
    exact lt_of_mul_lt_mul_right this (le_of_lt h2pos)
  have hlt2 : ((c₂ i : ℕ) : ℝ) < ((c₁ i : ℕ) : ℝ) + 1 := by
    have : ((c₂ i : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ j < (((c₁ i : ℕ) : ℝ) + 1) * (2⁻¹ : ℝ) ^ j :=
      lt_of_le_of_lt h2lo h1hi
    exact lt_of_mul_lt_mul_right this (le_of_lt h2pos)
  have hn1 : (c₁ i : ℕ) < (c₂ i : ℕ) + 1 := by exact_mod_cast hlt1
  have hn2 : (c₂ i : ℕ) < (c₁ i : ℕ) + 1 := by exact_mod_cast hlt2
  omega

/-- Dyadic tree property: any two dyadic cubes are either disjoint or one contains the other. -/
lemma dyadicSet_disjoint_or_subset {n : ℕ} (q₁ q₂ : DyadicIdx n) :
    Disjoint (dyadicSet q₁) (dyadicSet q₂) ∨
      dyadicSet q₁ ⊆ dyadicSet q₂ ∨ dyadicSet q₂ ⊆ dyadicSet q₁ := by
  rcases le_total q₁.1 q₂.1 with h12 | h21
  · by_cases heq : dyadicAncestor h12 q₂.2 = q₁.2
    · right; right; dsimp [dyadicSet]; rw [← heq]; exact dyadicCube_subset_ancestor h12 q₂.2
    · left
      exact (dyadicCube_disjoint_of_ne heq).symm.mono_right (dyadicCube_subset_ancestor h12 q₂.2)
  · by_cases heq : dyadicAncestor h21 q₁.2 = q₂.2
    · right; left; dsimp [dyadicSet]; rw [← heq]; exact dyadicCube_subset_ancestor h21 q₁.2
    · left
      exact (dyadicCube_disjoint_of_ne heq).mono_left (dyadicCube_subset_ancestor h21 q₁.2)

/-- Children of a dyadic cube `(j, c)` at level `j + 1`, indexed by `b : Fin n → Fin 2`. -/
def dyadicChild {n j : ℕ} (c : Fin n → Fin (2 ^ j)) (b : Fin n → Fin 2) :
    Fin n → Fin (2 ^ (j + 1)) := fun i =>
  ⟨2 * (c i : ℕ) + (b i : ℕ), by
    have h1 := (c i).2
    have h2 := (b i).2
    rw [pow_succ]; omega⟩

lemma dyadicAncestor_child {n j : ℕ} (c : Fin n → Fin (2 ^ j)) (b : Fin n → Fin 2) :
    dyadicAncestor (Nat.le_succ j) (dyadicChild c b) = c := by
  ext i
  change (2 * (c i : ℕ) + (b i : ℕ)) / 2 ^ (j + 1 - j) = (c i : ℕ)
  have hsub : j + 1 - j = 1 := by omega
  have hb : (b i : ℕ) < 2 := (b i).2
  rw [hsub, pow_one]; omega

lemma dyadicCube_eq_iUnion_children {n j : ℕ} (c : Fin n → Fin (2 ^ j)) :
    dyadicCube n j c = ⋃ b : Fin n → Fin 2, dyadicCube n (j + 1) (dyadicChild c b) := by
  ext x
  constructor
  · intro hx
    have hsub := dyadicSet_subset_halfOpenUnitCube ⟨j, c⟩ hx
    let c' := dyadicCoord n (j + 1) x hsub
    have hx' := mem_dyadicCube_dyadicCoord (j := j + 1) hsub
    have hanc : dyadicAncestor (Nat.le_succ j) c' = c := by
      by_contra hne
      have hdisj := dyadicCube_disjoint_of_ne hne
      exact Set.disjoint_left.mp hdisj (dyadicCube_subset_ancestor (Nat.le_succ j) c' hx') hx
    let b : Fin n → Fin 2 := fun i => ⟨(c' i : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩
    have hc'_eq : dyadicChild c b = c' := by
      ext i
      have hi : (c' i : ℕ) / 2 ^ (j + 1 - j) = (c i : ℕ) := congrArg (fun f => (f i : ℕ)) hanc
      have hsub1 : j + 1 - j = 1 := by omega
      rw [hsub1, pow_one] at hi
      change 2 * (c i : ℕ) + (c' i : ℕ) % 2 = (c' i : ℕ)
      omega
    exact Set.mem_iUnion.mpr ⟨b, hc'_eq ▸ hx'⟩
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨b, hxb⟩
    have hsub := dyadicCube_subset_ancestor (Nat.le_succ j) (dyadicChild c b) hxb
    rwa [dyadicAncestor_child] at hsub

/-- Dyadic net Hausdorff content `M^s(E)` on `[0, 1)^n`. -/
noncomputable def dyadicContent (n : ℕ) (s : ℝ) (E : Set (Euc n)) : ℝ≥0∞ :=
  ⨅ (f : ℕ → DyadicIdx n) (_ : E ⊆ ⋃ i, dyadicSet (f i)), ∑' i : ℕ, dyadicWeight s (f i).1

lemma dyadicContent_mono {n : ℕ} {s : ℝ} {A B : Set (Euc n)} (hAB : A ⊆ B) :
    dyadicContent n s A ≤ dyadicContent n s B :=
  le_iInf₂ fun f hf => iInf₂_le f (hAB.trans hf)

lemma dyadicContent_empty {n : ℕ} {s : ℝ} (hs : 0 < s) :
    dyadicContent n s ∅ = 0 := by
  refine le_antisymm ?_ bot_le
  have hle : ∀ k : ℕ, dyadicContent n s ∅ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ) * s) / (1 - (2 : ℝ) ^ (-s))) := by
    intro k
    let f : ℕ → DyadicIdx n := fun i => ⟨k + i, fun _ => ⟨0, by positivity⟩⟩
    refine (iInf₂_le f (Set.empty_subset _)).trans ?_
    have hq_pos : (0 : ℝ) < (2 : ℝ) ^ (-s) := Real.rpow_pos_of_pos (by norm_num) _
    have hq_lt1 : (2 : ℝ) ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hterm : ∀ i : ℕ, dyadicWeight s (f i).1 =
        ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ) * s) * ((2 : ℝ) ^ (-s)) ^ i) := fun i => by
      dsimp [dyadicWeight, f]
      congr 1
      rw [inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
        ← Real.rpow_natCast (2 : ℝ) (k + i), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast ((2 : ℝ) ^ (-s)) i, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_add (by norm_num)]
      congr 1; push_cast; ring
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity)
      ((summable_geometric_of_lt_one (le_of_lt hq_pos) hq_lt1).mul_left _),
      tsum_mul_left, tsum_geometric_of_lt_one (le_of_lt hq_pos) hq_lt1, div_eq_mul_inv]
  have htend : Tendsto (fun k : ℕ => ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ) * s) / (1 - (2 : ℝ) ^ (-s))))
      atTop (𝓝 (ENNReal.ofReal 0)) := by
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    have hq_lt1 : (2 : ℝ) ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hq_pos : (0 : ℝ) < (2 : ℝ) ^ (-s) := Real.rpow_pos_of_pos (by norm_num) _
    have h1 : Tendsto (fun k : ℕ => ((2 : ℝ) ^ (-s)) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hq_pos) hq_lt1
    have heq : (fun k : ℕ => (2 : ℝ) ^ (-(k : ℝ) * s) / (1 - (2 : ℝ) ^ (-s))) =
        fun k : ℕ => ((2 : ℝ) ^ (-s)) ^ k / (1 - (2 : ℝ) ^ (-s)) := by
      funext k
      congr 1
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-s)) k, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    rw [heq]
    simpa [zero_div] using h1.div_const (1 - (2 : ℝ) ^ (-s))
  rw [ENNReal.ofReal_zero] at htend
  exact ge_of_tendsto htend (Eventually.of_forall hle)

lemma dyadicContent_iUnion_le {n : ℕ} {s : ℝ} (E : ℕ → Set (Euc n)) :
    dyadicContent n s (⋃ k : ℕ, E k) ≤ ∑' k : ℕ, dyadicContent n s (E k) := by
  by_cases htop : (∑' k : ℕ, dyadicContent n s (E k)) = ⊤
  · rw [htop]; exact le_top
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hstep : ∀ k : ℕ, ∃ f : ℕ → DyadicIdx n,
        E k ⊆ ⋃ i, dyadicSet (f i) ∧
        ∑' i : ℕ, dyadicWeight s (f i).1 < dyadicContent n s (E k) + (ε : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by
      intro k
      have hne_top : dyadicContent n s (E k) ≠ ⊤ :=
        ne_top_of_lt (lt_of_le_of_lt (le_tsum (fun j => dyadicContent n s (E j)) k)
          (lt_top_iff_ne_top.mpr htop))
      have hpos_k : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by
        have h1 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) := by exact_mod_cast hε
        have h2 : (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞) ^ (k + 1) := ENNReal.pow_pos (by simp) _
        exact ENNReal.mul_pos (ne_of_gt h1) (ne_of_gt h2)
      have hlt : dyadicContent n s (E k) <
          dyadicContent n s (E k) + (ε : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (k + 1) :=
        ENNReal.lt_add_right hne_top (ne_of_gt hpos_k)
      simpa [dyadicContent, iInf_lt_iff] using hlt
    choose f hf_cov hf_sum using hstep
    let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
    let g : ℕ → DyadicIdx n := fun m => f (e m).1 (e m).2
    have hg_cov : ⋃ k : ℕ, E k ⊆ ⋃ m : ℕ, dyadicSet (g m) := by
      intro x hx
      rcases Set.mem_iUnion.mp hx with ⟨k, hxk⟩
      rcases Set.mem_iUnion.mp (hf_cov k hxk) with ⟨i, hxi⟩
      refine Set.mem_iUnion.mpr ⟨e.symm (k, i), ?_⟩
      simpa [g] using hxi
    refine (iInf₂_le g hg_cov).trans ?_
    have hsum_eq : ∑' m : ℕ, dyadicWeight s (g m).1 =
        ∑' k : ℕ, ∑' i : ℕ, dyadicWeight s (f k i).1 := by
      rw [← tsum_prod' (f := fun p : ℕ × ℕ => dyadicWeight s (f p.1 p.2).1)]
      exact e.tsum_eq (fun p : ℕ × ℕ => dyadicWeight s (f p.1 p.2).1)
    rw [hsum_eq]
    calc ∑' k : ℕ, ∑' i : ℕ, dyadicWeight s (f k i).1
        ≤ ∑' k : ℕ, (dyadicContent n s (E k) + (ε : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (k + 1)) :=
          tsum_le_tsum fun k => le_of_lt (hf_sum k)
      _ = (∑' k : ℕ, dyadicContent n s (E k)) +
            (ε : ℝ≥0∞) * ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by
          rw [tsum_add, ENNReal.tsum_mul_left]
      _ = (∑' k : ℕ, dyadicContent n s (E k)) + (ε : ℝ≥0∞) := by
          congr 1
          have hgeom : ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) = 1 := by
            simp_rw [pow_succ']
            rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
            have h1 : (1 - (2 : ℝ≥0∞)⁻¹) = (2 : ℝ≥0∞)⁻¹ := by
              have : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := ENNReal.inv_two_add_inv_two
              exact ENNReal.sub_eq_of_eq_add (by simp) this.symm
            rw [h1, ENNReal.mul_inv_cancel (by simp) (by simp)]
          rw [hgeom, mul_one]

lemma dyadicContent_union_le {n : ℕ} {s : ℝ} (hs : 0 < s) (A B : Set (Euc n)) :
    dyadicContent n s (A ∪ B) ≤ dyadicContent n s A + dyadicContent n s B := by
  let F : ℕ → Set (Euc n) := fun i =>
    match i with
    | 0 => A
    | 1 => B
    | _ + 2 => ∅
  have hsub : A ∪ B ⊆ ⋃ i : ℕ, F i := by
    intro x hx; rcases hx with h | h
    · exact Set.mem_iUnion.mpr ⟨0, h⟩
    · exact Set.mem_iUnion.mpr ⟨1, h⟩
  refine (dyadicContent_mono hsub).trans ((dyadicContent_iUnion_le F).trans ?_)
  rw [tsum_eq_sum (s := {0, 1})]
  · simp [F]
  · intro i hi
    have hge2 : 2 ≤ i := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi; omega
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
    simp [F, dyadicContent_empty hs]

lemma dyadicContent_biUnion_finset_le {n : ℕ} {s : ℝ} (hs : 0 < s) {ι : Type*}
    (S : Finset ι) (F : ι → Set (Euc n)) :
    dyadicContent n s (⋃ i ∈ S, F i) ≤ ∑ i ∈ S, dyadicContent n s (F i) := by
  classical
  refine Finset.induction_on S (by simp [dyadicContent_empty hs]) fun a S' ha ih => ?_
  rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
  exact (dyadicContent_union_le hs _ _).trans (add_le_add le_rfl ih)

lemma dyadicContent_dyadicSet_le {n : ℕ} {s : ℝ} (hs : 0 < s) (q : DyadicIdx n) :
    dyadicContent n s (dyadicSet q) ≤ dyadicWeight s q.1 := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε_pos : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) := by exact_mod_cast hε
  obtain ⟨g, _, hg_lt⟩ : ∃ g : ℕ → DyadicIdx n, (∅ : Set (Euc n)) ⊆ ⋃ i, dyadicSet (g i) ∧
      ∑' i : ℕ, dyadicWeight s (g i).1 < (ε : ℝ≥0∞) := by
    have hlt : dyadicContent n s ∅ < (ε : ℝ≥0∞) := (dyadicContent_empty (n := n) hs) ▸ hε_pos
    simpa [dyadicContent, iInf_lt_iff] using hlt
  let f : ℕ → DyadicIdx n := fun i =>
    match i with
    | 0 => q
    | k + 1 => g k
  have hf_cov : dyadicSet q ⊆ ⋃ i : ℕ, dyadicSet (f i) := fun x hx =>
    Set.mem_iUnion.mpr ⟨0, hx⟩
  refine (iInf₂_le f hf_cov).trans ?_
  have hsum_le : ∑' i : ℕ, dyadicWeight s (f i).1 ≤
      dyadicWeight s q.1 + ∑' i : ℕ, dyadicWeight s (g i).1 := by
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun S => ?_
    let S' : Finset ℕ := (S.erase 0).image (fun k => k - 1)
    calc ∑ i ∈ S, dyadicWeight s (f i).1
        ≤ dyadicWeight s (f 0).1 + ∑ i ∈ S.erase 0, dyadicWeight s (f i).1 := by
          by_cases h0 : 0 ∈ S
          · rw [Finset.add_sum_erase S (fun i => dyadicWeight s (f i).1) h0]
          · rw [Finset.erase_eq_of_notMem h0]; exact le_add_self
      _ = dyadicWeight s q.1 + ∑ j ∈ S', dyadicWeight s (g j).1 := by
          congr 1
          refine Finset.sum_bij (fun i _ => i - 1)
            (fun i hi => Finset.mem_image_of_mem _ hi)
            (fun i₁ hi₁ i₂ hi₂ heq => by
              have h1 := (Finset.mem_erase.mp hi₁).1; have h2 := (Finset.mem_erase.mp hi₂).1; omega)
            (fun j hj => by
              rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩)
            (fun i hi => by
              have h0 := (Finset.mem_erase.mp hi).1
              obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
              simp [f])
      _ ≤ dyadicWeight s q.1 + ∑' j : ℕ, dyadicWeight s (g j).1 := by gcongr; exact sum_le_tsum S'
  exact hsum_le.trans (add_le_add le_rfl (le_of_lt hg_lt))

lemma dyadicContent_le_of_finset {n : ℕ} {s : ℝ} (hs : 0 < s) {E : Set (Euc n)}
    (S : Finset (DyadicIdx n)) (hcov : E ⊆ ⋃ q ∈ S, dyadicSet q) :
    dyadicContent n s E ≤ ∑ q ∈ S, dyadicWeight s q.1 := by
  calc dyadicContent n s E
      ≤ dyadicContent n s (⋃ q ∈ S, dyadicSet q) := dyadicContent_mono hcov
    _ ≤ ∑ q ∈ S, dyadicContent n s (dyadicSet q) := dyadicContent_biUnion_finset_le hs S dyadicSet
    _ ≤ ∑ q ∈ S, dyadicWeight s q.1 := Finset.sum_le_sum fun q _ => dyadicContent_dyadicSet_le hs q

lemma dyadicContent_le_weight {n : ℕ} {s : ℝ} (hs : 0 < s) (E : Set (Euc n)) (q : DyadicIdx n) :
    dyadicContent n s (E ∩ dyadicSet q) ≤ dyadicWeight s q.1 :=
  (dyadicContent_mono Set.inter_subset_right).trans (dyadicContent_dyadicSet_le hs q)

/-- Exact child-min identity for dyadic net content (Mattila / Davies):
`M^s(E ∩ Q) = min(weight(Q), ∑_{Q' child of Q} M^s(E ∩ Q'))`. -/
lemma dyadicContent_inter_eq_min_children {n : ℕ} {s : ℝ} (hs : 0 < s)
    (E : Set (Euc n)) (j : ℕ) (c : Fin n → Fin (2 ^ j)) :
    dyadicContent n s (E ∩ dyadicCube n j c) =
      min (dyadicWeight s j)
        (∑ b : Fin n → Fin 2, dyadicContent n s (E ∩ dyadicCube n (j + 1) (dyadicChild c b))) := by
  apply le_antisymm
  · refine le_min (dyadicContent_le_weight hs E ⟨j, c⟩) ?_
    -- Subadditivity over the finite family of 2^n children
    have hunion : E ∩ dyadicCube n j c =
        ⋃ b ∈ (Finset.univ : Finset (Fin n → Fin 2)),
          (E ∩ dyadicCube n (j + 1) (dyadicChild c b)) := by
      rw [dyadicCube_eq_iUnion_children, Set.inter_iUnion]
      ext x; simp
    rw [hunion]
    exact dyadicContent_biUnion_finset_le hs Finset.univ
      (fun b => E ∩ dyadicCube n (j + 1) (dyadicChild c b))
  · refine le_iInf₂ fun f hf => ?_
    -- Either some f i has level ≤ j and meets Q (so weight ≥ weight j), or all cubes meeting Q are subcubes of children
    by_cases hbig : ∃ i : ℕ, (f i).1 ≤ j ∧ (dyadicSet (f i) ∩ dyadicCube n j c).Nonempty
    · obtain ⟨i, hle, _⟩ := hbig
      refine (min_le_left _ _).trans ?_
      have hw : dyadicWeight s j ≤ dyadicWeight s (f i).1 := by
        dsimp [dyadicWeight]
        apply ENNReal.ofReal_le_ofReal
        exact Real.rpow_le_rpow (by positivity)
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) hle) (le_of_lt hs)
      exact hw.trans (le_tsum (fun k => dyadicWeight s (f k).1) i)
    · push Not at hbig
      refine (min_le_right _ _).trans ?_
      -- Partition {i | dyadicSet (f i) meets Q} by which child b it lies inside
      have hchild_of : ∀ i : ℕ, (dyadicSet (f i) ∩ dyadicCube n j c).Nonempty →
          ∃ b : Fin n → Fin 2, dyadicSet (f i) ⊆ dyadicCube n (j + 1) (dyadicChild c b) := by
        intro i hne
        have hgt : j + 1 ≤ (f i).1 := by
          by_contra hnot
          have hle : (f i).1 ≤ j := by omega
          exact Set.not_nonempty_iff_eq_empty.mpr (hbig i hle) hne
        obtain ⟨x, hxf, hxq⟩ := hne
        rw [dyadicCube_eq_iUnion_children] at hxq
        rcases Set.mem_iUnion.mp hxq with ⟨b, hxb⟩
        refine ⟨b, ?_⟩
        rcases dyadicSet_disjoint_or_subset (f i) ⟨j + 1, dyadicChild c b⟩ with hdisj | hsub | hsup
        · exact absurd hxb (Set.disjoint_left.mp hdisj hxf)
        · exact hsub
        · -- Cannot have j + 1 ≤ (f i).1 and strict superset; if equal levels, same index
          have hanc : dyadicAncestor hgt (f i).2 = dyadicChild c b := by
            by_contra hne_anc
            have hdisj := dyadicCube_disjoint_of_ne hne_anc
            exact Set.disjoint_left.mp hdisj (dyadicCube_subset_ancestor hgt (f i).2 hxf) hxb
          rw [← hanc]; exact dyadicCube_subset_ancestor hgt (f i).2
      -- For each child b, collect the indices i with dyadicSet (f i) ⊆ child b
      classical
      have hle_b : ∀ b : Fin n → Fin 2,
          dyadicContent n s (E ∩ dyadicCube n (j + 1) (dyadicChild c b)) ≤
            ∑' i : ℕ, if dyadicSet (f i) ⊆ dyadicCube n (j + 1) (dyadicChild c b)
              then dyadicWeight s (f i).1 else 0 := by
        intro b
        refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
        have hε_pos : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) := by exact_mod_cast hε
        obtain ⟨g, _, hg_lt⟩ : ∃ g : ℕ → DyadicIdx n, (∅ : Set (Euc n)) ⊆ ⋃ i, dyadicSet (g i) ∧
            ∑' i : ℕ, dyadicWeight s (g i).1 < (ε : ℝ≥0∞) := by
          have hlt : dyadicContent n s ∅ < (ε : ℝ≥0∞) := (dyadicContent_empty (n := n) hs) ▸ hε_pos
          simpa [dyadicContent, iInf_lt_iff] using hlt
        let h_cov : ℕ → DyadicIdx n := fun i =>
          if dyadicSet (f i) ⊆ dyadicCube n (j + 1) (dyadicChild c b) then f i else g i
        have hh_cov : E ∩ dyadicCube n (j + 1) (dyadicChild c b) ⊆ ⋃ i, dyadicSet (h_cov i) := by
          intro x ⟨hxE, hxb⟩
          have hxq : x ∈ dyadicCube n j c := by
            rw [dyadicCube_eq_iUnion_children]; exact Set.mem_iUnion.mpr ⟨b, hxb⟩
          rcases Set.mem_iUnion.mp (hf ⟨hxE, hxq⟩) with ⟨i, hxi⟩
          obtain ⟨b', hb'⟩ := hchild_of i ⟨x, hxi, hxq⟩
          have hbb' : b' = b := by
            by_contra hne
            have hne_ch : dyadicChild c b' ≠ dyadicChild c b := by
              intro heq; apply hne; ext r
              have hr := congrArg (fun fn => (fn r : ℕ)) heq
              change 2 * (c r : ℕ) + (b' r : ℕ) = 2 * (c r : ℕ) + (b r : ℕ) at hr
              omega
            exact Set.disjoint_left.mp (dyadicCube_disjoint_of_ne hne_ch) (hb' hxi) hxb
          subst hbb'
          exact Set.mem_iUnion.mpr ⟨i, by simp [h_cov, hb', hxi]⟩
        refine (iInf₂_le h_cov hh_cov).trans ?_
        have hpt : ∀ i : ℕ, dyadicWeight s (h_cov i).1 ≤
            (if dyadicSet (f i) ⊆ dyadicCube n (j + 1) (dyadicChild c b)
              then dyadicWeight s (f i).1 else 0) + dyadicWeight s (g i).1 := fun i => by
          dsimp [h_cov]; split_ifs <;> simp
        calc ∑' i : ℕ, dyadicWeight s (h_cov i).1
            ≤ ∑' i : ℕ, ((if dyadicSet (f i) ⊆ dyadicCube n (j + 1) (dyadicChild c b)
                then dyadicWeight s (f i).1 else 0) + dyadicWeight s (g i).1) :=
              tsum_le_tsum hpt
          _ = (∑' i : ℕ, if dyadicSet (f i) ⊆ dyadicCube n (j + 1) (dyadicChild c b)
                then dyadicWeight s (f i).1 else 0) + ∑' i : ℕ, dyadicWeight s (g i).1 :=
              tsum_add
          _ ≤ (∑' i : ℕ, if dyadicSet (f i) ⊆ dyadicCube n (j + 1) (dyadicChild c b)
                then dyadicWeight s (f i).1 else 0) + (ε : ℝ≥0∞) := by gcongr
      classical
      have hsum_tsum_comm : ∀ (S : Finset (Fin n → Fin 2)) (g : (Fin n → Fin 2) → ℕ → ℝ≥0∞),
          ∑ b ∈ S, ∑' i : ℕ, g b i = ∑' i : ℕ, ∑ b ∈ S, g b i := fun S g => by
        refine Finset.induction_on S (by simp) fun b₀ S' hb₀ ih => ?_
        rw [Finset.sum_insert hb₀, ih, ← tsum_add]
        congr 1; funext i; rw [Finset.sum_insert hb₀]
      calc ∑ b : Fin n → Fin 2, dyadicContent n s (E ∩ dyadicCube n (j + 1) (dyadicChild c b))
          ≤ ∑ b : Fin n → Fin 2, ∑' i : ℕ,
              (if dyadicSet (f i) ⊆ dyadicCube n (j + 1) (dyadicChild c b)
                then dyadicWeight s (f i).1 else 0) :=
            Finset.sum_le_sum fun b _ => hle_b b
        _ = ∑' i : ℕ, ∑ b : Fin n → Fin 2,
              (if dyadicSet (f i) ⊆ dyadicCube n (j + 1) (dyadicChild c b)
                then dyadicWeight s (f i).1 else 0) :=
            hsum_tsum_comm Finset.univ _
        _ ≤ ∑' i : ℕ, dyadicWeight s (f i).1 := by
            refine tsum_le_tsum fun i => ?_
            -- Each nonempty dyadicSet (f i) lies in at most one child b
            have hne_fi : (dyadicSet (f i)).Nonempty := by
              refine ⟨WithLp.toLp 2 (fun r => (((f i).2 r : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ (f i).1), fun r => ?_⟩
              have hpos : (0 : ℝ) < (2⁻¹ : ℝ) ^ (f i).1 := by positivity
              constructor
              · exact le_rfl
              · change (((f i).2 r : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ (f i).1 <
                  ((((f i).2 r : ℕ) : ℝ) + 1) * (2⁻¹ : ℝ) ^ (f i).1
                nlinarith
            by_cases hex : ∃ b : Fin n → Fin 2, dyadicSet (f i) ⊆ dyadicCube n (j + 1) (dyadicChild c b)
            · obtain ⟨b₀, hb₀⟩ := hex
              rw [Finset.sum_eq_single b₀]
              · simp [hb₀]
              · intro b _ hbb₀
                have hnot : ¬ dyadicSet (f i) ⊆ dyadicCube n (j + 1) (dyadicChild c b) := by
                  intro hsub
                  obtain ⟨x, hx⟩ := hne_fi
                  have hne_ch : dyadicChild c b ≠ dyadicChild c b₀ := by
                    intro heq; apply hbb₀; ext r
                    have hr := congrArg (fun fn => (fn r : ℕ)) heq
                    change 2 * (c r : ℕ) + (b r : ℕ) = 2 * (c r : ℕ) + (b₀ r : ℕ) at hr
                    omega
                  exact Set.disjoint_left.mp (dyadicCube_disjoint_of_ne hne_ch) (hsub hx) (hb₀ hx)
                simp [hnot]
              · intro hmem; exact absurd (Finset.mem_univ b₀) hmem
            · push Not at hex
              simp [hex]

/-! ### 2. Increasing-union continuity of dyadic net content (Davies 1956) -/

/-- Increasing-union continuity: for any increasing sequence `B 0 ⊆ B 1 ⊆ ...` in `[0, 1)^n`,
`dyadicContent n s (⋃ k, B k) = ⨆ k, dyadicContent n s (B k)`. -/
theorem dyadicContent_iUnion_mono {n : ℕ} {s : ℝ} (hs : 0 < s)
    (B : ℕ → Set (Euc n)) (hmono : Monotone B) (hsub : ∀ k, B k ⊆ halfOpenUnitCube n) :
    dyadicContent n s (⋃ k : ℕ, B k) = ⨆ k : ℕ, dyadicContent n s (B k) := by
  apply le_antisymm _ (iSup_le fun k => dyadicContent_mono (Set.subset_iUnion B k))
  let L : ℝ≥0∞ := ⨆ k : ℕ, dyadicContent n s (B k)
  by_cases hLtop : L = ⊤
  · change dyadicContent n s (⋃ k : ℕ, B k) ≤ L
    rw [hLtop]; exact le_top
  -- Define f(q) = ⨆ k, dyadicContent n s (B k ∩ dyadicSet q)
  let f : DyadicIdx n → ℝ≥0∞ := fun q => ⨆ k : ℕ, dyadicContent n s (B k ∩ dyadicSet q)
  have hf_root : f ⟨0, fun _ => ⟨0, by norm_num⟩⟩ = L := by
    dsimp [f, L]
    congr 1; funext k; congr 1
    exact Set.inter_eq_left.mpr fun x hx i => by
      simpa [dyadicSet, dyadicCube] using hsub k hx i
  -- Exact child-min identity for f
  have hf_min : ∀ (j : ℕ) (c : Fin n → Fin (2 ^ j)),
      f ⟨j, c⟩ = min (dyadicWeight s j)
        (∑ b : Fin n → Fin 2, f ⟨j + 1, dyadicChild c b⟩) := by
    intro j c
    have hstep : ∀ k : ℕ, dyadicContent n s (B k ∩ dyadicCube n j c) =
        min (dyadicWeight s j)
          (∑ b : Fin n → Fin 2, dyadicContent n s (B k ∩ dyadicCube n (j + 1) (dyadicChild c b))) :=
      fun k => dyadicContent_inter_eq_min_children hs (B k) j c
    apply le_antisymm
    · refine iSup_le fun k => ?_
      change dyadicContent n s (B k ∩ dyadicCube n j c) ≤ _
      rw [hstep k]
      exact min_le_min le_rfl (Finset.sum_le_sum fun b _ => le_iSup
        (fun m => dyadicContent n s (B m ∩ dyadicSet ⟨j + 1, dyadicChild c b⟩)) k)
    · have hsum_iSup : ∑ b : Fin n → Fin 2, f ⟨j + 1, dyadicChild c b⟩ =
          ⨆ k : ℕ, ∑ b : Fin n → Fin 2,
            dyadicContent n s (B k ∩ dyadicCube n (j + 1) (dyadicChild c b)) := by
        apply le_antisymm
        · suffices ∀ (S : Finset (Fin n → Fin 2)),
              ∑ b ∈ S, f ⟨j + 1, dyadicChild c b⟩ ≤
                ⨆ k : ℕ, ∑ b ∈ S, dyadicContent n s (B k ∩ dyadicCube n (j + 1) (dyadicChild c b)) by
            exact this Finset.univ
          intro S
          classical
          refine Finset.induction_on S (by simp) fun b₀ S' hb₀ ih => ?_
          rw [Finset.sum_insert hb₀]
          refine (add_le_add le_rfl ih).trans ?_
          dsimp only [f]
          rw [ENNReal.iSup_add]
          refine iSup_le fun k₁ => ?_
          rw [ENNReal.add_iSup]
          refine iSup_le fun k₂ => ?_
          refine le_iSup_of_le (max k₁ k₂) ?_
          rw [Finset.sum_insert hb₀]
          exact add_le_add
            (dyadicContent_mono (Set.inter_subset_inter_left _ (hmono (le_max_left k₁ k₂))))
            (Finset.sum_le_sum fun b _ =>
              dyadicContent_mono (Set.inter_subset_inter_left _ (hmono (le_max_right k₁ k₂))))
        · refine iSup_le fun k => Finset.sum_le_sum fun b _ => ?_
          exact le_iSup (fun m => dyadicContent n s (B m ∩ dyadicSet ⟨j + 1, dyadicChild c b⟩)) k
      rw [hsum_iSup]
      have hmin_iSup : min (dyadicWeight s j)
          (⨆ k : ℕ, ∑ b : Fin n → Fin 2,
            dyadicContent n s (B k ∩ dyadicCube n (j + 1) (dyadicChild c b))) ≤
          ⨆ k : ℕ, min (dyadicWeight s j)
            (∑ b : Fin n → Fin 2,
              dyadicContent n s (B k ∩ dyadicCube n (j + 1) (dyadicChild c b))) := by
        let u : ℕ → ℝ≥0∞ := fun k =>
          ∑ b : Fin n → Fin 2, dyadicContent n s (B k ∩ dyadicCube n (j + 1) (dyadicChild c b))
        change min (dyadicWeight s j) (⨆ k, u k) ≤ ⨆ k, min (dyadicWeight s j) (u k)
        by_cases hle : dyadicWeight s j ≤ ⨆ k, u k
        · by_cases hlt : ∀ k, u k < dyadicWeight s j
          · rw [min_eq_left hle]
            exact hle.trans (iSup_mono fun k => by rw [min_eq_right (le_of_lt (hlt k))])
          · push Not at hlt; obtain ⟨k₀, hk₀⟩ := hlt
            exact (min_le_left _ _).trans (le_iSup_of_le k₀ (by rw [min_eq_left hk₀]))
        · rw [min_eq_right (le_of_not_ge hle)]
          refine iSup_le fun k => le_iSup_of_le k ?_
          rw [min_eq_right ((le_iSup u k).trans (le_of_not_ge hle))]
      refine hmin_iSup.trans (iSup_mono fun k => ?_)
      change min (dyadicWeight s j) _ ≤ dyadicContent n s (B k ∩ dyadicCube n j c)
      rw [← hstep k]
  -- For any θ ∈ (0, 1), collect maximal cubes Q with f Q ≥ θ * weight Q
  suffices htheta : ∀ θ : ℝ≥0, 0 < θ → θ < 1 →
      dyadicContent n s (⋃ k : ℕ, B k) ≤ (θ : ℝ≥0∞)⁻¹ * L by
    by_contra hgt
    push Not at hgt
    let half : ℝ≥0 := ⟨1 / 2, by norm_num⟩
    have hhalf_pos : (0 : ℝ≥0) < half := by exact_mod_cast (by norm_num : (0 : ℝ) < 1 / 2)
    have hhalf_lt1 : half < 1 := by exact_mod_cast (by norm_num : (1 / 2 : ℝ) < 1)
    have hhalf_ne0 : (half : ℝ≥0∞) ≠ 0 := by exact_mod_cast ne_of_gt hhalf_pos
    have hL_real : L.toReal < (dyadicContent n s (⋃ k, B k)).toReal ∨
        dyadicContent n s (⋃ k, B k) = ⊤ := by
      by_cases ht : dyadicContent n s (⋃ k, B k) = ⊤
      · exact Or.inr ht
      · exact Or.inl ((ENNReal.toReal_lt_toReal hLtop ht).mpr hgt)
    rcases hL_real with hlt | htop_u
    · by_cases hL0 : L = 0
      · have h1 := htheta half hhalf_pos hhalf_lt1
        rw [hL0, mul_zero] at h1
        exact not_lt_of_ge h1 (hL0 ▸ hgt)
      · have hLpos : 0 < L.toReal := ENNReal.toReal_pos hL0 hLtop
        set θ_r : ℝ := (L.toReal / (dyadicContent n s (⋃ k, B k)).toReal + 1) / 2
        have hfrac_lt1 : L.toReal / (dyadicContent n s (⋃ k, B k)).toReal < 1 :=
          (div_lt_one (by linarith)).mpr hlt
        have hθ_pos : 0 < θ_r := by dsimp [θ_r]; positivity
        have hθ_lt1 : θ_r < 1 := by dsimp [θ_r]; linarith
        let θ : ℝ≥0 := ⟨θ_r, le_of_lt hθ_pos⟩
        have hθ_nn_pos : (0 : ℝ≥0) < θ := hθ_pos
        have hθ_nn_lt1 : θ < 1 := hθ_lt1
        have hθ_ne0 : (θ : ℝ≥0∞) ≠ 0 := by exact_mod_cast ne_of_gt hθ_nn_pos
        have hbound := htheta θ hθ_nn_pos hθ_nn_lt1
        have hne_top : dyadicContent n s (⋃ k, B k) ≠ ⊤ :=
          ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hθ_ne0) hLtop) hbound
        have hboundR : (dyadicContent n s (⋃ k, B k)).toReal ≤ θ_r⁻¹ * L.toReal := by
          have h1 := (ENNReal.toReal_le_toReal hne_top
            (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hθ_ne0) hLtop)).mpr hbound
          rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.coe_toReal] at h1
          exact h1
        have hmul : θ_r * (dyadicContent n s (⋃ k, B k)).toReal ≤ L.toReal := by
          have := mul_le_mul_of_nonneg_left hboundR (le_of_lt hθ_pos)
          rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hθ_pos), one_mul] at this
        have hcontra : L.toReal < θ_r * (dyadicContent n s (⋃ k, B k)).toReal := by
          have h1 : L.toReal / (dyadicContent n s (⋃ k, B k)).toReal < θ_r := by
            dsimp [θ_r]; linarith
          exact (div_lt_iff₀ (by linarith)).mp h1
        linarith
    · have h1 := htheta half hhalf_pos hhalf_lt1
      rw [htop_u] at h1
      have hne_top : (half : ℝ≥0∞)⁻¹ * L ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hhalf_ne0) hLtop
      exact hne_top (top_le_iff.mp h1)
  intro θ hθ_pos hθ_lt1
  classical
  -- Predicate: q is "heavy" (f q ≥ θ * weight q) and no strict ancestor is heavy
  let heavy : DyadicIdx n → Prop := fun q => (θ : ℝ≥0∞) * dyadicWeight s q.1 ≤ f q
  let isMaxHeavy : DyadicIdx n → Prop := fun q =>
    heavy q ∧ ∀ (k : ℕ) (hk : k < q.1), ¬ heavy ⟨k, dyadicAncestor (le_of_lt hk) q.2⟩
  -- For any finite set S of maximal heavy cubes of level ≤ j + d, sum of f over descendants of (j, c) ≤ f (j, c)
  have htree_fin : ∀ (d : ℕ) (S : Finset (DyadicIdx n))
      (_hS_max : ∀ q ∈ S, isMaxHeavy q) (j : ℕ) (c : Fin n → Fin (2 ^ j))
      (_hS_lvl : ∀ q ∈ S, q.1 ≤ j + d),
      ∑ q ∈ S, (if h : j ≤ q.1 then (if dyadicAncestor h q.2 = c then f q else 0) else 0) ≤
        f ⟨j, c⟩ := by
    intro d
    induction d with
    | zero =>
      intro S hS_max j c hS_lvl
      have hsub_single : ∀ q ∈ S,
          (if h : j ≤ q.1 then (if dyadicAncestor h q.2 = c then f q else 0) else 0) =
          if q = ⟨j, c⟩ then f ⟨j, c⟩ else 0 := by
        intro q hqS
        have hle := hS_lvl q hqS
        by_cases hqeq : q = ⟨j, c⟩
        · subst hqeq
          have hanc_id : dyadicAncestor le_rfl c = c := by
            ext i; change (c i : ℕ) / 2 ^ (j - j) = _; simp
          simp [hanc_id]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hqeq)]
          by_cases hj : j ≤ q.1
          · simp only [hj, ↓reduceDIte]
            by_cases hanc : dyadicAncestor hj q.2 = c
            · exfalso; apply hqeq
              cases q with | mk r c' =>
              dsimp at hle hj hanc
              have hrj : r = j := by omega
              subst hrj
              have hanc_id : dyadicAncestor hj c' = c' := by
                ext i; change (c' i : ℕ) / 2 ^ (_ - _) = _; simp
              rw [hanc_id] at hanc; subst hanc; rfl
            · simp [hanc]
          · simp [hj]
      rw [Finset.sum_congr rfl hsub_single]
      by_cases hmem : ⟨j, c⟩ ∈ S
      · rw [Finset.sum_ite_eq' S ⟨j, c⟩, ite_eq_left_iff.mpr (fun h => absurd hmem h)]
      · rw [Finset.sum_ite_eq' S ⟨j, c⟩, ite_eq_right_iff.mpr (fun h => absurd h hmem)]; exact bot_le
    | succ d ih =>
      intro S hS_max j c hS_lvl
      by_cases hheavy : heavy ⟨j, c⟩
      · have hsub_single : ∀ q ∈ S,
            (if h : j ≤ q.1 then (if dyadicAncestor h q.2 = c then f q else 0) else 0) =
            if q = ⟨j, c⟩ then f ⟨j, c⟩ else 0 := by
          intro q hqS
          by_cases hqeq : q = ⟨j, c⟩
          · subst hqeq
            have hanc_id : dyadicAncestor le_rfl c = c := by
              ext i; change (c i : ℕ) / 2 ^ (j - j) = _; simp
            simp [hanc_id]
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hqeq)]
            by_cases hj : j ≤ q.1
            · simp only [hj, ↓reduceDIte]
              by_cases hanc : dyadicAncestor hj q.2 = c
              · exfalso
                rcases eq_or_lt_of_le hj with hjeq | hjlt
                · apply hqeq
                  cases q with | mk r c' =>
                  dsimp at hjeq hanc; subst hjeq
                  have hanc_id : dyadicAncestor hj c' = c' := by
                    ext i; change (c' i : ℕ) / 2 ^ (_ - _) = _; simp
                  rw [hanc_id] at hanc; subst hanc; rfl
                · have hnot := (hS_max q hqS).2 j hjlt
                  rw [hanc] at hnot
                  exact hnot hheavy
              · simp [hanc]
            · simp [hj]
        rw [Finset.sum_congr rfl hsub_single]
        by_cases hmem : ⟨j, c⟩ ∈ S
        · rw [Finset.sum_ite_eq' S ⟨j, c⟩, ite_eq_left_iff.mpr (fun h => absurd hmem h)]
        · rw [Finset.sum_ite_eq' S ⟨j, c⟩, ite_eq_right_iff.mpr (fun h => absurd h hmem)]; exact bot_le
      · have hlt_w : f ⟨j, c⟩ < dyadicWeight s j := by
          have hlt1 : f ⟨j, c⟩ < (θ : ℝ≥0∞) * dyadicWeight s j := not_le.mp hheavy
          have hle2 : (θ : ℝ≥0∞) * dyadicWeight s j ≤ 1 * dyadicWeight s j := by
            gcongr; exact_mod_cast le_of_lt hθ_lt1
          rw [one_mul] at hle2
          exact lt_of_lt_of_le hlt1 hle2
        have hsum_eq : f ⟨j, c⟩ = ∑ b : Fin n → Fin 2, f ⟨j + 1, dyadicChild c b⟩ := by
          have hm := hf_min j c
          by_cases hle : dyadicWeight s j ≤ ∑ b : Fin n → Fin 2, f ⟨j + 1, dyadicChild c b⟩
          · rw [min_eq_left hle] at hm; exact absurd hm.ge (not_le.mpr hlt_w)
          · rw [min_eq_right (le_of_not_ge hle)] at hm; exact hm
        rw [hsum_eq]
        have hsplit : ∀ q ∈ S,
            (if h : j ≤ q.1 then (if dyadicAncestor h q.2 = c then f q else 0) else 0) =
            ∑ b : Fin n → Fin 2,
              if h : j + 1 ≤ q.1 then (if dyadicAncestor h q.2 = dyadicChild c b then f q else 0)
              else 0 := by
          intro q hqS
          by_cases hj : j ≤ q.1
          · by_cases hanc : dyadicAncestor hj q.2 = c
            · have hj1 : j + 1 ≤ q.1 := by
                rcases eq_or_lt_of_le hj with hjeq | hjlt
                · exfalso
                  cases q with | mk r c' =>
                  dsimp at hjeq hanc; subst hjeq
                  have hanc_id : dyadicAncestor hj c' = c' := by
                    ext i; change (c' i : ℕ) / 2 ^ (_ - _) = _; simp
                  rw [hanc_id] at hanc; subst hanc
                  exact hheavy (hS_max ⟨j, c'⟩ hqS).1
                · omega
              simp only [hj, ↓reduceDIte, hanc, ↓reduceIte, hj1]
              set c₁ := dyadicAncestor hj1 q.2
              have hc₁_anc : dyadicAncestor (Nat.le_succ j) c₁ = c := by
                rw [← hanc]; ext i
                change ((q.2 i : ℕ) / 2 ^ (q.1 - (j + 1))) / 2 ^ (j + 1 - j) = (q.2 i : ℕ) / 2 ^ (q.1 - j)
                rw [Nat.div_div_eq_div_mul, ← pow_add]; congr 2; omega
              let b₀ : Fin n → Fin 2 := fun i => ⟨(c₁ i : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩
              have hc₁_eq : dyadicChild c b₀ = c₁ := by
                ext i
                have hi := congrArg (fun fn => (fn i : ℕ)) hc₁_anc
                change (c₁ i : ℕ) / 2 ^ (j + 1 - j) = (c i : ℕ) at hi
                have hsub1 : j + 1 - j = 1 := by omega
                rw [hsub1, pow_one] at hi
                change 2 * (c i : ℕ) + (c₁ i : ℕ) % 2 = (c₁ i : ℕ); omega
              rw [Finset.sum_eq_single b₀]
              · simp [c₁, hc₁_eq]
              · intro b _ hbb₀
                have hne_ch : c₁ ≠ dyadicChild c b := by
                  rw [← hc₁_eq]; intro heq; apply hbb₀; ext r
                  have hr := congrArg (fun fn => (fn r : ℕ)) heq
                  change 2 * (c r : ℕ) + (b₀ r : ℕ) = 2 * (c r : ℕ) + (b r : ℕ) at hr
                  omega
                simp [c₁, hne_ch]
              · intro hmem; exact absurd (Finset.mem_univ b₀) hmem
            · simp only [hj, ↓reduceDIte, hanc, ↓reduceIte]
              symm; refine Finset.sum_eq_zero fun b _ => ?_
              split_ifs with hj1 hb
              · exfalso; apply hanc
                have h1 : dyadicAncestor (Nat.le_succ j) (dyadicAncestor hj1 q.2) = dyadicAncestor hj q.2 := by
                  ext i
                  change ((q.2 i : ℕ) / 2 ^ (q.1 - (j + 1))) / 2 ^ (j + 1 - j) = (q.2 i : ℕ) / 2 ^ (q.1 - j)
                  rw [Nat.div_div_eq_div_mul, ← pow_add]; congr 2; omega
                rw [← h1, hb, dyadicAncestor_child]
              · rfl
              · rfl
          · have hnot1 : ¬ j + 1 ≤ q.1 := by omega
            simp [hj, hnot1]
        rw [Finset.sum_congr rfl hsplit, Finset.sum_comm]
        refine Finset.sum_le_sum fun b _ => ih S hS_max (j + 1) (dyadicChild c b) fun q hq => by
          have := hS_lvl q hq; omega
  -- Sum of weights over all maximal heavy cubes is ≤ θ⁻¹ * L
  let U_heavy : Set (Euc n) := ⋃ (q : DyadicIdx n) (_ : isMaxHeavy q), dyadicSet q
  have hU_content : dyadicContent n s U_heavy ≤ (θ : ℝ≥0∞)⁻¹ * L := by
    have hsum_max : ∑' q : DyadicIdx n, (if isMaxHeavy q then dyadicWeight s q.1 else 0) ≤
        (θ : ℝ≥0∞)⁻¹ * L := by
      rw [tsum_eq_iSup_sum]
      refine iSup_le fun S0 => ?_
      let S : Finset (DyadicIdx n) := S0.filter isMaxHeavy
      have hsum_eq : ∑ q ∈ S0, (if isMaxHeavy q then dyadicWeight s q.1 else 0) =
          ∑ q ∈ S, dyadicWeight s q.1 := by
        rw [Finset.sum_filter]
      rw [hsum_eq]
      let d : ℕ := S.sup (fun q => q.1)
      have hS_max : ∀ q ∈ S, isMaxHeavy q := fun q hq => (Finset.mem_filter.mp hq).2
      have hS_lvl : ∀ q ∈ S, q.1 ≤ 0 + d := fun q hq => by
        rw [zero_add]; exact Finset.le_sup (f := fun q : DyadicIdx n => q.1) hq
      have hstep_fin := htree_fin d S hS_max 0 (fun _ => ⟨0, by norm_num⟩) hS_lvl
      have hmul : (θ : ℝ≥0∞) * ∑ q ∈ S, dyadicWeight s q.1 ≤ L := by
        rw [Finset.mul_sum]
        calc ∑ q ∈ S, (θ : ℝ≥0∞) * dyadicWeight s q.1
            ≤ ∑ q ∈ S, (if h : 0 ≤ q.1 then
                (if dyadicAncestor h q.2 = (fun _ => ⟨0, by norm_num⟩) then f q else 0) else 0) := by
              refine Finset.sum_le_sum fun q hqS => ?_
              have hanc0 : dyadicAncestor (Nat.zero_le q.1) q.2 = fun _ => ⟨0, by norm_num⟩ := by
                ext i
                have hlt := (dyadicAncestor (Nat.zero_le q.1) q.2 i).2
                change (dyadicAncestor (Nat.zero_le q.1) q.2 i).1 = 0
                have hpow : 2 ^ 0 = 1 := rfl
                omega
              simp only [Nat.zero_le, ↓reduceDIte, hanc0, ↓reduceIte]
              exact (hS_max q hqS).1
          _ ≤ f ⟨0, fun _ => ⟨0, by norm_num⟩⟩ := hstep_fin
          _ = L := hf_root
      have hθ_ne0 : (θ : ℝ≥0∞) ≠ 0 := by exact_mod_cast ne_of_gt hθ_pos
      calc ∑ q ∈ S, dyadicWeight s q.1
          = (θ : ℝ≥0∞)⁻¹ * ((θ : ℝ≥0∞) * ∑ q ∈ S, dyadicWeight s q.1) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hθ_ne0 ENNReal.coe_ne_top, one_mul]
        _ ≤ (θ : ℝ≥0∞)⁻¹ * L := by gcongr
    -- Bound dyadicContent n s U_heavy by hsum_max using an injection DyadicIdx n → ℕ
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hε_pos : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) := by exact_mod_cast hε
    obtain ⟨g, _, hg_lt⟩ : ∃ g : ℕ → DyadicIdx n, (∅ : Set (Euc n)) ⊆ ⋃ i, dyadicSet (g i) ∧
        ∑' i : ℕ, dyadicWeight s (g i).1 < (ε : ℝ≥0∞) := by
      have hlt : dyadicContent n s ∅ < (ε : ℝ≥0∞) := (dyadicContent_empty (n := n) hs) ▸ hε_pos
      simpa [dyadicContent, iInf_lt_iff] using hlt
    obtain ⟨enc, henc_inj⟩ := Countable.exists_injective_nat (DyadicIdx n)
    let dec : ℕ → Option (DyadicIdx n) := fun m =>
      if h : ∃ q : DyadicIdx n, enc q = m then some h.choose else none
    have hdec_enc : ∀ q : DyadicIdx n, dec (enc q) = some q := fun q => by
      have hex : ∃ q' : DyadicIdx n, enc q' = enc q := ⟨q, rfl⟩
      simp only [dec, hex, ↓reduceDIte, Option.some.injEq]
      exact henc_inj hex.choose_spec
    have hdec_inj : ∀ a b q, dec a = some q → dec b = some q → a = b := fun a b q ha hb => by
      dsimp only [dec] at ha hb
      split_ifs at ha with hex_a
      split_ifs at hb with hex_b
      have hqa := Option.some.inj ha
      have hqb := Option.some.inj hb
      rw [← hex_a.choose_spec, hqa, ← hqb, hex_b.choose_spec]
    let h_cov : ℕ → DyadicIdx n := fun m =>
      match dec m with
      | some q => if isMaxHeavy q then q else g m
      | none => g m
    have hh_cov : U_heavy ⊆ ⋃ m : ℕ, dyadicSet (h_cov m) := by
      intro x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨q, hq, hxq⟩
      refine Set.mem_iUnion.mpr ⟨enc q, ?_⟩
      simp [h_cov, hdec_enc q, hq, hxq]
    refine (iInf₂_le h_cov hh_cov).trans ?_
    have hpt : ∀ m : ℕ, dyadicWeight s (h_cov m).1 ≤
        (match dec m with
          | some q => if isMaxHeavy q then dyadicWeight s q.1 else 0
          | none => 0) + dyadicWeight s (g m).1 := fun m => by
      dsimp [h_cov]
      cases dec m with
      | none => simp
      | some q => dsimp only; split_ifs <;> simp
    calc ∑' m : ℕ, dyadicWeight s (h_cov m).1
        ≤ ∑' m : ℕ, ((match dec m with
            | some q => if isMaxHeavy q then dyadicWeight s q.1 else 0
            | none => 0) + dyadicWeight s (g m).1) := tsum_le_tsum hpt
      _ = (∑' m : ℕ, match dec m with
            | some q => if isMaxHeavy q then dyadicWeight s q.1 else 0
            | none => 0) + ∑' m : ℕ, dyadicWeight s (g m).1 := tsum_add
      _ ≤ (∑' q : DyadicIdx n, if isMaxHeavy q then dyadicWeight s q.1 else 0) + (ε : ℝ≥0∞) := by
          gcongr
          rw [tsum_eq_iSup_sum]
          refine iSup_le fun S => ?_
          have hsum_ind : ∀ T : Finset ℕ,
              ∑ m ∈ T, (match dec m with
                | some q => if isMaxHeavy q then dyadicWeight s q.1 else 0
                | none => 0) =
              ∑ q ∈ T.filterMap dec hdec_inj, (if isMaxHeavy q then dyadicWeight s q.1 else 0) := by
            intro T
            refine Finset.induction_on T (by simp) fun m T' hm ih => ?_
            rw [Finset.sum_insert hm]
            cases hdm : dec m with
            | none =>
              have hfm : (insert m T').filterMap dec hdec_inj = T'.filterMap dec hdec_inj := by
                ext q; simp only [Finset.mem_filterMap, Finset.mem_insert]
                constructor
                · rintro ⟨a, rfl | ha, hda⟩
                  · rw [hdm] at hda; exact absurd hda (by simp)
                  · exact ⟨a, ha, hda⟩
                · rintro ⟨a, ha, hda⟩; exact ⟨a, Or.inr ha, hda⟩
              rw [hfm, zero_add, ih]
            | some q =>
              have hq_not : q ∉ T'.filterMap dec hdec_inj := by
                intro hmem
                rw [Finset.mem_filterMap] at hmem
                rcases hmem with ⟨a, ha, hda⟩
                exact hm ((hdec_inj m a q hdm hda).symm ▸ ha)
              have hfm : (insert m T').filterMap dec hdec_inj = insert q (T'.filterMap dec hdec_inj) := by
                ext q'; simp only [Finset.mem_filterMap, Finset.mem_insert]
                constructor
                · rintro ⟨a, rfl | ha, hda⟩
                  · left; rw [hdm] at hda; exact (Option.some.inj hda).symm
                  · right; exact ⟨a, ha, hda⟩
                · rintro (rfl | ⟨a, ha, hda⟩)
                  · exact ⟨m, Or.inl rfl, hdm⟩
                  · exact ⟨a, Or.inr ha, hda⟩
              rw [hfm, Finset.sum_insert hq_not, ih]
          rw [hsum_ind S]
          exact sum_le_tsum (S.filterMap dec hdec_inj)
      _ ≤ (θ : ℝ≥0∞)⁻¹ * L + (ε : ℝ≥0∞) := by gcongr
  -- Show each E_k = B k \ U_heavy has dyadicContent = 0
  have hEk_zero : ∀ k : ℕ, dyadicContent n s (B k \ U_heavy) = 0 := by
    intro k
    set α := dyadicContent n s (B k \ U_heavy)
    have hα_ne_top : α ≠ ⊤ := by
      have hle : α ≤ dyadicWeight s 0 := by
        have h1 : B k \ U_heavy ⊆ B k ∩ dyadicSet ⟨0, fun _ => ⟨0, by norm_num⟩⟩ := by
          intro x ⟨hxB, _⟩
          exact ⟨hxB, fun i => by simpa [dyadicSet, dyadicCube] using hsub k hxB i⟩
        exact (dyadicContent_mono h1).trans (dyadicContent_le_weight hs (B k) _)
      exact ne_top_of_le_ne_top (by dsimp [dyadicWeight]; exact ENNReal.ofReal_ne_top) hle
    have hθ_ne0 : (θ : ℝ≥0∞) ≠ 0 := by exact_mod_cast ne_of_gt hθ_pos
    have hα_le : α ≤ (θ : ℝ≥0∞) * α := by
      have hinv_le : (θ : ℝ≥0∞)⁻¹ * α ≤ α := by
        change (θ : ℝ≥0∞)⁻¹ * α ≤ dyadicContent n s (B k \ U_heavy)
        refine le_iInf₂ fun cov hcov => ?_
        have hstep_cov : α ≤ (θ : ℝ≥0∞) * ∑' i : ℕ, dyadicWeight s (cov i).1 := by
          rw [← ENNReal.tsum_mul_left]
          have hsub_union : B k \ U_heavy ⊆ ⋃ i : ℕ, (B k \ U_heavy) ∩ dyadicSet (cov i) := by
            intro x hx
            rcases Set.mem_iUnion.mp (hcov hx) with ⟨i, hxi⟩
            exact Set.mem_iUnion.mpr ⟨i, hx, hxi⟩
          refine (dyadicContent_mono hsub_union).trans ((dyadicContent_iUnion_le _).trans ?_)
          refine tsum_le_tsum fun i => ?_
          by_cases hhit : ((B k \ U_heavy) ∩ dyadicSet (cov i)).Nonempty
          · obtain ⟨x, ⟨_, hxnotU⟩, hxci⟩ := hhit
            have hnot_heavy : ¬ heavy (cov i) := by
              intro hh
              have hex_anc : ∃ r : ℕ, ∃ hr : r ≤ (cov i).1,
                  heavy ⟨r, dyadicAncestor hr (cov i).2⟩ := ⟨(cov i).1, le_rfl, by
                    have heq : dyadicAncestor le_rfl (cov i).2 = (cov i).2 := by
                      ext idx; change ((cov i).2 idx : ℕ) / 2 ^ ((cov i).1 - (cov i).1) = _; simp
                    simpa [heq] using hh⟩
              let r₀ := Nat.find hex_anc
              obtain ⟨hr₀, hhr₀⟩ := Nat.find_spec hex_anc
              have hmax_r₀ : isMaxHeavy ⟨r₀, dyadicAncestor hr₀ (cov i).2⟩ := by
                refine ⟨hhr₀, fun r' hr' hhr' => ?_⟩
                have hlt_r' : r' < r₀ := hr'
                have hanc_eq : dyadicAncestor (le_of_lt hlt_r') (dyadicAncestor hr₀ (cov i).2) =
                    dyadicAncestor (le_trans (le_of_lt hlt_r') hr₀) (cov i).2 := by
                  ext idx
                  change (((cov i).2 idx : ℕ) / 2 ^ ((cov i).1 - r₀)) / 2 ^ (r₀ - r') =
                    ((cov i).2 idx : ℕ) / 2 ^ ((cov i).1 - r')
                  rw [Nat.div_div_eq_div_mul, ← pow_add]; congr 2; omega
                rw [hanc_eq] at hhr'
                exact Nat.find_min hex_anc hlt_r' ⟨le_trans (le_of_lt hlt_r') hr₀, hhr'⟩
              have hx_in : x ∈ dyadicSet ⟨r₀, dyadicAncestor hr₀ (cov i).2⟩ :=
                dyadicCube_subset_ancestor hr₀ (cov i).2 hxci
              exact hxnotU (Set.mem_iUnion₂.mpr ⟨_, hmax_r₀, hx_in⟩)
            have hle_f : dyadicContent n s ((B k \ U_heavy) ∩ dyadicSet (cov i)) ≤ f (cov i) :=
              (dyadicContent_mono (Set.inter_subset_inter_left _ Set.sdiff_subset)).trans
                (le_iSup (fun m => dyadicContent n s (B m ∩ dyadicSet (cov i))) k)
            exact hle_f.trans (le_of_lt (not_le.mp hnot_heavy))
          · rw [Set.not_nonempty_iff_eq_empty.mp hhit, dyadicContent_empty hs]
            exact bot_le
        calc (θ : ℝ≥0∞)⁻¹ * α
            ≤ (θ : ℝ≥0∞)⁻¹ * ((θ : ℝ≥0∞) * ∑' i : ℕ, dyadicWeight s (cov i).1) := by gcongr
          _ = ∑' i : ℕ, dyadicWeight s (cov i).1 := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel hθ_ne0 ENNReal.coe_ne_top, one_mul]
      calc α = (θ : ℝ≥0∞) * ((θ : ℝ≥0∞)⁻¹ * α) := by
              rw [← mul_assoc, ENNReal.mul_inv_cancel hθ_ne0 ENNReal.coe_ne_top, one_mul]
        _ ≤ (θ : ℝ≥0∞) * α := by gcongr
    by_contra hα0
    have hlt : (θ : ℝ≥0∞) * α < 1 * α := by
      rw [mul_comm (θ : ℝ≥0∞) α, mul_comm 1 α]
      exact ENNReal.mul_lt_mul_right hα0 hα_ne_top (show (θ : ℝ≥0∞) < 1 from by exact_mod_cast hθ_lt1)
    rw [one_mul] at hlt
    exact not_lt_of_ge hα_le hlt
  have hcov_all : (⋃ k : ℕ, B k) ⊆ U_heavy ∪ ⋃ k : ℕ, (B k \ U_heavy) := by
    intro x hx
    by_cases hxU : x ∈ U_heavy
    · exact Or.inl hxU
    · right
      rcases Set.mem_iUnion.mp hx with ⟨k, hxk⟩
      exact Set.mem_iUnion.mpr ⟨k, hxk, hxU⟩
  have hrem_zero : dyadicContent n s (⋃ k : ℕ, (B k \ U_heavy)) = 0 :=
    le_antisymm ((dyadicContent_iUnion_le _).trans (by simp [hEk_zero])) bot_le
  -- Subadditivity of dyadicContent for binary union
  have hbin : dyadicContent n s (U_heavy ∪ ⋃ k : ℕ, (B k \ U_heavy)) ≤
      dyadicContent n s U_heavy + dyadicContent n s (⋃ k : ℕ, (B k \ U_heavy)) := by
    let F : ℕ → Set (Euc n) := fun i =>
      match i with
      | 0 => U_heavy
      | 1 => ⋃ k : ℕ, (B k \ U_heavy)
      | _ + 2 => ∅
    have hsubF : U_heavy ∪ ⋃ k : ℕ, (B k \ U_heavy) ⊆ ⋃ i : ℕ, F i := by
      intro x hx
      rcases hx with h | h
      · exact Set.mem_iUnion.mpr ⟨0, h⟩
      · exact Set.mem_iUnion.mpr ⟨1, h⟩
    refine (dyadicContent_mono hsubF).trans ((dyadicContent_iUnion_le F).trans ?_)
    rw [tsum_eq_sum (s := {0, 1})]
    · simp [F]
    · intro i hi
      have hge2 : 2 ≤ i := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi; omega
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
      simp [F, dyadicContent_empty hs]
  calc dyadicContent n s (⋃ k : ℕ, B k)
      ≤ dyadicContent n s (U_heavy ∪ ⋃ k : ℕ, (B k \ U_heavy)) := dyadicContent_mono hcov_all
    _ ≤ dyadicContent n s U_heavy + dyadicContent n s (⋃ k : ℕ, (B k \ U_heavy)) := hbin
    _ = dyadicContent n s U_heavy := by rw [hrem_zero, add_zero]
    _ ≤ (θ : ℝ≥0∞)⁻¹ * L := hU_content

/-! ### 3. Analytic-to-compact reduction for dyadic net content -/

/-- A ball of radius `r` in `ℝⁿ` intersects at most `(2 * ⌈r * 2^j⌉ + 3)^n` dyadic cubes of level `j`. -/
lemma ball_inter_dyadicCube_card (n j : ℕ) (x : Euc n) {r : ℝ} (_hr : 0 < r) :
    ∃ S : Finset (Fin n → Fin (2 ^ j)),
      Metric.ball x r ∩ halfOpenUnitCube n ⊆ ⋃ c ∈ S, dyadicCube n j c ∧
      S.card ≤ (2 * (Nat.ceil (r * (2 : ℝ) ^ j) + 1) + 1) ^ n := by
  classical
  set K : ℕ := Nat.ceil (r * (2 : ℝ) ^ j) + 1
  let low : Fin n → ℤ := fun i => Int.floor (x i * (2 : ℝ) ^ j)
  let S : Finset (Fin n → Fin (2 ^ j)) :=
    Finset.univ.filter fun c => ∀ i : Fin n,
      low i - (K : ℤ) ≤ (c i : ℕ) ∧ ((c i : ℕ) : ℤ) ≤ low i + (K : ℤ)
  refine ⟨S, ?_, ?_⟩
  · intro y ⟨hyB, hyU⟩
    let c := dyadicCoord n j y hyU
    have hyc := mem_dyadicCube_dyadicCoord (j := j) hyU
    refine Set.mem_iUnion₂.mpr ⟨c, ?_, hyc⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ c, fun i => ?_⟩
    have hdist_i : |y i - x i| < r := by
      have h1 : ‖y i - x i‖ ≤ ‖y - x‖ := by simpa using PiLp.norm_apply_le (y - x) i
      rw [Real.norm_eq_abs] at h1
      exact lt_of_le_of_lt h1 (by simpa [Metric.mem_ball, dist_eq_norm] using hyB)
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have hscaled : |y i * (2 : ℝ) ^ j - x i * (2 : ℝ) ^ j| < r * (2 : ℝ) ^ j := by
      rw [← sub_mul, abs_mul, abs_of_pos h2pos]
      exact mul_lt_mul_of_pos_right hdist_i h2pos
    have hfl_y1 : ((c i : ℕ) : ℝ) ≤ y i * (2 : ℝ) ^ j :=
      Nat.floor_le (mul_nonneg (hyU i).1 (le_of_lt h2pos))
    have hfl_y2 : y i * (2 : ℝ) ^ j < ((c i : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hfl_x1 : (low i : ℝ) ≤ x i * (2 : ℝ) ^ j := Int.floor_le _
    have hfl_x2 : x i * (2 : ℝ) ^ j < (low i : ℝ) + 1 := Int.lt_floor_add_one _
    have hK_gt : r * (2 : ℝ) ^ j < (K : ℝ) := by
      have := Nat.le_ceil (r * (2 : ℝ) ^ j)
      dsimp [K]; push_cast; linarith
    have habs := abs_lt.mp hscaled
    have hloR : (low i : ℝ) - (K : ℝ) < ((c i : ℕ) : ℝ) + 1 := by linarith
    have hhiR : ((c i : ℕ) : ℝ) < (low i : ℝ) + (K : ℝ) + 1 := by linarith
    have hloZ : low i - (K : ℤ) < ((c i : ℕ) : ℤ) + 1 := by exact_mod_cast hloR
    have hhiZ : ((c i : ℕ) : ℤ) < low i + (K : ℤ) + 1 := by exact_mod_cast hhiR
    omega
  · -- Inject S into Fin n → Fin (2 * K + 1)
    let box : Finset (Fin n → ℤ) :=
      Fintype.piFinset fun i => Finset.Icc (low i - (K : ℤ)) (low i + (K : ℤ))
    have hcard_box : box.card = (2 * K + 1) ^ n := by
      rw [Fintype.card_piFinset]
      have h1 : ∀ i : Fin n, (Finset.Icc (low i - (K : ℤ)) (low i + (K : ℤ))).card = 2 * K + 1 := fun i => by
        rw [Int.card_Icc]; omega
      simp [h1]
    rw [← hcard_box]
    refine Finset.card_le_card_of_injOn (fun c i => ((c i : ℕ) : ℤ)) (fun c hc => ?_) (fun c₁ _ c₂ _ heq => ?_)
    · change (fun i => ((c i : ℕ) : ℤ)) ∈ box
      rw [Fintype.mem_piFinset]
      intro i
      have hci := (Finset.mem_filter.mp hc).2 i
      exact Finset.mem_Icc.mpr hci
    · ext i
      have hi : ((c₁ i : ℕ) : ℤ) = ((c₂ i : ℕ) : ℤ) := congrFun heq i
      exact Int.ofNat.inj hi

/-- Every Borel (in fact, analytic) set `E ⊆ [0, 1)^n` with positive dyadic net content contains
a compact subset `K ⊆ E` with positive dyadic net content. -/
theorem exists_isCompact_subset_dyadicContent_pos {n : ℕ} {s : ℝ} (hs : 0 < s)
    {E : Set (Euc n)} (hE_meas : MeasurableSet E) (hE_sub : E ⊆ halfOpenUnitCube n)
    (hE_pos : 0 < dyadicContent n s E) :
    ∃ K : Set (Euc n), IsCompact K ∧ K ⊆ E ∧ 0 < dyadicContent n s K := by
  have hAnal : AnalyticSet E := hE_meas.analyticSet
  have hE_ne : E.Nonempty := by
    by_contra hnot
    rw [Set.not_nonempty_iff_eq_empty.mp hnot, dyadicContent_empty hs] at hE_pos
    exact lt_irrefl 0 hE_pos
  obtain ⟨β, _, _, f₀, hf₀_cont, hf₀_range⟩ := analyticSet_iff_exists_polishSpace_range.mp hAnal
  have hβ_ne : Nonempty β := by
    obtain ⟨y, hy⟩ := hE_ne
    rw [← hf₀_range] at hy
    obtain ⟨b, _⟩ := hy
    exact ⟨b⟩
  obtain ⟨g_surj, hg_cont, hg_surj⟩ := PolishSpace.exists_nat_nat_continuous_surjective β
  let f : (ℕ → ℕ) → Euc n := f₀ ∘ g_surj
  have hf_cont : Continuous f := hf₀_cont.comp hg_cont
  have hf_range : Set.range f = E := by rw [Set.range_comp, hg_surj.range_eq, Set.image_univ, hf₀_range]
  -- Choose α with 0 < α < dyadicContent n s E
  have hE_ne_top : dyadicContent n s E ≠ ⊤ := by
    have hE_root : E ⊆ dyadicSet ⟨0, fun _ => ⟨0, by norm_num⟩⟩ := fun x hx i => by
      simpa [dyadicSet, dyadicCube] using hE_sub hx i
    have h1 : E = E ∩ dyadicSet ⟨0, fun _ => ⟨0, by norm_num⟩⟩ := (Set.inter_eq_left.mpr hE_root).symm
    have h2 : dyadicContent n s E ≤ dyadicWeight s 0 := by
      rw [h1]; exact dyadicContent_le_weight hs E ⟨0, fun _ => ⟨0, by norm_num⟩⟩
    exact ne_top_of_le_ne_top (by dsimp [dyadicWeight]; exact ENNReal.ofReal_ne_top) h2
  obtain ⟨α, hα_pos, hα_lt⟩ : ∃ α : ℝ≥0∞, 0 < α ∧ α < dyadicContent n s E :=
    ⟨dyadicContent n s E / 2,
      ENNReal.div_pos (ne_of_gt hE_pos) (by norm_num),
      ENNReal.half_lt_self (ne_of_gt hE_pos) hE_ne_top⟩
  -- Inductively choose bounds N : ℕ → ℕ so that A_r = f '' {σ | ∀ i < r, σ i ≤ N i} has content > α
  have hstep : ∀ (r : ℕ) (prev : Fin r → ℕ),
      α < dyadicContent n s (f '' {σ : ℕ → ℕ | ∀ i : Fin r, σ i.1 ≤ prev i}) →
      ∃ m : ℕ, α < dyadicContent n s
        (f '' {σ : ℕ → ℕ | (∀ i : Fin r, σ i.1 ≤ prev i) ∧ σ r ≤ m}) := by
    intro r prev hprev
    let B : ℕ → Set (Euc n) := fun m =>
      f '' {σ : ℕ → ℕ | (∀ i : Fin r, σ i.1 ≤ prev i) ∧ σ r ≤ m}
    have hmono : Monotone B := fun m₁ m₂ hm =>
      Set.image_mono fun σ ⟨h1, h2⟩ => ⟨h1, h2.trans hm⟩
    have hB_sub : ∀ m, B m ⊆ halfOpenUnitCube n := fun m _ ⟨σ, _, hx⟩ =>
      hE_sub (hf_range ▸ ⟨σ, hx⟩)
    have hunion : ⋃ m : ℕ, B m = f '' {σ : ℕ → ℕ | ∀ i : Fin r, σ i.1 ≤ prev i} := by
      ext x; simp only [B, Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨m, σ, ⟨h1, _⟩, rfl⟩; exact ⟨σ, h1, rfl⟩
      · rintro ⟨σ, h1, rfl⟩; exact ⟨σ r, σ, ⟨h1, le_rfl⟩, rfl⟩
    rw [← hunion, dyadicContent_iUnion_mono hs B hmono hB_sub] at hprev
    exact lt_iSup_iff.mp hprev
  -- Build the sequence N : ℕ → ℕ via Nat.rec
  let buildN : (r : ℕ) →
      {p : Fin r → ℕ // α < dyadicContent n s (f '' {σ : ℕ → ℕ | ∀ i : Fin r, σ i.1 ≤ p i})} :=
    Nat.rec
      ⟨Fin.elim0, by
        have heq : f '' {σ : ℕ → ℕ | ∀ i : Fin 0, σ i.1 ≤ Fin.elim0 i} = E := by
          rw [← hf_range]; ext x; simp
        rwa [heq]⟩
      (fun r prev =>
        let m := Classical.choose (hstep r prev.1 prev.2)
        let hm := Classical.choose_spec (hstep r prev.1 prev.2)
        ⟨Fin.snoc (α := fun _ => ℕ) prev.1 m, by
          have heq : {σ : ℕ → ℕ | ∀ i : Fin (r + 1), σ i.1 ≤ Fin.snoc (α := fun _ => ℕ) prev.1 m i} =
              {σ : ℕ → ℕ | (∀ i : Fin r, σ i.1 ≤ prev.1 i) ∧ σ r ≤ m} := by
            ext σ; simp only [Set.mem_ofPred_eq]
            constructor
            · intro h
              refine ⟨fun i => ?_, ?_⟩
              · have := h (Fin.castSucc i); simpa [Fin.snoc_castSucc] using this
              · have := h (Fin.last r); simpa [Fin.snoc_last] using this
            · rintro ⟨h1, h2⟩ i
              refine Fin.lastCases ?_ (fun j => ?_) i
              · simpa [Fin.snoc_last] using h2
              · simpa [Fin.snoc_castSucc] using h1 j
          rwa [heq]⟩)
  have hbuild_compat : ∀ (r : ℕ) (i : Fin r), (buildN (r + 1)).1 (Fin.castSucc i) = (buildN r).1 i :=
    fun r i => by
      change Fin.snoc (α := fun _ => ℕ) (buildN r).1 _ (Fin.castSucc i) = (buildN r).1 i
      exact Fin.snoc_castSucc _ _ i
  have hbuild_compat_le : ∀ {r₁ r₂ : ℕ} (h12 : r₁ ≤ r₂) (i : Fin r₁),
      (buildN r₂).1 ⟨i.1, lt_of_lt_of_le i.2 h12⟩ = (buildN r₁).1 i := by
    intro r₁ r₂ h12
    induction h12 with
    | refl => intro i; rfl
    | @step r₂ h12 ih =>
      intro i
      exact (hbuild_compat r₂ ⟨i.1, lt_of_lt_of_le i.2 h12⟩).trans (ih i)
  let N : ℕ → ℕ := fun i => (buildN (i + 1)).1 (Fin.last i)
  have hN_eq : ∀ (r : ℕ) (i : Fin r), (buildN r).1 i = N i.1 := fun r i => by
    have := hbuild_compat_le (Nat.succ_le_of_lt i.2) (Fin.last i.1)
    simpa [N] using this
  let C : Set (ℕ → ℕ) := Set.pi Set.univ fun i => Set.Iic (N i)
  have hC_comp : IsCompact C := isCompact_univ_pi fun i => (Set.finite_Iic (N i)).isCompact
  let K : Set (Euc n) := f '' C
  have hK_comp : IsCompact K := hC_comp.image hf_cont
  have hK_sub : K ⊆ E := fun _ ⟨σ, _, hx⟩ => hf_range ▸ ⟨σ, hx⟩
  -- Prove dyadicContent n s K > 0 using the open-ball enlargement factor M_n
  set rad_fac : ℝ := 2 * (Real.sqrt (n : ℝ) + 1)
  have hrad_pos : 0 < rad_fac := by positivity
  set M_n : ℕ := (2 * (Nat.ceil rad_fac + 1) + 1) ^ n
  have hM_pos : 0 < M_n := by positivity
  have hM_ne0 : (M_n : ℝ≥0∞) ≠ 0 := by exact_mod_cast ne_of_gt hM_pos
  have hK_lower : α ≤ (M_n : ℝ≥0∞) * dyadicContent n s K := by
    suffices hcov_all : ∀ (cov : ℕ → DyadicIdx n), K ⊆ ⋃ i, dyadicSet (cov i) →
        α ≤ (M_n : ℝ≥0∞) * ∑' i : ℕ, dyadicWeight s (cov i).1 by
      have hdiv : (M_n : ℝ≥0∞)⁻¹ * α ≤ dyadicContent n s K := by
        refine le_iInf₂ fun cov hcov => ?_
        calc (M_n : ℝ≥0∞)⁻¹ * α
            ≤ (M_n : ℝ≥0∞)⁻¹ * ((M_n : ℝ≥0∞) * ∑' i : ℕ, dyadicWeight s (cov i).1) := by
              gcongr; exact hcov_all cov hcov
          _ = ∑' i : ℕ, dyadicWeight s (cov i).1 := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel hM_ne0 (ENNReal.natCast_ne_top M_n), one_mul]
      calc α = (M_n : ℝ≥0∞) * ((M_n : ℝ≥0∞)⁻¹ * α) := by
              rw [← mul_assoc, ENNReal.mul_inv_cancel hM_ne0 (ENNReal.natCast_ne_top M_n), one_mul]
        _ ≤ (M_n : ℝ≥0∞) * dyadicContent n s K := by gcongr
    intro cov hcov
    -- Cover each dyadic cube cov i by an open ball U i of radius rad_fac * 2^{-level}
    let center : DyadicIdx n → Euc n := fun q =>
      WithLp.toLp 2 (fun r : Fin n => (((q.2 r : ℕ) : ℝ) + 1 / 2) * (2⁻¹ : ℝ) ^ q.1)
    let U : ℕ → Set (Euc n) := fun i => Metric.ball (center (cov i)) (rad_fac * (2⁻¹ : ℝ) ^ (cov i).1)
    have hU_open : ∀ i, IsOpen (U i) := fun i => Metric.isOpen_ball
    have hsub_U : ∀ i, dyadicSet (cov i) ⊆ U i := fun i x hx => by
      rw [Metric.mem_ball, dist_eq_norm]
      have hcoord : ∀ r : Fin n, |x r - (center (cov i)) r| ≤ (2⁻¹ : ℝ) ^ (cov i).1 := fun r => by
        rcases hx r with ⟨hlo, hhi⟩
        change |x r - (((cov i).2 r : ℕ) + 1 / 2) * (2⁻¹ : ℝ) ^ (cov i).1| ≤ (2⁻¹ : ℝ) ^ (cov i).1
        rw [abs_le]; constructor <;> nlinarith [show (0 : ℝ) < (2⁻¹ : ℝ) ^ (cov i).1 by positivity]
      have hsq : ‖x - center (cov i)‖ ^ 2 < (rad_fac * (2⁻¹ : ℝ) ^ (cov i).1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ r : Fin n, ‖(x - center (cov i)) r‖ ^ 2
            ≤ ∑ _r : Fin n, ((2⁻¹ : ℝ) ^ (cov i).1) ^ 2 := by
              refine Finset.sum_le_sum fun r _ => ?_
              rw [PiLp.sub_apply, Real.norm_eq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hcoord r) 2
          _ = (n : ℝ) * ((2⁻¹ : ℝ) ^ (cov i).1) ^ 2 := by simp
          _ < (rad_fac * (2⁻¹ : ℝ) ^ (cov i).1) ^ 2 := by
              rw [mul_pow]
              have hpow_pos : (0 : ℝ) < ((2⁻¹ : ℝ) ^ (cov i).1) ^ 2 := by positivity
              have hn_lt : (n : ℝ) < rad_fac ^ 2 := by
                have hsq_n : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
                dsimp [rad_fac]; nlinarith [Real.sqrt_nonneg (n : ℝ)]
              exact mul_lt_mul_of_pos_right hn_lt hpow_pos
      nlinarith [norm_nonneg (x - center (cov i)),
        show (0 : ℝ) < rad_fac * (2⁻¹ : ℝ) ^ (cov i).1 by positivity]
    have hK_U : K ⊆ ⋃ i : ℕ, U i := hcov.trans (Set.iUnion_mono hsub_U)
    obtain ⟨S_fin, hS_fin⟩ := hK_comp.elim_finite_subcover U hU_open hK_U
    let U_fin : Set (Euc n) := ⋃ i ∈ S_fin, U i
    have hUfin_open : IsOpen U_fin := isOpen_biUnion fun i _ => hU_open i
    -- Pull U_fin back to ℕ → ℕ: it is open and contains C, so some finite prefix depth r works
    have hC_sub_pre : C ⊆ f ⁻¹' U_fin := fun σ hσ => hS_fin ⟨σ, hσ, rfl⟩
    have hpre_open : IsOpen (f ⁻¹' U_fin) := hUfin_open.preimage hf_cont
    have hex_r : ∃ r : ℕ, {σ : ℕ → ℕ | ∀ i : Fin r, σ i.1 ≤ N i.1} ⊆ f ⁻¹' U_fin := by
      -- Every σ ∈ C has a basic cylinder neighborhood {τ | ∀ i < r_σ, τ i = σ i} ⊆ f ⁻¹' U_fin
      have hloc : ∀ σ ∈ C, ∃ r : ℕ, {τ : ℕ → ℕ | ∀ i < r, τ i = σ i} ⊆ f ⁻¹' U_fin := by
        intro σ hσ
        have hnhds : f ⁻¹' U_fin ∈ 𝓝 σ := hpre_open.mem_nhds (hC_sub_pre hσ)
        rw [nhds_pi, Filter.mem_pi'] at hnhds
        obtain ⟨I, t, ht, hsub_t⟩ := hnhds
        classical
        set r : ℕ := (I.sup id) + 1
        refine ⟨r, fun τ hτ => hsub_t fun i hi => ?_⟩
        have hir : i < r := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
        rw [hτ i hir]
        exact mem_of_mem_nhds (ht i)
      choose r_of hr_of using hloc
      classical
      let V_cyl : (σ : ℕ → ℕ) → Set (ℕ → ℕ) := fun σ =>
        if hσ : σ ∈ C then {τ : ℕ → ℕ | ∀ i < r_of σ hσ, τ i = σ i} else ∅
      have hV_open : ∀ σ, IsOpen (V_cyl σ) := fun σ => by
        dsimp [V_cyl]; split_ifs with hσ
        · have heq : {τ : ℕ → ℕ | ∀ i < r_of σ hσ, τ i = σ i} =
              ⋂ i ∈ Finset.range (r_of σ hσ), (fun τ : ℕ → ℕ => τ i) ⁻¹' {σ i} := by
            ext τ; simp
          rw [heq]
          exact isOpen_biInter_finset fun i _ =>
            (isOpen_discrete {σ i}).preimage (continuous_apply i)
        · exact isOpen_empty
      have hC_cov : C ⊆ ⋃ σ ∈ C, V_cyl σ := fun σ hσ =>
        Set.mem_iUnion₂.mpr ⟨σ, hσ, by simp [V_cyl, hσ]⟩
      obtain ⟨T, hTC, hT_fin, hTcov⟩ := hC_comp.elim_finite_subcover_image (fun σ _ => hV_open σ) hC_cov
      let Tf : Finset (ℕ → ℕ) := hT_fin.toFinset
      set r_max : ℕ := Tf.sup (fun σ => if hσ : σ ∈ C then r_of σ hσ else 0)
      refine ⟨r_max, fun τ hτ => ?_⟩
      let σ₀ : ℕ → ℕ := fun i => if i < r_max then τ i else 0
      have hσ₀C : σ₀ ∈ C := fun i _ => by
        dsimp [σ₀]; split_ifs with hi
        · exact hτ ⟨i, hi⟩
        · exact Nat.zero_le _
      obtain ⟨σ, hσT, hσ₀V⟩ := Set.mem_iUnion₂.mp (hTcov hσ₀C)
      have hσTf : σ ∈ Tf := hT_fin.mem_toFinset.mpr hσT
      have hσC : σ ∈ C := hTC hσT
      have hr_le : r_of σ hσC ≤ r_max := by
        have h1 := Finset.le_sup (f := fun σ => if hσ : σ ∈ C then r_of σ hσ else 0) hσTf
        simpa [hσC] using h1
      refine hr_of σ hσC fun i hi => ?_
      have h1 : σ₀ i = σ i := by
        simp only [V_cyl, hσC, ↓reduceDIte, Set.mem_ofPred_eq] at hσ₀V
        exact hσ₀V i hi
      have hir : i < r_max := lt_of_lt_of_le hi hr_le
      simpa [σ₀, hir] using h1
    obtain ⟨r, hr⟩ := hex_r
    -- Therefore f '' {σ | ∀ i < r, σ i ≤ N i} ⊆ U_fin ∩ [0, 1)^n
    have hAr_sub : f '' {σ : ℕ → ℕ | ∀ i : Fin r, σ i.1 ≤ (buildN r).1 i} ⊆
        ⋃ i ∈ S_fin, (U i ∩ halfOpenUnitCube n) := by
      rintro _ ⟨σ, hσ, rfl⟩
      have hσ' : ∀ i : Fin r, σ i.1 ≤ N i.1 := fun i => by rw [← hN_eq r i]; exact hσ i
      have hUmem : f σ ∈ U_fin := hr hσ'
      rcases Set.mem_iUnion₂.mp hUmem with ⟨i, hiS, hxi⟩
      exact Set.mem_iUnion₂.mpr ⟨i, hiS, hxi, hE_sub (hf_range ▸ ⟨σ, rfl⟩)⟩
    -- Bound dyadicContent of each U i ∩ [0, 1)^n by M_n * dyadicWeight s (cov i).1
    have hUi_bound : ∀ i : ℕ, dyadicContent n s (U i ∩ halfOpenUnitCube n) ≤
        (M_n : ℝ≥0∞) * dyadicWeight s (cov i).1 := fun i => by
      obtain ⟨S_i, hSi_cov, hSi_card⟩ :=
        ball_inter_dyadicCube_card n (cov i).1 (center (cov i))
          (r := rad_fac * (2⁻¹ : ℝ) ^ (cov i).1) (by positivity)
      have hrad_cancel : rad_fac * (2⁻¹ : ℝ) ^ (cov i).1 * (2 : ℝ) ^ (cov i).1 = rad_fac := by
        rw [mul_assoc, inv_pow, inv_mul_cancel₀ (by positivity), mul_one]
      rw [hrad_cancel] at hSi_card
      let S_idx : Finset (DyadicIdx n) := S_i.image (fun c => ⟨(cov i).1, c⟩)
      have hcov_idx : U i ∩ halfOpenUnitCube n ⊆ ⋃ q ∈ S_idx, dyadicSet q := by
        intro x hx
        rcases Set.mem_iUnion₂.mp (hSi_cov hx) with ⟨c, hc, hxc⟩
        exact Set.mem_iUnion₂.mpr ⟨⟨(cov i).1, c⟩, Finset.mem_image_of_mem _ hc, hxc⟩
      calc dyadicContent n s (U i ∩ halfOpenUnitCube n)
          ≤ ∑ q ∈ S_idx, dyadicWeight s q.1 := dyadicContent_le_of_finset hs S_idx hcov_idx
        _ = (S_idx.card : ℝ≥0∞) * dyadicWeight s (cov i).1 := by
            have hconst : ∀ q ∈ S_idx, dyadicWeight s q.1 = dyadicWeight s (cov i).1 := by
              intro q hq
              rcases Finset.mem_image.mp hq with ⟨c, _, rfl⟩; rfl
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        _ ≤ (M_n : ℝ≥0∞) * dyadicWeight s (cov i).1 := by
            gcongr
            exact_mod_cast Finset.card_image_le.trans hSi_card
    have hfin_union : dyadicContent n s (⋃ i ∈ S_fin, (U i ∩ halfOpenUnitCube n)) ≤
        ∑ i ∈ S_fin, dyadicContent n s (U i ∩ halfOpenUnitCube n) := by
      let F : ℕ → Set (Euc n) := fun i => if i ∈ S_fin then U i ∩ halfOpenUnitCube n else ∅
      have hsubF : (⋃ i ∈ S_fin, (U i ∩ halfOpenUnitCube n)) ⊆ ⋃ i : ℕ, F i := by
        intro x hx
        rcases Set.mem_iUnion₂.mp hx with ⟨i, hi, hxi⟩
        exact Set.mem_iUnion.mpr ⟨i, by simp [F, hi, hxi]⟩
      refine (dyadicContent_mono hsubF).trans ((dyadicContent_iUnion_le F).trans ?_)
      rw [tsum_eq_sum (s := S_fin)]
      · refine Finset.sum_le_sum fun i hi => by simp [F, hi]
      · intro i hi; simp [F, hi, dyadicContent_empty hs]
    calc α ≤ dyadicContent n s (f '' {σ : ℕ → ℕ | ∀ i : Fin r, σ i.1 ≤ (buildN r).1 i}) :=
            le_of_lt (buildN r).2
      _ ≤ dyadicContent n s (⋃ i ∈ S_fin, (U i ∩ halfOpenUnitCube n)) := dyadicContent_mono hAr_sub
      _ ≤ ∑ i ∈ S_fin, dyadicContent n s (U i ∩ halfOpenUnitCube n) := hfin_union
      _ ≤ ∑ i ∈ S_fin, (M_n : ℝ≥0∞) * dyadicWeight s (cov i).1 :=
            Finset.sum_le_sum fun i _ => hUi_bound i
      _ = (M_n : ℝ≥0∞) * ∑ i ∈ S_fin, dyadicWeight s (cov i).1 := (Finset.mul_sum _ _ _).symm
      _ ≤ (M_n : ℝ≥0∞) * ∑' i : ℕ, dyadicWeight s (cov i).1 := by
            gcongr; exact sum_le_tsum S_fin
  refine ⟨K, hK_comp, hK_sub, ?_⟩
  by_contra h0
  have hK0 : dyadicContent n s K = 0 := le_antisymm (not_lt.mp h0) bot_le
  rw [hK0, mul_zero] at hK_lower
  exact not_lt_of_ge hK_lower hα_pos

/-! ### 4. Compact Frostman's Lemma on `[0, 1)^n` -/

private noncomputable def dyadicCap (s : ℝ) (k : ℕ) : ℝ≥0 :=
  ⟨((2⁻¹ : ℝ) ^ k) ^ s, by positivity⟩

open Classical in
/-- Downward tree-truncation weights on level-`m` dyadic cubes hitting `K`. -/
private noncomputable def treeTruncate {n : ℕ} (K : Set (Euc n)) (s : ℝ) (m : ℕ) :
    (d : ℕ) → (Fin n → Fin (2 ^ m)) → ℝ≥0
  | 0, c =>
    if (K ∩ dyadicCube n m c).Nonempty then dyadicCap s m else 0
  | d + 1, c =>
    let prev := treeTruncate K s m d
    let j := m - (d + 1)
    let anc := dyadicAncestor (Nat.sub_le m (d + 1)) c
    let tot : ℝ≥0 := ∑ c' : Fin n → Fin (2 ^ m),
      if dyadicAncestor (Nat.sub_le m (d + 1)) c' = anc then prev c' else 0
    let cap : ℝ≥0 := dyadicCap s j
    if cap < tot then prev c * (cap / tot) else prev c

/-- Compact Frostman's Lemma on `[0, 1)^n`: every compact `K ⊆ [0, 1)^n` with positive `s`-dyadic
net content (`s > 0`) supports a Borel probability measure `μ` with `μ K = 1` and uniform
`s`-ball bound `μ (closedBall x r) ≤ C * r^s`. -/
theorem compact_frostman_unitCube {n : ℕ} {s : ℝ} (hs : 0 < s)
    {K : Set (Euc n)} (hK_comp : IsCompact K) (hK_sub : K ⊆ halfOpenUnitCube n)
    (hK_pos : 0 < dyadicContent n s K) :
    ∃ (μ : Measure (Euc n)) (_ : IsProbabilityMeasure μ) (C : ℝ≥0),
      μ K = 1 ∧ ∀ (x : Euc n) (r : ℝ), 0 < r →
        μ (Metric.closedBall x r) ≤ (C : ℝ≥0∞) * ENNReal.ofReal (r ^ s) := by
  classical
  have hK_ne : K.Nonempty := by
    by_contra hnot
    rw [Set.not_nonempty_iff_eq_empty.mp hnot, dyadicContent_empty hs] at hK_pos
    exact lt_irrefl 0 hK_pos
  have : Nonempty K := hK_ne.to_subtype
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  -- Invariants of treeTruncate K s m d
  have hinv_le : ∀ (m d : ℕ) (hd : d ≤ m) (k : ℕ) (hk1 : m - d ≤ k) (hk2 : k ≤ m)
      (q : Fin n → Fin (2 ^ k)),
      ∑ c : Fin n → Fin (2 ^ m),
        (if dyadicAncestor hk2 c = q then treeTruncate K s m d c else 0) ≤ dyadicCap s k := by
    intro m d
    induction d with
    | zero =>
      intro _ k hk1 hk2 q
      have hkm : k = m := by omega
      subst hkm
      rw [Finset.sum_eq_single q]
      · have hanc : dyadicAncestor le_rfl q = q := by
          ext i; change (q i : ℕ) / 2 ^ (k - k) = (q i : ℕ); simp
        simp only [hanc, ↓reduceIte, treeTruncate]
        split_ifs
        · exact le_rfl
        · exact bot_le
      · intro c _ hcq
        have hanc : dyadicAncestor le_rfl c = c := by
          ext i; change (c i : ℕ) / 2 ^ (k - k) = (c i : ℕ); simp
        simp [hanc, hcq]
      · intro hmem; exact absurd (Finset.mem_univ q) hmem
    | succ d ih =>
      intro hd k hk1 hk2 q
      have hpt_le : ∀ c : Fin n → Fin (2 ^ m),
          treeTruncate K s m (d + 1) c ≤ treeTruncate K s m d c := fun c => by
        dsimp only [treeTruncate]
        split_ifs with hlt
        · have hdiv_le : dyadicCap s (m - (d + 1)) /
              (∑ c' : Fin n → Fin (2 ^ m),
                if dyadicAncestor (Nat.sub_le m (d + 1)) c' =
                    dyadicAncestor (Nat.sub_le m (d + 1)) c
                then treeTruncate K s m d c' else 0) ≤ 1 :=
            div_le_one_of_le₀ (le_of_lt hlt) bot_le
          calc treeTruncate K s m d c * _ ≤ treeTruncate K s m d c * 1 := by gcongr
            _ = treeTruncate K s m d c := mul_one _
        · exact le_rfl
      rcases eq_or_lt_of_le hk1 with rfl | hlt_k
      · set tot : ℝ≥0 := ∑ c' : Fin n → Fin (2 ^ m),
          if dyadicAncestor hk2 c' = q then treeTruncate K s m d c' else 0
        set cap : ℝ≥0 := dyadicCap s (m - (d + 1))
        have hterm_eq : ∀ c : Fin n → Fin (2 ^ m),
            (if dyadicAncestor hk2 c = q then treeTruncate K s m (d + 1) c else 0) =
            if dyadicAncestor hk2 c = q then
              (if cap < tot then treeTruncate K s m d c * (cap / tot) else treeTruncate K s m d c)
            else 0 := fun c => by
          by_cases hcq : dyadicAncestor hk2 c = q
          · simp only [hcq, ↓reduceIte]
            dsimp only [treeTruncate]
            have htot_eq : (∑ c' : Fin n → Fin (2 ^ m),
                if dyadicAncestor (Nat.sub_le m (d + 1)) c' =
                    dyadicAncestor (Nat.sub_le m (d + 1)) c
                then treeTruncate K s m d c' else 0) = tot := by
              refine Finset.sum_congr rfl fun c' _ => ?_
              have heq1 : dyadicAncestor (Nat.sub_le m (d + 1)) c' = dyadicAncestor hk2 c' := rfl
              have heq2 : dyadicAncestor (Nat.sub_le m (d + 1)) c = q := hcq
              rw [heq1, heq2]
            rw [htot_eq]
          · simp [hcq]
        rw [Finset.sum_congr rfl fun c _ => hterm_eq c]
        by_cases hlt : cap < tot
        · simp only [hlt, ↓reduceIte]
          have hsum_mul : ∑ c : Fin n → Fin (2 ^ m),
              (if dyadicAncestor hk2 c = q then treeTruncate K s m d c * (cap / tot) else 0) =
              tot * (cap / tot) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun c _ => by split_ifs <;> simp
          rw [hsum_mul, mul_div_cancel₀ _ (ne_of_gt (lt_of_le_of_lt bot_le hlt))]
        · simp only [hlt, ↓reduceIte]
          exact not_lt.mp hlt
      · have hk_ge : m - d ≤ k := by omega
        calc ∑ c : Fin n → Fin (2 ^ m),
              (if dyadicAncestor hk2 c = q then treeTruncate K s m (d + 1) c else 0)
            ≤ ∑ c : Fin n → Fin (2 ^ m),
                (if dyadicAncestor hk2 c = q then treeTruncate K s m d c else 0) :=
              Finset.sum_le_sum fun c _ => by split_ifs; exact hpt_le c; exact le_rfl
          _ ≤ dyadicCap s k := ih (by omega) k hk_ge hk2 q
  have hinv_eq : ∀ (m d : ℕ) (hd : d ≤ m) (c : Fin n → Fin (2 ^ m)),
      (K ∩ dyadicCube n m c).Nonempty →
      ∃ (k : ℕ) (hk1 : m - d ≤ k) (hk2 : k ≤ m),
        ∑ c' : Fin n → Fin (2 ^ m),
          (if dyadicAncestor hk2 c' = dyadicAncestor hk2 c then treeTruncate K s m d c' else 0) =
          dyadicCap s k := by
    intro m d
    induction d with
    | zero =>
      intro _ c hc
      refine ⟨m, by omega, le_rfl, ?_⟩
      rw [Finset.sum_eq_single c]
      · simp [treeTruncate, hc]
      · intro c' _ hc'ne
        have h1 : dyadicAncestor le_rfl c' = c' := by
          ext i; change (c' i : ℕ) / 2 ^ (m - m) = _; simp
        have h2 : dyadicAncestor le_rfl c = c := by
          ext i; change (c i : ℕ) / 2 ^ (m - m) = _; simp
        simp [h1, h2, hc'ne]
      · intro hmem; exact absurd (Finset.mem_univ c) hmem
    | succ d ih =>
      intro hd c hc
      set j := m - (d + 1)
      set anc := dyadicAncestor (Nat.sub_le m (d + 1)) c
      set tot : ℝ≥0 := ∑ c' : Fin n → Fin (2 ^ m),
        if dyadicAncestor (Nat.sub_le m (d + 1)) c' = anc then treeTruncate K s m d c' else 0
      set cap : ℝ≥0 := dyadicCap s j
      by_cases hlt : cap < tot
      · refine ⟨j, le_rfl, Nat.sub_le m (d + 1), ?_⟩
        have hterm : ∀ c' : Fin n → Fin (2 ^ m),
            (if dyadicAncestor (Nat.sub_le m (d + 1)) c' = anc then treeTruncate K s m (d + 1) c' else 0) =
            (if dyadicAncestor (Nat.sub_le m (d + 1)) c' = anc then treeTruncate K s m d c' else 0) *
              (cap / tot) := fun c' => by
          by_cases h1 : dyadicAncestor (Nat.sub_le m (d + 1)) c' = anc
          · simp only [h1, ↓reduceIte]
            dsimp only [treeTruncate]
            have htot_eq : (∑ c'' : Fin n → Fin (2 ^ m),
                if dyadicAncestor (Nat.sub_le m (d + 1)) c'' =
                    dyadicAncestor (Nat.sub_le m (d + 1)) c'
                then treeTruncate K s m d c'' else 0) = tot := by
              refine Finset.sum_congr rfl fun c'' _ => by rw [h1]
            rw [htot_eq, ite_eq_left_iff.mpr (fun h => absurd hlt h)]
          · simp only [h1, ↓reduceIte, zero_mul]
        change (∑ c' : Fin n → Fin (2 ^ m),
          if dyadicAncestor (Nat.sub_le m (d + 1)) c' = anc then treeTruncate K s m (d + 1) c' else 0) = cap
        simp_rw [hterm]
        rw [← Finset.sum_mul, mul_div_cancel₀ _ (ne_of_gt (lt_of_le_of_lt bot_le hlt))]
      · -- Leaves in anc are unchanged, so IH witness still holds!
        obtain ⟨k, hk1, hk2, hkeq⟩ := ih (by omega) c hc
        refine ⟨k, by omega, hk2, ?_⟩
        rw [← hkeq]
        refine Finset.sum_congr rfl fun c' _ => ?_
        split_ifs with hc'
        · -- c' shares the same level-k ancestor (with k ≥ m - d > j), hence the same level-j ancestor!
          have hanc_c' : dyadicAncestor (Nat.sub_le m (d + 1)) c' = anc := by
            have hjk : j ≤ k := by omega
            have hcomp : ∀ u : Fin n → Fin (2 ^ m),
                dyadicAncestor (Nat.sub_le m (d + 1)) u =
                  dyadicAncestor hjk (dyadicAncestor hk2 u) := fun u => by
              ext i
              change (u i : ℕ) / 2 ^ (m - j) = ((u i : ℕ) / 2 ^ (m - k)) / 2 ^ (k - j)
              rw [Nat.div_div_eq_div_mul, ← pow_add]; congr 2; omega
            rw [hcomp c', hc', ← hcomp c]
          dsimp only [treeTruncate]
          have htot_eq : (∑ c'' : Fin n → Fin (2 ^ m),
              if dyadicAncestor (Nat.sub_le m (d + 1)) c'' =
                  dyadicAncestor (Nat.sub_le m (d + 1)) c'
              then treeTruncate K s m d c'' else 0) = tot := by
            refine Finset.sum_congr rfl fun c'' _ => by rw [hanc_c']
          rw [htot_eq, ite_eq_right_iff.mpr (fun h => absurd h hlt)]
        · rfl
  -- Total weight at d = m is at least dyadicContent n s K
  have htot_ge : ∀ m : ℕ,
      dyadicContent n s K ≤ ((∑ c : Fin n → Fin (2 ^ m), treeTruncate K s m m c : ℝ≥0) : ℝ≥0∞) := by
    intro m
    let full : DyadicIdx n → Prop := fun q =>
      ∃ hqm : q.1 ≤ m,
        ∑ c : Fin n → Fin (2 ^ m),
          (if dyadicAncestor hqm c = q.2 then treeTruncate K s m m c else 0) = dyadicCap s q.1
    let maxFull : DyadicIdx n → Prop := fun q =>
      full q ∧ ∀ (k : ℕ) (hk : k < q.1), ¬ full ⟨k, dyadicAncestor (le_of_lt hk) q.2⟩
    -- Collect all maximal full cubes of level ≤ m into a Finset
    let S : Finset (DyadicIdx n) :=
      ((Finset.range (m + 1)).sigma fun k => (Finset.univ : Finset (Fin n → Fin (2 ^ k)))).filter
        fun q => maxFull q
    have hS_cov : K ⊆ ⋃ q ∈ S, dyadicSet q := by
      intro x hxK
      let c := dyadicCoord n m x (hK_sub hxK)
      have hxc := mem_dyadicCube_dyadicCoord (j := m) (hK_sub hxK)
      obtain ⟨k, _, hkm, hkeq⟩ := hinv_eq m m le_rfl c ⟨x, hxK, hxc⟩
      have hex : ∃ r : ℕ, ∃ hrm : r ≤ m, full ⟨r, dyadicAncestor hrm c⟩ :=
        ⟨k, hkm, hkm, hkeq⟩
      let r₀ := Nat.find hex
      obtain ⟨hr₀, hfr₀⟩ := Nat.find_spec hex
      have hmax : maxFull ⟨r₀, dyadicAncestor hr₀ c⟩ := by
        refine ⟨hfr₀, fun r' hr' hfr' => ?_⟩
        have hlt_r' : r' < r₀ := hr'
        have hanc_eq : dyadicAncestor (le_of_lt hlt_r') (dyadicAncestor hr₀ c) =
            dyadicAncestor (le_trans (le_of_lt hlt_r') hr₀) c := by
          ext i
          change ((c i : ℕ) / 2 ^ (m - r₀)) / 2 ^ (r₀ - r') = (c i : ℕ) / 2 ^ (m - r')
          rw [Nat.div_div_eq_div_mul, ← pow_add]; congr 2; omega
        rw [hanc_eq] at hfr'
        exact Nat.find_min hex hlt_r' ⟨le_trans (le_of_lt hlt_r') hr₀, hfr'⟩
      refine Set.mem_iUnion₂.mpr ⟨⟨r₀, dyadicAncestor hr₀ c⟩, ?_,
        dyadicCube_subset_ancestor hr₀ c hxc⟩
      refine Finset.mem_filter.mpr ⟨?_, hmax⟩
      exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hr₀), Finset.mem_univ _⟩
    have hS_disj : Set.Pairwise (S : Set (DyadicIdx n)) fun q₁ q₂ =>
        Disjoint (dyadicSet q₁) (dyadicSet q₂) := by
      intro q₁ hq₁ q₂ hq₂ hne
      have hm₁ := (Finset.mem_filter.mp hq₁).2
      have hm₂ := (Finset.mem_filter.mp hq₂).2
      rcases dyadicSet_disjoint_or_subset q₁ q₂ with hdisj | hsub | hsup
      · exact hdisj
      · exfalso
        have hlt : q₂.1 < q₁.1 := by
          by_contra hge
          have hle : q₁.1 ≤ q₂.1 := by omega
          rcases eq_or_lt_of_le hle with heq | hlt'
          · -- Same level and nonempty intersection ⇒ equal
            have hne_q1 : (dyadicSet q₁).Nonempty := by
              refine ⟨WithLp.toLp 2 (fun i => ((q₁.2 i : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ q₁.1), fun i => ?_⟩
              have hpos : (0 : ℝ) < (2⁻¹ : ℝ) ^ q₁.1 := by positivity
              exact ⟨le_rfl, by change ((q₁.2 i : ℕ) : ℝ) * _ < (((q₁.2 i : ℕ) : ℝ) + 1) * _; nlinarith⟩
            obtain ⟨x, hx⟩ := hne_q1
            have hx2 := hsub hx
            cases q₁ with | mk j₁ c₁ =>
            cases q₂ with | mk j₂ c₂ =>
            dsimp at heq; subst heq
            have hc_eq : c₁ = c₂ := by
              by_contra hne_c; exact Set.disjoint_left.mp (dyadicCube_disjoint_of_ne hne_c) hx hx2
            exact hne (by subst hc_eq; rfl)
          · -- q₁ ⊆ q₂ with q₁.1 < q₂.1 is impossible (volume/measure or pick two points)
            have h1 : (dyadicSet q₁).Nonempty := by
              refine ⟨WithLp.toLp 2 (fun i => ((q₁.2 i : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ q₁.1), fun i => ?_⟩
              have hpos : (0 : ℝ) < (2⁻¹ : ℝ) ^ q₁.1 := by positivity
              exact ⟨le_rfl, by change ((q₁.2 i : ℕ) : ℝ) * _ < (((q₁.2 i : ℕ) : ℝ) + 1) * _; nlinarith⟩
            -- Pick a point in q₁ whose first coordinate isn't in q₂? Simpler: n = 0 has unique cube at each level
            -- Actually, if q₁ ⊆ q₂ and q₁.1 < q₂.1 then diam/measure contradicts unless n = 0!
            -- Wait: when n = 0, ALL cubes equal univ, so q₁.1 < q₂.1 gives q₁ is an ancestor of q₂, contradicting hm₂!
            have hanc_eq : dyadicAncestor (le_of_lt hlt') q₂.2 = q₁.2 := by
              by_contra hne_a
              obtain ⟨x, hx⟩ := h1
              exact Set.disjoint_left.mp (dyadicCube_disjoint_of_ne hne_a)
                (dyadicCube_subset_ancestor (le_of_lt hlt') q₂.2 (hsub hx)) hx
            exact hm₂.2 q₁.1 hlt' (hanc_eq.symm ▸ hm₁.1)
        have hne_q1 : (dyadicSet q₁).Nonempty := by
          refine ⟨WithLp.toLp 2 (fun i => ((q₁.2 i : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ q₁.1), fun i => ?_⟩
          have hpos : (0 : ℝ) < (2⁻¹ : ℝ) ^ q₁.1 := by positivity
          exact ⟨le_rfl, by change ((q₁.2 i : ℕ) : ℝ) * _ < (((q₁.2 i : ℕ) : ℝ) + 1) * _; nlinarith⟩
        obtain ⟨x, hx⟩ := hne_q1
        have hanc_eq : dyadicAncestor (le_of_lt hlt) q₁.2 = q₂.2 := by
          by_contra hne_a
          exact Set.disjoint_left.mp (dyadicCube_disjoint_of_ne hne_a)
            (dyadicCube_subset_ancestor (le_of_lt hlt) q₁.2 hx) (hsub hx)
        exact hm₁.2 q₂.1 hlt (hanc_eq.symm ▸ hm₂.1)
      · exfalso
        have hlt : q₁.1 < q₂.1 := by
          by_contra hge
          have hle : q₂.1 ≤ q₁.1 := by omega
          rcases eq_or_lt_of_le hle with heq | hlt'
          · have hne_q2 : (dyadicSet q₂).Nonempty := by
              refine ⟨WithLp.toLp 2 (fun i => ((q₂.2 i : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ q₂.1), fun i => ?_⟩
              have hpos : (0 : ℝ) < (2⁻¹ : ℝ) ^ q₂.1 := by positivity
              exact ⟨le_rfl, by change ((q₂.2 i : ℕ) : ℝ) * _ < (((q₂.2 i : ℕ) : ℝ) + 1) * _; nlinarith⟩
            obtain ⟨x, hx⟩ := hne_q2
            have hx1 := hsup hx
            cases q₁ with | mk j₁ c₁ =>
            cases q₂ with | mk j₂ c₂ =>
            dsimp at heq; subst heq
            have hc_eq : c₁ = c₂ := by
              by_contra hne_c; exact Set.disjoint_left.mp (dyadicCube_disjoint_of_ne hne_c) hx1 hx
            exact hne (by subst hc_eq; rfl)
          · have hne_q2 : (dyadicSet q₂).Nonempty := by
              refine ⟨WithLp.toLp 2 (fun i => ((q₂.2 i : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ q₂.1), fun i => ?_⟩
              have hpos : (0 : ℝ) < (2⁻¹ : ℝ) ^ q₂.1 := by positivity
              exact ⟨le_rfl, by change ((q₂.2 i : ℕ) : ℝ) * _ < (((q₂.2 i : ℕ) : ℝ) + 1) * _; nlinarith⟩
            obtain ⟨x, hx⟩ := hne_q2
            have hanc_eq : dyadicAncestor (le_of_lt hlt') q₁.2 = q₂.2 := by
              by_contra hne_a
              exact Set.disjoint_left.mp (dyadicCube_disjoint_of_ne hne_a)
                (dyadicCube_subset_ancestor (le_of_lt hlt') q₁.2 (hsup hx)) hx
            exact hm₁.2 q₂.1 hlt' (hanc_eq.symm ▸ hm₂.1)
        have hne_q2 : (dyadicSet q₂).Nonempty := by
          refine ⟨WithLp.toLp 2 (fun i => ((q₂.2 i : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ q₂.1), fun i => ?_⟩
          have hpos : (0 : ℝ) < (2⁻¹ : ℝ) ^ q₂.1 := by positivity
          exact ⟨le_rfl, by change ((q₂.2 i : ℕ) : ℝ) * _ < (((q₂.2 i : ℕ) : ℝ) + 1) * _; nlinarith⟩
        obtain ⟨x, hx⟩ := hne_q2
        have hanc_eq : dyadicAncestor (le_of_lt hlt) q₂.2 = q₁.2 := by
          by_contra hne_a
          exact Set.disjoint_left.mp (dyadicCube_disjoint_of_ne hne_a)
            (dyadicCube_subset_ancestor (le_of_lt hlt) q₂.2 hx) (hsup hx)
        exact hm₂.2 q₁.1 hlt (hanc_eq.symm ▸ hm₁.1)
    refine (dyadicContent_le_of_finset hs S hS_cov).trans ?_
    -- Each q ∈ S has dyadicWeight s q.1 = sum of treeTruncate over its leaves, and leaves are disjoint across S
    have hsum_S : ∑ q ∈ S, dyadicWeight s q.1 =
        ((∑ q ∈ S, ∑ c : Fin n → Fin (2 ^ m),
          if h : q.1 ≤ m then (if dyadicAncestor h c = q.2 then treeTruncate K s m m c else 0)
          else 0 : ℝ≥0) : ℝ≥0∞) := by
      push_cast
      refine Finset.sum_congr rfl fun q hq => ?_
      obtain ⟨hqm, hqeq⟩ := (Finset.mem_filter.mp hq).2.1
      have hite : (∑ c : Fin n → Fin (2 ^ m),
          (if h : q.1 ≤ m then (if dyadicAncestor h c = q.2 then treeTruncate K s m m c else 0) else 0)) =
          dyadicCap s q.1 := by
        rw [← hqeq]
        refine Finset.sum_congr rfl fun c _ => by simp [hqm]
      rw [dyadicWeight, ENNReal.ofReal_eq_coe_nnreal (by positivity)]
      change (dyadicCap s q.1 : ℝ≥0∞) = _
      rw [← hite]
      push_cast; rfl
    rw [hsum_S]
    gcongr
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun c _ => ?_
    -- Each leaf c belongs to at most one q ∈ S
    by_cases hex : ∃ q ∈ S, ∃ h : q.1 ≤ m, dyadicAncestor h c = q.2
    · obtain ⟨q₀, hq₀S, hq₀m, hq₀eq⟩ := hex
      rw [Finset.sum_eq_single q₀]
      · simp [hq₀m, hq₀eq]
      · intro q hqS hqq₀
        split_ifs with hqm hanc
        · exfalso
          have hne_c : (dyadicCube n m c).Nonempty := by
            refine ⟨WithLp.toLp 2 (fun i => ((c i : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ m), fun i => ?_⟩
            have hpos : (0 : ℝ) < (2⁻¹ : ℝ) ^ m := by positivity
            exact ⟨le_rfl, by change ((c i : ℕ) : ℝ) * _ < (((c i : ℕ) : ℝ) + 1) * _; nlinarith⟩
          obtain ⟨x, hx⟩ := hne_c
          have hx1 : x ∈ dyadicSet q := by
            dsimp [dyadicSet]; rw [← hanc]; exact dyadicCube_subset_ancestor hqm c hx
          have hx2 : x ∈ dyadicSet q₀ := by
            dsimp [dyadicSet]; rw [← hq₀eq]; exact dyadicCube_subset_ancestor hq₀m c hx
          exact Set.disjoint_left.mp (hS_disj hqS hq₀S hqq₀) hx1 hx2
        · rfl
        · rfl
      · intro hmem; exact absurd hq₀S hmem
    · push Not at hex
      have h0 : ∑ q ∈ S,
          (if h : q.1 ≤ m then (if dyadicAncestor h c = q.2 then treeTruncate K s m m c else 0)
            else 0) = 0 := by
        refine Finset.sum_eq_zero fun q hq => ?_
        split_ifs with hqm hanc
        · exact absurd hanc (hex q hq hqm)
        · rfl
        · rfl
      rw [h0]; exact bot_le
  -- Build probability measures ν_m on K
  have hK_ne_top : dyadicContent n s K ≠ ⊤ := by
    have hK_root : K ⊆ dyadicSet ⟨0, fun _ => ⟨0, by norm_num⟩⟩ := fun x hx i => by
      simpa [dyadicSet, dyadicCube] using hK_sub hx i
    have hle : dyadicContent n s K ≤ dyadicWeight s 0 := by
      have h1 : K = K ∩ dyadicSet ⟨0, fun _ => ⟨0, by norm_num⟩⟩ := (Set.inter_eq_left.mpr hK_root).symm
      rw [h1]
      exact dyadicContent_le_weight hs K ⟨0, fun _ => ⟨0, by norm_num⟩⟩
    exact ne_top_of_le_ne_top (by dsimp [dyadicWeight]; exact ENNReal.ofReal_ne_top) hle
  let α_nn : ℝ≥0 := (dyadicContent n s K).toNNReal
  have hα_pos : 0 < α_nn := ENNReal.toNNReal_pos (ne_of_gt hK_pos) hK_ne_top
  have hα_coe : (α_nn : ℝ≥0∞) = dyadicContent n s K := ENNReal.coe_toNNReal hK_ne_top
  let pickPt : (m : ℕ) → (Fin n → Fin (2 ^ m)) → K := fun m c =>
    if h : (K ∩ dyadicCube n m c).Nonempty then ⟨h.choose, h.choose_spec.1⟩ else Classical.arbitrary K
  have hpickPt_mem : ∀ m c (h : (K ∩ dyadicCube n m c).Nonempty),
      (pickPt m c : Euc n) ∈ dyadicCube n m c := fun m c h => by
    simp only [pickPt, h, ↓reduceDIte]; exact h.choose_spec.2
  have hweight_zero_of_empty : ∀ m d c, ¬ (K ∩ dyadicCube n m c).Nonempty →
      treeTruncate K s m d c = 0 := by
    intro m d
    induction d with
    | zero => intro c hc; simp [treeTruncate, hc]
    | succ d ih =>
      intro c hc; dsimp only [treeTruncate]; rw [ih c hc]; split_ifs <;> simp
  let totW : ℕ → ℝ≥0 := fun m => ∑ c : Fin n → Fin (2 ^ m), treeTruncate K s m m c
  have htotW_ge : ∀ m, α_nn ≤ totW m := fun m => by
    have h1 := htot_ge m
    rw [← hα_coe] at h1
    exact_mod_cast h1
  have htotW_pos : ∀ m, 0 < totW m := fun m => lt_of_lt_of_le hα_pos (htotW_ge m)
  let ν_meas : ℕ → Measure K := fun m =>
    ∑ c : Fin n → Fin (2 ^ m), ((treeTruncate K s m m c / totW m : ℝ≥0) : ℝ≥0∞) •
      Measure.dirac (pickPt m c)
  have hfin_sum_apply : ∀ {ι : Type} (S : Finset ι) (f : ι → Measure K) (A : Set K),
      (∑ i ∈ S, f i) A = ∑ i ∈ S, f i A := by
    intro ι S f A
    refine Finset.induction_on S (by simp) fun a S' ha ih => ?_
    rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]
  have hν_prob : ∀ m, IsProbabilityMeasure (ν_meas m) := fun m => by
    constructor
    dsimp only [ν_meas]
    rw [hfin_sum_apply Finset.univ
      (fun c : Fin n → Fin (2 ^ m) => ((treeTruncate K s m m c / totW m : ℝ≥0) : ℝ≥0∞) •
        Measure.dirac (pickPt m c))]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]
    rw [show (∑ c : Fin n → Fin (2 ^ m), ((treeTruncate K s m m c / totW m : ℝ≥0) : ℝ≥0∞)) =
        ((∑ c : Fin n → Fin (2 ^ m), treeTruncate K s m m c / totW m : ℝ≥0) : ℝ≥0∞) by
      push_cast; rfl]
    rw [← Finset.sum_div, div_self (ne_of_gt (htotW_pos m)), ENNReal.coe_one]
  let ν_seq : ℕ → ProbabilityMeasure K := fun m => ⟨ν_meas m, hν_prob m⟩
  -- Extract a cluster point ν of ν_seq in the compact space ProbabilityMeasure K
  obtain ⟨ν, _, hcluster⟩ := isCompact_univ.exists_clusterPt (f := Filter.map ν_seq atTop)
    (by simp)
  -- Open-ball bound for ν_m at every m ≥ k
  let C_ball : ℝ≥0 := ⟨(5 : ℝ) ^ n * (2 : ℝ) ^ s / (α_nn : ℝ), by positivity⟩
  have hνm_ball : ∀ (x : Euc n) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1),
      ∀ᶠ m : ℕ in atTop,
        (ν_seq m : Measure K) (Subtype.val ⁻¹' Metric.ball x r) ≤
          (C_ball : ℝ≥0∞) * ENNReal.ofReal (r ^ s) := by
    intro x r hr0 hr1
    -- Pick k with (2⁻¹)^{k+1} < r ≤ (2⁻¹)^k
    have hex_k : ∃ k : ℕ, (2⁻¹ : ℝ) ^ k < r := by
      have htend := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)
      exact ((tendsto_order.mp htend).2 r hr0).exists
    let n₁ := Nat.find hex_k
    have hn₁_lt : (2⁻¹ : ℝ) ^ n₁ < r := Nat.find_spec hex_k
    have hn₁_pos : 0 < n₁ := by
      by_contra h0
      have hn0 : n₁ = 0 := by omega
      rw [hn0, pow_zero] at hn₁_lt; linarith
    set k : ℕ := n₁ - 1
    have hk_succ : k + 1 = n₁ := by omega
    have hr_gt : (2⁻¹ : ℝ) ^ (k + 1) < r := by rw [hk_succ]; exact hn₁_lt
    have hr_le : r ≤ (2⁻¹ : ℝ) ^ k := by
      have hmin := Nat.find_min hex_k (show k < n₁ by omega)
      push Not at hmin; exact hmin
    obtain ⟨S_k, hSk_cov, hSk_card⟩ := ball_inter_dyadicCube_card n k x hr0
    have hceil_le : Nat.ceil (r * (2 : ℝ) ^ k) ≤ 1 := by
      apply Nat.ceil_le.mpr
      have : r * (2 : ℝ) ^ k ≤ 1 := by
        rw [inv_pow] at hr_le
        calc r * (2 : ℝ) ^ k ≤ ((2 : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ k := by gcongr
          _ = 1 := inv_mul_cancel₀ (by positivity)
      exact_mod_cast this
    have hSk_card5 : S_k.card ≤ 5 ^ n := by
      refine hSk_card.trans (Nat.pow_le_pow_left (by omega) n)
    refine Filter.eventually_atTop.mpr ⟨k, fun m hkm => ?_⟩
    change (ν_meas m) (Subtype.val ⁻¹' Metric.ball x r) ≤ (C_ball : ℝ≥0∞) * ENNReal.ofReal (r ^ s)
    dsimp only [ν_meas]
    rw [hfin_sum_apply Finset.univ
      (fun c : Fin n → Fin (2 ^ m) => ((treeTruncate K s m m c / totW m : ℝ≥0) : ℝ≥0∞) •
        Measure.dirac (pickPt m c))]
    simp only [smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (Metric.isOpen_ball.preimage continuous_subtypeVal).measurableSet]
    have hle_sum : ∑ c : Fin n → Fin (2 ^ m),
        ((treeTruncate K s m m c / totW m : ℝ≥0) : ℝ≥0∞) *
          (Subtype.val ⁻¹' Metric.ball x r).indicator (1 : K → ℝ≥0∞) (pickPt m c) ≤
        ∑ q ∈ S_k, ∑ c : Fin n → Fin (2 ^ m),
          if dyadicAncestor hkm c = q then ((treeTruncate K s m m c / totW m : ℝ≥0) : ℝ≥0∞) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun c _ => ?_
      by_cases hhit : (K ∩ dyadicCube n m c).Nonempty
      · by_cases hmem : pickPt m c ∈ Subtype.val ⁻¹' Metric.ball x r
        · rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
          have hpt_in : (pickPt m c : Euc n) ∈ Metric.ball x r ∩ halfOpenUnitCube n :=
            ⟨hmem, hK_sub (pickPt m c).2⟩
          obtain ⟨q₀, hq₀S, hq₀mem⟩ := Set.mem_iUnion₂.mp (hSk_cov hpt_in)
          have hanc_eq : dyadicAncestor hkm c = q₀ := by
            by_contra hne
            exact Set.disjoint_left.mp (dyadicCube_disjoint_of_ne hne)
              (dyadicCube_subset_ancestor hkm c (hpickPt_mem m c hhit)) hq₀mem
          calc ((treeTruncate K s m m c / totW m : ℝ≥0) : ℝ≥0∞)
              = if dyadicAncestor hkm c = q₀ then ((treeTruncate K s m m c / totW m : ℝ≥0) : ℝ≥0∞) else 0 := by
                simp [hanc_eq]
            _ ≤ ∑ q ∈ S_k, if dyadicAncestor hkm c = q
                  then ((treeTruncate K s m m c / totW m : ℝ≥0) : ℝ≥0∞) else 0 :=
                Finset.single_le_sum
                  (f := fun q => if dyadicAncestor hkm c = q
                    then ((treeTruncate K s m m c / totW m : ℝ≥0) : ℝ≥0∞) else 0)
                  (fun _ _ => bot_le) hq₀S
        · rw [Set.indicator_of_notMem hmem, mul_zero]; exact bot_le
      · rw [hweight_zero_of_empty m m c hhit, zero_div, ENNReal.coe_zero, zero_mul]; exact bot_le
    refine hle_sum.trans ?_
    have hq_le : ∀ q ∈ S_k,
        ∑ c : Fin n → Fin (2 ^ m),
          (if dyadicAncestor hkm c = q then ((treeTruncate K s m m c / totW m : ℝ≥0) : ℝ≥0∞) else 0) ≤
        ((dyadicCap s k / α_nn : ℝ≥0) : ℝ≥0∞) := fun q _ => by
      have h1 : ∑ c : Fin n → Fin (2 ^ m),
          (if dyadicAncestor hkm c = q then ((treeTruncate K s m m c / totW m : ℝ≥0) : ℝ≥0∞) else 0) =
          (((∑ c : Fin n → Fin (2 ^ m),
            if dyadicAncestor hkm c = q then treeTruncate K s m m c else 0) / totW m : ℝ≥0) : ℝ≥0∞) := by
        rw [Finset.sum_div]
        push_cast
        refine Finset.sum_congr rfl fun c _ => by split_ifs <;> simp
      rw [h1]
      gcongr
      · exact hinv_le m m le_rfl k (by omega) hkm q
      · exact htotW_ge m
    calc ∑ q ∈ S_k, ∑ c : Fin n → Fin (2 ^ m),
            (if dyadicAncestor hkm c = q then ((treeTruncate K s m m c / totW m : ℝ≥0) : ℝ≥0∞) else 0)
        ≤ ∑ _q ∈ S_k, ((dyadicCap s k / α_nn : ℝ≥0) : ℝ≥0∞) :=
          Finset.sum_le_sum hq_le
      _ = (S_k.card : ℝ≥0∞) * ((dyadicCap s k / α_nn : ℝ≥0) : ℝ≥0∞) := by simp
      _ ≤ (5 ^ n : ℝ≥0∞) * ((dyadicCap s k / α_nn : ℝ≥0) : ℝ≥0∞) := by
          gcongr; exact_mod_cast hSk_card5
      _ ≤ (C_ball : ℝ≥0∞) * ENNReal.ofReal (r ^ s) := by
          have hr_k : ((2⁻¹ : ℝ) ^ k) ^ s ≤ (2 : ℝ) ^ s * r ^ s := by
            have h2r : (2⁻¹ : ℝ) ^ k ≤ 2 * r := by
              have : (2⁻¹ : ℝ) ^ (k + 1) = (2⁻¹ : ℝ) ^ k * 2⁻¹ := pow_succ _ _
              linarith
            calc ((2⁻¹ : ℝ) ^ k) ^ s ≤ (2 * r) ^ s :=
                  Real.rpow_le_rpow (by positivity) h2r (le_of_lt hs)
              _ = (2 : ℝ) ^ s * r ^ s := Real.mul_rpow (by norm_num) (le_of_lt hr0)
          rw [show (C_ball : ℝ≥0∞) = ENNReal.ofReal (C_ball : ℝ) from (ENNReal.ofReal_coe_nnreal).symm,
            ← ENNReal.ofReal_mul (NNReal.coe_nonneg C_ball)]
          have hlhs : (5 ^ n : ℝ≥0∞) * ((dyadicCap s k / α_nn : ℝ≥0) : ℝ≥0∞) =
              ENNReal.ofReal ((5 : ℝ) ^ n * (((2⁻¹ : ℝ) ^ k) ^ s / (α_nn : ℝ))) := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
            congr 1
            · simp
            · rw [← ENNReal.ofReal_coe_nnreal]; rfl
          rw [hlhs]
          apply ENNReal.ofReal_le_ofReal
          have hC_eq : (C_ball : ℝ) * r ^ s = (5 : ℝ) ^ n * ((2 : ℝ) ^ s * r ^ s / (α_nn : ℝ)) := by
            change ((5 : ℝ) ^ n * (2 : ℝ) ^ s / (α_nn : ℝ)) * r ^ s = _
            ring
          rw [hC_eq]
          gcongr
  -- Pass to the cluster point ν via Portmanteau (le_liminf_measure_open_of_tendsto)
  have hν_ball : ∀ (x : Euc n) {r : ℝ}, 0 < r → r ≤ 1 →
      (ν : Measure K) (Subtype.val ⁻¹' Metric.ball x r) ≤
        (C_ball : ℝ≥0∞) * ENNReal.ofReal (r ^ s) := by
    intro x r hr0 hr1
    let L : Filter (ProbabilityMeasure K) := 𝓝 ν ⊓ Filter.map ν_seq atTop
    have : L.NeBot := hcluster.neBot
    have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto (L := L) (μs := id)
      inf_le_left ((Metric.isOpen_ball (x := x) (ε := r)).preimage continuous_subtypeVal)
    have hev : ∀ᶠ (μ' : ProbabilityMeasure K) in Filter.map ν_seq atTop,
        (μ' : Measure K) (Subtype.val ⁻¹' Metric.ball x r) ≤
          (C_ball : ℝ≥0∞) * ENNReal.ofReal (r ^ s) := by
      rw [Filter.eventually_map]
      exact hνm_ball x hr0 hr1
    have hevL : ∀ᶠ (μ' : ProbabilityMeasure K) in L,
        (μ' : Measure K) (Subtype.val ⁻¹' Metric.ball x r) ≤
          (C_ball : ℝ≥0∞) * ENNReal.ofReal (r ^ s) :=
      Filter.Eventually.filter_mono inf_le_right hev
    refine hlim.trans ?_
    refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
    obtain ⟨μ', h1, h2⟩ := (hb.and hevL).exists
    exact h1.trans h2
  -- Push ν forward to Euc n via Subtype.val
  let μ : Measure (Euc n) := (ν : Measure K).map (Subtype.val : K → Euc n)
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply measurable_subtypeVal MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hμK : μ K = 1 := by
    rw [Measure.map_apply measurable_subtypeVal hK_comp.measurableSet]
    have hpre : (Subtype.val : K → Euc n) ⁻¹' K = Set.univ := by ext ⟨x, hx⟩; simp
    rw [hpre, measure_univ]
  let C_final : ℝ≥0 := ⟨max ((C_ball : ℝ) * (2 : ℝ) ^ s) ((2 : ℝ) ^ s), by positivity⟩
  refine ⟨μ, hμ_prob, C_final, hμK, fun x r hr => ?_⟩
  by_cases hr_small : 2 * r ≤ 1
  · calc μ (Metric.closedBall x r)
        ≤ μ (Metric.ball x (2 * r)) := measure_mono (Metric.closedBall_subset_ball (by linarith))
      _ = (ν : Measure K) (Subtype.val ⁻¹' Metric.ball x (2 * r)) :=
          Measure.map_apply measurable_subtypeVal Metric.isOpen_ball.measurableSet
      _ ≤ (C_ball : ℝ≥0∞) * ENNReal.ofReal ((2 * r) ^ s) := hν_ball x (by positivity) hr_small
      _ = (C_ball : ℝ≥0∞) * (ENNReal.ofReal ((2 : ℝ) ^ s) * ENNReal.ofReal (r ^ s)) := by
          rw [Real.mul_rpow (by norm_num) (le_of_lt hr), ENNReal.ofReal_mul (by positivity)]
      _ ≤ (C_final : ℝ≥0∞) * ENNReal.ofReal (r ^ s) := by
          rw [← mul_assoc]
          gcongr
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
            ← ENNReal.ofReal_mul (NNReal.coe_nonneg C_ball)]
          exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  · push Not at hr_small
    calc μ (Metric.closedBall x r)
        ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ s * r ^ s) := by
          rw [← ENNReal.ofReal_one]
          apply ENNReal.ofReal_le_ofReal
          rw [← Real.mul_rpow (by norm_num) (le_of_lt hr)]
          exact Real.one_le_rpow (le_of_lt hr_small) (le_of_lt hs)
      _ = ENNReal.ofReal ((2 : ℝ) ^ s) * ENNReal.ofReal (r ^ s) :=
          ENNReal.ofReal_mul (by positivity)
      _ ≤ (C_final : ℝ≥0∞) * ENNReal.ofReal (r ^ s) := by
          gcongr
          rw [← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal (le_max_right _ _)

/-! ### 5. Full Borel Frostman's Lemma in `ℝⁿ` (`borelFrostman : BorelFrostmanHypothesis`) -/

/-- Zero dyadic content implies zero `s`-dimensional Hausdorff measure (`s > 0`). -/
lemma hausdorffMeasure_eq_zero_of_dyadicContent_eq_zero {n : ℕ} {s : ℝ} (hs : 0 < s)
    {E : Set (Euc n)} (h0 : dyadicContent n s E = 0) :
    Measure.hausdorffMeasure s E = 0 := by
  have hle_eps : ∀ q : ℕ, ∃ cov : ℕ → DyadicIdx n,
      E ⊆ ⋃ i, dyadicSet (cov i) ∧
      ∑' i : ℕ, dyadicWeight s (cov i).1 < ENNReal.ofReal (1 / ((q : ℝ) + 1)) := fun q => by
    have hlt : dyadicContent n s E < ENNReal.ofReal (1 / ((q : ℝ) + 1)) := by
      rw [h0]; exact ENNReal.ofReal_pos.mpr (by positivity)
    simpa [dyadicContent, iInf_lt_iff] using hlt
  choose cov hcov_sub hcov_sum using hle_eps
  let r_seq : ℕ → ℝ≥0∞ := fun q =>
    ENNReal.ofReal ((Real.sqrt (n : ℝ) + 1) * (1 / ((q : ℝ) + 1)) ^ (s⁻¹))
  have hr_tendsto : Tendsto r_seq atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    have h1 : Tendsto (fun q : ℕ => (1 : ℝ) / ((q : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Tendsto (fun q : ℕ => ((1 : ℝ) / ((q : ℝ) + 1)) ^ (s⁻¹)) atTop (𝓝 0) := by
      have hcont := (Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ s⁻¹)).continuousAt (x := 0)
      simpa [Function.comp_def, Real.zero_rpow (inv_ne_zero (ne_of_gt hs))] using hcont.tendsto.comp h1
    simpa [mul_zero] using h2.const_mul (Real.sqrt (n : ℝ) + 1)
  have hdiam_le : ∀ q i : ℕ, Metric.ediam (dyadicSet (cov q i)) ≤ r_seq q := by
    intro q i
    have hw_lt : dyadicWeight s (cov q i).1 < ENNReal.ofReal (1 / ((q : ℝ) + 1)) :=
      lt_of_le_of_lt (le_tsum (fun k => dyadicWeight s (cov q k).1) i) (hcov_sum q)
    have hpow_lt : ((2⁻¹ : ℝ) ^ (cov q i).1) ^ s < 1 / ((q : ℝ) + 1) :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hw_lt
    have hside_lt : (2⁻¹ : ℝ) ^ (cov q i).1 ≤ (1 / ((q : ℝ) + 1)) ^ (s⁻¹) := by
      have h1 := Real.rpow_le_rpow (by positivity) (le_of_lt hpow_lt) (by positivity : (0 : ℝ) ≤ s⁻¹)
      rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ (ne_of_gt hs), Real.rpow_one] at h1
      exact h1
    have hdiam_cube : Metric.ediam (dyadicSet (cov q i)) ≤
        ENNReal.ofReal ((Real.sqrt (n : ℝ) + 1) * (2⁻¹ : ℝ) ^ (cov q i).1) := by
      refine Metric.ediam_le_of_forall_dist_le fun x hx y hy => ?_
      rw [dist_eq_norm]
      have hsq : ‖x - y‖ ^ 2 ≤ ((Real.sqrt (n : ℝ) + 1) * (2⁻¹ : ℝ) ^ (cov q i).1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ r : Fin n, ‖(x - y) r‖ ^ 2
            ≤ ∑ _r : Fin n, ((2⁻¹ : ℝ) ^ (cov q i).1) ^ 2 := by
              refine Finset.sum_le_sum fun r _ => ?_
              rw [PiLp.sub_apply, Real.norm_eq_abs]
              have hxr := hx r; have hyr := hy r
              have habs : |x r - y r| ≤ (2⁻¹ : ℝ) ^ (cov q i).1 := by
                rw [abs_le]; constructor <;> linarith
              exact pow_le_pow_left₀ (abs_nonneg _) habs 2
          _ = (n : ℝ) * ((2⁻¹ : ℝ) ^ (cov q i).1) ^ 2 := by simp
          _ ≤ ((Real.sqrt (n : ℝ) + 1) * (2⁻¹ : ℝ) ^ (cov q i).1) ^ 2 := by
              rw [mul_pow]
              gcongr
              have hsq_n : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
              nlinarith [Real.sqrt_nonneg (n : ℝ)]
      nlinarith [norm_nonneg (x - y), show (0 : ℝ) < (Real.sqrt (n : ℝ) + 1) * (2⁻¹ : ℝ) ^ (cov q i).1 by positivity]
    exact hdiam_cube.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hside_lt (by positivity)))
  have hbound := Measure.hausdorffMeasure_le_liminf_tsum s E r_seq hr_tendsto
    (fun q i => dyadicSet (cov q i))
    (Eventually.of_forall hdiam_le)
    (Eventually.of_forall hcov_sub)
  refine le_antisymm (hbound.trans ?_) bot_le
  have hsum_le : ∀ q : ℕ, ∑' i : ℕ, Metric.ediam (dyadicSet (cov q i)) ^ s ≤
      ENNReal.ofReal ((Real.sqrt (n : ℝ) + 1) ^ s) * ENNReal.ofReal (1 / ((q : ℝ) + 1)) := by
    intro q
    have hpt : ∀ i : ℕ, Metric.ediam (dyadicSet (cov q i)) ^ s ≤
        ENNReal.ofReal ((Real.sqrt (n : ℝ) + 1) ^ s) * dyadicWeight s (cov q i).1 := fun i => by
      have hdiam_cube : Metric.ediam (dyadicSet (cov q i)) ≤
          ENNReal.ofReal ((Real.sqrt (n : ℝ) + 1) * (2⁻¹ : ℝ) ^ (cov q i).1) := by
        refine Metric.ediam_le_of_forall_dist_le fun x hx y hy => ?_
        rw [dist_eq_norm]
        have hsq : ‖x - y‖ ^ 2 ≤ ((Real.sqrt (n : ℝ) + 1) * (2⁻¹ : ℝ) ^ (cov q i).1) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          calc ∑ r : Fin n, ‖(x - y) r‖ ^ 2
              ≤ ∑ _r : Fin n, ((2⁻¹ : ℝ) ^ (cov q i).1) ^ 2 := by
                refine Finset.sum_le_sum fun r _ => ?_
                rw [PiLp.sub_apply, Real.norm_eq_abs]
                have hxr := hx r; have hyr := hy r
                have habs : |x r - y r| ≤ (2⁻¹ : ℝ) ^ (cov q i).1 := by
                  rw [abs_le]; constructor <;> linarith
                exact pow_le_pow_left₀ (abs_nonneg _) habs 2
            _ = (n : ℝ) * ((2⁻¹ : ℝ) ^ (cov q i).1) ^ 2 := by simp
            _ ≤ ((Real.sqrt (n : ℝ) + 1) * (2⁻¹ : ℝ) ^ (cov q i).1) ^ 2 := by
                rw [mul_pow]; gcongr
                have hsq_n : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
                nlinarith [Real.sqrt_nonneg (n : ℝ)]
        nlinarith [norm_nonneg (x - y), show (0 : ℝ) < (Real.sqrt (n : ℝ) + 1) * (2⁻¹ : ℝ) ^ (cov q i).1 by positivity]
      calc Metric.ediam (dyadicSet (cov q i)) ^ s
          ≤ ENNReal.ofReal ((Real.sqrt (n : ℝ) + 1) * (2⁻¹ : ℝ) ^ (cov q i).1) ^ s :=
            ENNReal.rpow_le_rpow hdiam_cube (le_of_lt hs)
        _ = ENNReal.ofReal (((Real.sqrt (n : ℝ) + 1) * (2⁻¹ : ℝ) ^ (cov q i).1) ^ s) :=
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (le_of_lt hs)
        _ = ENNReal.ofReal ((Real.sqrt (n : ℝ) + 1) ^ s) * dyadicWeight s (cov q i).1 := by
            rw [Real.mul_rpow (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity)]; rfl
    calc ∑' i : ℕ, Metric.ediam (dyadicSet (cov q i)) ^ s
        ≤ ∑' i : ℕ, ENNReal.ofReal ((Real.sqrt (n : ℝ) + 1) ^ s) * dyadicWeight s (cov q i).1 :=
          tsum_le_tsum hpt
      _ = ENNReal.ofReal ((Real.sqrt (n : ℝ) + 1) ^ s) * ∑' i : ℕ, dyadicWeight s (cov q i).1 :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal ((Real.sqrt (n : ℝ) + 1) ^ s) * ENNReal.ofReal (1 / ((q : ℝ) + 1)) := by
          gcongr; exact le_of_lt (hcov_sum q)
  have htend0 : Tendsto (fun q : ℕ =>
      ENNReal.ofReal ((Real.sqrt (n : ℝ) + 1) ^ s) * ENNReal.ofReal (1 / ((q : ℝ) + 1)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun q : ℕ => ENNReal.ofReal (1 / ((q : ℝ) + 1))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [mul_zero] using ENNReal.Tendsto.const_mul h1 (Or.inr ENNReal.ofReal_ne_top)
  refine (liminf_le_liminf (Eventually.of_forall hsum_le) (by isBoundedDefault) (by isBoundedDefault)).trans ?_
  rw [htend0.liminf_eq]

/-- **Borel Frostman's Lemma in `ℝⁿ`** (Frostman 1935; Davies 1952 / Howroyd 1995;
Mattila, Theorem 8.17), proved unconditionally from Lean's three standard axioms. -/
theorem borelFrostman : BorelFrostmanHypothesis := by
  intro n E hE_meas s hs hdim
  -- Handle s = 0 directly via a Dirac probability measure at any point of E
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · have hE_ne : E.Nonempty := by
      by_contra hnot
      rw [Set.not_nonempty_iff_eq_empty.mp hnot, dimH_empty] at hdim
      simp at hdim
    obtain ⟨x₀, hx₀⟩ := hE_ne
    refine ⟨Measure.dirac x₀, inferInstance, 1, ?_, fun x r _ => ?_⟩
    · rw [Measure.dirac_apply' x₀ hE_meas, Set.indicator_of_mem hx₀, Pi.one_apply]
    · simp only [Real.rpow_zero, ENNReal.ofReal_one, ENNReal.coe_one, mul_one]
      exact (measure_mono (Set.subset_univ _)).trans (by simp)
  -- For s > 0: since dimH E > s, hausdorffMeasure s E > 0
  have hHs_pos : 0 < Measure.hausdorffMeasure s E := by
    by_contra h0
    have hzero : Measure.hausdorffMeasure s E = 0 := le_antisymm (not_lt.mp h0) bot_le
    have hle : dimH E ≤ ENNReal.ofReal s := by
      rw [ENNReal.ofReal_eq_coe_nnreal (le_of_lt hs_pos), dimH_eq_iInf]
      refine iInf₂_le (⟨s, le_of_lt hs_pos⟩ : ℝ≥0) ?_
      change Measure.hausdorffMeasure s E = 0
      exact hzero
    exact not_lt_of_ge hle hdim
  -- Cover ℝⁿ by integer translates of [0, 1)^n and find one where E has positive dyadic content
  let shift : (Fin n → ℤ) → Euc n := fun z => WithLp.toLp 2 (fun i => (z i : ℝ))
  let piece : (Fin n → ℤ) → Set (Euc n) := fun z =>
    ((fun x : Euc n => x - shift z) '' E) ∩ halfOpenUnitCube n
  have hex_z : ∃ z : Fin n → ℤ, 0 < dyadicContent n s (piece z) := by
    by_contra hall
    push Not at hall
    have hpiece0 : ∀ z : Fin n → ℤ, Measure.hausdorffMeasure s (piece z) = 0 := fun z =>
      hausdorffMeasure_eq_zero_of_dyadicContent_eq_zero hs_pos (le_antisymm (hall z) bot_le)
    have hE_cov : E ⊆ ⋃ z : Fin n → ℤ, (fun x : Euc n => x + shift z) '' piece z := by
      intro x hxE
      let z : Fin n → ℤ := fun i => Int.floor (x i)
      refine Set.mem_iUnion.mpr ⟨z, x - shift z, ⟨⟨x, hxE, rfl⟩, fun i => ?_⟩, sub_add_cancel x (shift z)⟩
      change 0 ≤ x i - (Int.floor (x i) : ℝ) ∧ x i - (Int.floor (x i) : ℝ) < 1
      constructor
      · linarith [Int.floor_le (x i)]
      · linarith [Int.lt_floor_add_one (x i)]
    have hE0 : Measure.hausdorffMeasure s E = 0 := by
      refine measure_mono_null hE_cov (measure_iUnion_null fun z => ?_)
      have hiso : Isometry (fun x : Euc n => x + shift z) := isometry_add_right (shift z)
      rw [hiso.hausdorffMeasure_image (Or.inl (le_of_lt hs_pos)), hpiece0 z]
    exact (ne_of_gt hHs_pos) hE0
  obtain ⟨z, hz_pos⟩ := hex_z
  have hpiece_meas : MeasurableSet (piece z) := by
    have hshift_meas : MeasurableSet ((fun x : Euc n => x - shift z) '' E) := by
      have he : Homeomorph.subRight (shift z) '' E = (fun x : Euc n => x - shift z) '' E := rfl
      rw [← he]
      exact (Homeomorph.subRight (shift z)).measurableEmbedding.measurableSet_image.mpr hE_meas
    have hcube_meas : MeasurableSet (halfOpenUnitCube n) := by
      have heq : halfOpenUnitCube n = ⋂ i : Fin n,
          ((EuclideanSpace.proj i) ⁻¹' Set.Ico (0 : ℝ) 1) := by
        ext x; simp [halfOpenUnitCube, Set.mem_Ico]
      rw [heq]
      exact MeasurableSet.iInter fun i =>
        measurableSet_Ico.preimage (EuclideanSpace.proj i).continuous.measurable
    exact hshift_meas.inter hcube_meas
  obtain ⟨K, hK_comp, hK_sub_piece, hK_pos⟩ :=
    exists_isCompact_subset_dyadicContent_pos hs_pos hpiece_meas Set.inter_subset_right hz_pos
  obtain ⟨μ₀, hμ₀_prob, C, hμ₀K, hμ₀_ball⟩ :=
    compact_frostman_unitCube hs_pos hK_comp (hK_sub_piece.trans Set.inter_subset_right) hK_pos
  -- Translate μ₀ back by + shift z
  let T : Euc n → Euc n := fun x => x + shift z
  have hT_iso : Isometry T := isometry_add_right (shift z)
  let μ : Measure (Euc n) := μ₀.map T
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply hT_iso.continuous.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  refine ⟨μ, hμ_prob, C, ?_, fun x r hr => ?_⟩
  · apply le_antisymm ((measure_mono (Set.subset_univ _)).trans (by simp))
    rw [Measure.map_apply hT_iso.continuous.measurable hE_meas]
    have hK_pre : K ⊆ T ⁻¹' E := by
      intro y hyK
      obtain ⟨u, huE, rfl⟩ := (hK_sub_piece hyK).1
      simpa [T, sub_add_cancel] using huE
    rw [← hμ₀K]
    exact measure_mono hK_pre
  · rw [Measure.map_apply hT_iso.continuous.measurable Metric.isClosed_closedBall.measurableSet]
    have hpre : T ⁻¹' Metric.closedBall x r = Metric.closedBall (x - shift z) r := by
      ext y; simp [T, Metric.mem_closedBall, dist_eq_norm, sub_eq_add_neg, add_comm]
    rw [hpre]
    exact hμ₀_ball (x - shift z) r hr

end NullAffineSections
end
