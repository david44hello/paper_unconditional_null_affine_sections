-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import NullAffineSections.Defs
public import NullAffineSections.MeasureGMT
public import NullAffineSections.ProductAndSlicing
public import NullAffineSections.Grassmannian
public import NullAffineSections.AnalyticMeasurability

@[expose] public section

namespace NullAffineSections

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal Matrix

/-! ### 1. Inversion invariance of `orthoHaar` and the slicing projection `projSlice` -/

/-- Inversion on the compact group `O(n)` preserves `orthoHaar n`. -/
lemma measurePreserving_inv_orthoHaar (n : ℕ) :
    MeasurePreserving (Inv.inv : OrthoGroup n → OrthoGroup n) (orthoHaar n) (orthoHaar n) := by
  let e : OrthoGroup n ≃ₜ OrthoGroup n := Homeomorph.inv (OrthoGroup n)
  have hmeas : Measurable (Inv.inv : OrthoGroup n → OrthoGroup n) := e.continuous.measurable
  refine ⟨hmeas, ?_⟩
  have hmap_prob : IsProbabilityMeasure ((orthoHaar n).map e) :=
    ⟨by rw [Measure.map_apply e.continuous.measurable MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hmap_left : Measure.IsMulLeftInvariant ((orthoHaar n).map e) := by
    constructor
    intro g
    have hmeas_l : Measurable (fun x : OrthoGroup n => g * x) :=
      (continuous_const.mul continuous_id).measurable
    have hmeas_r : Measurable (fun x : OrthoGroup n => x * g⁻¹) :=
      (continuous_id.mul continuous_const).measurable
    have hcomm : (fun x : OrthoGroup n => g * x) ∘ e = e ∘ (fun x => x * g⁻¹) := by
      funext x
      change g * x⁻¹ = (x * g⁻¹)⁻¹
      simp [mul_inv_rev]
    rw [Measure.map_map hmeas_l e.continuous.measurable,
      hcomm, ← Measure.map_map e.continuous.measurable hmeas_r,
      map_mul_right_eq_self (orthoHaar n) g⁻¹]
  have hmap_open : Measure.IsOpenPosMeasure ((orthoHaar n).map e) := by
    constructor
    intro U hU hUne
    rw [Measure.map_apply e.continuous.measurable hU.measurableSet]
    exact (hU.preimage e.continuous).measure_ne_zero (orthoHaar n)
      (by
        obtain ⟨u, hu⟩ := hUne
        exact ⟨e.symm u, by simpa using hu⟩)
  have hHaar : Measure.IsHaarMeasure (orthoHaar n) := by
    dsimp [orthoHaar]; infer_instance
  have hmap_haar : Measure.IsHaarMeasure ((orthoHaar n).map e) :=
    { toIsMulLeftInvariant := hmap_left
      toIsOpenPosMeasure := hmap_open }
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure ((orthoHaar n).map e) (orthoHaar n)

/-- Spherical projection bound for the inverse orthogonal action `h⁻¹`. -/
lemma orthoHaar_spherical_proj_bound_inv (a ℓ : ℕ) (hℓ : 0 < ℓ) :
    ∃ C : ℝ≥0, ∀ (u : Euc (a + ℓ)), u ≠ 0 → ∀ t : ℝ, 0 < t →
      orthoHaar (a + ℓ) {h : OrthoGroup (a + ℓ) | ‖projRight a ℓ (orthoLinearEquiv h⁻¹ u)‖ ≤ t} ≤
        (C : ℝ≥0∞) * ENNReal.ofReal ((t / ‖u‖) ^ ℓ) := by
  obtain ⟨C, hC⟩ := orthoHaar_spherical_proj_bound a ℓ hℓ
  refine ⟨C, fun u hu t ht => ?_⟩
  let S : Set (OrthoGroup (a + ℓ)) := {h | ‖projRight a ℓ (orthoLinearEquiv h u)‖ ≤ t}
  have hS_meas : MeasurableSet S := by
    have hcont : Continuous (fun h : OrthoGroup (a + ℓ) =>
        ‖projRight a ℓ (orthoLinearEquiv h u)‖) :=
      continuous_norm.comp ((lipschitzWith_projRight a ℓ).continuous.comp
        ((continuous_orthoAction (a + ℓ)).comp (continuous_id.prodMk continuous_const)))
    exact (isClosed_Iic.preimage hcont).measurableSet
  have hpre : {h : OrthoGroup (a + ℓ) | ‖projRight a ℓ (orthoLinearEquiv h⁻¹ u)‖ ≤ t} =
      (Inv.inv : OrthoGroup (a + ℓ) → OrthoGroup (a + ℓ)) ⁻¹' S := rfl
  rw [hpre, (measurePreserving_inv_orthoHaar (a + ℓ)).measure_preimage hS_meas.nullMeasurableSet]
  exact hC u hu t ht

/-- Orthogonal projection onto the last `ℓ` coordinates after rotating the last `m₀ + ℓ`
coordinates by `h⁻¹ ∈ O(m₀ + ℓ)`. -/
noncomputable def projSlice (k m₀ ℓ : ℕ) (h : OrthoGroup (m₀ + ℓ))
    (x : Euc (k + (m₀ + ℓ))) : Euc ℓ :=
  projRight m₀ ℓ (orthoLinearEquiv h⁻¹ (projRight k (m₀ + ℓ) x))

lemma projSlice_def (k m₀ ℓ : ℕ) (h : OrthoGroup (m₀ + ℓ)) (x : Euc (k + (m₀ + ℓ))) :
    projSlice k m₀ ℓ h x = projRight m₀ ℓ (orthoLinearEquiv h⁻¹ (projRight k (m₀ + ℓ) x)) := rfl

lemma projSlice_sub (k m₀ ℓ : ℕ) (h : OrthoGroup (m₀ + ℓ)) (x y : Euc (k + (m₀ + ℓ))) :
    projSlice k m₀ ℓ h x - projSlice k m₀ ℓ h y = projSlice k m₀ ℓ h (x - y) := by
  simp [projSlice, map_sub]

lemma continuous_orthoActionInv (n : ℕ) :
    Continuous (fun p : OrthoGroup n × Euc n => orthoLinearEquiv p.1⁻¹ p.2) :=
  (continuous_orthoAction n).comp (continuous_inv.prodMap continuous_id)

lemma continuous_projSlice_uncurry (k m₀ ℓ : ℕ) :
    Continuous (fun p : OrthoGroup (m₀ + ℓ) × Euc (k + (m₀ + ℓ)) =>
      projSlice k m₀ ℓ p.1 p.2) := by
  change Continuous ((fun y : Euc (m₀ + ℓ) => projRight m₀ ℓ y) ∘
    ((fun q : OrthoGroup (m₀ + ℓ) × Euc (m₀ + ℓ) => orthoLinearEquiv q.1⁻¹ q.2) ∘
      (fun p : OrthoGroup (m₀ + ℓ) × Euc (k + (m₀ + ℓ)) => (p.1, projRight k (m₀ + ℓ) p.2))))
  exact (lipschitzWith_projRight m₀ ℓ).continuous.comp
    ((continuous_orthoActionInv (m₀ + ℓ)).comp
      (continuous_fst.prodMk ((lipschitzWith_projRight k (m₀ + ℓ)).continuous.comp continuous_snd)))

attribute [irreducible] projSlice

lemma continuous_projSlice (k m₀ ℓ : ℕ) (h : OrthoGroup (m₀ + ℓ)) :
    Continuous (projSlice k m₀ ℓ h) :=
  (continuous_projSlice_uncurry k m₀ ℓ).comp (continuous_const.prodMk continuous_id)

/-! ### 2. Step 1: Kernel integral bound `(A2:aj:kernel)` -/

/-- Covering a closed ball of radius `r` in `ℝ^k` by closed balls of radius `t` (`0 < t ≤ r`). -/
lemma exists_closedBall_cover (k : ℕ) (x₀ : Euc k) {r t : ℝ} (ht : 0 < t) (htr : t ≤ r) :
    ∃ S : Finset (Euc k),
      Metric.closedBall x₀ r ⊆ ⋃ c ∈ S, Metric.closedBall c t ∧
      (S.card : ℝ) ≤ (Real.sqrt (k : ℝ) + 2) ^ k * (r / t) ^ k := by
  have hr : 0 < r := lt_of_lt_of_le ht htr
  set N : ℕ := Nat.ceil (r * Real.sqrt (k : ℝ) / t) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hN_ge : r * Real.sqrt (k : ℝ) / t ≤ (N : ℝ) := by
    have h1 : r * Real.sqrt (k : ℝ) / t ≤ (Nat.ceil (r * Real.sqrt (k : ℝ) / t) : ℝ) :=
      Nat.le_ceil _
    have h2 : (Nat.ceil (r * Real.sqrt (k : ℝ) / t) : ℝ) ≤ (N : ℝ) := by
      dsimp [N]; push_cast; linarith
    exact h1.trans h2
  have hN_le : (N : ℝ) ≤ (Real.sqrt (k : ℝ) + 2) * (r / t) := by
    have hceil : (Nat.ceil (r * Real.sqrt (k : ℝ) / t) : ℝ) < r * Real.sqrt (k : ℝ) / t + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h1rt : (1 : ℝ) ≤ r / t := (one_le_div ht).mpr htr
    have hN_eq : (N : ℝ) = (Nat.ceil (r * Real.sqrt (k : ℝ) / t) : ℝ) + 1 := by
      dsimp [N]; push_cast; rfl
    have hmul : r * Real.sqrt (k : ℝ) / t = Real.sqrt (k : ℝ) * (r / t) := by ring
    nlinarith
  let center : (Fin k → Fin N) → Euc k := fun m =>
    WithLp.toLp 2 (fun i : Fin k => x₀ i - r + ((m i : ℝ) + 1 / 2) * (2 * r / (N : ℝ)))
  let S : Finset (Euc k) := Finset.univ.image center
  refine ⟨S, ?_, ?_⟩
  · intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have hcoord : ∀ i : Fin k, |y i - x₀ i| ≤ r := fun i => by
      have h1 : ‖y i - x₀ i‖ ≤ ‖y - x₀‖ := by
        simpa using (PiLp.norm_apply_le (y - x₀) i)
      rw [Real.norm_eq_abs] at h1
      exact h1.trans hy
    let idx : Fin k → Fin N := fun i =>
      ⟨min (N - 1) (Nat.floor ((y i - (x₀ i - r)) / (2 * r) * (N : ℝ))),
        lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hN_pos Nat.one_pos)⟩
    refine Set.mem_iUnion₂.mpr ⟨center idx, Finset.mem_image_of_mem center (Finset.mem_univ idx), ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hcoord_diff : ∀ i : Fin k, |y i - (center idx) i| ≤ r / (N : ℝ) := by
      intro i
      have hci : (center idx) i = x₀ i - r + ((idx i : ℝ) + 1 / 2) * (2 * r / (N : ℝ)) := rfl
      rw [hci]
      set u : ℝ := (y i - (x₀ i - r)) / (2 * r) * (N : ℝ)
      have hlo : -r ≤ y i - x₀ i := (abs_le.mp (hcoord i)).1
      have hhi : y i - x₀ i ≤ r := (abs_le.mp (hcoord i)).2
      have hu_nonneg : 0 ≤ u := by
        dsimp [u]; exact mul_nonneg (div_nonneg (by linarith) (by positivity)) (le_of_lt hN_real_pos)
      have hu_le : u ≤ (N : ℝ) := by
        dsimp [u]
        have hfrac : (y i - (x₀ i - r)) / (2 * r) ≤ 1 :=
          (div_le_one (by positivity)).mpr (by linarith)
        nlinarith
      set m : ℕ := min (N - 1) (Nat.floor u)
      have hm_idx : (idx i : ℝ) = (m : ℝ) := rfl
      rw [hm_idx]
      have hdiff_u : |u - ((m : ℝ) + 1 / 2)| ≤ 1 / 2 := by
        by_cases hfl : Nat.floor u ≤ N - 1
        · have hm_eq : m = Nat.floor u := min_eq_right hfl
          rw [hm_eq]
          have h1 : (Nat.floor u : ℝ) ≤ u := Nat.floor_le hu_nonneg
          have h2 : u < (Nat.floor u : ℝ) + 1 := Nat.lt_floor_add_one u
          rw [abs_le]; constructor <;> linarith
        · push Not at hfl
          have hm_eq : m = N - 1 := min_eq_left (le_of_lt hfl)
          rw [hm_eq]
          have hN_ge1 : (1 : ℕ) ≤ N := hN_pos
          have hfl_ge : N ≤ Nat.floor u := by omega
          have hu_ge : (N : ℝ) ≤ u := by
            exact (show (N : ℝ) ≤ (Nat.floor u : ℝ) by exact_mod_cast hfl_ge).trans
              (Nat.floor_le hu_nonneg)
          have hu_eq : u = (N : ℝ) := le_antisymm hu_le hu_ge
          have hsub_cast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
            rw [Nat.cast_sub hN_ge1]; norm_num
          rw [hu_eq, hsub_cast, abs_le]; constructor <;> linarith
      have hy_eq : y i - (x₀ i - r + ((m : ℝ) + 1 / 2) * (2 * r / (N : ℝ))) =
          (u - ((m : ℝ) + 1 / 2)) * (2 * r / (N : ℝ)) := by
        dsimp [u]
        have h2r : (2 * r : ℝ) ≠ 0 := by positivity
        have hNr : (N : ℝ) ≠ 0 := ne_of_gt hN_real_pos
        field_simp [h2r, hNr]
        ring
      rw [hy_eq, abs_mul, abs_of_pos (show (0 : ℝ) < 2 * r / (N : ℝ) by positivity)]
      calc |u - ((m : ℝ) + 1 / 2)| * (2 * r / (N : ℝ))
          ≤ (1 / 2) * (2 * r / (N : ℝ)) := by gcongr
        _ = r / (N : ℝ) := by ring
    have hnorm_sq : ‖y - center idx‖ ^ 2 ≤ t ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin k, ‖(y - center idx) i‖ ^ 2
          ≤ ∑ _i : Fin k, (r / (N : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h1 : ‖(y - center idx) i‖ = |y i - (center idx) i| := by
              simp [Real.norm_eq_abs]
            rw [h1]
            exact pow_le_pow_left₀ (abs_nonneg _) (hcoord_diff i) 2
        _ = (k : ℝ) * (r / (N : ℝ)) ^ 2 := by simp
        _ ≤ t ^ 2 := by
            by_cases hk0 : k = 0
            · subst hk0; simp; positivity
            · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
              have hrt : r * Real.sqrt (k : ℝ) ≤ (N : ℝ) * t := (div_le_iff₀ ht).mp hN_ge
              have hdiv : r / (N : ℝ) ≤ t / Real.sqrt (k : ℝ) := by
                rw [div_le_div_iff₀ hN_real_pos (Real.sqrt_pos.mpr hk_pos)]
                linarith
              have hsq : (r / (N : ℝ)) ^ 2 ≤ (t / Real.sqrt (k : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (by positivity) hdiv 2
              calc (k : ℝ) * (r / (N : ℝ)) ^ 2
                  ≤ (k : ℝ) * (t / Real.sqrt (k : ℝ)) ^ 2 := by gcongr
                _ = (k : ℝ) * (t ^ 2 / (Real.sqrt (k : ℝ)) ^ 2) := by rw [div_pow]
                _ = (k : ℝ) * (t ^ 2 / (k : ℝ)) := by rw [Real.sq_sqrt (le_of_lt hk_pos)]
                _ = t ^ 2 := by field_simp [ne_of_gt hk_pos]
    nlinarith [norm_nonneg (y - center idx)]
  · calc (S.card : ℝ) ≤ ((Finset.univ : Finset (Fin k → Fin N)).card : ℝ) := by
          exact_mod_cast Finset.card_image_le
      _ = (N : ℝ) ^ k := by simp
      _ ≤ ((Real.sqrt (k : ℝ) + 2) * (r / t)) ^ k :=
          pow_le_pow_left₀ (by positivity) hN_le k
      _ = (Real.sqrt (k : ℝ) + 2) ^ k * (r / t) ^ k := mul_pow _ _ _

/-- Cylinder bound for a Frostman measure: the measure of `{y | dist x y ≤ r ∧ ‖π_⊥(x - y)‖ ≤ t}`
is at most `C₁ * r^k * t^{s - k}`. -/
lemma frostman_cylinder_bound {k m : ℕ} {μ : Measure (Euc (k + m))} {s : ℝ} {C : ℝ≥0}
    (hs : (k : ℝ) ≤ s)
    (hball : ∀ (x : Euc (k + m)) (r : ℝ), 0 < r →
      μ (Metric.closedBall x r) ≤ (C : ℝ≥0∞) * ENNReal.ofReal (r ^ s)) :
    ∃ C₁ : ℝ≥0, ∀ (x : Euc (k + m)) {r t : ℝ}, 0 < t → t ≤ r →
      μ {y : Euc (k + m) | dist x y ≤ r ∧ ‖projRight k m (x - y)‖ ≤ t} ≤
        (C₁ : ℝ≥0∞) * ENNReal.ofReal (r ^ k * t ^ (s - (k : ℝ))) := by
  have hs0 : 0 ≤ s := le_trans (Nat.cast_nonneg k) hs
  let C₁_real : ℝ := (Real.sqrt (k : ℝ) + 2) ^ k * (C : ℝ) * (2 : ℝ) ^ s
  have hC₁_nn : 0 ≤ C₁_real := by positivity
  let C₁ : ℝ≥0 := ⟨C₁_real, hC₁_nn⟩
  refine ⟨C₁, fun x r t ht htr => ?_⟩
  have hr : 0 < r := lt_of_lt_of_le ht htr
  obtain ⟨S, hScov, hScard⟩ := exists_closedBall_cover k (projLeft k m x) ht htr
  have hsub : {y : Euc (k + m) | dist x y ≤ r ∧ ‖projRight k m (x - y)‖ ≤ t} ⊆
      ⋃ c ∈ S, Metric.closedBall (joinVec k m c (projRight k m x)) (2 * t) := by
    intro y ⟨hdist, hright⟩
    have hleft_mem : projLeft k m y ∈ Metric.closedBall (projLeft k m x) r := by
      rw [Metric.mem_closedBall]
      calc dist (projLeft k m y) (projLeft k m x)
          = dist (projLeft k m x) (projLeft k m y) := dist_comm _ _
        _ ≤ 1 * dist x y := by
            simpa using (lipschitzWith_projLeft k m).dist_le_mul x y
        _ ≤ r := by linarith
    obtain ⟨c, hcS, hcdist⟩ := Set.mem_iUnion₂.mp (hScov hleft_mem)
    refine Set.mem_iUnion₂.mpr ⟨c, hcS, ?_⟩
    rw [Metric.mem_closedBall] at hcdist ⊢
    have hsq : dist y (joinVec k m c (projRight k m x)) ^ 2 ≤ (2 * t) ^ 2 := by
      rw [dist_sq_eq_proj, projLeft_joinVec, projRight_joinVec]
      have h1 : dist (projLeft k m y) c ^ 2 ≤ t ^ 2 :=
        pow_le_pow_left₀ dist_nonneg hcdist 2
      have h2 : dist (projRight k m y) (projRight k m x) ^ 2 ≤ t ^ 2 := by
        rw [dist_comm, dist_eq_norm, ← map_sub]
        exact pow_le_pow_left₀ (norm_nonneg _) hright 2
      nlinarith
    nlinarith [dist_nonneg (x := y) (y := joinVec k m c (projRight k m x))]
  calc μ {y : Euc (k + m) | dist x y ≤ r ∧ ‖projRight k m (x - y)‖ ≤ t}
      ≤ μ (⋃ c ∈ S, Metric.closedBall (joinVec k m c (projRight k m x)) (2 * t)) :=
        measure_mono hsub
    _ ≤ ∑ c ∈ S, μ (Metric.closedBall (joinVec k m c (projRight k m x)) (2 * t)) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _c ∈ S, (C : ℝ≥0∞) * ENNReal.ofReal ((2 * t) ^ s) :=
        Finset.sum_le_sum fun c _ => hball _ (2 * t) (by positivity)
    _ = (S.card : ℝ≥0∞) * ((C : ℝ≥0∞) * ENNReal.ofReal ((2 * t) ^ s)) := by simp
    _ ≤ ENNReal.ofReal ((Real.sqrt (k : ℝ) + 2) ^ k * (r / t) ^ k) *
          (ENNReal.ofReal (C : ℝ) * ENNReal.ofReal ((2 * t) ^ s)) := by
        gcongr
        · rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hScard
        · rw [ENNReal.ofReal_coe_nnreal]
    _ = ENNReal.ofReal (C₁_real * (r ^ k * t ^ (s - (k : ℝ)))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [Real.mul_rpow (by norm_num) (le_of_lt ht), div_pow]
        have ht_rpow : t ^ (s - (k : ℝ)) = t ^ s / t ^ k := by
          rw [Real.rpow_sub ht, Real.rpow_natCast]
        rw [ht_rpow]
        have htk : t ^ k ≠ 0 := pow_ne_zero k (ne_of_gt ht)
        dsimp [C₁_real]
        field_simp [htk]
    _ = (C₁ : ℝ≥0∞) * ENNReal.ofReal (r ^ k * t ^ (s - (k : ℝ))) := by
        rw [ENNReal.ofReal_mul hC₁_nn]
        change ENNReal.ofReal (C₁ : ℝ) * _ = _
        rw [ENNReal.ofReal_coe_nnreal]

/-- Vertical fiber nullness: if `s > k`, every `projRight`-fiber has `μ`-measure zero. -/
lemma frostman_projRight_fiber_zero {k m : ℕ} {μ : Measure (Euc (k + m))} {s : ℝ} {C : ℝ≥0}
    (hs : (k : ℝ) < s)
    (hball : ∀ (x : Euc (k + m)) (r : ℝ), 0 < r →
      μ (Metric.closedBall x r) ≤ (C : ℝ≥0∞) * ENNReal.ofReal (r ^ s))
    (x : Euc (k + m)) :
    μ {y : Euc (k + m) | projRight k m (x - y) = 0} = 0 := by
  obtain ⟨C₁, hC₁⟩ := frostman_cylinder_bound (le_of_lt hs) hball
  have hcover : {y : Euc (k + m) | projRight k m (x - y) = 0} ⊆
      ⋃ n : ℕ, {y : Euc (k + m) | dist x y ≤ (n : ℝ) + 1 ∧ projRight k m (x - y) = 0} := by
    intro y hy
    obtain ⟨n, hn⟩ := exists_nat_gt (dist x y)
    exact Set.mem_iUnion.mpr ⟨n, by linarith, hy⟩
  refine measure_mono_null hcover (measure_iUnion_null fun n => ?_)
  set r : ℝ := (n : ℝ) + 1
  have hr : 0 < r := by positivity
  have hle_j : ∀ j : ℕ,
      μ {y : Euc (k + m) | dist x y ≤ r ∧ projRight k m (x - y) = 0} ≤
        (C₁ : ℝ≥0∞) * ENNReal.ofReal (r ^ k * (r * (2⁻¹ : ℝ) ^ j) ^ (s - (k : ℝ))) := by
    intro j
    have ht : 0 < r * (2⁻¹ : ℝ) ^ j := by positivity
    have htr : r * (2⁻¹ : ℝ) ^ j ≤ r := by
      have h1 : (2⁻¹ : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    refine (measure_mono ?_).trans (hC₁ x ht htr)
    intro y ⟨hd, hp⟩
    exact ⟨hd, by rw [hp, norm_zero]; exact le_of_lt ht⟩
  have htend : Tendsto (fun j : ℕ =>
      (C₁ : ℝ≥0∞) * ENNReal.ofReal (r ^ k * (r * (2⁻¹ : ℝ) ^ j) ^ (s - (k : ℝ))))
      atTop (𝓝 ((C₁ : ℝ≥0∞) * ENNReal.ofReal 0)) := by
    refine ENNReal.Tendsto.const_mul ?_ (Or.inr ENNReal.coe_ne_top)
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    have hbase : Tendsto (fun j : ℕ => r * (2⁻¹ : ℝ) ^ j) atTop (𝓝 (r * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul r
    rw [mul_zero] at hbase
    have hrpow : Tendsto (fun j : ℕ => (r * (2⁻¹ : ℝ) ^ j) ^ (s - (k : ℝ))) atTop (𝓝 0) := by
      have hcont := (Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ s - (k : ℝ))).continuousAt (x := 0)
      have hcomp := hcont.tendsto.comp hbase
      simpa [Function.comp_def, Real.zero_rpow (by linarith : s - (k : ℝ) ≠ 0)] using hcomp
    simpa [mul_zero] using hrpow.const_mul (r ^ k)
  rw [ENNReal.ofReal_zero, mul_zero] at htend
  exact le_antisymm (ge_of_tendsto htend (Eventually.of_forall hle_j)) bot_le

/-- Kernel bound `(A2:aj:kernel)`: for `s > k + ℓ` and a Frostman measure `μ`,
`∫⁻ y in closedBall x r, ‖projRight (x - y)‖^{-ℓ} ∂μ ≤ C_ker * r^{s - ℓ}` uniformly in `x, r > 0`. -/
lemma frostman_kernel_bound {k m ℓ : ℕ} {μ : Measure (Euc (k + m))} {s : ℝ} {C : ℝ≥0}
    (hs : (k : ℝ) + (ℓ : ℝ) < s)
    (hball : ∀ (x : Euc (k + m)) (r : ℝ), 0 < r →
      μ (Metric.closedBall x r) ≤ (C : ℝ≥0∞) * ENNReal.ofReal (r ^ s)) :
    ∃ C_ker : ℝ≥0, ∀ (x : Euc (k + m)) (r : ℝ), 0 < r →
      ∫⁻ y in Metric.closedBall x r,
        ENNReal.ofReal (‖projRight k m (x - y)‖ ^ (-(ℓ : ℝ))) ∂μ ≤
        (C_ker : ℝ≥0∞) * ENNReal.ofReal (r ^ (s - (ℓ : ℝ))) := by
  have hsk : (k : ℝ) < s := by linarith [Nat.cast_nonneg (α := ℝ) ℓ]
  obtain ⟨C₁, hC₁⟩ := frostman_cylinder_bound (le_of_lt hsk) hball
  set q : ℝ := (2 : ℝ) ^ (-(s - (k : ℝ) - (ℓ : ℝ)))
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let C_ker_real : ℝ := (C₁ : ℝ) * (2 : ℝ) ^ ℓ * (1 - q)⁻¹
  have hC_ker_nn : 0 ≤ C_ker_real := by
    have : 0 < 1 - q := by linarith
    positivity
  let C_ker : ℝ≥0 := ⟨C_ker_real, hC_ker_nn⟩
  refine ⟨C_ker, fun x r hr => ?_⟩
  let A : ℕ → Set (Euc (k + m)) := fun j =>
    {y | dist x y ≤ r ∧ r * (2⁻¹ : ℝ) ^ (j + 1) < ‖projRight k m (x - y)‖ ∧
      ‖projRight k m (x - y)‖ ≤ r * (2⁻¹ : ℝ) ^ j}
  have hA_meas : ∀ j : ℕ, MeasurableSet (A j) := fun j => by
    have h1 : MeasurableSet {y : Euc (k + m) | dist x y ≤ r} :=
      (isClosed_Iic.preimage (continuous_const.dist continuous_id)).measurableSet
    have hcont : Continuous (fun y : Euc (k + m) => ‖projRight k m (x - y)‖) :=
      continuous_norm.comp ((lipschitzWith_projRight k m).continuous.comp
        (continuous_const.sub continuous_id))
    have h2 : MeasurableSet {y : Euc (k + m) | r * (2⁻¹ : ℝ) ^ (j + 1) < ‖projRight k m (x - y)‖} :=
      (isOpen_Ioi.preimage hcont).measurableSet
    have h3 : MeasurableSet {y : Euc (k + m) | ‖projRight k m (x - y)‖ ≤ r * (2⁻¹ : ℝ) ^ j} :=
      (isClosed_Iic.preimage hcont).measurableSet
    exact h1.inter (h2.inter h3)
  have hfib_zero : μ {y : Euc (k + m) | projRight k m (x - y) = 0} = 0 :=
    frostman_projRight_fiber_zero hsk hball x
  have hcov : Metric.closedBall x r ⊆
      {y : Euc (k + m) | projRight k m (x - y) = 0} ∪ ⋃ j : ℕ, A j := by
    intro y hy
    by_cases hp : projRight k m (x - y) = 0
    · exact Or.inl hp
    · right
      have hy_dist : dist x y ≤ r := by rw [dist_comm]; exact Metric.mem_closedBall.mp hy
      have hpos : 0 < ‖projRight k m (x - y)‖ := norm_pos_iff.mpr hp
      have hle_r : ‖projRight k m (x - y)‖ ≤ r := by
        calc ‖projRight k m (x - y)‖
            = dist (projRight k m x) (projRight k m y) := by rw [dist_eq_norm, ← map_sub]
          _ ≤ 1 * dist x y := by simpa using (lipschitzWith_projRight k m).dist_le_mul x y
          _ ≤ r := by linarith
      -- Find smallest n with r * (2⁻¹)^n < ‖projRight (x - y)‖
      have hex : ∃ n : ℕ, r * (2⁻¹ : ℝ) ^ n < ‖projRight k m (x - y)‖ := by
        have htend : Tendsto (fun n : ℕ => r * (2⁻¹ : ℝ) ^ n) atTop (𝓝 0) := by
          simpa [mul_zero] using
            (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)).const_mul r
        exact ((tendsto_order.mp htend).2 _ hpos).exists
      classical
      let n₀ : ℕ := Nat.find hex
      have hn₀_lt : r * (2⁻¹ : ℝ) ^ n₀ < ‖projRight k m (x - y)‖ := Nat.find_spec hex
      have hn₀_pos : 0 < n₀ := by
        by_contra h0
        have hn0 : n₀ = 0 := by omega
        rw [hn0, pow_zero, mul_one] at hn₀_lt
        linarith
      refine Set.mem_iUnion.mpr ⟨n₀ - 1, hy_dist, ?_, ?_⟩
      · have : n₀ - 1 + 1 = n₀ := by omega
        rw [this]; exact hn₀_lt
      · have hmin := Nat.find_min hex (show n₀ - 1 < n₀ by omega)
        push Not at hmin
        exact hmin
  have hshell : ∀ j : ℕ,
      ∫⁻ y in A j, ENNReal.ofReal (‖projRight k m (x - y)‖ ^ (-(ℓ : ℝ))) ∂μ ≤
        ENNReal.ofReal ((C₁ : ℝ) * (2 : ℝ) ^ ℓ * r ^ (s - (ℓ : ℝ))) * ENNReal.ofReal (q ^ j) := by
    intro j
    have ht_pos : 0 < r * (2⁻¹ : ℝ) ^ j := by positivity
    have ht_le : r * (2⁻¹ : ℝ) ^ j ≤ r := by
      have h1 : (2⁻¹ : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    have hpt : ∀ y ∈ A j, ENNReal.ofReal (‖projRight k m (x - y)‖ ^ (-(ℓ : ℝ))) ≤
        ENNReal.ofReal ((r * (2⁻¹ : ℝ) ^ (j + 1)) ^ (-(ℓ : ℝ))) := by
      intro y hy
      apply ENNReal.ofReal_le_ofReal
      rw [Real.rpow_neg (norm_nonneg _), Real.rpow_neg (by positivity),
        Real.rpow_natCast, Real.rpow_natCast]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (le_of_lt hy.2.1) ℓ)
    have hmeas_Aj : μ (A j) ≤
        (C₁ : ℝ≥0∞) * ENNReal.ofReal (r ^ k * (r * (2⁻¹ : ℝ) ^ j) ^ (s - (k : ℝ))) := by
      refine (measure_mono ?_).trans (hC₁ x ht_pos ht_le)
      intro y hy; exact ⟨hy.1, hy.2.2⟩
    calc ∫⁻ y in A j, ENNReal.ofReal (‖projRight k m (x - y)‖ ^ (-(ℓ : ℝ))) ∂μ
        ≤ ∫⁻ _y in A j, ENNReal.ofReal ((r * (2⁻¹ : ℝ) ^ (j + 1)) ^ (-(ℓ : ℝ))) ∂μ :=
          setLIntegral_mono' (hA_meas j) hpt
      _ = ENNReal.ofReal ((r * (2⁻¹ : ℝ) ^ (j + 1)) ^ (-(ℓ : ℝ))) * μ (A j) := by
          rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal ((r * (2⁻¹ : ℝ) ^ (j + 1)) ^ (-(ℓ : ℝ))) *
            (ENNReal.ofReal (C₁ : ℝ) *
              ENNReal.ofReal (r ^ k * (r * (2⁻¹ : ℝ) ^ j) ^ (s - (k : ℝ)))) := by
          rw [ENNReal.ofReal_coe_nnreal]; gcongr
      _ = ENNReal.ofReal ((C₁ : ℝ) * (2 : ℝ) ^ ℓ * r ^ (s - (ℓ : ℝ))) * ENNReal.ofReal (q ^ j) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have h1 : (r * (2⁻¹ : ℝ) ^ (j + 1)) ^ (-(ℓ : ℝ)) =
              r ^ (-(ℓ : ℝ)) * (2 : ℝ) ^ ℓ * (2 : ℝ) ^ ((j : ℝ) * (ℓ : ℝ)) := by
            rw [Real.mul_rpow (le_of_lt hr) (by positivity), inv_pow,
              Real.inv_rpow (by positivity), Real.rpow_neg (le_of_lt hr),
              Real.rpow_neg (by positivity), Real.rpow_natCast, Real.rpow_natCast,
              inv_inv, pow_succ, mul_pow,
              ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_natCast ((2 : ℝ) ^ (j : ℝ)) ℓ,
              ← Real.rpow_mul (by norm_num)]
            ring
          have h2 : (r * (2⁻¹ : ℝ) ^ j) ^ (s - (k : ℝ)) =
              r ^ (s - (k : ℝ)) * (2 : ℝ) ^ (-((j : ℝ) * (s - (k : ℝ)))) := by
            rw [Real.mul_rpow (le_of_lt hr) (by positivity), inv_pow,
              Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
              ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num)]
            ring_nf
          have h3 : r ^ (-(ℓ : ℝ)) * r ^ k * r ^ (s - (k : ℝ)) = r ^ (s - (ℓ : ℝ)) := by
            rw [← Real.rpow_natCast r k, ← Real.rpow_add hr, ← Real.rpow_add hr]
            congr 1; ring
          have h4 : (2 : ℝ) ^ ((j : ℝ) * (ℓ : ℝ)) * (2 : ℝ) ^ (-((j : ℝ) * (s - (k : ℝ)))) =
              q ^ j := by
            rw [← Real.rpow_add (by norm_num)]
            dsimp [q]
            rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(s - (k : ℝ) - (ℓ : ℝ)))) j,
              ← Real.rpow_mul (by norm_num)]
            congr 1; ring
          rw [h1, h2]
          calc r ^ (-(ℓ : ℝ)) * (2 : ℝ) ^ ℓ * (2 : ℝ) ^ ((j : ℝ) * (ℓ : ℝ)) *
                ((C₁ : ℝ) * (r ^ k * (r ^ (s - (k : ℝ)) * (2 : ℝ) ^ (-((j : ℝ) * (s - (k : ℝ)))))))
              = (C₁ : ℝ) * (2 : ℝ) ^ ℓ * (r ^ (-(ℓ : ℝ)) * r ^ k * r ^ (s - (k : ℝ))) *
                ((2 : ℝ) ^ ((j : ℝ) * (ℓ : ℝ)) * (2 : ℝ) ^ (-((j : ℝ) * (s - (k : ℝ))))) := by ring
            _ = (C₁ : ℝ) * (2 : ℝ) ^ ℓ * r ^ (s - (ℓ : ℝ)) * q ^ j := by rw [h3, h4]
  calc ∫⁻ y in Metric.closedBall x r,
        ENNReal.ofReal (‖projRight k m (x - y)‖ ^ (-(ℓ : ℝ))) ∂μ
      ≤ ∫⁻ y in ({y | projRight k m (x - y) = 0} ∪ ⋃ j : ℕ, A j),
          ENNReal.ofReal (‖projRight k m (x - y)‖ ^ (-(ℓ : ℝ))) ∂μ :=
        lintegral_mono_set hcov
    _ ≤ ∫⁻ y in {y | projRight k m (x - y) = 0},
          ENNReal.ofReal (‖projRight k m (x - y)‖ ^ (-(ℓ : ℝ))) ∂μ +
        ∫⁻ y in ⋃ j : ℕ, A j,
          ENNReal.ofReal (‖projRight k m (x - y)‖ ^ (-(ℓ : ℝ))) ∂μ :=
        lintegral_union_le _ _ _
    _ = ∫⁻ y in ⋃ j : ℕ, A j,
          ENNReal.ofReal (‖projRight k m (x - y)‖ ^ (-(ℓ : ℝ))) ∂μ := by
        rw [setLIntegral_measure_zero _ _ hfib_zero, zero_add]
    _ ≤ ∑' j : ℕ, ∫⁻ y in A j,
          ENNReal.ofReal (‖projRight k m (x - y)‖ ^ (-(ℓ : ℝ))) ∂μ :=
        lintegral_iUnion_le _ _
    _ ≤ ∑' j : ℕ, ENNReal.ofReal ((C₁ : ℝ) * (2 : ℝ) ^ ℓ * r ^ (s - (ℓ : ℝ))) *
          ENNReal.ofReal (q ^ j) :=
        tsum_le_tsum hshell
    _ = ENNReal.ofReal ((C₁ : ℝ) * (2 : ℝ) ^ ℓ * r ^ (s - (ℓ : ℝ))) *
          ∑' j : ℕ, ENNReal.ofReal (q ^ j) :=
        ENNReal.tsum_mul_left
    _ = ENNReal.ofReal ((C₁ : ℝ) * (2 : ℝ) ^ ℓ * r ^ (s - (ℓ : ℝ))) *
          ENNReal.ofReal ((1 - q)⁻¹) := by
        congr 1
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => pow_nonneg (le_of_lt hq_pos) j)
          (summable_geometric_of_lt_one (le_of_lt hq_pos) hq_lt1),
          tsum_geometric_of_lt_one (le_of_lt hq_pos) hq_lt1]
    _ = (C_ker : ℝ≥0∞) * ENNReal.ofReal (r ^ (s - (ℓ : ℝ))) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        have hmul : (C₁ : ℝ) * (2 : ℝ) ^ ℓ * r ^ (s - (ℓ : ℝ)) * (1 - q)⁻¹ =
            C_ker_real * r ^ (s - (ℓ : ℝ)) := by
          dsimp [C_ker_real]; ring
        rw [hmul, ENNReal.ofReal_mul hC_ker_nn]
        change ENNReal.ofReal (C_ker : ℝ) * _ = _
        rw [ENNReal.ofReal_coe_nnreal]

/-! ### 3. Master Tonelli–Projection Lemma -/

/-- Joint measurability of `(h, x) ↦ ((μ.restrict A).map (projSlice h)) (closedBall (projSlice h x) δ)`. -/
lemma measurable_projSlice_ball_measure {k m₀ ℓ : ℕ}
    {μ : Measure (Euc (k + (m₀ + ℓ)))} [IsFiniteMeasure μ]
    {A : Set (Euc (k + (m₀ + ℓ)))} (_hA : MeasurableSet A) (δ : ℝ) :
    Measurable (fun p : OrthoGroup (m₀ + ℓ) × Euc (k + (m₀ + ℓ)) =>
      ((μ.restrict A).map (projSlice k m₀ ℓ p.1))
        (Metric.closedBall (projSlice k m₀ ℓ p.1 p.2) δ)) := by
  let S : Set ((OrthoGroup (m₀ + ℓ) × Euc (k + (m₀ + ℓ))) × Euc (k + (m₀ + ℓ))) :=
    {q | ‖projSlice k m₀ ℓ q.1.1 (q.1.2 - q.2)‖ ≤ δ}
  have hS_meas : MeasurableSet S := by
    have hcont : Continuous (fun q : (OrthoGroup (m₀ + ℓ) × Euc (k + (m₀ + ℓ))) ×
        Euc (k + (m₀ + ℓ)) => ‖projSlice k m₀ ℓ q.1.1 (q.1.2 - q.2)‖) :=
      continuous_norm.comp ((continuous_projSlice_uncurry k m₀ ℓ).comp
        ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_snd.comp continuous_fst).sub continuous_snd)))
    exact (isClosed_Iic.preimage hcont).measurableSet
  have heq : (fun p : OrthoGroup (m₀ + ℓ) × Euc (k + (m₀ + ℓ)) =>
      ((μ.restrict A).map (projSlice k m₀ ℓ p.1))
        (Metric.closedBall (projSlice k m₀ ℓ p.1 p.2) δ)) =
      fun p => ∫⁻ y, S.indicator (fun _ => (1 : ℝ≥0∞)) (p, y) ∂(μ.restrict A) := by
    ext ⟨h, x⟩
    rw [Measure.map_apply (continuous_projSlice k m₀ ℓ h).measurable
      Metric.isClosed_closedBall.measurableSet]
    have hpre : projSlice k m₀ ℓ h ⁻¹' Metric.closedBall (projSlice k m₀ ℓ h x) δ =
        Prod.mk (h, x) ⁻¹' S := by
      ext y
      simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm, S, Set.mem_ofPred_eq]
      rw [norm_sub_rev, projSlice_sub]
    rw [hpre]
    have hmeas_sl : MeasurableSet (Prod.mk (h, x) ⁻¹' S) :=
      hS_meas.preimage measurable_prodMk_left
    have hind : (fun y => S.indicator (fun _ => (1 : ℝ≥0∞)) ((h, x), y)) =
        (Prod.mk (h, x) ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞)) := by
      ext y; by_cases hy : ((h, x), y) ∈ S <;> simp [hy]
    rw [hind, lintegral_indicator hmeas_sl, setLIntegral_one]
  rw [heq]
  have hmeas_ind : Measurable (S.indicator (fun _ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator hS_meas
  exact hmeas_ind.lintegral_prod_right'

/-- Three-variable Tonelli swap for a jointly measurable nonnegative function. -/
lemma lintegral_swap_three {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ₁ : Measure α) (μ₂ : Measure β) (μ₃ : Measure γ) [SFinite μ₁] [SFinite μ₂] [SFinite μ₃]
    {F : α → β → γ → ℝ≥0∞}
    (hF : Measurable (fun q : α × (β × γ) => F q.1 q.2.1 q.2.2)) :
    ∫⁻ a, (∫⁻ b, (∫⁻ c, F a b c ∂μ₃) ∂μ₂) ∂μ₁ =
      ∫⁻ b, (∫⁻ c, (∫⁻ a, F a b c ∂μ₁) ∂μ₃) ∂μ₂ := by
  have h1 : ∫⁻ a, (∫⁻ b, (∫⁻ c, F a b c ∂μ₃) ∂μ₂) ∂μ₁ =
      ∫⁻ a, (∫⁻ p, F a p.1 p.2 ∂(μ₂.prod μ₃)) ∂μ₁ := by
    refine lintegral_congr fun a => ?_
    exact (lintegral_prod (fun p => F a p.1 p.2)
      (hF.comp (measurable_const.prodMk measurable_id)).aemeasurable).symm
  have h2 : ∫⁻ a, (∫⁻ p, F a p.1 p.2 ∂(μ₂.prod μ₃)) ∂μ₁ =
      ∫⁻ p, (∫⁻ a, F a p.1 p.2 ∂μ₁) ∂(μ₂.prod μ₃) :=
    lintegral_lintegral_swap hF.aemeasurable
  have h3 : ∫⁻ p, (∫⁻ a, F a p.1 p.2 ∂μ₁) ∂(μ₂.prod μ₃) =
      ∫⁻ b, (∫⁻ c, (∫⁻ a, F a b c ∂μ₁) ∂μ₃) ∂μ₂ := by
    rw [lintegral_prod]
    exact (hF.comp measurable_swap).lintegral_prod_right'.aemeasurable
  rw [h1, h2, h3]

/-- Master Tonelli–Projection Lemma: for a Frostman measure `μ` with `s > k + ℓ`, `0 < ℓ`,
and any measurable `P, A` with `∀ x ∈ P, A ⊆ closedBall x r`, the Haar–`μ` average of the
Besicovitch ball ratio at radius `δ > 0` is bounded independently of `δ` by
`C_master * r^{s - ℓ} * μ P`. -/
lemma lintegral_projSlice_ball_ratio_le {k m₀ ℓ : ℕ} (hℓ : 0 < ℓ)
    {μ : Measure (Euc (k + (m₀ + ℓ)))} [IsFiniteMeasure μ]
    {s : ℝ} {C : ℝ≥0} (hs : (k : ℝ) + (ℓ : ℝ) < s)
    (hball : ∀ (x : Euc (k + (m₀ + ℓ))) (r : ℝ), 0 < r →
      μ (Metric.closedBall x r) ≤ (C : ℝ≥0∞) * ENNReal.ofReal (r ^ s)) :
    ∃ C_master : ℝ≥0,
      ∀ {P A : Set (Euc (k + (m₀ + ℓ)))} (_hP : MeasurableSet P) (_hA : MeasurableSet A)
        {r δ : ℝ} (_hr : 0 < r) (_hδ : 0 < δ),
        (∀ x ∈ P, A ⊆ Metric.closedBall x r) →
        ∫⁻ h,
          (∫⁻ x in P,
            ((μ.restrict A).map (projSlice k m₀ ℓ h))
              (Metric.closedBall (projSlice k m₀ ℓ h x) δ) /
            volume (Metric.closedBall (projSlice k m₀ ℓ h x) δ) ∂μ)
          ∂(orthoHaar (m₀ + ℓ)) ≤
          (C_master : ℝ≥0∞) * ENNReal.ofReal (r ^ (s - (ℓ : ℝ))) * μ P := by
  obtain ⟨C_sph, hC_sph⟩ := orthoHaar_spherical_proj_bound_inv m₀ ℓ hℓ
  obtain ⟨C_ker, hC_ker⟩ := frostman_kernel_bound (m := m₀ + ℓ) hs hball
  let c_ball : ℝ≥0∞ := volume (Metric.ball (0 : Euc ℓ) 1)
  have hc_pos : 0 < c_ball := Metric.measure_ball_pos volume 0 zero_lt_one
  have hc_ne_zero : c_ball ≠ 0 := ne_of_gt hc_pos
  have hc_ne_top : c_ball ≠ ⊤ := measure_ball_lt_top.ne
  let C_enn : ℝ≥0∞ := c_ball⁻¹ * (C_sph : ℝ≥0∞) * (C_ker : ℝ≥0∞)
  have hC_ne_top : C_enn ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hc_ne_zero) ENNReal.coe_ne_top)
      ENNReal.coe_ne_top
  refine ⟨C_enn.toNNReal, fun {P A} hP hA {r δ} hr hδ hPA => ?_⟩
  rw [ENNReal.coe_toNNReal hC_ne_top]
  have hvol_eq : ∀ z : Euc ℓ, volume (Metric.closedBall z δ) =
      ENNReal.ofReal (δ ^ ℓ) * c_ball := fun z => by
    rw [Measure.addHaar_closedBall volume z (le_of_lt hδ), finrank_euclideanSpace_fin,
      ENNReal.ofReal_pow (le_of_lt hδ)]
  have hδl_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (δ ^ ℓ) := ENNReal.ofReal_pos.mpr (pow_pos hδ ℓ)
  have hδl_ne_zero : ENNReal.ofReal (δ ^ ℓ) ≠ 0 := ne_of_gt hδl_pos
  have hδl_ne_top : ENNReal.ofReal (δ ^ ℓ) ≠ ⊤ := ENNReal.ofReal_ne_top
  -- Rewrite denominator as constant factor
  have hstep1 : ∫⁻ h,
      (∫⁻ x in P,
        ((μ.restrict A).map (projSlice k m₀ ℓ h))
          (Metric.closedBall (projSlice k m₀ ℓ h x) δ) /
        volume (Metric.closedBall (projSlice k m₀ ℓ h x) δ) ∂μ)
      ∂(orthoHaar (m₀ + ℓ)) =
      (ENNReal.ofReal (δ ^ ℓ) * c_ball)⁻¹ *
        ∫⁻ h,
          (∫⁻ x in P,
            ((μ.restrict A).map (projSlice k m₀ ℓ h))
              (Metric.closedBall (projSlice k m₀ ℓ h x) δ) ∂μ)
          ∂(orthoHaar (m₀ + ℓ)) := by
    simp_rw [hvol_eq, div_eq_mul_inv]
    rw [← lintegral_const_mul _ ((measurable_projSlice_ball_measure hA δ).lintegral_prod_right'
      (ν := μ.restrict P))]
    refine lintegral_congr fun h => ?_
    have hcomm : (fun x => ((μ.restrict A).map (projSlice k m₀ ℓ h))
        (Metric.closedBall (projSlice k m₀ ℓ h x) δ) * (ENNReal.ofReal (δ ^ ℓ) * c_ball)⁻¹) =
        fun x => (ENNReal.ofReal (δ ^ ℓ) * c_ball)⁻¹ *
          ((μ.restrict A).map (projSlice k m₀ ℓ h))
            (Metric.closedBall (projSlice k m₀ ℓ h x) δ) := by
      funext x; exact mul_comm _ _
    have hmeas_x : Measurable (fun x : Euc (k + (m₀ + ℓ)) =>
        ((μ.restrict A).map (projSlice k m₀ ℓ h))
          (Metric.closedBall (projSlice k m₀ ℓ h x) δ)) :=
      (measurable_projSlice_ball_measure hA δ).comp (measurable_const.prodMk measurable_id)
    rw [hcomm, lintegral_const_mul _ hmeas_x]
  rw [hstep1]
  -- Apply Tonelli to swap (h, x, y)
  let S : Set ((OrthoGroup (m₀ + ℓ) × Euc (k + (m₀ + ℓ))) × Euc (k + (m₀ + ℓ))) :=
    {q | ‖projSlice k m₀ ℓ q.1.1 (q.1.2 - q.2)‖ ≤ δ}
  have hS_meas : MeasurableSet S := by
    have hcont : Continuous (fun q : (OrthoGroup (m₀ + ℓ) × Euc (k + (m₀ + ℓ))) ×
        Euc (k + (m₀ + ℓ)) => ‖projSlice k m₀ ℓ q.1.1 (q.1.2 - q.2)‖) :=
      continuous_norm.comp ((continuous_projSlice_uncurry k m₀ ℓ).comp
        ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_snd.comp continuous_fst).sub continuous_snd)))
    exact (isClosed_Iic.preimage hcont).measurableSet
  have hmeas_ind : Measurable (S.indicator (fun _ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator hS_meas
  let F : OrthoGroup (m₀ + ℓ) → Euc (k + (m₀ + ℓ)) → Euc (k + (m₀ + ℓ)) → ℝ≥0∞ :=
    fun h x y => S.indicator (fun _ => (1 : ℝ≥0∞)) ((h, x), y)
  have hF_meas_hxy : Measurable (fun q : OrthoGroup (m₀ + ℓ) × (Euc (k + (m₀ + ℓ)) × Euc (k + (m₀ + ℓ))) =>
      F q.1 q.2.1 q.2.2) :=
    hmeas_ind.comp (((measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_snd))
  have hinner : ∀ h x, ((μ.restrict A).map (projSlice k m₀ ℓ h))
      (Metric.closedBall (projSlice k m₀ ℓ h x) δ) = ∫⁻ y in A, F h x y ∂μ := fun h x => by
    rw [Measure.map_apply (continuous_projSlice k m₀ ℓ h).measurable
      Metric.isClosed_closedBall.measurableSet]
    have hpre : projSlice k m₀ ℓ h ⁻¹' Metric.closedBall (projSlice k m₀ ℓ h x) δ =
        Prod.mk (h, x) ⁻¹' S := by
      ext y
      simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm, S, Set.mem_ofPred_eq]
      rw [norm_sub_rev, projSlice_sub]
    rw [hpre]
    have hmeas_sl : MeasurableSet (Prod.mk (h, x) ⁻¹' S) :=
      hS_meas.preimage measurable_prodMk_left
    have hind : (fun y => F h x y) = (Prod.mk (h, x) ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞)) := by
      ext y; by_cases hy : ((h, x), y) ∈ S <;> simp [F, hy]
    rw [hind, lintegral_indicator hmeas_sl, setLIntegral_one]
  have htonelli :
      ∫⁻ h, (∫⁻ x in P, ∫⁻ y in A, F h x y ∂μ ∂μ) ∂(orthoHaar (m₀ + ℓ)) =
      ∫⁻ x in P, ∫⁻ y in A, (∫⁻ h, F h x y ∂(orthoHaar (m₀ + ℓ))) ∂μ ∂μ :=
    lintegral_swap_three (orthoHaar (m₀ + ℓ)) (μ.restrict P) (μ.restrict A) hF_meas_hxy
  simp_rw [hinner]
  rw [htonelli]
  have hsk : (k : ℝ) < s := by linarith [Nat.cast_nonneg (α := ℝ) ℓ]
  have hbound_xy : ∀ x ∈ P,
      ∫⁻ y in A, (∫⁻ h, F h x y ∂(orthoHaar (m₀ + ℓ))) ∂μ ≤
        (C_sph : ℝ≥0∞) * ENNReal.ofReal (δ ^ ℓ) *
          ((C_ker : ℝ≥0∞) * ENNReal.ofReal (r ^ (s - (ℓ : ℝ)))) := by
    intro x hxP
    have hfib : ∀ᵐ y ∂(μ.restrict A), projRight k (m₀ + ℓ) (x - y) ≠ 0 := by
      refine ae_restrict_of_ae ?_
      rw [ae_iff]
      simpa using frostman_projRight_fiber_zero hsk hball x
    have hae_le : ∀ᵐ y ∂(μ.restrict A),
        (∫⁻ h, F h x y ∂(orthoHaar (m₀ + ℓ))) ≤
          ((C_sph : ℝ≥0∞) * ENNReal.ofReal (δ ^ ℓ)) *
            ENNReal.ofReal (‖projRight k (m₀ + ℓ) (x - y)‖ ^ (-(ℓ : ℝ))) := by
      filter_upwards [hfib] with y hy
      have heq_h : ∫⁻ h, F h x y ∂(orthoHaar (m₀ + ℓ)) =
          orthoHaar (m₀ + ℓ) {h | ‖projRight m₀ ℓ (orthoLinearEquiv h⁻¹ (projRight k (m₀ + ℓ) (x - y)))‖ ≤ δ} := by
        let T_h : Set (OrthoGroup (m₀ + ℓ)) := {h | ‖projSlice k m₀ ℓ h (x - y)‖ ≤ δ}
        have hind : (fun h => F h x y) = T_h.indicator (fun _ => (1 : ℝ≥0∞)) := by
          ext h; by_cases hh : ‖projSlice k m₀ ℓ h (x - y)‖ ≤ δ <;> simp [F, S, T_h, hh]
        have hmeas_h : MeasurableSet T_h :=
          (isClosed_Iic.preimage (continuous_norm.comp
            ((continuous_projSlice_uncurry k m₀ ℓ).comp
              (continuous_id.prodMk continuous_const)))).measurableSet
        rw [hind, lintegral_indicator hmeas_h, setLIntegral_one]
        congr 1; ext h; simp only [T_h, Set.mem_ofPred_eq, projSlice_def]
      rw [heq_h]
      refine (hC_sph (projRight k (m₀ + ℓ) (x - y)) hy δ hδ).trans_eq ?_
      rw [div_pow, div_eq_mul_inv, ENNReal.ofReal_mul (by positivity),
        Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, mul_assoc]
    calc ∫⁻ y in A, (∫⁻ h, F h x y ∂(orthoHaar (m₀ + ℓ))) ∂μ
        ≤ ∫⁻ y in A, ((C_sph : ℝ≥0∞) * ENNReal.ofReal (δ ^ ℓ)) *
            ENNReal.ofReal (‖projRight k (m₀ + ℓ) (x - y)‖ ^ (-(ℓ : ℝ))) ∂μ :=
          lintegral_mono_ae hae_le
      _ = ((C_sph : ℝ≥0∞) * ENNReal.ofReal (δ ^ ℓ)) *
            ∫⁻ y in A, ENNReal.ofReal (‖projRight k (m₀ + ℓ) (x - y)‖ ^ (-(ℓ : ℝ))) ∂μ :=
          lintegral_const_mul _ (ENNReal.continuous_ofReal.measurable.comp
            ((continuous_norm.comp ((lipschitzWith_projRight k (m₀ + ℓ)).continuous.comp
              (continuous_const.sub continuous_id))).measurable.pow_const _))
      _ ≤ ((C_sph : ℝ≥0∞) * ENNReal.ofReal (δ ^ ℓ)) *
            ∫⁻ y in Metric.closedBall x r,
              ENNReal.ofReal (‖projRight k (m₀ + ℓ) (x - y)‖ ^ (-(ℓ : ℝ))) ∂μ := by
          gcongr; exact hPA x hxP
      _ ≤ ((C_sph : ℝ≥0∞) * ENNReal.ofReal (δ ^ ℓ)) *
            ((C_ker : ℝ≥0∞) * ENNReal.ofReal (r ^ (s - (ℓ : ℝ)))) := by
          gcongr; exact hC_ker x r hr
  calc (ENNReal.ofReal (δ ^ ℓ) * c_ball)⁻¹ *
        ∫⁻ x in P, ∫⁻ y in A, (∫⁻ h, F h x y ∂(orthoHaar (m₀ + ℓ))) ∂μ ∂μ
      ≤ (ENNReal.ofReal (δ ^ ℓ) * c_ball)⁻¹ *
        ∫⁻ _x in P, ((C_sph : ℝ≥0∞) * ENNReal.ofReal (δ ^ ℓ)) *
          ((C_ker : ℝ≥0∞) * ENNReal.ofReal (r ^ (s - (ℓ : ℝ)))) ∂μ :=
        mul_le_mul' le_rfl (setLIntegral_mono' hP hbound_xy)
    _ = (ENNReal.ofReal (δ ^ ℓ) * c_ball)⁻¹ *
          (((C_sph : ℝ≥0∞) * ENNReal.ofReal (δ ^ ℓ)) *
            ((C_ker : ℝ≥0∞) * ENNReal.ofReal (r ^ (s - (ℓ : ℝ)))) * μ P) := by
        rw [setLIntegral_const]
    _ = C_enn * ENNReal.ofReal (r ^ (s - (ℓ : ℝ))) * μ P := by
        rw [ENNReal.mul_inv (Or.inl hδl_ne_zero) (Or.inl hδl_ne_top)]
        have hcancel : (ENNReal.ofReal (δ ^ ℓ))⁻¹ * ENNReal.ofReal (δ ^ ℓ) = 1 :=
          ENNReal.inv_mul_cancel hδl_ne_zero hδl_ne_top
        dsimp [C_enn]
        calc (ENNReal.ofReal (δ ^ ℓ))⁻¹ * c_ball⁻¹ *
              ((C_sph : ℝ≥0∞) * ENNReal.ofReal (δ ^ ℓ) *
                ((C_ker : ℝ≥0∞) * ENNReal.ofReal (r ^ (s - (ℓ : ℝ)))) * μ P)
            = ((ENNReal.ofReal (δ ^ ℓ))⁻¹ * ENNReal.ofReal (δ ^ ℓ)) *
              (c_ball⁻¹ * (C_sph : ℝ≥0∞) * (C_ker : ℝ≥0∞) *
                ENNReal.ofReal (r ^ (s - (ℓ : ℝ))) * μ P) := by ring
          _ = c_ball⁻¹ * (C_sph : ℝ≥0∞) * (C_ker : ℝ≥0∞) *
                ENNReal.ofReal (r ^ (s - (ℓ : ℝ))) * μ P := by rw [hcancel, one_mul]

/-! ### 4. Step 2: Absolute continuity of projected measures `ν_h ≪ volume` -/

/-- If a finite measure `ν` on `ℝ^ℓ` has finite lower Besicovitch density along dyadic balls
`ν`-a.e., then `ν ≪ volume`. -/
lemma absolutelyContinuous_volume_of_ae_liminf_lt_top {ℓ : ℕ}
    (ν : Measure (Euc ℓ)) [IsFiniteMeasure ν]
    (hlim : ∀ᵐ z ∂ν,
      liminf (fun q : ℕ =>
        ν (Metric.closedBall z ((2⁻¹ : ℝ) ^ q)) /
          volume (Metric.closedBall z ((2⁻¹ : ℝ) ^ q))) atTop < ⊤) :
    ν ≪ (volume : Measure (Euc ℓ)) := by
  rw [← Measure.singularPart_eq_zero]
  set σ : Measure (Euc ℓ) := ν.singularPart volume
  have hσ_le : σ ≤ ν := Measure.singularPart_le ν volume
  have hσ_ac : σ ≪ ν := Measure.absolutelyContinuous_of_le hσ_le
  have hlim_σ : ∀ᵐ z ∂σ,
      liminf (fun q : ℕ =>
        ν (Metric.closedBall z ((2⁻¹ : ℝ) ^ q)) /
          volume (Metric.closedBall z ((2⁻¹ : ℝ) ^ q))) atTop < ⊤ :=
    hσ_ac hlim
  have hbes_σ : ∀ᵐ z ∂σ,
      Tendsto (fun r => volume (Metric.closedBall z r) / ν (Metric.closedBall z r))
        (𝓝[>] 0) (𝓝 ((volume : Measure (Euc ℓ)).rnDeriv ν z)) :=
    hσ_ac (Besicovitch.ae_tendsto_rnDeriv (volume : Measure (Euc ℓ)) ν)
  -- On the singular part σ, volume.rnDeriv ν = 0 σ-a.e.
  obtain ⟨M, hM_meas, hσM, hvolMc⟩ := Measure.mutuallySingular_singularPart ν (volume : Measure (Euc ℓ))
  have hrn_zero_ν : ∀ᵐ z ∂(ν.restrict Mᶜ), (volume : Measure (Euc ℓ)).rnDeriv ν z = 0 := by
    refine (lintegral_eq_zero_iff (Measure.measurable_rnDeriv _ _)).mp ?_
    exact le_antisymm ((Measure.setLIntegral_rnDeriv_le Mᶜ).trans (by rw [hvolMc])) bot_le
  have hrn_zero_σ : ∀ᵐ z ∂σ, (volume : Measure (Euc ℓ)).rnDeriv ν z = 0 := by
    have hmem : ∀ᵐ z ∂σ, z ∈ Mᶜ := by
      rw [ae_iff]; simpa using hσM
    have h1 : ∀ᵐ z ∂ν, z ∈ Mᶜ → (volume : Measure (Euc ℓ)).rnDeriv ν z = 0 :=
      (ae_restrict_iff' hM_meas.compl).mp hrn_zero_ν
    filter_upwards [hmem, hσ_ac h1] with z hz hfz
    exact hfz hz
  have hfalse : ∀ᵐ _z ∂σ, False := by
    filter_upwards [hlim_σ, hbes_σ, hrn_zero_σ] with z hz_lim hz_bes hz_rn
    rw [hz_rn] at hz_bes
    have hseq_tendsto : Tendsto (fun q : ℕ => ((2⁻¹ : ℝ) ^ q)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
        (Eventually.of_forall fun q => by simp only [Set.mem_Ioi]; positivity)
    have hratio_zero : Tendsto (fun q : ℕ =>
        volume (Metric.closedBall z ((2⁻¹ : ℝ) ^ q)) /
          ν (Metric.closedBall z ((2⁻¹ : ℝ) ^ q))) atTop (𝓝 0) :=
      hz_bes.comp hseq_tendsto
    have hinv_eq : ∀ q : ℕ,
        ν (Metric.closedBall z ((2⁻¹ : ℝ) ^ q)) /
          volume (Metric.closedBall z ((2⁻¹ : ℝ) ^ q)) =
        (volume (Metric.closedBall z ((2⁻¹ : ℝ) ^ q)) /
          ν (Metric.closedBall z ((2⁻¹ : ℝ) ^ q)))⁻¹ := fun q => by
      have ha_pos : 0 < volume (Metric.closedBall z ((2⁻¹ : ℝ) ^ q)) :=
        lt_of_lt_of_le (Metric.measure_ball_pos volume z (by positivity))
          (measure_mono Metric.ball_subset_closedBall)
      have ha_ne_zero : volume (Metric.closedBall z ((2⁻¹ : ℝ) ^ q)) ≠ 0 := ne_of_gt ha_pos
      have ha_ne_top : volume (Metric.closedBall z ((2⁻¹ : ℝ) ^ q)) ≠ ⊤ :=
        measure_closedBall_lt_top.ne
      rw [ENNReal.inv_div (Or.inr ha_ne_top) (Or.inr ha_ne_zero)]
    have hratio_top : Tendsto (fun q : ℕ =>
        ν (Metric.closedBall z ((2⁻¹ : ℝ) ^ q)) /
          volume (Metric.closedBall z ((2⁻¹ : ℝ) ^ q))) atTop (𝓝 ⊤) := by
      simp_rw [hinv_eq]
      rw [ENNReal.tendsto_nhds_top_iff_nnreal]
      intro M
      have hpos_inv : (0 : ℝ≥0∞) < ((M : ℝ≥0∞) + 1)⁻¹ :=
        ENNReal.inv_pos.mpr (ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, ENNReal.one_ne_top⟩)
      have hev := (tendsto_order.mp hratio_zero).2 ((M : ℝ≥0∞) + 1)⁻¹ hpos_inv
      filter_upwards [hev] with q hq
      have h1 : (M : ℝ≥0∞) < (M : ℝ≥0∞) + 1 := ENNReal.lt_add_right ENNReal.coe_ne_top one_ne_zero
      have h2 : (M : ℝ≥0∞) + 1 < (volume (Metric.closedBall z ((2⁻¹ : ℝ) ^ q)) /
          ν (Metric.closedBall z ((2⁻¹ : ℝ) ^ q)))⁻¹ := by
        simpa [inv_inv] using ENNReal.inv_lt_inv.mpr hq
      exact lt_trans h1 h2
    rw [hratio_top.liminf_eq] at hz_lim
    exact lt_irrefl ⊤ hz_lim
  rw [Measure.measure_univ_eq_zero.symm]
  have : σ {z | ¬ False} = 0 := ae_iff.mp hfalse
  simpa using this

/-- For `orthoHaar (m₀ + ℓ)`-a.e. `h`, the projected Frostman measure `μ.map (projSlice h)` is
absolutely continuous with respect to Lebesgue measure on `ℝ^ℓ`. -/
lemma ae_projSlice_map_absolutelyContinuous {k m₀ ℓ : ℕ} (hℓ : 0 < ℓ)
    {μ : Measure (Euc (k + (m₀ + ℓ)))} [IsProbabilityMeasure μ]
    {E : Set (Euc (k + (m₀ + ℓ)))} (hE_meas : MeasurableSet E) (hμE : μ E = 1)
    {R : ℝ} (hR : 0 < R) (hE_bdd : E ⊆ Metric.closedBall 0 R)
    {s : ℝ} {C : ℝ≥0} (hs : (k : ℝ) + (ℓ : ℝ) < s)
    (hball : ∀ (x : Euc (k + (m₀ + ℓ))) (r : ℝ), 0 < r →
      μ (Metric.closedBall x r) ≤ (C : ℝ≥0∞) * ENNReal.ofReal (r ^ s)) :
    ∀ᵐ h ∂(orthoHaar (m₀ + ℓ)),
      μ.map (projSlice k m₀ ℓ h) ≪ (volume : Measure (Euc ℓ)) := by
  obtain ⟨C_master, hMaster⟩ := lintegral_projSlice_ball_ratio_le (m₀ := m₀) hℓ hs hball
  have hrest_eq : μ.restrict E = μ := Measure.restrict_eq_self_of_ae_mem
    (by
      rw [ae_iff]
      have h1 : μ Eᶜ = 0 := by
        rw [measure_compl hE_meas (measure_ne_top μ E), measure_univ, hμE, tsub_self]
      exact h1)
  have hEE : ∀ x ∈ E, E ⊆ Metric.closedBall x (2 * R) := fun x hx y hy => by
    rw [Metric.mem_closedBall]
    have hxR : dist x 0 ≤ R := Metric.mem_closedBall.mp (hE_bdd hx)
    have hyR : dist y 0 ≤ R := Metric.mem_closedBall.mp (hE_bdd hy)
    calc dist y x ≤ dist y 0 + dist 0 x := dist_triangle _ _ _
      _ = dist y 0 + dist x 0 := by rw [dist_comm 0 x]
      _ ≤ R + R := add_le_add hyR hxR
      _ = 2 * R := by ring
  let f : ℕ → (OrthoGroup (m₀ + ℓ) × Euc (k + (m₀ + ℓ))) → ℝ≥0∞ := fun q p =>
    (μ.map (projSlice k m₀ ℓ p.1))
      (Metric.closedBall (projSlice k m₀ ℓ p.1 p.2) ((2⁻¹ : ℝ) ^ q)) /
    volume (Metric.closedBall (projSlice k m₀ ℓ p.1 p.2) ((2⁻¹ : ℝ) ^ q))
  have hf_meas : ∀ q : ℕ, Measurable (f q) := fun q => by
    have hnum : Measurable (fun p : OrthoGroup (m₀ + ℓ) × Euc (k + (m₀ + ℓ)) =>
        (μ.map (projSlice k m₀ ℓ p.1))
          (Metric.closedBall (projSlice k m₀ ℓ p.1 p.2) ((2⁻¹ : ℝ) ^ q))) := by
      simpa [hrest_eq] using measurable_projSlice_ball_measure (μ := μ) hE_meas ((2⁻¹ : ℝ) ^ q)
    have hden_const : ∀ p : OrthoGroup (m₀ + ℓ) × Euc (k + (m₀ + ℓ)),
        volume (Metric.closedBall (projSlice k m₀ ℓ p.1 p.2) ((2⁻¹ : ℝ) ^ q)) =
          ENNReal.ofReal (((2⁻¹ : ℝ) ^ q) ^ ℓ) * volume (Metric.ball (0 : Euc ℓ) 1) := fun p => by
      rw [Measure.addHaar_closedBall volume _ (by positivity), finrank_euclideanSpace_fin,
        ENNReal.ofReal_pow (by positivity)]
    simp_rw [f, hden_const]
    exact hnum.div_const _
  have hfatou :
      ∫⁻ p, liminf (fun q => f q p) atTop ∂((orthoHaar (m₀ + ℓ)).prod μ) < ⊤ := by
    refine lt_of_le_of_lt (lintegral_liminf_le hf_meas) ?_
    refine lt_of_le_of_lt (liminf_le_of_le (by isBoundedDefault) fun b hb => ?_)
      (show (C_master : ℝ≥0∞) * ENNReal.ofReal ((2 * R) ^ (s - (ℓ : ℝ))) * 1 < ⊤ from
        ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)
          ENNReal.one_lt_top)
    rcases hb.exists with ⟨q, hq⟩
    refine hq.trans ?_
    rw [lintegral_prod _ (hf_meas q).aemeasurable]
    have hstep := hMaster hE_meas hE_meas (r := 2 * R) (δ := (2⁻¹ : ℝ) ^ q)
      (by positivity) (by positivity) hEE
    simpa [hrest_eq, hμE, f] using hstep
  have hae_fin : ∀ᵐ p ∂((orthoHaar (m₀ + ℓ)).prod μ), liminf (fun q => f q p) atTop < ⊤ :=
    ae_lt_top (Measurable.liminf hf_meas) hfatou.ne
  filter_upwards [Measure.ae_ae_of_ae_prod hae_fin] with h hh
  have hν_prob : IsProbabilityMeasure (μ.map (projSlice k m₀ ℓ h)) :=
    ⟨by rw [Measure.map_apply (continuous_projSlice k m₀ ℓ h).measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  refine absolutelyContinuous_volume_of_ae_liminf_lt_top (μ.map (projSlice k m₀ ℓ h)) ?_
  have hmeas_pred : MeasurableSet {z : Euc ℓ |
      liminf (fun q : ℕ =>
        (μ.map (projSlice k m₀ ℓ h)) (Metric.closedBall z ((2⁻¹ : ℝ) ^ q)) /
          volume (Metric.closedBall z ((2⁻¹ : ℝ) ^ q))) atTop < ⊤} := by
    refine measurableSet_lt (Measurable.liminf fun q => ?_) measurable_const
    have hnum : Measurable (fun z : Euc ℓ =>
        (μ.map (projSlice k m₀ ℓ h)) (Metric.closedBall z ((2⁻¹ : ℝ) ^ q))) := by
      -- Express as lintegral of closed indicator
      let B : Set (Euc ℓ × Euc ℓ) := {p | dist p.2 p.1 ≤ (2⁻¹ : ℝ) ^ q}
      have hB : MeasurableSet B :=
        (isClosed_Iic.preimage (continuous_snd.dist continuous_fst)).measurableSet
      have heq : (fun z : Euc ℓ => (μ.map (projSlice k m₀ ℓ h)) (Metric.closedBall z ((2⁻¹ : ℝ) ^ q))) =
          fun z => ∫⁻ w, B.indicator (fun _ => (1 : ℝ≥0∞)) (z, w) ∂(μ.map (projSlice k m₀ ℓ h)) := by
        ext z
        have hind : (fun w => B.indicator (fun _ => (1 : ℝ≥0∞)) (z, w)) =
            (Metric.closedBall z ((2⁻¹ : ℝ) ^ q)).indicator (fun _ => (1 : ℝ≥0∞)) := by
          ext w
          by_cases hw : dist w z ≤ (2⁻¹ : ℝ) ^ q
          · rw [Set.indicator_of_mem hw, Set.indicator_of_mem (Metric.mem_closedBall.mpr hw)]
          · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem (by rwa [Metric.mem_closedBall])]
        rw [hind, lintegral_indicator Metric.isClosed_closedBall.measurableSet, setLIntegral_one]
      rw [heq]
      exact (measurable_const.indicator hB).lintegral_prod_right'
    have hden : ∀ z : Euc ℓ, volume (Metric.closedBall z ((2⁻¹ : ℝ) ^ q)) =
        ENNReal.ofReal (((2⁻¹ : ℝ) ^ q) ^ ℓ) * volume (Metric.ball (0 : Euc ℓ) 1) := fun z => by
      rw [Measure.addHaar_closedBall volume z (by positivity), finrank_euclideanSpace_fin,
        ENNReal.ofReal_pow (by positivity)]
    simp_rw [hden]
    exact hnum.div_const _
  rw [ae_map_iff (continuous_projSlice k m₀ ℓ h).measurable.aemeasurable hmeas_pred]
  exact hh

/-! ### 5. Step 3 & 4: Disintegration, slice ball bound, and positive-measure slice lower bound -/

/-- For `h` with `μ.map (projSlice h) ≪ volume` and any measurable set `A`, the weighted conditional
measure `(ν_h.rnDeriv volume z) * (ρ_h.condKernel z A)` equals the Besicovitch ball-ratio limit
of `(μ.restrict A).map (projSlice h)` for `μ`-a.e. `x` at `z = projSlice h x`. -/
lemma ae_weighted_condKernel_eq_liminf {k m₀ ℓ : ℕ}
    {μ : Measure (Euc (k + (m₀ + ℓ)))} [IsProbabilityMeasure μ]
    (h : OrthoGroup (m₀ + ℓ))
    (hac : μ.map (projSlice k m₀ ℓ h) ≪ (volume : Measure (Euc ℓ)))
    {A : Set (Euc (k + (m₀ + ℓ)))} (hA : MeasurableSet A) :
    let ν := μ.map (projSlice k m₀ ℓ h)
    let ρ := μ.map (fun x => (projSlice k m₀ ℓ h x, x))
    ∀ᵐ x ∂μ,
      ν.rnDeriv volume (projSlice k m₀ ℓ h x) * ρ.condKernel (projSlice k m₀ ℓ h x) A =
        liminf (fun q : ℕ =>
          ((μ.restrict A).map (projSlice k m₀ ℓ h))
            (Metric.closedBall (projSlice k m₀ ℓ h x) ((2⁻¹ : ℝ) ^ q)) /
          volume (Metric.closedBall (projSlice k m₀ ℓ h x) ((2⁻¹ : ℝ) ^ q))) atTop := by
  intro ν ρ
  have hproj_meas : Measurable (projSlice k m₀ ℓ h) := (continuous_projSlice k m₀ ℓ h).measurable
  have hpair_meas : Measurable (fun x => (projSlice k m₀ ℓ h x, x)) :=
    hproj_meas.prodMk measurable_id
  have : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply hproj_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure ρ :=
    ⟨by rw [Measure.map_apply hpair_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hfst : ρ.fst = ν := by
    rw [Measure.fst, Measure.map_map measurable_fst hpair_meas]
    rfl
  let ν_A : Measure (Euc ℓ) := (μ.restrict A).map (projSlice k m₀ ℓ h)
  have : IsFiniteMeasure ν_A := Measure.isFiniteMeasure_map _ _
  let d_A : Euc ℓ → ℝ≥0∞ := fun z => ν.rnDeriv volume z * ρ.condKernel z A
  have hd_A_meas : Measurable d_A :=
    (Measure.measurable_rnDeriv ν volume).mul (Kernel.measurable_coe ρ.condKernel hA)
  -- Show ν_A = volume.withDensity d_A
  have hνA_eq : ν_A = (volume : Measure (Euc ℓ)).withDensity d_A := by
    ext B hB
    rw [Measure.map_apply hproj_meas hB, Measure.restrict_apply (hproj_meas hB),
      withDensity_apply _ hB]
    have h1 : μ (projSlice k m₀ ℓ h ⁻¹' B ∩ A) = ρ (B ×ˢ A) := by
      rw [Measure.map_apply hpair_meas (hB.prod hA)]
      rfl
    rw [h1, ← ρ.disintegrate ρ.condKernel, Measure.compProd_apply_prod hB hA, hfst,
      ← Measure.withDensity_rnDeriv_eq ν volume hac,
      setLIntegral_withDensity_eq_setLIntegral_mul _ (Measure.measurable_rnDeriv ν volume)
        (Kernel.measurable_coe ρ.condKernel hA) hB]
    exact setLIntegral_congr_fun hB fun _ _ => rfl
  have hrn_eq : ν_A.rnDeriv volume =ᵐ[volume] d_A := by
    rw [hνA_eq]
    exact Measure.rnDeriv_withDensity volume hd_A_meas
  have hbes := Besicovitch.ae_tendsto_rnDeriv ν_A (volume : Measure (Euc ℓ))
  have hae_vol : ∀ᵐ z ∂(volume : Measure (Euc ℓ)),
      d_A z = liminf (fun q : ℕ =>
        ν_A (Metric.closedBall z ((2⁻¹ : ℝ) ^ q)) /
          volume (Metric.closedBall z ((2⁻¹ : ℝ) ^ q))) atTop := by
    filter_upwards [hrn_eq, hbes] with z hz_rn hz_bes
    have hseq : Tendsto (fun q : ℕ => ((2⁻¹ : ℝ) ^ q)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
        (Eventually.of_forall fun q => by simp only [Set.mem_Ioi]; positivity)
    have hlim : Tendsto (fun q : ℕ =>
        ν_A (Metric.closedBall z ((2⁻¹ : ℝ) ^ q)) /
          volume (Metric.closedBall z ((2⁻¹ : ℝ) ^ q))) atTop (𝓝 (ν_A.rnDeriv volume z)) :=
      hz_bes.comp hseq
    rw [← hz_rn, hlim.liminf_eq]
  have hae_ν : ∀ᵐ z ∂ν,
      d_A z = liminf (fun q : ℕ =>
        ν_A (Metric.closedBall z ((2⁻¹ : ℝ) ^ q)) /
          volume (Metric.closedBall z ((2⁻¹ : ℝ) ^ q))) atTop :=
    hac hae_vol
  have hmeas_eq : MeasurableSet {z : Euc ℓ |
      d_A z = liminf (fun q : ℕ =>
        ν_A (Metric.closedBall z ((2⁻¹ : ℝ) ^ q)) /
          volume (Metric.closedBall z ((2⁻¹ : ℝ) ^ q))) atTop} := by
    refine measurableSet_eq_fun hd_A_meas (Measurable.liminf fun q => ?_)
    have hnum : Measurable (fun z : Euc ℓ => ν_A (Metric.closedBall z ((2⁻¹ : ℝ) ^ q))) := by
      let B : Set (Euc ℓ × Euc ℓ) := {p | dist p.2 p.1 ≤ (2⁻¹ : ℝ) ^ q}
      have hB : MeasurableSet B :=
        (isClosed_Iic.preimage (continuous_snd.dist continuous_fst)).measurableSet
      have heq : (fun z : Euc ℓ => ν_A (Metric.closedBall z ((2⁻¹ : ℝ) ^ q))) =
          fun z => ∫⁻ w, B.indicator (fun _ => (1 : ℝ≥0∞)) (z, w) ∂ν_A := by
        ext z
        have hind : (fun w => B.indicator (fun _ => (1 : ℝ≥0∞)) (z, w)) =
            (Metric.closedBall z ((2⁻¹ : ℝ) ^ q)).indicator (fun _ => (1 : ℝ≥0∞)) := by
          ext w
          by_cases hw : dist w z ≤ (2⁻¹ : ℝ) ^ q
          · rw [Set.indicator_of_mem hw, Set.indicator_of_mem (Metric.mem_closedBall.mpr hw)]
          · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem (by rwa [Metric.mem_closedBall])]
        rw [hind, lintegral_indicator Metric.isClosed_closedBall.measurableSet, setLIntegral_one]
      rw [heq]
      exact (measurable_const.indicator hB).lintegral_prod_right'
    have hden : ∀ z : Euc ℓ, volume (Metric.closedBall z ((2⁻¹ : ℝ) ^ q)) =
        ENNReal.ofReal (((2⁻¹ : ℝ) ^ q) ^ ℓ) * volume (Metric.ball (0 : Euc ℓ) 1) := fun z => by
      rw [Measure.addHaar_closedBall volume z (by positivity), finrank_euclideanSpace_fin,
        ENNReal.ofReal_pow (by positivity)]
    simp_rw [hden]
    exact hnum.div_const _
  exact (ae_map_iff hproj_meas.aemeasurable hmeas_eq).mp hae_ν

/-- Core slicing lower bound for a bounded Frostman measure:
for `0 < ℓ`, `s > k + ℓ`, and a Frostman probability measure `μ` supported on a bounded measurable
set `E ⊆ ℝ^{k + (m₀ + ℓ)}`, for `orthoHaar (m₀ + ℓ)`-a.e. `h` there is a measurable set
`Z_h ⊆ ℝ^ℓ` of positive Lebesgue measure such that every slice `{x ∈ E | projSlice h x = z}`
(`z ∈ Z_h`) has Hausdorff dimension at least `s - ℓ`. -/
theorem ae_exists_pos_volume_slice_dimH_ge {k m₀ ℓ : ℕ} (hℓ : 0 < ℓ)
    {μ : Measure (Euc (k + (m₀ + ℓ)))} [IsProbabilityMeasure μ]
    {E : Set (Euc (k + (m₀ + ℓ)))} (hE_meas : MeasurableSet E) (hμE : μ E = 1)
    {R : ℝ} (hR : 0 < R) (hE_bdd : E ⊆ Metric.closedBall 0 R)
    {s : ℝ} {C : ℝ≥0} (hs : (k : ℝ) + (ℓ : ℝ) < s)
    (hball : ∀ (x : Euc (k + (m₀ + ℓ))) (r : ℝ), 0 < r →
      μ (Metric.closedBall x r) ≤ (C : ℝ≥0∞) * ENNReal.ofReal (r ^ s)) :
    ∀ᵐ h ∂(orthoHaar (m₀ + ℓ)),
      ∃ Z : Set (Euc ℓ), MeasurableSet Z ∧ 0 < volume Z ∧
        ∀ z ∈ Z, ENNReal.ofReal (s - (ℓ : ℝ)) ≤
          dimH {x ∈ E | projSlice k m₀ ℓ h x = z} := by
  have hsℓ_pos : 0 < s - (ℓ : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨C_master, hMaster⟩ := lintegral_projSlice_ball_ratio_le (m₀ := m₀) hℓ hs hball
  -- Enumerate rational points in ℝ^{k + (m₀ + ℓ)}
  let n : ℕ := k + (m₀ + ℓ)
  have hnonempty : Nonempty (Fin n → ℚ) := ⟨fun _ => 0⟩
  obtain ⟨enumQ, henumQ_surj⟩ := exists_surjective_nat (Fin n → ℚ)
  -- For each dyadic scale r_m = 2^{-m}, build a measurable majorant Φ m (h, x)
  let r_seq : ℕ → ℝ := fun m => (2⁻¹ : ℝ) ^ m
  have hr_pos : ∀ m : ℕ, 0 < r_seq m := fun m => by dsimp [r_seq]; positivity
  let B_ball : ℕ → ℕ → Set (Euc n) := fun m i =>
    Metric.ball (ratPoint (enumQ i)) (r_seq m / 2)
  let P_part : ℕ → ℕ → Set (Euc n) := fun m => disjointed (B_ball m)
  let A_ball : ℕ → ℕ → Set (Euc n) := fun m i =>
    Metric.closedBall (ratPoint (enumQ i)) (3 * r_seq m / 2)
  have hP_meas : ∀ m i, MeasurableSet (P_part m i) := fun m =>
    MeasurableSet.disjointed fun i => Metric.isOpen_ball.measurableSet
  have hA_meas : ∀ m i, MeasurableSet (A_ball m i) := fun m i =>
    Metric.isClosed_closedBall.measurableSet
  have hP_disj : ∀ m, Pairwise (Function.onFun Disjoint (P_part m)) := fun m => disjoint_disjointed _
  have hP_cov : ∀ m, ⋃ i : ℕ, P_part m i = Set.univ := fun m => by
    rw [iUnion_disjointed]
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨c, hc⟩ := exists_ratPoint_dist_lt x (show 0 < r_seq m / 2 by linarith [hr_pos m])
    obtain ⟨i, rfl⟩ := henumQ_surj c
    exact ⟨i, Metric.mem_ball.mpr hc⟩
  have hPA_sub : ∀ m i, ∀ x ∈ P_part m i, A_ball m i ⊆ Metric.closedBall x (2 * r_seq m) :=
    fun m i x hx y hy => by
      have hxB : dist x (ratPoint (enumQ i)) < r_seq m / 2 :=
        Metric.mem_ball.mp (disjointed_subset (B_ball m) i hx)
      have hyA : dist y (ratPoint (enumQ i)) ≤ 3 * r_seq m / 2 := Metric.mem_closedBall.mp hy
      rw [Metric.mem_closedBall]
      calc dist y x ≤ dist y (ratPoint (enumQ i)) + dist (ratPoint (enumQ i)) x :=
            dist_triangle _ _ _
        _ = dist y (ratPoint (enumQ i)) + dist x (ratPoint (enumQ i)) := by rw [dist_comm _ x]
        _ ≤ 3 * r_seq m / 2 + r_seq m / 2 := add_le_add hyA (le_of_lt hxB)
        _ = 2 * r_seq m := by ring
  have hxA_sub : ∀ m i, ∀ x ∈ P_part m i, Metric.closedBall x (r_seq m) ⊆ A_ball m i :=
    fun m i x hx y hy => by
      have hxB : dist x (ratPoint (enumQ i)) < r_seq m / 2 :=
        Metric.mem_ball.mp (disjointed_subset (B_ball m) i hx)
      have hyx : dist y x ≤ r_seq m := Metric.mem_closedBall.mp hy
      rw [Metric.mem_closedBall]
      calc dist y (ratPoint (enumQ i)) ≤ dist y x + dist x (ratPoint (enumQ i)) :=
            dist_triangle _ _ _
        _ ≤ r_seq m + r_seq m / 2 := add_le_add hyx (le_of_lt hxB)
        _ = 3 * r_seq m / 2 := by ring
  -- Define the dyadic Besicovitch liminf ratio for piece (m, i)
  let ratio : ℕ → ℕ → ℕ → (OrthoGroup (m₀ + ℓ) × Euc n) → ℝ≥0∞ := fun m i q p =>
    ((μ.restrict (A_ball m i)).map (projSlice k m₀ ℓ p.1))
      (Metric.closedBall (projSlice k m₀ ℓ p.1 p.2) ((2⁻¹ : ℝ) ^ q)) /
    volume (Metric.closedBall (projSlice k m₀ ℓ p.1 p.2) ((2⁻¹ : ℝ) ^ q))
  have hratio_meas : ∀ m i q, Measurable (ratio m i q) := fun m i q => by
    have hnum := measurable_projSlice_ball_measure (μ := μ) (hA_meas m i) ((2⁻¹ : ℝ) ^ q)
    have hden : ∀ p : OrthoGroup (m₀ + ℓ) × Euc n,
        volume (Metric.closedBall (projSlice k m₀ ℓ p.1 p.2) ((2⁻¹ : ℝ) ^ q)) =
          ENNReal.ofReal (((2⁻¹ : ℝ) ^ q) ^ ℓ) * volume (Metric.ball (0 : Euc ℓ) 1) := fun p => by
      rw [Measure.addHaar_closedBall volume _ (by positivity), finrank_euclideanSpace_fin,
        ENNReal.ofReal_pow (by positivity)]
    simp_rw [ratio, hden]
    exact hnum.div_const _
  let limR : ℕ → ℕ → (OrthoGroup (m₀ + ℓ) × Euc n) → ℝ≥0∞ := fun m i p =>
    liminf (fun q => ratio m i q p) atTop
  have hlimR_meas : ∀ m i, Measurable (limR m i) := fun m i =>
    Measurable.liminf (hratio_meas m i)
  let Φ : ℕ → (OrthoGroup (m₀ + ℓ) × Euc n) → ℝ≥0∞ := fun m p =>
    ∑' i : ℕ, (Set.univ ×ˢ P_part m i).indicator (limR m i) p
  have hΦ_meas : ∀ m, Measurable (Φ m) := fun m => by
    have heq : Φ m = fun p => ⨆ s : Finset ℕ, ∑ i ∈ s,
        (Set.univ ×ˢ P_part m i).indicator (limR m i) p := by
      funext p; exact tsum_eq_iSup_sum
    rw [heq]
    exact Measurable.iSup fun s => Finset.measurable_sum s fun i _ =>
      (hlimR_meas m i).indicator (MeasurableSet.univ.prod (hP_meas m i))
  -- Integral bound for Φ m over (orthoHaar (m₀ + ℓ)).prod μ
  have hΦ_int : ∀ m : ℕ,
      ∫⁻ p, Φ m p ∂((orthoHaar (m₀ + ℓ)).prod μ) ≤
        (C_master : ℝ≥0∞) * ENNReal.ofReal ((2 * r_seq m) ^ (s - (ℓ : ℝ))) := fun m => by
    rw [lintegral_tsum (fun i =>
      ((hlimR_meas m i).indicator (MeasurableSet.univ.prod (hP_meas m i))).aemeasurable)]
    have hterm : ∀ i : ℕ,
        ∫⁻ p, (Set.univ ×ˢ P_part m i).indicator (limR m i) p ∂((orthoHaar (m₀ + ℓ)).prod μ) ≤
        (C_master : ℝ≥0∞) * ENNReal.ofReal ((2 * r_seq m) ^ (s - (ℓ : ℝ))) * μ (P_part m i) := by
      intro i
      rw [lintegral_indicator (MeasurableSet.univ.prod (hP_meas m i))]
      have hprod_rest : ((orthoHaar (m₀ + ℓ)).prod μ).restrict (Set.univ ×ˢ P_part m i) =
          (orthoHaar (m₀ + ℓ)).prod (μ.restrict (P_part m i)) := by
        rw [← Measure.prod_restrict, Measure.restrict_univ]
      rw [hprod_rest]
      refine (lintegral_liminf_le (hratio_meas m i)).trans ?_
      refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
      rcases hb.exists with ⟨q, hq⟩
      refine hq.trans ?_
      rw [lintegral_prod _ (hratio_meas m i q).aemeasurable]
      exact hMaster (hP_meas m i) (hA_meas m i) (by positivity) (by positivity) (hPA_sub m i)
    calc ∑' i : ℕ, ∫⁻ p,
            (Set.univ ×ˢ P_part m i).indicator (limR m i) p ∂((orthoHaar (m₀ + ℓ)).prod μ)
        ≤ ∑' i : ℕ, (C_master : ℝ≥0∞) * ENNReal.ofReal ((2 * r_seq m) ^ (s - (ℓ : ℝ))) *
            μ (P_part m i) := tsum_le_tsum hterm
      _ = (C_master : ℝ≥0∞) * ENNReal.ofReal ((2 * r_seq m) ^ (s - (ℓ : ℝ))) *
            ∑' i : ℕ, μ (P_part m i) := ENNReal.tsum_mul_left
      _ = (C_master : ℝ≥0∞) * ENNReal.ofReal ((2 * r_seq m) ^ (s - (ℓ : ℝ))) *
            μ (⋃ i : ℕ, P_part m i) := by
          rw [measure_iUnion (hP_disj m) (hP_meas m)]
      _ = (C_master : ℝ≥0∞) * ENNReal.ofReal ((2 * r_seq m) ^ (s - (ℓ : ℝ))) := by
          rw [hP_cov m, measure_univ, mul_one]
  -- Summability of 2^{m * t_j} * Φ m for a sequence t_j ↑ (s - ℓ)
  let t_seq : ℕ → ℝ := fun j => max 0 (s - (ℓ : ℝ) - 1 / ((j : ℝ) + 1))
  have ht_nonneg : ∀ j : ℕ, 0 ≤ t_seq j := fun j => le_max_left _ _
  have ht_lt : ∀ j : ℕ, t_seq j < s - (ℓ : ℝ) := fun j =>
    max_lt hsℓ_pos (by linarith [show (0 : ℝ) < 1 / ((j : ℝ) + 1) by positivity])
  have hae_sum : ∀ j : ℕ, ∀ᵐ h ∂(orthoHaar (m₀ + ℓ)), ∀ᵐ x ∂μ,
      ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * t_seq j)) * Φ m (h, x) < ⊤ := by
    intro j
    have hlt_top : ∫⁻ p,
        (∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * t_seq j)) * Φ m p)
        ∂((orthoHaar (m₀ + ℓ)).prod μ) < ⊤ := by
      have htsum_eq : ∫⁻ p,
          (∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * t_seq j)) * Φ m p)
          ∂((orthoHaar (m₀ + ℓ)).prod μ) =
          ∑' m : ℕ, ∫⁻ p, ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * t_seq j)) * Φ m p
            ∂((orthoHaar (m₀ + ℓ)).prod μ) :=
        lintegral_tsum (fun m => (measurable_const.mul (hΦ_meas m)).aemeasurable)
      rw [htsum_eq]
      set qj : ℝ := (2 : ℝ) ^ (t_seq j - (s - (ℓ : ℝ)))
      have hqj_pos : 0 < qj := Real.rpow_pos_of_pos (by norm_num) _
      have hqj_lt1 : qj < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith [ht_lt j])
      have hterm_m : ∀ m : ℕ,
          ∫⁻ p, ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * t_seq j)) * Φ m p
            ∂((orthoHaar (m₀ + ℓ)).prod μ) ≤
          ((C_master : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (s - (ℓ : ℝ)))) *
            ENNReal.ofReal (qj ^ m) := fun m => by
        rw [lintegral_const_mul _ (hΦ_meas m)]
        calc ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * t_seq j)) *
              ∫⁻ p, Φ m p ∂((orthoHaar (m₀ + ℓ)).prod μ)
            ≤ ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * t_seq j)) *
                ((C_master : ℝ≥0∞) * ENNReal.ofReal ((2 * r_seq m) ^ (s - (ℓ : ℝ)))) := by
              gcongr; exact hΦ_int m
          _ = ((C_master : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (s - (ℓ : ℝ)))) *
                ENNReal.ofReal (qj ^ m) := by
              rw [show ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * t_seq j)) *
                    ((C_master : ℝ≥0∞) * ENNReal.ofReal ((2 * r_seq m) ^ (s - (ℓ : ℝ)))) =
                  (C_master : ℝ≥0∞) * (ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * t_seq j)) *
                    ENNReal.ofReal ((2 * r_seq m) ^ (s - (ℓ : ℝ)))) by ring,
                ← ENNReal.ofReal_mul (by positivity), mul_assoc,
                ← ENNReal.ofReal_mul (by positivity)]
              congr 2
              dsimp [r_seq, qj]
              rw [Real.mul_rpow (by norm_num) (by positivity), inv_pow,
                Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
                ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num),
                ← Real.rpow_natCast ((2 : ℝ) ^ (t_seq j - (s - (ℓ : ℝ)))) m,
                ← Real.rpow_mul (by norm_num)]
              calc (2 : ℝ) ^ ((m : ℝ) * t_seq j) *
                    ((2 : ℝ) ^ (s - (ℓ : ℝ)) * (2 : ℝ) ^ ((m : ℝ) * -(s - (ℓ : ℝ))))
                  = (2 : ℝ) ^ (s - (ℓ : ℝ)) *
                    ((2 : ℝ) ^ ((m : ℝ) * t_seq j) * (2 : ℝ) ^ ((m : ℝ) * -(s - (ℓ : ℝ)))) := by ring
                _ = (2 : ℝ) ^ (s - (ℓ : ℝ)) *
                    (2 : ℝ) ^ ((t_seq j - (s - (ℓ : ℝ))) * (m : ℝ)) := by
                    rw [← Real.rpow_add (by norm_num)]; congr 2; ring
      calc ∑' m : ℕ, ∫⁻ p,
              ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * t_seq j)) * Φ m p
              ∂((orthoHaar (m₀ + ℓ)).prod μ)
          ≤ ∑' m : ℕ, ((C_master : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (s - (ℓ : ℝ)))) *
              ENNReal.ofReal (qj ^ m) := tsum_le_tsum hterm_m
        _ = ((C_master : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (s - (ℓ : ℝ)))) *
              ∑' m : ℕ, ENNReal.ofReal (qj ^ m) := ENNReal.tsum_mul_left
        _ = ((C_master : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (s - (ℓ : ℝ)))) *
              ENNReal.ofReal ((1 - qj)⁻¹) := by
            congr 1
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => pow_nonneg (le_of_lt hqj_pos) m)
              (summable_geometric_of_lt_one (le_of_lt hqj_pos) hqj_lt1),
              tsum_geometric_of_lt_one (le_of_lt hqj_pos) hqj_lt1]
        _ < ⊤ := ENNReal.mul_lt_top
            (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top
    have hmeas_sum : Measurable (fun p : OrthoGroup (m₀ + ℓ) × Euc n =>
        ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * t_seq j)) * Φ m p) := by
      have heq : (fun p : OrthoGroup (m₀ + ℓ) × Euc n =>
          ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * t_seq j)) * Φ m p) =
          fun p => ⨆ s : Finset ℕ, ∑ m ∈ s,
            ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * t_seq j)) * Φ m p := by
        funext p; exact tsum_eq_iSup_sum
      rw [heq]
      exact Measurable.iSup fun s => Finset.measurable_sum s fun m _ =>
        measurable_const.mul (hΦ_meas m)
    have hae_p := ae_lt_top hmeas_sum hlt_top.ne
    exact Measure.ae_ae_of_ae_prod hae_p
  -- Combine with absolute continuity of ν_h
  have hae_ac := ae_projSlice_map_absolutelyContinuous (m₀ := m₀) hℓ hE_meas hμE hR hE_bdd hs hball
  filter_upwards [hae_ac, ae_all_iff.mpr hae_sum] with h hh_ac hh_sum
  let ν := μ.map (projSlice k m₀ ℓ h)
  let ρ := μ.map (fun x => (projSlice k m₀ ℓ h x, x))
  have hproj_meas : Measurable (projSlice k m₀ ℓ h) := (continuous_projSlice k m₀ ℓ h).measurable
  have hpair_meas : Measurable (fun x => (projSlice k m₀ ℓ h x, x)) :=
    hproj_meas.prodMk measurable_id
  have : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply hproj_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure ρ :=
    ⟨by rw [Measure.map_apply hpair_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hfst : ρ.fst = ν := by
    rw [Measure.fst, Measure.map_map measurable_fst hpair_meas]; rfl
  -- For μ-a.e. x, weighted conditional measure of closedBall x (r_seq m) is ≤ Φ m (h, x)
  have hae_ball_le : ∀ m : ℕ, ∀ᵐ x ∂μ,
      ν.rnDeriv volume (projSlice k m₀ ℓ h x) *
        ρ.condKernel (projSlice k m₀ ℓ h x) (Metric.closedBall x (r_seq m)) ≤ Φ m (h, x) := by
    intro m
    have hae_all_i : ∀ᵐ x ∂μ, ∀ i : ℕ,
        ν.rnDeriv volume (projSlice k m₀ ℓ h x) *
          ρ.condKernel (projSlice k m₀ ℓ h x) (A_ball m i) = limR m i (h, x) :=
      ae_all_iff.mpr fun i => ae_weighted_condKernel_eq_liminf h hh_ac (hA_meas m i)
    filter_upwards [hae_all_i] with x hx
    have hxU : x ∈ ⋃ i : ℕ, P_part m i := by rw [hP_cov m]; trivial
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hxU
    calc ν.rnDeriv volume (projSlice k m₀ ℓ h x) *
          ρ.condKernel (projSlice k m₀ ℓ h x) (Metric.closedBall x (r_seq m))
        ≤ ν.rnDeriv volume (projSlice k m₀ ℓ h x) *
          ρ.condKernel (projSlice k m₀ ℓ h x) (A_ball m i₀) := by
            gcongr; exact hxA_sub m i₀ x hi₀
      _ = limR m i₀ (h, x) := hx i₀
      _ = (Set.univ ×ˢ P_part m i₀).indicator (limR m i₀) (h, x) := by
            have hmem : (h, x) ∈ Set.univ ×ˢ P_part m i₀ := ⟨trivial, hi₀⟩
            rw [Set.indicator_of_mem hmem]
      _ ≤ Φ m (h, x) :=
            le_tsum (fun i => (Set.univ ×ˢ P_part m i).indicator (limR m i) (h, x)) i₀
  -- Collect the μ-a.e. good set and enlarge its complement to a measurable μ-null set M_h
  have hae_good_x : ∀ᵐ x ∂μ,
      (∀ j : ℕ, ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * t_seq j)) * Φ m (h, x) < ⊤) ∧
      (∀ m : ℕ, ν.rnDeriv volume (projSlice k m₀ ℓ h x) *
        ρ.condKernel (projSlice k m₀ ℓ h x) (Metric.closedBall x (r_seq m)) ≤ Φ m (h, x)) :=
    (ae_all_iff.mpr hh_sum).and (ae_all_iff.mpr hae_ball_le)
  have hbad_zero : μ {x | ¬ ((∀ j : ℕ, ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * t_seq j)) *
        Φ m (h, x) < ⊤) ∧
      (∀ m : ℕ, ν.rnDeriv volume (projSlice k m₀ ℓ h x) *
        ρ.condKernel (projSlice k m₀ ℓ h x) (Metric.closedBall x (r_seq m)) ≤ Φ m (h, x)))} = 0 :=
    ae_iff.mp hae_good_x
  obtain ⟨M_h, hbad_sub, hM_meas, hM_zero⟩ := exists_measurable_superset_of_null hbad_zero
  let E' : Set (Euc n) := E \ M_h
  have hE'_meas : MeasurableSet E' := hE_meas.diff hM_meas
  have hμE' : μ E' = 1 := by
    have h1 : μ E' = μ E := measure_sdiff_null hM_zero
    rw [h1, hμE]
  -- Disintegrate ρ on S_diag = {(z, x) | x ∈ E' ∧ projSlice h x = z}
  let S_diag : Set (Euc ℓ × Euc n) := {p | p.2 ∈ E' ∧ projSlice k m₀ ℓ h p.2 = p.1}
  have hS_diag_meas : MeasurableSet S_diag :=
    (hE'_meas.preimage measurable_snd).inter
      (isClosed_eq ((continuous_projSlice k m₀ ℓ h).comp continuous_snd) continuous_fst).measurableSet
  have hρ_diag : ρ S_diag = 1 := by
    rw [Measure.map_apply hpair_meas hS_diag_meas]
    have hpre : (fun x => (projSlice k m₀ ℓ h x, x)) ⁻¹' S_diag = E' := by
      ext x; exact ⟨fun hx => hx.1, fun hx => ⟨hx, rfl⟩⟩
    rw [hpre, hμE']
  have hint_diag : ∫⁻ z, ρ.condKernel z (Prod.mk z ⁻¹' S_diag) ∂ν = 1 := by
    rw [← hfst, ← Measure.compProd_apply hS_diag_meas, ρ.disintegrate ρ.condKernel, hρ_diag]
  have hmeas_diag_fn : Measurable (fun z : Euc ℓ => ρ.condKernel z (Prod.mk z ⁻¹' S_diag)) :=
    Kernel.measurable_kernel_prodMk_left hS_diag_meas
  -- For ν-a.e. z, condKernel z (slice of E') = 1
  have hae_slice_one : ∀ᵐ z ∂ν, ρ.condKernel z (Prod.mk z ⁻¹' S_diag) = 1 := by
    have hle1 : ∀ z, ρ.condKernel z (Prod.mk z ⁻¹' S_diag) ≤ 1 := fun z =>
      (measure_mono (Set.subset_univ _)).trans (by simp)
    have hsub_int : ∫⁻ z, (1 - ρ.condKernel z (Prod.mk z ⁻¹' S_diag)) ∂ν = 0 := by
      rw [lintegral_sub hmeas_diag_fn (by
          rw [hint_diag]; exact ENNReal.one_ne_top)
        (Eventually.of_forall hle1), lintegral_const, measure_univ, mul_one, hint_diag, tsub_self]
    have hzero := (lintegral_eq_zero_iff (measurable_const.sub hmeas_diag_fn)).mp hsub_int
    filter_upwards [hzero] with z hz
    exact le_antisymm (hle1 z) (tsub_eq_zero_iff_le.mp hz)
  -- For ν-a.e. z, 0 < ν.rnDeriv volume z < ⊤
  have hae_rn_pos : ∀ᵐ z ∂ν, 0 < ν.rnDeriv volume z := by
    rw [ae_iff]
    let S0 : Set (Euc ℓ) := {z | ν.rnDeriv volume z = 0}
    have hS0_meas : MeasurableSet S0 :=
      measurableSet_eq_fun (Measure.measurable_rnDeriv _ _) measurable_const
    have hset : {z : Euc ℓ | ¬ 0 < ν.rnDeriv volume z} = S0 := by
      ext z; simp [S0, pos_iff_ne_zero]
    rw [hset]
    calc ν S0 = ((volume : Measure (Euc ℓ)).withDensity (ν.rnDeriv volume)) S0 := by
            rw [Measure.withDensity_rnDeriv_eq ν volume hh_ac]
      _ = ∫⁻ z in S0, ν.rnDeriv volume z ∂volume := withDensity_apply _ hS0_meas
      _ = 0 := (setLIntegral_eq_zero_iff' hS0_meas (Measure.measurable_rnDeriv _ _).aemeasurable).mpr
            (Eventually.of_forall fun z hz => hz)
  have hae_rn_lt_top : ∀ᵐ z ∂ν, ν.rnDeriv volume z < ⊤ :=
    hh_ac (Measure.rnDeriv_lt_top ν volume)
  let Z : Set (Euc ℓ) :=
    {z | 0 < ν.rnDeriv volume z ∧ ν.rnDeriv volume z < ⊤ ∧
      ρ.condKernel z (Prod.mk z ⁻¹' S_diag) = 1}
  have hZ_meas : MeasurableSet Z :=
    (measurableSet_lt measurable_const (Measure.measurable_rnDeriv _ _)).inter
      ((measurableSet_lt (Measure.measurable_rnDeriv _ _) measurable_const).inter
        (measurableSet_eq_fun hmeas_diag_fn measurable_const))
  have hνZ : ν Z = 1 := by
    have haeZ : ∀ᵐ z ∂ν, z ∈ Z := by
      filter_upwards [hae_rn_pos, hae_rn_lt_top, hae_slice_one] with z h1 h2 h3
      exact ⟨h1, h2, h3⟩
    have hZc : ν Zᶜ = 0 := ae_iff.mp haeZ
    have h1 : ν Z + ν Zᶜ = ν Set.univ := measure_add_measure_compl hZ_meas
    rw [hZc, add_zero, measure_univ] at h1
    exact h1
  have hvolZ_pos : 0 < volume Z := by
    rw [pos_iff_ne_zero]
    intro h0
    have h1 := hh_ac h0
    rw [hνZ] at h1
    exact one_ne_zero h1
  refine ⟨Z, hZ_meas, hvolZ_pos, fun z hz => ?_⟩
  rcases hz with ⟨hz_pos, hz_top, hz_one⟩
  let S'_z : Set (Euc n) := {x ∈ E' | projSlice k m₀ ℓ h x = z}
  have hS'_eq : S'_z = Prod.mk z ⁻¹' S_diag := by ext x; simp [S'_z, S_diag]
  have hS'_meas : MeasurableSet S'_z := by
    rw [hS'_eq]; exact hS_diag_meas.preimage measurable_prodMk_left
  let μ_z : Measure (Euc n) := (ν.rnDeriv volume z) • (ρ.condKernel z)
  have : IsFiniteMeasure μ_z := by
    constructor
    rw [smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact hz_top
  have hμz_pos : 0 < μ_z S'_z := by
    rw [smul_apply, smul_eq_mul, hS'_eq, hz_one, mul_one]
    exact hz_pos
  have hdim_S' : ENNReal.ofReal (s - (ℓ : ℝ)) ≤ dimH S'_z := by
    refine dimH_ge_of_ae_lower_local_dim hS'_meas hμz_pos (le_of_lt hsℓ_pos) fun t ht0 hts => ?_
    refine (ae_restrict_iff' hS'_meas).mpr (Eventually.of_forall fun x hx => ?_)
    have hx_not_M : x ∉ M_h := hx.1.2
    have hx_good : (∀ j : ℕ, ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * t_seq j)) *
          Φ m (h, x) < ⊤) ∧
        (∀ m : ℕ, ν.rnDeriv volume (projSlice k m₀ ℓ h x) *
          ρ.condKernel (projSlice k m₀ ℓ h x) (Metric.closedBall x (r_seq m)) ≤ Φ m (h, x)) := by
      by_contra hnot
      exact hx_not_M (hbad_sub hnot)
    -- Pick j with t < t_seq j < s - ℓ
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < (s - (ℓ : ℝ)) - t by linarith)
    have ht_lt_tj : t < t_seq j := lt_max_of_lt_right (by linarith)
    have hsum_fin : ∑' m : ℕ,
        ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * t_seq j)) * μ_z (Metric.closedBall x (r_seq m)) < ⊤ := by
      refine lt_of_le_of_lt ?_ (hx_good.1 j)
      refine tsum_le_tsum fun m => ?_
      gcongr
      have hmz : μ_z (Metric.closedBall x (r_seq m)) =
          ν.rnDeriv volume (projSlice k m₀ ℓ h x) *
            ρ.condKernel (projSlice k m₀ ℓ h x) (Metric.closedBall x (r_seq m)) := by
        rw [hx.2]; rfl
      rw [hmz]
      exact hx_good.2 m
    have htend_zero : Tendsto (fun m : ℕ =>
        ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * t_seq j)) * μ_z (Metric.closedBall x (r_seq m)))
        atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top hsum_fin.ne
    have hev : ∀ᶠ (m : ℕ) in atTop,
        ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * t_seq j)) * μ_z (Metric.closedBall x (r_seq m)) ≤ 1 :=
      (tendsto_order.mp htend_zero).2 1 zero_lt_one |>.mono fun _ hlt => le_of_lt hlt
    rw [Filter.eventually_atTop] at hev
    obtain ⟨M₀, hM₀⟩ := hev
    -- Choose r₀ small enough that m ≥ M₀ and 2^{t_seq j} * r^{t_seq j - t} ≤ 1
    set r₁ : ℝ := (2 : ℝ) ^ (-(t_seq j / (t_seq j - t)))
    have hr₁_pos : 0 < r₁ := Real.rpow_pos_of_pos (by norm_num) _
    set r₀ : ℝ := min ((2⁻¹ : ℝ) ^ (M₀ + 1)) r₁
    refine ⟨r₀, lt_min (by positivity) hr₁_pos, fun r hr0 hrr₀ => ?_⟩
    have hr_le_M : r ≤ (2⁻¹ : ℝ) ^ (M₀ + 1) := hrr₀.trans (min_le_left _ _)
    have hr_le_r₁ : r ≤ r₁ := hrr₀.trans (min_le_right _ _)
    -- Find largest m with r ≤ (2⁻¹)^m, i.e., (2⁻¹)^{m+1} < r ≤ (2⁻¹)^m
    have hex_m : ∃ m : ℕ, (2⁻¹ : ℝ) ^ m < r := by
      have htend := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)
      exact ((tendsto_order.mp htend).2 r hr0).exists
    classical
    let n₁ : ℕ := Nat.find hex_m
    have hn₁_lt : (2⁻¹ : ℝ) ^ n₁ < r := Nat.find_spec hex_m
    have hn₁_gt : M₀ + 1 < n₁ := by
      by_contra hle
      push Not at hle
      have hpow : (2⁻¹ : ℝ) ^ (M₀ + 1) ≤ (2⁻¹ : ℝ) ^ n₁ :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
      linarith
    set m : ℕ := n₁ - 1
    have hm_ge : M₀ ≤ m := by omega
    have hm_succ : m + 1 = n₁ := by omega
    have hr_gt_succ : (2⁻¹ : ℝ) ^ (m + 1) < r := by rw [hm_succ]; exact hn₁_lt
    have hr_le_m : r ≤ (2⁻¹ : ℝ) ^ m := by
      have hmin := Nat.find_min hex_m (show m < n₁ by omega)
      push Not at hmin
      exact hmin
    have hball_m : μ_z (Metric.closedBall x (r_seq m)) ≤
        ENNReal.ofReal ((r_seq m) ^ (t_seq j)) := by
      have hmul := hM₀ m hm_ge
      have hpos_f : (0 : ℝ≥0∞) < ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * t_seq j)) :=
        ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)
      have hinv_eq : (ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * t_seq j)))⁻¹ =
          ENNReal.ofReal ((r_seq m) ^ (t_seq j)) := by
        rw [← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos (by norm_num) _)]
        congr 1
        dsimp [r_seq]
        rw [inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_natCast (2 : ℝ) m,
          ← Real.rpow_mul (by norm_num)]
      calc μ_z (Metric.closedBall x (r_seq m))
          = (ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * t_seq j)))⁻¹ *
              (ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * t_seq j)) *
                μ_z (Metric.closedBall x (r_seq m))) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel (ne_of_gt hpos_f) ENNReal.ofReal_ne_top, one_mul]
        _ ≤ (ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * t_seq j)))⁻¹ * 1 := by gcongr
        _ = ENNReal.ofReal ((r_seq m) ^ (t_seq j)) := by rw [mul_one, hinv_eq]
    calc μ_z (Metric.closedBall x r)
        ≤ μ_z (Metric.closedBall x (r_seq m)) :=
          measure_mono (Metric.closedBall_subset_closedBall hr_le_m)
      _ ≤ ENNReal.ofReal ((r_seq m) ^ (t_seq j)) := hball_m
      _ ≤ ENNReal.ofReal (r ^ t) := by
          apply ENNReal.ofReal_le_ofReal
          have hrm_le : r_seq m ≤ 2 * r := by
            dsimp [r_seq]
            have : (2⁻¹ : ℝ) ^ (m + 1) = (2⁻¹ : ℝ) ^ m * 2⁻¹ := pow_succ _ _
            linarith
          have hstep_r : (r_seq m) ^ (t_seq j) ≤ (2 * r) ^ (t_seq j) :=
            Real.rpow_le_rpow (le_of_lt (hr_pos m)) hrm_le (ht_nonneg j)
          have h2r_le : (2 * r) ^ (t_seq j) ≤ r ^ t := by
            rw [Real.mul_rpow (by norm_num) (le_of_lt hr0)]
            have hdiff_pos : 0 < t_seq j - t := by linarith
            have hr_pow_le : (2 : ℝ) ^ (t_seq j) * r ^ (t_seq j - t) ≤ 1 := by
              have h1 : r ^ (t_seq j - t) ≤ r₁ ^ (t_seq j - t) :=
                Real.rpow_le_rpow (le_of_lt hr0) hr_le_r₁ (le_of_lt hdiff_pos)
              have h2 : r₁ ^ (t_seq j - t) = (2 : ℝ) ^ (-(t_seq j)) := by
                dsimp [r₁]
                rw [← Real.rpow_mul (by norm_num)]
                congr 1
                field_simp [ne_of_gt hdiff_pos]
              rw [h2] at h1
              calc (2 : ℝ) ^ (t_seq j) * r ^ (t_seq j - t)
                  ≤ (2 : ℝ) ^ (t_seq j) * (2 : ℝ) ^ (-(t_seq j)) := by gcongr
                _ = (2 : ℝ) ^ (t_seq j + -(t_seq j)) := (Real.rpow_add (by norm_num) _ _).symm
                _ = 1 := by simp
            calc (2 : ℝ) ^ (t_seq j) * r ^ (t_seq j)
                = ((2 : ℝ) ^ (t_seq j) * r ^ (t_seq j - t)) * r ^ t := by
                  rw [mul_assoc, ← Real.rpow_add hr0]; congr 2; ring
              _ ≤ 1 * r ^ t := by gcongr
              _ = r ^ t := one_mul _
          exact hstep_r.trans h2r_le
  exact hdim_S'.trans (dimH_mono fun x hx => ⟨hx.1.1, hx.2⟩)

end NullAffineSections
end
