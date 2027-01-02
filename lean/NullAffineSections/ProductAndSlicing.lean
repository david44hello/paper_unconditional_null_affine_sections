-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullAffineSections.MeasureGMT
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Data.Nat.Log

@[expose] public section

namespace NullAffineSections

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

/-- Split `Euc (a + b)` into `(Euc a, Euc b)` via `finSumFinEquiv`. -/
noncomputable def projLeft (a b : ℕ) : Euc (a + b) →ₗ[ℝ] Euc a where
  toFun x := WithLp.toLp 2 (fun i : Fin a => x (Fin.castAdd b i))
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp

/-- Project `Euc (a + b)` onto its last `b` coordinates. -/
noncomputable def projRight (a b : ℕ) : Euc (a + b) →ₗ[ℝ] Euc b where
  toFun x := WithLp.toLp 2 (fun j : Fin b => x (Fin.natAdd a j))
  map_add' _ _ := by ext j; simp
  map_smul' _ _ := by ext j; simp

/-- Combine `(x, y) ∈ Euc a × Euc b` into `Euc (a + b)`. -/
noncomputable def joinVec (a b : ℕ) (x : Euc a) (y : Euc b) : Euc (a + b) :=
  WithLp.toLp 2 (Fin.addCases (fun i => x i) (fun j => y j))

lemma projLeft_joinVec (a b : ℕ) (x : Euc a) (y : Euc b) :
    projLeft a b (joinVec a b x y) = x := by
  ext i; simp [projLeft, joinVec]

lemma projRight_joinVec (a b : ℕ) (x : Euc a) (y : Euc b) :
    projRight a b (joinVec a b x y) = y := by
  ext j; simp [projRight, joinVec]

lemma joinVec_proj (a b : ℕ) (z : Euc (a + b)) :
    joinVec a b (projLeft a b z) (projRight a b z) = z := by
  ext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp [joinVec, projLeft]
  · simp [joinVec, projRight]

lemma norm_sq_joinVec (a b : ℕ) (x : Euc a) (y : Euc b) :
    ‖joinVec a b x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_; simp [joinVec]
  · refine Finset.sum_congr rfl fun j _ => ?_; simp [joinVec]

lemma dist_sq_eq_proj (a b : ℕ) (z₁ z₂ : Euc (a + b)) :
    dist z₁ z₂ ^ 2 = dist (projLeft a b z₁) (projLeft a b z₂) ^ 2 +
      dist (projRight a b z₁) (projRight a b z₂) ^ 2 := by
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
  have h1 : z₁ - z₂ = joinVec a b (projLeft a b z₁ - projLeft a b z₂)
      (projRight a b z₁ - projRight a b z₂) := by
    rw [← map_sub, ← map_sub, joinVec_proj]
  rw [h1, norm_sq_joinVec]

lemma lipschitzWith_projLeft (a b : ℕ) : LipschitzWith 1 (projLeft a b) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ => ?_
  rw [NNReal.coe_one, one_mul]
  have h := dist_sq_eq_proj a b z₁ z₂
  have h2 : dist (projLeft a b z₁) (projLeft a b z₂) ^ 2 ≤ dist z₁ z₂ ^ 2 := by
    nlinarith [sq_nonneg (dist (projRight a b z₁) (projRight a b z₂))]
  nlinarith [dist_nonneg (x := projLeft a b z₁) (y := projLeft a b z₂),
    dist_nonneg (x := z₁) (y := z₂)]

lemma lipschitzWith_projRight (a b : ℕ) : LipschitzWith 1 (projRight a b) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ => ?_
  rw [NNReal.coe_one, one_mul]
  have h := dist_sq_eq_proj a b z₁ z₂
  have h2 : dist (projRight a b z₁) (projRight a b z₂) ^ 2 ≤ dist z₁ z₂ ^ 2 := by
    nlinarith [sq_nonneg (dist (projLeft a b z₁) (projLeft a b z₂))]
  nlinarith [dist_nonneg (x := projRight a b z₁) (y := projRight a b z₂),
    dist_nonneg (x := z₁) (y := z₂)]

/-- Zero-padding isometric embedding `x ↦ (x, 0)` from `ℝᵃ` into `ℝ^{a+b}`. -/
noncomputable def embedLeft (a b : ℕ) : Euc a →ₗᵢ[ℝ] Euc (a + b) where
  toLinearMap :=
    { toFun := fun x => joinVec a b x 0
      map_add' := fun x y => by
        ext k; refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp [joinVec]
      map_smul' := fun c x => by
        ext k; refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp [joinVec] }
  norm_map' := fun x => by
    change ‖joinVec a b x (0 : Euc b)‖ = ‖x‖
    have hsq : ‖joinVec a b x (0 : Euc b)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sq_joinVec]; simp
    nlinarith [norm_nonneg (joinVec a b x (0 : Euc b)), norm_nonneg x]

/-- The unit cube `[0, 1]^ℓ ⊆ ℝ^ℓ`. -/
def unitCube (ℓ : ℕ) : Set (Euc ℓ) :=
  {y : Euc ℓ | ∀ i : Fin ℓ, y i ∈ Set.Icc (0 : ℝ) 1}

lemma isCompact_unitCube (ℓ : ℕ) : IsCompact (unitCube ℓ) := by
  have hpi : IsCompact (Set.pi Set.univ (fun _ : Fin ℓ => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hcont : Continuous (fun y : Fin ℓ → ℝ => (WithLp.toLp 2 y : Euc ℓ)) :=
    (EuclideanSpace.equiv (Fin ℓ) ℝ).symm.continuous
  have hEq : unitCube ℓ = (fun y : Fin ℓ → ℝ => (WithLp.toLp 2 y : Euc ℓ)) ''
      Set.pi Set.univ (fun _ : Fin ℓ => Set.Icc (0 : ℝ) 1) := by
    ext z
    simp only [unitCube, Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro hz; exact ⟨z.ofLp, hz, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact hy
  rw [hEq]
  exact hpi.image hcont

/-- Product of `K ⊆ ℝᵃ` with the unit cube `[0, 1]^ℓ` inside `ℝ^{a+ℓ}`. -/
def prodCube (a ℓ : ℕ) (K : Set (Euc a)) : Set (Euc (a + ℓ)) :=
  {z : Euc (a + ℓ) | projLeft a ℓ z ∈ K ∧ projRight a ℓ z ∈ unitCube ℓ}

/-- Continuous homeomorphism `Euc (a + b) ≃ₜ Euc a × Euc b`. -/
noncomputable def splitHomeo (a b : ℕ) : Euc (a + b) ≃ₜ Euc a × Euc b where
  toFun z := (projLeft a b z, projRight a b z)
  invFun p := joinVec a b p.1 p.2
  left_inv z := joinVec_proj a b z
  right_inv p := Prod.ext (projLeft_joinVec a b p.1 p.2) (projRight_joinVec a b p.1 p.2)
  continuous_toFun := (lipschitzWith_projLeft a b).continuous.prodMk
    (lipschitzWith_projRight a b).continuous
  continuous_invFun := by
    have hcont : Continuous (fun p : Euc a × Euc b =>
        (WithLp.toLp 2 (Fin.addCases (fun i => p.1 i) (fun j => p.2 j)) : Euc (a + b))) := by
      refine (EuclideanSpace.equiv (Fin (a + b)) ℝ).symm.continuous.comp ?_
      refine continuous_pi fun k => ?_
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · simp only [Fin.addCases_left]
        exact (EuclideanSpace.proj i).continuous.comp continuous_fst
      · simp only [Fin.addCases_right]
        exact (EuclideanSpace.proj j).continuous.comp continuous_snd
    exact hcont

lemma isCompact_prodCube {a ℓ : ℕ} {K : Set (Euc a)} (hK : IsCompact K) :
    IsCompact (prodCube a ℓ K) := by
  have hEq : prodCube a ℓ K = (splitHomeo a ℓ).symm '' (K ×ˢ unitCube ℓ) := by
    ext z
    simp only [prodCube, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Prod.exists, splitHomeo]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨projLeft a ℓ z, projRight a ℓ z, ⟨h1, h2⟩, joinVec_proj a ℓ z⟩
    · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩
      exact ⟨by simpa [projLeft_joinVec] using hx, by simpa [projRight_joinVec] using hy⟩
  rw [hEq]
  exact (hK.prod (isCompact_unitCube ℓ)).image (splitHomeo a ℓ).symm.continuous

/-- Covering the unit cube `[0, 1]^ℓ` by `m^ℓ` closed balls of radius `√ℓ / m`. -/
lemma exists_unitCube_ball_cover (ℓ m : ℕ) (hm : 0 < m) :
    ∃ s : Finset (Euc ℓ), s.card ≤ m ^ ℓ ∧
      unitCube ℓ ⊆ ⋃ c ∈ s, Metric.closedBall c (Real.sqrt (ℓ : ℝ) / (m : ℝ)) := by
  let center : (Fin ℓ → Fin m) → Euc ℓ := fun f =>
    WithLp.toLp 2 (fun i => (((f i : ℕ) : ℝ) + 1 / 2) / (m : ℝ))
  let s : Finset (Euc ℓ) := Finset.univ.image center
  refine ⟨s, ?_, ?_⟩
  · calc s.card ≤ (Finset.univ : Finset (Fin ℓ → Fin m)).card := Finset.card_image_le
      _ = m ^ ℓ := by simp
  · intro y hy
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hcoord : ∀ i : Fin ℓ, ∃ k : Fin m,
        |y i - (((k : ℕ) : ℝ) + 1 / 2) / (m : ℝ)| ≤ 1 / (m : ℝ) := by
      intro i
      have hy0 : 0 ≤ y i := (hy i).1
      have hy1 : y i ≤ 1 := (hy i).2
      let n₀ : ℕ := min (m - 1) ⌊y i * (m : ℝ)⌋₊
      have hn₀_lt : n₀ < m := by omega
      refine ⟨⟨n₀, hn₀_lt⟩, ?_⟩
      have hlo : (n₀ : ℝ) ≤ y i * (m : ℝ) := by
        calc (n₀ : ℝ) ≤ (⌊y i * (m : ℝ)⌋₊ : ℝ) := by exact_mod_cast Nat.min_le_right _ _
          _ ≤ y i * (m : ℝ) := Nat.floor_le (by positivity)
      have hhi : y i * (m : ℝ) ≤ (n₀ : ℝ) + 1 := by
        by_cases hcmp : ⌊y i * (m : ℝ)⌋₊ ≤ m - 1
        · have : n₀ = ⌊y i * (m : ℝ)⌋₊ := Nat.min_eq_right hcmp
          rw [this]
          exact le_of_lt (Nat.lt_floor_add_one _)
        · have : n₀ = m - 1 := Nat.min_eq_left (by omega)
          rw [this]
          have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
            have : (m - 1 : ℕ) + 1 = m := Nat.sub_add_cancel hm
            exact_mod_cast this
          rw [hm1]
          nlinarith
      rw [abs_le]
      have h1 : -1 ≤ y i * (m : ℝ) - ((n₀ : ℝ) + 1 / 2) := by linarith
      have h2 : y i * (m : ℝ) - ((n₀ : ℝ) + 1 / 2) ≤ 1 := by linarith
      have hdiv : y i - ((n₀ : ℝ) + 1 / 2) / (m : ℝ) =
          (y i * (m : ℝ) - ((n₀ : ℝ) + 1 / 2)) / (m : ℝ) := by
        field_simp [ne_of_gt hm_pos]
      rw [hdiv]
      constructor
      · rw [← neg_div]; exact div_le_div_of_nonneg_right h1 (le_of_lt hm_pos)
      · exact div_le_div_of_nonneg_right h2 (le_of_lt hm_pos)
    choose f hf using hcoord
    refine Set.mem_biUnion (Finset.mem_image_of_mem center (Finset.mem_univ f)) ?_
    rw [Metric.mem_closedBall, EuclideanSpace.dist_eq]
    have hsum : ∑ i : Fin ℓ, dist (y i) (center f i) ^ 2 ≤ (ℓ : ℝ) / (m : ℝ) ^ 2 := by
      calc ∑ i : Fin ℓ, dist (y i) (center f i) ^ 2
          ≤ ∑ _i : Fin ℓ, (1 / (m : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [Real.dist_eq]
            have hfi := hf i
            have habs : 0 ≤ |y i - (((f i : ℕ) : ℝ) + 1 / 2) / (m : ℝ)| := abs_nonneg _
            have hcen : center f i = (((f i : ℕ) : ℝ) + 1 / 2) / (m : ℝ) := rfl
            rw [hcen]
            nlinarith
        _ = (ℓ : ℝ) / (m : ℝ) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    calc Real.sqrt (∑ i : Fin ℓ, dist (y i) (center f i) ^ 2)
        ≤ Real.sqrt ((ℓ : ℝ) / (m : ℝ) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt (ℓ : ℝ) / (m : ℝ) := by
          rw [Real.sqrt_div (Nat.cast_nonneg ℓ), Real.sqrt_sq (le_of_lt hm_pos)]

/-- Product with the unit cube `[0, 1]^ℓ` raises Hausdorff dimension by at most `ℓ`. -/
theorem dimH_prodCube_le (a ℓ : ℕ) (K : Set (Euc a)) :
    dimH (prodCube a ℓ K) ≤ dimH K + (ℓ : ℝ≥0∞) := by
  by_cases htop : dimH K = ⊤
  · simp [htop]
  · -- Show for every d > dimH K (with d : ℝ≥0), μH[d + ℓ] (prodCube a ℓ K) = 0
    refine dimH_le fun d' hd' => ?_
    by_contra hnot
    push Not at hnot
    have hlt_real : (dimH K).toReal + (ℓ : ℝ) < (d' : ℝ) := by
      have h1 : dimH K + (ℓ : ℝ≥0∞) = ENNReal.ofReal ((dimH K).toReal + (ℓ : ℝ)) := by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (Nat.cast_nonneg ℓ),
          ENNReal.ofReal_toReal htop, ENNReal.ofReal_natCast]
      rw [h1] at hnot
      have h2 := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top ENNReal.coe_ne_top).mpr hnot
      rwa [ENNReal.toReal_ofReal (by positivity), ENNReal.coe_toReal] at h2
    set d_real : ℝ := (d' : ℝ) - (ℓ : ℝ)
    have hd_pos : 0 ≤ d_real := by linarith [ENNReal.toReal_nonneg (a := dimH K)]
    set d : ℝ≥0 := ⟨d_real, hd_pos⟩
    have hdimK_lt : dimH K < (d : ℝ≥0∞) := by
      rw [← ENNReal.toReal_lt_toReal htop ENNReal.coe_ne_top]
      change (dimH K).toReal < d_real
      linarith
    have hμ0 : μH[(d : ℝ)] K = 0 := hausdorffMeasure_of_dimH_lt hdimK_lt
    -- Show μH[d'] (prodCube a ℓ K) = 0, contradicting hd' : μH[d'] = ⊤
    have hzero : μH[(d' : ℝ)] (prodCube a ℓ K) = 0 := by
      -- For every n : ℕ, find cover of K of mesh ≤ 1/(n+1) with ∑ diam^d < 1/(n+1)
      have hstep : ∀ n : ℕ, ∃ (t : ℕ → Set (Euc a)),
          K ⊆ ⋃ i, t i ∧
          (∀ i, Metric.ediam (t i) ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1))) ∧
          (∑' i, ⨆ _ : (t i).Nonempty, Metric.ediam (t i) ^ (d : ℝ)) <
            ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
        intro n
        have hr_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
          ENNReal.ofReal_pos.mpr (by positivity)
        have hinf0 : (⨅ (t : ℕ → Set (Euc a)) (_ : K ⊆ ⋃ i, t i)
            (_ : ∀ i, Metric.ediam (t i) ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1))),
            ∑' i, ⨆ _ : (t i).Nonempty, Metric.ediam (t i) ^ (d : ℝ)) = 0 := by
          have hle : (⨅ (t : ℕ → Set (Euc a)) (_ : K ⊆ ⋃ i, t i)
              (_ : ∀ i, Metric.ediam (t i) ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1))),
              ∑' i, ⨆ _ : (t i).Nonempty, Metric.ediam (t i) ^ (d : ℝ)) ≤ μH[(d : ℝ)] K := by
            rw [Measure.hausdorffMeasure_apply]
            exact le_iSup₂_of_le (ENNReal.ofReal (1 / ((n : ℝ) + 1))) hr_pos le_rfl
          exact le_antisymm (hle.trans hμ0.le) bot_le
        have hlt := hr_pos
        rw [← hinf0] at hlt
        obtain ⟨t, ht_cov, ht_diam, ht_sum⟩ := by simpa only [iInf_lt_iff] using hlt
        exact ⟨t, ht_cov, ht_diam, ht_sum⟩
      choose t ht_cov ht_diam ht_sum using hstep
      -- For each (n, i), choose integer m(n,i) and cover unitCube ℓ by ≤ m^ℓ balls of rad √ℓ/m
      let m_of : ℕ → ℕ → ℕ := fun n i =>
        max 1 (Nat.ceil (2 * Real.sqrt (ℓ : ℝ) /
          max (Metric.ediam (t n i)).toReal (1 / ((n : ℝ) + 1) / (2 : ℝ) ^ (i + 1))))
      have hm_pos : ∀ n i, 0 < m_of n i := fun n i => lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hcube_cov : ∀ n i, ∃ s : Finset (Euc ℓ), s.card ≤ (m_of n i) ^ ℓ ∧
          unitCube ℓ ⊆ ⋃ c ∈ s, Metric.closedBall c (Real.sqrt (ℓ : ℝ) / (m_of n i : ℝ)) :=
        fun n i => exists_unitCube_ball_cover ℓ (m_of n i) (hm_pos n i)
      choose sc hsc_card hsc_cov using hcube_cov
      classical
      -- Form countable cover of prodCube a ℓ K indexed by Σ i : ℕ, sc n i
      let sets : ∀ n : ℕ, (Σ i : ℕ, {c : Euc ℓ // c ∈ sc n i}) → Set (Euc (a + ℓ)) :=
        fun n p =>
          if (t n p.1).Nonempty then
            {z | projLeft a ℓ z ∈ t n p.1 ∧
              projRight a ℓ z ∈ Metric.closedBall p.2.1 (Real.sqrt (ℓ : ℝ) / (m_of n p.1 : ℝ))}
          else ∅
      -- Bound ediam of each product piece
      have hdiam_piece : ∀ n (p : Σ i : ℕ, {c : Euc ℓ // c ∈ sc n i}),
          Metric.ediam (sets n p) ≤
            ENNReal.ofReal (2 * max (Metric.ediam (t n p.1)).toReal
              (1 / ((n : ℝ) + 1) / (2 : ℝ) ^ (p.1 + 1))) := by
        intro n p
        dsimp [sets]
        split_ifs with hne
        · set δ := max (Metric.ediam (t n p.1)).toReal (1 / ((n : ℝ) + 1) / (2 : ℝ) ^ (p.1 + 1))
          have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
          have hrad : Real.sqrt (ℓ : ℝ) / (m_of n p.1 : ℝ) ≤ δ / 2 := by
            by_cases hℓ0 : ℓ = 0
            · subst hℓ0; simp; linarith
            · have hceil : 2 * Real.sqrt (ℓ : ℝ) / δ ≤ (m_of n p.1 : ℝ) := by
                calc 2 * Real.sqrt (ℓ : ℝ) / δ
                    ≤ (Nat.ceil (2 * Real.sqrt (ℓ : ℝ) / δ) : ℝ) := Nat.le_ceil _
                  _ ≤ (m_of n p.1 : ℝ) := by exact_mod_cast le_max_right 1 _
              have hm_rpos : (0 : ℝ) < (m_of n p.1 : ℝ) := Nat.cast_pos.mpr (hm_pos n p.1)
              rw [div_le_iff₀ hm_rpos]
              have := (div_le_iff₀ hδ_pos).mp hceil
              linarith
          refine Metric.ediam_le_of_forall_dist_le fun z₁ hz₁ z₂ hz₂ => ?_
          have h1 : dist (projLeft a ℓ z₁) (projLeft a ℓ z₂) ≤ δ := by
            have hne_top : Metric.ediam (t n p.1) ≠ ⊤ :=
              ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ht_diam n p.1)
            have hed : edist (projLeft a ℓ z₁) (projLeft a ℓ z₂) ≤ Metric.ediam (t n p.1) :=
              Metric.edist_le_ediam_of_mem hz₁.1 hz₂.1
            have hto := ENNReal.toReal_mono hne_top hed
            rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg] at hto
            exact hto.trans (le_max_left _ _)
          have h2 : dist (projRight a ℓ z₁) (projRight a ℓ z₂) ≤ δ := by
            have hr1 : dist (projRight a ℓ z₁) p.2.1 ≤ δ / 2 :=
              (Metric.mem_closedBall.mp hz₁.2).trans hrad
            have hr2 : dist (projRight a ℓ z₂) p.2.1 ≤ δ / 2 :=
              (Metric.mem_closedBall.mp hz₂.2).trans hrad
            calc dist (projRight a ℓ z₁) (projRight a ℓ z₂)
                ≤ dist (projRight a ℓ z₁) p.2.1 + dist p.2.1 (projRight a ℓ z₂) :=
                  dist_triangle _ _ _
              _ = dist (projRight a ℓ z₁) p.2.1 + dist (projRight a ℓ z₂) p.2.1 := by
                  rw [dist_comm p.2.1]
              _ ≤ δ / 2 + δ / 2 := add_le_add hr1 hr2
              _ = δ := by ring
          have hsq : dist z₁ z₂ ^ 2 ≤ (2 * δ) ^ 2 := by
            rw [dist_sq_eq_proj]
            nlinarith [dist_nonneg (x := projLeft a ℓ z₁) (y := projLeft a ℓ z₂),
              dist_nonneg (x := projRight a ℓ z₁) (y := projRight a ℓ z₂)]
          nlinarith [dist_nonneg (x := z₁) (y := z₂)]
        · simp
      -- Apply hausdorffMeasure_le_liminf_tsum
      let r_seq : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (2 / ((n : ℝ) + 1))
      have hr_tendsto : Tendsto r_seq atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
        have h1 : Tendsto (fun p : ℕ => (1 : ℝ) / ((p : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h1.const_mul 2
      have hbound := Measure.hausdorffMeasure_le_liminf_tsum (d' : ℝ) (prodCube a ℓ K)
        r_seq hr_tendsto sets
        (Eventually.of_forall fun n p => by
          refine (hdiam_piece n p).trans (ENNReal.ofReal_le_ofReal ?_)
          have hle1 : (Metric.ediam (t n p.1)).toReal ≤ 1 / ((n : ℝ) + 1) := by
            have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (ht_diam n p.1)
            rwa [ENNReal.toReal_ofReal (by positivity)] at this
          have hle2 : 1 / ((n : ℝ) + 1) / (2 : ℝ) ^ (p.1 + 1) ≤ 1 / ((n : ℝ) + 1) := by
            have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (p.1 + 1) := one_le_pow₀ (by norm_num)
            exact div_le_self (by positivity) hpow
          have hmax : max (Metric.ediam (t n p.1)).toReal
              (1 / ((n : ℝ) + 1) / (2 : ℝ) ^ (p.1 + 1)) ≤ 1 / ((n : ℝ) + 1) :=
            max_le hle1 hle2
          linarith [show (2 : ℝ) * (1 / ((n : ℝ) + 1)) = 2 / ((n : ℝ) + 1) by ring])
        (Eventually.of_forall fun n => by
          intro z hz
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (ht_cov n hz.1)
          have hcov := hsc_cov n i hz.2
          simp only [Set.mem_iUnion, exists_prop] at hcov
          rcases hcov with ⟨c, hc, hzc⟩
          refine Set.mem_iUnion.mpr ⟨⟨i, ⟨c, hc⟩⟩, ?_⟩
          have hne : (t n i).Nonempty := ⟨projLeft a ℓ z, hi⟩
          simp only [sets, hne, ↓reduceIte, Set.mem_ofPred_eq]
          exact ⟨hi, hzc⟩)
      -- Bound the tsum at scale n by C_const * (1/(n+1) + (1/(n+1))^d * G) → 0
      have hd_strict : 0 < (d : ℝ) := by
        have : 0 ≤ (dimH K).toReal := ENNReal.toReal_nonneg
        change 0 < (d' : ℝ) - (ℓ : ℝ)
        linarith
      set ρ : ℝ := (1 / 2 : ℝ) ^ (d : ℝ)
      have hρ_pos : 0 < ρ := by positivity
      have hρ_lt1 : ρ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hd_strict
      set G : ℝ := (1 - ρ)⁻¹
      have hG_pos : 0 < G := inv_pos.mpr (by linarith)
      set C_const : ℝ := (2 : ℝ) ^ (d' : ℝ) * (2 * Real.sqrt (ℓ : ℝ) + 2) ^ ℓ
      have hC_nn : 0 ≤ C_const := by positivity
      have htsum_n : ∀ n : ℕ,
          (∑' p : Σ i : ℕ, {c : Euc ℓ // c ∈ sc n i}, Metric.ediam (sets n p) ^ (d' : ℝ)) ≤
            ENNReal.ofReal C_const *
              (ENNReal.ofReal (1 / ((n : ℝ) + 1)) +
                ENNReal.ofReal ((1 / ((n : ℝ) + 1)) ^ (d : ℝ)) * ENNReal.ofReal G) := by
        intro n
        rw [tsum_sigma']
        have hinner : ∀ i : ℕ,
            (∑' c : {c : Euc ℓ // c ∈ sc n i}, Metric.ediam (sets n ⟨i, c⟩) ^ (d' : ℝ)) ≤
              ENNReal.ofReal C_const *
                ((⨆ _ : (t n i).Nonempty, Metric.ediam (t n i) ^ (d : ℝ)) +
                  ENNReal.ofReal ((1 / ((n : ℝ) + 1) / (2 : ℝ) ^ (i + 1)) ^ (d : ℝ))) := by
          intro i
          by_cases hne : (t n i).Nonempty
          · rw [tsum_fintype]
            set δ := max (Metric.ediam (t n i)).toReal (1 / ((n : ℝ) + 1) / (2 : ℝ) ^ (i + 1))
            have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
            have hδ_le1 : δ ≤ 1 := by
              have h1 : (Metric.ediam (t n i)).toReal ≤ 1 / ((n : ℝ) + 1) := by
                have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (ht_diam n i)
                rwa [ENNReal.toReal_ofReal (by positivity)] at this
              have h2 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
                rw [div_le_one (by positivity)]; linarith
              have h3 : 1 / ((n : ℝ) + 1) / (2 : ℝ) ^ (i + 1) ≤ 1 / ((n : ℝ) + 1) :=
                div_le_self (by positivity) (one_le_pow₀ (by norm_num))
              exact max_le (h1.trans h2) (h3.trans h2)
            have hm_le : (m_of n i : ℝ) ≤ (2 * Real.sqrt (ℓ : ℝ) + 2) / δ := by
              have h1 : (1 : ℝ) ≤ (2 * Real.sqrt (ℓ : ℝ) + 2) / δ := by
                rw [one_le_div hδ_pos]
                have : 0 ≤ Real.sqrt (ℓ : ℝ) := Real.sqrt_nonneg _
                linarith
              have h2 : (Nat.ceil (2 * Real.sqrt (ℓ : ℝ) / δ) : ℝ) ≤
                  (2 * Real.sqrt (ℓ : ℝ) + 2) / δ := by
                have hlt := Nat.ceil_lt_add_one (show 0 ≤ 2 * Real.sqrt (ℓ : ℝ) / δ by positivity)
                have hadd : 2 * Real.sqrt (ℓ : ℝ) / δ + 1 ≤ (2 * Real.sqrt (ℓ : ℝ) + 2) / δ := by
                  rw [le_div_iff₀ hδ_pos, add_mul, div_mul_cancel₀ _ (ne_of_gt hδ_pos)]
                  linarith
                linarith
              show ((max 1 (Nat.ceil (2 * Real.sqrt (ℓ : ℝ) / δ)) : ℕ) : ℝ) ≤ _
              rw [Nat.cast_max, Nat.cast_one]
              exact max_le h1 h2
            have hterm : ∀ c : {c : Euc ℓ // c ∈ sc n i},
                Metric.ediam (sets n ⟨i, c⟩) ^ (d' : ℝ) ≤ ENNReal.ofReal ((2 * δ) ^ (d' : ℝ)) := by
              intro c
              calc Metric.ediam (sets n ⟨i, c⟩) ^ (d' : ℝ)
                  ≤ ENNReal.ofReal (2 * δ) ^ (d' : ℝ) :=
                    ENNReal.rpow_le_rpow (hdiam_piece n ⟨i, c⟩) d'.2
                _ = ENNReal.ofReal ((2 * δ) ^ (d' : ℝ)) :=
                    ENNReal.ofReal_rpow_of_nonneg (by positivity) d'.2
            calc ∑ c : {c : Euc ℓ // c ∈ sc n i}, Metric.ediam (sets n ⟨i, c⟩) ^ (d' : ℝ)
                ≤ ∑ _c : {c : Euc ℓ // c ∈ sc n i}, ENNReal.ofReal ((2 * δ) ^ (d' : ℝ)) :=
                  Finset.sum_le_sum fun c _ => hterm c
              _ = ((sc n i).card : ℝ≥0∞) * ENNReal.ofReal ((2 * δ) ^ (d' : ℝ)) := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
              _ ≤ ((m_of n i ^ ℓ : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((2 * δ) ^ (d' : ℝ)) := by
                  gcongr
                  exact_mod_cast hsc_card n i
              _ = ENNReal.ofReal ((m_of n i : ℝ) ^ ℓ * (2 * δ) ^ (d' : ℝ)) := by
                  rw [← ENNReal.ofReal_natCast, Nat.cast_pow, ENNReal.ofReal_mul (by positivity)]
              _ ≤ ENNReal.ofReal (C_const * δ ^ (d : ℝ)) := by
                  apply ENNReal.ofReal_le_ofReal
                  have hpow_m : (m_of n i : ℝ) ^ ℓ ≤ ((2 * Real.sqrt (ℓ : ℝ) + 2) / δ) ^ ℓ :=
                    pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le ℓ
                  have hd'_eq : (d' : ℝ) = (d : ℝ) + (ℓ : ℝ) := by
                    change (d' : ℝ) = ((d' : ℝ) - (ℓ : ℝ)) + (ℓ : ℝ); ring
                  calc (m_of n i : ℝ) ^ ℓ * (2 * δ) ^ (d' : ℝ)
                      ≤ ((2 * Real.sqrt (ℓ : ℝ) + 2) / δ) ^ ℓ * (2 * δ) ^ (d' : ℝ) :=
                        mul_le_mul_of_nonneg_right hpow_m (by positivity)
                    _ = C_const * δ ^ (d : ℝ) := by
                        rw [div_pow, Real.mul_rpow (by norm_num) (le_of_lt hδ_pos),
                          hd'_eq, Real.rpow_add hδ_pos, Real.rpow_natCast]
                        have hδℓ : δ ^ ℓ ≠ 0 := pow_ne_zero ℓ (ne_of_gt hδ_pos)
                        dsimp [C_const]
                        field_simp [hδℓ]
                        rw [hd'_eq]
              _ = ENNReal.ofReal C_const * ENNReal.ofReal (δ ^ (d : ℝ)) :=
                  ENNReal.ofReal_mul hC_nn
              _ ≤ ENNReal.ofReal C_const *
                    ((⨆ _ : (t n i).Nonempty, Metric.ediam (t n i) ^ (d : ℝ)) +
                      ENNReal.ofReal ((1 / ((n : ℝ) + 1) / (2 : ℝ) ^ (i + 1)) ^ (d : ℝ))) := by
                  gcongr
                  simp only [hne, ciSup_unique]
                  rcases le_total (Metric.ediam (t n i)).toReal
                      (1 / ((n : ℝ) + 1) / (2 : ℝ) ^ (i + 1)) with hcmp | hcmp
                  · have hδ_eq : δ = 1 / ((n : ℝ) + 1) / (2 : ℝ) ^ (i + 1) := max_eq_right hcmp
                    rw [hδ_eq]
                    exact le_add_of_nonneg_left bot_le
                  · have hδ_eq : δ = (Metric.ediam (t n i)).toReal := max_eq_left hcmp
                    rw [hδ_eq]
                    have hne_top : Metric.ediam (t n i) ≠ ⊤ :=
                      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ht_diam n i)
                    have heq : ENNReal.ofReal ((Metric.ediam (t n i)).toReal ^ (d : ℝ)) =
                        Metric.ediam (t n i) ^ (d : ℝ) := by
                      rw [← ENNReal.ofReal_toReal hne_top,
                        ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
                      exact (ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg d.2).symm
                    rw [heq]
                    exact le_add_of_nonneg_right bot_le
          · have h0 : ∀ c : {c : Euc ℓ // c ∈ sc n i}, Metric.ediam (sets n ⟨i, c⟩) ^ (d' : ℝ) = 0 := by
              intro c
              have hd'_pos : 0 < (d' : ℝ) := by
                have : 0 ≤ (dimH K).toReal := ENNReal.toReal_nonneg
                have : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
                linarith
              simp [sets, hne, hd'_pos]
            simp [h0]
        calc ∑' i : ℕ, ∑' c : {c : Euc ℓ // c ∈ sc n i}, Metric.ediam (sets n ⟨i, c⟩) ^ (d' : ℝ)
            ≤ ∑' i : ℕ, ENNReal.ofReal C_const *
                ((⨆ _ : (t n i).Nonempty, Metric.ediam (t n i) ^ (d : ℝ)) +
                  ENNReal.ofReal ((1 / ((n : ℝ) + 1) / (2 : ℝ) ^ (i + 1)) ^ (d : ℝ))) :=
              tsum_le_tsum hinner
          _ = ENNReal.ofReal C_const *
                ((∑' i : ℕ, ⨆ _ : (t n i).Nonempty, Metric.ediam (t n i) ^ (d : ℝ)) +
                  ∑' i : ℕ, ENNReal.ofReal ((1 / ((n : ℝ) + 1) / (2 : ℝ) ^ (i + 1)) ^ (d : ℝ))) := by
              rw [ENNReal.tsum_mul_left, tsum_add]
          _ ≤ ENNReal.ofReal C_const *
                (ENNReal.ofReal (1 / ((n : ℝ) + 1)) +
                  ENNReal.ofReal ((1 / ((n : ℝ) + 1)) ^ (d : ℝ)) * ENNReal.ofReal G) := by
              gcongr
              · exact le_of_lt (ht_sum n)
              · have hfac : ∀ i : ℕ,
                    ENNReal.ofReal ((1 / ((n : ℝ) + 1) / (2 : ℝ) ^ (i + 1)) ^ (d : ℝ)) =
                      ENNReal.ofReal ((1 / ((n : ℝ) + 1)) ^ (d : ℝ)) *
                        ENNReal.ofReal (ρ ^ (i + 1)) := by
                  intro i
                  rw [← ENNReal.ofReal_mul (by positivity)]
                  congr 1
                  rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity)]
                  congr 1
                  have h1 : ((2 : ℝ) ^ (i + 1))⁻¹ = (1 / 2 : ℝ) ^ (i + 1) := by
                    rw [one_div_pow, one_div]
                  rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
                    mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
                simp_rw [hfac, ENNReal.tsum_mul_left]
                gcongr
                have hgeom_le : (∑' i : ℕ, ENNReal.ofReal (ρ ^ (i + 1))) ≤
                    ∑' i : ℕ, ENNReal.ofReal (ρ ^ i) := by
                  refine tsum_le_tsum fun i => ENNReal.ofReal_le_ofReal ?_
                  rw [pow_succ]
                  nlinarith [pow_nonneg (le_of_lt hρ_pos) i]
                refine hgeom_le.trans ?_
                have hsumm : Summable (fun i : ℕ => ρ ^ i) :=
                  summable_geometric_of_lt_one (le_of_lt hρ_pos) hρ_lt1
                rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => pow_nonneg (le_of_lt hρ_pos) i) hsumm,
                  tsum_geometric_of_lt_one (le_of_lt hρ_pos) hρ_lt1]
      have hrhs_zero : Tendsto (fun n : ℕ => ENNReal.ofReal C_const *
          (ENNReal.ofReal (1 / ((n : ℝ) + 1)) +
            ENNReal.ofReal ((1 / ((n : ℝ) + 1)) ^ (d : ℝ)) * ENNReal.ofReal G)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have h2 : Tendsto (fun n : ℕ => ((1 : ℝ) / ((n : ℝ) + 1)) ^ (d : ℝ)) atTop (𝓝 0) := by
          have hc : ContinuousAt (fun x : ℝ => x ^ (d : ℝ)) 0 :=
            Real.continuousAt_rpow_const 0 (d : ℝ) (Or.inr d.2)
          have hcomp := hc.tendsto.comp h1
          simpa [Function.comp_def, Real.zero_rpow (ne_of_gt hd_strict)] using hcomp
        have h1e : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
          rw [← ENNReal.ofReal_zero]
          exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
        have h2e : Tendsto (fun n : ℕ => ENNReal.ofReal ((1 / ((n : ℝ) + 1)) ^ (d : ℝ)))
            atTop (𝓝 0) := by
          rw [← ENNReal.ofReal_zero]
          exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h2
        have hmul : Tendsto (fun n : ℕ =>
            ENNReal.ofReal ((1 / ((n : ℝ) + 1)) ^ (d : ℝ)) * ENNReal.ofReal G) atTop (𝓝 0) := by
          simpa using ENNReal.Tendsto.mul_const h2e (Or.inr ENNReal.ofReal_ne_top)
        have hsum : Tendsto (fun n : ℕ =>
            ENNReal.ofReal (1 / ((n : ℝ) + 1)) +
              ENNReal.ofReal ((1 / ((n : ℝ) + 1)) ^ (d : ℝ)) * ENNReal.ofReal G) atTop (𝓝 0) := by
          simpa using h1e.add hmul
        simpa using ENNReal.Tendsto.const_mul hsum (Or.inr ENNReal.ofReal_ne_top)
      apply le_antisymm _ bot_le
      refine hbound.trans ?_
      have hle_lim : liminf (fun n : ℕ =>
            ∑' p : Σ i : ℕ, {c : Euc ℓ // c ∈ sc n i}, Metric.ediam (sets n p) ^ (d' : ℝ)) atTop ≤
          liminf (fun n : ℕ => ENNReal.ofReal C_const *
            (ENNReal.ofReal (1 / ((n : ℝ) + 1)) +
              ENNReal.ofReal ((1 / ((n : ℝ) + 1)) ^ (d : ℝ)) * ENNReal.ofReal G)) atTop :=
        liminf_le_liminf (Eventually.of_forall htsum_n) (by isBoundedDefault) (by isBoundedDefault)
      rw [hrhs_zero.liminf_eq] at hle_lim
      exact hle_lim
    rw [hzero] at hd'
    exact ENNReal.zero_ne_top hd'

/-- Product with the unit cube `[0, 1]^ℓ` raises Hausdorff dimension by at least `ℓ` for every
nonempty Borel set `E ⊆ ℝᵃ` (assuming Borel Frostman's Lemma). -/
theorem dimH_prodCube_ge (hFrost : BorelFrostmanHypothesis)
    (a ℓ : ℕ) {E : Set (Euc a)} (hE_meas : MeasurableSet E) (hE_ne : E.Nonempty) :
    dimH E + (ℓ : ℝ≥0∞) ≤ dimH (prodCube a ℓ E) := by
  have hsup : ∀ s : ℝ≥0, (s : ℝ≥0∞) < dimH E →
      (s : ℝ≥0∞) + (ℓ : ℝ≥0∞) ≤ dimH (prodCube a ℓ E) := by
    intro s hs
    have hs_ofReal : ENNReal.ofReal (s : ℝ) < dimH E := by
      rwa [ENNReal.ofReal_coe_nnreal]
    obtain ⟨μ, hμ_prob, C, hμE, hμ_ball⟩ := hFrost a E hE_meas (s : ℝ) s.2 hs_ofReal
    let ν_cube : Measure (Euc ℓ) := volume.restrict (unitCube ℓ)
    have hvol_cube_pos : 0 < volume (unitCube ℓ) := by
      let center : Euc ℓ := WithLp.toLp 2 (fun _ => (1 / 2 : ℝ))
      have hsub : Metric.ball center (1 / 4 : ℝ) ⊆ unitCube ℓ := by
        intro y hy i
        rw [Metric.mem_ball] at hy
        have hci : |y i - (1 / 2 : ℝ)| < 1 / 4 := by
          have h1 : dist (y i) (center i) ≤ dist y center := by
            rw [EuclideanSpace.dist_eq]
            have hsq : dist (y i) (center i) ^ 2 ≤ ∑ j : Fin ℓ, dist (y j) (center j) ^ 2 :=
              Finset.single_le_sum (f := fun j => dist (y j) (center j) ^ 2)
                (fun j _ => sq_nonneg _) (Finset.mem_univ i)
            calc dist (y i) (center i) = Real.sqrt (dist (y i) (center i) ^ 2) :=
                  (Real.sqrt_sq dist_nonneg).symm
              _ ≤ Real.sqrt (∑ j : Fin ℓ, dist (y j) (center j) ^ 2) := Real.sqrt_le_sqrt hsq
          have h2 : dist (y i) (center i) = |y i - (1 / 2 : ℝ)| := Real.dist_eq _ _
          linarith
        rw [abs_lt] at hci
        exact ⟨by linarith, by linarith⟩
      exact lt_of_lt_of_le (Metric.isOpen_ball.measure_pos volume ⟨center, Metric.mem_ball_self (by norm_num)⟩)
        (measure_mono hsub)
    have hvol_cube_lt_top : volume (unitCube ℓ) < ⊤ := (isCompact_unitCube ℓ).measure_lt_top
    have hfin_cube : IsFiniteMeasure ν_cube := ⟨by simpa [ν_cube] using hvol_cube_lt_top⟩
    let ρ : Measure (Euc (a + ℓ)) := (μ.prod ν_cube).map (splitHomeo a ℓ).symm
    have hρ_pos : 0 < ρ (prodCube a ℓ E) := by
      have hpre : (splitHomeo a ℓ).symm ⁻¹' (prodCube a ℓ E) = E ×ˢ unitCube ℓ := by
        ext ⟨x, y⟩
        simp [splitHomeo, prodCube, projLeft_joinVec, projRight_joinVec]
      have hprod_meas : MeasurableSet (prodCube a ℓ E) := by
        have hEq : prodCube a ℓ E = (splitHomeo a ℓ) ⁻¹' (E ×ˢ unitCube ℓ) := by
          ext z; simp [splitHomeo, prodCube]
        rw [hEq]
        exact (hE_meas.prod (isCompact_unitCube ℓ).measurableSet).preimage
          (splitHomeo a ℓ).continuous.measurable
      rw [Measure.map_apply (splitHomeo a ℓ).symm.continuous.measurable hprod_meas, hpre,
        Measure.prod_prod, hμE, Measure.restrict_apply_self, one_mul]
      exact hvol_cube_pos
    set c_ℓ : ℝ≥0∞ := volume (Metric.ball (0 : Euc ℓ) 1)
    have hc_ne_top : c_ℓ ≠ ⊤ := measure_ball_lt_top.ne
    set C' : ℝ≥0 := C * c_ℓ.toNNReal
    have hρ_ball : ∀ (z : Euc (a + ℓ)) (r : ℝ), 0 < r →
        ρ (Metric.closedBall z r) ≤ (C' : ℝ≥0∞) * ENNReal.ofReal (r ^ ((s : ℝ) + (ℓ : ℝ))) := by
      intro z r hr
      have hsub : (splitHomeo a ℓ).symm ⁻¹' Metric.closedBall z r ⊆
          Metric.closedBall (projLeft a ℓ z) r ×ˢ Metric.closedBall (projRight a ℓ z) r := by
        rintro ⟨x, y⟩ hxy
        simp only [Set.mem_preimage, Metric.mem_closedBall, splitHomeo] at hxy
        constructor
        · have h1 := (lipschitzWith_projLeft a ℓ).dist_le_mul (joinVec a ℓ x y) z
          rw [NNReal.coe_one, one_mul, projLeft_joinVec] at h1
          exact h1.trans hxy
        · have h2 := (lipschitzWith_projRight a ℓ).dist_le_mul (joinVec a ℓ x y) z
          rw [NNReal.coe_one, one_mul, projRight_joinVec] at h2
          exact h2.trans hxy
      rw [Measure.map_apply (splitHomeo a ℓ).symm.continuous.measurable
        Metric.isClosed_closedBall.measurableSet]
      calc (μ.prod ν_cube) ((splitHomeo a ℓ).symm ⁻¹' Metric.closedBall z r)
          ≤ (μ.prod ν_cube)
              (Metric.closedBall (projLeft a ℓ z) r ×ˢ Metric.closedBall (projRight a ℓ z) r) :=
            measure_mono hsub
        _ = μ (Metric.closedBall (projLeft a ℓ z) r) *
              ν_cube (Metric.closedBall (projRight a ℓ z) r) := Measure.prod_prod _ _
        _ ≤ ((C : ℝ≥0∞) * ENNReal.ofReal (r ^ (s : ℝ))) *
              volume (Metric.closedBall (projRight a ℓ z) r) := by
            gcongr
            · exact hμ_ball (projLeft a ℓ z) r hr
            · exact Measure.restrict_le_self
        _ = ((C : ℝ≥0∞) * ENNReal.ofReal (r ^ (s : ℝ))) *
              (ENNReal.ofReal (r ^ ℓ) * c_ℓ) := by
            rw [Measure.addHaar_closedBall (volume : Measure (Euc ℓ)) (projRight a ℓ z)
              (le_of_lt hr), finrank_euclideanSpace_fin]
        _ = (C' : ℝ≥0∞) * ENNReal.ofReal (r ^ ((s : ℝ) + (ℓ : ℝ))) := by
            rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hc_ne_top,
              Real.rpow_add hr, Real.rpow_natCast, ENNReal.ofReal_mul (by positivity)]
            ring
    have hdim := mass_distribution_principle (by positivity : 0 ≤ (s : ℝ) + (ℓ : ℝ))
      hρ_pos hρ_ball
    rw [ENNReal.ofReal_add (NNReal.coe_nonneg s) (Nat.cast_nonneg ℓ), ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_natCast] at hdim
    exact hdim
  by_cases hE0 : dimH E = 0
  · rw [hE0, zero_add]
    obtain ⟨x₀, hx₀⟩ := hE_ne
    have hsub : (fun y : Euc ℓ => joinVec a ℓ x₀ y) '' unitCube ℓ ⊆ prodCube a ℓ E := by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨by simpa [projLeft_joinVec] using hx₀, by simpa [projRight_joinVec] using hy⟩
    have hiso : Isometry (fun y : Euc ℓ => joinVec a ℓ x₀ y) := by
      refine Isometry.of_dist_eq fun y₁ y₂ => ?_
      have hsq := dist_sq_eq_proj a ℓ (joinVec a ℓ x₀ y₁) (joinVec a ℓ x₀ y₂)
      rw [projLeft_joinVec, projLeft_joinVec, projRight_joinVec, projRight_joinVec,
        dist_self, zero_pow two_ne_zero, zero_add] at hsq
      nlinarith [dist_nonneg (x := joinVec a ℓ x₀ y₁) (y := joinVec a ℓ x₀ y₂),
        dist_nonneg (x := y₁) (y := y₂)]
    have hcube_dim : (ℓ : ℝ≥0∞) ≤ dimH (unitCube ℓ) := by
      have hvol : 0 < volume (unitCube ℓ) := by
        let center : Euc ℓ := WithLp.toLp 2 (fun _ => (1 / 2 : ℝ))
        have hsub' : Metric.ball center (1 / 4 : ℝ) ⊆ unitCube ℓ := by
          intro y hy i
          rw [Metric.mem_ball] at hy
          have hci : |y i - (1 / 2 : ℝ)| < 1 / 4 := by
            have h1 : dist (y i) (center i) ≤ dist y center := by
              rw [EuclideanSpace.dist_eq]
              have hsq : dist (y i) (center i) ^ 2 ≤ ∑ j : Fin ℓ, dist (y j) (center j) ^ 2 :=
                Finset.single_le_sum (f := fun j => dist (y j) (center j) ^ 2)
                  (fun j _ => sq_nonneg _) (Finset.mem_univ i)
              calc dist (y i) (center i) = Real.sqrt (dist (y i) (center i) ^ 2) :=
                    (Real.sqrt_sq dist_nonneg).symm
                _ ≤ Real.sqrt (∑ j : Fin ℓ, dist (y j) (center j) ^ 2) := Real.sqrt_le_sqrt hsq
            have h2 : dist (y i) (center i) = |y i - (1 / 2 : ℝ)| := Real.dist_eq _ _
            linarith
          rw [abs_lt] at hci
          exact ⟨by linarith, by linarith⟩
        exact lt_of_lt_of_le
          (Metric.isOpen_ball.measure_pos volume ⟨center, Metric.mem_ball_self (by norm_num)⟩)
          (measure_mono hsub')
      set c_ℓ : ℝ≥0∞ := volume (Metric.ball (0 : Euc ℓ) 1)
      have hc_ne_top : c_ℓ ≠ ⊤ := measure_ball_lt_top.ne
      have hmdp := mass_distribution_principle (n := ℓ) (μ := volume) (E := unitCube ℓ)
        (s := (ℓ : ℝ)) (Nat.cast_nonneg ℓ) (C := c_ℓ.toNNReal) hvol fun y r hr => by
          rw [Measure.addHaar_closedBall (volume : Measure (Euc ℓ)) y (le_of_lt hr),
            finrank_euclideanSpace_fin, Real.rpow_natCast,
            ENNReal.coe_toNNReal hc_ne_top, mul_comm]
      rwa [ENNReal.ofReal_natCast] at hmdp
    calc (ℓ : ℝ≥0∞) ≤ dimH (unitCube ℓ) := hcube_dim
      _ = dimH ((fun y : Euc ℓ => joinVec a ℓ x₀ y) '' unitCube ℓ) := (hiso.dimH_image _).symm
      _ ≤ dimH (prodCube a ℓ E) := dimH_mono hsub
  · by_contra hnot
    push Not at hnot
    have hfin : dimH (prodCube a ℓ E) ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hnot le_top)
    have hle_or_lt : (ℓ : ℝ≥0∞) ≤ dimH (prodCube a ℓ E) := by
      have hE_pos : 0 < dimH E := pos_iff_ne_zero.mpr hE0
      obtain ⟨r, hr0, hr1⟩ := exists_between hE_pos
      have hr_ne_top : r ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hr1 le_top)
      have hbound := hsup r.toNNReal (by rwa [ENNReal.coe_toNNReal hr_ne_top])
      exact le_trans le_add_self hbound
    have hlt_sub : dimH (prodCube a ℓ E) - (ℓ : ℝ≥0∞) < dimH E := by
      rw [ENNReal.sub_lt_iff_lt_right (ENNReal.natCast_ne_top ℓ) hle_or_lt]
      exact hnot
    obtain ⟨r, hr1, hr2⟩ := exists_between hlt_sub
    have hr_ne_top : r ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hr2 le_top)
    have hbound := hsup r.toNNReal (by rwa [ENNReal.coe_toNNReal hr_ne_top])
    rw [ENNReal.coe_toNNReal hr_ne_top] at hbound
    have hstrict : dimH (prodCube a ℓ E) < r + (ℓ : ℝ≥0∞) := by
      calc dimH (prodCube a ℓ E) = (dimH (prodCube a ℓ E) - (ℓ : ℝ≥0∞)) + (ℓ : ℝ≥0∞) :=
            (tsub_add_cancel_of_le hle_or_lt).symm
        _ < r + (ℓ : ℝ≥0∞) := ENNReal.add_lt_add_right (ENNReal.natCast_ne_top ℓ) hr1
    exact not_lt_of_ge hbound hstrict

/-! ### Packing dimension properties: monotonicity, countable stability, isometries, products -/

lemma ballCoverCount_mono {n : ℕ} {A B : Set (Euc n)} (hAB : A ⊆ B) (r : ℝ) :
    ballCoverCount A r ≤ ballCoverCount B r := by
  refine le_iInf₂ fun s hs => ?_
  exact iInf₂_le s (hAB.trans hs)

lemma upperBoxDim_mono {n : ℕ} {A B : Set (Euc n)} (hAB : A ⊆ B) :
    upperBoxDim A ≤ upperBoxDim B := by
  refine le_iInf₂ fun t ht => ?_
  rcases ht with ⟨C, hC⟩
  refine iInf₂_le t ⟨C, fun r hr0 hr1 => ?_⟩
  calc ((ballCoverCount A r : ℕ∞) : ℝ≥0∞)
      ≤ ((ballCoverCount B r : ℕ∞) : ℝ≥0∞) := by exact_mod_cast ballCoverCount_mono hAB r
    _ ≤ (C : ℝ≥0∞) * ENNReal.ofReal (r ^ (-(t : ℝ))) := hC r hr0 hr1

lemma dimP_mono {n : ℕ} {A B : Set (Euc n)} (hAB : A ⊆ B) :
    dimP A ≤ dimP B := by
  refine le_iInf₂ fun f hf => ?_
  exact iInf₂_le f (hAB.trans hf)

lemma ballCoverCount_isometry_image {n m : ℕ} {f : Euc n → Euc m} (hf : Isometry f)
    (A : Set (Euc n)) (r : ℝ) :
    ballCoverCount (f '' A) r ≤ ballCoverCount A r := by
  refine le_iInf₂ fun s hs => ?_
  classical
  refine iInf₂_le (s.image f) ?_ |>.trans ?_
  · rintro _ ⟨x, hx, rfl⟩
    have := hs hx
    simp only [Set.mem_iUnion, exists_prop] at this ⊢
    rcases this with ⟨c, hcs, hxc⟩
    exact ⟨f c, Finset.mem_image_of_mem f hcs, by rwa [Metric.mem_closedBall, hf.dist_eq]⟩
  · exact_mod_cast Finset.card_image_le

lemma upperBoxDim_isometry_image {n m : ℕ} {f : Euc n → Euc m} (hf : Isometry f)
    (A : Set (Euc n)) :
    upperBoxDim (f '' A) ≤ upperBoxDim A := by
  refine le_iInf₂ fun t ⟨C, hC⟩ => ?_
  refine iInf₂_le t ⟨C, fun r hr0 hr1 => ?_⟩
  calc ((ballCoverCount (f '' A) r : ℕ∞) : ℝ≥0∞)
      ≤ ((ballCoverCount A r : ℕ∞) : ℝ≥0∞) := by
        exact_mod_cast ballCoverCount_isometry_image hf A r
    _ ≤ (C : ℝ≥0∞) * ENNReal.ofReal (r ^ (-(t : ℝ))) := hC r hr0 hr1

lemma dimP_isometry_image {n m : ℕ} {f : Euc n → Euc m} (hf : Isometry f)
    (A : Set (Euc n)) :
    dimP (f '' A) ≤ dimP A := by
  refine le_iInf₂ fun g hg => ?_
  refine (iInf₂_le (fun i => f '' g i) ?_).trans ?_
  · rw [← Set.image_iUnion]; exact Set.image_mono hg
  · exact iSup_mono fun i => upperBoxDim_isometry_image hf (g i)

lemma dimP_iUnion_le {n : ℕ} (E : ℕ → Set (Euc n)) :
    dimP (⋃ k, E k) ≤ ⨆ k, dimP (E k) := by
  by_cases htop : (⨆ k, dimP (E k)) = ⊤
  · rw [htop]; exact le_top
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    by_cases hε_top : ε = ⊤
    · simp [hε_top]
    · have hstep : ∀ k : ℕ, ∃ f : ℕ → Set (Euc n),
          E k ⊆ ⋃ i, f i ∧ (⨆ i, upperBoxDim (f i)) ≤ (⨆ j, dimP (E j)) + ε := by
        intro k
        have hlt : dimP (E k) < (⨆ j, dimP (E j)) + ε := by
          calc dimP (E k) ≤ ⨆ j, dimP (E j) := le_iSup (fun j => dimP (E j)) k
            _ < (⨆ j, dimP (E j)) + ε := ENNReal.lt_add_right htop (ne_of_gt hε)
        rw [dimP] at hlt
        obtain ⟨f, hf_cov, hf_lt⟩ := by simpa only [iInf_lt_iff] using hlt
        exact ⟨f, hf_cov, le_of_lt hf_lt⟩
      choose f hf_cov hf_bd using hstep
      let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
      refine (iInf₂_le (fun p => f (e p).1 (e p).2) ?_).trans ?_
      · intro x hx
        rcases Set.mem_iUnion.mp hx with ⟨k, hxk⟩
        rcases Set.mem_iUnion.mp (hf_cov k hxk) with ⟨i, hxi⟩
        refine Set.mem_iUnion.mpr ⟨e.symm (k, i), ?_⟩
        simpa using hxi
      · refine iSup_le fun p => ?_
        exact (le_iSup (fun i => upperBoxDim (f (e p).1 i)) (e p).2).trans (hf_bd (e p).1)

/-- Product with the unit cube `[0, 1]^ℓ` raises upper box dimension by at most `ℓ`. -/
lemma upperBoxDim_prodCube_le (a ℓ : ℕ) (E : Set (Euc a)) :
    upperBoxDim (prodCube a ℓ E) ≤ upperBoxDim E + (ℓ : ℝ≥0∞) := by
  by_cases htop : upperBoxDim E = ⊤
  · simp [htop]
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    by_cases hε_top : ε = ⊤
    · simp [hε_top]
    · have hlt : upperBoxDim E < upperBoxDim E + ε := ENNReal.lt_add_right htop (ne_of_gt hε)
      have hlt' : (⨅ (t : ℝ≥0)
          (_ : ∃ C : ℝ≥0, ∀ r : ℝ, 0 < r → r ≤ 1 →
            ((ballCoverCount E r : ℕ∞) : ℝ≥0∞) ≤ (C : ℝ≥0∞) * ENNReal.ofReal (r ^ (-(t : ℝ)))),
          (t : ℝ≥0∞)) < upperBoxDim E + ε := hlt
      obtain ⟨t, ⟨C, hC⟩, ht_lt⟩ := by simpa only [iInf_lt_iff] using hlt'
      set t' : ℝ≥0 := t + (ℓ : ℝ≥0)
      have ht'_le : (t' : ℝ≥0∞) ≤ upperBoxDim E + (ℓ : ℝ≥0∞) + ε := by
        have h1 : (t' : ℝ≥0∞) = (t : ℝ≥0∞) + (ℓ : ℝ≥0∞) := by simp [t']
        rw [h1]
        have h2 : (t : ℝ≥0∞) ≤ upperBoxDim E + ε := le_of_lt ht_lt
        calc (t : ℝ≥0∞) + (ℓ : ℝ≥0∞) ≤ (upperBoxDim E + ε) + (ℓ : ℝ≥0∞) := by gcongr
          _ = upperBoxDim E + (ℓ : ℝ≥0∞) + ε := by ac_rfl
      -- Bound ballCoverCount (prodCube a ℓ E) r for 0 < r ≤ 1
      set K_cube : ℝ := (2 * Real.sqrt (ℓ : ℝ) + 2) ^ ℓ
      set C'_real : ℝ := (C : ℝ) * (2 : ℝ) ^ (t : ℝ) * K_cube
      have hC'_nn : 0 ≤ C'_real := by positivity
      set C' : ℝ≥0 := ⟨C'_real, hC'_nn⟩
      refine (iInf₂_le t' ⟨C', fun r hr0 hr1 => ?_⟩).trans ht'_le
      have hr2_pos : 0 < r / 2 := by linarith
      have hr2_le1 : r / 2 ≤ 1 := by linarith
      have hE_bd := hC (r / 2) hr2_pos hr2_le1
      -- Extract finite cover of E at radius r / 2 of size ≤ ballCoverCount E (r/2)
      have hE_fin : ballCoverCount E (r / 2) ≠ ⊤ := by
        intro htop_c
        rw [htop_c] at hE_bd
        exact (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
          (top_unique hE_bd)
      have hE_cov : ∃ s₁ : Finset (Euc a),
          ((s₁.card : ℕ∞) : ℝ≥0∞) ≤ (C : ℝ≥0∞) * ENNReal.ofReal ((r / 2) ^ (-(t : ℝ))) ∧
          E ⊆ ⋃ x ∈ s₁, Metric.closedBall x (r / 2) := by
        -- Since ballCoverCount is an infimum of ℕ∞ values, it is attained!
        have hex_lt : ballCoverCount E (r / 2) < ((ballCoverCount E (r / 2)).toNat + 1 : ℕ∞) := by
          have := ENat.natCast_toNat hE_fin
          rw [← this]
          exact_mod_cast Nat.lt_succ_self _
        rw [ballCoverCount] at hex_lt
        obtain ⟨s₁, hs₁_cov, hs₁_lt⟩ := by simpa only [iInf_lt_iff] using hex_lt
        refine ⟨s₁, ?_, hs₁_cov⟩
        have hle_nat : s₁.card ≤ (ballCoverCount E (r / 2)).toNat := by
          have h1 : s₁.card < (ballCoverCount E (r / 2)).toNat + 1 := by exact_mod_cast hs₁_lt
          omega
        have hle_enat : (s₁.card : ℕ∞) ≤ ballCoverCount E (r / 2) := by
          rw [← ENat.natCast_toNat hE_fin]; exact_mod_cast hle_nat
        exact (by exact_mod_cast hle_enat : ((s₁.card : ℕ∞) : ℝ≥0∞) ≤ _).trans hE_bd
      obtain ⟨s₁, hs₁_card, hs₁_cov⟩ := hE_cov
      let m : ℕ := max 1 (Nat.ceil (2 * Real.sqrt (ℓ : ℝ) / r))
      have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      obtain ⟨s₂, hs₂_card, hs₂_cov⟩ := exists_unitCube_ball_cover ℓ m hm_pos
      have hm_le : (m : ℝ) ≤ (2 * Real.sqrt (ℓ : ℝ) + 2) / r := by
        have h1 : (1 : ℝ) ≤ (2 * Real.sqrt (ℓ : ℝ) + 2) / r := by
          rw [one_le_div hr0]; linarith [Real.sqrt_nonneg (ℓ : ℝ)]
        have h2 : (Nat.ceil (2 * Real.sqrt (ℓ : ℝ) / r) : ℝ) ≤ (2 * Real.sqrt (ℓ : ℝ) + 2) / r := by
          have hlt := Nat.ceil_lt_add_one (show 0 ≤ 2 * Real.sqrt (ℓ : ℝ) / r by positivity)
          have hadd : 2 * Real.sqrt (ℓ : ℝ) / r + 1 ≤ (2 * Real.sqrt (ℓ : ℝ) + 2) / r := by
            rw [le_div_iff₀ hr0, add_mul, div_mul_cancel₀ _ (ne_of_gt hr0)]; linarith
          linarith
        show ((max 1 (Nat.ceil (2 * Real.sqrt (ℓ : ℝ) / r)) : ℕ) : ℝ) ≤ _
        rw [Nat.cast_max, Nat.cast_one]
        exact max_le h1 h2
      have hrad2 : Real.sqrt (ℓ : ℝ) / (m : ℝ) ≤ r / 2 := by
        by_cases hℓ0 : ℓ = 0
        · subst hℓ0; simp; linarith
        · have hceil : 2 * Real.sqrt (ℓ : ℝ) / r ≤ (m : ℝ) :=
            (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
          have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
          rw [div_le_iff₀ hm_rpos]
          have := (div_le_iff₀ hr0).mp hceil
          linarith
      classical
      let s : Finset (Euc (a + ℓ)) := (s₁ ×ˢ s₂).image (fun p => joinVec a ℓ p.1 p.2)
      have hs_cov : prodCube a ℓ E ⊆ ⋃ z ∈ s, Metric.closedBall z r := by
        intro z hz
        have h1 := hs₁_cov hz.1
        have h2 := hs₂_cov hz.2
        simp only [Set.mem_iUnion, exists_prop] at h1 h2 ⊢
        rcases h1 with ⟨c₁, hc₁, hzc₁⟩
        rcases h2 with ⟨c₂, hc₂, hzc₂⟩
        refine ⟨joinVec a ℓ c₁ c₂,
          Finset.mem_image.mpr ⟨(c₁, c₂), Finset.mem_product.mpr ⟨hc₁, hc₂⟩, rfl⟩, ?_⟩
        rw [Metric.mem_closedBall]
        have hd1 : dist (projLeft a ℓ z) c₁ ≤ r / 2 := Metric.mem_closedBall.mp hzc₁
        have hd2 : dist (projRight a ℓ z) c₂ ≤ r / 2 := (Metric.mem_closedBall.mp hzc₂).trans hrad2
        have hsq : dist z (joinVec a ℓ c₁ c₂) ^ 2 ≤ r ^ 2 := by
          rw [dist_sq_eq_proj, projLeft_joinVec, projRight_joinVec]
          nlinarith [dist_nonneg (x := projLeft a ℓ z) (y := c₁),
            dist_nonneg (x := projRight a ℓ z) (y := c₂)]
        nlinarith [dist_nonneg (x := z) (y := joinVec a ℓ c₁ c₂)]
      have hcard : (s.card : ℝ≥0∞) ≤ (s₁.card : ℝ≥0∞) * (s₂.card : ℝ≥0∞) := by
        have h1 : s.card ≤ s₁.card * s₂.card :=
          Finset.card_image_le.trans (by rw [Finset.card_product])
        exact_mod_cast h1
      have hbc : ((ballCoverCount (prodCube a ℓ E) r : ℕ∞) : ℝ≥0∞) ≤ (s.card : ℝ≥0∞) := by
        have h1 : ballCoverCount (prodCube a ℓ E) r ≤ (s.card : ℕ∞) := iInf₂_le s hs_cov
        exact_mod_cast h1
      calc ((ballCoverCount (prodCube a ℓ E) r : ℕ∞) : ℝ≥0∞)
          ≤ (s₁.card : ℝ≥0∞) * (s₂.card : ℝ≥0∞) := hbc.trans hcard
        _ ≤ ((C : ℝ≥0∞) * ENNReal.ofReal ((r / 2) ^ (-(t : ℝ)))) *
              ((m ^ ℓ : ℕ) : ℝ≥0∞) := by
            refine mul_le_mul' (by simpa using hs₁_card) (by exact_mod_cast hs₂_card)
        _ ≤ (C' : ℝ≥0∞) * ENNReal.ofReal (r ^ (-(t' : ℝ))) := by
            rw [← ENNReal.ofReal_natCast, Nat.cast_pow, ← ENNReal.ofReal_coe_nnreal,
              ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            have hm_pow : (m : ℝ) ^ ℓ ≤ K_cube * r ^ (-(ℓ : ℝ)) := by
              calc (m : ℝ) ^ ℓ ≤ ((2 * Real.sqrt (ℓ : ℝ) + 2) / r) ^ ℓ :=
                    pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le ℓ
                _ = K_cube * r ^ (-(ℓ : ℝ)) := by
                    rw [div_pow, div_eq_mul_inv, Real.rpow_neg (le_of_lt hr0), Real.rpow_natCast]
            have hr2_pow : (r / 2) ^ (-(t : ℝ)) = (2 : ℝ) ^ (t : ℝ) * r ^ (-(t : ℝ)) := by
              rw [div_eq_mul_inv, Real.mul_rpow (le_of_lt hr0) (by norm_num)]
              have hinv : (2⁻¹ : ℝ) ^ (-(t : ℝ)) = (2 : ℝ) ^ (t : ℝ) := by
                rw [Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
              rw [hinv, mul_comm]
            have ht'_eq : -(t' : ℝ) = -(t : ℝ) + -(ℓ : ℝ) := by
              change -((t : ℝ) + (ℓ : ℝ)) = _; ring
            rw [hr2_pow, ht'_eq, Real.rpow_add hr0]
            have hle := mul_le_mul_of_nonneg_left hm_pow
              (show 0 ≤ (C : ℝ) * ((2 : ℝ) ^ (t : ℝ) * r ^ (-(t : ℝ))) by positivity)
            calc (C : ℝ) * ((2 : ℝ) ^ (t : ℝ) * r ^ (-(t : ℝ))) * (m : ℝ) ^ ℓ
                ≤ (C : ℝ) * ((2 : ℝ) ^ (t : ℝ) * r ^ (-(t : ℝ))) * (K_cube * r ^ (-(ℓ : ℝ))) := hle
              _ = C'_real * (r ^ (-(t : ℝ)) * r ^ (-(ℓ : ℝ))) := by dsimp [C'_real]; ring

/-- Product with the unit cube `[0, 1]^ℓ` raises packing dimension by at most `ℓ`. -/
theorem dimP_prodCube_le (a ℓ : ℕ) (K : Set (Euc a)) :
    dimP (prodCube a ℓ K) ≤ dimP K + (ℓ : ℝ≥0∞) := by
  by_cases htop : dimP K = ⊤
  · simp [htop]
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    by_cases hε_top : ε = ⊤
    · simp [hε_top]
    · have hlt : dimP K < dimP K + ε := ENNReal.lt_add_right htop (ne_of_gt hε)
      rw [dimP] at hlt
      obtain ⟨f, hf_cov, hf_lt⟩ := by simpa only [iInf_lt_iff] using hlt
      refine (iInf₂_le (fun i => prodCube a ℓ (f i)) ?_).trans ?_
      · intro z hz
        rcases Set.mem_iUnion.mp (hf_cov hz.1) with ⟨i, hi⟩
        exact Set.mem_iUnion.mpr ⟨i, hi, hz.2⟩
      · refine iSup_le fun i => ?_
        calc upperBoxDim (prodCube a ℓ (f i))
            ≤ upperBoxDim (f i) + (ℓ : ℝ≥0∞) := upperBoxDim_prodCube_le a ℓ (f i)
          _ ≤ (⨆ j, upperBoxDim (f j)) + (ℓ : ℝ≥0∞) := by
              gcongr; exact le_iSup (fun j => upperBoxDim (f j)) i
          _ ≤ (dimP K + ε) + (ℓ : ℝ≥0∞) := by gcongr; exact le_of_lt hf_lt
          _ = dimP K + (ℓ : ℝ≥0∞) + ε := by ac_rfl

/-! ### Slicing dimension upper bounds along coordinate projections -/

/-- Horizontal slice `{x ∈ K | projRight a ℓ x = z}` at offset `z ∈ ℝ^ℓ`. -/
def sliceAt (a ℓ : ℕ) (K : Set (Euc (a + ℓ))) (z : Euc ℓ) : Set (Euc (a + ℓ)) :=
  {x ∈ K | projRight a ℓ x = z}

/-- Marstrand slicing upper bound for Hausdorff dimension:
if `dim_H(K) ≤ d + ℓ` (`d ≥ 0`), then for Lebesgue-almost every `z ∈ ℝ^ℓ`,
`dim_H(sliceAt a ℓ K z) ≤ d`. -/
theorem ae_dimH_sliceAt_le (a ℓ : ℕ) (K : Set (Euc (a + ℓ))) {d : ℝ} (hd : 0 ≤ d)
    (hK : dimH K ≤ ENNReal.ofReal (d + (ℓ : ℝ))) :
    ∀ᵐ z ∂(volume : Measure (Euc ℓ)), dimH (sliceAt a ℓ K z) ≤ ENNReal.ofReal d := by
  -- Show for each q : ℕ, for a.e. z, μH[d + 1/(q+1)] (sliceAt a ℓ K z) = 0
  have hstep : ∀ q : ℕ, ∀ᵐ z ∂(volume : Measure (Euc ℓ)),
      μH[d + 1 / ((q : ℝ) + 1)] (sliceAt a ℓ K z) = 0 := by
    intro q
    set t : ℝ := d + 1 / ((q : ℝ) + 1)
    have ht_pos : 0 < t := by positivity
    have hK_lt : dimH K < ENNReal.ofReal (t + (ℓ : ℝ)) := by
      refine lt_of_le_of_lt hK ?_
      rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      have : (0 : ℝ) < 1 / ((q : ℝ) + 1) := by positivity
      linarith
    set tℓ : ℝ≥0 := ⟨t + (ℓ : ℝ), by positivity⟩
    have hμ0 : μH[(tℓ : ℝ)] K = 0 :=
      hausdorffMeasure_of_dimH_lt (by rwa [← ENNReal.ofReal_coe_nnreal])
    -- Choose countable covers at mesh ≤ 1/(n+1) with ∑ diam^(t+ℓ) < 1/(n+1)
    have hcov_n : ∀ n : ℕ, ∃ cov : ℕ → Set (Euc (a + ℓ)),
        K ⊆ ⋃ i, cov i ∧
        (∀ i, Metric.ediam (cov i) ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1))) ∧
        (∑' i, ⨆ _ : (cov i).Nonempty, Metric.ediam (cov i) ^ (tℓ : ℝ)) <
          ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      intro n
      have hr_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
        ENNReal.ofReal_pos.mpr (by positivity)
      have hinf0 : (⨅ (cov : ℕ → Set (Euc (a + ℓ))) (_ : K ⊆ ⋃ i, cov i)
          (_ : ∀ i, Metric.ediam (cov i) ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1))),
          ∑' i, ⨆ _ : (cov i).Nonempty, Metric.ediam (cov i) ^ (tℓ : ℝ)) = 0 := by
        have hle : (⨅ (cov : ℕ → Set (Euc (a + ℓ))) (_ : K ⊆ ⋃ i, cov i)
            (_ : ∀ i, Metric.ediam (cov i) ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1))),
            ∑' i, ⨆ _ : (cov i).Nonempty, Metric.ediam (cov i) ^ (tℓ : ℝ)) ≤ μH[(tℓ : ℝ)] K := by
          rw [Measure.hausdorffMeasure_apply]
          exact le_iSup₂_of_le (ENNReal.ofReal (1 / ((n : ℝ) + 1))) hr_pos le_rfl
        exact le_antisymm (hle.trans hμ0.le) bot_le
      have hlt := hr_pos
      rw [← hinf0] at hlt
      obtain ⟨cov, h1, h2, h3⟩ := by simpa only [iInf_lt_iff] using hlt
      exact ⟨cov, h1, h2, h3⟩
    choose cov hcov_sub hcov_diam hcov_sum using hcov_n
    classical
    -- For each (n, i), if cov n i is nonempty, pick a point x_ni and cover projRight '' (cov n i)
    -- by a closed ball B_ni of radius ediam (cov n i)
    let B : ℕ → ℕ → Set (Euc ℓ) := fun n i =>
      if hne : (cov n i).Nonempty then
        Metric.closedBall (projRight a ℓ hne.some) (Metric.ediam (cov n i)).toReal
      else ∅
    have hB_meas : ∀ n i, MeasurableSet (B n i) := by
      intro n i; dsimp [B]; split_ifs
      · exact Metric.isClosed_closedBall.measurableSet
      · exact MeasurableSet.empty
    have hB_sub : ∀ n i z, (cov n i ∩ sliceAt a ℓ K z).Nonempty → z ∈ B n i := by
      intro n i z ⟨y, hyc, hyz⟩
      have hne : (cov n i).Nonempty := ⟨y, hyc⟩
      simp only [B, hne, ↓reduceDIte, Metric.mem_closedBall]
      rw [← hyz.2]
      have h1 := (lipschitzWith_projRight a ℓ).dist_le_mul y hne.some
      rw [NNReal.coe_one, one_mul] at h1
      have hne_top : Metric.ediam (cov n i) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hcov_diam n i)
      have h2 : dist y hne.some ≤ (Metric.ediam (cov n i)).toReal := by
        have hto := ENNReal.toReal_mono hne_top (Metric.edist_le_ediam_of_mem hyc hne.some_mem)
        rwa [edist_dist, ENNReal.toReal_ofReal dist_nonneg] at hto
      exact h1.trans h2
    -- Define measurable majorant g_n(z) = ∑' i, (ediam (cov n i))^t * 1_{B n i}(z)
    let g : ℕ → Euc ℓ → ℝ≥0∞ := fun n z =>
      ∑' i : ℕ, (B n i).indicator (fun _ => Metric.ediam (cov n i) ^ t) z
    have hg_meas : ∀ n, Measurable (g n) := fun n => by
      have hrew : g n = fun z => ⨆ s : Finset ℕ, ∑ i ∈ s,
          (B n i).indicator (fun _ => Metric.ediam (cov n i) ^ t) z := by
        ext z; exact tsum_eq_iSup_sum
      rw [hrew]
      exact Measurable.iSup fun s => Finset.measurable_sum s fun i _ =>
        measurable_const.indicator (hB_meas n i)
    -- Pointwise bound: μH[t] (sliceAt a ℓ K z) ≤ liminf_n g n z
    have hpt : ∀ z : Euc ℓ, μH[t] (sliceAt a ℓ K z) ≤ liminf (fun n => g n z) atTop := by
      intro z
      let r_seq : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (1 / ((n : ℝ) + 1))
      have hr_tendsto : Tendsto r_seq atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          tendsto_one_div_add_atTop_nhds_zero_nat
      have hbound := Measure.hausdorffMeasure_le_liminf_tsum t (sliceAt a ℓ K z)
        r_seq hr_tendsto (fun n i => cov n i ∩ sliceAt a ℓ K z)
        (Eventually.of_forall fun n i => (Metric.ediam_mono Set.inter_subset_left).trans (hcov_diam n i))
        (Eventually.of_forall fun n x hx => by
          rcases Set.mem_iUnion.mp (hcov_sub n hx.1) with ⟨i, hi⟩
          exact Set.mem_iUnion.mpr ⟨i, hi, hx⟩)
      refine hbound.trans (liminf_le_liminf (Eventually.of_forall fun n => ?_)
        (by isBoundedDefault) (by isBoundedDefault))
      refine tsum_le_tsum fun i => ?_
      by_cases hhit : (cov n i ∩ sliceAt a ℓ K z).Nonempty
      · have hzB : z ∈ B n i := hB_sub n i z hhit
        rw [Set.indicator_of_mem hzB]
        exact ENNReal.rpow_le_rpow (Metric.ediam_mono Set.inter_subset_left) (le_of_lt ht_pos)
      · rw [Set.not_nonempty_iff_eq_empty.mp hhit, Metric.ediam_empty,
          ENNReal.zero_rpow_of_pos ht_pos]
        exact bot_le
    -- Integrate g n over z ∈ Euc ℓ: ∫⁻ z, g n z ≤ c_ℓ * 1/(n+1)
    set c_ℓ : ℝ≥0∞ := volume (Metric.ball (0 : Euc ℓ) 1)
    have hint_n : ∀ n : ℕ, ∫⁻ z, g n z ∂(volume : Measure (Euc ℓ)) ≤
        c_ℓ * ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      intro n
      dsimp [g]
      rw [lintegral_tsum fun i => (measurable_const.indicator (hB_meas n i)).aemeasurable]
      have hterm : ∀ i : ℕ,
          ∫⁻ z, (B n i).indicator (fun _ => Metric.ediam (cov n i) ^ t) z ∂(volume : Measure (Euc ℓ)) ≤
            c_ℓ * (⨆ _ : (cov n i).Nonempty, Metric.ediam (cov n i) ^ (tℓ : ℝ)) := by
        intro i
        rw [lintegral_indicator (hB_meas n i), setLIntegral_const]
        by_cases hne : (cov n i).Nonempty
        · simp only [B, hne, ↓reduceDIte, ciSup_unique]
          have hne_top : Metric.ediam (cov n i) ≠ ⊤ :=
            ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hcov_diam n i)
          rw [Measure.addHaar_closedBall (volume : Measure (Euc ℓ)) _ ENNReal.toReal_nonneg,
            finrank_euclideanSpace_fin, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal hne_top]
          have hadd : Metric.ediam (cov n i) ^ (tℓ : ℝ) =
              Metric.ediam (cov n i) ^ t * Metric.ediam (cov n i) ^ ℓ := by
            change Metric.ediam (cov n i) ^ (t + (ℓ : ℝ)) = _
            rw [ENNReal.rpow_add_of_nonneg t (ℓ : ℝ) (le_of_lt ht_pos) (Nat.cast_nonneg ℓ),
              ENNReal.rpow_natCast]
          rw [hadd]
          ring_nf
          exact le_rfl
        · simp [B, hne]
      calc ∑' i : ℕ, ∫⁻ z, (B n i).indicator (fun _ => Metric.ediam (cov n i) ^ t) z
              ∂(volume : Measure (Euc ℓ))
          ≤ ∑' i : ℕ, c_ℓ * (⨆ _ : (cov n i).Nonempty, Metric.ediam (cov n i) ^ (tℓ : ℝ)) :=
            tsum_le_tsum hterm
        _ = c_ℓ * ∑' i : ℕ, ⨆ _ : (cov n i).Nonempty, Metric.ediam (cov n i) ^ (tℓ : ℝ) :=
            ENNReal.tsum_mul_left
        _ ≤ c_ℓ * ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by gcongr; exact le_of_lt (hcov_sum n)
    -- Apply Fatou: ∫⁻ z, liminf g n z ≤ liminf ∫⁻ z, g n z = 0
    have hfatou : ∫⁻ z, liminf (fun n => g n z) atTop ∂(volume : Measure (Euc ℓ)) = 0 := by
      apply le_antisymm _ bot_le
      refine (lintegral_liminf_le hg_meas).trans ?_
      have hle_lim : liminf (fun n : ℕ => ∫⁻ z, g n z ∂(volume : Measure (Euc ℓ))) atTop ≤
          liminf (fun n : ℕ => c_ℓ * ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop :=
        liminf_le_liminf (Eventually.of_forall hint_n) (by isBoundedDefault) (by isBoundedDefault)
      have hc_ne_top : c_ℓ ≠ ⊤ := measure_ball_lt_top.ne
      have hzero : Tendsto (fun n : ℕ => c_ℓ * ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
          rw [← ENNReal.ofReal_zero]
          exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
            tendsto_one_div_add_atTop_nhds_zero_nat
        have := ENNReal.Tendsto.const_mul h1 (Or.inr hc_ne_top)
        simpa using this
      rw [hzero.liminf_eq] at hle_lim
      exact hle_lim
    have hae_lim : ∀ᵐ z ∂(volume : Measure (Euc ℓ)), liminf (fun n => g n z) atTop = 0 :=
      (lintegral_eq_zero_iff (Measurable.liminf hg_meas)).mp hfatou
    filter_upwards [hae_lim] with z hz
    exact le_antisymm ((hpt z).trans hz.le) bot_le
  -- Intersect over all q : ℕ
  filter_upwards [ae_all_iff.mpr hstep] with z hz
  refine dimH_le fun d' hd' => ?_
  by_contra hnot
  push Not at hnot
  have hlt : d < (d' : ℝ) := by
    have h1 := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top ENNReal.coe_ne_top).mpr hnot
    rwa [ENNReal.toReal_ofReal hd, ENNReal.coe_toReal] at h1
  obtain ⟨q, hq⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
  have hle : d + 1 / ((q : ℝ) + 1) ≤ (d' : ℝ) := by linarith
  have hmono : μH[(d' : ℝ)] (sliceAt a ℓ K z) ≤ μH[d + 1 / ((q : ℝ) + 1)] (sliceAt a ℓ K z) := by
    have hdim_le : dimH (sliceAt a ℓ K z) ≤ ENNReal.ofReal (d + 1 / ((q : ℝ) + 1)) := by
      set tq : ℝ≥0 := ⟨d + 1 / ((q : ℝ) + 1), by positivity⟩
      have hne_top : μH[(tq : ℝ)] (sliceAt a ℓ K z) ≠ ⊤ := by
        change μH[d + 1 / ((q : ℝ) + 1)] (sliceAt a ℓ K z) ≠ ⊤
        rw [hz q]; exact ENNReal.zero_ne_top
      have := dimH_le_of_hausdorffMeasure_ne_top hne_top
      rwa [← ENNReal.ofReal_coe_nnreal] at this
    have hdim_lt : dimH (sliceAt a ℓ K z) < (d' : ℝ≥0∞) := by
      refine lt_of_le_of_lt hdim_le ?_
      rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hd hlt)]
      linarith
    rw [hausdorffMeasure_of_dimH_lt hdim_lt]
    exact bot_le
  rw [hd', hz q] at hmono
  exact ENNReal.top_ne_zero (le_antisymm hmono bot_le)

/-- Slicing upper bound for packing dimension:
if `dim_P(K) ≤ d + ℓ` (`d ≥ 0`), then for Lebesgue-almost every `z ∈ ℝ^ℓ`,
`dim_P(sliceAt a ℓ K z) ≤ d`. -/
theorem ae_dimP_sliceAt_le (a ℓ : ℕ) (K : Set (Euc (a + ℓ))) {d : ℝ} (hd : 0 ≤ d)
    (hK : dimP K ≤ ENNReal.ofReal (d + (ℓ : ℝ))) :
    ∀ᵐ z ∂(volume : Measure (Euc ℓ)), dimP (sliceAt a ℓ K z) ≤ ENNReal.ofReal d := by
  -- Show for every q : ℕ, for a.e. z, dimP (sliceAt a ℓ K z) ≤ d + 2/(q+1)
  have hstep : ∀ q : ℕ, ∀ᵐ z ∂(volume : Measure (Euc ℓ)),
      dimP (sliceAt a ℓ K z) ≤ ENNReal.ofReal (d + 2 / ((q : ℝ) + 1)) := by
    intro q
    set η : ℝ := 1 / ((q : ℝ) + 1)
    have hη_pos : 0 < η := by positivity
    have hK_lt : dimP K < ENNReal.ofReal (d + (ℓ : ℝ) + η) := by
      refine lt_of_le_of_lt hK ?_
      rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      linarith
    rw [dimP] at hK_lt
    obtain ⟨f, hf_cov, hf_lt⟩ := by simpa only [iInf_lt_iff] using hK_lt
    -- For each piece f i, show a.e. z has upperBoxDim (sliceAt a ℓ (f i) z) ≤ d + 2η
    have hpiece : ∀ i : ℕ, ∀ᵐ z ∂(volume : Measure (Euc ℓ)),
        upperBoxDim (sliceAt a ℓ (f i) z) ≤ ENNReal.ofReal (d + 2 * η) := by
      intro i
      have hfi_lt : upperBoxDim (f i) < ENNReal.ofReal (d + (ℓ : ℝ) + η) :=
        lt_of_le_of_lt (le_iSup (fun j => upperBoxDim (f j)) i) hf_lt
      rw [upperBoxDim] at hfi_lt
      obtain ⟨t, ⟨C, hC⟩, ht_lt⟩ := by simpa only [iInf_lt_iff] using hfi_lt
      have ht_real : (t : ℝ) < d + (ℓ : ℝ) + η := by
        have h1 := (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top ENNReal.ofReal_ne_top).mpr ht_lt
        rwa [ENNReal.coe_toReal, ENNReal.toReal_ofReal (by positivity)] at h1
      -- At each dyadic radius r_k = 2^{-k}, extract a finite cover s_k of f i
      have hdyadic : ∀ k : ℕ, ∃ s : Finset (Euc (a + ℓ)),
          ((s.card : ℕ) : ℝ) ≤ (C : ℝ) * ((2 : ℝ) ^ k) ^ (t : ℝ) ∧
          f i ⊆ ⋃ x ∈ s, Metric.closedBall x ((1 / 2 : ℝ) ^ k) := by
        intro k
        set rk : ℝ := (1 / 2 : ℝ) ^ k
        have hrk_pos : 0 < rk := by positivity
        have hrk_le1 : rk ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have hbd := hC rk hrk_pos hrk_le1
        have hfin : ballCoverCount (f i) rk ≠ ⊤ := fun htop_c => by
          rw [htop_c] at hbd
          exact (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) (top_unique hbd)
        have hex_lt : ballCoverCount (f i) rk < ((ballCoverCount (f i) rk).toNat + 1 : ℕ∞) := by
          rw [← ENat.natCast_toNat hfin]; exact_mod_cast Nat.lt_succ_self _
        rw [ballCoverCount] at hex_lt
        obtain ⟨s, hs_cov, hs_lt⟩ := by simpa only [iInf_lt_iff] using hex_lt
        refine ⟨s, ?_, hs_cov⟩
        have hle_nat : s.card ≤ (ballCoverCount (f i) rk).toNat := by
          have : s.card < (ballCoverCount (f i) rk).toNat + 1 := by exact_mod_cast hs_lt
          omega
        have hle_enn : (s.card : ℝ≥0∞) ≤ (C : ℝ≥0∞) * ENNReal.ofReal (rk ^ (-(t : ℝ))) := by
          have h1 : (s.card : ℕ∞) ≤ ballCoverCount (f i) rk := by
            rw [← ENat.natCast_toNat hfin]; exact_mod_cast hle_nat
          exact (by exact_mod_cast h1 : (s.card : ℝ≥0∞) ≤ _).trans hbd
        have hpow : rk ^ (-(t : ℝ)) = ((2 : ℝ) ^ k) ^ (t : ℝ) := by
          dsimp [rk]
          rw [one_div_pow, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity),
            one_div, inv_inv]
        rw [hpow, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_natCast] at hle_enn
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_enn
      choose sc hsc_card hsc_cov using hdyadic
      classical
      -- Count balls in sc k whose projection hits z
      let hitCount : ℕ → Euc ℓ → ℕ := fun k z =>
        ((sc k).filter (fun x => z ∈ Metric.closedBall (projRight a ℓ x) ((1 / 2 : ℝ) ^ k))).card
      -- Bad set B_k = {z | (hitCount k z : ℝ) > 2^{k (d + 2η)}}
      let Bad : ℕ → Set (Euc ℓ) := fun k =>
        {z : Euc ℓ | ((2 : ℝ) ^ k) ^ (d + 2 * η) < (hitCount k z : ℝ)}
      set c_ℓ : ℝ≥0∞ := volume (Metric.ball (0 : Euc ℓ) 1)
      have hc_ne_top : c_ℓ ≠ ⊤ := measure_ball_lt_top.ne
      -- Markov bound: volume (Bad k) ≤ c_ℓ * C * 2^{-k η}
      have hbad_vol : ∀ k : ℕ, volume (Bad k) ≤
          c_ℓ * (C : ℝ≥0∞) * ENNReal.ofReal (((1 / 2 : ℝ) ^ η) ^ k) := by
        intro k
        set rk : ℝ := (1 / 2 : ℝ) ^ k
        have hint : ∫⁻ z, (hitCount k z : ℝ≥0∞) ∂(volume : Measure (Euc ℓ)) =
            ((sc k).card : ℝ≥0∞) * (ENNReal.ofReal rk ^ ℓ * c_ℓ) := by
          have hsum_eq : (fun z : Euc ℓ => (hitCount k z : ℝ≥0∞)) =
              fun z => ∑ x ∈ sc k,
                (Metric.closedBall (projRight a ℓ x) rk).indicator (fun _ => (1 : ℝ≥0∞)) z := by
            ext z
            simp only [hitCount, Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            simp [Set.indicator_apply, rk]
          rw [hsum_eq]
          have hlin_sum : ∀ s : Finset (Euc (a + ℓ)),
              ∫⁻ z, ∑ x ∈ s, (Metric.closedBall (projRight a ℓ x) rk).indicator (fun _ => (1 : ℝ≥0∞)) z
                ∂(volume : Measure (Euc ℓ)) =
              ∑ x ∈ s, ∫⁻ z, (Metric.closedBall (projRight a ℓ x) rk).indicator (fun _ => (1 : ℝ≥0∞)) z
                ∂(volume : Measure (Euc ℓ)) := by
            intro s
            refine Finset.induction_on s (by simp) fun a' s' ha' ih => ?_
            simp_rw [Finset.sum_insert ha']
            rw [lintegral_add_left (measurable_const.indicator Metric.isClosed_closedBall.measurableSet),
              ih]
          rw [hlin_sum]
          have hterm : ∀ x ∈ sc k,
              ∫⁻ z, (Metric.closedBall (projRight a ℓ x) rk).indicator (fun _ => (1 : ℝ≥0∞)) z
                ∂(volume : Measure (Euc ℓ)) = ENNReal.ofReal rk ^ ℓ * c_ℓ := by
            intro x _
            rw [lintegral_indicator Metric.isClosed_closedBall.measurableSet,
              setLIntegral_const, one_mul,
              Measure.addHaar_closedBall (volume : Measure (Euc ℓ)) _ (by positivity),
              finrank_euclideanSpace_fin, ENNReal.ofReal_pow (by positivity)]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
        have hmarkov : ENNReal.ofReal (((2 : ℝ) ^ k) ^ (d + 2 * η)) * volume (Bad k) ≤
            ∫⁻ z, (hitCount k z : ℝ≥0∞) ∂(volume : Measure (Euc ℓ)) := by
          calc ENNReal.ofReal (((2 : ℝ) ^ k) ^ (d + 2 * η)) * volume (Bad k)
              = ∫⁻ _z in Bad k, ENNReal.ofReal (((2 : ℝ) ^ k) ^ (d + 2 * η))
                  ∂(volume : Measure (Euc ℓ)) := (setLIntegral_const _ _).symm
            _ ≤ ∫⁻ z in Bad k, (hitCount k z : ℝ≥0∞) ∂(volume : Measure (Euc ℓ)) := by
                refine setLIntegral_mono' ?_ fun z hz => ?_
                · have hmeas_hc : Measurable (fun z : Euc ℓ => (hitCount k z : ℝ)) := by
                    have hrew : (fun z : Euc ℓ => (hitCount k z : ℝ)) =
                        fun z => ∑ x ∈ sc k,
                          (Metric.closedBall (projRight a ℓ x) rk).indicator (fun _ => (1 : ℝ)) z := by
                      ext z
                      simp only [hitCount, Finset.card_filter, Nat.cast_sum]
                      refine Finset.sum_congr rfl fun x _ => ?_
                      simp [Set.indicator_apply, rk]
                    rw [hrew]
                    exact Finset.measurable_sum _ fun x _ =>
                      measurable_const.indicator Metric.isClosed_closedBall.measurableSet
                  exact measurableSet_lt measurable_const hmeas_hc
                · rw [← ENNReal.ofReal_natCast]
                  exact ENNReal.ofReal_le_ofReal (le_of_lt hz)
            _ ≤ ∫⁻ z, (hitCount k z : ℝ≥0∞) ∂(volume : Measure (Euc ℓ)) :=
                setLIntegral_le_lintegral _ _
        rw [hint] at hmarkov
        have hpos_thr : (0 : ℝ) < ((2 : ℝ) ^ k) ^ (d + 2 * η) := by positivity
        have hne0 : ENNReal.ofReal (((2 : ℝ) ^ k) ^ (d + 2 * η)) ≠ 0 :=
          ne_of_gt (ENNReal.ofReal_pos.mpr hpos_thr)
        have hle_div : volume (Bad k) ≤
            ((sc k).card : ℝ≥0∞) * (ENNReal.ofReal rk ^ ℓ * c_ℓ) /
              ENNReal.ofReal (((2 : ℝ) ^ k) ^ (d + 2 * η)) :=
          (ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl ENNReal.ofReal_ne_top)).mpr
            (by rwa [mul_comm])
        refine hle_div.trans ?_
        have hcard_enn : ((sc k).card : ℝ≥0∞) ≤
            (C : ℝ≥0∞) * ENNReal.ofReal (((2 : ℝ) ^ k) ^ (t : ℝ)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_coe_nnreal,
            ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (hsc_card k)
        have hnum : ((sc k).card : ℝ≥0∞) * (ENNReal.ofReal rk ^ ℓ * c_ℓ) ≤
            (c_ℓ * (C : ℝ≥0∞)) *
              (ENNReal.ofReal (((2 : ℝ) ^ k) ^ (d + 2 * η)) *
                ENNReal.ofReal (((1 / 2 : ℝ) ^ η) ^ k)) := by
          have hrk_pow : ENNReal.ofReal rk ^ ℓ = ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-(ℓ : ℝ))) := by
            rw [← ENNReal.ofReal_pow (by positivity)]
            congr 1
            dsimp [rk]
            rw [one_div_pow, one_div, Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow]
          calc ((sc k).card : ℝ≥0∞) * (ENNReal.ofReal rk ^ ℓ * c_ℓ)
              ≤ ((C : ℝ≥0∞) * ENNReal.ofReal (((2 : ℝ) ^ k) ^ (t : ℝ))) *
                  (ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-(ℓ : ℝ))) * c_ℓ) := by
                rw [hrk_pow]; gcongr
            _ = (c_ℓ * (C : ℝ≥0∞)) *
                  ENNReal.ofReal (((2 : ℝ) ^ k) ^ (t : ℝ) * ((2 : ℝ) ^ k) ^ (-(ℓ : ℝ))) := by
                rw [ENNReal.ofReal_mul (by positivity)]; ring
            _ ≤ (c_ℓ * (C : ℝ≥0∞)) *
                  ENNReal.ofReal (((2 : ℝ) ^ k) ^ (d + 2 * η) * ((1 / 2 : ℝ) ^ η) ^ k) := by
                refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
                rw [← Real.rpow_add (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
                have hrhs_eq : ((2 : ℝ) ^ k) ^ (d + 2 * η) * ((1 / 2 : ℝ) ^ η) ^ k =
                    ((2 : ℝ) ^ k) ^ (d + η) := by
                  have h1 : ((1 / 2 : ℝ) ^ η) ^ k = ((2 : ℝ) ^ k) ^ (-η) := by
                    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
                      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
                      mul_comm (-η), Real.rpow_mul (by norm_num), Real.rpow_natCast]
                  rw [h1, ← Real.rpow_add (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
                  congr 1; ring
                rw [hrhs_eq]
                exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by linarith)
            _ = (c_ℓ * (C : ℝ≥0∞)) *
                  (ENNReal.ofReal (((2 : ℝ) ^ k) ^ (d + 2 * η)) *
                    ENNReal.ofReal (((1 / 2 : ℝ) ^ η) ^ k)) := by
                rw [ENNReal.ofReal_mul (by positivity)]
        calc ((sc k).card : ℝ≥0∞) * (ENNReal.ofReal rk ^ ℓ * c_ℓ) /
                ENNReal.ofReal (((2 : ℝ) ^ k) ^ (d + 2 * η))
            ≤ (c_ℓ * (C : ℝ≥0∞)) *
                (ENNReal.ofReal (((2 : ℝ) ^ k) ^ (d + 2 * η)) *
                  ENNReal.ofReal (((1 / 2 : ℝ) ^ η) ^ k)) /
                ENNReal.ofReal (((2 : ℝ) ^ k) ^ (d + 2 * η)) :=
              ENNReal.div_le_div_right hnum _
          _ = c_ℓ * (C : ℝ≥0∞) * ENNReal.ofReal (((1 / 2 : ℝ) ^ η) ^ k) := by
              rw [mul_comm (ENNReal.ofReal (((2 : ℝ) ^ k) ^ (d + 2 * η))),
                ← mul_assoc, ENNReal.mul_div_cancel_right hne0 ENNReal.ofReal_ne_top]
      have hsumm_bad : (∑' k : ℕ, volume (Bad k)) ≠ ⊤ := by
        have hlt_top : (∑' k : ℕ, volume (Bad k)) < ⊤ := by
          have hρ_pos : 0 < (1 / 2 : ℝ) ^ η := by positivity
          have hρ_lt1 : (1 / 2 : ℝ) ^ η < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hη_pos
          have hsumm : Summable (fun k : ℕ => ((1 / 2 : ℝ) ^ η) ^ k) :=
            summable_geometric_of_lt_one (le_of_lt hρ_pos) hρ_lt1
          calc ∑' k : ℕ, volume (Bad k)
              ≤ ∑' k : ℕ, c_ℓ * (C : ℝ≥0∞) * ENNReal.ofReal (((1 / 2 : ℝ) ^ η) ^ k) :=
                tsum_le_tsum hbad_vol
            _ = c_ℓ * (C : ℝ≥0∞) * ∑' k : ℕ, ENNReal.ofReal (((1 / 2 : ℝ) ^ η) ^ k) :=
                ENNReal.tsum_mul_left
            _ = c_ℓ * (C : ℝ≥0∞) * ENNReal.ofReal (∑' k : ℕ, ((1 / 2 : ℝ) ^ η) ^ k) := by
                rw [ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsumm]
            _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top measure_ball_lt_top ENNReal.coe_lt_top)
                ENNReal.ofReal_lt_top
        exact hlt_top.ne
      have hae_not_bad : ∀ᵐ z ∂(volume : Measure (Euc ℓ)), ∀ᶠ k in atTop, z ∉ Bad k :=
        ae_eventually_notMem hsumm_bad
      filter_upwards [hae_not_bad] with z hz
      rcases Filter.eventually_atTop.mp hz with ⟨K₀, hK₀⟩
      set t_out : ℝ≥0 := ⟨d + 2 * η, by positivity⟩
      have ht_eq : (t_out : ℝ≥0∞) = ENNReal.ofReal (d + 2 * η) :=
        (ENNReal.ofReal_coe_nnreal).symm
      rw [← ht_eq]
      set C_out_real : ℝ := (max ((2 : ℝ) ^ K₀) 4) ^ (d + 2 * η)
      set C_out : ℝ≥0 := ⟨C_out_real, by positivity⟩
      refine iInf₂_le t_out ⟨C_out, fun r hr0 hr1 => ?_⟩
      -- Choose k = max K₀ (Nat.log 2 ⌈1 / r⌉₊ + 1)
      let N : ℕ := Nat.ceil (1 / r)
      have hN_pos : 1 ≤ N := by
        have h1 : (1 : ℝ) ≤ 1 / r := (one_le_div hr0).mpr hr1
        exact_mod_cast h1.trans (Nat.le_ceil _)
      let k : ℕ := max K₀ (Nat.log 2 N + 1)
      have hk_ge : K₀ ≤ k := le_max_left _ _
      have hrk_le : (1 / 2 : ℝ) ^ k ≤ r := by
        have hlog : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
        have h1r : 1 / r ≤ (2 : ℝ) ^ k := by
          calc 1 / r ≤ (N : ℝ) := Nat.le_ceil _
            _ ≤ ((2 ^ (Nat.log 2 N + 1) : ℕ) : ℝ) := by exact_mod_cast le_of_lt hlog
            _ = (2 : ℝ) ^ (Nat.log 2 N + 1) := by norm_cast
            _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (le_max_right K₀ _)
        rw [one_div_pow, one_div]
        have h1r' : r⁻¹ ≤ (2 : ℝ) ^ k := by rwa [one_div] at h1r
        exact (inv_le_comm₀ hr0 (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)).mp h1r'
      let s_filt := (sc k).filter (fun x => z ∈ Metric.closedBall (projRight a ℓ x) ((1 / 2 : ℝ) ^ k))
      have hcov_z : sliceAt a ℓ (f i) z ⊆ ⋃ x ∈ s_filt, Metric.closedBall x r := by
        intro y ⟨hyf, hyz⟩
        have h1 := hsc_cov k hyf
        simp only [Set.mem_iUnion, exists_prop] at h1 ⊢
        rcases h1 with ⟨c, hc, hyc⟩
        refine ⟨c, Finset.mem_filter.mpr ⟨hc, ?_⟩, Metric.closedBall_subset_closedBall hrk_le hyc⟩
        rw [Metric.mem_closedBall, ← hyz]
        have hpr := (lipschitzWith_projRight a ℓ).dist_le_mul y c
        rw [NNReal.coe_one, one_mul] at hpr
        exact hpr.trans (Metric.mem_closedBall.mp hyc)
      have hbc_le : ((ballCoverCount (sliceAt a ℓ (f i) z) r : ℕ∞) : ℝ≥0∞) ≤
          (hitCount k z : ℝ≥0∞) := by
        have h1 : ballCoverCount (sliceAt a ℓ (f i) z) r ≤ (s_filt.card : ℕ∞) := iInf₂_le s_filt hcov_z
        exact_mod_cast h1
      have hnot_bad := hK₀ k hk_ge
      simp only [Bad, Set.mem_ofPred_eq, not_lt] at hnot_bad
      refine hbc_le.trans ?_
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      refine hnot_bad.trans ?_
      have h2k_le : (2 : ℝ) ^ k ≤ max ((2 : ℝ) ^ K₀) 4 / r := by
        dsimp [k]
        rcases max_cases K₀ (Nat.log 2 N + 1) with ⟨hk_eq, _⟩ | ⟨hk_eq, _⟩
        · rw [hk_eq]
          have h1 : (2 : ℝ) ^ K₀ ≤ max ((2 : ℝ) ^ K₀) 4 := le_max_left _ _
          have h2 : max ((2 : ℝ) ^ K₀) 4 ≤ max ((2 : ℝ) ^ K₀) 4 / r :=
            (le_div_iff₀ hr0).mpr (by nlinarith [show (0 : ℝ) ≤ max ((2 : ℝ) ^ K₀) 4 by positivity])
          exact h1.trans h2
        · rw [hk_eq]
          have hlog_le : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
          have hN_lt : (N : ℝ) < 1 / r + 1 := Nat.ceil_lt_add_one (by positivity)
          have h1r_ge1 : (1 : ℝ) ≤ 1 / r := (one_le_div hr0).mpr hr1
          have h2k : (2 : ℝ) ^ (Nat.log 2 N + 1) ≤ 4 / r := by
            rw [pow_succ]
            have hlog_r : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) := by exact_mod_cast hlog_le
            linarith [show 4 / r = 2 * (1 / r + 1 / r) by ring]
          exact h2k.trans (div_le_div_of_nonneg_right (le_max_right _ _) (le_of_lt hr0))
      calc ((2 : ℝ) ^ k) ^ (d + 2 * η)
          ≤ (max ((2 : ℝ) ^ K₀) 4 / r) ^ (d + 2 * η) :=
            Real.rpow_le_rpow (by positivity) h2k_le (by positivity)
        _ = C_out_real * r ^ (-(t_out : ℝ)) := by
            rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
              Real.inv_rpow (le_of_lt hr0), ← Real.rpow_neg (le_of_lt hr0)]
            rfl
    filter_upwards [ae_all_iff.mpr hpiece] with z hz
    have hsub : sliceAt a ℓ K z ⊆ ⋃ i, sliceAt a ℓ (f i) z := by
      intro x ⟨hxK, hxz⟩
      rcases Set.mem_iUnion.mp (hf_cov hxK) with ⟨i, hi⟩
      exact Set.mem_iUnion.mpr ⟨i, hi, hxz⟩
    refine (iInf₂_le (fun i => sliceAt a ℓ (f i) z) hsub).trans ?_
    refine iSup_le fun i => (hz i).trans_eq ?_
    congr 1; dsimp [η]; ring
  -- Intersect over all q : ℕ
  filter_upwards [ae_all_iff.mpr hstep] with z hz
  by_contra hnot
  push Not at hnot
  have hlt : ∃ q : ℕ, ENNReal.ofReal (d + 2 / ((q : ℝ) + 1)) < dimP (sliceAt a ℓ K z) := by
    by_cases htop : dimP (sliceAt a ℓ K z) = ⊤
    · exact ⟨0, by rw [htop]; exact ENNReal.ofReal_lt_top⟩
    · have hreal : d < (dimP (sliceAt a ℓ K z)).toReal := by
        rw [← ENNReal.toReal_ofReal hd]
        exact (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top htop).mpr hnot
      obtain ⟨q, hq⟩ := exists_nat_one_div_lt (show 0 < ((dimP (sliceAt a ℓ K z)).toReal - d) / 2 by linarith)
      refine ⟨q, ?_⟩
      rw [← ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top htop, ENNReal.toReal_ofReal (by positivity)]
      linarith [show 2 / ((q : ℝ) + 1) = 2 * (1 / ((q : ℝ) + 1)) by ring]
  obtain ⟨q, hq⟩ := hlt
  exact not_lt_of_ge (hz q) hq

end NullAffineSections
end

