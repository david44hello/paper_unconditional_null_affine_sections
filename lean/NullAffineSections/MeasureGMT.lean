-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullAffineSections.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

namespace NullAffineSections

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

/-- Every linear subspace of `ℝⁿ` is closed. -/
lemma isClosed_submodule {n : ℕ} (V : Submodule ℝ (Euc n)) :
    IsClosed (V : Set (Euc n)) :=
  V.isClosed_of_finiteDimensional

/-- The singleton-section set `S_V(K)` of a compact set `K ⊆ ℝⁿ` is Borel measurable. -/
theorem measurableSet_singletonSections {n : ℕ} (V : Submodule ℝ (Euc n))
    {K : Set (Euc n)} (hK : IsCompact K) :
    MeasurableSet (singletonSections V K) := by
  let C : ℕ → Set (Euc n × Euc n) := fun q =>
    {p | p.1 ∈ K ∧ p.2 ∈ K ∧ p.2 - p.1 ∈ V ∧ (1 : ℝ) / ((q : ℝ) + 1) ≤ dist p.2 p.1}
  have hC_compact : ∀ q, IsCompact (C q) := by
    intro q
    have hclosed : IsClosed {p : Euc n × Euc n | p.2 - p.1 ∈ V ∧
        (1 : ℝ) / ((q : ℝ) + 1) ≤ dist p.2 p.1} :=
      IsClosed.inter
        ((isClosed_submodule V).preimage
          (continuous_snd.sub continuous_fst : Continuous fun p : Euc n × Euc n => p.2 - p.1))
        (isClosed_Ici.preimage
          (continuous_snd.dist continuous_fst : Continuous fun p : Euc n × Euc n => dist p.2 p.1))
    have hsub : C q = (K ×ˢ K) ∩ {p : Euc n × Euc n | p.2 - p.1 ∈ V ∧
        (1 : ℝ) / ((q : ℝ) + 1) ≤ dist p.2 p.1} := by
      ext p; simp [C, and_assoc]
    rw [hsub]
    exact (hK.prod hK).inter_right hclosed
  have hEq : singletonSections V K = K \ ⋃ q : ℕ, Prod.fst '' C q := by
    ext x
    simp only [singletonSections, sectionSet, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_iUnion,
      Set.mem_image, Prod.exists, C]
    constructor
    · rintro ⟨hxK, hsec⟩
      refine ⟨hxK, ?_⟩
      rintro ⟨q, a, b, ⟨_, hbK, hbaV, hdist⟩, rfl⟩
      have hb_in : b ∈ K ∩ {y | y - a ∈ V} := ⟨hbK, hbaV⟩
      rw [hsec] at hb_in
      rw [Set.mem_singleton_iff.mp hb_in, dist_self] at hdist
      have hpos : (0 : ℝ) < 1 / ((q : ℝ) + 1) := by positivity
      linarith
    · rintro ⟨hxK, hno⟩
      refine ⟨hxK, ?_⟩
      ext y
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hyK, hyxV⟩
        by_contra hne
        have hpos : 0 < dist y x := dist_pos.mpr hne
        obtain ⟨q, hq⟩ := exists_nat_one_div_lt hpos
        exact hno ⟨q, x, y, ⟨hxK, hyK, hyxV, le_of_lt hq⟩, rfl⟩
      · rintro rfl
        exact ⟨hxK, by simp⟩
  rw [hEq]
  refine hK.measurableSet.diff (MeasurableSet.iUnion fun q => ?_)
  exact ((hC_compact q).image continuous_fst).measurableSet

/-- Rational center in `ℝⁿ` associated to a rational tuple `c : Fin n → ℚ`. -/
noncomputable def ratPoint {n : ℕ} (c : Fin n → ℚ) : Euc n :=
  WithLp.toLp 2 (fun i => (c i : ℝ))

/-- Every point `x ∈ ℝⁿ` can be approximated within any `ε > 0` by a rational point. -/
lemma exists_ratPoint_dist_lt {n : ℕ} (x : Euc n) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : Fin n → ℚ, dist x (ratPoint c) < ε := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨fun i => i.elim0, ?_⟩
    have h0 : dist x (ratPoint (fun i => i.elim0)) = 0 := by
      have : x = ratPoint (fun i => i.elim0) := by ext i; exact i.elim0
      simp [this]
    linarith
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hδ : 0 < ε / Real.sqrt (n : ℝ) := div_pos hε (Real.sqrt_pos.mpr hn_pos)
    have hcoord : ∀ i : Fin n, ∃ q : ℚ, |x i - (q : ℝ)| < ε / Real.sqrt (n : ℝ) := by
      intro i
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self (x i) hδ)
      refine ⟨q, abs_lt.mpr ⟨?_, ?_⟩⟩
      · linarith
      · linarith
    choose c hc using hcoord
    refine ⟨c, ?_⟩
    rw [EuclideanSpace.dist_eq]
    have hsum : ∑ i : Fin n, dist (x i) (ratPoint c i) ^ 2 < ε ^ 2 := by
      calc ∑ i : Fin n, dist (x i) (ratPoint c i) ^ 2
          < ∑ _i : Fin n, (ε / Real.sqrt (n : ℝ)) ^ 2 := by
            refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr
              (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn))) fun i _ => ?_
            rw [Real.dist_eq]
            have hci : |x i - (c i : ℝ)| < ε / Real.sqrt (n : ℝ) := hc i
            have habs : 0 ≤ |x i - (c i : ℝ)| := abs_nonneg _
            have hrat : ratPoint c i = (c i : ℝ) := rfl
            rw [hrat]
            nlinarith
        _ = (n : ℝ) * (ε ^ 2 / (n : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
              Real.sq_sqrt (le_of_lt hn_pos)]
        _ = ε ^ 2 := by field_simp [ne_of_gt hn_pos]
    calc Real.sqrt (∑ i : Fin n, dist (x i) (ratPoint c i) ^ 2)
        < Real.sqrt (ε ^ 2) := Real.sqrt_lt_sqrt
          (Finset.sum_nonneg fun i _ => sq_nonneg _) hsum
      _ = ε := Real.sqrt_sq (le_of_lt hε)

/-- The null-section set `S^j_V(K)` of a compact set `K ⊆ ℝⁿ` (`j > 0`) is Borel measurable. -/
theorem measurableSet_nullSections {n : ℕ} {j : ℝ} (hj : 0 < j) (V : Submodule ℝ (Euc n))
    {K : Set (Euc n)} (hK : IsCompact K) :
    MeasurableSet (nullSections j V K) := by
  let U : Finset ((Fin n → ℚ) × ℚ) → Set (Euc n) := fun s =>
    ⋃ b ∈ s, Metric.ball (ratPoint b.1) (b.2 : ℝ)
  have hU_open : ∀ s, IsOpen (U s) := fun s =>
    isOpen_biUnion fun b _ => Metric.isOpen_ball
  let GoodCover : ℕ → ℕ → Finset ((Fin n → ℚ) × ℚ) → Prop := fun p q s =>
    (∀ b ∈ s, (0 : ℚ) < b.2 ∧ (b.2 : ℝ) < (1 : ℝ) / ((p : ℝ) + 1)) ∧
    (∑ b ∈ s, (2 * (b.2 : ℝ)) ^ j < (1 : ℝ) / ((q : ℝ) + 1))
  let CoverSet : Finset ((Fin n → ℚ) × ℚ) → Set (Euc n) := fun s =>
    {x ∈ K | sectionSet V K x ⊆ U s}
  have hCover_meas : ∀ s, MeasurableSet (CoverSet s) := by
    intro s
    let Bad : Set (Euc n × Euc n) :=
      (K ×ˢ (K \ U s)) ∩ {p : Euc n × Euc n | p.2 - p.1 ∈ V}
    have hBad_compact : IsCompact Bad :=
      (hK.prod (hK.diff (hU_open s))).inter_right
        ((isClosed_submodule V).preimage (continuous_snd.sub continuous_fst))
    have hEq : CoverSet s = K \ Prod.fst '' Bad := by
      ext x
      simp only [CoverSet, sectionSet, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_image,
        Prod.exists, Bad, Set.mem_inter_iff, Set.mem_prod, Set.subset_def]
      constructor
      · rintro ⟨hxK, hsub⟩
        refine ⟨hxK, ?_⟩
        rintro ⟨a, b, ⟨⟨_, hbK, hbU⟩, hbaV⟩, rfl⟩
        exact hbU (hsub b ⟨hbK, hbaV⟩)
      · rintro ⟨hxK, hno⟩
        refine ⟨hxK, fun y ⟨hyK, hyxV⟩ => ?_⟩
        by_contra hyU
        exact hno ⟨x, y, ⟨⟨hxK, hyK, hyU⟩, hyxV⟩, rfl⟩
    rw [hEq]
    exact hK.measurableSet.diff ((hBad_compact.image continuous_fst).measurableSet)
  have hNullEq : nullSections j V K =
      K ∩ ⋂ p : ℕ, ⋂ q : ℕ, ⋃ (s : Finset ((Fin n → ℚ) × ℚ)) (_ : GoodCover p q s), CoverSet s := by
    ext x
    simp only [nullSections, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion,
      CoverSet, exists_prop]
    constructor
    · rintro ⟨hxK, hzero⟩
      refine ⟨hxK, fun p q => ?_⟩
      -- Pick a countable cover from μH[j] = 0, enlarge to rational balls, pass to finite subcover
      have hr_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / (4 * ((p : ℝ) + 1))) :=
        ENNReal.ofReal_pos.mpr (by positivity)
      have hinf0 : (⨅ (t : ℕ → Set (Euc n)) (_ : sectionSet V K x ⊆ ⋃ i, t i)
          (_ : ∀ i, Metric.ediam (t i) ≤ ENNReal.ofReal (1 / (4 * ((p : ℝ) + 1)))),
          ∑' i, ⨆ _ : (t i).Nonempty, Metric.ediam (t i) ^ j) = 0 := by
        have hle : (⨅ (t : ℕ → Set (Euc n)) (_ : sectionSet V K x ⊆ ⋃ i, t i)
            (_ : ∀ i, Metric.ediam (t i) ≤ ENNReal.ofReal (1 / (4 * ((p : ℝ) + 1)))),
            ∑' i, ⨆ _ : (t i).Nonempty, Metric.ediam (t i) ^ j) ≤
            μH[j] (sectionSet V K x) := by
          rw [Measure.hausdorffMeasure_apply]
          exact le_iSup₂_of_le (ENNReal.ofReal (1 / (4 * ((p : ℝ) + 1)))) hr_pos le_rfl
        exact le_antisymm (hle.trans hzero.le) bot_le
      have hε_pos : (0 : ℝ) < 1 / (2 * (4 : ℝ) ^ j * ((q : ℝ) + 1)) := by positivity
      have hε_lt : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / (2 * (4 : ℝ) ^ j * ((q : ℝ) + 1))) :=
        ENNReal.ofReal_pos.mpr hε_pos
      rw [← hinf0] at hε_lt
      obtain ⟨t, ht_cov, ht_diam, ht_sum⟩ := by
        simpa only [iInf_lt_iff] using hε_lt
      -- For each i with (t i).Nonempty, construct a rational ball covering t i
      have hball : ∀ i : ℕ, ∃ b : (Fin n → ℚ) × ℚ,
          (0 : ℚ) < b.2 ∧ (b.2 : ℝ) < 1 / ((p : ℝ) + 1) ∧
          ((t i).Nonempty → t i ⊆ Metric.ball (ratPoint b.1) (b.2 : ℝ) ∧
            (2 * (b.2 : ℝ)) ^ j ≤
              (4 : ℝ) ^ j * (Metric.ediam (t i)).toReal ^ j +
              (1 / (2 * ((q : ℝ) + 1))) / (2 : ℝ) ^ (i + 1)) := by
        intro i
        by_cases hne : (t i).Nonempty
        · obtain ⟨y, hy⟩ := hne
          have hdi_le : Metric.ediam (t i) ≤ ENNReal.ofReal (1 / (4 * ((p : ℝ) + 1))) := ht_diam i
          have hdi_ne_top : Metric.ediam (t i) ≠ ⊤ :=
            ne_top_of_le_ne_top ENNReal.ofReal_ne_top hdi_le
          set d := (Metric.ediam (t i)).toReal
          have hd_nonneg : 0 ≤ d := ENNReal.toReal_nonneg
          have hd_le : d ≤ 1 / (4 * ((p : ℝ) + 1)) := by
            have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdi_le
            rwa [ENNReal.toReal_ofReal (by positivity)] at this
          -- Choose δ > 0 small enough
          set η : ℝ := (1 / (2 * ((q : ℝ) + 1))) / (2 : ℝ) ^ (i + 1)
          have hη_pos : 0 < η := by positivity
          set r_lo : ℝ := max (3 / 2 * d) 0
          -- Find a positive rational rad > d with rad < min (1/(p+1)) (max (2*d) (η^(1/j)/2))
          set rad_hi : ℝ := min (1 / (2 * ((p : ℝ) + 1)))
            (max (2 * d) ((η / 2) ^ (1 / j) / 2))
          have hrad_hi_pos : 0 < rad_hi := by
            apply lt_min (by positivity)
            exact lt_max_of_lt_right (div_pos (Real.rpow_pos_of_pos (by positivity) _) two_pos)
          have hd_lt_hi : d < rad_hi := by
            apply lt_min
            · have : 0 < (p : ℝ) + 1 := by positivity
              calc d ≤ 1 / (4 * ((p : ℝ) + 1)) := hd_le
                _ < 1 / (2 * ((p : ℝ) + 1)) := by
                    apply one_div_lt_one_div_of_lt (by positivity)
                    linarith
            · by_cases hd0 : d = 0
              · rw [hd0]
                exact lt_max_of_lt_right (div_pos (Real.rpow_pos_of_pos (by positivity) _) two_pos)
              · have hd_pos : 0 < d := lt_of_le_of_ne hd_nonneg (Ne.symm hd0)
                exact lt_max_of_lt_left (by linarith)
          obtain ⟨r, hr_gt, hr_lt⟩ := exists_rat_btwn hd_lt_hi
          have hr_pos : (0 : ℝ) < (r : ℝ) := lt_of_le_of_lt hd_nonneg hr_gt
          have hgap : 0 < ((r : ℝ) - d) / 2 := by linarith
          obtain ⟨c, hc⟩ := exists_ratPoint_dist_lt y hgap
          refine ⟨(c, r), by exact_mod_cast hr_pos, ?_, fun _ => ⟨?_, ?_⟩⟩
          · calc (r : ℝ) < rad_hi := hr_lt
              _ ≤ 1 / (2 * ((p : ℝ) + 1)) := min_le_left _ _
              _ < 1 / ((p : ℝ) + 1) := by
                  apply one_div_lt_one_div_of_lt (by positivity)
                  linarith
          · intro z hz
            rw [Metric.mem_ball]
            have hzy : dist z y ≤ d := by
              have hed : edist z y ≤ Metric.ediam (t i) := Metric.edist_le_ediam_of_mem hz hy
              have hto := ENNReal.toReal_mono hdi_ne_top hed
              rwa [edist_dist, ENNReal.toReal_ofReal dist_nonneg] at hto
            calc dist z (ratPoint c) ≤ dist z y + dist y (ratPoint c) := dist_triangle _ _ _
              _ < d + ((r : ℝ) - d) / 2 := add_lt_add_of_le_of_lt hzy hc
              _ < (r : ℝ) := by linarith
          · have hr_le_max : (r : ℝ) ≤ max (2 * d) ((η / 2) ^ (1 / j) / 2) :=
              le_of_lt (lt_of_lt_of_le hr_lt (min_le_right _ _))
            rcases le_max_iff.mp hr_le_max with hle1 | hle2
            · have h2r : 2 * (r : ℝ) ≤ 4 * d := by linarith
              calc (2 * (r : ℝ)) ^ j ≤ (4 * d) ^ j :=
                    Real.rpow_le_rpow (by positivity) h2r (le_of_lt hj)
                _ = (4 : ℝ) ^ j * d ^ j := Real.mul_rpow (by positivity) hd_nonneg
                _ ≤ (4 : ℝ) ^ j * d ^ j + η := le_add_of_nonneg_right (le_of_lt hη_pos)
            · have h2r : 2 * (r : ℝ) ≤ (η / 2) ^ (1 / j) := by linarith
              calc (2 * (r : ℝ)) ^ j ≤ ((η / 2) ^ (1 / j)) ^ j :=
                    Real.rpow_le_rpow (by positivity) h2r (le_of_lt hj)
                _ = η / 2 := by
                    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hj),
                      Real.rpow_one]
                _ ≤ (4 : ℝ) ^ j * d ^ j + η := by
                    have : 0 ≤ (4 : ℝ) ^ j * d ^ j := by positivity
                    linarith
        · obtain ⟨r, hr0, hr1⟩ := exists_rat_btwn (show (0 : ℝ) < 1 / ((p : ℝ) + 1) by positivity)
          exact ⟨(fun _ => 0, r), by exact_mod_cast hr0, hr1, fun h => (hne h).elim⟩
      choose b hb_pos hb_lt hb_prop using hball
      -- Open cover of the compact set sectionSet V K x
      have hsec_compact : IsCompact (sectionSet V K x) :=
        hK.inter_right ((isClosed_submodule V).preimage (continuous_id.sub continuous_const))
      have hcov_open : sectionSet V K x ⊆
          ⋃ i : {i : ℕ // (t i).Nonempty}, Metric.ball (ratPoint (b i.1).1) ((b i.1).2 : ℝ) := by
        intro z hz
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (ht_cov hz)
        exact Set.mem_iUnion.mpr ⟨⟨i, ⟨z, hi⟩⟩, (hb_prop i ⟨z, hi⟩).1 hi⟩
      obtain ⟨F, hF⟩ := hsec_compact.elim_finite_subcover
        (fun i : {i : ℕ // (t i).Nonempty} => Metric.ball (ratPoint (b i.1).1) ((b i.1).2 : ℝ))
        (fun _ => Metric.isOpen_ball) hcov_open
      let s : Finset ((Fin n → ℚ) × ℚ) := F.image (fun i => b i.1)
      refine ⟨s, ⟨?_, ?_⟩, ?_⟩
      · intro c hc
        rcases Finset.mem_image.mp hc with ⟨i, _, rfl⟩
        exact ⟨hb_pos i.1, hb_lt i.1⟩
      · -- Bound sum over s by sum over F ≤ 4^j * ∑' + 1/(2(q+1)) < 1/(q+1)
        have hsum_le : ∑ c ∈ s, (2 * (c.2 : ℝ)) ^ j ≤
            ∑ i ∈ F, (2 * ((b i.1).2 : ℝ)) ^ j := by
          refine Finset.sum_image_le_of_nonneg fun c hc => ?_
          rcases Finset.mem_image.mp hc with ⟨i, _, rfl⟩
          have hpos_i : (0 : ℝ) < ((b i.1).2 : ℝ) := by exact_mod_cast hb_pos i.1
          positivity
        have hF_le : ∑ i ∈ F, (2 * ((b i.1).2 : ℝ)) ^ j ≤
            (4 : ℝ) ^ j * (∑ i ∈ F, (Metric.ediam (t i.1)).toReal ^ j) +
            ∑ i ∈ F, (1 / (2 * ((q : ℝ) + 1))) / (2 : ℝ) ^ (i.1 + 1) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun i _ => (hb_prop i.1 i.2).2
        -- Bound first sum using ht_sum
        have hsum1 : ∑ i ∈ F, (Metric.ediam (t i.1)).toReal ^ j <
            1 / (2 * (4 : ℝ) ^ j * ((q : ℝ) + 1)) := by
          have hfin_enn : (∑ i ∈ F, Metric.ediam (t i.1) ^ j) <
              ENNReal.ofReal (1 / (2 * (4 : ℝ) ^ j * ((q : ℝ) + 1))) := by
            refine lt_of_le_of_lt ?_ ht_sum
            have h1 : ∑ i ∈ F, Metric.ediam (t i.1) ^ j =
                ∑ i ∈ F.image Subtype.val, (⨆ _ : (t i).Nonempty, Metric.ediam (t i) ^ j) := by
              rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h)]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp [i.2]
            rw [h1]
            exact sum_le_tsum _
          have htoReal : ∑ i ∈ F, (Metric.ediam (t i.1)).toReal ^ j =
              (∑ i ∈ F, Metric.ediam (t i.1) ^ j).toReal := by
            rw [ENNReal.toReal_sum]
            · refine Finset.sum_congr rfl fun i _ => ?_
              rw [ENNReal.toReal_rpow]
            · intro i _
              have hle := ht_diam i.1
              have hne : Metric.ediam (t i.1) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
              exact ENNReal.rpow_ne_top_of_nonneg (le_of_lt hj) hne
          rw [htoReal]
          have := (ENNReal.toReal_lt_toReal (ne_top_of_lt (lt_of_lt_of_le hfin_enn
            (le_of_lt ENNReal.ofReal_lt_top))) ENNReal.ofReal_ne_top).mpr hfin_enn
          rwa [ENNReal.toReal_ofReal (by positivity)] at this
        -- Bound geometric tail sum ≤ 1 / (2 * (q + 1))
        have hsum2 : ∑ i ∈ F, (1 / (2 * ((q : ℝ) + 1))) / (2 : ℝ) ^ (i.1 + 1) ≤
            1 / (2 * ((q : ℝ) + 1)) := by
          have hrew : ∑ i ∈ F, (1 / (2 * ((q : ℝ) + 1))) / (2 : ℝ) ^ (i.1 + 1) =
              (1 / (2 * ((q : ℝ) + 1))) * ∑ i ∈ F.image Subtype.val, ((1 / 2 : ℝ) ^ (i + 1)) := by
            rw [Finset.mul_sum, Finset.sum_image (fun a _ b _ h => Subtype.ext h)]
            refine Finset.sum_congr rfl fun i _ => by
              simp [div_eq_mul_inv]
          rw [hrew]
          have hgeom : ∑ i ∈ F.image Subtype.val, ((1 / 2 : ℝ) ^ (i + 1)) ≤ 1 := by
            have hsumm : Summable (fun i : ℕ => (1 / 2 : ℝ) ^ (i + 1)) := by
              have := summable_geometric_two
              exact (this.mul_left (1 / 2 : ℝ)).congr fun i => by ring
            have htsum : ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) = 1 := by
              have h1 : (fun i : ℕ => (1 / 2 : ℝ) ^ (i + 1)) =
                  fun i => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ i := by
                ext i; ring
              rw [h1, tsum_mul_left, tsum_geometric_two]
              norm_num
            calc ∑ i ∈ F.image Subtype.val, (1 / 2 : ℝ) ^ (i + 1)
                ≤ ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) :=
                  hsumm.sum_le_tsum _ (fun i _ => by positivity)
              _ = 1 := htsum
          nlinarith [show (0 : ℝ) < 1 / (2 * ((q : ℝ) + 1)) by positivity]
        have h4pos : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
        have hmul1 : (4 : ℝ) ^ j * ∑ i ∈ F, (Metric.ediam (t i.1)).toReal ^ j <
            1 / (2 * ((q : ℝ) + 1)) := by
          have := mul_lt_mul_of_pos_left hsum1 h4pos
          have hsimp : (4 : ℝ) ^ j * (1 / (2 * (4 : ℝ) ^ j * ((q : ℝ) + 1))) =
              1 / (2 * ((q : ℝ) + 1)) := by field_simp [ne_of_gt h4pos]
          linarith
        have hhalf : 1 / (2 * ((q : ℝ) + 1)) + 1 / (2 * ((q : ℝ) + 1)) =
            1 / ((q : ℝ) + 1) := by
          have hqpos : ((q : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hqpos]
          ring
        linarith
      · refine ⟨hxK, hF.trans ?_⟩
        intro z hz
        simp only [Set.mem_iUnion, exists_prop] at hz
        rcases hz with ⟨i, hiF, hzb⟩
        simp only [U, Set.mem_iUnion, exists_prop]
        exact ⟨b i.1, Finset.mem_image_of_mem _ hiF, hzb⟩
    · rintro ⟨hxK, hall⟩
      refine ⟨hxK, ?_⟩
      -- Show μH[j] (sectionSet V K x) ≤ 1/(q+1) for every q
      suffices hle : ∀ q : ℕ, μH[j] (sectionSet V K x) ≤ ENNReal.ofReal (1 / ((q : ℝ) + 1)) by
        apply le_antisymm _ bot_le
        by_contra hpos
        push Not at hpos
        obtain ⟨q, hq⟩ : ∃ q : ℕ, ENNReal.ofReal (1 / ((q : ℝ) + 1)) < μH[j] (sectionSet V K x) := by
          by_cases htop : μH[j] (sectionSet V K x) = ⊤
          · exact ⟨0, by rw [htop]; exact ENNReal.ofReal_lt_top⟩
          · have hreal : 0 < (μH[j] (sectionSet V K x)).toReal :=
              ENNReal.toReal_pos (ne_of_gt hpos) htop
            obtain ⟨q, hq⟩ := exists_nat_one_div_lt hreal
            refine ⟨q, ?_⟩
            rwa [← ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top htop,
              ENNReal.toReal_ofReal (by positivity)]
        exact not_lt_of_ge (hle q) hq
      intro q
      choose s hs_good hs_cov using fun p : ℕ => hall p q
      let r_seq : ℕ → ℝ≥0∞ := fun p => ENNReal.ofReal (2 / ((p : ℝ) + 1))
      have hr_tendsto : Tendsto r_seq atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
        have h1 : Tendsto (fun p : ℕ => (1 : ℝ) / ((p : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h1.const_mul 2
      have hbound := Measure.hausdorffMeasure_le_liminf_sum j (sectionSet V K x) r_seq hr_tendsto
        (fun p (b : s p) => Metric.ball (ratPoint b.1.1) (b.1.2 : ℝ))
        (Eventually.of_forall fun p b => by
          have hb := (hs_good p).1 b.1 b.2
          have hbpos : (0 : ℝ) ≤ (b.1.2 : ℝ) := by exact_mod_cast le_of_lt hb.1
          calc Metric.ediam (Metric.ball (ratPoint b.1.1) (b.1.2 : ℝ))
              ≤ 2 * ENNReal.ofReal (b.1.2 : ℝ) := Metric.ediam_ball_le
            _ = ENNReal.ofReal (2 * (b.1.2 : ℝ)) := by
                rw [ENNReal.ofReal_mul (by norm_num)]; simp
            _ ≤ ENNReal.ofReal (2 / ((p : ℝ) + 1)) := by
                apply ENNReal.ofReal_le_ofReal
                have := hb.2
                linarith [show (2 : ℝ) * (1 / ((p : ℝ) + 1)) = 2 / ((p : ℝ) + 1) by ring])
        (Eventually.of_forall fun p => by
          have hcov := (hs_cov p).2
          intro z hz
          have := hcov hz
          simp only [U, Set.mem_iUnion, exists_prop] at this
          rcases this with ⟨b, hbs, hzb⟩
          exact Set.mem_iUnion.mpr ⟨⟨b, hbs⟩, hzb⟩)
      refine hbound.trans ?_
      refine liminf_le_of_le (by isBoundedDefault) fun c hc => ?_
      rcases hc.exists with ⟨p, hp⟩
      refine hp.trans ?_
      have hsum_le : ∑ b : s p, Metric.ediam (Metric.ball (ratPoint b.1.1) (b.1.2 : ℝ)) ^ j ≤
          ENNReal.ofReal (1 / ((q : ℝ) + 1)) := by
        calc ∑ b : s p, Metric.ediam (Metric.ball (ratPoint b.1.1) (b.1.2 : ℝ)) ^ j
            ≤ ∑ b : s p, ENNReal.ofReal ((2 * (b.1.2 : ℝ)) ^ j) := by
              refine Finset.sum_le_sum fun b _ => ?_
              have hb := (hs_good p).1 b.1 b.2
              have hbpos : (0 : ℝ) ≤ (b.1.2 : ℝ) := by exact_mod_cast le_of_lt hb.1
              have hed : Metric.ediam (Metric.ball (ratPoint b.1.1) (b.1.2 : ℝ)) ≤
                  ENNReal.ofReal (2 * (b.1.2 : ℝ)) := by
                calc Metric.ediam (Metric.ball (ratPoint b.1.1) (b.1.2 : ℝ))
                    ≤ 2 * ENNReal.ofReal (b.1.2 : ℝ) := Metric.ediam_ball_le
                  _ = ENNReal.ofReal (2 * (b.1.2 : ℝ)) := by
                      rw [ENNReal.ofReal_mul (by norm_num)]; simp
              calc Metric.ediam (Metric.ball (ratPoint b.1.1) (b.1.2 : ℝ)) ^ j
                  ≤ ENNReal.ofReal (2 * (b.1.2 : ℝ)) ^ j :=
                    ENNReal.rpow_le_rpow hed (le_of_lt hj)
                _ = ENNReal.ofReal ((2 * (b.1.2 : ℝ)) ^ j) :=
                    ENNReal.ofReal_rpow_of_nonneg (by positivity) (le_of_lt hj)
          _ = ENNReal.ofReal (∑ b : s p, (2 * (b.1.2 : ℝ)) ^ j) := by
              rw [ENNReal.ofReal_sum_of_nonneg]
              intro b _
              have hb := (hs_good p).1 b.1 b.2
              have hbpos : (0 : ℝ) ≤ (b.1.2 : ℝ) := by exact_mod_cast le_of_lt hb.1
              positivity
          _ = ENNReal.ofReal (∑ b ∈ s p, (2 * (b.2 : ℝ)) ^ j) := by
              congr 1
              exact Finset.sum_coe_sort (s p) (fun b => (2 * (b.2 : ℝ)) ^ j)
          _ ≤ ENNReal.ofReal (1 / ((q : ℝ) + 1)) :=
              ENNReal.ofReal_le_ofReal (le_of_lt (hs_good p).2)
      exact hsum_le
  rw [hNullEq]
  refine hK.measurableSet.inter (MeasurableSet.iInter fun p => MeasurableSet.iInter fun q => ?_)
  exact MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ => hCover_meas s

/-- Mass Distribution Principle in `ℝⁿ`: if a measure `μ` assigns positive mass to `E` and obeys
the `s`-ball bound `μ(closedBall x r) ≤ C * r^s` for all `r > 0`, then `dim_H(E) ≥ s`. -/
theorem mass_distribution_principle {n : ℕ} {μ : Measure (Euc n)} {E : Set (Euc n)}
    {s : ℝ} (hs : 0 ≤ s) {C : ℝ≥0} (hpos : 0 < μ E)
    (hball : ∀ (x : Euc n) (r : ℝ), 0 < r →
      μ (Metric.closedBall x r) ≤ (C : ℝ≥0∞) * ENNReal.ofReal (r ^ s)) :
    ENNReal.ofReal s ≤ dimH E := by
  by_cases hC0 : C = 0
  · exfalso
    have hzero : μ E = 0 := by
      have hcov : E ⊆ ⋃ m : ℕ, Metric.closedBall (0 : Euc n) ((m : ℝ) + 1) := by
        intro x _
        obtain ⟨m, hm⟩ := exists_nat_gt (dist x 0)
        exact Set.mem_iUnion.mpr ⟨m, by rw [Metric.mem_closedBall]; linarith⟩
      have h1 : μ E ≤ ∑' m : ℕ, μ (Metric.closedBall (0 : Euc n) ((m : ℝ) + 1)) :=
        (measure_mono hcov).trans (measure_iUnion_le _)
      have h2 : ∀ m : ℕ, μ (Metric.closedBall (0 : Euc n) ((m : ℝ) + 1)) = 0 := by
        intro m
        have := hball 0 ((m : ℝ) + 1) (by positivity)
        rw [hC0] at this
        simpa using this
      simp [h2] at h1
      exact h1
    exact (ne_of_gt hpos) hzero
  · have hC_pos : (0 : ℝ≥0∞) < (C : ℝ≥0∞) := by
      exact_mod_cast pos_iff_ne_zero.mpr hC0
    have hle : ((C : ℝ≥0∞)⁻¹ • μ) ≤ μH[s] := by
      refine Measure.le_hausdorffMeasure s _ 1 zero_lt_one fun A hA => ?_
      by_cases hne : A.Nonempty
      · obtain ⟨x, hx⟩ := hne
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        have hA_fin : Metric.ediam A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hA
        by_cases hdiam0 : Metric.ediam A = 0
        · -- A is a subsingleton {x}; ball of arbitrary tiny radius r > 0 bounds μ A
          have hsub : ∀ r : ℝ, 0 < r → A ⊆ Metric.closedBall x r := by
            intro r hr y hy
            rw [Metric.mem_closedBall]
            have hed : edist y x = 0 := le_antisymm
              ((Metric.edist_le_ediam_of_mem hy hx).trans hdiam0.le) bot_le
            have hdist0 : dist y x = 0 := by
              rw [edist_dist] at hed
              exact (ENNReal.ofReal_eq_zero.mp hed).antisymm dist_nonneg
            rw [hdist0]
            exact le_of_lt hr
          by_cases hs0 : s = 0
          · subst hs0
            have h1 := (measure_mono (hsub 1 zero_lt_one)).trans (hball x 1 zero_lt_one)
            rw [Real.rpow_zero, ENNReal.ofReal_one, mul_one] at h1
            calc (C : ℝ≥0∞)⁻¹ * μ A ≤ (C : ℝ≥0∞)⁻¹ * (C : ℝ≥0∞) := by gcongr
              _ = 1 := ENNReal.inv_mul_cancel (ne_of_gt hC_pos) ENNReal.coe_ne_top
              _ = Metric.ediam A ^ (0 : ℝ) := by simp
          · have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
            have hμA0 : μ A = 0 := by
              apply le_antisymm _ bot_le
              refine le_of_forall_pos_le_add fun ε hε => ?_
              simp only [bot_eq_zero, zero_add]
              by_cases hε_top : ε = ⊤
              · simp [hε_top]
              · have hr_pos : 0 < ((ε.toReal / (C : ℝ)) ^ (1 / s)) := by
                  have hC_real : (0 : ℝ) < (C : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hC0
                  have hε_real : 0 < ε.toReal := ENNReal.toReal_pos (ne_of_gt hε) hε_top
                  exact Real.rpow_pos_of_pos (div_pos hε_real hC_real) _
                have h1 := (measure_mono (hsub _ hr_pos)).trans (hball x _ hr_pos)
                have hC_real : (0 : ℝ) < (C : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hC0
                have hε_real : 0 < ε.toReal := ENNReal.toReal_pos (ne_of_gt hε) hε_top
                rw [← Real.rpow_mul (le_of_lt (div_pos hε_real hC_real)),
                  one_div_mul_cancel (ne_of_gt hs_pos), Real.rpow_one] at h1
                have h2 : (C : ℝ≥0∞) * ENNReal.ofReal (ε.toReal / (C : ℝ)) = ε := by
                  rw [ENNReal.ofReal_div_of_pos hC_real, ENNReal.ofReal_toReal hε_top,
                    ENNReal.ofReal_coe_nnreal,
                    ENNReal.mul_div_cancel (ne_of_gt hC_pos) ENNReal.coe_ne_top]
                exact h1.trans h2.le
            simp [hμA0]
        · have hd_pos : 0 < (Metric.ediam A).toReal :=
            ENNReal.toReal_pos hdiam0 hA_fin
          have hsub : A ⊆ Metric.closedBall x (Metric.ediam A).toReal := by
            intro y hy
            rw [Metric.mem_closedBall]
            have hto := ENNReal.toReal_mono hA_fin (Metric.edist_le_ediam_of_mem hy hx)
            rwa [edist_dist, ENNReal.toReal_ofReal dist_nonneg] at hto
          have h1 := (measure_mono hsub).trans (hball x (Metric.ediam A).toReal hd_pos)
          have h2 : ENNReal.ofReal ((Metric.ediam A).toReal ^ s) = Metric.ediam A ^ s := by
            rw [← ENNReal.ofReal_rpow_of_nonneg (le_of_lt hd_pos) hs,
              ENNReal.ofReal_toReal hA_fin]
          rw [h2] at h1
          calc (C : ℝ≥0∞)⁻¹ * μ A ≤ (C : ℝ≥0∞)⁻¹ * ((C : ℝ≥0∞) * Metric.ediam A ^ s) := by gcongr
            _ = ((C : ℝ≥0∞)⁻¹ * (C : ℝ≥0∞)) * Metric.ediam A ^ s := by rw [mul_assoc]
            _ = Metric.ediam A ^ s := by
                rw [ENNReal.inv_mul_cancel (ne_of_gt hC_pos) ENNReal.coe_ne_top, one_mul]
      · rw [Set.not_nonempty_iff_eq_empty.mp hne]
        simp
    have hμH_pos : 0 < μH[s] E := by
      have hsmul_pos : 0 < ((C : ℝ≥0∞)⁻¹ • μ) E := by
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.coe_ne_top) (ne_of_gt hpos)
      exact lt_of_lt_of_le hsmul_pos (hle E)
    set s' : ℝ≥0 := ⟨s, hs⟩
    have hs'_eq : (s' : ℝ) = s := rfl
    have hne0 : μH[(s' : ℝ)] E ≠ 0 := ne_of_gt hμH_pos
    have hdim := le_dimH_of_hausdorffMeasure_ne_zero hne0
    rwa [ENNReal.ofReal_eq_coe_nnreal hs]

/-- If a finite measure `μ` gives positive mass to `E` and has lower local dimension at least `s`
`μ`-almost everywhere on `E`, then `dim_H(E) ≥ s`. -/
theorem dimH_ge_of_ae_lower_local_dim {n : ℕ} {μ : Measure (Euc n)} [IsFiniteMeasure μ]
    {E : Set (Euc n)} (hE_meas : MeasurableSet E) (hpos : 0 < μ E) {s : ℝ} (hs : 0 ≤ s)
    (hloc : ∀ t : ℝ, 0 ≤ t → t < s → ∀ᵐ x ∂(μ.restrict E),
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
        μ (Metric.closedBall x r) ≤ ENNReal.ofReal (r ^ t)) :
    ENNReal.ofReal s ≤ dimH E := by
  by_cases hs0 : s = 0
  · subst hs0; simp
  · have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
    -- Show ENNReal.ofReal t ≤ dimH E for every 0 ≤ t < s
    suffices hlt : ∀ t : ℝ, 0 ≤ t → t < s → ENNReal.ofReal t ≤ dimH E by
      by_contra hnot
      push Not at hnot
      have hne_top : dimH E ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hnot (le_of_lt ENNReal.ofReal_lt_top))
      have hreal : (dimH E).toReal < s := by
        rw [← ENNReal.toReal_ofReal hs]
        exact (ENNReal.toReal_lt_toReal hne_top ENNReal.ofReal_ne_top).mpr hnot
      set t := max 0 (((dimH E).toReal + s) / 2)
      have ht0 : 0 ≤ t := le_max_left _ _
      have hts : t < s := max_lt hs_pos (by linarith)
      have hdt : dimH E < ENNReal.ofReal t := by
        rw [← ENNReal.toReal_lt_toReal hne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ht0]
        exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
      exact not_lt_of_ge (hlt t ht0 hts) hdt
    intro t ht0 hts
    have hae := hloc t ht0 hts
    -- Exhaust by countable union over k : ℕ with r₀ = 1 / (k + 1)
    let A : ℕ → Set (Euc n) := fun k =>
      {x ∈ E | ∀ r : ℝ, 0 < r → r ≤ 1 / ((k : ℝ) + 1) →
        μ (Metric.closedBall x r) ≤ ENNReal.ofReal (r ^ t)}
    have hcov : ∀ᵐ x ∂(μ.restrict E), x ∈ ⋃ k : ℕ, A k := by
      filter_upwards [hae, ae_restrict_mem hE_meas] with x hx hxE
      rcases hx with ⟨r₀, hr₀, hbound⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr₀
      exact Set.mem_iUnion.mpr ⟨k, hxE, fun r hr hle => hbound r hr (hle.trans (le_of_lt hk))⟩
    have hμU : μ (⋃ k : ℕ, A k) ≥ μ E := by
      have h1 : (μ.restrict E) (⋃ k : ℕ, A k) = (μ.restrict E) Set.univ :=
        measure_congr (Filter.eventuallyEqSet_univ.mpr hcov)
      rw [Measure.restrict_apply_univ] at h1
      have hsub : (⋃ k : ℕ, A k) ⊆ E := Set.iUnion_subset fun k _ hx => hx.1
      rw [Measure.restrict_apply' hE_meas, Set.inter_eq_left.mpr hsub] at h1
      exact h1.ge
    have hex : ∃ k : ℕ, 0 < μ (A k) := by
      by_contra hall
      push Not at hall
      have hzero : μ (⋃ k : ℕ, A k) = 0 := by
        apply le_antisymm _ bot_le
        calc μ (⋃ k : ℕ, A k) ≤ ∑' k : ℕ, μ (A k) := measure_iUnion_le _
          _ = 0 := by
              have h0 : ∀ i : ℕ, μ (A i) = 0 := fun i => le_antisymm (hall i) bot_le
              simp [h0]
      have : μ E ≤ 0 := hμU.trans hzero.le
      exact not_lt_of_ge this hpos
    obtain ⟨k, hk_pos⟩ := hex
    -- On μ' = μ.restrict (A k), prove uniform t-ball bound for all r > 0
    set μ' : Measure (Euc n) := μ.restrict (A k)
    have hμ'pos : 0 < μ' E := by
      have hsub : A k ⊆ E := fun _ hx => hx.1
      rw [Measure.restrict_apply hE_meas, Set.inter_eq_right.mpr hsub]
      exact hk_pos
    have hμ_fin : μ Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
    set C_real : ℝ := max (2 ^ t) ((μ Set.univ).toReal * (2 * ((k : ℝ) + 1)) ^ t)
    have hC_nn : 0 ≤ C_real := le_max_of_le_left (by positivity)
    set C : ℝ≥0 := ⟨C_real, hC_nn⟩
    refine mass_distribution_principle ht0 hμ'pos (C := C) fun x r hr => ?_
    by_cases hhit : (Metric.closedBall x r ∩ A k).Nonempty
    · obtain ⟨y, hyB, hyA⟩ := hhit
      by_cases hr_small : 2 * r ≤ 1 / ((k : ℝ) + 1)
      · have hsub : Metric.closedBall x r ∩ A k ⊆ Metric.closedBall y (2 * r) := by
          intro z ⟨hzB, _⟩
          rw [Metric.mem_closedBall] at hzB hyB ⊢
          calc dist z y ≤ dist z x + dist x y := dist_triangle _ _ _
            _ = dist z x + dist y x := by rw [dist_comm x y]
            _ ≤ r + r := add_le_add hzB hyB
            _ = 2 * r := by ring
        calc μ' (Metric.closedBall x r)
            = μ (Metric.closedBall x r ∩ A k) :=
              Measure.restrict_apply Metric.isClosed_closedBall.measurableSet
          _ ≤ μ (Metric.closedBall y (2 * r)) := measure_mono hsub
          _ ≤ ENNReal.ofReal ((2 * r) ^ t) := hyA.2 (2 * r) (by positivity) hr_small
          _ = ENNReal.ofReal (2 ^ t) * ENNReal.ofReal (r ^ t) := by
              rw [Real.mul_rpow (by norm_num) (le_of_lt hr), ENNReal.ofReal_mul (by positivity)]
          _ ≤ (C : ℝ≥0∞) * ENNReal.ofReal (r ^ t) := by
              gcongr
              rw [← ENNReal.ofReal_coe_nnreal]
              exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
      · push Not at hr_small
        have hr_ge : 1 / (2 * ((k : ℝ) + 1)) ≤ r := by
          have : 1 / ((k : ℝ) + 1) < 2 * r := hr_small
          have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          rw [div_le_iff₀ (by positivity)]
          have h1 : 1 < 2 * r * ((k : ℝ) + 1) := by
            have := (div_lt_iff₀ hkpos).mp hr_small
            linarith
          linarith
        calc μ' (Metric.closedBall x r)
            ≤ μ Set.univ := by
              rw [Measure.restrict_apply Metric.isClosed_closedBall.measurableSet]
              exact measure_mono (Set.subset_univ _)
          _ = ENNReal.ofReal (μ Set.univ).toReal := (ENNReal.ofReal_toReal hμ_fin).symm
          _ ≤ ENNReal.ofReal (((μ Set.univ).toReal * (2 * ((k : ℝ) + 1)) ^ t) * r ^ t) := by
              apply ENNReal.ofReal_le_ofReal
              have hprod : 1 ≤ (2 * ((k : ℝ) + 1)) ^ t * r ^ t := by
                rw [← Real.mul_rpow (by positivity) (le_of_lt hr)]
                have h1 : 1 ≤ 2 * ((k : ℝ) + 1) * r := by
                  have := (div_le_iff₀ (show (0 : ℝ) < 2 * ((k : ℝ) + 1) by positivity)).mp hr_ge
                  linarith
                exact Real.one_le_rpow h1 ht0
              nlinarith [ENNReal.toReal_nonneg (a := μ Set.univ)]
          _ = ENNReal.ofReal ((μ Set.univ).toReal * (2 * ((k : ℝ) + 1)) ^ t) *
                ENNReal.ofReal (r ^ t) := by
              rw [ENNReal.ofReal_mul (by positivity)]
          _ ≤ (C : ℝ≥0∞) * ENNReal.ofReal (r ^ t) := by
              gcongr
              rw [← ENNReal.ofReal_coe_nnreal]
              exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
    · rw [Set.not_nonempty_iff_eq_empty] at hhit
      have : μ' (Metric.closedBall x r) = 0 := by
        rw [Measure.restrict_apply Metric.isClosed_closedBall.measurableSet, hhit, measure_empty]
      simp [this]

end NullAffineSections
end
