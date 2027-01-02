-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullAffineSections.Grassmannian
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section

namespace NullAffineSections

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

/-! ### 1. Suslin's theorem: analytic sets are universally (null-)measurable -/

/-- For any continuous `f : (ℕ → ℕ) → α` into a first-countable T2 space `α`, any finite Borel
measure `μ` on `α`, and any `ε > 0`, there exists a compact `K ⊆ range f` with
`μ (range f) ≤ μ K + ε`. -/
lemma exists_isCompact_subset_range_measure_ge {α : Type*} [TopologicalSpace α]
    [FirstCountableTopology α] [T2Space α] [MeasurableSpace α]
    [BorelSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {f : (ℕ → ℕ) → α} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set α, IsCompact K ∧ K ⊆ Set.range f ∧
      μ (Set.range f) ≤ μ K + ENNReal.ofReal ε := by
  let A : (n : ℕ) → (Fin n → ℕ) → Set (ℕ → ℕ) :=
    fun n l => {x : ℕ → ℕ | ∀ i : Fin n, x i ≤ l i}
  let P : (n : ℕ) → (Fin n → ℕ) → Prop :=
    fun n l => μ (Set.range f) ≤ μ (f '' A n l) + ENNReal.ofReal (ε * (1 - (1 / 2 : ℝ) ^ n))
  have hstep : ∀ (n : ℕ) (l : Fin n → ℕ), P n l →
      ∃ m : ℕ, P (n + 1) (Fin.snoc l m) := by
    intro n l hl
    let B : ℕ → Set (ℕ → ℕ) := fun m => A (n + 1) (Fin.snoc l m)
    have hB_mono : Monotone (fun m => f '' B m) := by
      intro m₁ m₂ hm
      refine Set.image_mono fun x hx i => ?_
      refine Fin.lastCases ?_ (fun j => ?_) i
      · have := hx (Fin.last n)
        rw [Fin.snoc_last] at this ⊢
        exact this.trans hm
      · have := hx j.castSucc
        simpa [Fin.snoc_castSucc] using this
    have hB_union : f '' A n l = ⋃ m : ℕ, f '' B m := by
      ext y
      simp only [Set.mem_image, Set.mem_iUnion, A, B, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨x n, x, fun i => ?_, rfl⟩
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [Fin.snoc_last]
        · simpa [Fin.snoc_castSucc] using hx j
      · rintro ⟨m, x, hx, rfl⟩
        refine ⟨x, fun j => ?_, rfl⟩
        simpa [Fin.snoc_castSucc] using hx j.castSucc
    have hsup : μ (f '' A n l) = ⨆ m : ℕ, μ (f '' B m) := by
      rw [hB_union, hB_mono.measure_iUnion]
    set δ : ℝ≥0∞ := ENNReal.ofReal (ε * (1 / 2 : ℝ) ^ (n + 1))
    have hδ_pos : 0 < δ := ENNReal.ofReal_pos.mpr (by positivity)
    have hsum_eq : ENNReal.ofReal (ε * (1 - (1 / 2 : ℝ) ^ n)) + δ =
        ENNReal.ofReal (ε * (1 - (1 / 2 : ℝ) ^ (n + 1))) := by
      have h1 : 0 ≤ ε * (1 - (1 / 2 : ℝ) ^ n) := by
        have hpow : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith
      rw [← ENNReal.ofReal_add h1 (by positivity)]
      congr 1; rw [pow_succ]; ring
    by_cases h0 : μ (f '' A n l) = 0
    · refine ⟨0, ?_⟩
      change μ (Set.range f) ≤ μ (f '' B 0) + ENNReal.ofReal (ε * (1 - (1 / 2 : ℝ) ^ (n + 1)))
      calc μ (Set.range f)
          ≤ μ (f '' A n l) + ENNReal.ofReal (ε * (1 - (1 / 2 : ℝ) ^ n)) := hl
        _ = 0 + ENNReal.ofReal (ε * (1 - (1 / 2 : ℝ) ^ n)) := by rw [h0]
        _ ≤ μ (f '' B 0) + (ENNReal.ofReal (ε * (1 - (1 / 2 : ℝ) ^ n)) + δ) := by
            rw [zero_add]
            exact le_add_of_nonneg_of_le bot_le le_self_add
        _ = μ (f '' B 0) + ENNReal.ofReal (ε * (1 - (1 / 2 : ℝ) ^ (n + 1))) := by rw [hsum_eq]
    · have hlt : μ (f '' A n l) - δ < μ (f '' A n l) :=
        ENNReal.sub_lt_self (measure_ne_top μ _) h0 hδ_pos.ne'
      rw [hsup] at hlt
      rcases lt_iSup_iff.mp hlt with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      change μ (Set.range f) ≤ μ (f '' B m) + ENNReal.ofReal (ε * (1 - (1 / 2 : ℝ) ^ (n + 1)))
      rw [← hsup] at hm
      have hle : μ (f '' A n l) ≤ μ (f '' B m) + δ :=
        tsub_le_iff_right.mp (le_of_lt hm)
      calc μ (Set.range f)
          ≤ μ (f '' A n l) + ENNReal.ofReal (ε * (1 - (1 / 2 : ℝ) ^ n)) := hl
        _ ≤ (μ (f '' B m) + δ) + ENNReal.ofReal (ε * (1 - (1 / 2 : ℝ) ^ n)) := by gcongr
        _ = μ (f '' B m) + (ENNReal.ofReal (ε * (1 - (1 / 2 : ℝ) ^ n)) + δ) := by ring
        _ = μ (f '' B m) + ENNReal.ofReal (ε * (1 - (1 / 2 : ℝ) ^ (n + 1))) := by rw [hsum_eq]
  -- Build coherent sequence of prefixes by recursion
  let seq : (n : ℕ) → {l : Fin n → ℕ // P n l} :=
    Nat.rec
      ⟨fun i => i.elim0, by
        change μ (Set.range f) ≤ μ (f '' A 0 _) + ENNReal.ofReal (ε * (1 - (1 / 2 : ℝ) ^ 0))
        have hA0 : f '' A 0 (fun i => i.elim0) = Set.range f := by
          ext y
          simp [A]
        rw [hA0]; simp⟩
      (fun n prev =>
        ⟨Fin.snoc prev.1 (Classical.choose (hstep n prev.1 prev.2)),
         Classical.choose_spec (hstep n prev.1 prev.2)⟩)
  let a : ℕ → ℕ := fun n => (seq (n + 1)).1 (Fin.last n)
  have hseq_eq : ∀ (n : ℕ) (i : Fin n), (seq n).1 i = a i.1 := by
    intro n
    induction n with
    | zero => intro i; exact i.elim0
    | succ n ih =>
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rfl
      · change Fin.snoc (α := fun _ => ℕ) (seq n).1
            (Classical.choose (hstep n (seq n).1 (seq n).2)) j.castSucc = a j.1
        rw [Fin.snoc_castSucc]
        exact ih j
  let C : Set (ℕ → ℕ) := Set.pi Set.univ (fun i : ℕ => Set.Iic (a i))
  have hC_compact : IsCompact C :=
    isCompact_univ_pi fun i => (Set.finite_Iic (a i)).isCompact
  refine ⟨f '' C, hC_compact.image hf, Set.image_subset_range f C, ?_⟩
  -- Prove f '' C = ⋂ n, closure (f '' A n (seq n).1)
  have hInter_eq : f '' C = ⋂ n : ℕ, closure (f '' A n (seq n).1) := by
    apply le_antisymm
    · rw [Set.subset_iInter_iff]
      intro n
      refine (Set.image_mono ?_).trans subset_closure
      intro x hx i
      rw [hseq_eq n i]
      exact hx i (Set.mem_univ _)
    · intro y hy
      rw [Set.mem_iInter] at hy
      obtain ⟨U, hU_basis⟩ := Filter.exists_antitone_basis (𝓝 y)
      have happrox : ∀ n : ℕ, ∃ x ∈ A n (seq n).1, f x ∈ U n := by
        intro n
        have hmem_nhds : U n ∈ 𝓝 y := hU_basis.mem n
        obtain ⟨z, hzU, hz_mem⟩ := mem_closure_iff_nhds.mp (hy n) (U n) hmem_nhds
        rcases hz_mem with ⟨x, hx, rfl⟩
        exact ⟨x, hx, hzU⟩
      choose x hxA hxU using happrox
      let b : ℕ → ℕ := fun i => max (a i) ((Finset.range (i + 1)).sup (fun n => x n i))
      let K_box : Set (ℕ → ℕ) := Set.pi Set.univ (fun i : ℕ => Set.Iic (b i))
      have hK_box_compact : IsCompact K_box :=
        isCompact_univ_pi fun i => (Set.finite_Iic (b i)).isCompact
      have hx_mem : ∀ n : ℕ, x n ∈ K_box := by
        intro n i _
        change x n i ≤ b i
        by_cases hni : n ≤ i
        · refine le_trans ?_ (le_max_right _ _)
          exact Finset.le_sup (f := fun m => x m i) (Finset.mem_range.mpr (by omega))
        · push Not at hni
          refine le_trans ?_ (le_max_left _ _)
          have := hxA n ⟨i, hni⟩
          rwa [hseq_eq n ⟨i, hni⟩] at this
      obtain ⟨x_lim, hx_lim_box, φ, hφ_mono, hφ_tendsto⟩ :=
        hK_box_compact.tendsto_subseq hx_mem
      have hx_lim_C : x_lim ∈ C := by
        intro i _
        change x_lim i ≤ a i
        have hcoord : Tendsto (fun k => x (φ k) i) atTop (𝓝 (x_lim i)) :=
          (continuous_apply i).continuousAt.tendsto.comp hφ_tendsto
        have hev_eq : ∀ᶠ k in atTop, x (φ k) i = x_lim i := by
          rw [nhds_discrete, tendsto_pure] at hcoord
          exact hcoord
        have hev_gt : ∀ᶠ k in atTop, i < φ k :=
          (hφ_mono.tendsto_atTop).eventually (Filter.eventually_gt_atTop i)
        obtain ⟨k, hk_eq, hk_gt⟩ := (hev_eq.and hev_gt).exists
        rw [← hk_eq]
        have := hxA (φ k) ⟨i, hk_gt⟩
        rwa [hseq_eq (φ k) ⟨i, hk_gt⟩] at this
      have hfy_lim : Tendsto (fun k => f (x (φ k))) atTop (𝓝 (f x_lim)) :=
        hf.continuousAt.tendsto.comp hφ_tendsto
      have hfy_y : Tendsto (fun k => f (x (φ k))) atTop (𝓝 y) := by
        rw [hU_basis.tendsto_right_iff]
        intro N _
        rw [Filter.eventually_atTop]
        refine ⟨N, fun k hk => ?_⟩
        have hφk : N ≤ φ k := hk.trans (hφ_mono.id_le k)
        exact hU_basis.antitone hφk (hxU (φ k))
      have hyeq : f x_lim = y := tendsto_nhds_unique hfy_lim hfy_y
      exact ⟨x_lim, hx_lim_C, hyeq⟩
  -- Continuity from above on closed decreasing sets closure (f '' A n (seq n).1)
  have hanti : Antitone (fun n => closure (f '' A n (seq n).1)) := by
    intro n₁ n₂ hle
    refine closure_mono (Set.image_mono fun x hx i => ?_)
    have h1 := hx (Fin.castLE hle i)
    rw [hseq_eq n₂ (Fin.castLE hle i)] at h1
    rwa [hseq_eq n₁ i]
  rw [hInter_eq, hanti.measure_iInter (fun n => isClosed_closure.nullMeasurableSet)
    ⟨0, measure_ne_top μ _⟩]
  -- For every n, μ (range f) ≤ μ (closure (f '' A n (seq n).1)) + ofReal ε
  have hbound : ∀ n : ℕ, μ (Set.range f) ≤
      μ (closure (f '' A n (seq n).1)) + ENNReal.ofReal ε := by
    intro n
    have h1 := (seq n).2
    have h2 : ENNReal.ofReal (ε * (1 - (1 / 2 : ℝ) ^ n)) ≤ ENNReal.ofReal ε := by
      apply ENNReal.ofReal_le_ofReal
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
    calc μ (Set.range f)
        ≤ μ (f '' A n (seq n).1) + ENNReal.ofReal (ε * (1 - (1 / 2 : ℝ) ^ n)) := h1
      _ ≤ μ (closure (f '' A n (seq n).1)) + ENNReal.ofReal ε :=
          add_le_add (measure_mono subset_closure) h2
  rw [ENNReal.iInf_add]
  exact le_iInf hbound

/-- Suslin's theorem for finite Borel measures on a first-countable T2 space: every analytic set
is null-measurable. -/
theorem analyticSet_nullMeasurableSet_of_isFiniteMeasure {α : Type*} [TopologicalSpace α]
    [FirstCountableTopology α] [T2Space α] [MeasurableSpace α] [BorelSpace α]
    (μ : Measure α) [IsFiniteMeasure μ]
    {s : Set α} (hs : AnalyticSet s) :
    NullMeasurableSet s μ := by
  by_cases hne : s.Nonempty
  · obtain ⟨β, _, _, f, hf_cont, hf_range⟩ := analyticSet_iff_exists_polishSpace_range.mp hs
    have hβ_ne : Nonempty β := by
      obtain ⟨y, hy⟩ := hne
      rw [← hf_range] at hy
      rcases hy with ⟨b, _⟩
      exact ⟨b⟩
    obtain ⟨g, hg_cont, hg_surj⟩ := PolishSpace.exists_nat_nat_continuous_surjective β
    have hfg_range : Set.range (f ∘ g) = s := by
      rw [Set.range_comp, hg_surj.range_eq, Set.image_univ, hf_range]
    have hcov : ∀ q : ℕ, ∃ K : Set α, IsCompact K ∧ K ⊆ s ∧
        μ s ≤ μ K + ENNReal.ofReal (1 / ((q : ℝ) + 1)) := by
      intro q
      rw [← hfg_range]
      exact exists_isCompact_subset_range_measure_ge μ (hf_cont.comp hg_cont) (by positivity)
    choose K hK_comp hK_sub hK_meas using hcov
    let B : Set α := ⋃ q : ℕ, K q
    have hB_meas : MeasurableSet B :=
      MeasurableSet.iUnion fun q => (hK_comp q).measurableSet
    have hB_sub : B ⊆ s := Set.iUnion_subset hK_sub
    have hμB_eq : μ B = μ s := by
      apply le_antisymm (measure_mono hB_sub)
      have hle : ∀ q : ℕ, μ s ≤ μ B + ENNReal.ofReal (1 / ((q : ℝ) + 1)) := fun q =>
        (hK_meas q).trans (add_le_add (measure_mono (Set.subset_iUnion K q)) le_rfl)
      by_contra hlt
      push Not at hlt
      have hfin : μ s ≠ ⊤ := measure_ne_top μ s
      have hB_fin : μ B ≠ ⊤ := measure_ne_top μ B
      have hreal : (μ B).toReal < (μ s).toReal :=
        (ENNReal.toReal_lt_toReal hB_fin hfin).mpr hlt
      obtain ⟨q, hq⟩ := exists_nat_one_div_lt (sub_pos.mpr hreal)
      have hq' := hle q
      have hq_real := (ENNReal.toReal_le_toReal hfin
        (ENNReal.add_ne_top.mpr ⟨hB_fin, ENNReal.ofReal_ne_top⟩)).mpr hq'
      rw [ENNReal.toReal_add hB_fin ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by positivity)] at hq_real
      linarith
    have hdiff_zero : μ (s \ B) = 0 := by
      have hsub_to : s \ B ⊆ toMeasurable μ s \ B :=
        Set.sdiff_subset_sdiff_left (subset_toMeasurable μ s)
      refine measure_mono_null hsub_to ?_
      rw [measure_sdiff (hB_sub.trans (subset_toMeasurable μ s)) hB_meas.nullMeasurableSet
        (measure_ne_top μ B), measure_toMeasurable, hμB_eq, tsub_self]
    have hEq : s = B ∪ (s \ B) := (Set.union_sdiff_cancel hB_sub).symm
    rw [hEq]
    exact hB_meas.nullMeasurableSet.union (NullMeasurableSet.of_null hdiff_zero)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact MeasurableSet.empty.nullMeasurableSet

/-- Suslin's theorem for `SigmaFinite` Borel measures on a first-countable T2 space. -/
theorem analyticSet_nullMeasurableSet {α : Type*} [TopologicalSpace α]
    [FirstCountableTopology α] [T2Space α] [MeasurableSpace α] [BorelSpace α]
    (μ : Measure α) [SigmaFinite μ]
    {s : Set α} (hs : AnalyticSet s) :
    NullMeasurableSet s μ := by
  have hpiece : ∀ n : ℕ, ∃ t : Set α, MeasurableSet t ∧
      (s ∩ spanningSets μ n) =ᵐ[μ] t := by
    intro n
    have : IsFiniteMeasure (μ.restrict (spanningSets μ n)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_spanningSets_lt_top μ n⟩
    have hnm := analyticSet_nullMeasurableSet_of_isFiniteMeasure (μ.restrict (spanningSets μ n)) hs
    obtain ⟨t, ht_meas, hst⟩ := hnm
    refine ⟨t ∩ spanningSets μ n, ht_meas.inter (measurableSet_spanningSets μ n), ?_⟩
    have hst' := ae_eq_set.mp hst
    rw [Measure.restrict_apply' (measurableSet_spanningSets μ n),
      Measure.restrict_apply' (measurableSet_spanningSets μ n)] at hst'
    refine ae_eq_set.mpr ⟨?_, ?_⟩
    · refine measure_mono_null ?_ hst'.1
      intro x ⟨⟨hxs, hxn⟩, hnot⟩
      exact ⟨⟨hxs, fun hxt => hnot ⟨hxt, hxn⟩⟩, hxn⟩
    · refine measure_mono_null ?_ hst'.2
      intro x ⟨⟨hxt, hxn⟩, hnot⟩
      exact ⟨⟨hxt, fun hxs => hnot ⟨hxs, hxn⟩⟩, hxn⟩
  choose t ht_meas ht_ae using hpiece
  refine ⟨⋃ n, t n, MeasurableSet.iUnion ht_meas, ?_⟩
  have hEq : s = ⋃ n, (s ∩ spanningSets μ n) := by
    rw [← Set.inter_iUnion, iUnion_spanningSets, Set.inter_univ]
  rw [hEq]
  refine ae_eq_set.mpr ⟨?_, ?_⟩
  · refine measure_mono_null (t := ⋃ n, (s ∩ spanningSets μ n) \ t n) ?_
      (measure_iUnion_null fun n => (ae_eq_set.mp (ht_ae n)).1)
    intro x ⟨hxU, hnot⟩
    rcases Set.mem_iUnion.mp hxU with ⟨n, hn⟩
    exact Set.mem_iUnion.mpr ⟨n, hn, fun htn => hnot (Set.mem_iUnion.mpr ⟨n, htn⟩)⟩
  · refine measure_mono_null (t := ⋃ n, t n \ (s ∩ spanningSets μ n)) ?_
      (measure_iUnion_null fun n => (ae_eq_set.mp (ht_ae n)).2)
    intro x ⟨hxU, hnot⟩
    rcases Set.mem_iUnion.mp hxU with ⟨n, hn⟩
    exact Set.mem_iUnion.mpr ⟨n, hn, fun hsn => hnot (Set.mem_iUnion.mpr ⟨n, hsn⟩)⟩

/-! ### 2. Joint Borel measurability of singleton and null sections -/

lemma continuous_orthoAction (n : ℕ) :
    Continuous (fun p : OrthoGroup n × Euc n => orthoLinearEquiv p.1 p.2) := by
  refine (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp ?_
  refine continuous_pi fun i => ?_
  change Continuous (fun p : OrthoGroup n × Euc n => ∑ j : Fin n, p.1.1 i j * p.2 j)
  refine Finset.induction_on (Finset.univ : Finset (Fin n))
    (by simpa using continuous_const) fun j s hj ih => ?_
  simp only [Finset.sum_insert hj]
  exact (((((continuous_apply j).comp (continuous_apply i)).comp
    ((continuous_subtypeVal : Continuous (fun h : OrthoGroup n => h.1)).comp
      continuous_fst))).mul
    ((EuclideanSpace.proj j).continuous.comp continuous_snd)).add ih

lemma measurable_orthoActionInv (n : ℕ) :
    Measurable (fun p : OrthoGroup n × Euc n => orthoLinearEquiv p.1⁻¹ p.2) := by
  have hinv_meas : Measurable (fun g : OrthoGroup n => g⁻¹) :=
    continuous_inv.measurable
  have hentry : ∀ i j : Fin n, Measurable (fun g : OrthoGroup n => g⁻¹.1 i j) := by
    intro i j
    have hcont : Continuous (fun g : OrthoGroup n => g.1 i j) := by
      have hsub : Continuous (fun g : OrthoGroup n => (g.1 : Fin n → Fin n → ℝ)) :=
        continuous_subtypeVal
      exact ((continuous_apply j).comp ((continuous_apply i).comp hsub))
    exact hcont.measurable.comp hinv_meas
  have hcoord : ∀ i : Fin n,
      Measurable (fun p : OrthoGroup n × Euc n => ∑ j : Fin n, p.1⁻¹.1 i j * p.2 j) := fun i =>
    Finset.measurable_sum Finset.univ fun j _ =>
      ((hentry i j).comp measurable_fst).mul
        ((EuclideanSpace.proj j).continuous.measurable.comp measurable_snd)
  have hpi : Measurable (fun p : OrthoGroup n × Euc n =>
      fun i : Fin n => ∑ j : Fin n, p.1⁻¹.1 i j * p.2 j) :=
    measurable_pi_iff.mpr hcoord
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.measurable.comp hpi

/-- For a compact set `K ⊆ ℝⁿ`, the joint singleton-section relation
`{(g, x) | x ∈ S_{g V₀}(K)}` is Borel measurable in `O(n) × ℝⁿ`. -/
theorem measurableSet_goodSingletonJoint (n k : ℕ) {K : Set (Euc n)} (hK : IsCompact K) :
    MeasurableSet {p : OrthoGroup n × Euc n |
      p.2 ∈ singletonSections (applyOrtho p.1 (stdSubspace n k)) K} := by
  let C : ℕ → Set (OrthoGroup n × Euc n × Euc n) := fun q =>
    {t | t.2.1 ∈ K ∧ t.2.2 ∈ K ∧
      orthoLinearEquiv t.1⁻¹ (t.2.2 - t.2.1) ∈ stdSubspace n k ∧
      (1 : ℝ) / ((q : ℝ) + 1) ≤ dist t.2.2 t.2.1}
  have hcont_inv : Continuous (fun p : OrthoGroup n × Euc n => orthoLinearEquiv p.1⁻¹ p.2) :=
    (continuous_orthoAction n).comp (continuous_fst.inv.prodMk continuous_snd)
  have hC_compact : ∀ q, IsCompact (C q) := by
    intro q
    have hclosed1 : IsClosed {t : OrthoGroup n × Euc n × Euc n |
        orthoLinearEquiv t.1⁻¹ (t.2.2 - t.2.1) ∈ stdSubspace n k} :=
      (isClosed_submodule (stdSubspace n k)).preimage
        (hcont_inv.comp
          (continuous_fst.prodMk ((continuous_snd.comp continuous_snd).sub
            (continuous_fst.comp continuous_snd))))
    have hclosed2 : IsClosed {t : OrthoGroup n × Euc n × Euc n |
        (1 : ℝ) / ((q : ℝ) + 1) ≤ dist t.2.2 t.2.1} :=
      isClosed_Ici.preimage ((continuous_snd.comp continuous_snd).dist
        (continuous_fst.comp continuous_snd))
    have hsub : C q = (Set.univ ×ˢ (K ×ˢ K)) ∩
        ({t | orthoLinearEquiv t.1⁻¹ (t.2.2 - t.2.1) ∈ stdSubspace n k} ∩
          {t | (1 : ℝ) / ((q : ℝ) + 1) ≤ dist t.2.2 t.2.1}) := by
      ext t; simp [C, and_assoc]
    rw [hsub]
    exact (isCompact_univ.prod (hK.prod hK)).inter_right (hclosed1.inter hclosed2)
  let π₁ : OrthoGroup n × Euc n × Euc n → OrthoGroup n × Euc n := fun t => (t.1, t.2.1)
  have hπ₁_cont : Continuous π₁ := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hmem_apply : ∀ (g : OrthoGroup n) (v : Euc n),
      v ∈ applyOrtho g (stdSubspace n k) ↔ orthoLinearEquiv g⁻¹ v ∈ stdSubspace n k := by
    intro g v
    simp only [applyOrtho, Submodule.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      change orthoLinearEquiv g⁻¹ (orthoLinearEquiv g w) ∈ stdSubspace n k
      rwa [← orthoLinearEquiv_mul, inv_mul_cancel, orthoLinearEquiv_one]
    · intro hv
      refine ⟨orthoLinearEquiv g⁻¹ v, hv, ?_⟩
      change orthoLinearEquiv g (orthoLinearEquiv g⁻¹ v) = v
      rw [← orthoLinearEquiv_mul, mul_inv_cancel, orthoLinearEquiv_one]
  have hEq : {p : OrthoGroup n × Euc n |
      p.2 ∈ singletonSections (applyOrtho p.1 (stdSubspace n k)) K} =
      (Set.univ ×ˢ K) \ ⋃ q : ℕ, π₁ '' C q := by
    ext ⟨g, x⟩
    simp only [singletonSections, sectionSet, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_prod,
      Set.mem_univ, true_and, Set.mem_iUnion, Set.mem_image, Prod.exists, π₁, C]
    constructor
    · rintro ⟨hxK, hsec⟩
      refine ⟨hxK, ?_⟩
      rintro ⟨q, g', a, b, ⟨_, hbK, hba, hdist⟩, hpair⟩
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      have hb_in : b ∈ K ∩ {y | y - a ∈ applyOrtho g' (stdSubspace n k)} :=
        ⟨hbK, (hmem_apply g' (b - a)).mpr hba⟩
      rw [hsec] at hb_in
      rw [Set.mem_singleton_iff.mp hb_in, dist_self] at hdist
      have hpos : (0 : ℝ) < 1 / ((q : ℝ) + 1) := by positivity
      linarith
    · rintro ⟨hxK, hno⟩
      refine ⟨hxK, ?_⟩
      ext y
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hyK, hyx⟩
        by_contra hne
        have hpos : 0 < dist y x := dist_pos.mpr hne
        obtain ⟨q, hq⟩ := exists_nat_one_div_lt hpos
        exact hno ⟨q, g, x, y, ⟨hxK, hyK, (hmem_apply g (y - x)).mp hyx, le_of_lt hq⟩, rfl⟩
      · rintro rfl
        exact ⟨hxK, by simp⟩
  rw [hEq]
  refine (MeasurableSet.univ.prod hK.measurableSet).diff (MeasurableSet.iUnion fun q => ?_)
  exact ((hC_compact q).image hπ₁_cont).measurableSet

/-- For a compact set `K ⊆ ℝⁿ` and `j > 0`, the joint null-section relation
`{(g, x) | x ∈ S^j_{g V₀}(K)}` is Borel measurable in `O(n) × ℝⁿ`. -/
theorem measurableSet_goodNullJoint (n k : ℕ) {j : ℝ} (hj : 0 < j)
    {K : Set (Euc n)} (hK : IsCompact K) :
    MeasurableSet {p : OrthoGroup n × Euc n |
      p.2 ∈ nullSections j (applyOrtho p.1 (stdSubspace n k)) K} := by
  let U : Finset ((Fin n → ℚ) × ℚ) → Set (Euc n) := fun s =>
    ⋃ b ∈ s, Metric.ball (ratPoint b.1) (b.2 : ℝ)
  have hU_open : ∀ s, IsOpen (U s) := fun s =>
    isOpen_biUnion fun b _ => Metric.isOpen_ball
  let GoodCover : ℕ → ℕ → Finset ((Fin n → ℚ) × ℚ) → Prop := fun p q s =>
    (∀ b ∈ s, (0 : ℚ) < b.2 ∧ (b.2 : ℝ) < (1 : ℝ) / ((p : ℝ) + 1)) ∧
    (∑ b ∈ s, (2 * (b.2 : ℝ)) ^ j < (1 : ℝ) / ((q : ℝ) + 1))
  let CoverSet : Finset ((Fin n → ℚ) × ℚ) → Set (OrthoGroup n × Euc n) := fun s =>
    {p | p.2 ∈ K ∧ sectionSet (applyOrtho p.1 (stdSubspace n k)) K p.2 ⊆ U s}
  have hmem_apply : ∀ (g : OrthoGroup n) (v : Euc n),
      v ∈ applyOrtho g (stdSubspace n k) ↔ orthoLinearEquiv g⁻¹ v ∈ stdSubspace n k := by
    intro g v
    simp only [applyOrtho, Submodule.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      change orthoLinearEquiv g⁻¹ (orthoLinearEquiv g w) ∈ stdSubspace n k
      rwa [← orthoLinearEquiv_mul, inv_mul_cancel, orthoLinearEquiv_one]
    · intro hv
      refine ⟨orthoLinearEquiv g⁻¹ v, hv, ?_⟩
      change orthoLinearEquiv g (orthoLinearEquiv g⁻¹ v) = v
      rw [← orthoLinearEquiv_mul, mul_inv_cancel, orthoLinearEquiv_one]
  have hCover_meas : ∀ s, MeasurableSet (CoverSet s) := by
    intro s
    let Bad : Set (OrthoGroup n × Euc n × Euc n) :=
      (Set.univ ×ˢ (K ×ˢ (K \ U s))) ∩
        {t | orthoLinearEquiv t.1⁻¹ (t.2.2 - t.2.1) ∈ stdSubspace n k}
    have hcont_inv : Continuous (fun p : OrthoGroup n × Euc n => orthoLinearEquiv p.1⁻¹ p.2) :=
      (continuous_orthoAction n).comp (continuous_fst.inv.prodMk continuous_snd)
    have hBad_compact : IsCompact Bad :=
      (isCompact_univ.prod (hK.prod (hK.diff (hU_open s)))).inter_right
        ((isClosed_submodule (stdSubspace n k)).preimage
          (hcont_inv.comp
            (continuous_fst.prodMk ((continuous_snd.comp continuous_snd).sub
              (continuous_fst.comp continuous_snd)))))
    let π₁ : OrthoGroup n × Euc n × Euc n → OrthoGroup n × Euc n := fun t => (t.1, t.2.1)
    have hπ₁_cont : Continuous π₁ := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
    have hEq : CoverSet s = (Set.univ ×ˢ K) \ π₁ '' Bad := by
      ext ⟨g, x⟩
      simp only [CoverSet, sectionSet, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_prod, Set.mem_univ,
        true_and, Set.mem_image, Prod.exists, Bad, Set.mem_inter_iff, Set.subset_def, π₁]
      constructor
      · rintro ⟨hxK, hsub⟩
        refine ⟨hxK, ?_⟩
        rintro ⟨g', a, b, ⟨⟨_, hbK, hbU⟩, hba⟩, hpair⟩
        rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        exact hbU (hsub b ⟨hbK, (hmem_apply g' (b - a)).mpr hba⟩)
      · rintro ⟨hxK, hno⟩
        refine ⟨hxK, fun y ⟨hyK, hyx⟩ => ?_⟩
        by_contra hyU
        exact hno ⟨g, x, y, ⟨⟨hxK, hyK, hyU⟩, (hmem_apply g (y - x)).mp hyx⟩, rfl⟩
    rw [hEq]
    exact (MeasurableSet.univ.prod hK.measurableSet).diff ((hBad_compact.image hπ₁_cont).measurableSet)
  have hNullEq : {p : OrthoGroup n × Euc n |
      p.2 ∈ nullSections j (applyOrtho p.1 (stdSubspace n k)) K} =
      (Set.univ ×ˢ K) ∩ ⋂ p : ℕ, ⋂ q : ℕ,
        ⋃ (s : Finset ((Fin n → ℚ) × ℚ)) (_ : GoodCover p q s), CoverSet s := by
    ext ⟨g, x⟩
    simp only [nullSections, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ,
      true_and, Set.mem_iInter, Set.mem_iUnion, CoverSet, exists_prop]
    let V := applyOrtho g (stdSubspace n k)
    constructor
    · rintro ⟨hxK, hzero⟩
      refine ⟨hxK, fun p q => ?_⟩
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
          set η : ℝ := (1 / (2 * ((q : ℝ) + 1))) / (2 : ℝ) ^ (i + 1)
          have hη_pos : 0 < η := by positivity
          set rad_hi : ℝ := min (1 / (2 * ((p : ℝ) + 1)))
            (max (2 * d) ((η / 2) ^ (1 / j) / 2))
          have hd_lt_hi : d < rad_hi := by
            apply lt_min
            · calc d ≤ 1 / (4 * ((p : ℝ) + 1)) := hd_le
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
      · have hsum_le : ∑ c ∈ s, (2 * (c.2 : ℝ)) ^ j ≤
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
  rw [hNullEq]
  refine (MeasurableSet.univ.prod hK.measurableSet).inter
    (MeasurableSet.iInter fun p => MeasurableSet.iInter fun q =>
      MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ => hCover_meas s)

/-! ### 3. Analyticity of the bad-slice set via `LevyProkhorov (ProbabilityMeasure K)` -/

/-- For a compact set `K ⊆ ℝⁿ`, the space `LevyProkhorov (ProbabilityMeasure K)` is Polish. -/
lemma polishSpace_levyProkhorov_subtype {n : ℕ} {K : Set (Euc n)} (hK : IsCompact K) :
    PolishSpace (LevyProkhorov (ProbabilityMeasure K)) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : CompactSpace (LevyProkhorov (ProbabilityMeasure K)) :=
    (LevyProkhorov.probabilityMeasureHomeomorph (Ω := K)).compactSpace
  infer_instance

/-- On `O(n)`, the subspace topology is Polish (closed subset of `Matrix (Fin n) (Fin n) ℝ`). -/
lemma polishSpace_orthoGroup (n : ℕ) : PolishSpace (OrthoGroup n) := by
  have : PolishSpace (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (PolishSpace (Fin n → Fin n → ℝ))
  exact (isClosed_orthoGroup n).isClosedEmbedding_subtypeVal.polishSpace

/-- Borel measurability of `μ ↦ μ(v)` on `LevyProkhorov (ProbabilityMeasure K)` (with the Borel
σ-algebra of the Lévy–Prokhorov metric) for every Borel subset `v ⊆ K`. -/
lemma measurable_levyProkhorov_apply {n : ℕ} {K : Set (Euc n)} (_hK : IsCompact K)
    {v : Set K} (hv : MeasurableSet v) :
    @Measurable (LevyProkhorov (ProbabilityMeasure K)) ℝ≥0∞
      (borel (LevyProkhorov (ProbabilityMeasure K))) _
      (fun μ => ((LevyProkhorov.toMeasure μ : ProbabilityMeasure K) : Measure K) v) := by
  let _ : MeasurableSpace (LevyProkhorov (ProbabilityMeasure K)) := borel _
  have : BorelSpace (LevyProkhorov (ProbabilityMeasure K)) := ⟨rfl⟩
  refine MeasurableSpace.induction_on_inter
    (C := fun v _ => Measurable
      (fun μ : LevyProkhorov (ProbabilityMeasure K) =>
        ((LevyProkhorov.toMeasure μ : ProbabilityMeasure K) : Measure K) v))
    BorelSpace.measurable_eq isPiSystem_isOpen ?_ ?_ ?_ ?_ v hv
  · simp [measurable_const]
  · intro U hU
    refine measurable_of_Ioi fun c => ?_
    refine IsOpen.measurableSet ?_
    rw [isOpen_iff_mem_nhds]
    intro μ hμ
    change c < ((LevyProkhorov.toMeasure μ : ProbabilityMeasure K) : Measure K) U at hμ
    have hopen_prob : IsOpen {ν : ProbabilityMeasure K | c < (ν : Measure K) U} := by
      rw [isOpen_iff_mem_nhds]
      intro ν hν
      change c < (ν : Measure K) U at hν
      have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto
        (L := 𝓝 ν) (μs := id) tendsto_id hU
      have hlt_liminf : c < liminf (fun x : ProbabilityMeasure K => (x : Measure K) U) (𝓝 ν) :=
        lt_of_lt_of_le hν hlim
      exact Filter.eventually_lt_of_lt_liminf hlt_liminf
        (Filter.isBoundedUnder_of ⟨0, fun _ => bot_le⟩)
    have hpre := hopen_prob.preimage LevyProkhorov.continuous_toMeasure_probabilityMeasure
    exact hpre.mem_nhds hμ
  · intro s hs ih
    have heq : (fun μ : LevyProkhorov (ProbabilityMeasure K) =>
        ((LevyProkhorov.toMeasure μ : ProbabilityMeasure K) : Measure K) sᶜ) =
        fun μ => 1 - ((LevyProkhorov.toMeasure μ : ProbabilityMeasure K) : Measure K) s := by
      ext μ
      rw [measure_compl hs (measure_ne_top _ _), measure_univ]
    rw [heq]
    exact measurable_const.sub ih
  · intro f hdisj hf ih
    have heq : (fun μ : LevyProkhorov (ProbabilityMeasure K) =>
        ((LevyProkhorov.toMeasure μ : ProbabilityMeasure K) : Measure K) (⋃ i, f i)) =
        fun μ => ⨆ s : Finset ℕ, ∑ i ∈ s,
          ((LevyProkhorov.toMeasure μ : ProbabilityMeasure K) : Measure K) (f i) := by
      ext μ
      rw [measure_iUnion hdisj hf, tsum_eq_iSup_sum]
    rw [heq]
    exact Measurable.iSup fun s => Finset.measurable_sum s fun i _ => ih i

/-- Joint Borel measurability of `((g, z), μ) ↦ μ {y : K | ((g, z), y) ∈ E}` for every Borel
set `E ⊆ (O(n) × ℝ^ℓ) × K`. -/
lemma measurable_levyProkhorov_slice {a ℓ : ℕ} {K : Set (Euc (a + ℓ))} (hK : IsCompact K)
    {E : Set ((OrthoGroup (a + ℓ) × Euc ℓ) × K)} (hE : MeasurableSet E) :
    @Measurable ((OrthoGroup (a + ℓ) × Euc ℓ) × LevyProkhorov (ProbabilityMeasure K)) ℝ≥0∞
      (@Prod.instMeasurableSpace _ _ _ (borel (LevyProkhorov (ProbabilityMeasure K)))) _
      (fun p => ((LevyProkhorov.toMeasure p.2 : ProbabilityMeasure K) : Measure K)
        {y : K | (p.1, y) ∈ E}) := by
  classical
  let _ : MeasurableSpace (LevyProkhorov (ProbabilityMeasure K)) := borel _
  have : BorelSpace (LevyProkhorov (ProbabilityMeasure K)) := ⟨rfl⟩
  refine MeasurableSpace.induction_on_inter
    (C := fun E _ => Measurable
      (fun p : (OrthoGroup (a + ℓ) × Euc ℓ) × LevyProkhorov (ProbabilityMeasure K) =>
        ((LevyProkhorov.toMeasure p.2 : ProbabilityMeasure K) : Measure K)
          {y : K | (p.1, y) ∈ E}))
    generateFrom_prod.symm isPiSystem_prod ?_ ?_ ?_ ?_ E hE
  · simp [measurable_const]
  · intro S hS
    rcases hS with ⟨u, hu, v, hv, rfl⟩
    change MeasurableSet u at hu
    change MeasurableSet v at hv
    have heq : (fun p : (OrthoGroup (a + ℓ) × Euc ℓ) × LevyProkhorov (ProbabilityMeasure K) =>
        ((LevyProkhorov.toMeasure p.2 : ProbabilityMeasure K) : Measure K)
          {y : K | (p.1, y) ∈ u ×ˢ v}) =
        fun p => if p.1 ∈ u then
          ((LevyProkhorov.toMeasure p.2 : ProbabilityMeasure K) : Measure K) v else 0 := by
      ext ⟨x, μ⟩
      by_cases hx : x ∈ u
      · simp [hx]
      · simp [hx]
    rw [heq]
    exact Measurable.ite (hu.preimage measurable_fst)
      ((measurable_levyProkhorov_apply hK hv).comp measurable_snd) measurable_const
  · intro S hS ih
    have heq : (fun p : (OrthoGroup (a + ℓ) × Euc ℓ) × LevyProkhorov (ProbabilityMeasure K) =>
        ((LevyProkhorov.toMeasure p.2 : ProbabilityMeasure K) : Measure K)
          {y : K | (p.1, y) ∈ Sᶜ}) =
        fun p => 1 - ((LevyProkhorov.toMeasure p.2 : ProbabilityMeasure K) : Measure K)
          {y : K | (p.1, y) ∈ S} := by
      ext ⟨x, μ⟩
      have hsec : MeasurableSet {y : K | (x, y) ∈ S} := hS.preimage measurable_prodMk_left
      change ((LevyProkhorov.toMeasure μ : ProbabilityMeasure K) : Measure K)
          ({y : K | (x, y) ∈ S}ᶜ) = _
      rw [measure_compl hsec (measure_ne_top _ _), measure_univ]
    rw [heq]
    exact measurable_const.sub ih
  · intro f hdisj hf ih
    have heq : (fun p : (OrthoGroup (a + ℓ) × Euc ℓ) × LevyProkhorov (ProbabilityMeasure K) =>
        ((LevyProkhorov.toMeasure p.2 : ProbabilityMeasure K) : Measure K)
          {y : K | (p.1, y) ∈ ⋃ i, f i}) =
        fun p => ⨆ s : Finset ℕ, ∑ i ∈ s,
          ((LevyProkhorov.toMeasure p.2 : ProbabilityMeasure K) : Measure K)
            {y : K | (p.1, y) ∈ f i} := by
      ext ⟨x, μ⟩
      have hsec_eq : {y : K | (x, y) ∈ ⋃ i, f i} = ⋃ i, {y : K | (x, y) ∈ f i} := by
        ext y; simp
      have hsec_disj : Pairwise fun i j =>
          Disjoint {y : K | (x, y) ∈ f i} {y : K | (x, y) ∈ f j} := by
        intro i j hij
        rw [Set.disjoint_left]
        intro y hyi hyj
        exact Set.disjoint_left.mp (hdisj hij) hyi hyj
      have hsec_meas : ∀ i, MeasurableSet {y : K | (x, y) ∈ f i} := fun i =>
        (hf i).preimage measurable_prodMk_left
      rw [hsec_eq, measure_iUnion hsec_disj hsec_meas, tsum_eq_iSup_sum]
    rw [heq]
    exact Measurable.iSup fun s => Finset.measurable_sum s fun i _ => ih i

/-- Analyticity and null-measurability of the bad-slice set:
for compact `K ⊆ ℝ^{a+ℓ}` and Borel `G ⊆ O(a+ℓ) × ℝ^{a+ℓ}`, assuming `BorelFrostmanHypothesis`,
the set of `(g, z)` whose good slice has Hausdorff dimension `> t` is analytic and hence
`NullMeasurableSet` for `(orthoHaar (a + ℓ)).prod volume`. -/
theorem nullMeasurableSet_badSlice {a ℓ : ℕ} (hFrost : BorelFrostmanHypothesis)
    {K : Set (Euc (a + ℓ))} (hK : IsCompact K)
    {G : Set (OrthoGroup (a + ℓ) × Euc (a + ℓ))} (hG : MeasurableSet G)
    {t : ℝ} (ht : 0 ≤ t) :
    NullMeasurableSet
      {p : OrthoGroup (a + ℓ) × Euc ℓ |
        ENNReal.ofReal t < dimH {x ∈ K | (p.1, x) ∈ G ∧
          projRight a ℓ (orthoLinearEquiv p.1⁻¹ x) = p.2}}
      ((orthoHaar (a + ℓ)).prod (volume : Measure (Euc ℓ))) := by
  let Bad : Set (OrthoGroup (a + ℓ) × Euc ℓ) :=
    {p | ENNReal.ofReal t < dimH {x ∈ K | (p.1, x) ∈ G ∧
      projRight a ℓ (orthoLinearEquiv p.1⁻¹ x) = p.2}}
  -- First prove E is measurable before overriding the MeasurableSpace on LevyProkhorov
  let E : Set ((OrthoGroup (a + ℓ) × Euc ℓ) × K) :=
    {q | (q.1.1, (q.2 : Euc (a + ℓ))) ∈ G ∧
      projRight a ℓ (orthoLinearEquiv q.1.1⁻¹ (q.2 : Euc (a + ℓ))) = q.1.2}
  have hE_meas : MeasurableSet E := by
    have hq1 : Measurable (fun q : (OrthoGroup (a + ℓ) × Euc ℓ) × K => q.1.1) :=
      (measurable_fst : Measurable (fun p : OrthoGroup (a + ℓ) × Euc ℓ => p.1)).comp
        (measurable_fst : Measurable (fun q : (OrthoGroup (a + ℓ) × Euc ℓ) × K => q.1))
    have hqz : Measurable (fun q : (OrthoGroup (a + ℓ) × Euc ℓ) × K => q.1.2) :=
      (measurable_snd : Measurable (fun p : OrthoGroup (a + ℓ) × Euc ℓ => p.2)).comp
        (measurable_fst : Measurable (fun q : (OrthoGroup (a + ℓ) × Euc ℓ) × K => q.1))
    have hq2 : Measurable (fun q : (OrthoGroup (a + ℓ) × Euc ℓ) × K => (q.2 : Euc (a + ℓ))) :=
      measurable_subtypeVal.comp
        (measurable_snd : Measurable (fun q : (OrthoGroup (a + ℓ) × Euc ℓ) × K => q.2))
    have hpair : Measurable (fun q : (OrthoGroup (a + ℓ) × Euc ℓ) × K =>
        (q.1.1, (q.2 : Euc (a + ℓ)))) :=
      hq1.prodMk hq2
    have h1 : MeasurableSet {q : (OrthoGroup (a + ℓ) × Euc ℓ) × K |
        (q.1.1, (q.2 : Euc (a + ℓ))) ∈ G} :=
      hG.preimage hpair
    have h2 : MeasurableSet {q : (OrthoGroup (a + ℓ) × Euc ℓ) × K |
        projRight a ℓ (orthoLinearEquiv q.1.1⁻¹ (q.2 : Euc (a + ℓ))) = q.1.2} := by
      let actInv : OrthoGroup (a + ℓ) × Euc (a + ℓ) → Euc (a + ℓ) :=
        fun p => orthoLinearEquiv p.1⁻¹ p.2
      let toPair : (OrthoGroup (a + ℓ) × Euc ℓ) × K → OrthoGroup (a + ℓ) × Euc (a + ℓ) :=
        fun q => (q.1.1, (q.2 : Euc (a + ℓ)))
      have hmeasL : Measurable (fun q => projRight a ℓ (actInv (toPair q))) :=
        ((lipschitzWith_projRight a ℓ).continuous.measurable.comp
          (measurable_orthoActionInv (a + ℓ))).comp hpair
      have hEq_set : {q : (OrthoGroup (a + ℓ) × Euc ℓ) × K |
          projRight a ℓ (orthoLinearEquiv q.1.1⁻¹ (q.2 : Euc (a + ℓ))) = q.1.2} =
          ⋂ i : Fin ℓ, (fun q : (OrthoGroup (a + ℓ) × Euc ℓ) × K =>
            (projRight a ℓ (actInv (toPair q))) i - q.1.2 i) ⁻¹' {0} := by
        ext q
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
          sub_eq_zero, actInv, toPair]
        exact ⟨fun h i => congrArg (fun v : Euc ℓ => v i) h, fun h => by ext i; exact h i⟩
      rw [hEq_set]
      refine MeasurableSet.iInter fun i => (measurableSet_singleton (0 : ℝ)).preimage ?_
      exact ((EuclideanSpace.proj i).continuous.measurable.comp hmeasL).sub
        ((EuclideanSpace.proj i).continuous.measurable.comp hqz)
    exact h1.inter h2
  -- First show Bad is AnalyticSet
  have hAnal : AnalyticSet Bad := by
    let _ : MeasurableSpace (LevyProkhorov (ProbabilityMeasure K)) := borel _
    have : BorelSpace (LevyProkhorov (ProbabilityMeasure K)) := ⟨rfl⟩
    have : PolishSpace (OrthoGroup (a + ℓ)) := polishSpace_orthoGroup (a + ℓ)
    have : PolishSpace (LevyProkhorov (ProbabilityMeasure K)) :=
      polishSpace_levyProkhorov_subtype hK
    have : SecondCountableTopology (LevyProkhorov (ProbabilityMeasure K)) := inferInstance
    -- For rational q_exp > t and integer C_nat, define Borel witness set B(q_exp, C_nat)
    let B : {q : ℚ // t < (q : ℝ)} → ℕ →
        Set ((OrthoGroup (a + ℓ) × Euc ℓ) × LevyProkhorov (ProbabilityMeasure K)) :=
      fun q C =>
        {p | ((LevyProkhorov.toMeasure p.2 : ProbabilityMeasure K) : Measure K)
            {y : K | (p.1, y) ∈ E} = 1 ∧
          ∀ (c : Fin (a + ℓ) → ℚ) (r : {r : ℚ // (0 : ℝ) < (r : ℝ)}),
            ((LevyProkhorov.toMeasure p.2 : ProbabilityMeasure K) : Measure K)
              ((Subtype.val : K → Euc (a + ℓ)) ⁻¹' Metric.ball (ratPoint c) (r.1 : ℝ)) ≤
              ENNReal.ofReal ((C : ℝ) * (r.1 : ℝ) ^ (q.1 : ℝ))}
    have hB_meas : ∀ (q : {q : ℚ // t < (q : ℝ)}) (C : ℕ), MeasurableSet (B q C) := by
      intro q C
      have hmass : MeasurableSet {p : (OrthoGroup (a + ℓ) × Euc ℓ) ×
          LevyProkhorov (ProbabilityMeasure K) |
          ((LevyProkhorov.toMeasure p.2 : ProbabilityMeasure K) : Measure K)
            {y : K | (p.1, y) ∈ E} = 1} :=
        (measurableSet_singleton 1).preimage (measurable_levyProkhorov_slice hK hE_meas)
      have hballs : MeasurableSet {p : (OrthoGroup (a + ℓ) × Euc ℓ) ×
          LevyProkhorov (ProbabilityMeasure K) |
          ∀ (c : Fin (a + ℓ) → ℚ) (r : {r : ℚ // (0 : ℝ) < (r : ℝ)}),
            ((LevyProkhorov.toMeasure p.2 : ProbabilityMeasure K) : Measure K)
              ((Subtype.val : K → Euc (a + ℓ)) ⁻¹' Metric.ball (ratPoint c) (r.1 : ℝ)) ≤
              ENNReal.ofReal ((C : ℝ) * (r.1 : ℝ) ^ (q.1 : ℝ))} := by
        rw [Set.ofPred_forall]
        refine MeasurableSet.iInter fun c => ?_
        rw [Set.ofPred_forall]
        refine MeasurableSet.iInter fun r => ?_
        have hball_meas : MeasurableSet
            ((Subtype.val : K → Euc (a + ℓ)) ⁻¹' Metric.ball (ratPoint c) (r.1 : ℝ)) :=
          Metric.isOpen_ball.measurableSet.preimage measurable_subtypeVal
        exact measurableSet_Iic.preimage
          ((measurable_levyProkhorov_apply hK hball_meas).comp measurable_snd)
      exact hmass.inter hballs
    -- Show Bad = ⋃ q, ⋃ C, Prod.fst '' B q C
    have hBad_eq : Bad = ⋃ (q : {q : ℚ // t < (q : ℝ)}), ⋃ (C : ℕ), Prod.fst '' B q C := by
      ext ⟨g, z⟩
      simp only [Bad, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image]
      constructor
      · intro hdim
        -- Pick rational q with t < q < dimH slice
        have hex_q : ∃ q : ℚ, t < (q : ℝ) ∧ ENNReal.ofReal (q : ℝ) <
            dimH {x ∈ K | (g, x) ∈ G ∧ projRight a ℓ (orthoLinearEquiv g⁻¹ x) = z} := by
          by_cases htop : dimH {x ∈ K | (g, x) ∈ G ∧ projRight a ℓ (orthoLinearEquiv g⁻¹ x) = z} = ⊤
          · obtain ⟨q, hq⟩ := exists_rat_gt t
            exact ⟨q, hq, by rw [htop]; exact ENNReal.ofReal_lt_top⟩
          · have hreal : t < (dimH {x ∈ K | (g, x) ∈ G ∧
                projRight a ℓ (orthoLinearEquiv g⁻¹ x) = z}).toReal := by
              rw [← ENNReal.toReal_ofReal ht]
              exact (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top htop).mpr hdim
            obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hreal
            refine ⟨q, hq1, ?_⟩
            rw [← ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top htop,
              ENNReal.toReal_ofReal (by linarith)]
            exact hq2
        obtain ⟨q, hqt, hqdim⟩ := hex_q
        let S_gz : Set (Euc (a + ℓ)) :=
          {x ∈ K | (g, x) ∈ G ∧ projRight a ℓ (orthoLinearEquiv g⁻¹ x) = z}
        have hS_meas : MeasurableSet S_gz := by
          have h1 : MeasurableSet {x : Euc (a + ℓ) | (g, x) ∈ G} :=
            hG.preimage measurable_prodMk_left
          have h2 : MeasurableSet {x : Euc (a + ℓ) |
              projRight a ℓ (orthoLinearEquiv g⁻¹ x) = z} :=
            (isClosed_eq ((lipschitzWith_projRight a ℓ).continuous.comp
              (orthoLinearEquiv g⁻¹).continuous) continuous_const).measurableSet
          exact hK.measurableSet.inter (h1.inter h2)
        obtain ⟨μ, hμ_prob, C, hμ_mass, hμ_ball⟩ :=
          hFrost (a + ℓ) S_gz hS_meas (q : ℝ) (by linarith) hqdim
        -- Pull μ back to a ProbabilityMeasure on K via comap Subtype.val
        let ν_meas : Measure K := μ.comap (Subtype.val : K → Euc (a + ℓ))
        have hν_prob : IsProbabilityMeasure ν_meas := by
          constructor
          rw [Measure.comap_apply _ Subtype.val_injective
            (fun s hs => hK.measurableSet.subtype_image hs) _ MeasurableSet.univ]
          simp only [Set.image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq]
          apply le_antisymm
          · exact (measure_mono (Set.subset_univ K)).trans (by simp)
          · rw [← hμ_mass]; exact measure_mono (fun x hx => hx.1)
        let ν : ProbabilityMeasure K := ⟨ν_meas, hν_prob⟩
        refine ⟨⟨q, hqt⟩, Nat.ceil (C : ℝ), ((g, z), LevyProkhorov.ofMeasure ν), ⟨?_, ?_⟩, rfl⟩
        · have hsub_meas : MeasurableSet {y : K | ((g, z), y) ∈ E} :=
            hE_meas.preimage measurable_prodMk_left
          change ν_meas {y : K | ((g, z), y) ∈ E} = 1
          rw [Measure.comap_apply _ Subtype.val_injective
            (fun s hs => hK.measurableSet.subtype_image hs) _ hsub_meas]
          have himg : Subtype.val '' {y : K | ((g, z), y) ∈ E} = S_gz := by
            ext x
            simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, E, S_gz]
            constructor
            · rintro ⟨x, hxK, hgx, rfl⟩; exact ⟨hxK, hgx⟩
            · rintro ⟨hxK, hgx⟩; exact ⟨x, hxK, hgx, rfl⟩
          rw [himg, hμ_mass]
        · intro c r
          have hball_meas : MeasurableSet
              ((Subtype.val : K → Euc (a + ℓ)) ⁻¹' Metric.ball (ratPoint c) (r.1 : ℝ)) :=
            (Metric.isOpen_ball.preimage continuous_subtypeVal).measurableSet
          change ν_meas (Subtype.val ⁻¹' Metric.ball (ratPoint c) (r.1 : ℝ)) ≤ _
          rw [Measure.comap_apply _ Subtype.val_injective
            (fun s hs => hK.measurableSet.subtype_image hs) _ hball_meas]
          calc μ (Subtype.val '' (Subtype.val ⁻¹' Metric.ball (ratPoint c) (r.1 : ℝ)))
              ≤ μ (Metric.closedBall (ratPoint c) (r.1 : ℝ)) :=
                measure_mono ((Set.image_preimage_subset _ _).trans Metric.ball_subset_closedBall)
            _ ≤ (C : ℝ≥0∞) * ENNReal.ofReal ((r.1 : ℝ) ^ (q : ℝ)) := hμ_ball _ _ r.2
            _ ≤ ENNReal.ofReal ((Nat.ceil (C : ℝ) : ℝ) * (r.1 : ℝ) ^ (q : ℝ)) := by
                rw [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
                gcongr
                rw [← ENNReal.ofReal_coe_nnreal]
                exact ENNReal.ofReal_le_ofReal (Nat.le_ceil _)
      · rintro ⟨⟨q, hqt⟩, C, ⟨p', μ⟩, ⟨hmass, hballs⟩, hp'⟩
        change p' = (g, z) at hp'
        subst hp'
        let ν : Measure K := (LevyProkhorov.toMeasure μ : ProbabilityMeasure K)
        let μ_amb : Measure (Euc (a + ℓ)) := ν.map (Subtype.val : K → Euc (a + ℓ))
        let S_gz : Set (Euc (a + ℓ)) :=
          {x ∈ K | (g, x) ∈ G ∧ projRight a ℓ (orthoLinearEquiv g⁻¹ x) = z}
        have hS_meas : MeasurableSet S_gz := by
          have h1 : MeasurableSet {x : Euc (a + ℓ) | (g, x) ∈ G} :=
            hG.preimage measurable_prodMk_left
          have h2 : MeasurableSet {x : Euc (a + ℓ) |
              projRight a ℓ (orthoLinearEquiv g⁻¹ x) = z} :=
            (isClosed_eq ((lipschitzWith_projRight a ℓ).continuous.comp
              (orthoLinearEquiv g⁻¹).continuous) continuous_const).measurableSet
          exact hK.measurableSet.inter (h1.inter h2)
        have hμ_pos : 0 < μ_amb S_gz := by
          rw [Measure.map_apply measurable_subtypeVal hS_meas]
          have hpre : Subtype.val ⁻¹' S_gz = {y : K | ((g, z), y) ∈ E} := by
            ext ⟨x, hxK⟩; simp [S_gz, E]
          rw [hpre, hmass]; exact zero_lt_one
        -- Deduce uniform q-ball bound on all closed balls by rational approximation
        have hball_all : ∀ (x : Euc (a + ℓ)) (r : ℝ), 0 < r →
            μ_amb (Metric.closedBall x r) ≤
              ((C : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (r ^ (q : ℝ)) := by
          intro x r hr
          -- For every ε > 0, closedBall x r ⊆ ball (ratPoint c) r' with r < r' < r + ε
          have happrox : ∀ ε : ℝ, 0 < ε →
              μ_amb (Metric.closedBall x r) ≤
                ENNReal.ofReal ((C : ℝ) * (r + ε) ^ (q : ℝ)) := by
            intro ε hε
            obtain ⟨c, hc⟩ := exists_ratPoint_dist_lt x (show 0 < ε / 3 by positivity)
            obtain ⟨r', hr'1, hr'2⟩ := exists_rat_btwn
              (show r + ε / 2 < r + ε by linarith)
            have hsub : Metric.closedBall x r ⊆ Metric.ball (ratPoint c) (r' : ℝ) := by
              intro y hy
              rw [Metric.mem_ball]
              calc dist y (ratPoint c) ≤ dist y x + dist x (ratPoint c) := dist_triangle _ _ _
                _ < r + ε / 3 := add_lt_add_of_le_of_lt (Metric.mem_closedBall.mp hy) hc
                _ < (r' : ℝ) := by linarith
            calc μ_amb (Metric.closedBall x r)
                ≤ μ_amb (Metric.ball (ratPoint c) (r' : ℝ)) := measure_mono hsub
              _ = ν (Subtype.val ⁻¹' Metric.ball (ratPoint c) (r' : ℝ)) :=
                  Measure.map_apply measurable_subtypeVal Metric.isOpen_ball.measurableSet
              _ ≤ ENNReal.ofReal ((C : ℝ) * (r' : ℝ) ^ (q : ℝ)) :=
                  hballs c ⟨r', by linarith⟩
              _ ≤ ENNReal.ofReal ((C : ℝ) * (r + ε) ^ (q : ℝ)) := by
                  apply ENNReal.ofReal_le_ofReal
                  exact mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow (by linarith) (le_of_lt hr'2) (by linarith))
                    (Nat.cast_nonneg C)
          -- Let ε → 0
          have hcont : ContinuousAt (fun ε : ℝ => ENNReal.ofReal ((C : ℝ) * (r + ε) ^ (q : ℝ))) 0 := by
            refine ENNReal.continuous_ofReal.continuousAt.comp ?_
            refine continuousAt_const.mul ?_
            exact (continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by simp; linarith))
          have htend : Tendsto (fun k : ℕ => ENNReal.ofReal ((C : ℝ) * (r + 1 / ((k : ℝ) + 1)) ^ (q : ℝ)))
              atTop (𝓝 (ENNReal.ofReal ((C : ℝ) * (r + 0) ^ (q : ℝ)))) :=
            hcont.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
          have hle := ge_of_tendsto htend (Filter.Eventually.of_forall fun k => happrox _ (by positivity))
          rw [add_zero, ENNReal.ofReal_mul (Nat.cast_nonneg C)] at hle
          simpa [ENNReal.ofReal_natCast] using hle
        have hdim_ge : ENNReal.ofReal (q : ℝ) ≤ dimH S_gz :=
          mass_distribution_principle (by linarith) hμ_pos hball_all
        have hlt_q : ENNReal.ofReal t < ENNReal.ofReal (q : ℝ) :=
          ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr hqt
        exact lt_of_lt_of_le hlt_q hdim_ge
    rw [hBad_eq]
    refine AnalyticSet.iUnion fun q => AnalyticSet.iUnion fun C => ?_
    exact (hB_meas q C).analyticSet.image_of_continuous continuous_fst
  exact analyticSet_nullMeasurableSet _ hAnal

end NullAffineSections
end
