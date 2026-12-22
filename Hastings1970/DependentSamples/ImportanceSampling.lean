module

public import Hastings1970.DependentSamples.TransitionMatrix
public import Hastings1970.DependentSamples.VarianceEstimates
public import Hastings1970.External.Chung1960.Limits
public import Hastings1970.External.HansenHurwitzMadow1953.RatioVariance
public import Mathlib.Algebra.Order.Chebyshev

/-! # Section 2.5: importance sampling

The chain may be set up with a distribution `π'` in place of `π`; then `E_π(f)` is estimated by a
ratio of means. -/

@[expose] public section

namespace Hastings1970

open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal

universe u

variable {S : Type*} [Fintype S] [DecidableEq S]

omit [DecidableEq S] in
/-- The mean of `f` under the law proportional to `π`. -/
private theorem sum_mul_normalize (π f : S → ℝ) :
    ∑ i, f i * (π i / ∑ j, π j) = weightedMean π f := by
  simp only [weightedMean, sum_div, mul_div_assoc]

omit [DecidableEq S] in
/-- The law proportional to a positive solution of `π = πP` is a stationary law. -/
private theorem isStationary_normalize [Nonempty S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hπ : ∀ i, 0 < π i) (hs : Matrix.vecMul π P = π) :
    MarkovChain.IsStationary P fun i ↦ π i / ∑ j, π j := by
  have h0 : 0 < ∑ j, π j := sum_pos (fun i _ ↦ hπ i) univ_nonempty
  refine ⟨fun i ↦ (div_pos (hπ i) h0).le, by rw [← sum_div, div_self h0.ne'], ?_⟩
  have h1 : (fun i ↦ π i / ∑ j, π j) = (∑ j, π j)⁻¹ • π := by
    funext i; simp [div_eq_inv_mul]
  rw [h1, Matrix.smul_vecMul, hs]

omit [DecidableEq S] in
/-- **The ratio of expectations** (`2.5:proportional`), p. 103:
`E_π(f) = E_{π'}{f(i) π_i / π'_i} / E_{π'}(π_i / π'_i)`. -/
theorem weightedMean_ratio {π π' : S → ℝ} (hπ' : ∀ i, 0 < π' i) (f : S → ℝ) :
    weightedMean π f = weightedMean π' (fun i ↦ f i * π i / π' i) /
      weightedMean π' fun i ↦ π i / π' i := by
  have h1 : ∑ i, f i * π i / π' i * π' i = ∑ i, f i * π i :=
    sum_congr rfl fun i _ ↦ div_mul_cancel₀ _ (hπ' i).ne'
  have h2 : ∑ i, π i / π' i * π' i = ∑ i, π i :=
    sum_congr rfl fun i _ ↦ div_mul_cancel₀ _ (hπ' i).ne'
  rcases isEmpty_or_nonempty S with h | h
  · simp [weightedMean]
  have h0 : 0 < ∑ j, π' j := sum_pos (fun i _ ↦ hπ' i) univ_nonempty
  simp only [weightedMean, h1, h2]
  rw [div_div_div_cancel_right₀ h0.ne']

section Means

variable {Ω : Type*} {X : ℕ → Ω → S}

omit [DecidableEq S] in
/-- The mean of the values of a function of the states is bounded. -/
private theorem abs_timeMean_le (F : S → ℝ) (X : ℕ → Ω → S) (N : ℕ) (ω : Ω) :
    |timeMean (fun t ω ↦ F (X t ω)) N ω| ≤ ∑ s, |F s| := by
  have h0 : 0 ≤ ∑ s, |F s| := sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [timeMean, abs_div, Nat.abs_cast]
  refine div_le_of_le_mul₀ (Nat.cast_nonneg _) h0 ?_
  calc |∑ t ∈ Icc 1 N, F (X t ω)| ≤ ∑ t ∈ Icc 1 N, |F (X t ω)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t ∈ Icc 1 N, ∑ s, |F s| := sum_le_sum fun t _ ↦
        single_le_sum (f := fun s ↦ |F s|) (fun _ _ ↦ abs_nonneg _) (mem_univ _)
    _ = (∑ s, |F s|) * N := by simp [mul_comm]

omit [Fintype S] [DecidableEq S] in
/-- The mean of values that are at least `c` is at least `c`. -/
private theorem le_timeMean {F : S → ℝ} {c : ℝ} (hc : ∀ s, c ≤ F s) (X : ℕ → Ω → S) {N : ℕ}
    (hN : 0 < N) (ω : Ω) : c ≤ timeMean (fun t ω ↦ F (X t ω)) N ω := by
  rw [timeMean, le_div_iff₀ (by exact_mod_cast hN)]
  calc c * N = ∑ _t ∈ Icc 1 N, c := by simp [mul_comm]
    _ ≤ _ := sum_le_sum fun t _ ↦ hc _

omit [DecidableEq S] in
/-- The deviation of the mean from its limit is the centred sum divided by `N`. -/
private theorem timeMean_sub (ρ F : S → ℝ) (X : ℕ → Ω → S) {N : ℕ} (hN : 0 < N) (ω : Ω) :
    timeMean (fun t ω ↦ F (X t ω)) N ω - ∑ s, F s * ρ s =
      MarkovChain.centredSum ρ F X N ω / N := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [timeMean, MarkovChain.centredSum, sum_sub_distrib, sum_const, Nat.card_Icc,
    add_tsub_cancel_right, nsmul_eq_mul]
  field_simp

omit [Fintype S] [DecidableEq S] in
/-- `Ȳ - I Z̄` is the mean of the values of `(f - I) π / π'`. -/
private theorem timeMean_sub_mul (π π' f : S → ℝ) (I : ℝ) (X : ℕ → Ω → S) (N : ℕ) (ω : Ω) :
    timeMean (fun t ω ↦ f (X t ω) * π (X t ω) / π' (X t ω)) N ω -
        I * timeMean (fun t ω ↦ π (X t ω) / π' (X t ω)) N ω =
      timeMean (fun t ω ↦ (f (X t ω) - I) * π (X t ω) / π' (X t ω)) N ω := by
  simp only [timeMean]
  rw [← mul_div_assoc, ← sub_div, mul_sum, ← sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun t _ ↦ by ring

omit [DecidableEq S] in
/-- A positive function on a finite set is bounded below by a positive number. -/
private theorem exists_pos_le {F : S → ℝ} (hF : ∀ s, 0 < F s) : ∃ c, 0 < c ∧ ∀ s, c ≤ F s := by
  rcases isEmpty_or_nonempty S with h | h
  · exact ⟨1, one_pos, fun s ↦ h.elim s⟩
  · obtain ⟨s, hs⟩ := Finite.exists_min F
    exact ⟨F s, hF s, hs⟩

variable [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Ω]

omit [Fintype S] [DecidableEq S] in
/-- The mean of the values of a function of the states is measurable. -/
private theorem measurable_timeMean (hX : ∀ t, Measurable (X t)) (F : S → ℝ) (N : ℕ) :
    Measurable (timeMean (fun t ω ↦ F (X t ω)) N) := by
  unfold timeMean
  exact (Finset.measurable_fun_sum _ fun t _ ↦
    (Measurable.of_discrete (f := F)).comp (hX t)).div_const _

omit [DecidableEq S] in
/-- The mean of the values of a function of the states has moments of all orders. -/
private theorem memLp_timeMean {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    (hX : ∀ t, Measurable (X t)) (F : S → ℝ) (N : ℕ) (p : ENNReal) :
    MemLp (timeMean (fun t ω ↦ F (X t ω)) N) p Pr :=
  MemLp.of_bound (measurable_timeMean hX F N).aestronglyMeasurable (∑ s, |F s|)
    (.of_forall fun ω ↦ abs_timeMean_le F X N ω)

end Means

variable [MeasurableSpace S] [DiscreteMeasurableSpace S] {P : Matrix S S ℝ} {π π' : S → ℝ}

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S] in
/-- `Î - I = (Ȳ - I Z̄) / Z̄`. -/
private theorem ratioEstimate_sub {Ω : Type*} (f : S → ℝ) (I : ℝ) (X : ℕ → Ω → S) (N : ℕ) (ω : Ω)
    (h : timeMean (fun t ω ↦ π (X t ω) / π' (X t ω)) N ω ≠ 0) :
    ratioEstimate π π' f X N ω - I =
      timeMean (fun t ω ↦ (f (X t ω) - I) * π (X t ω) / π' (X t ω)) N ω /
        timeMean (fun t ω ↦ π (X t ω) / π' (X t ω)) N ω := by
  rw [← timeMean_sub_mul, ratioEstimate, sub_div, mul_div_cancel_right₀ _ h]

omit [Fintype S] [DecidableEq S] [DiscreteMeasurableSpace S] in
/-- A chain on `S` has a state, so that `S` is not empty. -/
private theorem IsMarkovChain.nonempty {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsProbabilityMeasure Pr] {μ : S → ℝ} {X : ℕ → Ω → S} (_hX : IsMarkovChain Pr μ P X) :
    Nonempty S :=
  Pr.nonempty_of_neZero.map (X 0)

/-- **Equation (7)** (`eq:7`), p. 103: when the irreducible chain is set up with the distribution
proportional to `π'` in place of `π`, the ratio (7) tends to `E_π(f)` in mean square. -/
theorem equation7 (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible)
    (hπ : ∀ i, 0 < π i) (hπ' : ∀ i, 0 < π' i) (hs : Matrix.vecMul π' P = π') (f : S → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr] {μ : S → ℝ}
    {X : ℕ → Ω → S} (hX : IsMarkovChain Pr μ P X) :
    Tendsto (fun N : ℕ ↦ ∫ ω, (ratioEstimate π π' f X N ω - weightedMean π f) ^ 2 ∂Pr) atTop
      (𝓝 0) := by
  have : Nonempty S := hX.nonempty
  set I := weightedMean π f with hI
  let g : S → ℝ := fun i ↦ (f i - I) * π i / π' i
  obtain ⟨c, hc, hcF⟩ := exists_pos_le (F := fun i ↦ π i / π' i) fun i ↦ div_pos (hπ i) (hπ' i)
  -- the mean of `g` is zero, since `I` is the ratio of the means
  have hg : ∑ i, g i * (π' i / ∑ j, π' j) = 0 := by
    have h1 : 0 < weightedMean π' fun i ↦ π i / π' i :=
      div_pos (sum_pos (fun i _ ↦ mul_pos (div_pos (hπ i) (hπ' i)) (hπ' i)) univ_nonempty)
        (sum_pos (fun i _ ↦ hπ' i) univ_nonempty)
    have h2 : weightedMean π' g = weightedMean π' (fun i ↦ f i * π i / π' i) -
        I * weightedMean π' fun i ↦ π i / π' i := by
      simp only [weightedMean]
      rw [← mul_div_assoc, ← sub_div, mul_sum, ← sum_sub_distrib]
      congr 1
      exact sum_congr rfl fun i _ ↦ by simp only [g]; ring
    rw [sum_mul_normalize, h2, hI, weightedMean_ratio hπ' f, div_mul_cancel₀ _ h1.ne', sub_self]
  have hlim := (External.Chung1960.tendsto_meanSquare_timeMean hP hirr
    (isStationary_normalize hπ' hs) g hX).const_mul (1 / c ^ 2)
  rw [hg, mul_zero] at hlim
  refine squeeze_zero' (.of_forall fun N ↦ integral_nonneg fun ω ↦ sq_nonneg _) ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun ω ↦ sq_nonneg _)
    (((memLp_timeMean hX.1 g N 2).sub (memLp_const 0)).integrable_sq.const_mul _)
    (.of_forall fun ω ↦ ?_)
  have hZ := le_timeMean hcF X hN ω
  simp only
  rw [ratioEstimate_sub f I X N ω (hc.trans_le hZ).ne', div_pow, sub_zero, one_div,
    inv_mul_eq_div]
  gcongr

/-- **Weights that do not add up to one** (`2.5:unnormalized`), p. 103: when `π = πP` but
`π_0 + ⋯ + π_S ≠ 1`, the mean of `f(X(t))` estimates `E(f) = ∑ f(i) π_i / ∑ π_i`: it tends to it in
mean square. -/
theorem unnormalized_estimate (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible)
    (hπ : ∀ i, 0 < π i) (hs : Matrix.vecMul π P = π) (f : S → ℝ) {Ω : Type*} [MeasurableSpace Ω]
    {Pr : Measure Ω} [IsProbabilityMeasure Pr] {μ : S → ℝ} {X : ℕ → Ω → S}
    (hX : IsMarkovChain Pr μ P X) :
    Tendsto (fun N : ℕ ↦ ∫ ω, (timeMean (fun t ω ↦ f (X t ω)) N ω - weightedMean π f) ^ 2 ∂Pr) atTop
      (𝓝 0) := by
  have : Nonempty S := hX.nonempty
  rw [← sum_mul_normalize]
  exact External.Chung1960.tendsto_meanSquare_timeMean hP hirr (isStationary_normalize hπ hs) f hX

/-- **The denominator** (`2.5:denominator`), p. 103: if `∑ π_i = 1` and `∑ π'_i = 1`, the
denominator of (7) tends to `1` and may be replaced by `1`: the numerator alone tends to `E_π(f)` in
mean square. -/
theorem denominator_one (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible)
    (hπ1 : ∑ i, π i = 1) (hπ' : ∀ i, 0 < π' i) (hπ'1 : ∑ i, π' i = 1)
    (hs : Matrix.vecMul π' P = π') (f : S → ℝ) {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsProbabilityMeasure Pr] {μ : S → ℝ} {X : ℕ → Ω → S} (hX : IsMarkovChain Pr μ P X) :
    ∑ i, π i / π' i * π' i = 1 ∧
    Tendsto (fun N : ℕ ↦ ∫ ω, (timeMean (fun t ω ↦ π (X t ω) / π' (X t ω)) N ω - 1) ^ 2 ∂Pr) atTop
      (𝓝 0) ∧
    Tendsto (fun N : ℕ ↦ ∫ ω, (timeMean (fun t ω ↦ f (X t ω) * π (X t ω) / π' (X t ω)) N ω -
      ∑ i, f i * π i) ^ 2 ∂Pr) atTop (𝓝 0) := by
  have hst : MarkovChain.IsStationary P π' := ⟨fun i ↦ (hπ' i).le, hπ'1, hs⟩
  have h1 : ∑ i, π i / π' i * π' i = 1 := by
    rw [← hπ1]
    exact sum_congr rfl fun i _ ↦ div_mul_cancel₀ _ (hπ' i).ne'
  have h2 : ∑ i, f i * π i / π' i * π' i = ∑ i, f i * π i :=
    sum_congr rfl fun i _ ↦ div_mul_cancel₀ _ (hπ' i).ne'
  refine ⟨h1, ?_, ?_⟩
  · simpa only [h1] using External.Chung1960.tendsto_meanSquare_timeMean hP hirr hst
      (fun i ↦ π i / π' i) hX
  · simpa only [h2] using External.Chung1960.tendsto_meanSquare_timeMean hP hirr hst
      (fun i ↦ f i * π i / π' i) hX

/-! ### Limits of variances and covariances -/

/-- **The covariances of the means**: `N cov(F̄, Ḡ)` has a limit, the same for every initial law. -/
private theorem exists_tendsto_covariance_timeMean (hP : P ∈ Matrix.rowStochastic ℝ S)
    (hirr : P.IsIrreducible) {ρ : S → ℝ} (hρ : MarkovChain.IsStationary P ρ) (F G : S → ℝ) :
    ∃ c : ℝ, ∀ (Ω : Type u) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
      (μ : S → ℝ) (X : ℕ → Ω → S), IsMarkovChain Pr μ P X →
        Tendsto (fun N : ℕ ↦ N * cov[timeMean (fun t ω ↦ F (X t ω)) N,
          timeMean (fun t ω ↦ G (X t ω)) N; Pr]) atTop (𝓝 c) := by
  obtain ⟨c, C, hC⟩ := MarkovChain.exists_abs_integral_mul_sub_le.{u} hP hirr hρ F G
  obtain ⟨A, hA⟩ := MarkovChain.exists_abs_integral_centredSum_le.{u} hP hirr hρ F
  obtain ⟨B, hB⟩ := MarkovChain.exists_abs_integral_centredSum_le.{u} hP hirr hρ G
  refine ⟨c, fun Ω _ Pr _ μ X hX ↦ ?_⟩
  have hroot : Tendsto (fun N : ℕ ↦ C * (1 / √(N : ℝ)) + A * B * (1 / (N : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ 1 / √(N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using (h1.const_mul C).add (tendsto_one_div_atTop_nhds_zero_nat.const_mul (A * B))
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hroot)
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 (F : S → ℝ) : timeMean (fun t ω ↦ F (X t ω)) N =
      fun ω ↦ (N : ℝ)⁻¹ * MarkovChain.centredSum ρ F X N ω + ∑ s, F s * ρ s := by
    funext ω
    rw [← sub_eq_iff_eq_add, timeMean_sub ρ F X hN, div_eq_inv_mul]
  have h2 (F : S → ℝ) : MemLp (MarkovChain.centredSum ρ F X N) 2 Pr := by
    have h3 : MarkovChain.centredSum ρ F X N =
        fun ω ↦ N * (timeMean (fun t ω ↦ F (X t ω)) N ω - ∑ s, F s * ρ s) := by
      funext ω
      rw [timeMean_sub ρ F X hN, mul_div_cancel₀ _ hN'.ne']
    rw [h3]
    exact ((memLp_timeMean hX.1 F N 2).sub (memLp_const _)).const_mul _
  have h4 (F : S → ℝ) := ((h2 F).const_mul (N : ℝ)⁻¹).integrable one_le_two
  rw [h1 F, h1 G, covariance_add_const_left (h4 F), covariance_add_const_right (h4 G),
    covariance_const_mul_left, covariance_const_mul_right, covariance_eq_sub (h2 F) (h2 G)]
  have h5 := hC Ω Pr μ X hX N
  have h6 := mul_le_mul (hA Ω Pr μ X hX N) (hB Ω Pr μ X hX N) (abs_nonneg _)
    ((abs_nonneg _).trans (hA Ω Pr μ X hX N))
  rw [← abs_mul] at h6
  set p := ∫ ω, MarkovChain.centredSum ρ F X N ω * MarkovChain.centredSum ρ G X N ω ∂Pr with hp
  set q := (∫ ω, MarkovChain.centredSum ρ F X N ω ∂Pr) *
    ∫ ω, MarkovChain.centredSum ρ G X N ω ∂Pr with hq
  have h7 : (N : ℝ) * ((N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * (p - q))) - c = (p - N * c - q) / N := by
    field_simp
    ring
  change ‖(N : ℝ) * ((N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * (p - q))) - c‖ ≤ _
  rw [h7, Real.norm_eq_abs, abs_div, Nat.abs_cast]
  calc |p - N * c - q| / N ≤ (C * √N + A * B) / N := by
        gcongr
        exact (abs_sub _ _).trans (add_le_add h5 h6)
    _ = C * (√N / N) + A * B * (1 / N) := by ring
    _ = C * (1 / √N) + A * B * (1 / N) := by rw [Real.sqrt_div_self']

/-- **The fourth moment of the mean** about its limit is of order `1 / N ^ 2`, uniformly in the
initial law. -/
private theorem exists_integral_timeMean_pow_four_le (hP : P ∈ Matrix.rowStochastic ℝ S)
    (hirr : P.IsIrreducible) {ρ : S → ℝ} (hρ : MarkovChain.IsStationary P ρ) (F : S → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
      (μ : S → ℝ) (X : ℕ → Ω → S), IsMarkovChain Pr μ P X → ∀ N : ℕ, 0 < N →
        ∫ ω, (timeMean (fun t ω ↦ F (X t ω)) N ω - ∑ s, F s * ρ s) ^ 4 ∂Pr ≤ C / N ^ 2 := by
  obtain ⟨C, hC⟩ := MarkovChain.exists_integral_pow_four_le.{u} hP hirr hρ F
  refine ⟨|C|, abs_nonneg C, fun Ω _ Pr _ μ X hX N hN ↦ ?_⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [timeMean_sub ρ F X hN, div_pow]
  rw [integral_div]
  calc (∫ ω, MarkovChain.centredSum ρ F X N ω ^ 4 ∂Pr) / N ^ 4 ≤ |C| * N ^ 2 / N ^ 4 := by
        gcongr
        exact (hC Ω Pr μ X hX N).trans (by gcongr; exact le_abs_self C)
    _ = |C| / N ^ 2 := by field_simp

/-- The mean of `F̄` tends to the mean of `F` under the stationary law. -/
private theorem tendsto_integral_timeMean (hP : P ∈ Matrix.rowStochastic ℝ S)
    (hirr : P.IsIrreducible) {ρ : S → ℝ} (hρ : MarkovChain.IsStationary P ρ) (F : S → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr] {μ : S → ℝ}
    {X : ℕ → Ω → S} (hX : IsMarkovChain Pr μ P X) :
    Tendsto (fun N : ℕ ↦ ∫ ω, timeMean (fun t ω ↦ F (X t ω)) N ω ∂Pr) atTop
      (𝓝 (∑ s, F s * ρ s)) := by
  obtain ⟨B, hB⟩ := MarkovChain.exists_abs_integral_centredSum_le hP hirr hρ F
  have hlim := tendsto_one_div_atTop_nhds_zero_nat.const_mul B
  rw [mul_zero] at hlim
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hlim)
  filter_upwards [eventually_gt_atTop 0] with N hN
  have h1 : ∫ ω, timeMean (fun t ω ↦ F (X t ω)) N ω ∂Pr - ∑ s, F s * ρ s =
      (∫ ω, MarkovChain.centredSum ρ F X N ω ∂Pr) / N := by
    rw [← integral_div]
    simp only [← timeMean_sub ρ F X hN]
    rw [integral_sub ((memLp_timeMean hX.1 F N 1).integrable le_rfl) (integrable_const _)]
    simp
  rw [h1, Real.norm_eq_abs, abs_div, Nat.abs_cast, mul_one_div]
  gcongr
  exact hB _ Pr μ X hX N

/-- **The variance of the ratio** (`2.5:ratiovariance`), p. 103: for `Î = Ȳ / Z̄`,
`var(Ȳ / Z̄) ≃ {var(Ȳ) - 2 I cov(Ȳ, Z̄) + I² var(Z̄)} / {E(Z̄)}²`. For the chain with stationary
distribution proportional to `π'`, `N` times either side has the same limit as `N → ∞`. The paper
prints `var(Z)` for `var(Z̄)`. -/
theorem ratio_variance (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible)
    (hπ : ∀ i, 0 < π i) (hπ' : ∀ i, 0 < π' i) (hs : Matrix.vecMul π' P = π') (f : S → ℝ) :
    ∃ v : ℝ, ∀ (Ω : Type u) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
      (μ : S → ℝ) (X : ℕ → Ω → S), IsMarkovChain Pr μ P X →
        let Y : ℕ → Ω → ℝ := fun t ω ↦ f (X t ω) * π (X t ω) / π' (X t ω)
        let Z : ℕ → Ω → ℝ := fun t ω ↦ π (X t ω) / π' (X t ω)
        let I := weightedMean π f
        Tendsto (fun N : ℕ ↦ N * Var[ratioEstimate π π' f X N; Pr]) atTop (𝓝 v) ∧
        Tendsto (fun N : ℕ ↦ N * ((Var[timeMean Y N; Pr] -
            2 * I * cov[timeMean Y N, timeMean Z N; Pr] + I ^ 2 * Var[timeMean Z N; Pr]) /
              (∫ ω, timeMean Z N ω ∂Pr) ^ 2)) atTop (𝓝 v) := by
  rcases isEmpty_or_nonempty S with hS | hS
  · exact ⟨0, fun Ω _ Pr _ μ X hX ↦ absurd hX.nonempty (not_nonempty_iff.2 hS)⟩
  have hρ := isStationary_normalize hπ' hs
  let F : S → ℝ := fun i ↦ f i * π i / π' i
  let G : S → ℝ := fun i ↦ π i / π' i
  obtain ⟨c, hc, hcG⟩ := exists_pos_le (F := G) fun i ↦ div_pos (hπ i) (hπ' i)
  obtain ⟨v₁, h₁⟩ := exists_tendsto_covariance_timeMean.{u} hP hirr hρ F F
  obtain ⟨v₂, h₂⟩ := exists_tendsto_covariance_timeMean.{u} hP hirr hρ F G
  obtain ⟨v₃, h₃⟩ := exists_tendsto_covariance_timeMean.{u} hP hirr hρ G G
  obtain ⟨C₁, hC₁, hF4⟩ := exists_integral_timeMean_pow_four_le.{u} hP hirr hρ F
  obtain ⟨C₂, hC₂, hG4⟩ := exists_integral_timeMean_pow_four_le.{u} hP hirr hρ G
  have hb : 0 < weightedMean π' G :=
    div_pos (sum_pos (fun i _ ↦ mul_pos (div_pos (hπ i) (hπ' i)) (hπ' i)) univ_nonempty)
      (sum_pos (fun i _ ↦ hπ' i) univ_nonempty)
  refine ⟨(v₁ - 2 * weightedMean π f * v₂ + weightedMean π f ^ 2 * v₃) / weightedMean π' G ^ 2,
    fun Ω _ Pr _ μ X hX ↦ ?_⟩
  intro Y Z I
  have hmeasF N : Measurable (timeMean Y N) := measurable_timeMean hX.1 F N
  have hmeasG N : Measurable (timeMean Z N) := measurable_timeMean hX.1 G N
  have hEZ : Tendsto (fun N : ℕ ↦ ∫ ω, timeMean Z N ω ∂Pr) atTop (𝓝 (weightedMean π' G)) := by
    rw [← sum_mul_normalize]
    exact tendsto_integral_timeMean hP hirr hρ G hX
  have hright : Tendsto (fun N : ℕ ↦ N * ((Var[timeMean Y N; Pr] -
      2 * I * cov[timeMean Y N, timeMean Z N; Pr] + I ^ 2 * Var[timeMean Z N; Pr]) /
        (∫ ω, timeMean Z N ω ∂Pr) ^ 2)) atTop
      (𝓝 ((v₁ - 2 * I * v₂ + I ^ 2 * v₃) / weightedMean π' G ^ 2)) := by
    refine ((((h₁ Ω Pr μ X hX).sub ((h₂ Ω Pr μ X hX).const_mul (2 * I))).add
      ((h₃ Ω Pr μ X hX).const_mul (I ^ 2))).div (hEZ.pow 2) (pow_ne_zero 2 hb.ne')).congr
        fun N ↦ ?_
    rw [← covariance_self (hmeasF N).aemeasurable, ← covariance_self (hmeasG N).aemeasurable]
    simp only [F, G, Y, Z, Pi.div_apply]
    ring
  refine ⟨?_, hright⟩
  have hI : I = weightedMean π' F / weightedMean π' G := weightedMean_ratio hπ' f
  have hleft := External.HansenHurwitzMadow1953.tendsto_variance_ratio hmeasF hmeasG hc
    (fun N hN ↦ le_timeMean hcG X hN) (fun N ↦ memLp_timeMean hX.1 F N 4)
    (fun N ↦ memLp_timeMean hX.1 G N 4) (a := weightedMean π' F) (b := weightedMean π' G)
    (C := C₁ + C₂)
    (fun N hN ↦ by
      rw [← sum_mul_normalize]
      exact (hF4 Ω Pr μ X hX N hN).trans (by gcongr; linarith))
    (fun N hN ↦ by
      rw [← sum_mul_normalize]
      exact (hG4 Ω Pr μ X hX N hN).trans (by gcongr; linarith))
  rw [← hI] at hleft
  have := hleft.add hright
  rw [zero_add] at this
  exact this.congr fun N ↦ sub_add_cancel _ _

/-! ### The estimate of the variance of the ratio -/

section Paths

variable {Ω : Type*} {X : ℕ → Ω → S}

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S] in
/-- The mean over the times up to `N ≤ n` depends only on the states up to the time `n`. -/
private theorem timeMean_congr (F : S → ℝ) {n N : ℕ} (hN : N ≤ n) {ω ω' : Ω}
    (h : ∀ t ≤ n, X t ω = X t ω') :
    timeMean (fun t ω ↦ F (X t ω)) N ω = timeMean (fun t ω ↦ F (X t ω)) N ω' := by
  simp only [timeMean]
  congr 1
  exact sum_congr rfl fun t ht ↦ by rw [h t ((mem_Icc.1 ht).2.trans hN)]

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S] in
/-- The means over the blocks depend only on the states up to the time `LK`. -/
private theorem blockMean_congr (F : S → ℝ) {K L i : ℕ} (hi : i < L) {ω ω' : Ω}
    (h : ∀ t ≤ L * K, X t ω = X t ω') :
    blockMean (fun t ω ↦ F (X t ω)) K i ω = blockMean (fun t ω ↦ F (X t ω)) K i ω' := by
  simp only [blockMean]
  congr 1
  refine sum_congr rfl fun t ht ↦ ?_
  rw [h (i * K + t)]
  calc i * K + t ≤ i * K + K := Nat.add_le_add_left (mem_Icc.1 ht).2 _
    _ = (i + 1) * K := by ring
    _ ≤ L * K := Nat.mul_le_mul_right K hi

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S] in
/-- The estimate (3) depends only on the states up to the time `LK`. -/
private theorem blockCovariance_congr (F G : S → ℝ) {K L : ℕ} {ω ω' : Ω}
    (h : ∀ t ≤ L * K, X t ω = X t ω') :
    blockCovariance (fun t ω ↦ F (X t ω)) (fun t ω ↦ G (X t ω)) K L ω =
      blockCovariance (fun t ω ↦ F (X t ω)) (fun t ω ↦ G (X t ω)) K L ω' := by
  simp only [blockCovariance]
  congr 1
  refine sum_congr rfl fun i hi ↦ ?_
  rw [blockMean_congr F (mem_range.1 hi) h, blockMean_congr G (mem_range.1 hi) h,
    timeMean_congr F le_rfl h, timeMean_congr G le_rfl h]

omit [DecidableEq S] in
/-- A function of the first `n + 1` states of the chain has moments of all orders. -/
private theorem memLp_of_path [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    (hX : ∀ t, Measurable (X t)) {n : ℕ} {W : Ω → ℝ}
    (hW : ∀ ω ω', (∀ t ≤ n, X t ω = X t ω') → W ω = W ω') (p : ENNReal) : MemLp W p Pr := by
  have hfac : W.FactorsThrough fun ω ↦ fun t : Fin (n + 1) ↦ X t ω := fun ω ω' h ↦
    hW ω ω' fun t ht ↦ congrFun h ⟨t, Nat.lt_succ_of_le ht⟩
  have hmeas : Measurable fun ω ↦ fun t : Fin (n + 1) ↦ X t ω := Measurable.of_eval fun t ↦ hX t
  have h : MemLp (Function.extend (fun ω ↦ fun t : Fin (n + 1) ↦ X t ω) W 0 ∘
      fun ω ↦ fun t : Fin (n + 1) ↦ X t ω) p Pr :=
    MemLp.comp_of_map .of_discrete hmeas.aemeasurable
  convert h using 1
  funext ω
  exact (hfac.extend_apply 0 ω).symm

end Paths

section CauchySchwarz

variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}

/-- The Cauchy-Schwarz inequality for the mean of a product. -/
private theorem abs_integral_mul_le_sqrt {U W : Ω → ℝ} (hU : MemLp U 2 Pr) (hW : MemLp W 2 Pr) :
    |∫ ω, U ω * W ω ∂Pr| ≤ √(∫ ω, U ω ^ 2 ∂Pr) * √(∫ ω, W ω ^ 2 ∂Pr) := by
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := Pr) (f := U) (g := W) Real.HolderConjugate.two_two
    (by simpa using hU) (by simpa using hW)
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, ← Real.sqrt_eq_rpow] at h
  refine (abs_integral_le_integral_abs).trans (le_of_eq_of_le ?_ h)
  simp only [abs_mul]

/-- When `E(U²)` is bounded and `E(W²) → 0`, `E(UW) → 0`. -/
private theorem tendsto_integral_mul_zero {U W : ℕ → Ω → ℝ} {M : ℝ} (hU : ∀ K, MemLp (U K) 2 Pr)
    (hW : ∀ K, MemLp (W K) 2 Pr) (hM : ∀ᶠ K in atTop, ∫ ω, U K ω ^ 2 ∂Pr ≤ M)
    (h0 : Tendsto (fun K ↦ ∫ ω, W K ω ^ 2 ∂Pr) atTop (𝓝 0)) :
    Tendsto (fun K ↦ ∫ ω, U K ω * W K ω ∂Pr) atTop (𝓝 0) := by
  have hlim := h0.sqrt.const_mul √M
  rw [Real.sqrt_zero, mul_zero] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hM] with K hK
  exact (abs_integral_mul_le_sqrt (hU K) (hW K)).trans (by gcongr)

/-- Variables bounded by a constant times `|V|`, with `E(V²) → 0`, tend to zero in mean square. -/
private theorem tendsto_integral_sq_zero {V W : ℕ → Ω → ℝ} {k : ℝ} (hV : ∀ K, MemLp (V K) 2 Pr)
    (h : ∀ᶠ K in atTop, ∀ ω, |W K ω| ≤ k * |V K ω|)
    (h0 : Tendsto (fun K ↦ ∫ ω, V K ω ^ 2 ∂Pr) atTop (𝓝 0)) :
    Tendsto (fun K ↦ ∫ ω, W K ω ^ 2 ∂Pr) atTop (𝓝 0) := by
  have hlim := h0.const_mul (k ^ 2)
  rw [mul_zero] at hlim
  refine squeeze_zero' (.of_forall fun K ↦ integral_nonneg fun ω ↦ sq_nonneg _) ?_ hlim
  filter_upwards [h] with K hK
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun ω ↦ sq_nonneg _)
    ((hV K).integrable_sq.const_mul _) (.of_forall fun ω ↦ ?_)
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (hK ω) 2
  rwa [mul_pow, sq_abs, sq_abs] at h1

/-- The integral of a sum of four functions. -/
private theorem integral_add_four {u₀ u₁ u₂ u₃ : Ω → ℝ} (h₀ : Integrable u₀ Pr)
    (h₁ : Integrable u₁ Pr) (h₂ : Integrable u₂ Pr) (h₃ : Integrable u₃ Pr) :
    ∫ ω, u₀ ω ∂Pr + ∫ ω, u₁ ω ∂Pr + ∫ ω, u₂ ω ∂Pr + ∫ ω, u₃ ω ∂Pr =
      ∫ ω, (u₀ ω + u₁ ω + u₂ ω + u₃ ω) ∂Pr := by
  rw [integral_add (f := fun ω ↦ u₀ ω + u₁ ω + u₂ ω) ((h₀.add h₁).add h₂) h₃,
    integral_add (f := fun ω ↦ u₀ ω + u₁ ω) (h₀.add h₁) h₂, integral_add h₀ h₁]

end CauchySchwarz

/-- `(∑ u_i w_i)² ≤ (L / 2) ∑ (u_i⁴ + w_i⁴)`. -/
private theorem sq_sum_mul_le (u w : ℕ → ℝ) (L : ℕ) :
    (∑ i ∈ range L, u i * w i) ^ 2 ≤ L * ∑ i ∈ range L, (u i ^ 4 + w i ^ 4) / 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := range L) (f := fun i ↦ u i * w i)
  rw [card_range] at h
  refine h.trans ?_
  gcongr with i
  nlinarith [sq_nonneg (u i ^ 2 - w i ^ 2)]

/-- `(x - y)⁴ ≤ 8 (x⁴ + y⁴)`. -/
private theorem sub_pow_four_le (x y : ℝ) : (x - y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := by
  nlinarith [sq_nonneg (x + y), sq_nonneg (x ^ 2 - y ^ 2), sq_nonneg (x - y),
    mul_nonneg (sq_nonneg (x + y)) (sq_nonneg (x + y)),
    mul_nonneg (sq_nonneg (x + y)) (sq_nonneg (x - y))]

/-- **The second moment of the estimate (3)**: `(N s_F̄Ḡ)²`, `N = LK`, has a bounded mean. The
blocks are chains themselves, so that the means over the blocks have fourth moments of order
`1 / K ^ 2` about the limits. -/
private theorem exists_integral_sq_blockCovariance_le (hP : P ∈ Matrix.rowStochastic ℝ S)
    (hirr : P.IsIrreducible) {ρ : S → ℝ} (hρ : MarkovChain.IsStationary P ρ) (F G : S → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr] {μ : S → ℝ}
    {X : ℕ → Ω → S} (hX : IsMarkovChain Pr μ P X) {L : ℕ} (hL : 2 ≤ L) :
    ∃ M : ℝ, ∀ K : ℕ, 0 < K →
      ∫ ω, ((L * K : ℝ) * blockCovariance (fun t ω ↦ F (X t ω)) (fun t ω ↦ G (X t ω)) K L ω) ^ 2
        ∂Pr ≤ M := by
  obtain ⟨C₁, hC₁, hF⟩ := exists_integral_timeMean_pow_four_le hP hirr hρ F
  obtain ⟨C₂, hC₂, hG⟩ := exists_integral_timeMean_pow_four_le hP hirr hρ G
  refine ⟨8 * L ^ 2 * (C₁ + C₂), fun K hK ↦ ?_⟩
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hN : 0 < L * K := Nat.mul_pos (by omega) hK
  -- the deviations of the means over a block and over all observations
  let p (F : S → ℝ) (i : ℕ) (ω : Ω) : ℝ :=
    (blockMean (fun t ω ↦ F (X t ω)) K i ω - ∑ s, F s * ρ s) ^ 4 +
      (timeMean (fun t ω ↦ F (X t ω)) (L * K) ω - ∑ s, F s * ρ s) ^ 4
  have hp (F : S → ℝ) (i : ℕ) (ω : Ω) :
      (blockMean (fun t ω ↦ F (X t ω)) K i ω - timeMean (fun t ω ↦ F (X t ω)) (L * K) ω) ^ 4 ≤
        8 * p F i ω := by
    refine le_of_eq_of_le ?_ (sub_pow_four_le _ _)
    ring
  have hint1 (F : S → ℝ) (i : ℕ) :
      Integrable (fun ω ↦ (blockMean (fun t ω ↦ F (X t ω)) K i ω - ∑ s, F s * ρ s) ^ 4) Pr :=
    (memLp_of_path hX.1 (n := (i + 1) * K) (fun ω ω' h ↦ by
      rw [blockMean_congr F (Nat.lt_succ_self i) h]) 1).integrable le_rfl
  have hint2 (F : S → ℝ) :
      Integrable (fun ω ↦ (timeMean (fun t ω ↦ F (X t ω)) (L * K) ω - ∑ s, F s * ρ s) ^ 4) Pr :=
    (memLp_of_path hX.1 (n := L * K) (fun ω ω' h ↦ by
      rw [timeMean_congr F le_rfl h]) 1).integrable le_rfl
  have hint (F : S → ℝ) (i : ℕ) : Integrable (p F i) Pr := (hint1 F i).add (hint2 F)
  have hpint {F : S → ℝ} {C : ℝ} (hC : 0 ≤ C)
      (h : ∀ (Ω : Type _) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
        (μ : S → ℝ) (X : ℕ → Ω → S), IsMarkovChain Pr μ P X → ∀ N : ℕ, 0 < N →
          ∫ ω, (timeMean (fun t ω ↦ F (X t ω)) N ω - ∑ s, F s * ρ s) ^ 4 ∂Pr ≤ C / N ^ 2)
      (i : ℕ) : ∫ ω, p F i ω ∂Pr ≤ 2 * C / K ^ 2 := by
    have h1 : ∫ ω, (blockMean (fun t ω ↦ F (X t ω)) K i ω - ∑ s, F s * ρ s) ^ 4 ∂Pr ≤ C / K ^ 2 :=
      h Ω Pr (fun s ↦ Pr.real {ω | X (i * K) ω = s}) (fun t ↦ X (i * K + t))
        (MarkovChain.IsMarkovChain.shift hP hX (i * K)) K hK
    have h2 := h Ω Pr μ X hX (L * K) hN
    have h3 : C / ((L * K : ℕ) : ℝ) ^ 2 ≤ C / K ^ 2 := by
      gcongr
      exact Nat.le_mul_of_pos_left K (by omega)
    simp only [p]
    rw [integral_add (hint1 F i) (hint2 F)]
    calc _ ≤ C / K ^ 2 + C / K ^ 2 := add_le_add h1 (h2.trans h3)
      _ = _ := by ring
  have hbound (ω : Ω) :
      ((L * K : ℝ) * blockCovariance (fun t ω ↦ F (X t ω)) (fun t ω ↦ G (X t ω)) K L ω) ^ 2 ≤
        K ^ 2 * (L * ∑ i ∈ range L, 4 * (p F i ω + p G i ω)) := by
    set s := ∑ i ∈ range L,
      (blockMean (fun t ω ↦ F (X t ω)) K i ω - timeMean (fun t ω ↦ F (X t ω)) (L * K) ω) *
        (blockMean (fun t ω ↦ G (X t ω)) K i ω - timeMean (fun t ω ↦ G (X t ω)) (L * K) ω) with hs
    have h1 : (L * K : ℝ) * blockCovariance (fun t ω ↦ F (X t ω)) (fun t ω ↦ G (X t ω)) K L ω =
        K * s / (L - 1) := by
      have h2 : (L : ℝ) - 1 ≠ 0 := by linarith
      have h3 : (L : ℝ) ≠ 0 := by linarith
      rw [blockCovariance, ← hs]
      field_simp
    have h4 : s ^ 2 ≤ L * ∑ i ∈ range L, 4 * (p F i ω + p G i ω) := by
      refine (sq_sum_mul_le _ _ L).trans ?_
      gcongr with i
      linarith [hp F i ω, hp G i ω]
    rw [h1, div_pow, mul_pow]
    calc (K : ℝ) ^ 2 * s ^ 2 / (L - 1) ^ 2 ≤ K ^ 2 * s ^ 2 :=
          div_le_self (by positivity) (one_le_pow₀ (by linarith))
      _ ≤ _ := by gcongr
  have hint3 (i : ℕ) : Integrable (fun ω ↦ 4 * (p F i ω + p G i ω)) Pr :=
    ((hint F i).add (hint G i)).const_mul 4
  calc _ ≤ ∫ ω, K ^ 2 * (L * ∑ i ∈ range L, 4 * (p F i ω + p G i ω)) ∂Pr :=
        integral_mono_of_nonneg (.of_forall fun ω ↦ sq_nonneg _)
          (((integrable_finsetSum _ fun i _ ↦ hint3 i).const_mul _).const_mul _) (.of_forall hbound)
    _ = K ^ 2 * (L * ∑ i ∈ range L, 4 * (∫ ω, p F i ω ∂Pr + ∫ ω, p G i ω ∂Pr)) := by
        rw [integral_const_mul, integral_const_mul,
          integral_finsetSum _ fun i _ ↦ hint3 i]
        congr 2
        refine sum_congr rfl fun i _ ↦ ?_
        rw [integral_const_mul, integral_add (hint F i) (hint G i)]
    _ ≤ K ^ 2 * (L * ∑ _i ∈ range L, 4 * (2 * C₁ / K ^ 2 + 2 * C₂ / K ^ 2)) := by
        gcongr with i
        · exact hpint hC₁ hF i
        · exact hpint hC₂ hG i
    _ = 8 * L ^ 2 * (C₁ + C₂) := by
        rw [sum_const, card_range, nsmul_eq_mul]
        field_simp
        ring

/-- With `D = Y - I Z`, the numerator of the estimate is
`s²_D̄ - 2 (r - I) s_D̄Z̄ + (r - I)² s²_Z̄`. -/
private theorem numerator_eq {Ω : Type*} {Y Z D : ℕ → Ω → ℝ} {I : ℝ}
    (h : ∀ t ω, Y t ω = D t ω + I * Z t ω) (r : ℝ) (K L : ℕ) (ω : Ω) :
    blockCovariance Y Y K L ω - 2 * r * blockCovariance Y Z K L ω +
        r ^ 2 * blockCovariance Z Z K L ω =
      blockCovariance D D K L ω - 2 * (r - I) * blockCovariance D Z K L ω +
        (r - I) ^ 2 * blockCovariance Z Z K L ω := by
  have h1 (i : ℕ) : blockMean Y K i ω = blockMean D K i ω + I * blockMean Z K i ω := by
    simp only [blockMean, h, sum_add_distrib, ← mul_sum]
    ring
  have h2 : timeMean Y (L * K) ω = timeMean D (L * K) ω + I * timeMean Z (L * K) ω := by
    simp only [timeMean, h, sum_add_distrib, ← mul_sum]
    ring
  simp only [blockCovariance, h1, h2, ← mul_div_assoc, ← sub_div, ← add_div, mul_sum,
    ← sum_sub_distrib, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun i _ ↦ by ring

/-- **The estimate of the variance of the ratio** (`2.5:ratiovariance-estimate`), p. 103: the
variance of `Î` may be estimated by `(s²_Ȳ - 2 Î s_ȲZ̄ + Î² s²_Z̄) / Z̄²`, with `s²_Ȳ`, `s_ȲZ̄` and
`s²_Z̄` obtained as in (2) and (3): with `L` blocks of `K → ∞` observations, `N` times its mean, `N
= LK`, has the same limit as `N var(Î)`. The paper prints `s_Z̄` for `s²_Z̄` in the formula. -/
theorem ratio_variance_estimate (hP : P ∈ Matrix.rowStochastic ℝ S)
    (hirr : P.IsIrreducible) (hπ : ∀ i, 0 < π i) (hπ' : ∀ i, 0 < π' i)
    (hs : Matrix.vecMul π' P = π') (f : S → ℝ) {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsProbabilityMeasure Pr] {μ : S → ℝ} {X : ℕ → Ω → S} (hX : IsMarkovChain Pr μ P X) {v : ℝ}
    (hv : Tendsto (fun N : ℕ ↦ N * Var[ratioEstimate π π' f X N; Pr]) atTop (𝓝 v)) {L : ℕ}
    (hL : 2 ≤ L) :
    let Y : ℕ → Ω → ℝ := fun t ω ↦ f (X t ω) * π (X t ω) / π' (X t ω)
    let Z : ℕ → Ω → ℝ := fun t ω ↦ π (X t ω) / π' (X t ω)
    Tendsto (fun K : ℕ ↦ (L * K : ℝ) * ∫ ω, (blockCovariance Y Y K L ω -
        2 * ratioEstimate π π' f X (L * K) ω * blockCovariance Y Z K L ω +
          ratioEstimate π π' f X (L * K) ω ^ 2 * blockCovariance Z Z K L ω) /
            timeMean Z (L * K) ω ^ 2 ∂Pr) atTop (𝓝 v) := by
  intro Y Z
  have : Nonempty S := hX.nonempty
  have hρ := isStationary_normalize hπ' hs
  have hLK : Tendsto (fun K : ℕ ↦ L * K) atTop atTop :=
    tendsto_id.const_mul_atTop' (by omega : 0 < L)
  let I : ℝ := weightedMean π f
  let F : S → ℝ := fun i ↦ f i * π i / π' i
  let g : S → ℝ := fun i ↦ (f i - I) * π i / π' i
  let G : S → ℝ := fun i ↦ π i / π' i
  let D : ℕ → Ω → ℝ := fun t ω ↦ g (X t ω)
  let b : ℝ := weightedMean π' G
  let δ : ℕ → Ω → ℝ := fun K ω ↦ ratioEstimate π π' f X (L * K) ω - I
  obtain ⟨c, hc, hcG⟩ := exists_pos_le (F := G) fun i ↦ div_pos (hπ i) (hπ' i)
  have hZ (K : ℕ) (hK : 0 < K) (ω : Ω) : c ≤ timeMean Z (L * K) ω :=
    le_timeMean hcG X (Nat.mul_pos (by omega) hK) ω
  have hb : 0 < b :=
    div_pos (sum_pos (fun i _ ↦ mul_pos (div_pos (hπ i) (hπ' i)) (hπ' i)) univ_nonempty)
      (sum_pos (fun i _ ↦ hπ' i) univ_nonempty)
  -- `δ` is bounded, and tends to zero in mean square, as `Z̄ - b` does
  have hδ (K : ℕ) (hK : 0 < K) (ω : Ω) : |δ K ω| ≤ (∑ s, |g s|) / c := by
    have h := hZ K hK ω
    have h1 : δ K ω = timeMean D (L * K) ω / timeMean Z (L * K) ω :=
      ratioEstimate_sub f I X (L * K) ω (hc.trans_le h).ne'
    rw [h1, abs_div, abs_of_pos (hc.trans_le h)]
    exact div_le_div₀ (sum_nonneg fun _ _ ↦ abs_nonneg _) (abs_timeMean_le g X _ ω) hc h
  have hδ0 : Tendsto (fun K ↦ ∫ ω, δ K ω ^ 2 ∂Pr) atTop (𝓝 0) :=
    (equation7 hP hirr hπ hπ' hs f hX).comp hLK
  have hZ0 : Tendsto (fun K ↦ ∫ ω, (timeMean Z (L * K) ω - b) ^ 2 ∂Pr) atTop (𝓝 0) := by
    have h := (External.Chung1960.tendsto_meanSquare_timeMean hP hirr hρ G hX).comp hLK
    rw [sum_mul_normalize] at h
    exact h
  -- all variables are functions of the states up to the time `LK`
  have hcZ {K : ℕ} {ω ω' : Ω} (h : ∀ t ≤ L * K, X t ω = X t ω') :
      timeMean Z (L * K) ω = timeMean Z (L * K) ω' := timeMean_congr G le_rfl h
  have hcδ {K : ℕ} {ω ω' : Ω} (h : ∀ t ≤ L * K, X t ω = X t ω') : δ K ω = δ K ω' := by
    simp only [δ, ratioEstimate]
    rw [timeMean_congr F le_rfl h, hcZ h]
  have hU (F G : S → ℝ) (K : ℕ) : MemLp (fun ω ↦
      (L * K : ℝ) * blockCovariance (fun t ω ↦ F (X t ω)) (fun t ω ↦ G (X t ω)) K L ω) 2 Pr :=
    memLp_of_path hX.1 (n := L * K) (fun ω ω' h ↦ by rw [blockCovariance_congr F G h]) 2
  have hW₁ (K : ℕ) : MemLp (fun ω ↦ 1 / timeMean Z (L * K) ω ^ 2 - 1 / b ^ 2) 2 Pr :=
    memLp_of_path hX.1 (n := L * K) (fun ω ω' h ↦ by rw [hcZ h]) 2
  have hW₂ (K : ℕ) : MemLp (fun ω ↦ -2 * δ K ω / timeMean Z (L * K) ω ^ 2) 2 Pr :=
    memLp_of_path hX.1 (n := L * K) (fun ω ω' h ↦ by rw [hcZ h, hcδ h]) 2
  have hW₃ (K : ℕ) : MemLp (fun ω ↦ δ K ω ^ 2 / timeMean Z (L * K) ω ^ 2) 2 Pr :=
    memLp_of_path hX.1 (n := L * K) (fun ω ω' h ↦ by rw [hcZ h, hcδ h]) 2
  have hδm (K : ℕ) : MemLp (δ K) 2 Pr := memLp_of_path hX.1 (n := L * K) (fun ω ω' ↦ hcδ) 2
  have hZm (K : ℕ) : MemLp (fun ω ↦ timeMean Z (L * K) ω - b) 2 Pr :=
    memLp_of_path hX.1 (n := L * K) (fun ω ω' h ↦ by rw [hcZ h]) 2
  -- the three remainders tend to zero in the mean
  have hR₁ : Tendsto (fun K : ℕ ↦ ∫ ω, (L * K : ℝ) * blockCovariance D D K L ω *
      (1 / timeMean Z (L * K) ω ^ 2 - 1 / b ^ 2) ∂Pr) atTop (𝓝 0) := by
    obtain ⟨M, hM⟩ := exists_integral_sq_blockCovariance_le hP hirr hρ g g hX hL
    refine tendsto_integral_mul_zero (hU g g) hW₁ ((eventually_gt_atTop 0).mono hM)
      (tendsto_integral_sq_zero (k := 1 / (c * b ^ 2) + 1 / (c ^ 2 * b)) hZm ?_ hZ0)
    filter_upwards [eventually_gt_atTop 0] with K hK ω
    have h := hZ K hK ω
    have h0 := hc.trans_le h
    have h1 : 1 / timeMean Z (L * K) ω ^ 2 - 1 / b ^ 2 =
        -((1 / (timeMean Z (L * K) ω * b ^ 2) + 1 / (timeMean Z (L * K) ω ^ 2 * b)) *
          (timeMean Z (L * K) ω - b)) := by
      field_simp
      ring
    rw [h1, abs_neg, abs_mul, abs_of_pos (by positivity)]
    gcongr
  have hR₂ : Tendsto (fun K : ℕ ↦ ∫ ω, (L * K : ℝ) * blockCovariance D Z K L ω *
      (-2 * δ K ω / timeMean Z (L * K) ω ^ 2) ∂Pr) atTop (𝓝 0) := by
    obtain ⟨M, hM⟩ := exists_integral_sq_blockCovariance_le hP hirr hρ g G hX hL
    refine tendsto_integral_mul_zero (hU g G) hW₂ ((eventually_gt_atTop 0).mono hM)
      (tendsto_integral_sq_zero (k := 2 / c ^ 2) hδm ?_ hδ0)
    filter_upwards [eventually_gt_atTop 0] with K hK ω
    have h := hZ K hK ω
    rw [abs_div, abs_mul, abs_neg, abs_two, abs_of_pos (pow_pos (hc.trans_le h) 2),
      div_mul_eq_mul_div]
    gcongr
  have hR₃ : Tendsto (fun K : ℕ ↦ ∫ ω, (L * K : ℝ) * blockCovariance Z Z K L ω *
      (δ K ω ^ 2 / timeMean Z (L * K) ω ^ 2) ∂Pr) atTop (𝓝 0) := by
    obtain ⟨M, hM⟩ := exists_integral_sq_blockCovariance_le hP hirr hρ G G hX hL
    refine tendsto_integral_mul_zero (hU G G) hW₃ ((eventually_gt_atTop 0).mono hM)
      (tendsto_integral_sq_zero (k := (∑ s, |g s|) / c / c ^ 2) hδm ?_ hδ0)
    filter_upwards [eventually_gt_atTop 0] with K hK ω
    have h := hZ K hK ω
    rw [abs_div, abs_of_pos (pow_pos (hc.trans_le h) 2), abs_pow, pow_two (|δ K ω|),
      div_mul_eq_mul_div]
    gcongr
    exact hδ K hK ω
  -- the limit of the main term is `v b²`
  obtain ⟨w, hw⟩ := chain_blockCovariance hP hirr hρ g g
  obtain ⟨hcov, hmain⟩ := hw Ω Pr μ X hX L hL
  have hwv : w / b ^ 2 = v := by
    obtain ⟨v', hv'⟩ := ratio_variance hP hirr hπ hπ' hs f
    obtain ⟨h1, h2⟩ := hv' Ω Pr μ X hX
    rw [tendsto_nhds_unique hv h1]
    have hEZ : Tendsto (fun N : ℕ ↦ ∫ ω, timeMean Z N ω ∂Pr) atTop (𝓝 b) := by
      have h := tendsto_integral_timeMean hP hirr hρ G hX
      rw [sum_mul_normalize] at h
      exact h
    refine tendsto_nhds_unique ((hcov.div ((hEZ.comp hLK).pow 2) (pow_ne_zero 2 hb.ne')).congr
      fun K ↦ ?_) (h2.comp hLK)
    have hY2 : MemLp (timeMean Y (L * K)) 2 Pr := memLp_timeMean hX.1 F (L * K) 2
    have hZ2 : MemLp (timeMean Z (L * K)) 2 Pr := memLp_timeMean hX.1 G (L * K) 2
    have h3 : timeMean D (L * K) = fun ω ↦ timeMean Y (L * K) ω - I * timeMean Z (L * K) ω :=
      funext fun ω ↦ (timeMean_sub_mul π π' f I X (L * K) ω).symm
    have h4 : cov[timeMean D (L * K), timeMean D (L * K); Pr] = Var[timeMean Y (L * K); Pr] -
        2 * I * cov[timeMean Y (L * K), timeMean Z (L * K); Pr] +
          I ^ 2 * Var[timeMean Z (L * K); Pr] := by
      rw [covariance_self (measurable_timeMean hX.1 g (L * K)).aemeasurable, h3,
        variance_fun_sub hY2 (hZ2.const_mul I), variance_const_mul, covariance_const_mul_right]
      ring
    simp only [Pi.div_apply, Function.comp_apply]
    rw [← h4, Nat.cast_mul, mul_div_assoc]
  have hlim := (((hmain.div_const (b ^ 2)).add hR₁).add hR₂).add hR₃
  rw [hwv, add_zero, add_zero, add_zero] at hlim
  refine hlim.congr fun K ↦ ?_
  have hi₀ := ((hU g g K).integrable one_le_two).div_const (b ^ 2)
  have hi₁ := (hU g g K).integrable_mul (hW₁ K)
  have hi₂ := (hU g G K).integrable_mul (hW₂ K)
  have hi₃ := (hU G G K).integrable_mul (hW₃ K)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_div]
  refine (integral_add_four hi₀ hi₁ hi₂ hi₃).trans (integral_congr_ae (.of_forall fun ω ↦ ?_))
  have h : ∀ t ω, Y t ω = D t ω + I * Z t ω := fun t ω ↦ by simp only [Y, Z, D, g]; ring
  simp only [Pi.mul_apply]
  rw [numerator_eq h]
  simp only [δ]
  ring

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
/-- **Independent samples from `π'`** (`2.5:independent`), p. 103: with `q_ij = π'_j` for all `i`
and `j`, `Q` is a transition matrix, and Metropolis's method for `π` gives an irreducible `P` with
`π` as its unique stationary distribution; so `Î` is a mean of the values `f(X(t))`, without the
weights `π_i / π'_i`. The weights enter only through the test ratio, `(π_j / π'_j) / (π_i / π'_i)`.
-/
theorem independent_proposals {π π' : S → ℝ} (hπ : ∀ i, 0 < π i) (hπ1 : ∑ i, π i = 1)
    (hπ' : ∀ i, 0 < π' i) (hπ'1 : ∑ i, π' i = 1) :
    let Q : Matrix S S ℝ := Matrix.of fun _ j ↦ π' j
    let P := transitionMatrix Q (acceptance π Q (metropolisS π Q))
    Q ∈ Matrix.rowStochastic ℝ S ∧ P ∈ Matrix.rowStochastic ℝ S ∧ P.IsIrreducible ∧
      Matrix.vecMul π P = π ∧ (∀ π'' : S → ℝ, MarkovChain.IsStationary P π'' → π'' = π) ∧
      ∀ i j, testRatio π Q i j = (π j / π' j) / (π i / π' i) := by
  intro Q P
  have hQ : Q ∈ Matrix.rowStochastic ℝ S :=
    Matrix.mem_rowStochastic_iff_sum.2 ⟨fun _ j ↦ (hπ' j).le, fun _ ↦ hπ'1⟩
  have hratio (i j : S) : testRatio π Q i j = (π j / π' j) / (π i / π' i) := by
    have := (hπ i).ne'
    have := (hπ' i).ne'
    have := (hπ' j).ne'
    simp only [testRatio, Q, Matrix.of_apply]
    field_simp
  obtain ⟨hP, hst, huniq⟩ := hastings_method hπ hπ1 hQ
    (fun i j ↦ (metropolis_choice hπ hQ i j).1) fun i j ↦ (metropolis_choice hπ hQ i j).2.1
  have hP0 (i j : S) (hij : i ≠ j) : 0 < P i j := by
    have h : P i j = π' j * min 1 (testRatio π Q i j) := by
      simp only [P, transitionMatrix, Matrix.of_apply, ite_eq_right hij]
      rw [(metropolis_choice hπ hQ i j).2.2 (hπ' j)]
      rfl
    rw [h, hratio]
    have := hπ i; have := hπ j; have := hπ' i; have := hπ' j
    positivity
  have hirr : P.IsIrreducible := by
    refine (irreducible_iff hP).2 fun i j ↦ ?_
    rcases eq_or_ne i j with rfl | hij
    · by_cases h : ∃ k, k ≠ i
      · obtain ⟨k, hk⟩ := h
        refine ⟨2, two_pos, ?_⟩
        rw [pow_two, Matrix.mul_apply]
        exact sum_pos' (fun l _ ↦ mul_nonneg (Matrix.nonneg_of_mem_rowStochastic hP)
          (Matrix.nonneg_of_mem_rowStochastic hP)) ⟨k, mem_univ _, mul_pos (hP0 i k hk.symm)
            (hP0 k i hk)⟩
      · push Not at h
        refine ⟨1, one_pos, ?_⟩
        have h1 := Matrix.sum_row_of_mem_rowStochastic hP i
        rw [Fintype.sum_eq_single i fun k hk ↦ absurd (h k) hk] at h1
        rw [pow_one, h1]
        exact one_pos
    · exact ⟨1, one_pos, by rw [pow_one]; exact hP0 i j hij⟩
  exact ⟨hQ, hP, hirr, hst, fun π'' h ↦ huniq hirr π'' h.1 h.2.1 h.2.2, hratio⟩

end Hastings1970
