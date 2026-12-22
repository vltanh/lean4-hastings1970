module

public import Hastings1970.Basic.Probability.SecondOrderStationary
public import Hastings1970.Defs
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.PeakFunction

/-! # Bartlett 1966: the variance of the mean of a stationary process

M. S. Bartlett, *An Introduction to Stochastic Processes*, 2nd edition, Cambridge University Press,
1966, p. 284, as Hastings (1970), Section 2.1, uses it. -/

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory

namespace External.Bartlett1966

variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]

/-- The correlation `ρ_j` of `Y(t)` and `Y(t + j)`, for a lag `j` of either sign, of a second-order
stationary process. -/
noncomputable def lagCorrelation (Y : ℕ → Ω → ℝ) (Pr : Measure Ω) (j : ℤ) : ℝ :=
  cov[Y 0, Y j.natAbs; Pr] / Var[Y 0; Pr]

/-- Among the pairs `(s, t)` with `1 ≤ s, t ≤ N`, the number of those with `t - s = j` is
`N - |j|`. -/
private theorem card_filter_sub_eq {N : ℕ} {j : ℤ} (hj : j ∈ Finset.Ioo (-N : ℤ) N) :
    (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p : ℕ × ℕ ↦ (p.2 : ℤ) - p.1 = j).card : ℝ) =
      N - |(j : ℝ)| := by
  rw [Finset.mem_Ioo] at hj
  have h : ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p : ℕ × ℕ ↦ (p.2 : ℤ) - p.1 = j).card =
      (Finset.Icc 1 (N - j.natAbs)).card := by
    refine Finset.card_nbij' (fun p ↦ min p.1 p.2) (fun t ↦ (t + (-j).toNat, t + j.toNat))
      ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_Icc, Set.mem_ofPred_eq,
        Finset.coe_Icc, Set.mem_Icc] at hp ⊢
      omega
    · intro t ht
      simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_Icc, Set.mem_ofPred_eq,
        Finset.coe_Icc, Set.mem_Icc] at ht ⊢
      omega
    · intro p hp
      simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_Icc, Set.mem_ofPred_eq] at hp
      ext <;> simp only <;> omega
    · intro t _
      simp only
      omega
  rw [h, Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_sub (by omega), Nat.cast_natAbs, Int.cast_abs]

/-- The sum of `a (t - s)` over `1 ≤ s, t ≤ N` is `∑ (N - |j|) a j` over the lags `|j| < N`. -/
private theorem sum_sum_sub_eq (N : ℕ) (a : ℤ → ℝ) :
    ∑ s ∈ Finset.Icc 1 N, ∑ t ∈ Finset.Icc 1 N, a ((t : ℤ) - s) =
      ∑ j ∈ Finset.Ioo (-N : ℤ) N, (N - |(j : ℝ)|) * a j := by
  rw [← Finset.sum_product', ← Finset.sum_fiberwise_of_maps_to
    (t := Finset.Ioo (-N : ℤ) N) (g := fun p : ℕ × ℕ ↦ (p.2 : ℤ) - p.1) fun p hp ↦ by
      simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_Ioo] at hp ⊢
      omega]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.1 hp).2], Finset.sum_const,
    nsmul_eq_mul, card_filter_sub_eq hj]

omit [IsProbabilityMeasure Pr] in
/-- The mean of `N` observations of a square integrable process is square integrable. -/
theorem timeMean_memLp {Y : ℕ → Ω → ℝ} (hY : ∀ t, MemLp (Y t) 2 Pr) (N : ℕ) :
    MemLp (Hastings1970.timeMean Y N) 2 Pr := by
  unfold Hastings1970.timeMean
  simp_rw [div_eq_mul_inv]
  exact (memLp_finsetSum _ fun t _ ↦ hY t).mul_const _

/-- The covariance of the means of `N` observations of two square integrable processes. -/
theorem timeMean_covariance {Y Z : ℕ → Ω → ℝ} (hY : ∀ t, MemLp (Y t) 2 Pr)
    (hZ : ∀ t, MemLp (Z t) 2 Pr) (N : ℕ) :
    cov[Hastings1970.timeMean Y N, Hastings1970.timeMean Z N; Pr] =
      (∑ s ∈ Finset.Icc 1 N, ∑ t ∈ Finset.Icc 1 N, cov[Y s, Z t; Pr]) / N ^ 2 := by
  unfold Hastings1970.timeMean
  rw [covariance_fun_div_left, covariance_fun_div_right,
    covariance_fun_sum_fun_sum' (fun s _ ↦ hY s) (fun t _ ↦ hZ t), div_div, sq]

omit [IsProbabilityMeasure Pr] in
/-- The covariance of `Y(s)` and `Y(t)` for a second-order stationary process depends on the lag
`|t - s|` only. -/
private theorem cov_eq_cov_zero {Y : ℕ → Ω → ℝ} (hY : IsSecondOrderStationary Y Pr) (s t : ℕ) :
    cov[Y s, Y t; Pr] = cov[Y 0, Y ((t : ℤ) - s).natAbs; Pr] := by
  rcases le_total s t with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [hY.cov, show ((s + k : ℕ) : ℤ) - s = k by push_cast; ring, Int.natAbs_natCast]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [covariance_comm, hY.cov, show (t : ℤ) - (t + k : ℕ) = -k by push_cast; ring, Int.natAbs_neg,
      Int.natAbs_natCast]

/-- The variance of the mean of a second-order stationary process in terms of the autocovariances:
`N var(Ȳ) = ∑_{j=-N+1}^{N-1} (1 - |j| / N) γ_j`. -/
theorem timeMean_mul_variance_eq_sum {Y : ℕ → Ω → ℝ} (hY : IsSecondOrderStationary Y Pr) {N : ℕ}
    (hN : 0 < N) :
    N * Var[Hastings1970.timeMean Y N; Pr] =
      ∑ j ∈ Finset.Ioo (-N : ℤ) N, (1 - |(j : ℝ)| / N) * cov[Y 0, Y j.natAbs; Pr] := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  rw [← covariance_self (timeMean_memLp hY.memLp N).aemeasurable,
    timeMean_covariance hY.memLp hY.memLp,
    Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ cov_eq_cov_zero hY s t,
    sum_sum_sub_eq N fun j ↦ cov[Y 0, Y j.natAbs; Pr], sq, ← mul_div_assoc,
    mul_div_mul_left _ _ hN0, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  field_simp

/-- **The variance of the mean** (`2.1:variance`), Hastings p. 98: for a stationary process with
variance `σ²` and correlations `ρ_j`, `var(Ȳ) = (σ² / N) ∑_{j=-N+1}^{N-1} (1 - |j| / N) ρ_j`. -/
theorem variance_timeMean {Y : ℕ → Ω → ℝ} (hY : IsSecondOrderStationary Y Pr) {N : ℕ} (hN : 0 < N) :
    Var[Hastings1970.timeMean Y N; Pr] =
      Var[Y 0; Pr] / N *
        ∑ j ∈ Finset.Ioo (-N : ℤ) N, (1 - |(j : ℝ)| / N) * lagCorrelation Y Pr j := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hcov (j : ℕ) : cov[Y 0, Y j; Pr] = Var[Y 0; Pr] * (cov[Y 0, Y j; Pr] / Var[Y 0; Pr]) := by
    rcases eq_or_ne Var[Y 0; Pr] 0 with h | h
    · rw [h, zero_mul]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_eq_integral_of_variance_eq_zero (hY.memLp 0) h] with ω hω
      simp [hω]
    · field_simp
  have h := timeMean_mul_variance_eq_sum hY hN
  rw [eq_comm, div_mul_eq_mul_div, div_eq_iff hN0, mul_comm _ (N : ℝ), h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hcov j.natAbs, lagCorrelation]
  ring

/-- The Fejér kernel, `F_N(ω) = |∑_{t=1}^N e^{itω}|² / N`. -/
private noncomputable def fejerKernel (N : ℕ) (ω : ℝ) : ℝ :=
  ‖∑ t ∈ Finset.Icc 1 N, Complex.exp (Complex.I * ω) ^ t‖ ^ 2 / N

private theorem fejerKernel_nonneg (N : ℕ) (ω : ℝ) : 0 ≤ fejerKernel N ω := by
  unfold fejerKernel
  positivity

private theorem continuous_fejerKernel (N : ℕ) : Continuous (fejerKernel N) := by
  unfold fejerKernel
  fun_prop

/-- The Fejér kernel is the trigonometric polynomial `∑_{|j|<N} (1 - |j| / N) cos (j ω)`. -/
private theorem fejerKernel_eq_sum {N : ℕ} (hN : 0 < N) (ω : ℝ) :
    fejerKernel N ω = ∑ j ∈ Finset.Ioo (-N : ℤ) N, (1 - |(j : ℝ)| / N) * Real.cos (j * ω) := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hpow (t : ℕ) : Complex.exp (Complex.I * ω) ^ t =
      Real.cos (t * ω) + Real.sin (t * ω) * Complex.I := by
    rw [← Complex.exp_natCast_mul, Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]
    push_cast
    ring_nf
  have hsq : ‖∑ t ∈ Finset.Icc 1 N, Complex.exp (Complex.I * ω) ^ t‖ ^ 2 =
      ∑ s ∈ Finset.Icc 1 N, ∑ t ∈ Finset.Icc 1 N, Real.cos (((t : ℤ) - s : ℤ) * ω) := by
    simp_rw [hpow]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sum,
      Complex.sq_norm, Complex.normSq_add_mul_I, sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    push_cast
    rw [sub_mul, Real.cos_sub]
    ring
  rw [fejerKernel, hsq, sum_sum_sub_eq N fun j ↦ Real.cos (j * ω), Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  field_simp

/-- Away from the frequency zero, `F_N(ω) ≤ 1 / (N sin² (ω / 2))`. -/
private theorem fejerKernel_le (N : ℕ) {ω : ℝ} (hω : Real.sin (ω / 2) ≠ 0) :
    fejerKernel N ω ≤ 1 / (N * Real.sin (ω / 2) ^ 2) := by
  set z := Complex.exp (Complex.I * ω) with hz
  have hz1 : ‖z‖ = 1 := by rw [hz, mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hsub : ‖z - 1‖ = 2 * |Real.sin (ω / 2)| := by
    rw [hz, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
  have hgeom : (∑ t ∈ Finset.Icc 1 N, z ^ t) * (z - 1) = z * (z ^ N - 1) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp_rw [pow_add, pow_one, ← Finset.mul_sum]
    rw [Nat.add_sub_cancel, mul_assoc, geom_sum_mul]
  have hle : ‖∑ t ∈ Finset.Icc 1 N, z ^ t‖ * |Real.sin (ω / 2)| ≤ 1 := by
    have h1 : ‖∑ t ∈ Finset.Icc 1 N, z ^ t‖ * ‖z - 1‖ ≤ 2 := by
      rw [← norm_mul, hgeom, norm_mul, hz1, one_mul]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_pow, hz1, one_pow, norm_one]
      norm_num
    rw [hsub] at h1
    linarith
  have hsin : 0 < Real.sin (ω / 2) ^ 2 := by positivity
  have hsq : ‖∑ t ∈ Finset.Icc 1 N, z ^ t‖ ^ 2 ≤ 1 / Real.sin (ω / 2) ^ 2 := by
    rw [le_div_iff₀ hsin, ← sq_abs (Real.sin _), ← mul_pow]
    exact pow_le_one₀ (by positivity) hle
  calc fejerKernel N ω ≤ 1 / Real.sin (ω / 2) ^ 2 / N := by
        unfold fejerKernel
        gcongr
    _ = _ := by rw [div_div, mul_comm]

/-- `∫_{-π}^{π} cos (j ω) dω` is `2π` for `j = 0`, and `0` for the other integers `j`. -/
private theorem integral_cos_int_mul (j : ℤ) :
    ∫ ω in (-Real.pi)..Real.pi, Real.cos (j * ω) = if j = 0 then 2 * Real.pi else 0 := by
  split_ifs with hj
  · simp [hj, two_mul]
  · rw [intervalIntegral.integral_comp_mul_left (fun x ↦ Real.cos x) (Int.cast_ne_zero.2 hj),
      integral_cos, mul_neg, Real.sin_neg, Real.sin_int_mul_pi]
    simp

/-- The integral of the Fejér kernel over a period is `2π`. -/
private theorem integral_fejerKernel {N : ℕ} (hN : 0 < N) :
    ∫ ω in (-Real.pi)..Real.pi, fejerKernel N ω = 2 * Real.pi := by
  simp_rw [fejerKernel_eq_sum hN]
  rw [intervalIntegral.integral_finsetSum fun j _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _]
  simp_rw [intervalIntegral.integral_const_mul, integral_cos_int_mul]
  rw [Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [hj]) fun h ↦ absurd (by simp [hN]) h]
  simp

/-- The variance of the mean as an integral of the spectral density function against the Fejér
kernel: `N var(Ȳ) = ∫_{-π}^{π} F_N(ω) g(ω) dω`. -/
private theorem mul_variance_eq_integral {Y : ℕ → Ω → ℝ} (hY : IsSecondOrderStationary Y Pr)
    {g : ℝ → ℝ} (hg : IsSpectralDensity (fun j ↦ cov[Y 0, Y j; Pr]) g) {N : ℕ} (hN : 0 < N) :
    N * Var[Hastings1970.timeMean Y N; Pr] =
      ∫ ω in (-Real.pi)..Real.pi, fejerKernel N ω * g ω := by
  rw [timeMean_mul_variance_eq_sum hY hN]
  simp_rw [fejerKernel_eq_sum hN, Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum fun j _ ↦
    hg.intervalIntegrable.continuousOn_mul (Continuous.continuousOn (by fun_prop))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
  have hcos (ω : ℝ) : Real.cos (j * ω) = Real.cos (j.natAbs * ω) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    rcases abs_choice (j : ℝ) with h | h <;> simp [h]
  simp_rw [hcos]
  rw [← hg.cov_eq]

/-- **The spectral density at zero** (`2.1:spectral`), Hastings p. 99: `var(Ȳ) ≃ 2π g(0) / N` as `N
→ ∞`, that is, `N var(Ȳ) → 2π g(0)`, where `g` is the spectral density function, continuous at
frequency zero. -/
theorem tendsto_variance_timeMean {Y : ℕ → Ω → ℝ} (hY : IsSecondOrderStationary Y Pr) {g : ℝ → ℝ}
    (hg : IsSpectralDensity (fun j ↦ cov[Y 0, Y j; Pr]) g) (hg0 : ContinuousAt g 0) :
    Tendsto (fun N : ℕ ↦ N * Var[Hastings1970.timeMean Y N; Pr]) atTop (𝓝 (2 * Real.pi * g 0)) := by
  have hpi := Real.pi_pos
  have h2pi : 2 * Real.pi ≠ 0 := by positivity
  have hle : -Real.pi ≤ Real.pi := by linarith
  have hnhds : Set.Ioc (-Real.pi) Real.pi ∈ 𝓝 (0 : ℝ) :=
    Ioc_mem_nhds (by linarith) hpi
  -- The kernels `F_N / 2π` concentrate at the frequency zero.
  have hpeak : Tendsto (fun N : ℕ ↦ ∫ ω in Set.Ioc (-Real.pi) Real.pi,
      (fejerKernel N ω / (2 * Real.pi)) • g ω) atTop (𝓝 (g 0)) := by
    refine tendsto_setIntegral_peak_smul_of_integrableOn_of_tendsto measurableSet_Ioc
      measurableSet_Ioc subset_rfl (mem_nhdsWithin_of_mem_nhds hnhds) measure_Ioc_lt_top.ne
      (.of_forall fun N ω _ ↦ div_nonneg (fejerKernel_nonneg N ω) (by positivity)) ?_ ?_
      (.of_forall fun N ↦ ((continuous_fejerKernel N).div_const _).aestronglyMeasurable)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).1 hg.intervalIntegrable)
      (hg0.mono_left nhdsWithin_le_nhds)
    · intro u hu h0
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hu 0 h0
      have hlim : Tendsto (fun N : ℕ ↦ 1 / (δ / Real.pi) ^ 2 / N) atTop (𝓝 0) :=
        tendsto_natCast_atTop_atTop.const_div_atTop _
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [hlim.eventually_lt_const hε] with N hN ω hω
      have hδω : δ ≤ |ω| := by
        by_contra h
        exact hω.2 (hball (by simpa using h))
      have hωpi : |ω| ≤ Real.pi := abs_le.2 ⟨hω.1.1.le, hω.1.2⟩
      -- On `δ ≤ |ω| ≤ π`, `|sin (ω / 2)| ≥ δ / π`.
      have hsin : δ / Real.pi ≤ |Real.sin (ω / 2)| := by
        have h1 : |ω / 2| = |ω| / 2 := by rw [abs_div, abs_two]
        refine le_trans ?_ (Real.mul_abs_le_abs_sin (x := ω / 2) (by rw [h1]; linarith))
        rw [h1, div_mul_div_comm, mul_comm Real.pi, mul_div_mul_left _ _ two_ne_zero]
        gcongr
      have hsin0 : Real.sin (ω / 2) ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by positivity) hsin)
      rw [Pi.zero_apply, dist_zero_left, Real.norm_of_nonneg
        (div_nonneg (fejerKernel_nonneg N ω) (by positivity))]
      calc fejerKernel N ω / (2 * Real.pi) ≤ fejerKernel N ω :=
            div_le_self (fejerKernel_nonneg N ω) (by linarith [Real.two_le_pi])
        _ ≤ 1 / (N * Real.sin (ω / 2) ^ 2) := fejerKernel_le N hsin0
        _ = 1 / |Real.sin (ω / 2)| ^ 2 / N := by rw [sq_abs, div_div, mul_comm]
        _ ≤ 1 / (δ / Real.pi) ^ 2 / N := by gcongr
        _ < ε := hN
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with N hN
      rw [← intervalIntegral.integral_of_le hle, intervalIntegral.integral_div,
        integral_fejerKernel hN, div_self h2pi]
  refine (hpeak.const_mul (2 * Real.pi)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [mul_variance_eq_integral hY hg hN, intervalIntegral.integral_of_le hle,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  simp only [smul_eq_mul]
  field_simp

/-- The orthogonality of the cosines on `[-π, π]`. -/
private theorem integral_cos_mul_cos (k j : ℕ) :
    ∫ ω in (-Real.pi)..Real.pi, Real.cos (k * ω) * Real.cos ((j + 1) * ω) =
      if k = j + 1 then Real.pi else 0 := by
  have h (ω : ℝ) : Real.cos (k * ω) * Real.cos ((j + 1) * ω) =
      (Real.cos (((k - (j + 1 : ℕ) : ℤ) : ℝ) * ω) + Real.cos (((k + (j + 1 : ℕ) : ℤ) : ℝ) * ω)) /
        2 := by
    push_cast
    rw [sub_mul, add_mul (k : ℝ), Real.cos_sub, Real.cos_add]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), integral_cos_int_mul, integral_cos_int_mul,
    ite_eq_right (show ¬ ((k : ℤ) + (j + 1 : ℕ) = 0) by omega)]
  by_cases hk : k = j + 1
  · simp [hk]
  · rw [ite_eq_right hk, ite_eq_right (by omega)]
    simp

/-- When the autocovariances are absolutely summable, the process has a continuous spectral density
function, `g(ω) = (1 / 2π) (γ_0 + 2 ∑_{j ≥ 1} γ_j cos (j ω))`. -/
theorem exists_isSpectralDensity {γ : ℕ → ℝ} (hγ : Summable fun j ↦ |γ j|) :
    IsSpectralDensity γ
        (fun ω ↦ (γ 0 + 2 * ∑' j : ℕ, γ (j + 1) * Real.cos ((j + 1) * ω)) / (2 * Real.pi)) ∧
      Continuous
        (fun ω ↦ (γ 0 + 2 * ∑' j : ℕ, γ (j + 1) * Real.cos ((j + 1) * ω)) / (2 * Real.pi)) := by
  have h2pi : 2 * Real.pi ≠ 0 := by positivity
  have hγ1 : Summable fun j ↦ |γ (j + 1)| := (summable_nat_add_iff 1).2 hγ
  have hbound (j : ℕ) (ω : ℝ) : ‖γ (j + 1) * Real.cos ((j + 1) * ω)‖ ≤ |γ (j + 1)| := by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hcont : Continuous fun ω ↦
      (γ 0 + 2 * ∑' j : ℕ, γ (j + 1) * Real.cos ((j + 1) * ω)) / (2 * Real.pi) :=
    ((continuous_const.add (continuous_const.mul
      (continuous_tsum (fun j ↦ by fun_prop) hγ1 hbound))).div_const _)
  refine ⟨⟨hcont.intervalIntegrable _ _, fun ω ↦ by simp, fun k ↦ ?_⟩, hcont⟩
  have hbound' (j : ℕ) (ω : ℝ) :
      ‖Real.cos (k * ω) * (γ (j + 1) * Real.cos ((j + 1) * ω))‖ ≤ |γ (j + 1)| := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)).trans (hbound j ω)
  -- Integrate the series term by term.
  have hsum : HasSum (fun j : ℕ ↦ if k = j + 1 then γ k * Real.pi else 0)
      (∫ ω in (-Real.pi)..Real.pi,
        ∑' j : ℕ, Real.cos (k * ω) * (γ (j + 1) * Real.cos ((j + 1) * ω))) := by
    refine (intervalIntegral.hasSum_integral_of_dominated_convergence (fun j _ ↦ |γ (j + 1)|)
      (fun j ↦ (by fun_prop : Continuous fun ω : ℝ ↦
        Real.cos (k * ω) * (γ (j + 1) * Real.cos ((j + 1) * ω))).aestronglyMeasurable)
      (fun j ↦ .of_forall fun ω _ ↦ hbound' j ω) (.of_forall fun _ _ ↦ hγ1)
      intervalIntegrable_const (.of_forall fun ω _ ↦
        (hγ1.of_norm_bounded fun j ↦ hbound' j ω).hasSum)).congr_fun fun j ↦ ?_
    simp_rw [mul_left_comm (Real.cos (k * _)), intervalIntegral.integral_const_mul,
      integral_cos_mul_cos]
    split_ifs with h
    · rw [h]
    · simp
  have hsum' : HasSum (fun j : ℕ ↦ if k = j + 1 then γ k * Real.pi else 0)
      (if k = 0 then 0 else γ k * Real.pi) := by
    rcases k with _ | k
    · simp
    · simpa [eq_comm] using hasSum_ite_eq k (γ (k + 1) * Real.pi)
  have hint : IntervalIntegrable (fun ω ↦ 2 * ∑' j : ℕ, Real.cos (k * ω) *
      (γ (j + 1) * Real.cos ((j + 1) * ω))) volume (-Real.pi) Real.pi := by
    simp_rw [tsum_mul_left]
    exact Continuous.intervalIntegrable (continuous_const.mul ((by fun_prop : Continuous fun ω ↦
      Real.cos (k * ω)).mul (continuous_tsum (fun j ↦ by fun_prop) hγ1 hbound))) _ _
  have hcos0 : ∫ ω in (-Real.pi)..Real.pi, Real.cos (k * ω) = if k = 0 then 2 * Real.pi else 0 := by
    simpa using integral_cos_int_mul k
  have hfun (ω : ℝ) : Real.cos (k * ω) *
      ((γ 0 + 2 * ∑' j : ℕ, γ (j + 1) * Real.cos ((j + 1) * ω)) / (2 * Real.pi)) =
      (Real.cos (k * ω) * γ 0 + 2 * ∑' j : ℕ, Real.cos (k * ω) *
        (γ (j + 1) * Real.cos ((j + 1) * ω))) / (2 * Real.pi) := by
    rw [tsum_mul_left]
    ring
  simp_rw [hfun]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _) hint, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const_mul, hcos0,
    hsum.unique hsum', eq_div_iff h2pi]
  split_ifs with hk
  · rw [hk]
    ring
  · ring

end External.Bartlett1966
