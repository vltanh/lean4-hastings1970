module

public import Hastings1970.Basic.Probability.SecondOrderStationary
public import Hastings1970.Defs
public import Hastings1970.External.Bartlett1966.MeanVariance

/-! # Hannan 1957: an estimate of the variance of the mean of a stationary process

E. J. Hannan, *The variance of the mean of a stationary process*, J. R. Statist. Soc. B 19 (1957),
282-285, modifies an estimate of G. H. Jowett, *The comparison of means of sets of observations from
sections of independent stochastic series*, J. R. Statist. Soc. B 17 (1955), 208-227. Hastings
(1970) gives it as equation (1). -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace External.Hannan1957

variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]

/-- `c_j = ∑_{t=1}^{N-j} Y(t) Y(t+j) / (N - j)`. -/
noncomputable def lagProduct (Y : ℕ → Ω → ℝ) (N j : ℕ) (ω : Ω) : ℝ :=
  (∑ t ∈ Finset.Icc 1 (N - j), Y t ω * Y (t + j) ω) / ((N : ℝ) - j)

/-- The estimate (1) of `var(Ȳ)`,
`N / ((N - j₀) (N - j₀ + 1)) * ∑_{j=-j₀+1}^{j₀-1} (1 - |j| / N) (c_j - Ȳ²)`, with `c_{-j} = c_j`. -/
noncomputable def varianceEstimate (Y : ℕ → Ω → ℝ) (N j₀ : ℕ) (ω : Ω) : ℝ :=
  N / (((N : ℝ) - j₀) * ((N : ℝ) - j₀ + 1)) *
    ∑ j ∈ Finset.Ioo (-j₀ : ℤ) j₀, (1 - |(j : ℝ)| / N) *
      (lagProduct Y N j.natAbs ω - Hastings1970.timeMean Y N ω ^ 2)

omit [IsProbabilityMeasure Pr] in
/-- The products `Y(t) Y(t + j)` are integrable. -/
private theorem integrable_mul_lag {Y : ℕ → Ω → ℝ} (hY : IsSecondOrderStationary Y Pr) (t j : ℕ) :
    Integrable (fun ω ↦ Y t ω * Y (t + j) ω) Pr :=
  (hY.memLp t).integrable_mul (hY.memLp (t + j))

/-- `E(c_j) = γ_j + m²`, where `m` is the mean of the process. -/
private theorem integral_lagProduct {Y : ℕ → Ω → ℝ} (hY : IsSecondOrderStationary Y Pr) {N j : ℕ}
    (hj : j < N) :
    ∫ ω, lagProduct Y N j ω ∂Pr = cov[Y 0, Y j; Pr] + (∫ ω, Y 0 ω ∂Pr) ^ 2 := by
  have hNj : (N : ℝ) - j ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hj.ne')
  have h (t : ℕ) : ∫ ω, Y t ω * Y (t + j) ω ∂Pr = cov[Y 0, Y j; Pr] + (∫ ω, Y 0 ω ∂Pr) ^ 2 := by
    have h1 := covariance_eq_sub (hY.memLp t) (hY.memLp (t + j))
    rw [hY.cov, hY.mean t, hY.mean (t + j)] at h1
    simp only [Pi.mul_apply] at h1
    rw [h1]
    ring
  unfold lagProduct
  rw [integral_div, integral_finsetSum _ fun t _ ↦ integrable_mul_lag hY t j,
    Finset.sum_congr rfl fun t _ ↦ h t, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul, Nat.cast_sub hj.le, mul_div_cancel_left₀ _ hNj]

/-- `∑_{|j|<j₀} (1 - |j| / N) = N - (N - j₀) (N - j₀ + 1) / N`. -/
private theorem sum_one_sub_div {N j₀ : ℕ} (hN : 0 < N) (h0 : 0 < j₀) :
    ∑ j ∈ Finset.Ioo (-j₀ : ℤ) j₀, (1 - |(j : ℝ)| / N) =
      N - ((N : ℝ) - j₀) * ((N : ℝ) - j₀ + 1) / N := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  induction j₀, h0 using Nat.le_induction with
  | base =>
    have : Finset.Ioo (-(1 : ℕ) : ℤ) (1 : ℕ) = {0} := rfl
    rw [this]
    simp [hN0]
  | succ k hk ih =>
    have h : Finset.Ioo (-(k + 1 : ℕ) : ℤ) (k + 1 : ℕ) =
        insert (k : ℤ) (insert (-k : ℤ) (Finset.Ioo (-k : ℤ) k)) := by
      ext j
      simp only [Finset.mem_Ioo, Finset.mem_insert]
      omega
    rw [h, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih]
    push_cast
    rw [abs_neg, Nat.abs_cast]
    field_simp
    ring

/-- **The bias of the estimate (1)** (`2.1:bias`): the correlations `ρ_j`, `j ≥ j₀`, that the
estimate leaves out are its bias: `E(estimate) = var(Ȳ) - N / ((N - j₀) (N - j₀ + 1)) * ∑_{j₀ ≤ |j|
< N} (1 - |j| / N) γ_j`, `γ_j` the covariance at the lag `j`. Hastings (p. 99) says that the
estimate may be used when these correlations are negligible; the formula makes this precise. -/
theorem integral_varianceEstimate_eq {Y : ℕ → Ω → ℝ} (hY : IsSecondOrderStationary Y Pr) {N j₀ : ℕ}
    (h0 : 0 < j₀) (hj₀ : j₀ < N) :
    ∫ ω, varianceEstimate Y N j₀ ω ∂Pr = Var[Hastings1970.timeMean Y N; Pr] -
      N / (((N : ℝ) - j₀) * ((N : ℝ) - j₀ + 1)) *
        ∑ j ∈ (Finset.Ioo (-N : ℤ) N).filter fun j ↦ j₀ ≤ j.natAbs,
          (1 - |(j : ℝ)| / N) * cov[Y 0, Y j.natAbs; Pr] := by
  have hN : 0 < N := h0.trans hj₀
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hD1 : (N : ℝ) - j₀ ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hj₀.ne')
  have hD2 : (N : ℝ) - j₀ + 1 ≠ 0 := by
    have : (j₀ : ℝ) < N := by exact_mod_cast hj₀
    linarith
  set v := Var[Hastings1970.timeMean Y N; Pr] with hv
  set m := ∫ ω, Y 0 ω ∂Pr
  have hmean := External.Bartlett1966.timeMean_memLp hY.memLp N
  have hlag (j : ℕ) : Integrable (lagProduct Y N j) Pr :=
    (integrable_finsetSum _ fun t _ ↦ integrable_mul_lag hY t j).div_const _
  -- `E(Ȳ²) = var(Ȳ) + m²`.
  have hsq : ∫ ω, Hastings1970.timeMean Y N ω ^ 2 ∂Pr = v + m ^ 2 := by
    have h1 : ∫ ω, Hastings1970.timeMean Y N ω ∂Pr = m := by
      unfold Hastings1970.timeMean
      rw [integral_div, integral_finsetSum _ fun t _ ↦ (hY.memLp t).integrable one_le_two,
        Finset.sum_congr rfl fun t _ ↦ hY.mean t, Finset.sum_const, Nat.card_Icc,
        Nat.add_sub_cancel, nsmul_eq_mul, mul_div_cancel_left₀ _ hN0]
    have h2 := variance_eq_sub hmean
    simp only [Pi.pow_apply, h1] at h2
    rw [hv, h2]
    ring
  -- The mean of the estimate in terms of the covariances.
  have hint : ∫ ω, varianceEstimate Y N j₀ ω ∂Pr = N / (((N : ℝ) - j₀) * ((N : ℝ) - j₀ + 1)) *
      ∑ j ∈ Finset.Ioo (-j₀ : ℤ) j₀, (1 - |(j : ℝ)| / N) * (cov[Y 0, Y j.natAbs; Pr] - v) := by
    unfold varianceEstimate
    rw [integral_const_mul, integral_finsetSum _ fun j _ ↦
      ((hlag j.natAbs).sub hmean.integrable_sq).const_mul _]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j.natAbs < N := by
      rw [Finset.mem_Ioo] at hj
      omega
    rw [integral_const_mul, integral_sub (hlag j.natAbs) hmean.integrable_sq,
      integral_lagProduct hY hj', hsq]
    ring
  -- The lags below `N` are those below `j₀` and the others.
  have hsplit : N * v =
      ∑ j ∈ Finset.Ioo (-j₀ : ℤ) j₀, (1 - |(j : ℝ)| / N) * cov[Y 0, Y j.natAbs; Pr] +
        ∑ j ∈ (Finset.Ioo (-N : ℤ) N).filter fun j ↦ j₀ ≤ j.natAbs,
          (1 - |(j : ℝ)| / N) * cov[Y 0, Y j.natAbs; Pr] := by
    rw [hv, External.Bartlett1966.timeMean_mul_variance_eq_sum hY hN,
      ← Finset.sum_filter_not_add_sum_filter _ fun j : ℤ ↦ j₀ ≤ j.natAbs]
    congr 2
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ioo]
    omega
  rw [hint]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_one_sub_div hN h0, eq_sub_of_add_eq hsplit.symm]
  field_simp
  ring

/-- **Equation (1)** (`eq:1`), Hastings p. 99: if the correlations `ρ_j` vanish for `j ≥ j₀`, the
estimate is unbiased: its mean is `var(Ȳ)`. Hastings says that the estimate may be used "if the
`ρ_j` are negligible for `j ≥ j₀`"; this makes the statement precise. -/
theorem integral_varianceEstimate {Y : ℕ → Ω → ℝ} (hY : IsSecondOrderStationary Y Pr) {N j₀ : ℕ}
    (hj₀ : j₀ < N) (hρ : ∀ j, j₀ ≤ j → cov[Y 0, Y j; Pr] = 0) :
    ∫ ω, varianceEstimate Y N j₀ ω ∂Pr = Var[Hastings1970.timeMean Y N; Pr] := by
  rcases Nat.eq_zero_or_pos j₀ with rfl | h0
  · have h := External.Bartlett1966.timeMean_mul_variance_eq_sum hY hj₀
    rw [Finset.sum_eq_zero fun j _ ↦ by rw [hρ _ (Nat.zero_le _), mul_zero], mul_eq_zero,
      Nat.cast_eq_zero] at h
    rw [h.resolve_left hj₀.ne']
    simp [varianceEstimate]
  · rw [integral_varianceEstimate_eq hY h0 hj₀, Finset.sum_eq_zero fun j hj ↦ by
      rw [hρ _ (Finset.mem_filter.1 hj).2, mul_zero], mul_zero, sub_zero]

end External.Hannan1957
