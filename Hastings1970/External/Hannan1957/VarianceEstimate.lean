module

public import Hastings1970.Basic.Probability.SecondOrderStationary
public import Hastings1970.Defs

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

/-- **The bias of the estimate (1)** (`2.1:bias`), Hastings p. 99: the correlations `ρ_j`, `j ≥ j₀`,
that the estimate leaves out are its bias: `E(estimate) = var(Ȳ) - N / ((N - j₀) (N - j₀ + 1)) *
∑_{j₀ ≤ |j| < N} (1 - |j| / N) γ_j`, `γ_j` the covariance at the lag `j`. It is small when these
correlations are negligible. -/
theorem integral_varianceEstimate_eq {Y : ℕ → Ω → ℝ} (hY : IsSecondOrderStationary Y Pr) {N j₀ : ℕ}
    (h0 : 0 < j₀) (hj₀ : j₀ < N) :
    ∫ ω, varianceEstimate Y N j₀ ω ∂Pr = Var[Hastings1970.timeMean Y N; Pr] -
      N / (((N : ℝ) - j₀) * ((N : ℝ) - j₀ + 1)) *
        ∑ j ∈ (Finset.Ioo (-N : ℤ) N).filter fun j ↦ j₀ ≤ j.natAbs,
          (1 - |(j : ℝ)| / N) * cov[Y 0, Y j.natAbs; Pr] := by
  sorry

/-- **Equation (1)** (`eq:1`), Hastings p. 99: if the correlations `ρ_j` vanish for `j ≥ j₀`, the
estimate is unbiased: its mean is `var(Ȳ)`. -/
theorem integral_varianceEstimate {Y : ℕ → Ω → ℝ} (hY : IsSecondOrderStationary Y Pr) {N j₀ : ℕ}
    (hj₀ : j₀ < N) (hρ : ∀ j, j₀ ≤ j → cov[Y 0, Y j; Pr] = 0) :
    ∫ ω, varianceEstimate Y N j₀ ω ∂Pr = Var[Hastings1970.timeMean Y N; Pr] := by
  sorry

end External.Hannan1957
