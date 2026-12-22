module

public import Hastings1970.Basic.Probability.SecondOrderStationary
public import Hastings1970.Defs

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

/-- **The variance of the mean** (`2.1:variance`), Hastings p. 98: for a stationary process with
variance `σ²` and correlations `ρ_j`, `var(Ȳ) = (σ² / N) ∑_{j=-N+1}^{N-1} (1 - |j| / N) ρ_j`. -/
theorem variance_timeMean {Y : ℕ → Ω → ℝ} (hY : IsSecondOrderStationary Y Pr) {N : ℕ} (hN : 0 < N) :
    Var[Hastings1970.timeMean Y N; Pr] =
      Var[Y 0; Pr] / N *
        ∑ j ∈ Finset.Ioo (-N : ℤ) N, (1 - |(j : ℝ)| / N) * lagCorrelation Y Pr j := by
  sorry

/-- **The spectral density at zero** (`2.1:spectral`), Hastings p. 99: `var(Ȳ) ≃ 2π g(0) / N` as `N
→ ∞`, that is, `N var(Ȳ) → 2π g(0)`, where `g` is the spectral density function, continuous at
frequency zero. -/
theorem tendsto_variance_timeMean {Y : ℕ → Ω → ℝ} (hY : IsSecondOrderStationary Y Pr) {g : ℝ → ℝ}
    (hg : IsSpectralDensity (fun j ↦ cov[Y 0, Y j; Pr]) g) (hg0 : ContinuousAt g 0) :
    Tendsto (fun N : ℕ ↦ N * Var[Hastings1970.timeMean Y N; Pr]) atTop (𝓝 (2 * Real.pi * g 0)) := by
  sorry

/-- When the autocovariances are absolutely summable, the process has a continuous spectral density
function, `g(ω) = (1 / 2π) (γ_0 + 2 ∑_{j ≥ 1} γ_j cos (j ω))`. -/
theorem exists_isSpectralDensity {γ : ℕ → ℝ} (hγ : Summable fun j ↦ |γ j|) :
    IsSpectralDensity γ
        (fun ω ↦ (γ 0 + 2 * ∑' j : ℕ, γ (j + 1) * Real.cos ((j + 1) * ω)) / (2 * Real.pi)) ∧
      Continuous
        (fun ω ↦ (γ 0 + 2 * ∑' j : ℕ, γ (j + 1) * Real.cos ((j + 1) * ω)) / (2 * Real.pi)) := by
  sorry

end External.Bartlett1966
