module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance

/-! # Second-order stationary processes and their spectral density

A real process in discrete time is second-order stationary (stationary in the wide sense) when it is
square integrable and its means and covariances do not depend on the origin of time.

## Main definitions

* `ProbabilityTheory.IsJointlyStationary Y Z Pr`: the processes `Y` and `Z` are jointly second-order
  stationary.
* `ProbabilityTheory.IsSecondOrderStationary Y Pr`: the process `Y` is second-order stationary.
* `ProbabilityTheory.IsSpectralDensity γ g`: `g` is a spectral density function of the autocovariances
  `γ`: `γ j = ∫_{-π}^{π} cos (j ω) g(ω) dω`.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The processes `Y` and `Z` are jointly second-order stationary: square integrable, with constant
means, and with all covariances, of each process and between the two, unchanged by a shift of time. -/
structure IsJointlyStationary (Y Z : ℕ → Ω → ℝ) (Pr : Measure Ω) : Prop where
  memLp_left : ∀ t, MemLp (Y t) 2 Pr
  memLp_right : ∀ t, MemLp (Z t) 2 Pr
  mean_left : ∀ t, ∫ ω, Y t ω ∂Pr = ∫ ω, Y 0 ω ∂Pr
  mean_right : ∀ t, ∫ ω, Z t ω ∂Pr = ∫ ω, Z 0 ω ∂Pr
  cov_left : ∀ s t, cov[Y s, Y (s + t); Pr] = cov[Y 0, Y t; Pr]
  cov_right : ∀ s t, cov[Z s, Z (s + t); Pr] = cov[Z 0, Z t; Pr]
  cov_left_right : ∀ s t, cov[Y s, Z (s + t); Pr] = cov[Y 0, Z t; Pr]
  cov_right_left : ∀ s t, cov[Z s, Y (s + t); Pr] = cov[Z 0, Y t; Pr]

/-- The process `Y` is second-order stationary: square integrable, with constant mean and with
covariances that depend only on the lag. -/
structure IsSecondOrderStationary (Y : ℕ → Ω → ℝ) (Pr : Measure Ω) : Prop where
  memLp : ∀ t, MemLp (Y t) 2 Pr
  mean : ∀ t, ∫ ω, Y t ω ∂Pr = ∫ ω, Y 0 ω ∂Pr
  cov : ∀ s t, cov[Y s, Y (s + t); Pr] = cov[Y 0, Y t; Pr]

/-- `g` is a spectral density function of the autocovariances `γ` (`γ j` at the lags `j` and `-j`): an
even integrable function on `[-π, π]` with `γ j = ∫_{-π}^{π} cos (j ω) g(ω) dω`. -/
structure IsSpectralDensity (γ : ℕ → ℝ) (g : ℝ → ℝ) : Prop where
  intervalIntegrable : IntervalIntegrable g volume (-Real.pi) Real.pi
  even : ∀ ω, g (-ω) = g ω
  cov_eq : ∀ j : ℕ, γ j = ∫ ω in (-Real.pi)..Real.pi, Real.cos (j * ω) * g ω

end ProbabilityTheory
