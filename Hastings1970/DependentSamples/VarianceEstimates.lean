module

public import Hastings1970.DependentSamples.Formulation
public import Hastings1970.External.Bartlett1966.MeanVariance
public import Hastings1970.External.Hannan1957.VarianceEstimate

/-! # Section 2.1: estimates of the variance of the mean

The variance of the mean `Ȳ` of `N` observations of a stationary process, or of `f(X(t))` for a
chain `X(t)`, may be estimated by (1), or by (2) from the means of `L` blocks of `K` observations;
the covariance of two such means by (3). -/

@[expose] public section

namespace Hastings1970

open Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped NNReal

universe u

/-- The chi-squared distribution on `n` degrees of freedom: the distribution of the sum of the
squares of `n` independent standard normal variables. -/
noncomputable def chiSquared (n : ℕ) : Measure ℝ :=
  (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map fun z ↦ ∑ i, z i ^ 2

instance (n : ℕ) : IsProbabilityMeasure (chiSquared n) := by
  sorry

section Chain

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
  {P : Matrix S S ℝ} {π : S → ℝ}

/-- **The spectral density of `Y(t) = f(X(t))`** (`2.1:chain-spectral`), p. 99: for an irreducible
aperiodic chain started from `π`, the process `Y` is second-order stationary with absolutely
summable autocovariances. It has a continuous spectral density function `g`, and `var(Ȳ) ≃ 2π g(0) /
N`. For a periodic chain the autocovariances need not tend to zero, and there need be no spectral
density function. -/
theorem chain_spectral (hP : P ∈ Matrix.rowStochastic ℝ S) (hprim : P.IsPrimitive)
    (hπ : MarkovChain.IsStationary P π) (f : S → ℝ) {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsProbabilityMeasure Pr] {X : ℕ → Ω → S} (hX : IsMarkovChain Pr π P X) :
    let Y : ℕ → Ω → ℝ := fun t ω ↦ f (X t ω)
    IsSecondOrderStationary Y Pr ∧ (Summable fun j ↦ |cov[Y 0, Y j; Pr]|) ∧
      ∃ g : ℝ → ℝ, IsSpectralDensity (fun j ↦ cov[Y 0, Y j; Pr]) g ∧ Continuous g ∧
        Tendsto (fun N : ℕ ↦ N * Var[timeMean Y N; Pr]) atTop (𝓝 (2 * Real.pi * g 0)) := by
  sorry

/-- **Equations (2) and (3) for the chain** (`2.1:chain-blocks`), p. 99: for functions `f` and `h`
of the states of an irreducible chain with any initial distribution, `s_ȲZ̄` estimates `cov(Ȳ, Z̄)`:
with `L` blocks of `K → ∞` observations, `N E(s_ȲZ̄)` and `N cov(Ȳ, Z̄)`, `N = LK`, have the same
limit. -/
theorem chain_blockCovariance (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible)
    (hπ : MarkovChain.IsStationary P π) (f h : S → ℝ) :
    ∃ c : ℝ, ∀ (Ω : Type u) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
      (μ : S → ℝ) (X : ℕ → Ω → S), IsMarkovChain Pr μ P X → ∀ L : ℕ, 2 ≤ L →
        Tendsto (fun K : ℕ ↦ (L * K : ℝ) *
          cov[timeMean (fun t ω ↦ f (X t ω)) (L * K), timeMean (fun t ω ↦ h (X t ω)) (L * K); Pr])
          atTop (𝓝 c) ∧
        Tendsto (fun K : ℕ ↦ (L * K : ℝ) *
          ∫ ω, blockCovariance (fun t ω ↦ f (X t ω)) (fun t ω ↦ h (X t ω)) K L ω ∂Pr)
          atTop (𝓝 c) := by
  sorry

/-- **Stability of the estimate (2)** (`2.1:chisquared`), p. 99: `s²_Ȳ` has approximately the
stability of a chi-squared distribution on `L - 1` degrees of freedom. If the asymptotic variance
`v` of the mean is positive, then with `L` blocks of `K → ∞` observations, `(L - 1) s²_Ȳ / (v / N)`,
`N = LK`, converges in distribution to the chi-squared distribution on `L - 1` degrees of freedom.
-/
theorem blockVariance_chiSquared (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible)
    (hπ : MarkovChain.IsStationary P π) (f : S → ℝ) {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsProbabilityMeasure Pr] {μ : S → ℝ} {X : ℕ → Ω → S} (hX : IsMarkovChain Pr μ P X) {v : ℝ}
    (hv : 0 < v) (hvar : Tendsto (fun N : ℕ ↦ N * Var[timeMean (fun t ω ↦ f (X t ω)) N; Pr]) atTop
      (𝓝 v)) {L : ℕ} (hL : 2 ≤ L) :
    TendstoInDistribution
      (fun (K : ℕ) ω ↦ (L - 1) *
        blockCovariance (fun t ω ↦ f (X t ω)) (fun t ω ↦ f (X t ω)) K L ω / (v / (L * K)))
      atTop id (fun _ ↦ Pr) (chiSquared (L - 1)) := by
  sorry

end Chain

section Stationary

variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]

/-- **Equation (3)** (`eq:3`), p. 99: the covariance of the means of two jointly stationary
processes `Y(t)` and `Z(t)` may be estimated by `s_ȲZ̄`. When `N cov(Ȳ, Z̄)` has a limit `c`, as for
processes with summable covariances, `N E(s_ȲZ̄) → c` too, with `N = LK` and `K → ∞`. -/
theorem equation3 {Y Z : ℕ → Ω → ℝ} (h : IsJointlyStationary Y Z Pr) {c : ℝ}
    (hc : Tendsto (fun N : ℕ ↦ N * cov[timeMean Y N, timeMean Z N; Pr]) atTop (𝓝 c)) {L : ℕ}
    (hL : 2 ≤ L) :
    Tendsto (fun K : ℕ ↦ (L * K : ℝ) * ∫ ω, blockCovariance Y Z K L ω ∂Pr) atTop (𝓝 c) := by
  sorry

/-- **Equation (2)** (`eq:2`), p. 99: `s²_Ȳ` estimates `var(Ȳ)` for a stationary process. When `N
var(Ȳ)` has a limit `v`, as when there is a spectral density continuous at zero, `N E(s²_Ȳ) → v`
too, with `N = LK` and `K → ∞`. -/
theorem equation2 {Y : ℕ → Ω → ℝ} (h : IsSecondOrderStationary Y Pr) {v : ℝ}
    (hv : Tendsto (fun N : ℕ ↦ N * Var[timeMean Y N; Pr]) atTop (𝓝 v)) {L : ℕ} (hL : 2 ≤ L) :
    Tendsto (fun K : ℕ ↦ (L * K : ℝ) * ∫ ω, blockCovariance Y Y K L ω ∂Pr) atTop (𝓝 v) := by
  sorry

end Stationary

end Hastings1970
