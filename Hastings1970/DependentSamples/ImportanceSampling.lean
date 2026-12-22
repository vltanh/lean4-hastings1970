module

public import Hastings1970.DependentSamples.TransitionMatrix
public import Hastings1970.DependentSamples.VarianceEstimates

/-! # Section 2.5: importance sampling

The chain may be set up with a distribution `π'` in place of `π`; then `E_π(f)` is estimated by a
ratio of means. -/

@[expose] public section

namespace Hastings1970

open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal

universe u

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **The ratio of expectations** (`2.5:proportional`), p. 103:
`E_π(f) = E_{π'}{f(i) π_i / π'_i} / E_{π'}(π_i / π'_i)`. -/
theorem weightedMean_ratio {π π' : S → ℝ} (hπ : ∀ i, 0 < π i) (hπ' : ∀ i, 0 < π' i)
    (f : S → ℝ) :
    weightedMean π f = weightedMean π' (fun i ↦ f i * π i / π' i) /
      weightedMean π' fun i ↦ π i / π' i := by
  sorry

variable [MeasurableSpace S] [DiscreteMeasurableSpace S] {P : Matrix S S ℝ} {π π' : S → ℝ}

/-- **Equation (7)** (`eq:7`), p. 103: when the irreducible chain is set up with the distribution
proportional to `π'` in place of `π`, the ratio (7) tends to `E_π(f)` in mean square. -/
theorem equation7 (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible)
    (hπ : ∀ i, 0 < π i) (hπ' : ∀ i, 0 < π' i) (hs : Matrix.vecMul π' P = π') (f : S → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr] {μ : S → ℝ}
    {X : ℕ → Ω → S} (hX : IsMarkovChain Pr μ P X) :
    Tendsto (fun N : ℕ ↦ ∫ ω, (ratioEstimate π π' f X N ω - weightedMean π f) ^ 2 ∂Pr) atTop
      (𝓝 0) := by
  sorry

/-- **Weights that do not add up to one** (`2.5:unnormalized`), p. 103: when `π = πP` but
`π_0 + ⋯ + π_S ≠ 1`, the mean of `f(X(t))` estimates `E(f) = ∑ f(i) π_i / ∑ π_i`: it tends to it in
mean square. -/
theorem unnormalized_estimate (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible)
    (hπ : ∀ i, 0 < π i) (hs : Matrix.vecMul π P = π) (f : S → ℝ) {Ω : Type*} [MeasurableSpace Ω]
    {Pr : Measure Ω} [IsProbabilityMeasure Pr] {μ : S → ℝ} {X : ℕ → Ω → S}
    (hX : IsMarkovChain Pr μ P X) :
    Tendsto (fun N : ℕ ↦ ∫ ω, (timeMean (fun t ω ↦ f (X t ω)) N ω - weightedMean π f) ^ 2 ∂Pr) atTop
      (𝓝 0) := by
  sorry

/-- **The denominator** (`2.5:denominator`), p. 103: if `∑ π_i = 1` and `∑ π'_i = 1`, the
denominator of (7) tends to `1` and may be replaced by `1`: the numerator alone tends to `E_π(f)` in
mean square. -/
theorem denominator_one (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible)
    (hπ : ∀ i, 0 < π i) (hπ1 : ∑ i, π i = 1) (hπ' : ∀ i, 0 < π' i) (hπ'1 : ∑ i, π' i = 1)
    (hs : Matrix.vecMul π' P = π') (f : S → ℝ) {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsProbabilityMeasure Pr] {μ : S → ℝ} {X : ℕ → Ω → S} (hX : IsMarkovChain Pr μ P X) :
    ∑ i, π i / π' i * π' i = 1 ∧
    Tendsto (fun N : ℕ ↦ ∫ ω, (timeMean (fun t ω ↦ π (X t ω) / π' (X t ω)) N ω - 1) ^ 2 ∂Pr) atTop
      (𝓝 0) ∧
    Tendsto (fun N : ℕ ↦ ∫ ω, (timeMean (fun t ω ↦ f (X t ω) * π (X t ω) / π' (X t ω)) N ω -
      ∑ i, f i * π i) ^ 2 ∂Pr) atTop (𝓝 0) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

end Hastings1970
