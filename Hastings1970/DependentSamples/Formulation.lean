module

public import Hastings1970.External.Bartlett1966.MeanVariance
public import Hastings1970.External.Chung1960.Limits
public import Hastings1970.External.Hannan1957.VarianceEstimate

/-! # Section 2.1: basic formulation of the method

To estimate `I = E_π(f) = ∑_i f(i) π_i`, choose an irreducible transition matrix `P` with stationary
distribution `π`, simulate the chain for the times `t = 1, …, N` and use
`Î = ∑_{t=1}^N f(X(t)) / N`. The section gives the behaviour of `Î` and estimates of its variance. -/

@[expose] public section

namespace Hastings1970

open Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped NNReal

universe u

/-- The mean `Ȳ_i` of the block `i` of `K` consecutive observations; the blocks are numbered from
`0`, so that the block `i` has the observations `Y(iK + 1), …, Y(iK + K)`. -/
noncomputable def blockMean {Ω : Type*} (Y : ℕ → Ω → ℝ) (K i : ℕ) (ω : Ω) : ℝ :=
  (∑ t ∈ Icc 1 K, Y (i * K + t) ω) / K

/-- The estimate (3), `s_ȲZ̄ = ∑_{i=1}^L (Ȳ_i - Ȳ) (Z̄_i - Z̄) / (L (L - 1))`, from `L` blocks of `K`
consecutive observations. For `Z = Y` it is the estimate (2), `s²_Ȳ`. -/
noncomputable def blockCovariance {Ω : Type*} (Y Z : ℕ → Ω → ℝ) (K L : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ range L, (blockMean Y K i ω - timeMean Y (L * K) ω) *
    (blockMean Z K i ω - timeMean Z (L * K) ω)) / (L * (L - 1))

/-- The chi-squared distribution on `n` degrees of freedom: the distribution of the sum of the squares
of `n` independent standard normal variables. -/
noncomputable def chiSquared (n : ℕ) : Measure ℝ :=
  (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map fun z ↦ ∑ i, z i ^ 2

instance (n : ℕ) : IsProbabilityMeasure (chiSquared n) := by
  sorry

section Chain

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
  {P : Matrix S S ℝ} {π : S → ℝ}

/-- **The stationary distribution** (`2.1:unique`), p. 98: a distribution `π` with `π = πP` is the
unique stationary distribution of the irreducible transition matrix `P`. -/
theorem unique_stationary (hirr : P.IsIrreducible) (hπ : MarkovChain.IsStationary P π)
    {π' : S → ℝ} (hπ' : MarkovChain.IsStationary P π') : π' = π := by
  sorry

/-- **The estimate** (`2.1:estimate`), p. 98: `Î` is asymptotically normally distributed and `Î → I` in
mean square as `N → ∞`, for a finite irreducible chain with any initial distribution. -/
theorem estimate (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible)
    (hπ : MarkovChain.IsStationary P π) (f : S → ℝ) {Ω : Type u} [MeasurableSpace Ω]
    {Pr : Measure Ω} [IsProbabilityMeasure Pr] {μ : S → ℝ} {X : ℕ → Ω → S}
    (hX : IsMarkovChain Pr μ P X) :
    (∃ v : ℝ≥0, TendstoInDistribution
      (fun (N : ℕ) ω ↦ √N * (timeMean (fun t ω ↦ f (X t ω)) N ω - ∑ i, f i * π i))
      atTop id (fun _ ↦ Pr) (gaussianReal 0 v)) ∧
    Tendsto (fun N : ℕ ↦ ∫ ω, (timeMean (fun t ω ↦ f (X t ω)) N ω - ∑ i, f i * π i) ^ 2 ∂Pr)
      atTop (𝓝 0) := by
  sorry

/-- **Stationary start** (`2.1:stationary`), p. 98: when the distribution of `X(0)` is `π` itself, the
process is stationary: `X(t), …, X(t + k)` have the same joint distribution for all `t`. -/
theorem stationary_start (hP : P ∈ Matrix.rowStochastic ℝ S) (hπ : MarkovChain.IsStationary P π)
    {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr] {X : ℕ → Ω → S}
    (hX : IsMarkovChain Pr π P X) (k t : ℕ) (x : Fin (k + 1) → S) :
    Pr {ω | ∀ u : Fin (k + 1), X (t + u) ω = x u} = Pr {ω | ∀ u : Fin (k + 1), X u ω = x u} := by
  sorry

/-- **Asymptotic stationarity** (`2.1:asymptotically-stationary`), p. 98: when `P` is irreducible and
aperiodic (`Matrix.IsPrimitive`), `X(t), …, X(t + k)` have in the limit `t → ∞` the joint distribution
that they have for the stationary process, whatever the initial distribution; hence so do the values
`Y(t) = f(X(t))`. The paper states this for every irreducible chain; see
`not_asymptotically_stationary`. -/
theorem asymptotically_stationary (hP : P ∈ Matrix.rowStochastic ℝ S) (hprim : P.IsPrimitive)
    (hπ : MarkovChain.IsStationary P π) {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsProbabilityMeasure Pr] {μ : S → ℝ} {X : ℕ → Ω → S} (hX : IsMarkovChain Pr μ P X) (k : ℕ) :
    (∀ x : Fin (k + 1) → S, Tendsto (fun t ↦ Pr.real {ω | ∀ u : Fin (k + 1), X (t + u) ω = x u})
      atTop (𝓝 (π (x 0) * ∏ u : Fin k, P (x u.castSucc) (x u.succ)))) ∧
    ∀ (f : S → ℝ) (y : Fin (k + 1) → ℝ),
      Tendsto (fun t ↦ Pr.real {ω | ∀ u : Fin (k + 1), f (X (t + u) ω) = y u}) atTop
        (𝓝 (∑ x : Fin (k + 1) → S with ∀ u, f (x u) = y u,
          π (x 0) * ∏ u : Fin k, P (x u.castSucc) (x u.succ))) := by
  sorry

/-- **Asymptotic stationarity in the mean** (`2.1:asymptotically-stationary-mean`): for every
irreducible `P`, the averages over `t = 1, …, N` of the joint distributions of `X(t), …, X(t + k)` tend
to the joint distribution for the stationary process. -/
theorem asymptotically_stationary_mean (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible)
    (hπ : MarkovChain.IsStationary P π) {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsProbabilityMeasure Pr] {μ : S → ℝ} {X : ℕ → Ω → S} (hX : IsMarkovChain Pr μ P X) {k : ℕ}
    (x : Fin (k + 1) → S) :
    Tendsto (fun N : ℕ ↦
        (∑ t ∈ Icc 1 N, Pr.real {ω | ∀ u : Fin (k + 1), X (t + u) ω = x u}) / N) atTop
      (𝓝 (π (x 0) * ∏ u : Fin k, P (x u.castSucc) (x u.succ))) := by
  sorry

/-- **A periodic chain is not asymptotically stationary** (`2.1:periodic`): for the irreducible chain on
two states that always changes state, started from one of them, the distribution of `X(t)` does not
converge. -/
theorem not_asymptotically_stationary :
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ, P ∈ Matrix.rowStochastic ℝ (Fin 2) ∧ P.IsIrreducible ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
        (X : ℕ → Ω → Fin 2), IsMarkovChain Pr (Pi.single 0 1) P X →
          ¬ ∃ l : ℝ, Tendsto (fun t ↦ Pr.real {ω | X t ω = 0}) atTop (𝓝 l) := by
  sorry

/-- **The initial distribution** (`2.1:initial`), p. 98: the asymptotic variance of the mean of `Y(t)`,
the limit of `N var(Î)`, exists and is independent of the initial distribution of `X(0)`. -/
theorem asymptotic_variance_initial (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible)
    (hπ : MarkovChain.IsStationary P π) (f : S → ℝ) :
    ∃ v : ℝ, 0 ≤ v ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
      (μ : S → ℝ) (X : ℕ → Ω → S), IsMarkovChain Pr μ P X →
        Tendsto (fun N : ℕ ↦ N * Var[timeMean (fun t ω ↦ f (X t ω)) N; Pr]) atTop (𝓝 v) := by
  sorry

/-- **The spectral density of `Y(t) = f(X(t))`** (`2.1:chain-spectral`): for an irreducible aperiodic chain
started from `π`, the process `Y` is second-order stationary with absolutely summable autocovariances,
so `var(Ȳ) ≃ 2π g(0) / N` holds with its spectral density function `g`. -/
theorem chain_spectral (hP : P ∈ Matrix.rowStochastic ℝ S) (hprim : P.IsPrimitive)
    (hπ : MarkovChain.IsStationary P π) (f : S → ℝ) {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsProbabilityMeasure Pr] {X : ℕ → Ω → S} (hX : IsMarkovChain Pr π P X) :
    IsSecondOrderStationary (fun t ω ↦ f (X t ω)) Pr ∧
      Summable fun j ↦ |cov[fun ω ↦ f (X 0 ω), fun ω ↦ f (X j ω); Pr]| := by
  sorry

/-- **Equations (2) and (3) for the chain** (`2.1:chain-blocks`), p. 99: for functions `f` and `h` of the
states of an irreducible chain with any initial distribution, `s_ȲZ̄` estimates `cov(Ȳ, Z̄)`: with `L`
blocks of `K → ∞` observations, `N E(s_ȲZ̄)` and `N cov(Ȳ, Z̄)`, `N = LK`, have the same limit. -/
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

/-- **Stability of the estimate (2)** (`2.1:chisquared`), p. 99: `s²_Ȳ` has approximately the stability of a
chi-squared distribution on `L - 1` degrees of freedom. If the asymptotic variance `v` of the mean is
positive, then with `L` blocks of `K → ∞` observations, `(L - 1) s²_Ȳ / (v / N)`, `N = LK`, converges in
distribution to the chi-squared distribution on `L - 1` degrees of freedom. -/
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

/-- **Equation (3)** (`eq:3`), p. 99: the covariance of the means of two jointly stationary processes
`Y(t)` and `Z(t)` may be estimated by `s_ȲZ̄`. When `N cov(Ȳ, Z̄)` has a limit `c`, as for processes
with summable covariances, `N E(s_ȲZ̄) → c` too, with `N = LK` and `K → ∞`. -/
theorem equation3 {Y Z : ℕ → Ω → ℝ} (h : IsJointlyStationary Y Z Pr) {c : ℝ}
    (hc : Tendsto (fun N : ℕ ↦ N * cov[timeMean Y N, timeMean Z N; Pr]) atTop (𝓝 c)) {L : ℕ}
    (hL : 2 ≤ L) :
    Tendsto (fun K : ℕ ↦ (L * K : ℝ) * ∫ ω, blockCovariance Y Z K L ω ∂Pr) atTop (𝓝 c) := by
  sorry

/-- **Equation (2)** (`eq:2`), p. 99: `s²_Ȳ` estimates `var(Ȳ)` for a stationary process. When
`N var(Ȳ)` has a limit `v`, as when there is a spectral density continuous at zero, `N E(s²_Ȳ) → v` too,
with `N = LK` and `K → ∞`. -/
theorem equation2 {Y : ℕ → Ω → ℝ} (h : IsSecondOrderStationary Y Pr) {v : ℝ}
    (hv : Tendsto (fun N : ℕ ↦ N * Var[timeMean Y N; Pr]) atTop (𝓝 v)) {L : ℕ} (hL : 2 ≤ L) :
    Tendsto (fun K : ℕ ↦ (L * K : ℝ) * ∫ ω, blockCovariance Y Y K L ω ∂Pr) atTop (𝓝 v) := by
  sorry

end Stationary

end Hastings1970
