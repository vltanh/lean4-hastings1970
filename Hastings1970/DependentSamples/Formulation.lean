module

public import Hastings1970.External.Chung1960.Limits

/-! # Section 2.1: basic formulation of the method

To estimate `I = E_π(f) = ∑_i f(i) π_i`, choose an irreducible transition matrix `P` with stationary
distribution `π`, simulate the chain for the times `t = 1, …, N` and use
`Î = ∑_{t=1}^N f(X(t)) / N`. The estimates of the variance of `Î` are in
`Hastings1970.DependentSamples.VarianceEstimates`. -/

@[expose] public section

namespace Hastings1970

open Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped NNReal

universe u

section Chain

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
  {P : Matrix S S ℝ} {π : S → ℝ}

/-- **The transition probabilities** (`2.1:transition`), p. 98: `pr{X(t+1) = j | X(t) = i} = p_ij`,
written without the division by `pr{X(t) = i}`, which may be zero. -/
theorem transition_probability (hP : P ∈ Matrix.rowStochastic ℝ S) {Ω : Type*} [MeasurableSpace Ω]
    {Pr : Measure Ω} [IsProbabilityMeasure Pr] {μ : S → ℝ} {X : ℕ → Ω → S}
    (hX : IsMarkovChain Pr μ P X) (t : ℕ) (i j : S) :
    Pr {ω | X t ω = i ∧ X (t + 1) ω = j} = Pr {ω | X t ω = i} * ENNReal.ofReal (P i j) := by
  sorry

/-- **The stationary distribution** (`2.1:unique`), p. 98: a distribution `π` with `π = πP` is the
unique stationary distribution of the irreducible transition matrix `P`. -/
theorem unique_stationary (hirr : P.IsIrreducible) (hπ : MarkovChain.IsStationary P π)
    {π' : S → ℝ} (hπ' : MarkovChain.IsStationary P π') : π' = π := by
  sorry

/-- **The estimate** (`2.1:estimate`), p. 98: `Î` is asymptotically normally distributed and `Î → I`
in mean square as `N → ∞`, for a finite irreducible chain with any initial distribution. The
variance `v` of the limit is the limit of `N var(Î)`, and does not depend on the initial
distribution. It may be zero, as for a constant `f`; the limit is then the constant zero. -/
theorem estimate (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible)
    (hπ : MarkovChain.IsStationary P π) (f : S → ℝ) :
    ∃ v : ℝ≥0, ∀ {Ω : Type u} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
      {μ : S → ℝ} {X : ℕ → Ω → S}, IsMarkovChain Pr μ P X →
        Tendsto (fun N : ℕ ↦ N * Var[timeMean (fun t ω ↦ f (X t ω)) N; Pr]) atTop (𝓝 v) ∧
        TendstoInDistribution
          (fun (N : ℕ) ω ↦ √N * (timeMean (fun t ω ↦ f (X t ω)) N ω - ∑ i, f i * π i))
          atTop id (fun _ ↦ Pr) (gaussianReal 0 v) ∧
        Tendsto (fun N : ℕ ↦ ∫ ω, (timeMean (fun t ω ↦ f (X t ω)) N ω - ∑ i, f i * π i) ^ 2 ∂Pr)
          atTop (𝓝 0) := by
  sorry

/-- **Stationary start** (`2.1:stationary`), p. 98: when the distribution of `X(0)` is `π` itself,
the process is stationary: `X(t), …, X(t + k)` have the same joint distribution for all `t`. -/
theorem stationary_start (hP : P ∈ Matrix.rowStochastic ℝ S) (hπ : MarkovChain.IsStationary P π)
    {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr] {X : ℕ → Ω → S}
    (hX : IsMarkovChain Pr π P X) (k t : ℕ) (x : Fin (k + 1) → S) :
    Pr {ω | ∀ u : Fin (k + 1), X (t + u) ω = x u} = Pr {ω | ∀ u : Fin (k + 1), X u ω = x u} := by
  sorry

/-- **Asymptotic stationarity** (`2.1:asymptotically-stationary`), p. 98: when `P` is irreducible
and aperiodic (`Matrix.IsPrimitive`), `X(t), …, X(t + k)` have in the limit `t → ∞` the joint
distribution that they have for the stationary process, whatever the initial distribution; hence so
do the values `Y(t) = f(X(t))`. The paper states this for every irreducible chain; see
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

/-- **Asymptotic stationarity in the mean** (`2.1:asymptotically-stationary-mean`), p. 98: for every
irreducible `P`, the averages over `t = 1, …, N` of the joint distributions of `X(t), …, X(t + k)`
tend to the joint distribution for the stationary process. -/
theorem asymptotically_stationary_mean (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible)
    (hπ : MarkovChain.IsStationary P π) {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsProbabilityMeasure Pr] {μ : S → ℝ} {X : ℕ → Ω → S} (hX : IsMarkovChain Pr μ P X) {k : ℕ}
    (x : Fin (k + 1) → S) :
    Tendsto (fun N : ℕ ↦
        (∑ t ∈ Icc 1 N, Pr.real {ω | ∀ u : Fin (k + 1), X (t + u) ω = x u}) / N) atTop
      (𝓝 (π (x 0) * ∏ u : Fin k, P (x u.castSucc) (x u.succ))) := by
  sorry

/-- **A periodic chain is not asymptotically stationary** (`2.1:periodic`), p. 98: for the
irreducible chain on two states that always changes state, started from one of them, the
distribution of `X(t)` does not converge. -/
theorem not_asymptotically_stationary :
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ, P ∈ Matrix.rowStochastic ℝ (Fin 2) ∧ P.IsIrreducible ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
        (X : ℕ → Ω → Fin 2), IsMarkovChain Pr (Pi.single 0 1) P X →
          ¬ ∃ l : ℝ, Tendsto (fun t ↦ Pr.real {ω | X t ω = 0}) atTop (𝓝 l) := by
  sorry

/-- **The initial distribution** (`2.1:initial`), p. 98: the asymptotic variance of the mean of
`Y(t)`, the limit of `N var(Î)`, exists and is independent of the initial distribution of `X(0)`. -/
theorem asymptotic_variance_initial (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible)
    (hπ : MarkovChain.IsStationary P π) (f : S → ℝ) :
    ∃ v : ℝ, 0 ≤ v ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
      (μ : S → ℝ) (X : ℕ → Ω → S), IsMarkovChain Pr μ P X →
        Tendsto (fun N : ℕ ↦ N * Var[timeMean (fun t ω ↦ f (X t ω)) N; Pr]) atTop (𝓝 v) := by
  sorry

end Chain

end Hastings1970
