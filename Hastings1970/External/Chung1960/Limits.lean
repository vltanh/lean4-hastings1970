module

public import Hastings1970.Defs
public import MarkovChains

/-! # Chung 1960: limit theorems for finite irreducible Markov chains

K. L. Chung, *Markov Chains with Stationary Transition Probabilities*, Springer, 1960, p. 99, as
Hastings (1970), Section 2.1, uses it: for a finite irreducible Markov chain with stationary
distribution `π`, the mean of `f(X(1)), …, f(X(N))` is asymptotically normally distributed and tends
to `E_π(f)` in mean square, from any initial distribution. -/

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal

namespace External.Chung1960

universe u

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
  {P : Matrix S S ℝ} {π : S → ℝ}

/-- **Asymptotic normality** (`2.1:clt`), Hastings p. 98: there is `v ≥ 0`, the same for every
initial distribution, such that `√N (Î - E_π(f))` converges in distribution to the normal law of
mean zero and variance `v`, and `v` is the limit of `N var(Î)`. The normal law of variance `v = 0`
is the constant zero. -/
theorem tendstoInDistribution_timeMean (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible)
    (hπ : MarkovChain.IsStationary P π) (f : S → ℝ) :
    ∃ v : ℝ≥0, ∀ (Ω : Type u) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
      (μ : S → ℝ) (X : ℕ → Ω → S), Hastings1970.IsMarkovChain Pr μ P X →
        TendstoInDistribution
          (fun (N : ℕ) ω ↦ √N * (Hastings1970.timeMean (fun t ω ↦ f (X t ω)) N ω - ∑ i, f i * π i))
          atTop id (fun _ ↦ Pr) (gaussianReal 0 v) ∧
        Tendsto (fun N : ℕ ↦ N * Var[Hastings1970.timeMean (fun t ω ↦ f (X t ω)) N; Pr]) atTop
          (𝓝 v) := by
  sorry

/-- **Convergence in mean square** (`2.1:meansquare`), Hastings p. 98: `Î → E_π(f)` in mean square
as `N → ∞`. -/
theorem tendsto_meanSquare_timeMean (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible)
    (hπ : MarkovChain.IsStationary P π) (f : S → ℝ) {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsProbabilityMeasure Pr] {μ : S → ℝ} {X : ℕ → Ω → S} (hX : Hastings1970.IsMarkovChain Pr μ P X) :
    Tendsto (fun N : ℕ ↦
        ∫ ω, (Hastings1970.timeMean (fun t ω ↦ f (X t ω)) N ω - ∑ i, f i * π i) ^ 2 ∂Pr)
      atTop (𝓝 0) := by
  sorry

end External.Chung1960
