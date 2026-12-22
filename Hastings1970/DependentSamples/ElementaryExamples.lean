module

public import Hastings1970.DependentSamples.GeneralStates
public import Mathlib.Probability.Distributions.Poisson.Basic

/-! # Section 2.3: elementary examples

Example 1 samples from the Poisson distribution, on the infinite set of states `0, 1, …`, and Example 2
from the standard normal distribution, both with Metropolis's method and a symmetric `Q`. -/

@[expose] public section

namespace Hastings1970

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Nat

section Poisson

/-- The transition matrix `Q` of Example 1: `q_ij = 1/2` for `j = i - 1, i + 1` and `i ≠ 0`, and
`q_00 = q_01 = 1/2`. -/
noncomputable def poissonProposal (i j : ℕ) : ℝ≥0∞ :=
  if j = i + 1 ∨ i = j + 1 ∨ (i = 0 ∧ j = 0) then 1 / 2 else 0

/-- The Poisson probabilities `π_i = λ^i e^{-λ} / i!`. -/
noncomputable def poissonDensity (l : ℝ≥0) (i : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((l : ℝ) ^ i * Real.exp (-l) / i !)

/-- The Markov chain of Example 1: Metropolis's method for the Poisson distribution and the proposals
`Q`. -/
noncomputable def poissonChain (l : ℝ≥0) : Kernel ℕ ℕ :=
  completeKernel (acceptedMoves Measure.count poissonProposal
    (metropolisAcceptance (poissonDensity l) poissonProposal))

/-- **Example 1, the matrix `Q`** (`2.3:poisson-proposal`), p. 101: `Q` is a symmetric transition
matrix. -/
theorem poissonProposal_symm_sum (i j : ℕ) :
    poissonProposal i j = poissonProposal j i ∧ ∑' k, poissonProposal i k = 1 := by
  sorry

/-- **Example 1, the ratios** (`2.3:poisson-ratios`), p. 101: `π_{i+1} / π_i = λ / (i + 1)` and
`π_{i-1} / π_i = i / λ`. -/
theorem poisson_ratios {l : ℝ≥0} (hl : 0 < l) (i : ℕ) :
    poissonDensity l (i + 1) / poissonDensity l i = l / (i + 1) ∧
      (1 ≤ i → poissonDensity l (i - 1) / poissonDensity l i = i / l) := by
  sorry

/-- **Example 1** (`2.3:poisson`), p. 101: the chain moves from `i` to `i + 1` with probability
`(1/2) min(1, λ / (i + 1))` and from `i ≥ 1` to `i - 1` with probability `(1/2) min(1, i / λ)`; it is
irreducible, and the Poisson distribution is its unique stationary distribution. -/
theorem example1 {l : ℝ≥0} (hl : 0 < l) :
    IsMarkovKernel (poissonChain l) ∧
      (∀ i : ℕ, poissonChain l i {i + 1} = 1 / 2 * min 1 ((l : ℝ≥0∞) / (i + 1))) ∧
      (∀ i : ℕ, 1 ≤ i → poissonChain l i {i - 1} = 1 / 2 * min 1 ((i : ℝ≥0∞) / l)) ∧
      (∀ i j : ℕ, ∃ n : ℕ, 0 < (poissonChain l ^ n) i {j}) ∧
      (poissonChain l).Invariant (poissonMeasure l) ∧
      ∀ ν : Measure ℕ, IsProbabilityMeasure ν → (poissonChain l).Invariant ν →
        ν = poissonMeasure l := by
  sorry

end Poisson

section Normal

/-- The proposal density of Example 2: `X'(t)` is uniformly distributed on the interval
`[ε X(t) - Δ, ε X(t) + Δ]`. -/
noncomputable def normalProposal (ε Δ x x' : ℝ) : ℝ≥0∞ :=
  if x' ∈ Set.Icc (ε * x - Δ) (ε * x + Δ) then ENNReal.ofReal (1 / (2 * Δ)) else 0

/-- The test ratio of Example 2: `β = exp(½ [X² - X'²])`. -/
noncomputable def normalRatio (x x' : ℝ) : ℝ := Real.exp ((x ^ 2 - x' ^ 2) / 2)

/-- The Markov process of Example 2: if `β ≥ 1` the new state is `X'`; if `β < 1` it is `X'` with
probability `β` and `X` with probability `1 - β`. -/
noncomputable def normalProcess (ε Δ : ℝ) : Kernel ℝ ℝ :=
  completeKernel (acceptedMoves volume (normalProposal ε Δ)
    fun x x' ↦ if 1 ≤ normalRatio x x' then 1 else ENNReal.ofReal (normalRatio x x'))

/-- **Example 2, the proposals** (`2.3:normal-proposal`), p. 101: both choices, `ε = 1` and `ε = -1`,
give probability densities, and both are symmetric. -/
theorem normalProposal_symm_lintegral {ε Δ : ℝ} (hε : ε = 1 ∨ ε = -1) (hΔ : 0 < Δ) (x x' : ℝ) :
    normalProposal ε Δ x x' = normalProposal ε Δ x' x ∧ ∫⁻ y, normalProposal ε Δ x y = 1 := by
  sorry

/-- **Example 2, the test ratio** (`2.3:normal-ratio`), p. 101: `β` is the ratio of the normal
densities at `X'` and `X`, and comparing `X²` with `X'²` replaces comparing `β` with `1`: the
exponential is needed only when `X'² > X²`. -/
theorem normalRatio_eq (x x' : ℝ) :
    normalRatio x x' = gaussianPDFReal 0 1 x' / gaussianPDFReal 0 1 x ∧
      (1 ≤ normalRatio x x' ↔ x' ^ 2 ≤ x ^ 2) := by
  sorry

/-- **Example 2** (`2.3:normal`), p. 101: with either choice of `Q`, the process is a Markov process
that satisfies the reversibility condition with respect to the standard normal distribution, which is
stationary for it. -/
theorem example2 {ε Δ : ℝ} (hε : ε = 1 ∨ ε = -1) (hΔ : 0 < Δ) :
    IsMarkovKernel (normalProcess ε Δ) ∧ (normalProcess ε Δ).IsReversible (gaussianReal 0 1) ∧
      (normalProcess ε Δ).Invariant (gaussianReal 0 1) := by
  sorry

/-- **Example 2, independent observations** (`2.3:independent`), p. 101: the standard deviation of the
mean of `1000` independent observations of the standard normal distribution is `1 / √1000`, between
`0.0316` and `0.0317`. The paper prints `0.031`. -/
theorem independent_observations {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsProbabilityMeasure Pr] {Z : ℕ → Ω → ℝ} (hZ : ∀ t, HasLaw (Z t) (gaussianReal 0 1) Pr)
    (hind : iIndepFun Z Pr) :
    √(Var[timeMean Z 1000; Pr]) = 1 / √1000 ∧ (0.0316 : ℝ) < 1 / √1000 ∧
      1 / √1000 < (0.0317 : ℝ) := by
  sorry

end Normal

end Hastings1970
