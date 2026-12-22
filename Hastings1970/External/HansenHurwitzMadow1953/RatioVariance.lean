module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Moments.Variance

/-! # Hansen, Hurwitz and Madow 1953: the variance of a ratio estimate

M. H. Hansen, W. N. Hurwitz and W. G. Madow, *Sample Survey Methods and Theory*, vol. 1, Wiley, 1953,
p. 164, as Hastings (1970), Section 2.5, uses it: for the ratio `Ȳ / Z̄` of two means, with
`I = E(Ȳ) / E(Z̄)`, `var(Ȳ / Z̄) ≃ {var(Ȳ) - 2 I cov(Ȳ, Z̄) + I² var(Z̄)} / {E(Z̄)}²`. -/

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory

namespace External.HansenHurwitzMadow1953

/-- **The variance of a ratio** (`2.5:ratio-formula`): let the means `Y N` and `Z N` tend to `a` and
`b > 0` with fourth moments `E(Y N - a)⁴` and `E(Z N - b)⁴` of order `1 / N²`, as for the means of `N`
independent observations or of `N` steps of a Markov chain, and let `Z N` be at least `c > 0`. Then the
two sides of `var(Y / Z) ≃ {var(Y) - 2 I cov(Y, Z) + I² var(Z)} / {E(Z)}²`, `I = a / b`, which are of
order `1 / N`, differ by less: `N` times their difference tends to zero. -/
theorem tendsto_variance_ratio {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsProbabilityMeasure Pr] {Y Z : ℕ → Ω → ℝ} (hY : ∀ N, Measurable (Y N))
    (hZ : ∀ N, Measurable (Z N)) {a b c C : ℝ} (hc : 0 < c) (hcZ : ∀ N, 0 < N → ∀ ω, c ≤ Z N ω)
    (hYi : ∀ N, MemLp (Y N) 4 Pr) (hZi : ∀ N, MemLp (Z N) 4 Pr)
    (hY4 : ∀ N, 0 < N → ∫ ω, (Y N ω - a) ^ 4 ∂Pr ≤ C / N ^ 2)
    (hZ4 : ∀ N, 0 < N → ∫ ω, (Z N ω - b) ^ 4 ∂Pr ≤ C / N ^ 2) :
    Tendsto (fun N : ℕ ↦ N * Var[Y N / Z N; Pr] -
      N * ((Var[Y N; Pr] - 2 * (a / b) * cov[Y N, Z N; Pr] + (a / b) ^ 2 * Var[Z N; Pr]) /
        (∫ ω, Z N ω ∂Pr) ^ 2)) atTop (𝓝 0) := by
  sorry

end External.HansenHurwitzMadow1953
