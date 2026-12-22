module

public import Hastings1970.OrthogonalMatrices.Averages

/-! # Section 3: the cosine and the sine of a random angle

Von Neumann's method for `cos θ` and `sin θ`, with `θ` uniformly distributed on `[0, 2π]`. -/

@[expose] public section

namespace Hastings1970

open MeasureTheory ProbabilityTheory

/-- The pair `((u₁² - u₂²) / (u₁² + u₂²), ± 2 u₁ u₂ / (u₁² + u₂²))` computed from `u = (u₁, u₂)`, the sign
being `ε`. -/
noncomputable def vonNeumannPoint (u : ℝ × ℝ) (ε : ℝ) : ℝ × ℝ :=
  ((u.1 ^ 2 - u.2 ^ 2) / (u.1 ^ 2 + u.2 ^ 2), ε * (2 * u.1 * u.2 / (u.1 ^ 2 + u.2 ^ 2)))

/-- **Von Neumann's method** (`3:vonneumann`), p. 107: let `U n = (U₁, U₂)` be independent pairs of
independent variables uniformly distributed on `[0, 1]`, and let `T` be the first `n` with
`U₁² + U₂² ≤ 1`, which exists with probability one. With a sign `ε` chosen at random, the pair computed
from `U T` is distributed as `(cos θ, sin θ)` with `θ` uniformly distributed on `[0, 2π]`. -/
theorem vonNeumann_method {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    {U : ℕ → Ω → ℝ × ℝ}
    (hU : ∀ n, HasLaw (U n) (volume[|Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1]) Pr)
    (hind : iIndepFun U Pr) {ε : Ω → ℝ} (hε : HasLaw ε (uniformOn {1, -1}) Pr)
    (hεU : IndepFun ε (fun ω n ↦ U n ω) Pr) {T : Ω → ℕ}
    (hT : ∀ ω, T ω = sInf {n | (U n ω).1 ^ 2 + (U n ω).2 ^ 2 ≤ 1}) :
    (∀ᵐ ω ∂Pr, ∃ n, (U n ω).1 ^ 2 + (U n ω).2 ^ 2 ≤ 1) ∧
      HasLaw (fun ω ↦ vonNeumannPoint (U (T ω) ω) (ε ω))
        (angleLaw.map fun θ ↦ (Real.cos θ, Real.sin θ)) Pr := by
  sorry

end Hastings1970
