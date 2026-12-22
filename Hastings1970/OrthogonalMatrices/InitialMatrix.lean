module

public import Hastings1970.OrthogonalMatrices.Averages
public import Mathlib.Algebra.Group.Nat.Even

/-! # Section 3: Example 4

The average of `h₁₁² + ⋯ + h_mm²` over the orthogonal group, and the choice of the initial matrix
`H(0)`. The rows and columns are numbered from `0`, so the paper's `j - 1` is `j`. -/

@[expose] public section

namespace Hastings1970

open Matrix MeasureTheory

variable {m : ℕ}

/-- **Example 4** (`3:trace`), p. 107: for `f(H) = h₁₁² + ⋯ + h_mm²`, `J = 1`. For the initial matrix
`H(0) = I` the value of `f` is `m`. -/
theorem example4 (hm : 1 ≤ m) {μ : Measure (unitaryGroup (Fin m) ℝ)} [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] :
    ∫ H, ∑ i, H.1 i i ^ 2 ∂μ = 1 ∧ ∑ i, (1 : Matrix (Fin m) (Fin m) ℝ) i i ^ 2 = m := by
  sorry

/-- The initial matrix `H(0)` for `m` even: its rows are `1/√m`, `(1/√m) cos{(j-1)π}`,
`√(2/m) cos{(j-1)(r-2)2π/m}` for `r = 3, …, m/2 + 1` and `√(2/m) sin{(j-1)(s-m/2-1)2π/m}` for
`s = m/2 + 2, …, m`. The paper prints `√(2/π)` for the factor of the last rows. -/
noncomputable def initialEven (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun a j ↦
    if (a : ℕ) = 0 then 1 / √m
    else if (a : ℕ) = 1 then 1 / √m * Real.cos (j * Real.pi)
    else if (a : ℕ) ≤ m / 2 then √(2 / m) * Real.cos (j * ((a : ℕ) - 1 : ℕ) * (2 * Real.pi / m))
    else √(2 / m) * Real.sin (j * ((a : ℕ) - m / 2 : ℕ) * (2 * Real.pi / m))

/-- An initial matrix for `m` odd: its rows are `1/√m`, `√(2/m) cos{(j-1)(r-1)2π/m}` for
`r = 2, …, (m+1)/2` and `√(2/m) sin{(j-1)(s-(m+1)/2)2π/m}` for `s = (m+3)/2, …, m`. -/
noncomputable def initialOdd (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun a j ↦
    if (a : ℕ) = 0 then 1 / √m
    else if (a : ℕ) ≤ m / 2 then √(2 / m) * Real.cos (j * (a : ℕ) * (2 * Real.pi / m))
    else √(2 / m) * Real.sin (j * ((a : ℕ) - m / 2 : ℕ) * (2 * Real.pi / m))

/-- **The initial matrix** (`3:fourier`), p. 107: for `m` even the matrix `H(0)` is orthogonal. -/
theorem initialEven_mem (hm : Even m) : initialEven m ∈ unitaryGroup (Fin m) ℝ := by
  sorry

/-- **The initial matrix for `m` odd** (`3:fourier-odd`), p. 107: a similar choice may be made. -/
theorem initialOdd_mem (hm : Odd m) : initialOdd m ∈ unitaryGroup (Fin m) ℝ := by
  sorry

end Hastings1970
