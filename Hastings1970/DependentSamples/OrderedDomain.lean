module

public import Hastings1970.DependentSamples.Multidimensional
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Gamma

/-! # Section 2.4, Example 3: distributions on an ordered domain

A distribution on `0 ≤ x_1 ≤ ⋯ ≤ x_d < ∞` is sampled by moving the co-ordinates in a fixed sequence,
each inside the interval that its neighbours leave to it. -/

@[expose] public section

namespace Hastings1970

open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal


variable {n : ℕ}

/-- The domain `0 ≤ x_1 ≤ ⋯ ≤ x_d < ∞` of Example 3, `d = n + 1`; the co-ordinates are numbered from
`0`. -/
def orderedDomain (n : ℕ) : Set (Fin (n + 1) → ℝ) := {x | 0 ≤ x 0 ∧ Monotone x}

/-- The accepted moves of the co-ordinate `k`: the new value `z` of `x_k` has the proposal density
`q(x, z)` and is accepted with probability `α(x, x')`, where `x'` is `x` with `z` for `x_k`. -/
noncomputable def coordinateMoves (k : Fin (n + 1)) (q : (Fin (n + 1) → ℝ) → ℝ → ℝ≥0∞)
    (α : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ≥0∞) :
    Kernel (Fin (n + 1) → ℝ) (Fin (n + 1) → ℝ) :=
  (Kernel.id ×ₖ Kernel.withDensity (Kernel.const _ (volume : Measure ℝ))
    fun x z ↦ q x z * α x (Function.update x k z)).map fun y ↦ Function.update y.1 k y.2

/-- The value `x_{k-1}` below the co-ordinate `k`, with `x_0 = 0` in the paper's numbering. -/
noncomputable def lowerNeighbour (k : Fin (n + 1)) (x : Fin (n + 1) → ℝ) : ℝ :=
  if h : k = 0 then 0 else x (k.pred h).castSucc

/-- The uniform density on the interval `[a, b]`. -/
noncomputable def uniformDensity (a b z : ℝ) : ℝ≥0∞ :=
  if z ∈ Set.Icc a b then ENNReal.ofReal (1 / (b - a)) else 0

/-- The move of the co-ordinate `k ≠ d` in Example 3: `x'_k` is uniformly distributed on
`(x_{k-1}, x_{k+1})` and the test ratio is `p(x') / p(x)`. -/
noncomputable def innerMove (p : (Fin (n + 1) → ℝ) → ℝ≥0∞) (k : Fin n) :
    Kernel (Fin (n + 1) → ℝ) (Fin (n + 1) → ℝ) :=
  completeKernel (coordinateMoves k.castSucc
    (fun x z ↦ uniformDensity (lowerNeighbour k.castSucc x) (x k.succ) z)
    fun x x' ↦ min 1 (p x' / p x))

/-- The move of the co-ordinate `d` in Example 3: `x'_d` is uniformly distributed on
`[½ (x_{d-1} + x_d), 2 x_d - x_{d-1}]` and the test ratio is
`{p(x') (x_d - x_{d-1})} / {p(x) (x'_d - x_{d-1})}`. -/
noncomputable def lastMove (p : (Fin (n + 1) → ℝ) → ℝ≥0∞) :
    Kernel (Fin (n + 1) → ℝ) (Fin (n + 1) → ℝ) :=
  completeKernel (coordinateMoves (Fin.last n)
    (fun x z ↦ uniformDensity ((lowerNeighbour (Fin.last n) x + x (Fin.last n)) / 2)
      (2 * x (Fin.last n) - lowerNeighbour (Fin.last n) x) z)
    fun x x' ↦ min 1
      ((p x' * ENNReal.ofReal (x (Fin.last n) - lowerNeighbour (Fin.last n) x)) /
        (p x * ENNReal.ofReal (x' (Fin.last n) - lowerNeighbour (Fin.last n) x))))

/-- **Example 3** (`2.4:order`), p. 102: for a distribution with density `p` on the domain `0 ≤ x_1
≤ ⋯ ≤ x_d`, the move of each co-ordinate `k ≠ d`, with the test ratio `p(x') / p(x)`, and the move
of the co-ordinate `d`, with the test ratio `{p(x') (x_d - x_{d-1})} / {p(x) (x'_d - x_{d-1})}`,
satisfy the reversibility condition, so the distribution is stationary for each, and for the process
that makes them in turn. The density `p` need not be normalized. -/
theorem example3 {p : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hp : Measurable p) (hp' : ∀ x, p x ≠ ∞)
    (hdom : ∀ x, x ∉ orderedDomain n → p x = 0) :
    (∀ k : Fin n, IsMarkovKernel (innerMove p k) ∧
      (innerMove p k).IsReversible (volume.withDensity p)) ∧
    IsMarkovKernel (lastMove p) ∧ (lastMove p).IsReversible (volume.withDensity p) ∧
    ((List.ofFn (innerMove p) ++ [lastMove p]).foldl (fun K P ↦ P ∘ₖ K) Kernel.id).Invariant
      (volume.withDensity p) := by
  sorry

/-- **The test ratios of Example 3** (`2.4:order-ratios`), p. 102: for the moves of `innerMove` and
`lastMove` that can be made, from `x` to `x'` with `z` for the co-ordinate, the ratio
`{p(x') q(x', x)} / {p(x) q(x, x')}` is `p(x') / p(x)` for `k ≠ d` and
`{p(x') (x_d - x_{d-1})} / {p(x) (x'_d - x_{d-1})}` for `k = d`. -/
theorem example3_testRatio (p : (Fin (n + 1) → ℝ) → ℝ≥0∞) (x : Fin (n + 1) → ℝ) (z : ℝ) :
    (∀ k : Fin n, let l := lowerNeighbour k.castSucc x
      let x' := Function.update x k.castSucc z
      l < x k.succ → x k.castSucc ∈ Set.Icc l (x k.succ) → z ∈ Set.Icc l (x k.succ) →
        (p x' * uniformDensity l (x k.succ) (x k.castSucc)) /
          (p x * uniformDensity l (x k.succ) z) = p x' / p x) ∧
    (let l := lowerNeighbour (Fin.last n) x
      let u := x (Fin.last n)
      let x' := Function.update x (Fin.last n) z
      l < u → z ∈ Set.Icc ((l + u) / 2) (2 * u - l) →
        (p x' * uniformDensity ((l + z) / 2) (2 * z - l) u) /
            (p x * uniformDensity ((l + u) / 2) (2 * u - l) z) =
          (p x' * ENNReal.ofReal (u - l)) / (p x * ENNReal.ofReal (z - l))) := by
  sorry

/-- The density of Example 3 (ii) up to its normalizing constant, on `0 ≤ x_1 ≤ ⋯ ≤ x_d`: `∏ᵢ
β_i^{β_i} x_i^{β_i - 1} exp(-β_i x_i) / Γ(β_i)`. The paper prints `x_i` for `x_1` in the domain. -/
noncomputable def gammaOrderDensity (β x : Fin (n + 1) → ℝ) : ℝ≥0∞ :=
  Set.indicator (orderedDomain n) (fun x ↦ ENNReal.ofReal
    (∏ i, β i ^ β i * x i ^ (β i - 1) * Real.exp (-(β i * x i)) / Real.Gamma (β i))) x

/-- **Example 3 (ii)** (`2.4:gamma-order`), p. 102: for positive constants `β_i` there is a
normalizing constant `c`, `0 < c < ∞`, for which `c ∏ᵢ β_i^{β_i} x_i^{β_i - 1} exp(-β_i x_i) /
Γ(β_i)` is a probability density on `0 ≤ x_1 ≤ ⋯ ≤ x_d`. -/
theorem gammaOrderDensity_normalizable {β : Fin (n + 1) → ℝ} (hβ : ∀ i, 0 < β i) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ ∫⁻ x, c * gammaOrderDensity β x = 1 := by
  sorry

end Hastings1970
