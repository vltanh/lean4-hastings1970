module

public import Hastings1970.DependentSamples.TransitionMatrix
public import Mathlib.Probability.Kernel.Irreducible

/-! # Section 2.2: distributions with densities

The method for a distribution with probability element `π(x) dμ(x)` on a general sample space, and
proposals with probability element `q(x, x') dμ(x')`: the ratio `(π_i q_ij) / (π_j q_ji)` is replaced by
`{π(x) q(x, x')} / {π(x') q(x', x)}`. -/

@[expose] public section

namespace Hastings1970

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- **The discrete approximation** (`2.2:cells`), p. 101: when the probability elements are
approximated by `π(x_i) δμ(x_i)` and `q(x_i, x_j) δμ(x_j)`, the cells `δμ` cancel in the ratio
`(π_i q_ij) / (π_j q_ji)`, which is `{π(x_i) q(x_i, x_j)} / {π(x_j) q(x_j, x_i)}`. -/
theorem ratio_cells {S : Type*} (p : S → ℝ) (q : S → S → ℝ) {δ : S → ℝ} (hδ : ∀ i, 0 < δ i)
    (i j : S) :
    ((p i * δ i) * (q i j * δ j)) / ((p j * δ j) * (q j i * δ i)) =
      (p i * q i j) / (p j * q j i) := by
  sorry

section Complete

variable {X : Type*} [MeasurableSpace X]

/-- Completing the accepted moves gives a Markov kernel. -/
theorem isMarkovKernel_completeKernel {A : Kernel X X} [IsSFiniteKernel A]
    (hA : ∀ x, A x Set.univ ≤ 1) : IsMarkovKernel (completeKernel A) := by
  sorry

/-- If the accepted moves satisfy the reversibility condition with respect to `π`, so does the completed
kernel: the state is unchanged in the other case, which is reversible for every distribution. -/
theorem isReversible_completeKernel {A : Kernel X X} [IsSFiniteKernel A]
    (hA : ∀ x, A x Set.univ ≤ 1) {π : Measure X} [SFinite π] (h : A.IsReversible π) :
    (completeKernel A).IsReversible π := by
  sorry

/-- A Markov kernel that is reversible with respect to `π` leaves `π` invariant. -/
theorem invariant_completeKernel {A : Kernel X X} [IsSFiniteKernel A]
    (hA : ∀ x, A x Set.univ ≤ 1) {π : Measure X} [SFinite π] (h : A.IsReversible π) :
    (completeKernel A).Invariant π := by
  sorry

end Complete

section Densities

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]

/-- Metropolis's acceptance probability for densities, the minimum of `1` and the test ratio
`{π(x') q(x', x)} / {π(x) q(x, x')}`. -/
noncomputable def metropolisAcceptance (p : X → ℝ≥0∞) (q : X → X → ℝ≥0∞) (x x' : X) : ℝ≥0∞ :=
  min 1 ((p x' * q x' x) / (p x * q x x'))

/-- **The method with densities** (`2.2:densities`), pp. 100-101: for the distribution `π` with density
`p` and proposals with density `q(x, ·)` with respect to `μ`, and `s(x, x')` symmetric with
`0 ≤ α(x, x') ≤ 1`, the process that moves from `x` to `x'` with probability element
`q(x, x') α(x, x') dμ(x')`, and stays at `x` otherwise, is a Markov process that satisfies the
reversibility condition with respect to `π`; so `π` is a stationary distribution. -/
theorem density_method {p : X → ℝ≥0∞} (hp : Measurable p) (hp' : ∀ x, p x ≠ ∞)
    {q s : X → X → ℝ≥0∞} (hq : Measurable (Function.uncurry q)) (hq' : ∀ x x', q x x' ≠ ∞)
    (hq1 : ∀ x, ∫⁻ x', q x x' ∂μ = 1) (hs : Measurable (Function.uncurry s))
    (hsymm : ∀ x x', s x x' = s x' x) (hα : ∀ x x', densityAcceptance p q s x x' ≤ 1) :
    let P := completeKernel (acceptedMoves μ q (densityAcceptance p q s))
    IsMarkovKernel P ∧ P.IsReversible (μ.withDensity p) ∧ P.Invariant (μ.withDensity p) := by
  sorry

/-- **Metropolis's method with densities** (`2.2:metropolis-densities`): the method with the acceptance
probability `min(1, r)`, `r` the test ratio. -/
theorem density_metropolis {p : X → ℝ≥0∞} (hp : Measurable p) (hp' : ∀ x, p x ≠ ∞)
    {q : X → X → ℝ≥0∞} (hq : Measurable (Function.uncurry q)) (hq' : ∀ x x', q x x' ≠ ∞)
    (hq1 : ∀ x, ∫⁻ x', q x x' ∂μ = 1) :
    let P := completeKernel (acceptedMoves μ q (metropolisAcceptance p q))
    IsMarkovKernel P ∧ P.IsReversible (μ.withDensity p) ∧ P.Invariant (μ.withDensity p) := by
  sorry

/-- On a finite set of states with the counting measure, the method with densities is the method of (5)
and (6): the kernel and the transition matrix have the same transition probabilities. -/
theorem completeKernel_count {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {Q : Matrix S S ℝ} (hQ : Q ∈ Matrix.rowStochastic ℝ S)
    {α : S → S → ℝ} (hα : ∀ i j, 0 ≤ α i j ∧ α i j ≤ 1) (i j : S) :
    completeKernel (acceptedMoves Measure.count (fun i j ↦ ENNReal.ofReal (Q i j))
        fun i j ↦ ENNReal.ofReal (α i j)) i {j} =
      ENNReal.ofReal (transitionMatrix Q α i j) := by
  sorry

end Densities

end Hastings1970
