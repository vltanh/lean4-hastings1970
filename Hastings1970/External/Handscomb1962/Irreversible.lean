module

public import Mathlib.LinearAlgebra.Matrix.Stochastic

/-! # Handscomb 1962: an irreversible transition matrix with a given stationary distribution

D. C. Handscomb, *The Monte Carlo method in quantum statistical mechanics*, Proc. Camb. Phil. Soc. 58
(1962), 594-598, as Hastings (1970), Section 2.2, describes it: the states are subdivided into finite
subsets of equally probable states; the transitions amongst the states of a subset are made in a
cyclic fashion, and all other transitions are reversible. -/

@[expose] public section

namespace External.Handscomb1962

variable {S B : Type*} [Fintype S] [DecidableEq S]

/-- The transition matrix `P` moves cyclically inside the subsets `c⁻¹(b)` of equally probable states:
`σ` permutes each subset, from a state `i` the only other state of its subset that `P` reaches is `σ i`,
with a probability `w (c i)` that depends only on the subset, and the transitions between different
subsets satisfy the reversibility condition. -/
structure IsCyclicInSubsets (P : Matrix S S ℝ) (π : S → ℝ) (c : S → B) (σ : Equiv.Perm S)
    (w : B → ℝ) : Prop where
  class_eq : ∀ i, c (σ i) = c i
  equally_probable : ∀ i j, c i = c j → π i = π j
  cyclic : ∀ i j, c i = c j → j ≠ i → P i j = if j = σ i then w (c i) else 0
  reversible : ∀ i j, c i ≠ c j → π i * P i j = π j * P j i

/-- **Handscomb's chain** (`2.2:handscomb`): `π` is a stationary distribution of `P`. -/
theorem IsCyclicInSubsets.vecMul_eq {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    {π : S → ℝ} {c : S → B} {σ : Equiv.Perm S} {w : B → ℝ} (h : IsCyclicInSubsets P π c σ w) :
    Matrix.vecMul π P = π := by
  sorry

/-- **Handscomb's chain is irreversible** (`2.2:handscomb-irreversible`): the reversibility condition
fails as soon as some cycle has more than two states and is followed with positive probability. -/
theorem IsCyclicInSubsets.not_reversible {P : Matrix S S ℝ} {π : S → ℝ} (hπ : ∀ i, 0 < π i)
    {c : S → B} {σ : Equiv.Perm S} {w : B → ℝ} (h : IsCyclicInSubsets P π c σ w) {i : S}
    (hi : σ i ≠ i) (hi2 : σ (σ i) ≠ i) (hw : 0 < w (c i)) :
    ¬ ∀ i j, π i * P i j = π j * P j i := by
  sorry

end External.Handscomb1962
