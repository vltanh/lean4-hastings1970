module

public import Hastings1970.DependentSamples.GeneralStates
public import Hastings1970.External.Chung1960.Limits
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Gamma

/-! # Section 2.4: multidimensional distributions

For a `d`-dimensional distribution, a transition may change all the co-ordinates, one co-ordinate
chosen at random, or one co-ordinate chosen in a fixed sequence. The last method is justified by the
product `P = P_1 ⋯ P_d` of the transition matrices of the co-ordinates. -/

@[expose] public section

namespace Hastings1970

open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

section Matrices

variable {S : Type*} [Fintype S] [DecidableEq S] {π : S → ℝ}

/-- **Moves in a fixed sequence** (`2.4:product`), p. 102: if `π P_k = π` for each `k`, then
`π P = π P_1 ⋯ P_d = π P_2 ⋯ P_d = ⋯ = π`. The matrices need not satisfy the reversibility
condition. The list may repeat a matrix and each matrix may move a group of co-ordinates
(`2.4:groups`): the co-ordinates need not be moved equally often, nor one at a time. -/
theorem product_stationary {Ps : List (Matrix S S ℝ)} (h : ∀ P ∈ Ps, Matrix.vecMul π P = π) :
    Matrix.vecMul π Ps.prod = π := by
  sorry

/-- **Uniqueness** (`2.4:unique`), p. 102: if moreover `P = P_1 ⋯ P_d` is irreducible, `π` is its unique
stationary distribution. -/
theorem product_unique {Ps : List (Matrix S S ℝ)} (h : ∀ P ∈ Ps, Matrix.vecMul π P = π)
    (hπ : (∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1) (hirr : Ps.prod.IsIrreducible) {π' : S → ℝ}
    (hπ' : (∀ i, 0 ≤ π' i) ∧ ∑ i, π' i = 1) (hs : Matrix.vecMul π' Ps.prod = π') : π' = π := by
  sorry

/-- **Moves of a co-ordinate chosen at random** (`2.4:random`), p. 102: if the co-ordinate `k` is
selected with probability `w_k` and moved by `P_k`, with `π P_k = π` for each `k`, then `π` is a
stationary distribution of the resulting transition matrix `∑_k w_k P_k`. -/
theorem random_stationary {d : ℕ} {P : Fin d → Matrix S S ℝ}
    (hP : ∀ k, P k ∈ Matrix.rowStochastic ℝ S) (h : ∀ k, Matrix.vecMul π (P k) = π) {w : Fin d → ℝ}
    (hw : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1) :
    ∑ k, w k • P k ∈ Matrix.rowStochastic ℝ S ∧ Matrix.vecMul π (∑ k, w k • P k) = π := by
  sorry

/-- The process `X` moves the co-ordinates in the order `1, …, d, 1, …, d, …`: from time `t` to time
`t + 1` it uses the transition matrix `P_k`, `k - 1` the remainder of `t` modulo `d`. Its initial
distribution is `μ`. -/
def IsCyclicChain {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S] (Pr : Measure Ω) (μ : S → ℝ)
    {d : ℕ} [NeZero d] (P : Fin d → Matrix S S ℝ) (X : ℕ → Ω → S) : Prop :=
  (∀ t, Measurable (X t)) ∧
    ∀ (N : ℕ) (x : Fin (N + 1) → S), Pr {ω | ∀ t : Fin (N + 1), X t ω = x t} =
      ENNReal.ofReal (μ (x 0) * ∏ t : Fin N, P (Fin.ofNat d t) (x t.castSucc) (x t.succ))

variable [MeasurableSpace S] [DiscreteMeasurableSpace S] {Ω : Type*} [MeasurableSpace Ω]
  {Pr : Measure Ω} [IsProbabilityMeasure Pr] {d : ℕ} [NeZero d]

/-- **The observed process** (`2.4:observed`), p. 102: observed only at the times `0, d, 2d, …`, the
process is a Markov process with transition matrix `P = P_1 ⋯ P_d`. -/
theorem observed_process {P : Fin d → Matrix S S ℝ} (hP : ∀ k, P k ∈ Matrix.rowStochastic ℝ S)
    {μ : S → ℝ} (hμ : ∀ i, 0 ≤ μ i) {X : ℕ → Ω → S} (hX : IsCyclicChain Pr μ P X) :
    IsMarkovChain Pr μ (List.ofFn P).prod fun n ↦ X (d * n) := by
  sorry

/-- **Averages over all times** (`2.4:alltimes`), p. 102: the observed values of `f` may be averaged at
all times `t` of the original process: if `π P_k = π` for each `k`, `π_i > 0`, and `P_1 ⋯ P_d` is
irreducible, the average tends to `E_π(f)` in mean square. -/
theorem all_times {P : Fin d → Matrix S S ℝ} (hP : ∀ k, P k ∈ Matrix.rowStochastic ℝ S)
    (hπ : ∀ i, 0 < π i) (hπ1 : ∑ i, π i = 1) (h : ∀ k, Matrix.vecMul π (P k) = π)
    (hirr : (List.ofFn P).prod.IsIrreducible) (f : S → ℝ) {μ : S → ℝ} {X : ℕ → Ω → S}
    (hX : IsCyclicChain Pr μ P X) :
    Tendsto (fun N : ℕ ↦ ∫ ω, (timeMean (fun t ω ↦ f (X t ω)) N ω - ∑ i, f i * π i) ^ 2 ∂Pr) atTop
      (𝓝 0) := by
  sorry

end Matrices

/-- **Moves in a fixed sequence, general sample spaces** (`2.4:product-densities`), p. 102: a
distribution that is stationary for each of the kernels `P_1, …, P_d` is stationary for the process
that uses them in turn. -/
theorem product_invariant {X : Type*} [MeasurableSpace X] {π : Measure X} (Ps : List (Kernel X X))
    (h : ∀ P ∈ Ps, P.Invariant π) : (Ps.foldl (fun K P ↦ P ∘ₖ K) Kernel.id).Invariant π := by
  sorry

section OrderedDomain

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

/-- **Example 3** (`2.4:order`), p. 102: for a distribution with density `p` on the domain
`0 ≤ x_1 ≤ ⋯ ≤ x_d`, the move of each co-ordinate `k ≠ d`, with the test ratio `p(x') / p(x)`, and the
move of the co-ordinate `d`, with the test ratio `{p(x') (x_d - x_{d-1})} / {p(x) (x'_d - x_{d-1})}`,
satisfy the reversibility condition, so the distribution is stationary for each, and for the process
that makes them in turn. -/
theorem example3 {p : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hp : Measurable p) (hp' : ∀ x, p x ≠ ∞)
    (hdom : ∀ x, x ∉ orderedDomain n → p x = 0) (hp1 : ∫⁻ x, p x = 1) :
    (∀ k : Fin n, IsMarkovKernel (innerMove p k) ∧
      (innerMove p k).IsReversible (volume.withDensity p)) ∧
    IsMarkovKernel (lastMove p) ∧ (lastMove p).IsReversible (volume.withDensity p) ∧
    ((List.ofFn (innerMove p) ++ [lastMove p]).foldl (fun K P ↦ P ∘ₖ K) Kernel.id).Invariant
      (volume.withDensity p) := by
  sorry

/-- The density of Example 3 (ii) up to its normalizing constant, on `0 ≤ x_1 ≤ ⋯ ≤ x_d`:
`∏ᵢ β_i^{β_i} x_i^{β_i - 1} exp(-β_i x_i) / Γ(β_i)`. -/
noncomputable def gammaOrderDensity (β x : Fin (n + 1) → ℝ) : ℝ≥0∞ :=
  Set.indicator (orderedDomain n) (fun x ↦ ENNReal.ofReal
    (∏ i, β i ^ β i * x i ^ (β i - 1) * Real.exp (-(β i * x i)) / Real.Gamma (β i))) x

/-- **Example 3 (ii)** (`2.4:gamma-order`), p. 102: for positive constants `β_i` there is a normalizing
constant `c`, `0 < c < ∞`, for which `c ∏ᵢ β_i^{β_i} x_i^{β_i - 1} exp(-β_i x_i) / Γ(β_i)` is a probability
density on `0 ≤ x_1 ≤ ⋯ ≤ x_d`. -/
theorem gammaOrderDensity_normalizable {β : Fin (n + 1) → ℝ} (hβ : ∀ i, 0 < β i) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ ∫⁻ x, c * gammaOrderDensity β x = 1 := by
  sorry

end OrderedDomain

end Hastings1970
