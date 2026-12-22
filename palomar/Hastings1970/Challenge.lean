module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.Kernel.WithDensity
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.UniformOn

/-! # Hastings 1970: the statements of record

W. K. Hastings, "Monte Carlo sampling methods using Markov chains and their applications", Biometrika
57 (1970), pp. 97-109, <https://doi.org/10.1093/biomet/57.1.97>. The pages and the numbers of the
equations are those of the journal. The main results of the paper, with `sorry` proofs; this module
imports only Mathlib.

## Conventions

* The states of a finite chain are any finite type `S` (the paper numbers them from `0`). A transition
  matrix is a matrix with nonnegative elements and rows of sum one (`Matrix.rowStochastic`), and
  `Matrix.vecMul π P = π` is `π = πP`. `IsMarkovChain Pr μ P X` says that the process `X` on the
  probability space with measure `Pr` is a chain with transition matrix `P` and initial distribution
  `μ`.
* `testRatio π Q i j` is `(π_j q_ji) / (π_i q_ij)`. In equation (6) a ratio with a zero denominator is
  infinite, so `α_ij = 0` when `q_ji = 0`.
* `timeMean Y N` is `(Y(1) + ⋯ + Y(N)) / N`, and `Tendsto (fun N ↦ ∫ ω, (Î N ω - I) ^ 2 ∂Pr) atTop (𝓝 0)`
  is convergence in mean square.
* A distribution with probability element `p(x) dμ(x)` is `μ.withDensity p`. A process on a general
  sample space is given by its transition kernel. `Kernel.IsReversible` is the reversibility condition
  (4), and `Kernel.Invariant` says that a distribution is stationary.
* The orthogonal `m × m` matrices are the group `Matrix.unitaryGroup (Fin m) ℝ`, and the invariant
  measure `{dH}` is a probability measure `μ` on it that is unchanged by left multiplication
  (`μ.IsMulLeftInvariant`). `HasLaw X ν Pr` says that `X` has the distribution `ν`.

## The theorems

* `equation6`, `hastings_method` (pp. 99-100): the transition matrix of (5) and (6) satisfies the
  reversibility condition, so it has the stationary distribution `π`, the only one if it is
  irreducible.
* `metropolis_choice`, `barker_choice` (p. 100): the two choices of `s_ij`, with the acceptance
  probabilities `min(1, r)` and `r / (1 + r)`, `r` the test ratio.
* `estimate` (p. 98): the mean of `f(X(t))` is asymptotically normal and tends to `E_π(f)` in mean
  square.
* `density_method` (pp. 100-101): the method for distributions with densities on a general sample
  space. `completeKernel_count` ties the kernel of this statement to the matrix of (5).
* `product_method` (p. 102): transition matrices of the co-ordinates used in a fixed sequence.
* `equation7` (p. 103): importance sampling with a chain set up for another distribution.
* `exists_eq_prod_signedRotation` (p. 106): every orthogonal matrix is a product of matrices
  `E'_ij(θ)`.
* `orthogonal_estimate` (pp. 105-106): averages over the orthogonal group.
* `error_bound` (p. 106), corrected: the paper prints the bound `(1 + k)^t - 1 + ‖H_e(0)‖`, which is
  not the solution of its difference equation and is false unless `H_e(0) = 0`; the solution is
  `(1 + k)^t (1 + ‖H_e(0)‖) - 1`.
* `gramSchmidt_method` (p. 108): independent orthogonal vectors from normal variates.
-/

@[expose] public section

-- BEGIN SHARED DEFINITIONS

namespace Hastings1970

open Finset InnerProductSpace MeasureTheory ProbabilityTheory
open scoped ENNReal

section Finite

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The test ratio `(π_j q_ji) / (π_i q_ij)` of a move from `i` to `j` (Section 2.2). -/
noncomputable def testRatio (π : S → ℝ) (Q : Matrix S S ℝ) (i j : S) : ℝ :=
  (π j * Q j i) / (π i * Q i j)

/-- Equation (6): the acceptance probability `α_ij = s_ij / (1 + (π_i q_ij) / (π_j q_ji))`. When
`q_ji = 0` the ratio in the denominator is infinite, and `α_ij = 0`. -/
noncomputable def acceptance (π : S → ℝ) (Q : Matrix S S ℝ) (s : S → S → ℝ) (i j : S) : ℝ :=
  if Q j i = 0 then 0 else s i j / (1 + (π i * Q i j) / (π j * Q j i))

/-- Equation (5): the matrix `P` with `p_ij = q_ij α_ij` for `i ≠ j` and
`p_ii = 1 - ∑_{j ≠ i} p_ij`. -/
noncomputable def transitionMatrix (Q : Matrix S S ℝ) (α : S → S → ℝ) : Matrix S S ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1 - ∑ k ∈ univ.erase i, Q i k * α i k else Q i j * α i j

/-- Metropolis's choice of `s_ij` (Section 2.2): `1 + (π_i q_ij) / (π_j q_ji)` when the test ratio is
at least one, and `1 + (π_j q_ji) / (π_i q_ij)` otherwise. -/
noncomputable def metropolisS (π : S → ℝ) (Q : Matrix S S ℝ) (i j : S) : ℝ :=
  if 1 ≤ testRatio π Q i j then 1 + (π i * Q i j) / (π j * Q j i)
  else 1 + (π j * Q j i) / (π i * Q i j)

/-- Barker's choice of `s_ij` (Section 2.2): `s_ij = 1`. -/
def barkerS (_ _ : S) : ℝ := 1

/-- The process `X` on the probability space `(Ω, Pr)` is a Markov chain with initial distribution `μ`
and transition matrix `P`: it follows the path `x_0, …, x_N` with probability
`μ(x_0) p(x_0, x_1) ⋯ p(x_{N-1}, x_N)`. -/
def IsMarkovChain {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S] (Pr : Measure Ω)
    (μ : S → ℝ) (P : Matrix S S ℝ) (X : ℕ → Ω → S) : Prop :=
  (∀ t, Measurable (X t)) ∧
    ∀ (N : ℕ) (x : Fin (N + 1) → S), Pr {ω | ∀ t : Fin (N + 1), X t ω = x t} =
      ENNReal.ofReal (μ (x 0) * ∏ t : Fin N, P (x t.castSucc) (x t.succ))

end Finite

/-- The mean `(Y(1) + ⋯ + Y(N)) / N` of a process (Section 2.1). The estimate `Î` of `E_π(f)` is the
mean of the process `f(X(t))`. -/
noncomputable def timeMean {Ω : Type*} (Y : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  (∑ t ∈ Icc 1 N, Y t ω) / N

section Ratio

variable {S : Type*} [Fintype S]

/-- `E(f) = ∑ f(i) π_i / ∑ π_i`, for weights `π` that need not add up to one. -/
noncomputable def weightedMean (π f : S → ℝ) : ℝ := (∑ i, f i * π i) / ∑ i, π i

/-- The estimate (7) of `E_π(f)`, from a chain with stationary distribution `π'`. -/
noncomputable def ratioEstimate {Ω : Type*} (π π' f : S → ℝ) (X : ℕ → Ω → S) (N : ℕ) (ω : Ω) : ℝ :=
  timeMean (fun t ω ↦ f (X t ω) * π (X t ω) / π' (X t ω)) N ω /
    timeMean (fun t ω ↦ π (X t ω) / π' (X t ω)) N ω

end Ratio

section Kernels

variable {X : Type*} [MeasurableSpace X]

/-- The Markov kernel that makes the accepted moves of `A` (`A x B` is the probability of proposing
and accepting a move from `x` into `B`) and stays where it is with the remaining probability. -/
noncomputable def completeKernel (A : Kernel X X) : Kernel X X :=
  A + Kernel.withDensity Kernel.id fun x _ ↦ 1 - A x Set.univ

/-- The accepted moves with proposal density `q(x, x')` with respect to `μ` and acceptance
probability `α(x, x')`: the probability element `q(x, x') α(x, x') dμ(x')` (Section 2.2). -/
noncomputable def acceptedMoves (μ : Measure X) [SFinite μ] (q α : X → X → ℝ≥0∞) : Kernel X X :=
  Kernel.withDensity (Kernel.const X μ) fun x x' ↦ q x x' * α x x'

/-- Equation (6) for densities: `α(x, x') = s(x, x') / (1 + {π(x) q(x, x')} / {π(x') q(x', x)})`. -/
noncomputable def densityAcceptance (p : X → ℝ≥0∞) (q s : X → X → ℝ≥0∞) (x x' : X) : ℝ≥0∞ :=
  s x x' / (1 + (p x * q x x') / (p x' * q x' x))

end Kernels

section Rotations

variable {m : ℕ}

/-- The elementary orthogonal matrix `E_ij(θ)` (Section 3): `e_ii = e_jj = cos θ`, `e_ij = sin θ`,
`e_ji = -sin θ`, and the identity elsewhere. -/
noncomputable def rotation (i j : Fin m) (θ : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun a b ↦
    if a = i ∧ b = i then Real.cos θ else if a = i ∧ b = j then Real.sin θ
    else if a = j ∧ b = i then -Real.sin θ else if a = j ∧ b = j then Real.cos θ
    else if a = b then 1 else 0

/-- The matrix `E'_ij(θ)` (Section 3): `E_ij(θ)` with its row `r` multiplied by `ε`, where `r` is `i`
or `j` and `ε` is `1` or `-1`. -/
noncomputable def signedRotation (i j r : Fin m) (ε θ : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun a b ↦ (if a = r then ε else 1) * rotation i j θ a b

/-- The Euclidean norm `‖A‖ = (∑ᵢⱼ |a_ij|²)^{1/2}` of a matrix (Section 3). -/
noncomputable def euclideanNorm {𝕜 : Type*} [RCLike 𝕜] (A : Matrix (Fin m) (Fin m) 𝕜) : ℝ :=
  √(∑ i, ∑ j, ‖A i j‖ ^ 2)

end Rotations

section Laws

open Matrix

variable {m k : ℕ}

/-- A unitary matrix as an element of the group; the value for other matrices is irrelevant. -/
noncomputable def toUnitary {𝕜 : Type*} [RCLike 𝕜] (A : Matrix (Fin m) (Fin m) 𝕜) :
    unitaryGroup (Fin m) 𝕜 :=
  open scoped Classical in if h : A ∈ unitaryGroup (Fin m) 𝕜 then ⟨A, h⟩ else 1

/-- The uniform distribution on `[0, 2π]`. -/
noncomputable def angleLaw : Measure ℝ := volume[|Set.Icc 0 (2 * Real.pi)]

/-- The distribution of a pair `(i, j)` selected at random from `{1, …, m}` with `i ≠ j`. -/
noncomputable def pairLaw (m : ℕ) : Measure (Fin m × Fin m) :=
  uniformOn {p : Fin m × Fin m | p.1 ≠ p.2}

/-- The distribution of `E'_ij(θ)`: `(i, j)` selected at random with `i ≠ j`, `θ` from the uniform
distribution on `[0, 2π]`, the row `r` one of `i` and `j`, each with probability `1/2`, and the sign `1`
or `-1` selected at random. -/
noncomputable def signedRotationLaw (m : ℕ) : Measure (unitaryGroup (Fin m) ℝ) :=
  (((pairLaw m).prod angleLaw).prod
    ((uniformOn (Set.univ : Set Bool)).prod (uniformOn (Set.univ : Set Bool)))).map fun z ↦
      toUnitary (signedRotation z.1.1.1 z.1.1.2 (if z.2.1 then z.1.1.1 else z.1.1.2)
        (if z.2.2 then 1 else -1) z.1.2)

/-- The distribution of the first `k` columns of a random orthogonal matrix with distribution `μ`: the
invariant distribution on the `m × k` matrices with orthonormal columns. -/
noncomputable def frameLaw (hk : k ≤ m) (μ : Measure (unitaryGroup (Fin m) ℝ)) :
    Measure (Matrix (Fin m) (Fin k) ℝ) :=
  μ.map fun H ↦ H.1.submatrix id (Fin.castLE hk)

/-- The vectors `y₁, …, y_k` obtained from `x₁, …, x_k` by a Gram-Schmidt orthonormalization, as the
columns of an `m × k` matrix. -/
noncomputable def orthonormalized (x : Fin k → Fin m → ℝ) : Matrix (Fin m) (Fin k) ℝ :=
  Matrix.of fun a i ↦ gramSchmidtNormed ℝ (fun i ↦ WithLp.toLp 2 (x i)) i a

end Laws

end Hastings1970

-- END SHARED DEFINITIONS

namespace Hastings1970Challenge

open Finset Filter Topology MeasureTheory ProbabilityTheory Hastings1970
open scoped ENNReal NNReal

section Finite

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **Equation (6)** (pp. 99-100). For a distribution `π` with `π_i > 0`, any transition matrix `Q` and
any symmetric `s_ij`, the matrix `P` of (5) and (6) satisfies the reversibility condition (4),
`π_i p_ij = π_j p_ji`. -/
theorem equation6 {π : S → ℝ} (hπ : ∀ i, 0 < π i) {Q : Matrix S S ℝ}
    (hQ : Q ∈ Matrix.rowStochastic ℝ S) {s : S → S → ℝ} (hs : ∀ i j, s i j = s j i) (i j : S) :
    π i * transitionMatrix Q (acceptance π Q s) i j =
      π j * transitionMatrix Q (acceptance π Q s) j i := by
  sorry

/-- **The method** (pp. 99-100). If moreover `0 ≤ α_ij ≤ 1`, then `P` is a transition matrix with
stationary distribution `π`, the only stationary distribution if `P` is irreducible. -/
theorem hastings_method {π : S → ℝ} (hπ : ∀ i, 0 < π i) (hπ1 : ∑ i, π i = 1) {Q : Matrix S S ℝ}
    (hQ : Q ∈ Matrix.rowStochastic ℝ S) {s : S → S → ℝ} (hs : ∀ i j, s i j = s j i)
    (hα : ∀ i j, 0 ≤ acceptance π Q s i j ∧ acceptance π Q s i j ≤ 1) :
    transitionMatrix Q (acceptance π Q s) ∈ Matrix.rowStochastic ℝ S ∧
      Matrix.vecMul π (transitionMatrix Q (acceptance π Q s)) = π ∧
      ((transitionMatrix Q (acceptance π Q s)).IsIrreducible →
        ∀ π' : S → ℝ, (∀ i, 0 ≤ π' i) → ∑ i, π' i = 1 →
          Matrix.vecMul π' (transitionMatrix Q (acceptance π Q s)) = π' → π' = π) := by
  sorry

/-- **Metropolis's choice** (p. 100). `s_ij^(M)` is symmetric and gives `0 ≤ α_ij ≤ 1`; a proposed move
(`q_ij > 0`) is accepted with probability `min(1, r)`, `r` the test ratio. -/
theorem metropolis_choice {π : S → ℝ} (hπ : ∀ i, 0 < π i) {Q : Matrix S S ℝ}
    (hQ : Q ∈ Matrix.rowStochastic ℝ S) (i j : S) :
    metropolisS π Q i j = metropolisS π Q j i ∧
      (0 ≤ acceptance π Q (metropolisS π Q) i j ∧ acceptance π Q (metropolisS π Q) i j ≤ 1) ∧
      (0 < Q i j → acceptance π Q (metropolisS π Q) i j = min 1 (testRatio π Q i j)) := by
  sorry

/-- **Barker's choice** (p. 100). `s_ij^(B) = 1` is symmetric and gives `0 ≤ α_ij ≤ 1`; a proposed move
(`q_ij > 0`) is accepted with probability `r / (1 + r)`, `r` the test ratio. -/
theorem barker_choice {π : S → ℝ} (hπ : ∀ i, 0 < π i) {Q : Matrix S S ℝ}
    (hQ : Q ∈ Matrix.rowStochastic ℝ S) (i j : S) :
    barkerS i j = barkerS j i ∧
      (0 ≤ acceptance π Q barkerS i j ∧ acceptance π Q barkerS i j ≤ 1) ∧
      (0 < Q i j →
        acceptance π Q barkerS i j = testRatio π Q i j / (1 + testRatio π Q i j)) := by
  sorry

/-- **Moves in a fixed sequence** (p. 102). If `π P_k = π` for each of the transition matrices
`P_1, …, P_d`, then `π` is a stationary distribution of `P = P_1 ⋯ P_d`, the only one if `P` is
irreducible. The `P_k` need not satisfy the reversibility condition. -/
theorem product_method {π : S → ℝ} (hπ : (∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1)
    {Ps : List (Matrix S S ℝ)} (h : ∀ P ∈ Ps, Matrix.vecMul π P = π) :
    Matrix.vecMul π Ps.prod = π ∧
      (Ps.prod.IsIrreducible → ∀ π' : S → ℝ, (∀ i, 0 ≤ π' i) → ∑ i, π' i = 1 →
        Matrix.vecMul π' Ps.prod = π' → π' = π) := by
  sorry

variable [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- **The estimate** (p. 98). For an irreducible chain with stationary distribution `π` and any initial
distribution, `Î = ∑_{t=1}^N f(X(t)) / N` is asymptotically normally distributed and tends to
`E_π(f)` in mean square as `N → ∞`. The normal distribution of variance `0` is the constant `0`. -/
theorem estimate {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible)
    {π : S → ℝ} (hπ : (∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1) (hs : Matrix.vecMul π P = π) (f : S → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr] {μ : S → ℝ}
    {X : ℕ → Ω → S} (hX : IsMarkovChain Pr μ P X) :
    (∃ v : ℝ≥0, TendstoInDistribution
      (fun (N : ℕ) ω ↦ √N * (timeMean (fun t ω ↦ f (X t ω)) N ω - ∑ i, f i * π i))
      atTop id (fun _ ↦ Pr) (gaussianReal 0 v)) ∧
    Tendsto (fun N : ℕ ↦ ∫ ω, (timeMean (fun t ω ↦ f (X t ω)) N ω - ∑ i, f i * π i) ^ 2 ∂Pr)
      atTop (𝓝 0) := by
  sorry

/-- **Equation (7)** (p. 103). When the chain is set up with a distribution proportional to `π'` in place
of `π`, the ratio of the means of `f(X(t)) π(X(t)) / π'(X(t))` and of `π(X(t)) / π'(X(t))` tends to
`E_π(f)` in mean square; `π` and `π'` need only be known up to constants of proportionality. -/
theorem equation7 {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible)
    {π π' : S → ℝ} (hπ : ∀ i, 0 < π i) (hπ' : ∀ i, 0 < π' i) (hs : Matrix.vecMul π' P = π')
    (f : S → ℝ) {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    {μ : S → ℝ} {X : ℕ → Ω → S} (hX : IsMarkovChain Pr μ P X) :
    Tendsto (fun N : ℕ ↦ ∫ ω, (ratioEstimate π π' f X N ω - weightedMean π f) ^ 2 ∂Pr) atTop
      (𝓝 0) := by
  sorry

/-- On a finite set of states with the counting measure, the kernel of `density_method` has the
transition probabilities (5). -/
theorem completeKernel_count {Q : Matrix S S ℝ} (hQ : Q ∈ Matrix.rowStochastic ℝ S)
    {α : S → S → ℝ} (hα : ∀ i j, 0 ≤ α i j ∧ α i j ≤ 1) (i j : S) :
    completeKernel (acceptedMoves Measure.count (fun i j ↦ ENNReal.ofReal (Q i j))
        fun i j ↦ ENNReal.ofReal (α i j)) i {j} =
      ENNReal.ofReal (transitionMatrix Q α i j) := by
  sorry

end Finite

/-- **The method with densities** (pp. 100-101). For the distribution with density `p`, proposals with
density `q(x, ·)` and a symmetric `s(x, x')` with `α(x, x') ≤ 1`, the process that moves from `x` to `x'`
with probability element `q(x, x') α(x, x') dμ(x')`, and stays at `x` otherwise, is a Markov process that
satisfies the reversibility condition, so the distribution is stationary for it. -/
theorem density_method {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    {p : X → ℝ≥0∞} (hp : Measurable p) (hp' : ∀ x, p x ≠ ∞)
    {q s : X → X → ℝ≥0∞} (hq : Measurable (Function.uncurry q)) (hq' : ∀ x x', q x x' ≠ ∞)
    (hq1 : ∀ x, ∫⁻ x', q x x' ∂μ = 1) (hs : Measurable (Function.uncurry s))
    (hsymm : ∀ x x', s x x' = s x' x) (hα : ∀ x x', densityAcceptance p q s x x' ≤ 1) :
    let P := completeKernel (acceptedMoves μ q (densityAcceptance p q s))
    IsMarkovKernel P ∧ P.IsReversible (μ.withDensity p) ∧ P.Invariant (μ.withDensity p) := by
  sorry

section Orthogonal

open Matrix

variable {m : ℕ}

/-- **The factorization** (p. 106). Every orthogonal `m × m` matrix, `m ≥ 2`, is a product of matrices of
the form `E'_ij(θ)`. -/
theorem exists_eq_prod_signedRotation (hm : 2 ≤ m) {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H ∈ unitaryGroup (Fin m) ℝ) :
    ∃ l : List (Matrix (Fin m) (Fin m) ℝ),
      (∀ E ∈ l, ∃ i j r : Fin m, ∃ ε θ : ℝ, i ≠ j ∧ (r = i ∨ r = j) ∧ (ε = 1 ∨ ε = -1) ∧
        E = signedRotation i j r ε θ) ∧ H = l.prod := by
  sorry

/-- **Averages over the orthogonal group** (pp. 105-106). Let `H(t+1) = E'(t) H(t)`, with independent
random matrices `E'(t)` of the form `E'_ij(θ)` and any orthogonal matrix `H(0) = H₀`. For a continuous
`f`, `Ĵ = ∑_{t=1}^N f{H(t)} / N` tends to `J = ∫_{O(m)} f(H) {dH}` in mean square. -/
theorem orthogonal_estimate (hm : 2 ≤ m) {μ : Measure (unitaryGroup (Fin m) ℝ)}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {f : unitaryGroup (Fin m) ℝ → ℝ}
    (hf : Continuous f) {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    {E H : ℕ → Ω → unitaryGroup (Fin m) ℝ} (hE : ∀ t, HasLaw (E t) (signedRotationLaw m) Pr)
    (hind : iIndepFun E Pr) (H₀ : unitaryGroup (Fin m) ℝ) (h0 : ∀ ω, H 0 ω = H₀)
    (hH : ∀ t ω, H (t + 1) ω = E t ω * H t ω) :
    Tendsto (fun N : ℕ ↦ ∫ ω, (timeMean (fun t ω ↦ f (H t ω)) N ω - ∫ g, f g ∂μ) ^ 2 ∂Pr) atTop
      (𝓝 0) := by
  sorry

/-- **The error bound** (p. 106), corrected. The exact matrices satisfy `H(t+1) = E(t) H(t)`, with `H(0)`
and `E(t)` orthogonal, and the computed ones `H(t) + H_e(t)` and `E(t) + E_e(t)` satisfy
`H(t+1) + H_e(t+1) = (E(t) + E_e(t)) (H(t) + H_e(t)) + F(t)`. If `‖E_e(t)‖ + ‖F(t)‖ ≤ k` for all `t`, then
`‖H_e(t)‖ ≤ (1 + k)^t (1 + ‖H_e(0)‖) - 1`. The paper prints `(1 + k)^t - 1 + ‖H_e(0)‖`. -/
theorem error_bound {H He E Ee F : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (h0 : H 0 ∈ unitaryGroup (Fin m) ℝ) (hE : ∀ t, E t ∈ unitaryGroup (Fin m) ℝ)
    (hH : ∀ t, H (t + 1) = E t * H t)
    (hHe : ∀ t, H (t + 1) + He (t + 1) = (E t + Ee t) * (H t + He t) + F t)
    {k : ℝ} (hk : ∀ t, euclideanNorm (Ee t) + euclideanNorm (F t) ≤ k) (t : ℕ) :
    euclideanNorm (He t) ≤ (1 + k) ^ t * (1 + euclideanNorm (He 0)) - 1 := by
  sorry

/-- **Independent orthogonal vectors** (p. 108). A Gram-Schmidt orthonormalization of `k ≤ m` vectors of
`m` independent standard normal variates gives vectors that are orthonormal with probability one, with
a joint distribution that is unchanged by every orthogonal transformation: it is the distribution of
the first `k` columns of a random orthogonal matrix. -/
theorem gramSchmidt_method {k : ℕ} (hk : k ≤ m) {μ : Measure (unitaryGroup (Fin m) ℝ)}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {Ω : Type*} [MeasurableSpace Ω]
    {Pr : Measure Ω} [IsProbabilityMeasure Pr] {x : Fin k → Fin m → Ω → ℝ}
    (hx : ∀ i j, HasLaw (x i j) (gaussianReal 0 1) Pr)
    (hind : iIndepFun (fun (p : Fin k × Fin m) ↦ x p.1 p.2) Pr) :
    let Y : Ω → Matrix (Fin m) (Fin k) ℝ := fun ω ↦ orthonormalized fun i j ↦ x i j ω
    (∀ᵐ ω ∂Pr, (Y ω)ᵀ * Y ω = 1) ∧
      (∀ H ∈ unitaryGroup (Fin m) ℝ, (Pr.map Y).map (H * ·) = Pr.map Y) ∧
      HasLaw Y (frameLaw hk μ) Pr := by
  sorry

end Orthogonal

end Hastings1970Challenge
