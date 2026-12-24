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
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.UniformOn

/-! # The definitions of the Challenge

The definitions that the Challenge states its theorems with, between the markers of
`scripts/sync_challenge_defs.py`, which copies them word for word into the Challenge,
`palomar/Hastings1970/Challenge.lean`. This module imports exactly what the Challenge imports, all
of it from Mathlib. -/

@[expose] public section

-- BEGIN SHARED DEFINITIONS

namespace Hastings1970

open Finset InnerProductSpace MeasureTheory ProbabilityTheory
open scoped ENNReal

section Finite

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The test ratio `(π_j q_ji) / (π_i q_ij)` of a move from `i` to `j` (Section 2.2). When
`q_ij = 0` the move is never proposed, and the value is `0`. -/
noncomputable def testRatio (π : S → ℝ) (Q : Matrix S S ℝ) (i j : S) : ℝ :=
  (π j * Q j i) / (π i * Q i j)

/-- Equation (6): the acceptance probability `α_ij = s_ij / (1 + (π_i q_ij) / (π_j q_ji))`. When
`q_ji = 0 < q_ij` the ratio in the denominator is infinite, so `α_ij = 0`; when both are `0` the
move is never proposed, and the value does not matter. -/
noncomputable def acceptance (π : S → ℝ) (Q : Matrix S S ℝ) (s : S → S → ℝ) (i j : S) : ℝ :=
  if Q j i = 0 then 0 else s i j / (1 + (π i * Q i j) / (π j * Q j i))

/-- Equation (5): the matrix `P` with `p_ij = q_ij α_ij` for `i ≠ j` and
`p_ii = 1 - ∑_{j ≠ i} p_ij`. -/
noncomputable def transitionMatrix (Q : Matrix S S ℝ) (α : S → S → ℝ) : Matrix S S ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1 - ∑ k ∈ univ.erase i, Q i k * α i k else Q i j * α i j

/-- Metropolis's choice of `s_ij` (Section 2.2): `1 + (π_i q_ij) / (π_j q_ji)` when the test ratio
is at least one, and `1 + (π_j q_ji) / (π_i q_ij)` otherwise. -/
noncomputable def metropolisS (π : S → ℝ) (Q : Matrix S S ℝ) (i j : S) : ℝ :=
  if 1 ≤ testRatio π Q i j then 1 + (π i * Q i j) / (π j * Q j i)
  else 1 + (π j * Q j i) / (π i * Q i j)

/-- Barker's choice of `s_ij` (Section 2.2): `s_ij = 1`. -/
def barkerS (_ _ : S) : ℝ := 1

/-- The process `X` on the probability space `(Ω, Pr)` is a Markov chain with initial distribution
`μ` and transition matrix `P`: the weights `μ(i)` are nonnegative, and `X` follows the path `x_0, …,
x_N` with probability `μ(x_0) p(x_0, x_1) ⋯ p(x_{N-1}, x_N)`. For `N = 0` this says that `X(0) = i`
has probability `μ(i)`, so the weights add up to one. -/
structure IsMarkovChain {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S] (Pr : Measure Ω)
    (μ : S → ℝ) (P : Matrix S S ℝ) (X : ℕ → Ω → S) : Prop where
  /-- The weights of the initial distribution are nonnegative. -/
  nonneg : ∀ i, 0 ≤ μ i
  /-- The states `X(t)` are random variables. -/
  measurable : ∀ t, Measurable (X t)
  /-- The probability of a path is `μ(x_0) p(x_0, x_1) ⋯ p(x_{N-1}, x_N)`. -/
  path : ∀ (N : ℕ) (x : Fin (N + 1) → S), Pr {ω | ∀ t : Fin (N + 1), X t ω = x t} =
    ENNReal.ofReal (μ (x 0) * ∏ t : Fin N, P (x t.castSucc) (x t.succ))

end Finite

/-- The mean `(Y(1) + ⋯ + Y(N)) / N` of a process (Section 2.1). The estimate `Î` of `E_π(f)` is the
mean of the process `f(X(t))`. -/
noncomputable def timeMean {Ω : Type*} (Y : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  (∑ t ∈ Icc 1 N, Y t ω) / N

/-- The mean `Ȳ_i` of the block `i` of `K` consecutive observations; the blocks are numbered from
`0`, so that the block `i` has the observations `Y(iK + 1), …, Y(iK + K)`. -/
noncomputable def blockMean {Ω : Type*} (Y : ℕ → Ω → ℝ) (K i : ℕ) (ω : Ω) : ℝ :=
  (∑ t ∈ Icc 1 K, Y (i * K + t) ω) / K

/-- The estimate (3), `s_ȲZ̄ = ∑_{i=1}^L (Ȳ_i - Ȳ) (Z̄_i - Z̄) / (L (L - 1))`, from `L` blocks of
`K` consecutive observations. For `Z = Y` it is the estimate (2), `s²_Ȳ`. -/
noncomputable def blockCovariance {Ω : Type*} (Y Z : ℕ → Ω → ℝ) (K L : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ range L, (blockMean Y K i ω - timeMean Y (L * K) ω) *
    (blockMean Z K i ω - timeMean Z (L * K) ω)) / (L * (L - 1))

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

/-- Equation (6) for densities: `α(x, x') = s(x, x') / (1 + {π(x) q(x, x')} / {π(x') q(x', x)})`.
When both products are zero, `0 / 0 = 0` and `α = s`; such a move is never proposed, or starts from
a state of density zero. When both are infinite, `∞ / ∞ = 0` and `α = s` as well. -/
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

/-- The matrix `E'_ij(θ)` (Section 3): `E_ij(θ)` with its row `r` multiplied by `ε`, where `r` is
`i` or `j` and `ε` is `1` or `-1`. -/
noncomputable def signedRotation (i j r : Fin m) (ε θ : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun a b ↦ (if a = r then ε else 1) * rotation i j θ a b

/-- The Euclidean norm `‖A‖ = (∑ᵢⱼ |a_ij|²)^{1/2}` of a matrix (Section 3). -/
noncomputable def euclideanNorm {𝕜 : Type*} [RCLike 𝕜] (A : Matrix (Fin m) (Fin m) 𝕜) : ℝ :=
  √(∑ i, ∑ j, ‖A i j‖ ^ 2)

end Rotations

section Laws

open Matrix

variable {m k : ℕ}

/-- A unitary matrix as an element of the group. It is used for the matrices `E_ij(θ)`, `E'_ij(θ)`
and `U'_ij(θ, φ)` with `i ≠ j`, which are unitary; the value for other matrices is irrelevant. -/
noncomputable def toUnitary {𝕜 : Type*} [RCLike 𝕜] (A : Matrix (Fin m) (Fin m) 𝕜) :
    unitaryGroup (Fin m) 𝕜 :=
  open scoped Classical in if h : A ∈ unitaryGroup (Fin m) 𝕜 then ⟨A, h⟩ else 1

/-- The uniform distribution on `[0, 2π]`. -/
noncomputable def angleLaw : Measure ℝ := volume[|Set.Icc 0 (2 * Real.pi)]

/-- The distribution of a pair `(i, j)` selected at random from `{1, …, m}` with `i ≠ j`. -/
noncomputable def pairLaw (m : ℕ) : Measure (Fin m × Fin m) :=
  uniformOn {p : Fin m × Fin m | p.1 ≠ p.2}

/-- The distribution of `E'_ij(θ)`: `(i, j)` selected at random with `i ≠ j`, `θ` from the uniform
distribution on `[0, 2π]`, the row `r` one of `i` and `j`, each with probability `1/2`, and the sign
`1` or `-1`, each with probability `1/2`, all independent. -/
noncomputable def signedRotationLaw (m : ℕ) : Measure (unitaryGroup (Fin m) ℝ) :=
  (((pairLaw m).prod angleLaw).prod
    ((uniformOn (Set.univ : Set Bool)).prod (uniformOn (Set.univ : Set Bool)))).map fun z ↦
      toUnitary (signedRotation z.1.1.1 z.1.1.2 (if z.2.1 then z.1.1.1 else z.1.1.2)
        (if z.2.2 then 1 else -1) z.1.2)

/-- The distribution of the first `k` columns of a random orthogonal matrix with distribution `μ`.
When `μ` is the invariant measure, this is the invariant distribution on the `m × k` matrices with
orthonormal columns. -/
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
