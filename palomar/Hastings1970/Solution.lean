module

public import Hastings1970.DependentSamples.Formulation
public import Hastings1970.DependentSamples.GeneralStates
public import Hastings1970.DependentSamples.ImportanceSampling
public import Hastings1970.DependentSamples.Multidimensional
public import Hastings1970.DependentSamples.TransitionMatrix
public import Hastings1970.DependentSamples.VarianceEstimates
public import Hastings1970.OrthogonalMatrices.Averages
public import Hastings1970.OrthogonalMatrices.IndependentSamples
public import Hastings1970.OrthogonalMatrices.Rotations
public import Hastings1970.OrthogonalMatrices.Stability

/-! # Hastings 1970: the proofs of the statements of record

Each theorem of `Hastings1970.Challenge`, word for word, with its proof from the paper's library.
The two modules have the same definitions, those of `Hastings1970.Defs`. -/

@[expose] public section

namespace Hastings1970Challenge

open Finset Filter Topology MeasureTheory ProbabilityTheory Hastings1970
open scoped ENNReal NNReal

universe u

section Finite

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **Equation (6)** (pp. 99-100). For a distribution `π` with `π_i > 0`, any transition matrix `Q`
and any symmetric `s_ij`, the matrix `P` of (5) and (6) satisfies the balance identity (4),
`π_i p_ij = π_j p_ji`. It is a transition matrix when `0 ≤ α_ij ≤ 1` (`hastings_method`); for other
`s_ij` it can have negative elements. -/
theorem equation6 {π : S → ℝ} (hπ : ∀ i, 0 < π i) {Q : Matrix S S ℝ}
    (hQ : Q ∈ Matrix.rowStochastic ℝ S) {s : S → S → ℝ} (hs : ∀ i j, s i j = s j i) (i j : S) :
    π i * transitionMatrix Q (acceptance π Q s) i j =
      π j * transitionMatrix Q (acceptance π Q s) j i :=
  Hastings1970.equation6 hπ hQ hs i j

/-- **The method** (pp. 99-100). If moreover `0 ≤ α_ij ≤ 1`, then `P` is a transition matrix with
stationary distribution `π`, the only stationary distribution if `P` is irreducible. -/
theorem hastings_method {π : S → ℝ} (hπ : ∀ i, 0 < π i) (hπ1 : ∑ i, π i = 1) {Q : Matrix S S ℝ}
    (hQ : Q ∈ Matrix.rowStochastic ℝ S) {s : S → S → ℝ} (hs : ∀ i j, s i j = s j i)
    (hα : ∀ i j, 0 ≤ acceptance π Q s i j ∧ acceptance π Q s i j ≤ 1) :
    transitionMatrix Q (acceptance π Q s) ∈ Matrix.rowStochastic ℝ S ∧
      Matrix.vecMul π (transitionMatrix Q (acceptance π Q s)) = π ∧
      ((transitionMatrix Q (acceptance π Q s)).IsIrreducible →
        ∀ π' : S → ℝ, (∀ i, 0 ≤ π' i) → ∑ i, π' i = 1 →
          Matrix.vecMul π' (transitionMatrix Q (acceptance π Q s)) = π' → π' = π) :=
  Hastings1970.hastings_method hπ hπ1 hQ hs hα

/-- **Metropolis's choice** (p. 100). `s_ij^(M)` is symmetric and gives `0 ≤ α_ij ≤ 1`; a proposed
move (`q_ij > 0`) is accepted with probability `min(1, r)`, `r` the test ratio. -/
theorem metropolis_choice {π : S → ℝ} (hπ : ∀ i, 0 < π i) {Q : Matrix S S ℝ}
    (hQ : Q ∈ Matrix.rowStochastic ℝ S) (i j : S) :
    metropolisS π Q i j = metropolisS π Q j i ∧
      (0 ≤ acceptance π Q (metropolisS π Q) i j ∧ acceptance π Q (metropolisS π Q) i j ≤ 1) ∧
      (0 < Q i j → acceptance π Q (metropolisS π Q) i j = min 1 (testRatio π Q i j)) :=
  Hastings1970.metropolis_choice hπ hQ i j

/-- **Barker's choice** (p. 100). `s_ij^(B) = 1` is symmetric and gives `0 ≤ α_ij ≤ 1`; a proposed
move (`q_ij > 0`) is accepted with probability `r / (1 + r)`, `r` the test ratio. -/
theorem barker_choice {π : S → ℝ} (hπ : ∀ i, 0 < π i) {Q : Matrix S S ℝ}
    (hQ : Q ∈ Matrix.rowStochastic ℝ S) (i j : S) :
    barkerS i j = barkerS j i ∧
      (0 ≤ acceptance π Q barkerS i j ∧ acceptance π Q barkerS i j ≤ 1) ∧
      (0 < Q i j →
        acceptance π Q barkerS i j = testRatio π Q i j / (1 + testRatio π Q i j)) :=
  Hastings1970.barker_choice hπ hQ i j

/-- **Moves in a fixed sequence** (p. 102). If `π P_k = π` for each of the transition matrices `P_1,
…, P_d`, then `π` is a stationary distribution of `P = P_1 ⋯ P_d`, the only one if `P` is
irreducible. The `P_k` need not satisfy the reversibility condition. The statement holds for any
matrices with `π P_k = π`. -/
theorem product_method {π : S → ℝ} (hπ : (∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1)
    {Ps : List (Matrix S S ℝ)} (h : ∀ P ∈ Ps, Matrix.vecMul π P = π) :
    Matrix.vecMul π Ps.prod = π ∧
      (Ps.prod.IsIrreducible → ∀ π' : S → ℝ, (∀ i, 0 ≤ π' i) → ∑ i, π' i = 1 →
        Matrix.vecMul π' Ps.prod = π' → π' = π) :=
  ⟨product_stationary h, fun hirr _ h0 h1 hs ↦ product_unique h hπ hirr ⟨h0, h1⟩ hs⟩

variable [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- **The estimate** (p. 98). For an irreducible chain with stationary distribution `π` and any
initial distribution, `Î = ∑_{t=1}^N f(X(t)) / N` is asymptotically normally distributed and tends
to `E_π(f)` in mean square as `N → ∞`. The variance `v` of the limit is the limit of `N var(Î)`, and
does not depend on the initial distribution. It may be zero, as for a constant `f`; the limit is
then the constant zero. -/
theorem estimate {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible)
    {π : S → ℝ} (hπ : (∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1) (hs : Matrix.vecMul π P = π) (f : S → ℝ) :
    ∃ v : ℝ≥0, ∀ {Ω : Type u} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
      {μ : S → ℝ} {X : ℕ → Ω → S}, IsMarkovChain Pr μ P X →
        Tendsto (fun N : ℕ ↦ N * Var[timeMean (fun t ω ↦ f (X t ω)) N; Pr]) atTop (𝓝 v) ∧
        TendstoInDistribution
          (fun (N : ℕ) ω ↦ √N * (timeMean (fun t ω ↦ f (X t ω)) N ω - ∑ i, f i * π i))
          atTop id (fun _ ↦ Pr) (gaussianReal 0 v) ∧
        Tendsto (fun N : ℕ ↦ ∫ ω, (timeMean (fun t ω ↦ f (X t ω)) N ω - ∑ i, f i * π i) ^ 2 ∂Pr)
          atTop (𝓝 0) :=
  Hastings1970.estimate hP hirr ⟨hπ.1, hπ.2, hs⟩ f

/-- **Equations (2) and (3)** (p. 99). For functions `f` and `h` of the states of an irreducible
chain with any initial distribution, `s_ȲZ̄` estimates `cov(Ȳ, Z̄)`, and for `h = f`, `s²_Ȳ`
estimates `var(Ȳ)`: `N cov(Ȳ, Z̄)` has a limit as `N → ∞`, and with `L ≥ 2` blocks of `K → ∞`
observations, `N = LK`, `N E(s_ȲZ̄)` has the same limit. -/
theorem equation3 {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible)
    {π : S → ℝ} (hπ : (∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1) (hs : Matrix.vecMul π P = π) (f h : S → ℝ) :
    ∃ c : ℝ, ∀ (Ω : Type u) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
      (μ : S → ℝ) (X : ℕ → Ω → S), IsMarkovChain Pr μ P X →
        Tendsto (fun N : ℕ ↦ (N : ℝ) *
          cov[timeMean (fun t ω ↦ f (X t ω)) N, timeMean (fun t ω ↦ h (X t ω)) N; Pr])
          atTop (𝓝 c) ∧
        ∀ L : ℕ, 2 ≤ L → Tendsto (fun K : ℕ ↦ (L * K : ℝ) *
          ∫ ω, blockCovariance (fun t ω ↦ f (X t ω)) (fun t ω ↦ h (X t ω)) K L ω ∂Pr)
          atTop (𝓝 c) :=
  Hastings1970.chain_blockCovariance hP hirr ⟨hπ.1, hπ.2, hs⟩ f h

/-- **Equation (7)** (p. 103). When the chain is set up with a distribution proportional to `π'` in
place of `π`, the ratio of the means of `f(X(t)) π(X(t)) / π'(X(t))` and of `π(X(t)) / π'(X(t))`
tends to `E_π(f)` in mean square; `π` and `π'` need only be known up to constants of
proportionality. -/
theorem equation7 {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible)
    {π π' : S → ℝ} (hπ : ∀ i, 0 < π i) (hπ' : ∀ i, 0 < π' i) (hs : Matrix.vecMul π' P = π')
    (f : S → ℝ) {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    {μ : S → ℝ} {X : ℕ → Ω → S} (hX : IsMarkovChain Pr μ P X) :
    Tendsto (fun N : ℕ ↦ ∫ ω, (ratioEstimate π π' f X N ω - weightedMean π f) ^ 2 ∂Pr) atTop
      (𝓝 0) :=
  Hastings1970.equation7 hP hirr hπ hπ' hs f hX

/-- On a finite set of states with the counting measure, the kernel of `density_method` has the
transition probabilities (5). -/
theorem completeKernel_count {Q : Matrix S S ℝ} (hQ : Q ∈ Matrix.rowStochastic ℝ S)
    {α : S → S → ℝ} (hα : ∀ i j, 0 ≤ α i j ∧ α i j ≤ 1) (i j : S) :
    completeKernel (acceptedMoves Measure.count (fun i j ↦ ENNReal.ofReal (Q i j))
        fun i j ↦ ENNReal.ofReal (α i j)) i {j} =
      ENNReal.ofReal (transitionMatrix Q α i j) :=
  Hastings1970.completeKernel_count hQ hα i j

end Finite

/-- **The method with densities** (pp. 100-101). For the distribution with density `p`, proposals
with density `q(x, ·)` and a symmetric `s(x, x')` with `α(x, x') ≤ 1` for every `x` and almost every
`x'`, the process that moves from `x` to `x'` with probability element `q(x, x') α(x, x') dμ(x')`,
and stays at `x` otherwise, is a Markov process that satisfies the reversibility condition, so the
distribution is stationary for it. The measure `μ` is σ-finite. The density `p` is finite almost
everywhere, as every probability density is, and both densities may be infinite on sets of measure
zero. -/
theorem density_method {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    {p : X → ℝ≥0∞} (hp : Measurable p) (hp' : ∀ᵐ x ∂μ, p x ≠ ∞)
    {q s : X → X → ℝ≥0∞} (hq : Measurable (Function.uncurry q))
    (hq1 : ∀ x, ∫⁻ x', q x x' ∂μ = 1) (hs : Measurable (Function.uncurry s))
    (hsymm : ∀ x x', s x x' = s x' x) (hα : ∀ x, ∀ᵐ x' ∂μ, densityAcceptance p q s x x' ≤ 1) :
    let P := completeKernel (acceptedMoves μ q (densityAcceptance p q s))
    IsMarkovKernel P ∧ P.IsReversible (μ.withDensity p) ∧ P.Invariant (μ.withDensity p) :=
  Hastings1970.density_method hp hp' hq hq1 hs hsymm hα

section Orthogonal

open Matrix

variable {m : ℕ}

/-- **The factorization** (p. 106). Every orthogonal `m × m` matrix, `m ≥ 2`, is a product of
matrices of the form `E'_ij(θ)`. -/
theorem exists_eq_prod_signedRotation (hm : 2 ≤ m) {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H ∈ unitaryGroup (Fin m) ℝ) :
    ∃ l : List (Matrix (Fin m) (Fin m) ℝ),
      (∀ E ∈ l, ∃ i j r : Fin m, ∃ ε θ : ℝ, i ≠ j ∧ (r = i ∨ r = j) ∧ (ε = 1 ∨ ε = -1) ∧
        E = signedRotation i j r ε θ) ∧ H = l.prod :=
  Hastings1970.exists_eq_prod_signedRotation hm hH

/-- **Averages over the orthogonal group** (pp. 105-106). Let `H(t+1) = E'(t) H(t)`, with
independent random matrices `E'(t)` of the form `E'_ij(θ)` and any orthogonal matrix `H(0) = H₀`.
For a continuous `f`, `Ĵ = ∑_{t=1}^N f{H(t)} / N` tends to `J = ∫_{O(m)} f(H) {dH}` in mean square.
The paper puts no condition on `f`. -/
theorem orthogonal_estimate (hm : 2 ≤ m) {μ : Measure (unitaryGroup (Fin m) ℝ)}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {f : unitaryGroup (Fin m) ℝ → ℝ}
    (hf : Continuous f) {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    {E H : ℕ → Ω → unitaryGroup (Fin m) ℝ} (hE : ∀ t, HasLaw (E t) (signedRotationLaw m) Pr)
    (hind : iIndepFun E Pr) (H₀ : unitaryGroup (Fin m) ℝ) (h0 : ∀ ω, H 0 ω = H₀)
    (hH : ∀ t ω, H (t + 1) ω = E t ω * H t ω) :
    Tendsto (fun N : ℕ ↦ ∫ ω, (timeMean (fun t ω ↦ f (H t ω)) N ω - ∫ g, f g ∂μ) ^ 2 ∂Pr) atTop
      (𝓝 0) :=
  Hastings1970.orthogonal_estimate hm hf hE hind H₀ h0 hH

/-- **The error bound** (p. 106), corrected. The exact matrices satisfy `H(t+1) = E(t) H(t)`, with
`H(0)` and `E(t)` orthogonal, and the computed ones `H(t) + H_e(t)` and `E(t) + E_e(t)` satisfy
`H(t+1) + H_e(t+1) = (E(t) + E_e(t)) (H(t) + H_e(t)) + F(t)`. If `‖E_e(t)‖ + ‖F(t)‖ ≤ k` for all
`t`, then `‖H_e(t)‖ ≤ (1 + k)^t (1 + ‖H_e(0)‖) - 1`. The paper prints `(1 + k)^t - 1 + ‖H_e(0)‖`,
and `E_c(t)` for `E_e(t)` in the condition on `k`. -/
theorem error_bound {H He E Ee F : ℕ → Matrix (Fin m) (Fin m) ℝ}
    (h0 : H 0 ∈ unitaryGroup (Fin m) ℝ) (hE : ∀ t, E t ∈ unitaryGroup (Fin m) ℝ)
    (hH : ∀ t, H (t + 1) = E t * H t)
    (hHe : ∀ t, H (t + 1) + He (t + 1) = (E t + Ee t) * (H t + He t) + F t)
    {k : ℝ} (hk : ∀ t, euclideanNorm (Ee t) + euclideanNorm (F t) ≤ k) (t : ℕ) :
    euclideanNorm (He t) ≤ (1 + k) ^ t * (1 + euclideanNorm (He 0)) - 1 :=
  Hastings1970.error_bound ⟨h0, hE, hH, hHe⟩ hk t

/-- **Independent orthogonal vectors** (p. 108). A Gram-Schmidt orthonormalization of `k ≤ m`
vectors of `m` independent standard normal variates gives vectors that are orthonormal with
probability one, with a joint distribution that is unchanged by every orthogonal transformation: it
is the distribution of the first `k` columns of a random orthogonal matrix with distribution `{dH}`.
-/
theorem gramSchmidt_method {k : ℕ} (hk : k ≤ m) {μ : Measure (unitaryGroup (Fin m) ℝ)}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {Ω : Type*} [MeasurableSpace Ω]
    {Pr : Measure Ω} [IsProbabilityMeasure Pr] {x : Fin k → Fin m → Ω → ℝ}
    (hx : ∀ i j, HasLaw (x i j) (gaussianReal 0 1) Pr)
    (hind : iIndepFun (fun (p : Fin k × Fin m) ↦ x p.1 p.2) Pr) :
    let Y : Ω → Matrix (Fin m) (Fin k) ℝ := fun ω ↦ orthonormalized fun i j ↦ x i j ω
    (∀ᵐ ω ∂Pr, (Y ω)ᵀ * Y ω = 1) ∧
      (∀ H ∈ unitaryGroup (Fin m) ℝ, (Pr.map Y).map (H * ·) = Pr.map Y) ∧
      HasLaw Y (frameLaw hk μ) Pr :=
  Hastings1970.gramSchmidt_method hk hx hind

end Orthogonal

end Hastings1970Challenge
