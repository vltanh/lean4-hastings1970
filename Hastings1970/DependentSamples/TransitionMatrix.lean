module

public import Hastings1970.Defs
public import MarkovChains
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Section 2.2: construction of the transition matrix

From the transition matrix `Q` of an arbitrary Markov chain on a finite set of states and a
distribution `π` with `π_i > 0`, the method constructs a transition matrix `P` that satisfies the
reversibility condition (4), and so has `π` as a stationary distribution. The states `0, …, S` of the
paper are any finite type. -/

@[expose] public section

namespace Hastings1970

open Finset Filter Topology MeasureTheory

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **Equation (4)** (`eq:4`), p. 99: if `π_i p_ij = π_j p_ji` for all `i` and `j`, then
`∑_i π_i p_ij = π_j` for all `j`, so `π` is a stationary distribution of `P`. -/
theorem equation4 {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S) {π : S → ℝ}
    (hrev : ∀ i j, π i * P i j = π j * P j i) : Matrix.vecMul π P = π := by
  sorry

/-- **Irreducibility** (`2.2:irreducible`), p. 99: a transition matrix is irreducible when there is a
positive probability of going from state `i` to state `j` in some finite number of transitions, for
all pairs of states `i` and `j`. -/
theorem irreducible_iff {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S) :
    P.IsIrreducible ↔ ∀ i j, ∃ n, 0 < n ∧ 0 < (P ^ n) i j := by
  sorry

/-- **Equation (5)** (`eq:5`), p. 99: for acceptance probabilities `0 ≤ α_ij ≤ 1`, the matrix with
`p_ij = q_ij α_ij` for `i ≠ j` and `p_ii = 1 - ∑_{j ≠ i} p_ij` is a transition matrix. -/
theorem equation5 {Q : Matrix S S ℝ} (hQ : Q ∈ Matrix.rowStochastic ℝ S) {α : S → S → ℝ}
    (hα : ∀ i j, 0 ≤ α i j ∧ α i j ≤ 1) :
    transitionMatrix Q α ∈ Matrix.rowStochastic ℝ S := by
  sorry

/-- **Equation (6)** (`eq:6`), pp. 99-100: with `α_ij = s_ij / (1 + (π_i q_ij) / (π_j q_ji))`, where
`s_ij` is a symmetric function of `i` and `j`, `π_i p_ij = π_j p_ji` for all `i` and `j`. -/
theorem equation6 {π : S → ℝ} (hπ : ∀ i, 0 < π i) {Q : Matrix S S ℝ}
    (hQ : Q ∈ Matrix.rowStochastic ℝ S) {s : S → S → ℝ} (hs : ∀ i j, s i j = s j i) (i j : S) :
    π i * transitionMatrix Q (acceptance π Q s) i j =
      π j * transitionMatrix Q (acceptance π Q s) j i := by
  sorry

/-- **The method** (`2.2:method`), pp. 99-100: with `s_ij` symmetric and chosen so that
`0 ≤ α_ij ≤ 1`, the matrix `P` of (5) and (6) is a transition matrix with stationary distribution `π`,
and `π` is its only stationary distribution when `P` is irreducible. -/
theorem hastings_method {π : S → ℝ} (hπ : ∀ i, 0 < π i) (hπ1 : ∑ i, π i = 1) {Q : Matrix S S ℝ}
    (hQ : Q ∈ Matrix.rowStochastic ℝ S) {s : S → S → ℝ} (hs : ∀ i j, s i j = s j i)
    (hα : ∀ i j, 0 ≤ acceptance π Q s i j ∧ acceptance π Q s i j ≤ 1) :
    transitionMatrix Q (acceptance π Q s) ∈ Matrix.rowStochastic ℝ S ∧
      Matrix.vecMul π (transitionMatrix Q (acceptance π Q s)) = π ∧
      ((transitionMatrix Q (acceptance π Q s)).IsIrreducible →
        ∀ π' : S → ℝ, (∀ i, 0 ≤ π' i) → ∑ i, π' i = 1 →
          Matrix.vecMul π' (transitionMatrix Q (acceptance π Q s)) = π' → π' = π) := by
  sorry

/-- **Simulation** (`2.2:simulation`), p. 100. At each time `t`: (i) assume that `X(t) = i` and select
a state `J(t) = j` using the distribution given by the `i`th row of `Q`; (ii) take `X(t+1) = j` with
probability `α_ij` and `X(t+1) = i` with probability `1 - α_ij`. The process `X` is then a Markov chain
with transition matrix `P`. The hypothesis `hstep` states the two steps given the path so far. -/
theorem simulation {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {Pr : Measure Ω} [IsProbabilityMeasure Pr] {Q : Matrix S S ℝ}
    (hQ : Q ∈ Matrix.rowStochastic ℝ S) {α : S → S → ℝ} (hα : ∀ i j, 0 ≤ α i j ∧ α i j ≤ 1)
    {μ : S → ℝ} (hμ : ∀ i, 0 ≤ μ i) {X J : ℕ → Ω → S} (hX : ∀ t, Measurable (X t))
    (hJ : ∀ t, Measurable (J t)) (h0 : ∀ i, Pr {ω | X 0 ω = i} = ENNReal.ofReal (μ i))
    (hstep : ∀ (t : ℕ) (x : Fin (t + 1) → S) (j k : S),
      Pr {ω | (∀ u : Fin (t + 1), X u ω = x u) ∧ J t ω = j ∧ X (t + 1) ω = k} =
        Pr {ω | ∀ u : Fin (t + 1), X u ω = x u} *
          ENNReal.ofReal (Q (x (Fin.last t)) j *
            ((if k = j then α (x (Fin.last t)) j else 0) +
              if k = x (Fin.last t) then 1 - α (x (Fin.last t)) j else 0))) :
    IsMarkovChain Pr μ (transitionMatrix Q α) X := by
  sorry

section Choices

variable {π : S → ℝ} {Q : Matrix S S ℝ}

/-- **Metropolis's choice** (`2.2:metropolis`), p. 100: `s_ij^(M)` is symmetric, `0 ≤ α_ij ≤ 1`, and for
a proposed move (`q_ij > 0`) the acceptance probability is `min(1, r)` for the test ratio `r`. -/
theorem metropolis_choice (hπ : ∀ i, 0 < π i) (hQ : Q ∈ Matrix.rowStochastic ℝ S) (i j : S) :
    metropolisS π Q i j = metropolisS π Q j i ∧
      (0 ≤ acceptance π Q (metropolisS π Q) i j ∧ acceptance π Q (metropolisS π Q) i j ≤ 1) ∧
      (0 < Q i j → acceptance π Q (metropolisS π Q) i j = min 1 (testRatio π Q i j)) := by
  sorry

/-- **Barker's choice** (`2.2:barker`), p. 100: `s_ij^(B) = 1` is symmetric, `0 ≤ α_ij ≤ 1`, and for a
proposed move (`q_ij > 0`) the acceptance probability is `r / (1 + r)` for the test ratio `r`. -/
theorem barker_choice (hπ : ∀ i, 0 < π i) (hQ : Q ∈ Matrix.rowStochastic ℝ S) (i j : S) :
    barkerS i j = barkerS j i ∧
      (0 ≤ acceptance π Q barkerS i j ∧ acceptance π Q barkerS i j ≤ 1) ∧
      (0 < Q i j →
        acceptance π Q barkerS i j = testRatio π Q i j / (1 + testRatio π Q i j)) := by
  sorry

/-- **Symmetric `Q`, Metropolis's method** (`2.2:metropolis-symmetric`), p. 100: when `q_ij = q_ji`,
`α_ij^(M)` is `1` if `π_j / π_i ≥ 1` and `π_j / π_i` if `π_j / π_i < 1`. -/
theorem metropolis_symmetric (hπ : ∀ i, 0 < π i) {i j : S} (hq : Q i j = Q j i)
    (hij : 0 < Q i j) :
    acceptance π Q (metropolisS π Q) i j = if 1 ≤ π j / π i then 1 else π j / π i := by
  sorry

/-- **Symmetric `Q`, Barker's method** (`2.2:barker-symmetric`), p. 100: when `q_ij = q_ji`,
`α_ij^(B) = π_j / (π_i + π_j)`. -/
theorem barker_symmetric (hπ : ∀ i, 0 < π i) {i j : S} (hq : Q i j = Q j i) (hij : 0 < Q i j) :
    acceptance π Q barkerS i j = π j / (π i + π j) := by
  sorry

/-- **Equally probable states** (`2.2:equal`), p. 100: when `q_ij = q_ji` and `π_j = π_i`, the move is
made with probability `1` with Metropolis's method and with probability `1/2` with Barker's. -/
theorem acceptance_equal (hπ : ∀ i, 0 < π i) {i j : S} (hq : Q i j = Q j i) (hij : 0 < Q i j)
    (hπij : π j = π i) :
    acceptance π Q (metropolisS π Q) i j = 1 ∧ acceptance π Q barkerS i j = 1 / 2 := by
  sorry

/-- **The general choice** (`2.2:g`), p. 100: `s_ij = g[min{(π_i q_ij)/(π_j q_ji), (π_j q_ji)/(π_i q_ij)}]`,
where `0 ≤ g(x) ≤ 1 + x` for `0 ≤ x ≤ 1` and `g` may itself be symmetric in `i` and `j`, is symmetric
and gives `0 ≤ α_ij ≤ 1`. -/
theorem general_choice (hπ : ∀ i, 0 < π i) (hQ : Q ∈ Matrix.rowStochastic ℝ S)
    {g : S → S → ℝ → ℝ} (hgs : ∀ i j x, g i j x = g j i x)
    (hg : ∀ i j x, 0 ≤ x → x ≤ 1 → 0 ≤ g i j x ∧ g i j x ≤ 1 + x) (i j : S) :
    let s : S → S → ℝ := fun i j ↦
      g i j (min ((π i * Q i j) / (π j * Q j i)) ((π j * Q j i) / (π i * Q i j)))
    s i j = s j i ∧ 0 ≤ acceptance π Q s i j ∧ acceptance π Q s i j ≤ 1 := by
  sorry

/-- The function `g(x) = 1 + 2 (x / 2)^γ` of Section 2.2. -/
noncomputable def gGamma (γ x : ℝ) : ℝ := 1 + 2 * (x / 2) ^ γ

/-- **The example of `g`** (`2.2:gamma`), p. 100: for a constant `γ ≥ 1`, `g(x) = 1 + 2 (x/2)^γ`
satisfies `0 ≤ g(x) ≤ 1 + x` for `0 ≤ x ≤ 1`. -/
theorem gGamma_bounds {γ : ℝ} (hγ : 1 ≤ γ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    0 ≤ gGamma γ x ∧ gGamma γ x ≤ 1 + x := by
  sorry

/-- **`γ = 1`** (`2.2:gamma-one`), p. 100: `g(x) = 1 + 2 (x/2)^γ` with `γ = 1` gives `s_ij^(M)`, for
every pair of states with a proposed move between them. -/
theorem gGamma_one (hπ : ∀ i, 0 < π i) (hQ : Q ∈ Matrix.rowStochastic ℝ S) (i j : S) :
    gGamma 1 (min ((π i * Q i j) / (π j * Q j i)) ((π j * Q j i) / (π i * Q i j))) =
      metropolisS π Q i j := by
  sorry

/-- **`γ = ∞`** (`2.2:gamma-infinity`), p. 100: as `γ → ∞`, `g(x) = 1 + 2 (x/2)^γ` tends to
`1 = s_ij^(B)` for `0 ≤ x ≤ 1`. -/
theorem gGamma_infinity {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (i j : S) :
    Tendsto (fun γ ↦ gGamma γ x) atTop (𝓝 (barkerS i j)) := by
  sorry

/-- **Only the test ratio enters** (`2.2:testratio`), p. 100: for the choices of `s_ij` considered,
the acceptance probability of a proposed move is a function of the test ratio alone, given the pair of
states when `g` depends on it. -/
theorem acceptance_testRatio (hπ : ∀ i, 0 < π i) (hQ : Q ∈ Matrix.rowStochastic ℝ S)
    {π' : S → ℝ} (hπ' : ∀ i, 0 < π' i) {Q' : Matrix S S ℝ} (hQ' : Q' ∈ Matrix.rowStochastic ℝ S)
    (g : S → S → ℝ → ℝ) {i j : S} (hij : 0 < Q i j) (hij' : 0 < Q' i j)
    (h : testRatio π Q i j = testRatio π' Q' i j) :
    acceptance π Q (fun i j ↦
        g i j (min ((π i * Q i j) / (π j * Q j i)) ((π j * Q j i) / (π i * Q i j)))) i j =
      acceptance π' Q' (fun i j ↦
        g i j (min ((π' i * Q' i j) / (π' j * Q' j i)) ((π' j * Q' j i) / (π' i * Q' i j)))) i j := by
  sorry

end Choices

/-- The rejection rate of a realization `x_0, …, x_N` (Section 2.2): the proportion of the times `t` for
which `X(t+1) = X(t)`. -/
noncomputable def rejectionRate {N : ℕ} (x : Fin (N + 1) → S) : ℝ :=
  (#{t : Fin N | x t.succ = x t.castSucc} : ℝ) / N

/-- **Rejection near a mode** (`2.2:rejection`), p. 100: with Metropolis's method and a symmetric `Q`,
if `π_j / π_i ≤ ε` for every state `j ≠ i` that `Q` proposes from `i`, then `X(t+1) = i` has probability
at least `1 - ε` given `X(t) = i`. -/
theorem rejection_near_mode {π : S → ℝ} (hπ : ∀ i, 0 < π i) {Q : Matrix S S ℝ}
    (hQ : Q ∈ Matrix.rowStochastic ℝ S) (hsymm : ∀ i j, Q i j = Q j i) {i : S} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ j, j ≠ i → 0 < Q i j → π j / π i ≤ ε) :
    1 - ε ≤ transitionMatrix Q (acceptance π Q (metropolisS π Q)) i i := by
  sorry

/-- **Proportionality** (`1:ratios`), p. 98, and Section 2.5, p. 103: the matrix `P` depends on `π`
only through the ratios `π_j / π_i`, so `π` need only be known up to a constant of proportionality. -/
theorem transitionMatrix_smul {π : S → ℝ} (hπ : ∀ i, 0 < π i) (Q : Matrix S S ℝ)
    (g : S → S → ℝ → ℝ) {c : ℝ} (hc : 0 < c) :
    let s : (S → ℝ) → S → S → ℝ := fun π i j ↦
      g i j (min ((π i * Q i j) / (π j * Q j i)) ((π j * Q j i) / (π i * Q i j)))
    transitionMatrix Q (acceptance (c • π) Q (s (c • π))) =
      transitionMatrix Q (acceptance π Q (s π)) := by
  sorry

/-- **Conditional distributions** (`1:conditional`), p. 98: they need no special treatment, since the
test ratio of two states of `A` is the same for `π` as for `π` conditioned on `A`. -/
theorem testRatio_conditional {π : S → ℝ} (hπ : ∀ i, 0 < π i) (Q : Matrix S S ℝ) {A : Finset S}
    {i j : S} (hi : i ∈ A) (hj : j ∈ A) :
    testRatio (fun k ↦ if k ∈ A then π k / ∑ l ∈ A, π l else 0) Q i j = testRatio π Q i j := by
  sorry

end Hastings1970
