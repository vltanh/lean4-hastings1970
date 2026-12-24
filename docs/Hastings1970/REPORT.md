# Audit of the paper and the formalization

Paper: W. K. Hastings, *Monte Carlo sampling methods using Markov chains and their applications*,
Biometrika 57 (1970), 97–109, <https://doi.org/10.1093/biomet/57.1.97>. The audit was made against
the scan of the journal's pages; there is no TeX source. Page numbers are the journal's. The paper
numbers seven equations and has no numbered theorem, so the claims of its text have labels of this
formalization, `section:keyword` (Section 8).

Status of the formalization:

- Every claim of the paper that has a precise statement is stated and proved, in Section 8 with its
  Lean name.
- The results that the paper takes from Bartlett, Chung, Handscomb, Hannan, and Hansen, Hurwitz and
  Madow are proved too (Section 2). Nothing is assumed.
- The claims that are false as printed are proved in the closest correct form: the asymptotic
  stationarity of every irreducible chain (E1) and the bound on the rounding error of the rotations (E4),
  each with a counterexample to the printed claim in Lean, the average over `O(m)` when `|H| = 1` (E3), a
  misprinted factor (E5), the permutation matrices (E6) and the method on groups (E7).
- `lake build` succeeds. The only `sorry`s are those of the Challenge, by design, and there is no
  `axiom`. [`scripts/Audit.lean`](../../scripts/Audit.lean) checks that every declaration depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext),
  [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound). Comparator accepts the Solution against the Challenge.
- The paper gives short arguments or none. Where it gives one, the formal proof follows it, except at the
  steps listed in Section 7.

## 1. Summary

| Kind | Findings |
| --- | --- |
| Errors | An irreducible chain need not be asymptotically stationary (E1). With the restriction `\|H\| = 1`, the estimate `Ĵ` tends to the average over the matrices with determinant `1`, not over `O(m)` (E3). The bound of the accumulated error is not the solution of its difference equation, and can fail when `H(0)` has an error (E4). The sine rows of the initial matrix have the factor `√(2/π)` for `√(2/m)` (E5). The rotation by `π/2` gives permutation matrices only up to signs (E6) |
| Gaps | The ratio in equation (6) has a zero denominator when `q_ji = 0` (E2). The passage from probabilities to densities is not justified, nor is the convergence of the averages on infinite sample spaces, the orthogonal group among them: the theorem of p. 98 is for finite chains (Sections 7 and 9) |
| Missing hypotheses | On a group, for the test ratio to be `p(g')/p(g)`, the distribution of `h` has to be unchanged by `h ↦ h⁻¹` (E7). The walks by rotations need `m ≥ 2`. Conditions on `q(x)` and on the errors `y_i` that the paper leaves implicit (Section 4) |
| Redundant hypotheses | Hypotheses of the paper's setting that single claims do not need (Section 5) |
| Use of cited results | Each is used correctly (Section 2) |
| Misprints | E8 |

With the convention of E2, none of the errors affects the method, equations (1) to (7), or the conclusions
of the examples.

## 2. Results from prior work and how the paper uses them

### Proved in `External/`

| Result | Where the paper uses it | Source | Theorem in `External/` | Argument |
| --- | --- | --- | --- | --- |
| The mean of `f(X(t))` along a finite irreducible chain is asymptotically normal | p. 98 | Chung 1960, p. 99 | [`External.Chung1960.tendstoInDistribution_timeMean`](../../Hastings1970/External/Chung1960/Limits.lean#L57) | the Poisson equation writes the sum as a martingale and a bounded term; the characteristic function of the martingale, step by step (package `MarkovChains`) |
| It tends to `E_π(f)` in mean square | p. 98 | Chung 1960, p. 99 | [`External.Chung1960.tendsto_meanSquare_timeMean`](../../Hastings1970/External/Chung1960/Limits.lean#L91) | the same decomposition, and the orthogonality of the increments |
| `var(Ȳ) = (σ²/N) ∑_{\|j\|<N} (1 - \|j\|/N) ρ_j` for a stationary process | p. 98 | Bartlett 1966, p. 284 | [`External.Bartlett1966.variance_timeMean`](../../Hastings1970/External/Bartlett1966/MeanVariance.lean#L111) | counting the pairs of times at each lag |
| `var(Ȳ) ≃ 2π g(0) / N`, `g` the spectral density function | p. 99 | Bartlett 1966, p. 284 | [`External.Bartlett1966.tendsto_variance_timeMean`](../../Hastings1970/External/Bartlett1966/MeanVariance.lean#L233), [`External.Bartlett1966.exists_isSpectralDensity`](../../Hastings1970/External/Bartlett1966/MeanVariance.lean#L310) | the Fejér kernel is an approximate identity at frequency zero; the series of cosines for absolutely summable correlations |
| Estimate (1) of `var(Ȳ)` when the correlations are negligible from the lag `j₀` on | p. 99 | Hannan 1957, after Jowett 1955 | [`External.Hannan1957.integral_varianceEstimate`](../../Hastings1970/External/Hannan1957/VarianceEstimate.lean#L143), [`External.Hannan1957.integral_varianceEstimate_eq`](../../Hastings1970/External/Hannan1957/VarianceEstimate.lean#L81) | the mean of each term; the second theorem gives the bias when the correlations do not vanish |
| A chain that is cyclic inside sets of equally probable states, and reversible between them, has the stationary distribution `π`, and is not reversible when a cycle of more than two states is followed with positive probability | p. 101 | Handscomb 1962 | [`External.Handscomb1962.IsCyclicInSubsets.vecMul_eq`](../../Hastings1970/External/Handscomb1962/Irreversible.lean#L60), [`External.Handscomb1962.IsCyclicInSubsets.not_reversible`](../../Hastings1970/External/Handscomb1962/Irreversible.lean#L82) | the balance of the transitions into a state |
| The variance of a ratio of two means | p. 103 | Hansen, Hurwitz and Madow 1953, p. 164 | [`External.HansenHurwitzMadow1953.tendsto_variance_ratio`](../../Hastings1970/External/HansenHurwitzMadow1953/RatioVariance.lean#L66) | the ratio is linearized at the means, and the remainder is bounded with fourth moments |

Hansen, Hurwitz and Madow could be read. Their page 164 gives the formula as an approximation "provided
large enough samples are used", with no bound of the error; the formal statement is a limit, with the
moments that the approximation needs. Bartlett, Chung, Handscomb, Hannan and Jowett could not be read.
Their results are stated as Hastings states them, and the arguments in the table are not claimed to be
theirs.

Von Neumann's method for `cos θ` and `sin θ` (p. 107), which the paper describes without a reference, is
proved in the paper's library ([`vonNeumann_method`](../../Hastings1970/OrthogonalMatrices/VonNeumann.lean#L309)): it gives the cosine and the sine of a uniform
angle, and it ends with probability one.

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| An irreducible transition matrix has one stationary distribution | p. 98 | [`unique_stationary`](../../Hastings1970/DependentSamples/Formulation.lean#L108), from the package `MarkovChains` |
| The invariant measure on the orthogonal and the unitary groups exists and is unique | p. 105 | Mathlib's Haar measure; [`Hastings1970.Basic.MeasureTheory.UnitaryGroup`](../../Hastings1970/Basic/MeasureTheory/UnitaryGroup.lean) has the topology of the groups |
| The averages along a chain on the orthogonal group converge | p. 106 | [`tendsto_meanSquare_leftWalk`](../../Hastings1970/Basic/Probability/GroupWalk.lean#L611), for a random walk on any compact group whose steps generate it: the mean ergodic theorem for the averages of the transition operator on continuous functions |
| The sum of squares about the mean of a normal sample has the chi-squared distribution on `L - 1` degrees of freedom | p. 99 | [`blockVariance_chiSquared`](../../Hastings1970/DependentSamples/VarianceEstimates.lean#L435), by an orthogonal transformation |

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| Chung 1960 | p. 98 | correct: both facts hold for every finite irreducible chain, periodic ones included, and every initial distribution. The limit may be degenerate, as for a constant `f` |
| Bartlett 1966 | pp. 98–99 | correct for a stationary process. The step from the chain to a stationary process fails for periodic chains (E1), but the variance of the limit does not depend on the initial distribution for any irreducible chain ([`asymptotic_variance_initial`](../../Hastings1970/DependentSamples/Formulation.lean#L327)) |
| Hannan 1957 | p. 99 | correct: when the correlations vanish from the lag `j₀` on, the mean of (1) is `var(Ȳ)` |
| Handscomb 1962 | p. 101 | correct as described: `πP = π` without reversibility |
| Hansen, Hurwitz and Madow 1953 | p. 103 | correct, as a limit for large `N` |

The other citations give context: applications, reviews, and work that uses or extends the methods.

## 3. Errors and gaps in the paper

### E1. Section 2.1, p. 98: asymptotic stationarity

"In order to estimate the variance of `Î`, we observe that the process `X(t)` is asymptotically
stationary and hence so is the process `Y(t) = f{X(t)}`." The chain is only assumed irreducible. The
chain on two states that changes its state at every step is irreducible, and from a fixed initial state
the distribution of `X(t)` has no limit ([`not_asymptotically_stationary`](../../Hastings1970/DependentSamples/Formulation.lean#L246)). The method of the paper
produces this chain: with `π_0 = π_1 = 1/2`, `q_01 = q_10 = 1` and Metropolis's choice, every move is
accepted. The random interchanges of p. 107 also have period two, since each changes the parity of the
permutation.

The claim holds for aperiodic chains ([`asymptotically_stationary`](../../Hastings1970/DependentSamples/Formulation.lean#L152)), and for every irreducible chain in
the sense of averages over time ([`asymptotically_stationary_mean`](../../Hastings1970/DependentSamples/Formulation.lean#L214)). The conclusion that the paper draws
is true for every irreducible chain: the limit of `N var(Î)` exists and does not depend on the initial
distribution ([`asymptotic_variance_initial`](../../Hastings1970/DependentSamples/Formulation.lean#L327)).

### E2. Section 2.2, p. 99: the ratio in equation (6)

`Q` is the transition matrix of an arbitrary chain, so `q_ji` may be zero while `q_ij > 0`. Then the
ratio `(π_i q_ij) / (π_j q_ji)` in (6) is not defined. Reading it as infinite gives `α_ij = 0`: a move
that cannot be reversed is never accepted. With this reading `P` satisfies the balance identity (4)
for every `Q` ([`equation6`](../../Hastings1970/DependentSamples/TransitionMatrix.lean#L77)), and the formalization defines [`acceptance`](../../palomar/Hastings1970/Challenge.lean#L98) so.

### E3. Section 3, pp. 105–106: the average that `Ĵ` estimates when `|H| = 1`

The paper first takes orthogonal matrices with `|H| = 1` and the factors `E_ij(θ)`, which have
determinant `1`, and says that `Ĵ` estimates `J = ∫_{O(m)} f(H) {dH}`, "where `O(m)` denotes the group of
orthogonal matrices". The determinant of `H(t)` never changes, so `Ĵ` tends to the average of `f` over the
matrices with determinant `1` ([`special_estimate`](../../Hastings1970/OrthogonalMatrices/Averages.lean#L1102)). For `f(H) = |H|` and `|H_0| = 1` the estimate is always
`1`, and `J = 0`. The estimate is right as printed with the factors `E'_ij(θ)`, which the paper introduces
next to "remove the restriction that `|H| = 1`" ([`orthogonal_estimate`](../../Hastings1970/OrthogonalMatrices/Averages.lean#L1025)).

### E4. Section 3, p. 106: the bound of the accumulated error

The paper derives `‖H_e(t+1)‖ ≤ (1 + k) ‖H_e(t)‖ + k`, takes `U_t`, "the solution of the difference
equation `U_{t+1} = (1 + k) U_t + k` with `U_0 = ‖H_e(0)‖`", and arrives "at the bound"
`‖H_e(t)‖ ≤ (1 + k)^t - 1 + ‖H_e(0)‖`. The solution is `U_t = (1 + k)^t (1 + ‖H_e(0)‖) - 1`, larger by
`((1 + k)^t - 1) ‖H_e(0)‖` ([`difference_equation`](../../Hastings1970/OrthogonalMatrices/Stability.lean#L116)).

The printed bound is false ([`printed_error_bound_false`](../../Hastings1970/OrthogonalMatrices/Stability.lean#L170)): it fails at `t = 1` when `H(0) = E(0) = I`,
`F(0) = 0`, the errors `H_e(0)` and `E_e(0)` are positive multiples of `I`, and `k = ‖E_e(0)‖`. It holds when
`H_e(0) = 0` ([`error_bound_exact_start`](../../Hastings1970/OrthogonalMatrices/Stability.lean#L159)), and also when `k = 0`, where the two bounds are equal. The
correct bound is [`error_bound`](../../Hastings1970/OrthogonalMatrices/Stability.lean#L129). The conclusion of the paper, that the accumulated error may be neglected
unless `k` or `t` is large, stands.

### E5. Section 3, p. 107: the initial matrix of Example 4

The rows `s = m/2 + 2, …, m` are printed as `h_sj = √(2/π) sin{(j - 1)(s - m/2 - 1) 2π/m}`. The rows of
an orthogonal matrix have norm one, which needs `√(2/m)`, the factor of the cosine rows. With it the
matrix is orthogonal for every even `m` ([`initialEven_mem`](../../Hastings1970/OrthogonalMatrices/InitialMatrix.lean#L252)). For odd `m` the paper says that "a similar
choice" may be made; [`initialOdd_mem`](../../Hastings1970/OrthogonalMatrices/InitialMatrix.lean#L294) gives one, the constant row with the pairs of rows of cosines and
sines.

### E6. Section 3, p. 107: random permutation matrices

"To generate random permutation matrices we set `θ = ½π`." The matrix `E_ij(π/2)` has the elements `1`
and `-1` in the places `(i, j)` and `(j, i)`, so it is a permutation matrix with one sign changed, and
the products are permutation matrices up to signs ([`rotation_pi_div_two`](../../Hastings1970/OrthogonalMatrices/Rotations.lean#L575)). Without the signs, each step is
the interchange of `i` and `j`, the method that the paper gives next for permutations
([`permutation_estimate`](../../Hastings1970/OrthogonalMatrices/Averages.lean#L1169)).

### E7. Section 3, p. 107: sampling from a distribution on a group

For `g' = hg` with `h` "chosen from some distribution on `G`", the paper says that "the ratio
corresponding to `π_j/π_i`" is `p{g'(t)}/p{g(t)}`, and does not mention the other factor `q_ji/q_ij` of the
test ratio. The factor is `1` when the proposals are symmetric, that is, when the distribution of `h` is
unchanged by `h ↦ h⁻¹`. Otherwise the method with the ratio `p{g'(t)}/p{g(t)}` alone can miss the
distribution: on the group of three elements with `h = 1` at every
step, `p = (1, 2, 3)/6` and the acceptance probability `min{1, p(g')/p(g)}`, the state `1` is entered from
`0` with probability `1/6` and left for `2` with probability `1/3`, so `p` is not stationary. The condition
is in [`group_method`](../../Hastings1970/OrthogonalMatrices/Averages.lean#L738) and [`marginal_method`](../../Hastings1970/OrthogonalMatrices/Averages.lean#L772). The random rotations of the paper satisfy it
([`isInvInvariant_laws`](../../Hastings1970/OrthogonalMatrices/Averages.lean#L848)).

### E8. Misprints

- p. 100: the values of `x` on the computer are `x_0, …, x_s`, for `x_S`.
- p. 101: `1/√1000 = 0.0316…` is printed `0.031`; rounded, it is `0.032`.
- p. 102: "Let the transition matrix when co-ordinate `k` is to be moved by `P_k`", for "be `P_k`";
  `0 ≤ x_i ≤ … ≤ x_d` for `0 ≤ x_1 ≤ … ≤ x_d`, in the density of the order statistics.
- p. 103: `var(Z)` for `var(Z̄)`, and `s_Z̄` for `s²_Z̄`, in the variance of a ratio; "unnecssary".
- p. 106: the estimate of `J` is printed `J`, for `Ĵ`; the condition on `k` has `E_c(t)` for `E_e(t)`,
  and the induction `‖H_c(t)‖ ≤ U_t` for `‖H_e(t)‖ ≤ U_t`.
- p. 107: `U'_ij(θ, φ)` is defined by its own `i`th row, for that of `U_ij(θ, φ)`.
- References: Chung's book is *Markov Chains with Stationary Transition Probabilities*, printed "Markov
  Processes …"; the paper of Metropolis et al. is "Equation of State …", printed "Equations …".

### The numbers of Example 4

The paper reports `Ĵ = 3.5` with standard deviation `1.5` for `m = 50`, `N = 1000` and `H(0) = I`, and
`0.96` with standard deviation `0.03` for the matrix of E5, where `J = 1`. The mean of `f{H(t)}` is known
exactly ([`example4_mean`](../../Hastings1970/OrthogonalMatrices/InitialMatrix.lean#L70)), and it gives the mean of `Ĵ`: about `3.35` from `H(0) = I`, and about `0.996`
from the matrix of E5 with the factor `√(2/m)`. The two estimates of the paper are within two of
its standard deviations of these means.

## 4. Missing hypotheses

| Where | Missing hypothesis | Counterexample without it | In the formalization |
| --- | --- | --- | --- |
| p. 97, `Ĵ₂` | `q(x) > 0` wherever `f(x) p(x) ≠ 0` | `q` concentrated where `f = 0`: the estimate is `0` | [`importance_sampling`](../../Hastings1970/Introduction.lean#L154) |
| p. 98, asymptotic stationarity | the chain is aperiodic | the chain of two states that always changes (E1) | [`asymptotically_stationary`](../../Hastings1970/DependentSamples/Formulation.lean#L152) |
| p. 104, errors in the factors | `1 + y_i ≥ 0`, and `p_i (1 + y_i)` is a density | implied by "sampling from some distribution" (p. 104) | [`factor_errors`](../../Hastings1970/DependentSamples/AssessmentOfError.lean#L24) |
| pp. 105–107, the walks by rotations and by interchanges | `m ≥ 2` | `m = 1` and `H = (-1)`: there is no pair `i ≠ j` to select | [`exists_eq_prod_signedRotation`](../../Hastings1970/OrthogonalMatrices/Rotations.lean#L314), [`orthogonal_estimate`](../../Hastings1970/OrthogonalMatrices/Averages.lean#L1025), [`unitary_estimate`](../../Hastings1970/OrthogonalMatrices/Averages.lean#L1156), [`permutation_estimate`](../../Hastings1970/OrthogonalMatrices/Averages.lean#L1169) and the others on these walks |
| p. 107, groups | the distribution of `h` is unchanged by `h ↦ h⁻¹` | the group of three elements (E7) | [`group_method`](../../Hastings1970/OrthogonalMatrices/Averages.lean#L738), [`marginal_method`](../../Hastings1970/OrthogonalMatrices/Averages.lean#L772) |

## 5. Redundant hypotheses

The paper fixes its setting once (a transition matrix `Q`, a distribution with `π_i > 0`, normalized
densities). These claims need less of it, and the library's statements leave it out.

| Result | Hypothesis that is not needed | Lean |
| --- | --- | --- |
| Metropolis's and Barker's choices depend only on the test ratio, p. 100 | `Q` is a transition matrix | [`acceptance_testRatio`](../../Hastings1970/DependentSamples/TransitionMatrix.lean#L373) |
| `P` depends on `π` only up to a constant factor, p. 98 | `π_i > 0` | [`transitionMatrix_smul`](../../Hastings1970/DependentSamples/TransitionMatrix.lean#L499) |
| `π P_1 ⋯ P_d = π`, p. 102 | the `P_k` are transition matrices | [`product_stationary`](../../Hastings1970/DependentSamples/Multidimensional.lean#L29) |
| The process observed at the times `0, d, …`, p. 102 | a normalized initial distribution | [`observed_process`](../../Hastings1970/DependentSamples/Multidimensional.lean#L188) |
| The identity for `E_π(f)`, and a denominator replaced by `1`, p. 103 | `π_i > 0`; only `π'_i > 0` is used | [`weightedMean_ratio`](../../Hastings1970/DependentSamples/ImportanceSampling.lean#L45), [`denominator_one`](../../Hastings1970/DependentSamples/ImportanceSampling.lean#L194) |
| The method with densities, pp. 100–101 | the target density is normalized; it has to be finite almost everywhere | [`density_method`](../../Hastings1970/DependentSamples/GeneralStates.lean#L147) |
| Example 3, p. 102 | the density is normalized | [`example3`](../../Hastings1970/DependentSamples/OrderedDomain.lean#L374) |
| `E'_ij(θ)` is orthogonal with determinant `±1`, p. 106 | the row that is multiplied by `±1` is `i` or `j` | [`signedRotation_mem`](../../Hastings1970/OrthogonalMatrices/Rotations.lean#L108) |
| Importance sampling with independent samples, p. 97 | `q ≥ 0` where `f p = 0` | [`importance_sampling`](../../Hastings1970/Introduction.lean#L154) |

## 6. How the formalization reads the paper

- **Chains.** The states are any finite type, for the states `0, 1, …, S`. Example 1, whose states are
  `0, 1, 2, …`, is stated with a kernel on the natural numbers. A process is a Markov chain when the
  weights of its initial distribution are nonnegative and each path has the product
  of the initial probability and the transition probabilities ([`IsMarkovChain`](../../palomar/Hastings1970/Challenge.lean#L120)); [`transition_probability`](../../Hastings1970/DependentSamples/Formulation.lean#L68)
  gives the conditional probabilities of the paper. The weights are then the probabilities of the states
  at time `0` ([`IsMarkovChain.measureReal_zero`](../../Hastings1970/DependentSamples/Formulation.lean#L28)) and add up to one ([`IsMarkovChain.sum_eq_one`](../../Hastings1970/DependentSamples/Formulation.lean#L61)). The times of the estimates are `1, …, N`.
- **Asymptotic statements.** "Asymptotically normally distributed" is convergence in distribution of
  `√N (Î - I)` to a normal law with a variance `v ≥ 0`, which is the limit of `N var(Î)`. An approximate
  equality of variances, `≃`, is the equality of the limits of `N` times both sides.
- **The estimates of variances.** That `s²_Ȳ` and `s_ȲZ̄` estimate `var(Ȳ)` and `cov(Ȳ, Z̄)` means that,
  for a fixed number `L ≥ 2` of blocks and `K → ∞`, `N` times the mean of the estimate has the limit of `N`
  times the variance or the covariance. It is stated for stationary processes ([`equation2`](../../Hastings1970/DependentSamples/VarianceEstimates.lean#L581), [`equation3`](../../Hastings1970/DependentSamples/VarianceEstimates.lean#L512)),
  and for the chain from any initial distribution ([`chain_blockCovariance`](../../Hastings1970/DependentSamples/VarianceEstimates.lean#L326)). That `s²_Ȳ` has "the
  stability of a chi-squared distribution on `L - 1` degrees of freedom" is the convergence in
  distribution of `(L - 1) s²_Ȳ / (v / N)` to it, `v > 0` the limit of `N var(Ȳ)`
  ([`blockVariance_chiSquared`](../../Hastings1970/DependentSamples/VarianceEstimates.lean#L435)).
- **Spectral density.** `g` is an even integrable function on `[-π, π]` with the autocovariances
  `γ_j = ∫_{-π}^{π} cos(jω) g(ω) dω`, and it is continuous at zero where `var(Ȳ) ≃ 2π g(0) / N` is stated.
  It exists for an aperiodic chain ([`chain_spectral`](../../Hastings1970/DependentSamples/VarianceEstimates.lean#L291)); a periodic one need not have it.
- **General sample spaces.** The paper passes from a computer's finite set of values to densities by
  cells `δμ(x)` that cancel in the ratio ([`ratio_cells`](../../Hastings1970/DependentSamples/GeneralStates.lean#L24)). The formal statements are for a σ-finite
  measure `μ` and Markov kernels ([`density_method`](../../Hastings1970/DependentSamples/GeneralStates.lean#L147)), and [`completeKernel_count`](../../Hastings1970/DependentSamples/GeneralStates.lean#L241) says that on a finite set
  with the counting measure the kernel has the transition probabilities (5). A density is a function with
  values in `[0, ∞]`. The target density is finite almost everywhere, as every probability density is,
  and the target and the proposal densities may be infinite on sets of measure zero. The acceptance
  probability `α(x, x')` is at most `1` for every `x` and almost every `x'`, as the paper asks of `α_ij`;
  this holds for Metropolis's and Barker's choices, whatever the densities. The moves of
  one co-ordinate (Example 3) and the method on groups are stated for densities that are finite at every
  point.
- **The balance identity and the chain.** For any symmetric `s_ij` the matrix `P` of (5) and (6) satisfies
  `π_i p_ij = π_j p_ji` ([`equation6`](../../Hastings1970/DependentSamples/TransitionMatrix.lean#L77)). It is a transition matrix, and `π` its stationary
  distribution, when the `α_ij` are probabilities ([`hastings_method`](../../Hastings1970/DependentSamples/TransitionMatrix.lean#L93)), as the paper asks of
  `s_ij`. With two equally probable states, proposals that always change state and `s_ij = 3`, (6) gives
  `α_01 = 3/2`, and `P` has the element `-1/2`.
- **Example 3.** The domain is `0 ≤ x_1 ≤ … ≤ x_d`, and the proposals for each co-ordinate are the
  uniform distributions of the paper. Points where an interval of proposals has length zero have
  probability zero.
- **Rotations.** The orthogonal group is Mathlib's `Matrix.unitaryGroup` over `ℝ`, `{dH}` its invariant
  probability measure. `E_ij(θ)` with a pair `(i, j)` selected at random and `θ` uniform on `[0, 2π]` is a
  random element of the group ([`rotationLaw`](../../Hastings1970/OrthogonalMatrices/Averages.lean#L226), [`signedRotationLaw`](../../palomar/Hastings1970/Challenge.lean#L229), [`phasedRotationLaw`](../../Hastings1970/OrthogonalMatrices/Averages.lean#L231)).
- **Moves that are always accepted.** With the invariant measure as the target, [`always_accepted`](../../Hastings1970/OrthogonalMatrices/Averages.lean#L711) has the
  acceptance and the stationarity for any distribution of the factor, and the reversibility condition when
  this distribution is unchanged by inversion, as it is for the rotations of the paper.
- **Irreducibility on a group.** The orthogonal group is infinite, and no single matrix need be reached with
  positive probability. The chain is irreducible in the sense that it reaches every nonempty open set of
  matrices from every matrix with positive probability ([`orthogonal_irreducible`](../../Hastings1970/OrthogonalMatrices/Averages.lean#L1008), [`unitary_irreducible`](../../Hastings1970/OrthogonalMatrices/Averages.lean#L1142)).
- **Numerical stability.** The theorems on the error of the computed matrices are stated for orthogonal and
  for unitary matrices alike, with the norm `(∑ |a_ij|²)^{1/2}`; the paper says that the second case
  "requires only minor modifications" (p. 107).
- **The function `f`.** On a finite set of states `f` is any function. The averages over the orthogonal and
  the unitary groups are stated for a continuous `f`; the paper puts no condition on it.
- **Operations.** The operation counts are those of explicit algorithms, written with a counter of the
  arithmetic operations and of the square roots. A rotation of an `m × k` matrix takes `6k` operations;
  the Gram-Schmidt method takes `k` square roots and `2mk² + mk - k(k + 1)/2` operations, which the paper
  gives as approximately `2mk²`.
- **Handscomb's chain.** "Transitions amongst states within such a subset are made in a cyclic fashion"
  is read as follows: each state of a subset moves to the next one in a cyclic order, with a
  probability that depends only on the subset
  ([`External.Handscomb1962.IsCyclicInSubsets`](../../Hastings1970/External/Handscomb1962/Irreversible.lean#L26)).

## 7. Departures from the paper's proofs

The formal proofs follow the arguments that the paper gives, except in the places below. In each the
reason is a step of the paper that is not justified, or that has no meaning for the objects concerned.

| Result | The paper's argument | The formal proof | Reason |
| --- | --- | --- | --- |
| The method with densities, pp. 100–101: [`density_method`](../../Hastings1970/DependentSamples/GeneralStates.lean#L147) | the densities may be used for the probabilities, because the cells `δμ` of a discrete approximation cancel in the ratio, "ignoring the underlying approximation" | the cancellation is proved ([`ratio_cells`](../../Hastings1970/DependentSamples/GeneralStates.lean#L24)). The reversibility condition is proved for the continuous distributions, as the symmetry of `p(x) q(x, x') α(x, x')` and an exchange of the order of integration | the error of the approximation is not bounded, so the argument has a gap. Moreover, a process that keeps its state with positive probability has no transition density `p(x, x')` with respect to a continuous `μ` |
| Example 3, p. 102: [`example3`](../../Hastings1970/DependentSamples/OrderedDomain.lean#L374) | the test ratios of Metropolis's method with densities | the reversibility condition for the moves of one co-ordinate, by the same symmetry, integrated over the other co-ordinates | a move of one co-ordinate has no density with respect to the volume of the whole space |
| The averages over the orthogonal and the unitary groups, pp. 105–107: [`orthogonal_estimate`](../../Hastings1970/OrthogonalMatrices/Averages.lean#L1025), [`special_estimate`](../../Hastings1970/OrthogonalMatrices/Averages.lean#L1102), [`unitary_estimate`](../../Hastings1970/OrthogonalMatrices/Averages.lean#L1156), [`frame_estimate`](../../Hastings1970/OrthogonalMatrices/Averages.lean#L1311) | the invariance of `{dH}`, the factorization, and the theorem of Section 2.1 | the invariance and the factorization as in the paper; the convergence of the averages from [`tendsto_meanSquare_leftWalk`](../../Hastings1970/Basic/Probability/GroupWalk.lean#L611), for random walks on compact groups | the theorem of Section 2.1 is for a finite set of states |

These statements differ from the printed ones:

| Result | Difference | Why |
| --- | --- | --- |
| [`asymptotically_stationary`](../../Hastings1970/DependentSamples/Formulation.lean#L152), [`chain_spectral`](../../Hastings1970/DependentSamples/VarianceEstimates.lean#L291) | the chain is aperiodic | E1; a periodic chain need not have a spectral density function |
| [`equation6`](../../Hastings1970/DependentSamples/TransitionMatrix.lean#L77) | `α_ij = 0` when `q_ji = 0` | E2 |
| [`special_estimate`](../../Hastings1970/OrthogonalMatrices/Averages.lean#L1102) | the average is over the matrices with determinant `1` | E3 |
| [`error_bound`](../../Hastings1970/OrthogonalMatrices/Stability.lean#L129) | the solution of the difference equation, for the printed bound | E4 |
| [`initialEven_mem`](../../Hastings1970/OrthogonalMatrices/InitialMatrix.lean#L252) | `√(2/m)` for `√(2/π)` | E5 |
| [`rotation_pi_div_two`](../../Hastings1970/OrthogonalMatrices/Rotations.lean#L575) | permutation matrices up to signs | E6 |
| [`group_method`](../../Hastings1970/OrthogonalMatrices/Averages.lean#L738), [`marginal_method`](../../Hastings1970/OrthogonalMatrices/Averages.lean#L772) | the distribution of `h` is unchanged by inversion | E7 |
| [`exists_eq_prod_signedRotation`](../../Hastings1970/OrthogonalMatrices/Rotations.lean#L314) and the theorems on the walks | `m ≥ 2` | Section 4 |
| [`orthogonal_irreducible`](../../Hastings1970/OrthogonalMatrices/Averages.lean#L1008), [`unitary_irreducible`](../../Hastings1970/OrthogonalMatrices/Averages.lean#L1142) | nonempty open sets take the place of the second state in the condition of p. 99 | the angles have a continuous distribution, so a single matrix is reached with probability zero |
| [`orthogonal_estimate`](../../Hastings1970/OrthogonalMatrices/Averages.lean#L1025), [`special_estimate`](../../Hastings1970/OrthogonalMatrices/Averages.lean#L1102), [`unitary_estimate`](../../Hastings1970/OrthogonalMatrices/Averages.lean#L1156), [`frame_estimate`](../../Hastings1970/OrthogonalMatrices/Averages.lean#L1311) | `f` is continuous | the paper puts no condition on `f`; the convergence in mean square is proved for continuous functions |
| [`example1`](../../Hastings1970/DependentSamples/ElementaryExamples.lean#L266) | Metropolis's choice of `s_ij` | the paper gives `Q` and the ratios, and does not name the choice |
| [`independent_observations`](../../Hastings1970/DependentSamples/ElementaryExamples.lean#L371) | `1/√1000` is between `0.0316` and `0.0317` | E8 |
| [`realization_density`](../../Hastings1970/DependentSamples/AssessmentOfError.lean#L60) | the realization `x_0, …, x_N` has dimension `(N + 1)d` | the paper has "a single realization of length `N`" and the dimension `Nd` |
| [`gammaOrderDensity`](../../Hastings1970/DependentSamples/OrderedDomain.lean#L405), [`ratio_variance`](../../Hastings1970/DependentSamples/ImportanceSampling.lean#L239), [`ratio_variance_estimate`](../../Hastings1970/DependentSamples/ImportanceSampling.lean#L535), [`step_error`](../../Hastings1970/OrthogonalMatrices/Stability.lean#L87), [`phasedRotation_mem`](../../Hastings1970/OrthogonalMatrices/Rotations.lean#L497) | the misprints of E8 are corrected | E8 |

Many claims come without an argument, or with "it is easy to see". The arguments that the formalization
supplies for the longer ones are these:

| Claim | Argument |
| --- | --- |
| The estimate (2) is stable as a chi-squared variable, p. 99: [`blockVariance_chiSquared`](../../Hastings1970/DependentSamples/VarianceEstimates.lean#L435) | the means of the blocks are jointly asymptotically normal and independent; an orthogonal transformation takes the deviations from their mean to `L - 1` coordinates |
| Averages over all times, p. 102: [`all_times`](../../Hastings1970/DependentSamples/Multidimensional.lean#L398) | the pairs of the time modulo `d` and the state form an irreducible chain, periodic for `d ≥ 2`, to which the theorem of Section 2.1 applies |
| Random permutations, p. 107: [`permutation_estimate`](../../Hastings1970/OrthogonalMatrices/Averages.lean#L1169) | the interchanges generate the permutations; the finite case of the theorem on random walks |
| Von Neumann's method, p. 107: [`vonNeumann_method`](../../Hastings1970/OrthogonalMatrices/VonNeumann.lean#L309) | polar co-ordinates in the quarter of the disc, and the doubling of the angle |
| The Gram-Schmidt method, p. 108: [`gramSchmidt_method`](../../Hastings1970/OrthogonalMatrices/IndependentSamples.lean#L205) | the normal distribution is unchanged by orthogonal transformations, which commute with the orthonormalization; the invariance determines the distribution ([`frameLaw_unique`](../../Hastings1970/OrthogonalMatrices/Averages.lean#L1268)) |

## 8. What each result depends on

Every claim with the label that its docstring carries, the Lean theorem, and the cited results that its
proof uses, from the output of [`scripts/Audit.lean`](../../scripts/Audit.lean). All depend only on the three standard axioms. The
route check ([`scripts/route_check.py`](../../scripts/route_check.py)) compares the results that each proof uses with those that the
paper's argument uses ([`docs/Hastings1970/paper_routes.tsv`](paper_routes.tsv)); the differences are recorded with their
reasons in [`docs/Hastings1970/route_differences.tsv`](route_differences.tsv).

<!-- table -->
**Section 1, pp. 97–98**

| Claim | Lean | Results from prior work used |
| --- | --- | --- |
| `1:factorize` | [`factorization`](../../Hastings1970/Introduction.lean#L55) |  |
| `1:direct` | [`direct_sampling`](../../Hastings1970/Introduction.lean#L132) |  |
| `1:importance` | [`importance_sampling`](../../Hastings1970/Introduction.lean#L154) |  |
| `1:event` | [`event_weights`](../../Hastings1970/Introduction.lean#L183) |  |
| `1:simulation` | [`simulation_condition`](../../Hastings1970/Introduction.lean#L200) |  |
| `1:ratios` | [`transitionMatrix_smul`](../../Hastings1970/DependentSamples/TransitionMatrix.lean#L499) |  |
| `1:conditional` | [`testRatio_conditional`](../../Hastings1970/DependentSamples/TransitionMatrix.lean#L513) |  |

**Section 2.1, pp. 98–99**

| Claim | Lean | Results from prior work used |
| --- | --- | --- |
| `2.1:transition` | [`transition_probability`](../../Hastings1970/DependentSamples/Formulation.lean#L68) |  |
| `2.1:unique` | [`unique_stationary`](../../Hastings1970/DependentSamples/Formulation.lean#L108) |  |
| `2.1:clt` | [`External.Chung1960.tendstoInDistribution_timeMean`](../../Hastings1970/External/Chung1960/Limits.lean#L57) |  |
| `2.1:meansquare` | [`External.Chung1960.tendsto_meanSquare_timeMean`](../../Hastings1970/External/Chung1960/Limits.lean#L91) |  |
| `2.1:estimate` | [`estimate`](../../Hastings1970/DependentSamples/Formulation.lean#L116) | [`External.Chung1960.tendstoInDistribution_timeMean`](../../Hastings1970/External/Chung1960/Limits.lean#L57), [`External.Chung1960.tendsto_meanSquare_timeMean`](../../Hastings1970/External/Chung1960/Limits.lean#L91) |
| `2.1:stationary` | [`stationary_start`](../../Hastings1970/DependentSamples/Formulation.lean#L133) |  |
| `2.1:asymptotically-stationary` | [`asymptotically_stationary`](../../Hastings1970/DependentSamples/Formulation.lean#L152) |  |
| `2.1:asymptotically-stationary-mean` | [`asymptotically_stationary_mean`](../../Hastings1970/DependentSamples/Formulation.lean#L214) |  |
| `2.1:periodic` | [`not_asymptotically_stationary`](../../Hastings1970/DependentSamples/Formulation.lean#L246) |  |
| `2.1:initial` | [`asymptotic_variance_initial`](../../Hastings1970/DependentSamples/Formulation.lean#L327) | [`External.Chung1960.tendstoInDistribution_timeMean`](../../Hastings1970/External/Chung1960/Limits.lean#L57) |
| `2.1:variance` | [`External.Bartlett1966.variance_timeMean`](../../Hastings1970/External/Bartlett1966/MeanVariance.lean#L111) |  |
| `2.1:spectral` | [`External.Bartlett1966.tendsto_variance_timeMean`](../../Hastings1970/External/Bartlett1966/MeanVariance.lean#L233) |  |
| `2.1:chain-spectral` | [`chain_spectral`](../../Hastings1970/DependentSamples/VarianceEstimates.lean#L291) | [`External.Bartlett1966.tendsto_variance_timeMean`](../../Hastings1970/External/Bartlett1966/MeanVariance.lean#L233) |
| `eq:1` | [`External.Hannan1957.integral_varianceEstimate`](../../Hastings1970/External/Hannan1957/VarianceEstimate.lean#L143) | [`External.Hannan1957.integral_varianceEstimate_eq`](../../Hastings1970/External/Hannan1957/VarianceEstimate.lean#L81) |
| `2.1:bias` | [`External.Hannan1957.integral_varianceEstimate_eq`](../../Hastings1970/External/Hannan1957/VarianceEstimate.lean#L81) |  |
| `eq:2` | [`equation2`](../../Hastings1970/DependentSamples/VarianceEstimates.lean#L581) |  |
| `2.1:chisquared` | [`blockVariance_chiSquared`](../../Hastings1970/DependentSamples/VarianceEstimates.lean#L435) |  |
| `eq:3` | [`equation3`](../../Hastings1970/DependentSamples/VarianceEstimates.lean#L512) |  |
| `2.1:chain-blocks` | [`chain_blockCovariance`](../../Hastings1970/DependentSamples/VarianceEstimates.lean#L326) |  |

**Section 2.2, pp. 99–101**

| Claim | Lean | Results from prior work used |
| --- | --- | --- |
| `eq:4` | [`equation4`](../../Hastings1970/DependentSamples/TransitionMatrix.lean#L24) |  |
| `2.2:irreducible` | [`irreducible_iff`](../../Hastings1970/DependentSamples/TransitionMatrix.lean#L34) |  |
| `eq:5` | [`equation5`](../../Hastings1970/DependentSamples/TransitionMatrix.lean#L48) |  |
| `eq:6` | [`equation6`](../../Hastings1970/DependentSamples/TransitionMatrix.lean#L77) |  |
| `2.2:method` | [`hastings_method`](../../Hastings1970/DependentSamples/TransitionMatrix.lean#L93) |  |
| `2.2:simulation` | [`simulation`](../../Hastings1970/DependentSamples/TransitionMatrix.lean#L124) |  |
| `2.2:metropolis` | [`metropolis_choice`](../../Hastings1970/DependentSamples/TransitionMatrix.lean#L194) |  |
| `2.2:barker` | [`barker_choice`](../../Hastings1970/DependentSamples/TransitionMatrix.lean#L226) |  |
| `2.2:metropolis-symmetric` | [`metropolis_symmetric`](../../Hastings1970/DependentSamples/TransitionMatrix.lean#L251) |  |
| `2.2:barker-symmetric` | [`barker_symmetric`](../../Hastings1970/DependentSamples/TransitionMatrix.lean#L268) |  |
| `2.2:equal` | [`acceptance_equal`](../../Hastings1970/DependentSamples/TransitionMatrix.lean#L280) |  |
| `2.2:g` | [`general_choice`](../../Hastings1970/DependentSamples/TransitionMatrix.lean#L300) |  |
| `2.2:gamma` | [`gGamma_bounds`](../../Hastings1970/DependentSamples/TransitionMatrix.lean#L329) |  |
| `2.2:gamma-one` | [`gGamma_one`](../../Hastings1970/DependentSamples/TransitionMatrix.lean#L340) |  |
| `2.2:gamma-infinity` | [`gGamma_infinity`](../../Hastings1970/DependentSamples/TransitionMatrix.lean#L364) |  |
| `2.2:testratio` | [`acceptance_testRatio`](../../Hastings1970/DependentSamples/TransitionMatrix.lean#L373) |  |
| `2.2:rejection-rate` | [`tendsto_integral_rejectionRate`](../../Hastings1970/DependentSamples/TransitionMatrix.lean#L403) |  |
| `2.2:rejection` | [`rejection_near_mode`](../../Hastings1970/DependentSamples/TransitionMatrix.lean#L472) |  |
| `2.2:cells` | [`ratio_cells`](../../Hastings1970/DependentSamples/GeneralStates.lean#L24) |  |
| `2.2:densities` | [`density_method`](../../Hastings1970/DependentSamples/GeneralStates.lean#L147) |  |
| `2.2:metropolis-densities` | [`density_metropolis`](../../Hastings1970/DependentSamples/GeneralStates.lean#L218) |  |
| `2.2:handscomb` | [`External.Handscomb1962.IsCyclicInSubsets.vecMul_eq`](../../Hastings1970/External/Handscomb1962/Irreversible.lean#L60) |  |
| `2.2:handscomb-irreversible` | [`External.Handscomb1962.IsCyclicInSubsets.not_reversible`](../../Hastings1970/External/Handscomb1962/Irreversible.lean#L82) |  |
| `2.2:handscomb-example` | [`External.Handscomb1962.exists_isCyclicInSubsets_not_reversible`](../../Hastings1970/External/Handscomb1962/Irreversible.lean#L98) | [`External.Handscomb1962.IsCyclicInSubsets.not_reversible`](../../Hastings1970/External/Handscomb1962/Irreversible.lean#L82) |

**Section 2.3, p. 101**

| Claim | Lean | Results from prior work used |
| --- | --- | --- |
| `2.3:poisson-proposal` | [`poissonProposal_symm_sum`](../../Hastings1970/DependentSamples/ElementaryExamples.lean#L39) |  |
| `2.3:poisson-ratios` | [`poisson_ratios`](../../Hastings1970/DependentSamples/ElementaryExamples.lean#L61) |  |
| `2.3:poisson` | [`example1`](../../Hastings1970/DependentSamples/ElementaryExamples.lean#L266) |  |
| `2.3:normal-proposal` | [`normalProposal_symm_lintegral`](../../Hastings1970/DependentSamples/ElementaryExamples.lean#L300) |  |
| `2.3:normal-ratio` | [`normalRatio_eq`](../../Hastings1970/DependentSamples/ElementaryExamples.lean#L320) |  |
| `2.3:normal` | [`example2`](../../Hastings1970/DependentSamples/ElementaryExamples.lean#L335) |  |
| `2.3:independent` | [`independent_observations`](../../Hastings1970/DependentSamples/ElementaryExamples.lean#L371) |  |

**Section 2.4, pp. 101–102**

| Claim | Lean | Results from prior work used |
| --- | --- | --- |
| `2.4:random` | [`random_stationary`](../../Hastings1970/DependentSamples/Multidimensional.lean#L47) |  |
| `2.4:product` | [`product_stationary`](../../Hastings1970/DependentSamples/Multidimensional.lean#L29) |  |
| `2.4:unique` | [`product_unique`](../../Hastings1970/DependentSamples/Multidimensional.lean#L39) |  |
| `2.4:observed` | [`observed_process`](../../Hastings1970/DependentSamples/Multidimensional.lean#L188) |  |
| `2.4:alltimes` | [`all_times`](../../Hastings1970/DependentSamples/Multidimensional.lean#L398) | [`External.Chung1960.tendsto_meanSquare_timeMean`](../../Hastings1970/External/Chung1960/Limits.lean#L91) |
| `2.4:product-densities` | [`product_invariant`](../../Hastings1970/DependentSamples/Multidimensional.lean#L420) |  |
| `2.4:order` | [`example3`](../../Hastings1970/DependentSamples/OrderedDomain.lean#L374) |  |
| `2.4:order-ratios` | [`example3_testRatio`](../../Hastings1970/DependentSamples/OrderedDomain.lean#L244) |  |
| `2.4:gamma-order` | [`gammaOrderDensity_normalizable`](../../Hastings1970/DependentSamples/OrderedDomain.lean#L441) |  |

**Section 2.5, p. 103**

| Claim | Lean | Results from prior work used |
| --- | --- | --- |
| `2.5:proportional` | [`weightedMean_ratio`](../../Hastings1970/DependentSamples/ImportanceSampling.lean#L45) |  |
| `eq:7` | [`equation7`](../../Hastings1970/DependentSamples/ImportanceSampling.lean#L141) | [`External.Chung1960.tendsto_meanSquare_timeMean`](../../Hastings1970/External/Chung1960/Limits.lean#L91) |
| `2.5:unnormalized` | [`unnormalized_estimate`](../../Hastings1970/DependentSamples/ImportanceSampling.lean#L181) | [`External.Chung1960.tendsto_meanSquare_timeMean`](../../Hastings1970/External/Chung1960/Limits.lean#L91) |
| `2.5:denominator` | [`denominator_one`](../../Hastings1970/DependentSamples/ImportanceSampling.lean#L194) | [`External.Chung1960.tendsto_meanSquare_timeMean`](../../Hastings1970/External/Chung1960/Limits.lean#L91) |
| `2.5:ratio-formula` | [`External.HansenHurwitzMadow1953.tendsto_variance_ratio`](../../Hastings1970/External/HansenHurwitzMadow1953/RatioVariance.lean#L66) |  |
| `2.5:ratiovariance` | [`ratio_variance`](../../Hastings1970/DependentSamples/ImportanceSampling.lean#L239) | [`External.HansenHurwitzMadow1953.tendsto_variance_ratio`](../../Hastings1970/External/HansenHurwitzMadow1953/RatioVariance.lean#L66) |
| `2.5:ratiovariance-estimate` | [`ratio_variance_estimate`](../../Hastings1970/DependentSamples/ImportanceSampling.lean#L535) | [`External.Chung1960.tendsto_meanSquare_timeMean`](../../Hastings1970/External/Chung1960/Limits.lean#L91), [`External.HansenHurwitzMadow1953.tendsto_variance_ratio`](../../Hastings1970/External/HansenHurwitzMadow1953/RatioVariance.lean#L66) |
| `2.5:independent` | [`independent_proposals`](../../Hastings1970/DependentSamples/ImportanceSampling.lean#L680) |  |

**Section 2.6, pp. 104–105**

| Claim | Lean | Results from prior work used |
| --- | --- | --- |
| `2.6:factors` | [`factor_errors`](../../Hastings1970/DependentSamples/AssessmentOfError.lean#L24) |  |
| `2.6:realization` | [`realization_density`](../../Hastings1970/DependentSamples/AssessmentOfError.lean#L60) |  |
| `2.6:realization-errors` | [`realization_errors`](../../Hastings1970/DependentSamples/AssessmentOfError.lean#L84) |  |
| `2.6:realization-chain` | [`realization_chain`](../../Hastings1970/DependentSamples/AssessmentOfError.lean#L103) |  |
| `2.6:missed` | [`missed_region`](../../Hastings1970/DependentSamples/AssessmentOfError.lean#L140) |  |

**Section 3, pp. 105–108**

| Claim | Lean | Results from prior work used |
| --- | --- | --- |
| `3:rotation` | [`rotation_mem`](../../Hastings1970/OrthogonalMatrices/Rotations.lean#L90) |  |
| `3:invariant` | [`always_accepted`](../../Hastings1970/OrthogonalMatrices/Averages.lean#L711) |  |
| `3:symmetric-steps` | [`isInvInvariant_laws`](../../Hastings1970/OrthogonalMatrices/Averages.lean#L848) |  |
| `3:factorization-special` | [`exists_eq_prod_rotation`](../../Hastings1970/OrthogonalMatrices/Rotations.lean#L368) |  |
| `3:estimate-special` | [`special_estimate`](../../Hastings1970/OrthogonalMatrices/Averages.lean#L1102) |  |
| `3:signed-rotation` | [`signedRotation_mem`](../../Hastings1970/OrthogonalMatrices/Rotations.lean#L108) |  |
| `3:annihilation` | [`exists_rotation_annihilates`](../../Hastings1970/OrthogonalMatrices/Rotations.lean#L123) |  |
| `3:orthogonal-corner` | [`eq_zero_of_column`](../../Hastings1970/OrthogonalMatrices/Rotations.lean#L198) |  |
| `3:factorization` | [`exists_eq_prod_signedRotation`](../../Hastings1970/OrthogonalMatrices/Rotations.lean#L314) |  |
| `3:irreducible` | [`orthogonal_irreducible`](../../Hastings1970/OrthogonalMatrices/Averages.lean#L1008) |  |
| `3:estimate` | [`orthogonal_estimate`](../../Hastings1970/OrthogonalMatrices/Averages.lean#L1025) |  |
| `3:norm` | [`euclideanNorm_facts`](../../Hastings1970/OrthogonalMatrices/Stability.lean#L47) |  |
| `3:step-error` | [`step_error`](../../Hastings1970/OrthogonalMatrices/Stability.lean#L87) |  |
| `3:difference-equation` | [`difference_equation`](../../Hastings1970/OrthogonalMatrices/Stability.lean#L116) |  |
| `3:error-bound` | [`error_bound`](../../Hastings1970/OrthogonalMatrices/Stability.lean#L129) |  |
| `3:error-bound-exact` | [`error_bound_exact_start`](../../Hastings1970/OrthogonalMatrices/Stability.lean#L159) |  |
| `3:error-bound-false` | [`printed_error_bound_false`](../../Hastings1970/OrthogonalMatrices/Stability.lean#L170) |  |
| `3:vonneumann` | [`vonNeumann_method`](../../Hastings1970/OrthogonalMatrices/VonNeumann.lean#L309) |  |
| `3:trace` | [`example4`](../../Hastings1970/OrthogonalMatrices/InitialMatrix.lean#L24) |  |
| `3:trace-mean` | [`example4_mean`](../../Hastings1970/OrthogonalMatrices/InitialMatrix.lean#L70) |  |
| `3:fourier` | [`initialEven_mem`](../../Hastings1970/OrthogonalMatrices/InitialMatrix.lean#L252) |  |
| `3:fourier-odd` | [`initialOdd_mem`](../../Hastings1970/OrthogonalMatrices/InitialMatrix.lean#L294) |  |
| `3:permutation-matrix` | [`rotation_pi_div_two`](../../Hastings1970/OrthogonalMatrices/Rotations.lean#L575) |  |
| `3:permutations` | [`permutation_estimate`](../../Hastings1970/OrthogonalMatrices/Averages.lean#L1169) |  |
| `3:frames-law` | [`frameLaw_unique`](../../Hastings1970/OrthogonalMatrices/Averages.lean#L1268) |  |
| `3:frames` | [`frame_estimate`](../../Hastings1970/OrthogonalMatrices/Averages.lean#L1311) |  |
| `3:unitary-rotation` | [`phasedRotation_mem`](../../Hastings1970/OrthogonalMatrices/Rotations.lean#L497) |  |
| `3:unitary-factorization` | [`exists_eq_prod_phasedRotation`](../../Hastings1970/OrthogonalMatrices/Rotations.lean#L543) |  |
| `3:unitary-irreducible` | [`unitary_irreducible`](../../Hastings1970/OrthogonalMatrices/Averages.lean#L1142) |  |
| `3:unitary-estimate` | [`unitary_estimate`](../../Hastings1970/OrthogonalMatrices/Averages.lean#L1156) |  |
| `3:unitary-error-bound` | [`unitary_error_bound`](../../Hastings1970/OrthogonalMatrices/Stability.lean#L146) |  |
| `3:group` | [`group_method`](../../Hastings1970/OrthogonalMatrices/Averages.lean#L738) |  |
| `3:marginal` | [`marginal_method`](../../Hastings1970/OrthogonalMatrices/Averages.lean#L772) |  |
| `3:average` | [`average_method`](../../Hastings1970/OrthogonalMatrices/Averages.lean#L815) |  |
| `3:gramschmidt-equivariant` | [`orthonormalized_mulVec`](../../Hastings1970/OrthogonalMatrices/IndependentSamples.lean#L54) |  |
| `3:gramschmidt` | [`gramSchmidt_method`](../../Hastings1970/OrthogonalMatrices/IndependentSamples.lean#L205) |  |
| `3:operations` | [`gramSchmidt_count`](../../Hastings1970/OrthogonalMatrices/IndependentSamples.lean#L508) |  |
| `3:operations-rotation` | [`rotateRows_count`](../../Hastings1970/OrthogonalMatrices/IndependentSamples.lean#L350) |  |
| `3:comparison` | [`comparable_times`](../../Hastings1970/OrthogonalMatrices/IndependentSamples.lean#L533) |  |

<!-- end table -->

## 9. Not formalized

- The convergence of the averages on infinite sample spaces (pp. 100–102, Examples 1 to 3). There the
  distribution is proved to be stationary, and for Example 1 the only stationary one. The paper has the
  convergence for finite chains (p. 98) and refers to the finite set of values of a computer.
- The results of the simulations (Examples 2 and 4), and the computer times.
- Advice on the practice of the methods: the choice of `Q`, of the initial state and of the sample size,
  the recording of the rejection rate, the precautions of Section 2.6, the recurrence for `f{X(t+1)}`
  (p. 102), averaging at the times `0, d, 2d, …` when `f` changes only then (p. 102), and the
  orthonormalization of `H(t)` at regular intervals (p. 106).
- Remarks without a precise statement: that importance sampling may reduce the variance and is difficult to
  use in many dimensions (p. 97), that it is more easily used with a Markov chain (p. 103), and that the
  effects of inaccurate test ratios are difficult to assess (p. 104); that (2) takes less computation than
  (1) (p. 99); that `‖E_e(t)‖` and `‖F(t)‖` are small (p. 106); and that `g(t)` has to stay close to an
  element of the group (p. 107).
- The comparison of the two choices of `s_ij` ("Metropolis's method may be preferable", p. 100), which the
  paper gives as a suggestion; it was settled later (Section 10).
- Applications for which the paper refers to other work, such as the eigenvalues of a Wishart matrix and
  the order statistics for probability plotting (p. 102), beyond the density of Example 3.

## 10. The paper in the literature

Search of 21 December 2026, in Crossref, arXiv, GitHub, the documentation of Mathlib, the Archive of
Formal Proofs, the Palomar registry and the web. The works below are those closest to the claims of the
paper. "By its abstract" and "by its record" say that the text was not read, and on what the sentence
relies; the others were read in an open copy.

### Before the paper

- Metropolis, Rosenbluth, Rosenbluth, Teller and Teller
  ([J. Chem. Phys. 21 (1953) 1087–1092](https://doi.org/10.1063/1.1699114)) introduced the method for the
  canonical distribution of a system of particles, with symmetric proposals and the acceptance probability
  `min{1, exp(-ΔE/kT)}`, and count a rejected move as a new observation of the old state. Their argument
  for the convergence to equilibrium has two parts: every state can be reached, and between any two states
  the net flow goes towards the canonical ratio. It has no condition on the period, as here (E1).
- Barker ([Aust. J. Phys. 18 (1965) 119–134](https://doi.org/10.1071/ph650119); by its record) is the paper's
  source for the choice `s_ij = 1`.
- Handscomb ([Proc. Camb. Phil. Soc. 58 (1962) 594–598](https://doi.org/10.1017/s0305004100040639); by
  its abstract) is its source for a chain that is not reversible, and Ehrman, Fosdick and Handscomb
  ([J. Math. Phys. 1 (1960) 547–558](https://doi.org/10.1063/1.1703692); by its abstract) for moving
  the co-ordinates in a fixed sequence. The abstracts mention neither point, and both rest on the paper.
- Kac's model of a gas ([Proc. Third Berkeley Symp. III (1956)
  173–200](https://doi.org/10.1525/9780520350694-012); by its record) has the walk on the sphere by random rotations in random pairs of co-ordinates, of
  which Section 3 is the version for matrices. Later authors name both sources
  ([Oliveira 2009](https://doi.org/10.1214/08-AAP550)).

What the paper adds: proposals that are not symmetric, with the test ratio `π_j q_ji / (π_i q_ij)`; the
general acceptance probability (6), with any symmetric `s_ij` for which `0 ≤ α_ij ≤ 1`, which contains
the two rules known before; the justification of moves in a fixed sequence without reversibility; the independent proposals
`q_ij = π'_j` (p. 103); and the walks on the orthogonal and unitary groups.

### Concurrent work

The search found none.

### Since the paper

- **The choice of `s_ij`.** Peskun ([Biometrika 60 (1973) 607–612](https://doi.org/10.1093/biomet/60.3.607);
  by its abstract) answered the paper's question about "the relative merits of these two choices" (p. 100):
  for a given `Q`, Metropolis's choice gives the smallest asymptotic variance for every `f`, as Robert and
  Casella explain ([arXiv 0808.2902](https://arxiv.org/abs/0808.2902), Section 2.2). Tierney
  ([Ann. Appl. Probab. 8 (1998) 1–9](https://doi.org/10.1214/aoap/1027961031); by its abstract) extended the
  comparison to general state spaces, and Andrieu and Livingstone
  ([Ann. Statist. 49 (2021) 1958–1981](https://doi.org/10.1214/20-aos2008); by its abstract) beyond
  reversible chains.
- **General state spaces.** Tierney
  ([Ann. Statist. 22 (1994) 1701–1728](https://doi.org/10.1214/aos/1176325750); by its abstract) and the
  survey of Roberts and Rosenthal
  ([Probab. Surv. 1 (2004) 20–71](https://doi.org/10.1214/154957804100000024)) treat the convergence of the
  method on general spaces. The survey has irreducibility and aperiodicity as hypotheses of its
  convergence theorem, which is the correction of E1. Rates of convergence, and the central limit theorem
  for unbounded functions, are the subject of Mengersen and Tweedie ([Ann. Statist. 24 (1996)
  101–121](https://doi.org/10.1214/aos/1033066201)), Roberts and Tweedie ([Biometrika 83 (1996)
  95–110](https://doi.org/10.1093/biomet/83.1.95)) and the survey of Jones ([Probab. Surv. 1 (2004)
  299–320](https://doi.org/10.1214/154957804100000051)), all three by their abstracts.
- **Inaccurate test ratios.** The paper finds it "difficult to assess the effects of using inaccurate test
  ratios" (p. 104). Alquier, Friel, Everitt and Boland
  ([Stat. Comput. 26 (2016) 29–47](https://doi.org/10.1007/s11222-014-9521-x)) bound the distance between the
  exact chain and one with approximate acceptance probabilities, for uniformly and for geometrically
  ergodic chains.
- **The estimate from blocks.** With a fixed number of blocks the estimate (2) is not consistent, since its
  distribution keeps the spread of a chi-squared distribution (Glynn and Whitt, [Oper. Res. Lett. 10 (1991)
  431–435](https://doi.org/10.1016/0167-6377(91)90019-L); by its record). Jones, Haran, Caffo and Neath
  ([J. Amer. Statist. Assoc. 101 (2006) 1537–1547](https://doi.org/10.1198/016214506000000492)) and Flegal and
  Jones ([Ann. Statist. 38 (2010) 1034–1070](https://doi.org/10.1214/09-aos735)) prove consistency, when the
  number of blocks grows, for chains that converge geometrically.
- **The walk on orthogonal matrices.** Diaconis and Saloff-Coste
  ([Comm. Math. Phys. 209 (2000) 729–755](https://doi.org/10.1007/s002200050036); by its record) and Oliveira
  bound the time that the walk by random rotations takes to approach the invariant measure. Carlen,
  Carvalho and Loss ([Acta Math. 191 (2003) 1–54](https://doi.org/10.1007/BF02392695); by its abstract) and
  Maslen ([Math. Z. 243 (2003) 291–331](https://doi.org/10.1007/s00209-002-0466-y); by its record) determine
  its spectral gap. Pillai and Smith ([arXiv 2604.23828](https://arxiv.org/abs/2604.23828)), who say that
  the walk was introduced by Hastings, prove that `O(m² log m)` steps suffice in total variation, and Jiang
  announces `O(m²)` ([arXiv 2609.08018](https://arxiv.org/abs/2609.08018); by its abstract).
- **Independent orthogonal matrices.** Stewart
  ([SIAM J. Numer. Anal. 17 (1980) 403–409](https://doi.org/10.1137/0717034); by its abstract) generates
  random matrices with the invariant distribution by Householder reflections. Mezzadri
  ([Notices Amer. Math. Soc. 54 (2007) 592–604](https://arxiv.org/abs/math-ph/0609050)) explains that
  the orthonormalization has to have a positive diagonal, as the Gram-Schmidt method has.
- **History.** Hitchcock ([Amer. Statist. 57 (2003) 254–257](https://doi.org/10.1198/0003130032413)), Robert
  and Casella ([Statist. Sci. 26 (2011) 102–115](https://doi.org/10.1214/10-STS351)), and Dunson and Johndrow
  ([Biometrika 107 (2020) 1–23](https://doi.org/10.1093/biomet/asz066); by its abstract).

No published correction of the paper was found: its Crossref record has none, and Hitchcock and Robert and
Casella mention no error. The paper was reprinted in *Breakthroughs in Statistics* III (1997) and in
*Biometrika: One Hundred Years* (2001); the reprints were not seen.

### Formalizations

No formalization of the paper was found. The results below overlap with it. They were read as text, not
built, and none is used here. All are in Lean.

- [Tau Ceti](https://github.com/TauCetiProject/TauCeti): the Metropolis–Hastings kernel for densities
  on a general space, with the acceptance probability `min{1, r}`, and its reversibility; the central limit
  theorem for a finite irreducible chain from any initial law, by Gordin's method; Peskun's comparison of
  asymptotic variances. Its finite kernel comes from [lean-CKSD](https://github.com/bjbraams/lean-CKSD).
- [lean-metro](https://github.com/brianyu43/lean-metro): on finite sets, the chains with any acceptance
  probabilities `a_ij` in `[0, 1]` that satisfy `π_i q_ij a_ij = π_j q_ji a_ji`, their detailed balance, and
  the theorem that Metropolis's choice has the smallest asymptotic variance among them.
- [PaperLib](https://github.com/google-deepmind/formal-papers): the Metropolis–Hastings kernel and
  conditions for its convergence; the variance of the mean of a stationary process, with its limit;
  importance sampling with independent samples; random transpositions; the invariant measure on the
  orthogonal group, as the distribution of the orthogonal factor of a normal matrix.
- [NLAlib](https://github.com/NLA-lib/NLAlib): the Gram-Schmidt factor of a matrix of independent
  normal variates has the invariant distribution; the error of a product of computed plane rotations.
- [gaussian-testing](https://github.com/qit-lmu/gaussian-testing): the plane rotations generate
  the orthogonal matrices with determinant 1; the spectral gap of the walk by random rotations for `m = 3`.
- [son-mcmc](https://github.com/amazingkenigsberg/son-mcmc): walks on compact groups and on the orthogonal
  matrices with determinant 1. For steps whose distribution is unchanged by conjugation it has an upper
  bound of the spectral gap for every `m`, and the gap itself for `m = 2` and `m = 3` under further
  conditions. For `m ≥ 3` the rotations in random pairs of co-ordinates are not such steps.
- [mcmc-lean](https://github.com/xukai92/mcmc-lean): detailed balance for the method on finite
  sets and for densities, Barker's rule, and a bound of the convergence by coupling.
- [MCMC](https://github.com/or4nge19/MCMC): the method on finite sets, with Perron–Frobenius
  theory and convergence.
- [lean-NASC](https://github.com/bjbraams/lean-NASC): the method on countable sets with the acceptance
  probability `min{1, r}`, its detailed balance and its stationary weights.
- [openai/math](https://github.com/openai/math): a finite Metropolis chain with symmetric proposals of
  constant probability and its reversibility; plane rotations in the orthogonal group.
- [FormalizeSampling](https://github.com/hendrydong/FormalizeSampling): the Metropolis–Hastings kernel for
  unnormalized densities on a general space, with the acceptance probability `min{1, r}`, its
  reversibility and its invariant measure, for `p(x) q(x, x')` finite at every pair of points.
- [reppl](https://github.com/a-tiny-project/reppl), on a measure theory of its own: for target and proposal
  densities with respect to one measure, detailed balance and invariance with Hastings's ratio, and
  invariance for every acceptance probability that balances the flow; the Harris recurrence of
  Metropolis's method.
- [RandomDoExamples](https://github.com/LeanMachineLearning/RandomDoExamples): Metropolis's method on the
  line with normal proposals, its reversibility and its invariant measure; the polar method for normal
  variates, which is close to von Neumann's method.

Not found in any system: the formula (6) itself, for which lean-metro, on finite sets, and reppl, for
densities, have the family of all acceptance probabilities that satisfy the balance; the convergence of the averages along the walks by random rotations for every
`m`; the estimates (2) and (3) from blocks; von Neumann's method for the cosine and the sine; and the ratio
(7) along a chain.

## 11. What's next

### Directions for the formalization

These are answered in the literature, unless said otherwise. What is open is their formalization on the
results of this repository.

- **Uniqueness and convergence for densities.** [`density_method`](../../Hastings1970/DependentSamples/GeneralStates.lean#L147) proves that the distribution is stationary.
  The paper treats a general sample space as the finite set of values of a computer. A statement for the space
  itself needs conditions on `q` for irreducibility and aperiodicity (Tierney 1994; Roberts and Rosenthal,
  Theorem 4). PaperLib has the convergence for proposal densities that are positive everywhere.
- **The asymptotic variance over the family (6).** For every symmetric `s_ij` with `0 ≤ α_ij ≤ 1`, (6) gives
  `α_ij = r α_ji ≤ min{1, r}`, `r` the test ratio, so Metropolis's choice accepts the most and Peskun's
  comparison answers the question of p. 100. Tau Ceti and lean-metro have the comparison. The limit of
  `N var(Î)` and its independence of the initial distribution are here ([`asymptotic_variance_initial`](../../Hastings1970/DependentSamples/Formulation.lean#L327)).
- **Blocks whose number grows.** [`chain_blockCovariance`](../../Hastings1970/DependentSamples/VarianceEstimates.lean#L326) and [`blockVariance_chiSquared`](../../Hastings1970/DependentSamples/VarianceEstimates.lean#L435) have a fixed number `L`
  of blocks. The consistency of (2) when `L → ∞` with `K` (Jones et al. 2006, Flegal and Jones 2010) needs the
  variance of `s²_Ȳ`, for which the bound of the fourth moment in the package `MarkovChains` is a start.
- **The rate for the walks by rotations.** [`orthogonal_estimate`](../../Hastings1970/OrthogonalMatrices/Averages.lean#L1025) has no rate. The spectral gap gives a mean
  square error of the order `1/N` for a walk that starts from the invariant distribution. From a fixed matrix
  `H_0`, whose distribution has no density, it needs in addition a bound of the distance to the invariant
  distribution, as those of Oliveira or of Pillai and Smith.
- **Rounding with periodic orthonormalization.** The paper recommends to orthonormalize "at regular intervals"
  (p. 106) without a bound. No source for one was looked for. An orthonormalization brings the computed matrix
  back to the orthogonal group, not to the exact `H(t)`: for `m = 2` and angles that are each wrong by `δ`, the
  computed matrices are orthogonal, and `‖H_e(t)‖ = 2√2 |sin(tδ/2)|`. So a bound that does not grow with `t`
  can hold for the distance from the orthogonal group only.

### Simpler proofs

- **The bound of the accumulated error.** Adding one to both sides of `‖H_e(t+1)‖ ≤ (1 + k) ‖H_e(t)‖ + k` gives
  `1 + ‖H_e(t+1)‖ ≤ (1 + k)(1 + ‖H_e(t)‖)`, so `1 + ‖H_e(t)‖ ≤ (1 + k)^t (1 + ‖H_e(0)‖)` at once. The difference
  equation of the paper is not needed, and the slip of E4 cannot occur. Checked on paper.
- **The variance of a ratio.** `Ȳ - I Z̄` is the mean of the single function `g = (f - I) π/π'` along the chain, and
  `s²_Ȳ - 2 Î s_ȲZ̄ + Î² s²_Z̄` is the estimate (2) for the series `Y(t) - Î Z(t)`. So the approximation of p. 103 is the
  asymptotic variance of one mean divided by `{E(Z̄)}²`, and no covariance has to be estimated apart. Checked on
  paper.
- **The limit `2π g(0)` for a chain that starts from `π`.** When the covariances are absolutely summable, as
  for an aperiodic chain,
  `N var(Ȳ) = ∑_{|j|<N} (1 - |j|/N) γ_j` tends to `∑_j γ_j = 2π g(0)` by dominated convergence, without the
  behaviour of the spectral density near zero. Checked on paper.

### The formalization

- [`Hastings1970/Basic/`](../../Hastings1970/Basic) has results that belong in Mathlib: the mean ergodic theorem for the random walks on a compact
  group ([`tendsto_meanSquare_leftWalk`](../../Hastings1970/Basic/Probability/GroupWalk.lean#L611)) and the uniqueness of their invariant measure
  ([`eq_of_invariant_leftWalk`](../../Hastings1970/Basic/Probability/GroupWalk.lean#L394)), the topology of the unitary groups, and the definitions of second-order
  stationary processes.
- [`Hastings1970/External/`](../../Hastings1970/External) has the variance of the mean of a stationary process and the asymptotic variance of a
  ratio, for use by other formalizations.
- The central limit theorem for finite chains, its form for blocks, and the moments are in the package
  [`MarkovChains`](https://github.com/vltanh/lean4-markov-chains).
