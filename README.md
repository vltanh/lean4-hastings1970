# Hastings 1970, in Lean

[![Lean Action CI](https://github.com/vltanh/lean4-hastings1970/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/vltanh/lean4-hastings1970/actions/workflows/lean_action_ci.yml)

A Lean 4 formalization of W. K. Hastings (1970), "Monte Carlo sampling methods using Markov chains and
their applications", Biometrika 57, 97–109, <https://doi.org/10.1093/biomet/57.1.97>.

The paper introduces the method that is known as the Metropolis–Hastings algorithm. To sample from a
distribution that is known only up to a constant factor, one simulates a Markov chain: a move is
proposed by any other chain, and accepted with a probability that makes the given distribution
stationary. The paper shows how to estimate expectations and their errors from the correlated samples,
and applies the method to random orthogonal matrices.

Every claim of the paper that has a precise statement is stated and proved, and so are the results that
it takes from the literature. No theorem takes an unproved result as a hypothesis. The claims that are
false as printed are proved in the closest correct form.

## Status

| Part of the paper | Formalization |
| --- | --- |
| Section 1, pp. 97 and 98: methods of sampling | proved |
| Section 2.1, pp. 98 and 99: the estimate and its variance, equations (1) to (3) | proved; the asymptotic stationarity for aperiodic chains, and on the average over time for every irreducible chain (E1) |
| Section 2.2, pp. 99 to 101: the transition matrix, equations (4) to (6); densities; Handscomb's chain | proved |
| Section 2.3, p. 101: the Poisson and the normal distribution (Examples 1 and 2) | proved |
| Section 2.4, pp. 101 and 102: distributions in many dimensions, order statistics (Example 3) | proved |
| Section 2.5, p. 103: importance sampling, equation (7), the variance of a ratio | proved |
| Section 2.6, pp. 104 and 105: errors | proved, for the claims with a precise statement |
| Section 3, pp. 105 to 108: random orthogonal and unitary matrices (Example 4) | proved; the average for `\|H\| = 1` (E3), the error bound (E4), the initial matrix (E5), the permutation matrices (E6) and the method on groups (E7) in corrected form |

The convergence of the averages on infinite sample spaces, which the paper has for finite chains only, the
results of the simulations and the advice on practice are not formalized
([`REPORT.md`](docs/Hastings1970/REPORT.md), Section 9).

## Main results

The theorems marked ★ are in the Challenge,
[`palomar/Hastings1970/Challenge.lean`](palomar/Hastings1970/Challenge.lean), which states them in
Mathlib's vocabulary.

| Paper | Lean | Statement |
| --- | --- | --- |
| Equations (5) and (6), pp. 99 and 100 | [`equation6`](Hastings1970/DependentSamples/TransitionMatrix.lean#L77) ★, [`hastings_method`](Hastings1970/DependentSamples/TransitionMatrix.lean#L93) ★ | the matrix `P` satisfies the balance identity `π_i p_ij = π_j p_ji` for any proposals `Q` and any symmetric `s_ij`; when `0 ≤ α_ij ≤ 1`, it is the transition matrix of a reversible chain, for which the given distribution `π` is stationary, and the only stationary one if the chain is irreducible |
| Metropolis's and Barker's choices, p. 100 | [`metropolis_choice`](Hastings1970/DependentSamples/TransitionMatrix.lean#L194) ★, [`barker_choice`](Hastings1970/DependentSamples/TransitionMatrix.lean#L226) ★ | the acceptance probabilities `min(1, r)` and `r / (1 + r)`, `r` the test ratio |
| The estimate, p. 98 | [`estimate`](Hastings1970/DependentSamples/Formulation.lean#L116) ★ | the mean of `f` along the chain is asymptotically normal and tends to `E_π(f)` in mean square, from any initial distribution |
| Equations (1) to (3), p. 99 | [`External.Hannan1957.integral_varianceEstimate`](Hastings1970/External/Hannan1957/VarianceEstimate.lean#L143), [`equation2`](Hastings1970/DependentSamples/VarianceEstimates.lean#L581), [`equation3`](Hastings1970/DependentSamples/VarianceEstimates.lean#L512), [`chain_blockCovariance`](Hastings1970/DependentSamples/VarianceEstimates.lean#L326) ★ ([`equation3`](Hastings1970/DependentSamples/VarianceEstimates.lean#L512) in the Challenge), [`blockVariance_chiSquared`](Hastings1970/DependentSamples/VarianceEstimates.lean#L435) | the estimates of the variance and the covariance of means, and the chi-squared distribution on `L - 1` degrees of freedom |
| Densities, pp. 100 and 101 | [`density_method`](Hastings1970/DependentSamples/GeneralStates.lean#L147) ★, [`completeKernel_count`](Hastings1970/DependentSamples/GeneralStates.lean#L241) ★ | the method for a general sample space, for a target density that is finite almost everywhere and acceptance probabilities `α(x, x') ≤ 1`, and its agreement with (5) on a finite one |
| Moves in a fixed sequence, p. 102 | [`product_method`](palomar/Hastings1970/Challenge.lean#L309) ★ | `π P_1 ⋯ P_d = π` without the reversibility condition |
| Example 3, p. 102 | [`example3`](Hastings1970/DependentSamples/OrderedDomain.lean#L374) | the moves on the domain `0 ≤ x_1 ≤ … ≤ x_d` |
| Equation (7), p. 103 | [`equation7`](Hastings1970/DependentSamples/ImportanceSampling.lean#L141) ★, [`ratio_variance`](Hastings1970/DependentSamples/ImportanceSampling.lean#L239) | the ratio estimate with the weights `π / π'`, and its variance |
| Factorization, p. 106 | [`exists_eq_prod_signedRotation`](Hastings1970/OrthogonalMatrices/Rotations.lean#L314) ★ | every orthogonal matrix is a product of plane rotations with a sign |
| Averages over the orthogonal group, pp. 105 and 106 | [`orthogonal_estimate`](Hastings1970/OrthogonalMatrices/Averages.lean#L1025) ★, [`unitary_estimate`](Hastings1970/OrthogonalMatrices/Averages.lean#L1156) | the means along the walk by random rotations tend to the average with respect to the invariant measure |
| Numerical stability, p. 106 | [`error_bound`](Hastings1970/OrthogonalMatrices/Stability.lean#L129) ★ | the error after `t` steps is at most `(1 + k)^t (1 + ‖H_e(0)‖) - 1` |
| Von Neumann's method, p. 107 | [`vonNeumann_method`](Hastings1970/OrthogonalMatrices/VonNeumann.lean#L309) | the cosine and the sine of a uniform angle without trigonometric functions |
| Gram-Schmidt, p. 108 | [`gramSchmidt_method`](Hastings1970/OrthogonalMatrices/IndependentSamples.lean#L205) ★ | the orthonormalization of normal vectors has the invariant distribution |

Every claim of the paper with its Lean name is in [`REPORT.md`](docs/Hastings1970/REPORT.md), Section 8,
and the readings of the statements are in its Section 6.

## What the audit found

| | Finding |
| --- | --- |
| E1 | An irreducible chain need not be asymptotically stationary: it can be periodic. What the paper concludes from it, that the asymptotic variance does not depend on the initial distribution, is true for every irreducible chain |
| E2 | The ratio in equation (6) has the denominator zero for a move that cannot be reversed. With `α_ij = 0` for such a move the method is correct |
| E3 | With the restriction `\|H\| = 1` the estimate tends to the average over the matrices with determinant `1`, not over the whole orthogonal group |
| E4 | The bound of the accumulated error does not solve the paper's difference equation, and can fail when the initial matrix has an error |
| E5 | The initial matrix of Example 4 has the factor `√(2/π)` for `√(2/m)` |
| E6 | Rotations by `π/2` give permutation matrices only up to signs |
| E7 | On a group, the distribution of the factor `h` has to be unchanged by `h ↦ h⁻¹` for the test ratio to be `p(g')/p(g)` |

With `α_ij = 0` in the case of E2, none affects the method or the equations (1) to (7). The details, with
the misprints, are in
[`REPORT.md`](docs/Hastings1970/REPORT.md), Sections 3 to 5. The formal proofs follow the paper's
arguments, except at the steps listed with their reasons in its Section 7.

## Trust

- `lake build` succeeds. The only `sorry`s are the Challenge's, by design, and there is no `axiom`.
- [`scripts/Audit.lean`](scripts/Audit.lean) checks that every declaration of the library depends only on
  [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- [`scripts/route_check.py`](scripts/route_check.py) checks that each proof uses the results that the
  paper's argument uses; the differences, with their reasons, are in
  [`route_differences.tsv`](docs/Hastings1970/route_differences.tsv).
- Comparator accepts the Solution against the Challenge.
- The statements, the proofs, the findings and the account of the literature were checked against the
  journal's pages and the sources by AI reviewers other than their writers. No person has reviewed the
  proofs.

## Dependencies

| Library | Provides |
| --- | --- |
| Mathlib | linear algebra, measure theory, probability |
| [lean4-markov-chains](https://github.com/vltanh/lean4-markov-chains) (`MarkovChains`) | finite Markov chains: stationary distributions, convergence, the central limit theorem and the moments of sums along a chain |

## Palomar

The submission is in [`palomar/Hastings1970/`](palomar/Hastings1970):
[`Challenge.lean`](palomar/Hastings1970/Challenge.lean) states the theorems of record in Mathlib's
vocabulary, [`Solution.lean`](palomar/Hastings1970/Solution.lean) proves them from the library, and
[`comparator.json`](palomar/Hastings1970/comparator.json) configures Comparator. To run it:

```sh
lake env lake comparator --config=palomar/Hastings1970/comparator.json
```

## Building

```sh
lake exe cache get
lake build
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain),
[`lake-manifest.json`](lake-manifest.json)).

## Layout

| Path | Contents |
| --- | --- |
| [`Hastings1970/`](Hastings1970) | the paper's library: `Defs` (the definitions of the Challenge), `Introduction` (Section 1), `DependentSamples` (Section 2) and `OrthogonalMatrices` (Section 3) |
| [`Hastings1970/Basic/`](Hastings1970/Basic) | general mathematics: random walks on compact groups, stationary processes, the topology of the unitary groups |
| [`Hastings1970/External/`](Hastings1970/External) | the cited results, one directory for each source |
| [`palomar/Hastings1970/`](palomar/Hastings1970) | the Palomar submission |
| [`docs/Hastings1970/`](docs/Hastings1970) | the report, the credits, the routes |
| [`scripts/`](scripts) | the audit, the route check and the checks of the documentation |

## Related work and credits

- The paper in the literature, and other formalizations of its results:
  [`REPORT.md`](docs/Hastings1970/REPORT.md), Section 10; what could come next: Section 11.
- Written by Claude Code (Claude Opus 5.6) with the
  [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill, at the request of
  The-Anh Vu-Le, who maintains it. Details in [`CREDITS.md`](docs/Hastings1970/CREDITS.md).
- License: Apache-2.0 ([`LICENSE`](LICENSE)).
