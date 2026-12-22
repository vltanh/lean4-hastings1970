# The results the paper cites

One directory per source, `Hastings1970/External/<Source>/`, with modules
`Hastings1970.External.<Source>.…` and declarations in the namespace `External.<Source>`. Each result
is proved. These modules import Mathlib, the package `MarkovChains`, general mathematics from
[`Hastings1970/Basic/`](../Basic) and the definitions of [`Hastings1970/Defs.lean`](../Defs.lean) (the mean of a process, a Markov
chain), but none of the paper's sections.

| Source | Result | Where the paper uses it | Argument of the proof |
| --- | --- | --- | --- |
| Bartlett 1966, p. 284 | the variance of the mean of a stationary process, `variance_timeMean`, and its limit `2π g(0)`, `tendsto_variance_timeMean` | Section 2.1, p. 98 | counting the pairs of times at each lag; the Fejér kernel, an approximate identity at frequency zero |
| Chung 1960, p. 99 | the asymptotic normality of the mean of a function of a finite irreducible Markov chain, `tendstoInDistribution_timeMean`, and its convergence in mean square, `tendsto_meanSquare_timeMean` | Section 2.1, p. 98; Section 2.5 | the martingale of the Poisson equation, and characteristic functions |
| Handscomb 1962 | a transition matrix that is cyclic inside sets of equally probable states and reversible between them has the given stationary distribution, `IsCyclicInSubsets.vecMul_eq`, and is not reversible, `IsCyclicInSubsets.not_reversible` | Section 2.2, p. 101 | the balance of the transitions into a state |
| Hannan 1957, after Jowett 1955 | the mean of the estimate (1) is `var(Ȳ)` when the correlations vanish from the lag `j₀` on, `integral_varianceEstimate` | Section 2.1, equation (1) | the mean of each term |
| Hansen, Hurwitz and Madow 1953, p. 164 | the variance of a ratio of two means, `tendsto_variance_ratio` | Section 2.5, p. 103 | the ratio is linearized at the means; the remainder is bounded with fourth moments |

**What was read.** Page 164 of Hansen, Hurwitz and Madow gives the formula as an approximation "provided
large enough samples are used", without a bound of the error. The statement here is a limit, with the
moments that the approximation needs as hypotheses. The other works in the table could not be read:
their results are stated as Hastings states them, with the hypotheses that his sentences give or that
the statements need, and each is proved by the argument in the table, which is not claimed to be the
source's. For Hannan's estimate Hastings says only that it may be used "if the `ρ_j` are negligible for
`j ≥ j₀`"; the statement here makes this precise: the estimate is unbiased when these correlations
vanish, and `integral_varianceEstimate_eq` gives its bias in general.

## References

- M. S. Bartlett, *An Introduction to Stochastic Processes*, 2nd edition, Cambridge University Press,
  1966.
- K. L. Chung, *Markov Chains with Stationary Transition Probabilities*, Springer, 1960.
  <https://doi.org/10.1007/978-3-642-49686-8>
- D. C. Handscomb, *The Monte Carlo method in quantum statistical mechanics*, Proc. Camb. Phil. Soc. 58
  (1962) 594-598. <https://doi.org/10.1017/S0305004100040639>
- E. J. Hannan, *The variance of the mean of a stationary process*, J. R. Statist. Soc. B 19 (1957)
  282-285. <https://doi.org/10.1111/j.2517-6161.1957.tb00264.x>
- M. H. Hansen, W. N. Hurwitz and W. G. Madow, *Sample Survey Methods and Theory*, vol. 1, Wiley, 1953.
- G. H. Jowett, *The comparison of means of sets of observations from sections of independent stochastic
  series*, J. R. Statist. Soc. B 17 (1955) 208-227.
  <https://doi.org/10.1111/j.2517-6161.1955.tb00195.x>
