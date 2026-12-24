# Credits

How this formalization was made, from the run log and the session transcript.

## Who

- Author and maintainer: The-Anh Vu-Le, who asked for the formalization of the paper, under standing
  instructions for this kind of work: a claim that is false as printed is formalized in the closest correct
  version, the general theory that Lean lacks goes in packages of its own, and fidelity to the paper comes
  before anything else.
- Formalization: Claude Code 2.1.354 and 2.1.357, in the VS Code extension, in one session, with Claude Opus 5.6
  (`claude-opus-5-6`) for the main session and all the sub-agents. The additions to the package
  [lean4-markov-chains](https://github.com/vltanh/lean4-markov-chains) (the central limit theorem and the
  moments of the sums along a finite chain) were written in the same session.
- Procedure: the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill,
  version 4.8.2.
- Review: no person has reviewed the proofs. Sub-agents other than the writers checked the statements
  and the Challenge against the scan before the proofs, compared the finished statements and proofs with
  the paper, and checked the findings of the report and its account of the literature, all with Claude
  Opus 5.6.

## First formalization (2026-12-21)

How it was made:

- The main session read the scan of the paper, which has no TeX source, wrote the inventory of its
  claims and of the results that it cites, and wrote the statements and the Challenge.
- Two sub-agents compared the statements with the scan. Their corrections were applied before the
  baseline: statements were added (the conditional probabilities, the weights that do not add up to one,
  the test ratios of Example 3, the bias of the estimate (1), an irreversible example) and others made
  stronger.
- Sub-agents proved the parts in parallel: the rotations and von Neumann's method, the Gram-Schmidt method
  and the operation counts, the sections on the transition matrix and the examples, the results of Chung,
  the variance estimates with the results of Bartlett and Hannan, importance sampling, the ordered domain,
  the averages over the groups, and the theorem on random walks on compact groups. Two others wrote the
  additions to the package `MarkovChains`. The main session proved the bound of the rounding error and the
  variance of a ratio, integrated the results, and wrote the Solution, the audit and the routes.
- Two sub-agents compared the finished proofs with the paper. Their findings changed statements: the
  estimates from blocks for every number of blocks, the irreducibility on the groups as a claim of its own,
  the invariance of the walks without a condition on the factor, and the comparison of the computer times
  tied to the counted operations.
- A sub-agent searched the literature, and another reviewed the Palomar entry that was added to the
  package.
- The main session wrote the report. Three sub-agents checked it: one reworked the findings and the
  departures from the page images, one compared the statements that had changed since the comparison
  with the paper, and one checked the account of the literature against the sources. Two statements were
  made stronger, and rows of the report's tables, two directions of its last section and its list of
  formalizations were corrected.
- The main session ran the build, the audit, the route check and Comparator.

Figures, from the start (2026-12-21 21:09 PST) to the commit that completes [`REPORT.md`](REPORT.md)
(2026-12-21 22:50 PST):

| | |
| --- | --- |
| Elapsed time | 1.7 h |
| Sub-agents | 21, at most 9 at once |
| Working time of the sub-agents, summed | 3.7 h |
| Tool calls | 959 by sub-agents, 344 by the main session |
| Tokens of the sub-agents | 1.27M output, 5.41M input, 75M cache reads |
| Tokens of the main session | 0.51M output, 2.00M input, 51M cache reads |
| Model calls | Claude Opus 5.6: 742 |

The figures come from the transcript of the session (`session_stats.py` of the skill). They include the
additions to the package `MarkovChains` and the other work of the session, and leave out what came after that commit: these credits, the
metadata of the submission and the last checks.

## Changes after the review of the Palomar submission (2026-12-23)

The maintainer asked for the changes requested by Palomar's review of the submission.

How it was made:

- The main session changed three statements of record and what depends on them. [`IsMarkovChain`](../../palomar/Hastings1970/Challenge.lean#L120) requires
  the weights of the initial distribution to be nonnegative, and so does the predicate for moves in a
  fixed sequence. [`density_method`](../../Hastings1970/DependentSamples/GeneralStates.lean#L147) has a target density that is finite almost everywhere, no condition
  of finiteness on the proposal densities, and `α(x, x') ≤ 1` for almost every `x'`; the first version
  asked for finite densities, and for `α ≤ 1`, at every point.
- It corrected the abstract, the report and the README, which did not separate the balance identity,
  for any symmetric `s_ij`, from the reversible chain, for `0 ≤ α_ij ≤ 1`. It relabelled the sources
  whose results are proved here, and added the overlapping Lean developments that the metadata lacked.
- A sub-agent checked the changed statements against the paper's pages, the notes on the sources against
  the theorems in `External/`, and the descriptions of the other developments against their code. Its
  findings led to the condition on `α` for almost every `x'`, and to corrections in the report, in the
  notes on the sources and in the descriptions of the other developments. It then checked the
  corrected text.
- The main session ran the build, the audit, the route check and Comparator.

Figures, from the start (2026-12-23 18:05 PST) to the last check of the documents (2026-12-23 18:23 PST):

| | |
| --- | --- |
| Elapsed time | 0.3 h |
| Sub-agents | 1, resumed once |
| Working time of the sub-agent | 0.1 h |
| Tool calls | 78 by the sub-agent, 41 by the main session |
| Tokens of the sub-agent | 0.05M output, 0.52M input, 6M cache reads |
| Tokens of the main session | 0.06M output, 0.32M input, 7M cache reads |
| Model calls | Claude Opus 5.6: 56 |
