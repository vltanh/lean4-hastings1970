module

public meta import Lean.Elab.Command
public meta import Lean.DocString
-- One `import all` line per module of the libraries, so that proofs are visible to the dependency
-- traversal (the module system hides them from a plain `import`): every module of `Shannon1948/`
-- (`Basic/`, `External/` and the paper's library), the paper's Solution in `palomar/`, and every
-- module of the libraries this repository requires, but no Challenge, which holds a copy of the
-- paper's definitions under the library's names. Generate the lines of this repository with
--   { find Shannon1948 -name '*.lean'; cd palomar && find . -name Solution.lean; } |
--     sed 's#^\./##; s/\.lean$//; s#/#.#g; s/^/import all /' | sort
-- and those of a required library, in its repository, with
--   find InformationTheory InformationTheory.lean -name '*.lean' |
--     sed 's/\.lean$//; s#/#.#g; s/^/import all /' | sort
import all InformationTheory
import all InformationTheory.Channels.Basic
import all InformationTheory.Channels.BlockSource
import all InformationTheory.Channels.Coding
import all InformationTheory.Channels.CodingBlockCode
import all InformationTheory.Channels.CodingCorrection
import all InformationTheory.Channels.CodingExistence
import all InformationTheory.Channels.CodingFans
import all InformationTheory.Channels.CodingRandomCodebook
import all InformationTheory.Channels.CodingRandomSource
import all InformationTheory.Channels.CodingTransducer
import all InformationTheory.Channels.CodingZeroEntropy
import all InformationTheory.Channels.EquivocationLine
import all InformationTheory.Channels.Fano
import all InformationTheory.Channels.HiddenMarkov
import all InformationTheory.Channels.HiddenMarkovAEP
import all InformationTheory.Channels.Indecomposable
import all InformationTheory.Channels.IndecomposableBlocks
import all InformationTheory.Channels.IndependentLetters
import all InformationTheory.Channels.LargeNumbers
import all InformationTheory.Channels.MemoryCode
import all InformationTheory.Channels.MemoryCodeBounds
import all InformationTheory.Channels.MemoryCodeConverse
import all InformationTheory.Channels.MemoryCodeIndecomposable
import all InformationTheory.Channels.MemoryCodeRates
import all InformationTheory.Channels.MemoryCodeTheorem
import all InformationTheory.Channels.Memoryless
import all InformationTheory.Channels.MemorylessProduct
import all InformationTheory.Channels.MemorylessRandomCode
import all InformationTheory.Channels.ShortBlocks
import all InformationTheory.Channels.SourceChannel
import all InformationTheory.Channels.StrongConverse
import all InformationTheory.Channels.Windows
import all InformationTheory.Coding.BlockCode
import all InformationTheory.Coding.EntropyMap
import all InformationTheory.Coding.ShannonBlockCode
import all InformationTheory.Coding.ShannonCode
import all InformationTheory.Coding.ShortBlocks
import all InformationTheory.Coding.Transducer
import all InformationTheory.Coding.Transmitter
import all InformationTheory.Coding.WordSums
import all InformationTheory.Constrained.Basic
import all InformationTheory.Constrained.MaxEntropy
import all InformationTheory.Constrained.SignalEntropy
import all InformationTheory.ContinuousChannel.AdditiveNoise
import all InformationTheory.ContinuousChannel.AverageInput
import all InformationTheory.ContinuousChannel.Basic
import all InformationTheory.ContinuousChannel.Coding
import all InformationTheory.ContinuousChannel.CodingCells
import all InformationTheory.ContinuousChannel.CodingConverse
import all InformationTheory.ContinuousChannel.CodingConverseDigits
import all InformationTheory.ContinuousChannel.CodingFeinstein
import all InformationTheory.ContinuousChannel.CodingGaussian
import all InformationTheory.ContinuousChannel.CodingMemoryless
import all InformationTheory.ContinuousChannel.CodingMixture
import all InformationTheory.ContinuousChannel.CodingProduct
import all InformationTheory.ContinuousChannel.CodingRandom
import all InformationTheory.ContinuousChannel.CodingRandomAssociation
import all InformationTheory.ContinuousChannel.CodingRandomVariance
import all InformationTheory.ContinuousChannel.CodingSpectral
import all InformationTheory.ContinuousChannel.CodingStability
import all InformationTheory.ContinuousChannel.LowSignal
import all InformationTheory.ContinuousChannel.LowSignalErgodic
import all InformationTheory.ContinuousChannel.LowSignalInputWindows
import all InformationTheory.ContinuousChannel.LowSignalRandomPhase
import all InformationTheory.ContinuousChannel.PeakPower
import all InformationTheory.ContinuousChannel.PeakPowerBlocks
import all InformationTheory.ContinuousChannel.PeakPowerLower
import all InformationTheory.ContinuousChannel.PeakPowerPulse
import all InformationTheory.ContinuousChannel.PeakPowerSmall
import all InformationTheory.ContinuousChannel.PeakPowerUpper
import all InformationTheory.Differential.Basic
import all InformationTheory.Differential.ChangeOfVariables
import all InformationTheory.Differential.Cramer
import all InformationTheory.Differential.Gaussian
import all InformationTheory.Ensembles.AEP
import all InformationTheory.Ensembles.BandLimited
import all InformationTheory.Ensembles.BandLimitedAEP
import all InformationTheory.Ensembles.Basic
import all InformationTheory.Ensembles.BlockMixture
import all InformationTheory.Ensembles.Density
import all InformationTheory.Ensembles.Equipartition
import all InformationTheory.Ensembles.EquipartitionCells
import all InformationTheory.Ensembles.ErgodicTheorem
import all InformationTheory.Ensembles.Filter
import all InformationTheory.Ensembles.FilterDensity
import all InformationTheory.Ensembles.FilterEntropy
import all InformationTheory.Ensembles.FiniteFilter
import all InformationTheory.Ensembles.GaussianDuality
import all InformationTheory.Ensembles.MeanErgodic
import all InformationTheory.Ensembles.Mixing
import all InformationTheory.Ensembles.OutputDensity
import all InformationTheory.Ensembles.PoissonProcess
import all InformationTheory.Ensembles.PositiveForm
import all InformationTheory.Ensembles.RateComparison
import all InformationTheory.Ensembles.Samples
import all InformationTheory.Ensembles.ShotNoise
import all InformationTheory.Ensembles.SingularPart
import all InformationTheory.Ensembles.SingularSequence
import all InformationTheory.Ensembles.SpectralMeasure
import all InformationTheory.Ensembles.SphereVolume
import all InformationTheory.Ensembles.SymbolApprox
import all InformationTheory.Ensembles.Szego
import all InformationTheory.Ensembles.WhiteNoise
import all InformationTheory.Ensembles.WhiteNoiseSamples
import all InformationTheory.Entropy.Basic
import all InformationTheory.Entropy.Characterization
import all InformationTheory.EntropyPower.Basic
import all InformationTheory.EntropyPower.Ensembles
import all InformationTheory.EntropyPower.GaussianMixture
import all InformationTheory.EntropyPower.Minkowski
import all InformationTheory.EntropyPower.SecondMoment
import all InformationTheory.EntropyPower.SmallSignal
import all InformationTheory.EntropyPower.Superadditivity
import all InformationTheory.EntropyPower.Tensorization
import all InformationTheory.EntropyPower.Transport
import all InformationTheory.Entropy.Properties
import all InformationTheory.MutualInfo.Basic
import all InformationTheory.MutualInfo.DataProcessing
import all InformationTheory.MutualInfo.IndependentInputs
import all InformationTheory.MutualInfo.InputLaw
import all InformationTheory.MutualInfo.Partition
import all InformationTheory.RateDistortion.AmplitudeCode
import all InformationTheory.RateDistortion.BandLimitedDimension
import all InformationTheory.RateDistortion.BandLimitedInterpolation
import all InformationTheory.RateDistortion.Basic
import all InformationTheory.RateDistortion.Coding
import all InformationTheory.RateDistortion.CodingBlocks
import all InformationTheory.RateDistortion.CodingCells
import all InformationTheory.RateDistortion.CodingConverse
import all InformationTheory.RateDistortion.CodingConvexity
import all InformationTheory.RateDistortion.CodingCovering
import all InformationTheory.RateDistortion.CodingErgodic
import all InformationTheory.RateDistortion.CodingExamples
import all InformationTheory.RateDistortion.CodingFans
import all InformationTheory.RateDistortion.CodingMixture
import all InformationTheory.RateDistortion.CodingReplacement
import all InformationTheory.RateDistortion.CodingSemicontinuity
import all InformationTheory.RateDistortion.DimensionRate
import all InformationTheory.RateDistortion.Divergence
import all InformationTheory.RateDistortion.ErrorFrequency
import all InformationTheory.RateDistortion.ExistsMinimizer
import all InformationTheory.RateDistortion.FidelityOrder
import all InformationTheory.RateDistortion.FirstVariation
import all InformationTheory.RateDistortion.GaussianCovering
import all InformationTheory.RateDistortion.GaussianMinimizer
import all InformationTheory.RateDistortion.GaussianSystem
import all InformationTheory.RateDistortion.GibbsSystem
import all InformationTheory.RateDistortion.IndependentSamples
import all InformationTheory.RateDistortion.InterpolationBounds
import all InformationTheory.RateDistortion.MoreError
import all InformationTheory.RateDistortion.OversampledSeries
import all InformationTheory.RateDistortion.RateLagrangian
import all InformationTheory.RateDistortion.SincWindow
import all InformationTheory.RateDistortion.SphereCode
import all InformationTheory.RateDistortion.StationaryRate
import all InformationTheory.RateDistortion.Tauberian
import all InformationTheory.RateDistortion.Variational
import all InformationTheory.RateDistortion.WeightedError
import all InformationTheory.RateDistortion.WhiteError
import all InformationTheory.RateDistortion.WhiteNoiseCovering
import all InformationTheory.RateDistortion.WhiteNoiseDimension
import all InformationTheory.RateDistortion.WhiteNoiseWindow
import all InformationTheory.Sampling.Basic
import all InformationTheory.Sampling.ComplexMeasure
import all InformationTheory.Sources.Blocks
import all InformationTheory.Sources.Equipartition
import all InformationTheory.Sources.FiniteState
import all InformationTheory.Sources.MarkovApproximation
import all InformationTheory.Sources.MostProbable
import all InformationTheory.Sources.StationaryLaw
import all InformationTheory.Sources.TypicalSet
import all InformationTheory.Sources.Unifilar
import all MarkovChains
import all MarkovChains.Basic
import all MarkovChains.Convergence.Basic
import all MarkovChains.Convergence.Contraction
import all MarkovChains.LargeNumbers.SecondMoment
import all MarkovChains.LargeNumbers.TransitionCount
import all MarkovChains.Period.Basic
import all MarkovChains.PerronFrobenius.Basic
import all MarkovChains.Reversible.Basic
import all MarkovChains.Stationary.Basic
import all Shannon1948.Bridges.Channels
import all Shannon1948.Bridges.Ensembles
import all Shannon1948.Bridges.Noiseless
import all Shannon1948.Bridges.ReachableClass
import all Shannon1948.Bridges.Sampling
import all Shannon1948.Bridges.Sources
import all Shannon1948.Defs
import all Shannon1948.Examples.PartI
import all Shannon1948.Examples.PartII
import all Shannon1948.Examples.PartIII
import all Shannon1948.Examples.PartIV
import all Shannon1948.Examples.PartV
import all Shannon1948.Examples.PoissonProcess
import all Shannon1948.Examples.Section13
import all Shannon1948.Examples.Section27
import all Shannon1948.External.Birkhoff1931.ErgodicTheorem
import all Shannon1948.External.FiniteDifferences.Basic
import all Shannon1948.External.Frechet1938.Basic
import all Shannon1948.External.Shannon1949.SamplingTheorem
import all Shannon1948.External.StrongLaw.Basic
import all Shannon1948.Introduction
import all Shannon1948.PartI.Appendix1
import all Shannon1948.PartI.Appendix3
import all Shannon1948.PartI.ExampleD
import all Shannon1948.PartIII.Appendix6
import all Shannon1948.PartIII.Section18
import all Shannon1948.PartIII.Section19
import all Shannon1948.PartIII.Section20
import all Shannon1948.PartIII.Section21
import all Shannon1948.PartIII.Section22
import all Shannon1948.PartIII.Table1
import all Shannon1948.PartIII.Theorem14
import all Shannon1948.PartII.Section11
import all Shannon1948.PartII.Section12
import all Shannon1948.PartII.Section13
import all Shannon1948.PartII.Section14
import all Shannon1948.PartII.Section15
import all Shannon1948.PartII.Section16
import all Shannon1948.PartII.Section17
import all Shannon1948.PartI.Section1
import all Shannon1948.PartI.Section10
import all Shannon1948.PartI.Section11
import all Shannon1948.PartI.Section2
import all Shannon1948.PartI.Section5
import all Shannon1948.PartI.Section6
import all Shannon1948.PartI.Section7
import all Shannon1948.PartI.Section8
import all Shannon1948.PartI.Section9
import all Shannon1948.PartIV.Section23
import all Shannon1948.PartIV.Section24
import all Shannon1948.PartIV.Section25
import all Shannon1948.PartV.Appendix7
import all Shannon1948.PartV.Section26
import all Shannon1948.PartV.Section27
import all Shannon1948.PartV.Section28
import all Shannon1948.Solution

/-!
# Axiom and dependency audit

Run with `lake env lean scripts/Audit.lean` after `lake build`, which builds the modules of this
repository and those that they import. The other modules of the required libraries are built by the
names of the libraries, `lake build MarkovChains InformationTheory`.

For every claim of the paper, this prints the axioms its theorems depend on and the results from
prior work that they use. It then checks every declaration of the libraries and the theorems that
Palomar's comparator checks. The run fails if any of them depends on an axiom other than Lean's
standard `propext`, `Classical.choice` and `Quot.sound` (a `sorry` shows up as the axiom
`sorryAx`). Its table of results is the source of the report's dependency table.

It also writes the *route* of every claim to `.lake/route_deps.tsv`: the other claims that its
proof uses, found by following the proof through the helper lemmas of the libraries and stopping at
the theorems of the lists below. `scripts/route_check.py` compares these routes with the results
that the paper's proofs use, `docs/Shannon1948/paper_routes.tsv`:

    python3 scripts/route_check.py check docs/Shannon1948/paper_routes.tsv \
      --deps .lake/route_deps.tsv --accept docs/Shannon1948/route_differences.tsv

The label of a theorem of the paper's library is the one its docstring names in backticks. Most of
these theorems apply a theorem of the packages `InformationTheory` and `MarkovChains` to the
paper's sources and channels, and the proofs in the packages use one another: the converse of the
coding theorem for a noiseless channel uses the package's bound of the entropy per unit of time,
not `Shannon1948.theorem8`. So `libraryResults` lists, under the label of each claim, the theorems
of the packages that carry its content, and the traversal stops at them too. Their docstrings, those
of `External/` and those of some theorems of the paper's library do not name a label: the lists give
it. The audit warns of a theorem of the paper's library whose docstring has a label and that
`paperResults` does not list.

The library's modules are imported with `import all`, which makes the proofs of their theorems
available: the module system does not export them otherwise. The traversal tests membership in a
precomputed set of the library's constants; looking up each constant's module instead
(`Environment.getModuleIdxFor?`) makes the interpreted script take minutes.

Keep one `import all` line per module of the libraries, each on its own line: a module that is
missing is still imported through the others, but without its proofs, and the audit then misses the
axioms and the routes inside them.
-/

open Lean Elab Command

namespace Audit

/-- The results from prior work, with their labels: the theorems of `External/`, in the terms of
their sources, and the theorems of the packages that state the same results. The traversal stops at
them. -/
meta def externalResults : List (String × Name) :=
  [("ext:finite-differences", ``External.FiniteDifferences.exists_tendsto_div_pow),
   ("ext:finite-differences", ``External.FiniteDifferences.exists_tendsto_of_mean),
   ("ext:finite-differences", ``External.FiniteDifferences.exists_mul_rpow_le_and_le),
   ("ext:frechet:ergodic", ``External.Frechet1938.regular_of_isIrreducible_of_isCircuitGcd_one),
   ("ext:frechet:ergodic", ``Matrix.isPrimitive_iff_isIrreducible_and_isCircuitGcd_one),
   ("ext:frechet:ergodic", ``MarkovChain.exists_isStationary),
   ("ext:frechet:ergodic", ``MarkovChain.IsStationary.eq_of_isIrreducible),
   ("ext:frechet:convergence", ``External.Frechet1938.tendsto_vecMul_pow),
   ("ext:frechet:convergence", ``MarkovChain.tendsto_vecMul_pow),
   ("ext:frechet:convergence", ``MarkovChain.tendsto_pow_apply),
   ("ext:slln-markov", ``External.StrongLaw.ae_tendsto_transitionCount),
   ("ext:slln-markov", ``External.StrongLaw.exists_isMarkovChain),
   ("ext:slln-markov", ``External.StrongLaw.tendsto_sum_pathProb_of_ae),
   ("ext:slln-markov", ``External.StrongLaw.tendsto_sum_pathProb_transitionCount),
   ("ext:slln-markov", ``External.StrongLaw.tendsto_sum_pathProb_visitCount),
   ("ext:slln-markov", ``MarkovChain.ae_tendsto_transitionCount),
   ("ext:ergodic-theorem", ``External.Birkhoff1931.ergodic_theorem),
   ("ext:ergodic-theorem", ``InformationTheory.tendsto_flowAverage_of_isErgodicUnder),
   ("ext:ergodic-theorem", ``InformationTheory.tendsto_birkhoffAverage_of_ergodic),
   ("ext:ergodic-theorem", ``InformationTheory.exists_tendsto_orbitAverage),
   ("ext:shannon1949:sampling", ``External.Shannon1949.theorem1),
   ("ext:shannon1949:sampling", ``External.Shannon1949.hasSum_sinc),
   ("ext:shannon1949:sampling", ``InformationTheory.hasSum_sinc_of_isBandLimited),
   ("ext:shannon1949:sampling", ``InformationTheory.eq_of_isBandLimited_of_sample_eq)]

/-- The claims of the paper, in the order of the paper: the theorems of the paper's library. -/
meta def paperResults : List (String × Name) :=
  [("s0:relay", ``Shannon1948.introduction_relay),
   ("s0:doubling", ``Shannon1948.introduction_doubling_time),
   ("s0:doubling", ``Shannon1948.introduction_two_cards),
   ("s0:doubling", ``Shannon1948.introduction_two_channels),
   ("s0:bits", ``Shannon1948.introduction_bits),
   ("s0:base", ``Shannon1948.introduction_decimal_digit),
   ("s0:base", ``Shannon1948.introduction_change_base),
   ("s1:capacity-def", ``Shannon1948.section1_capacity_exists),
   ("s1:teletype", ``Shannon1948.section1_teletype),
   ("s1:free-durations", ``Shannon1948.section1_free_durations_recurrence),
   ("s1:free-durations", ``Shannon1948.section1_free_durations_root),
   ("s1:free-durations", ``Shannon1948.section1_free_durations_growth),
   ("s1:free-durations", ``Shannon1948.section1_free_durations_capacity),
   ("s1:free-durations", ``Shannon1948.section1_free_durations_asymptotic),
   ("s1:telegraph", ``Shannon1948.section1_telegraph_recurrence),
   ("s1:telegraph", ``Shannon1948.section1_telegraph_capacity),
   ("s1:telegraph", ``Shannon1948.section1_telegraph_value),
   ("thm:1", ``Shannon1948.appendix1_recurrence),
   ("thm:1", ``Shannon1948.theorem1_root),
   ("thm:1", ``Shannon1948.theorem1),
   ("s1:telegraph-det", ``Shannon1948.section1_telegraph_det),
   ("app1:same-start", ``Shannon1948.appendix1_same_start),
   ("app1:same-start", ``Shannon1948.appendix1_same_start_counterexample),
   ("s2:digram", ``Shannon1948.section2_digram),
   ("s2:digram", ``Shannon1948.section2_digram_of_joint),
   ("s2:exampleC", ``Shannon1948.section2_exampleC),
   ("s2:words", ``Shannon1948.exampleD_law),
   ("s2:words", ``Shannon1948.section2_words),
   ("s5:ergodic-graph", ``Shannon1948.section5_exampleD_ergodic),
   ("s5:ergodic-graph", ``Shannon1948.section5_examples_ergodic),
   ("s5:ergodic-graph", ``Shannon1948.section5_ergodic_graph),
   ("s5:periodic", ``Shannon1948.section5_periodic),
   ("s5:periodic", ``Shannon1948.section5_periodic_example),
   ("s5:mixed", ``Shannon1948.section5_mixed),
   ("s5:equilibrium", ``Shannon1948.section5_equilibrium),
   ("s5:convergence", ``Shannon1948.section5_convergence),
   ("s6:grouping-example", ``Shannon1948.section6_grouping_example),
   ("thm:2", ``Shannon1948.theorem2),
   ("thm:2", ``Shannon1948.theorem2_converse),
   ("s6:p1", ``Shannon1948.section6_property1),
   ("s6:p2", ``Shannon1948.section6_property2),
   ("s6:p3", ``Shannon1948.section6_property3),
   ("s6:p4", ``Shannon1948.section6_property4_pair),
   ("s6:p4", ``Shannon1948.section6_property4),
   ("s6:p5", ``Shannon1948.section6_property5),
   ("s6:p6", ``Shannon1948.section6_property6),
   ("s7:source-entropy", ``Shannon1948.section7_source_entropy),
   ("s7:source-entropy", ``Shannon1948.section7_entropy_per_second),
   ("s7:source-entropy", ``Shannon1948.section7_independent),
   ("thm:3", ``Shannon1948.appendix3_lineCount),
   ("thm:3", ``Shannon1948.theorem3),
   ("thm:3", ``Shannon1948.theorem3_entropyRate),
   ("thm:4", ``Shannon1948.theorem4),
   ("thm:4", ``Shannon1948.theorem4_entropyRate),
   ("thm:5", ``Shannon1948.theorem5),
   ("thm:6", ``Shannon1948.theorem6),
   ("s7:FN-markov", ``Shannon1948.section7_FN_markov),
   ("s7:FN-markov", ``Shannon1948.section7_FN_approximation),
   ("s7:redundancy", ``Shannon1948.section7_max_compression),
   ("app3:mixed", ``Shannon1948.appendix3_mixed),
   ("s8:tandem", ``Shannon1948.section8_tandem),
   ("thm:7", ``Shannon1948.theorem7_source),
   ("thm:7", ``Shannon1948.theorem7_weighted_sum),
   ("thm:7", ``Shannon1948.theorem7),
   ("thm:7", ``Shannon1948.theorem7_outputSource),
   ("thm:7", ``Shannon1948.theorem7_input_source),
   ("thm:8", ``Shannon1948.theorem8),
   ("thm:8", ``Shannon1948.theorem8_exists_pos),
   ("thm:8", ``Shannon1948.theorem8_no_pos_solution),
   ("thm:8", ``Shannon1948.theorem8_stationary),
   ("thm:8", ``Shannon1948.theorem8_unique),
   ("thm:9", ``Shannon1948.theorem9),
   ("thm:9", ``Shannon1948.theorem9_entropyRate),
   ("thm:9", ``Shannon1948.theorem9_second_proof),
   ("thm:9", ``Shannon1948.theorem9_converse_entropyRate),
   ("thm:9", ``Shannon1948.theorem9_converse_encoder),
   ("thm:9", ``Shannon1948.theorem9_converse_blockCode_entropyRate),
   ("thm:9", ``Shannon1948.theorem9_converse),
   ("thm:9", ``Shannon1948.theorem9_converse_transmitter),
   ("s9:shannon-code", ``Shannon1948.section9_shannon_code),
   ("s9:shannon-code-rate", ``Shannon1948.section9_shannon_code_rate_entropyRate),
   ("s9:shannon-code-rate", ``Shannon1948.section9_shannon_code_tendsto_entropyRate),
   ("s9:shannon-code-rate", ``Shannon1948.section9_shannon_code_rate),
   ("s9:shannon-code-rate", ``Shannon1948.section9_shannon_code_tendsto),
   ("s9:excess", ``Shannon1948.section9_excess_entropyRate),
   ("s9:excess", ``Shannon1948.section9_excess),
   ("s10:efficiency", ``Shannon1948.section10_efficiency),
   ("s10:efficiency", ``Shannon1948.section10_efficiency_ratio),
   ("s10:delay", ``Shannon1948.section10_delay_matching),
   ("s10:delay", ``Shannon1948.section10_delay),
   ("s10:delay", ``Shannon1948.section10_delay_digits),
   ("s10:delay", ``Shannon1948.section10_delay_thirds),
   ("s10:good-code", ``Shannon1948.section10_good_code),
   ("s10:one-message", ``Shannon1948.section10_one_message),
   ("s10:one-message", ``Shannon1948.section10_one_sequence),
   ("s10:retained-statistics", ``Shannon1948.section10_maximum_entropy_source),
   ("s10:retained-statistics", ``Shannon1948.section10_retained_statistics),
   ("s10:retained-statistics", ``Shannon1948.section10_letter_frequencies),
   ("s10:retained-statistics", ``Shannon1948.section10_alphabet_only),
   ("s11:example1", ``Shannon1948.section11_example1_entropy),
   ("s11:example1", ``Shannon1948.section11_example1_shannon_code),
   ("s11:example1", ``Shannon1948.section11_example1_length),
   ("s11:example1", ``Shannon1948.section11_example1_digits),
   ("s11:example1", ``Shannon1948.section11_example1_relative_entropy),
   ("s11:example1", ``Shannon1948.section11_example1_compression),
   ("s11:example2", ``Shannon1948.section11_example2_entropy),
   ("s11:example2", ``Shannon1948.section11_example2_approx),
   ("s11:example2", ``Shannon1948.section11_example2_decodable),
   ("s11:example2", ``Shannon1948.section11_example2_runs),
   ("s11:chain", ``Shannon1948.section11_chain),
   ("s11:chain", ``Shannon1948.section11_chain_rate),
   ("s11:noiseless", ``Shannon1948.section11_noiseless),
   ("s12:bsc-example", ``Shannon1948.section12_bsc_example),
   ("s12:bsc-example", ``Shannon1948.section12_bsc_example_extreme),
   ("thm:10", ``Shannon1948.theorem10),
   ("thm:10", ``Shannon1948.theorem10_converse),
   ("thm:10", ``Shannon1948.theorem10_counterexample_zero),
   ("thm:10", ``Shannon1948.theorem10_counterexample),
   ("s12:correction-ineq", ``Shannon1948.section12_correction_ineq),
   ("s12:correction-example", ``Shannon1948.section12_correction_example),
   ("s12:rate-forms", ``Shannon1948.section12_rate_forms),
   ("s12:rate-forms", ``Shannon1948.section12_rate_forms_rate),
   ("s12:capacity-def", ``Shannon1948.section12_capacity_exists),
   ("s12:capacity-def", ``Shannon1948.section12_capacity_indecomposable),
   ("s12:capacity-def", ``Shannon1948.section12_capacity_noiseless),
   ("s12:capacity-def", ``Shannon1948.section12_capacity_noiseless_constrained),
   ("thm:11", ``Shannon1948.theorem11),
   ("thm:11", ``Shannon1948.theorem11_one_block),
   ("thm:11", ``Shannon1948.theorem11_indecomposable),
   ("thm:11", ``Shannon1948.theorem11_memoryless),
   ("thm:11", ``Shannon1948.theorem11_converse_transducer),
   ("thm:11", ``Shannon1948.section13_fig9),
   ("s13:fig9-line", ``Shannon1948.section13_fig9_line),
   ("s13:fig9-line", ``Shannon1948.section13_fig9_line_finite_iff),
   ("s13:fig9-line", ``Shannon1948.section13_fig9_line_binarySymmetric),
   ("thm:11", ``Shannon1948.lockingChannel_decomposable),
   ("thm:11", ``Shannon1948.lockingChannel_capacity),
   ("thm:11", ``Shannon1948.theorem11_counterexample),
   ("thm:11", ``Shannon1948.gateChannel_capacity),
   ("thm:11", ``Shannon1948.theorem11_memory_counterexample),
   ("s13:almost-all", ``Shannon1948.section13_almost_all_average),
   ("s13:almost-all", ``Shannon1948.section13_almost_all),
   ("s14:delay", ``Shannon1948.section14_delay),
   ("s14:delay", ``Shannon1948.section14_delay_two_messages),
   ("thm:12", ``Shannon1948.theorem12_direct),
   ("thm:12", ``Shannon1948.theorem12),
   ("thm:12", ``Shannon1948.theorem12_memoryless),
   ("thm:12", ``Shannon1948.theorem12_counterexample),
   ("thm:12", ``Shannon1948.theorem12_converse_counterexample),
   ("s15:example", ``Shannon1948.section15_entropies),
   ("s15:example", ``Shannon1948.section15_lagrange),
   ("s15:example", ``Shannon1948.section15_capacity),
   ("s15:example", ``Shannon1948.section15_extreme_cases),
   ("s15:example", ``Shannon1948.section15_intermediate),
   ("s16:dmc-lagrange", ``Shannon1948.section16_capacity_formula),
   ("s16:dmc-lagrange", ``Shannon1948.section16_lagrange),
   ("s16:dmc-lagrange", ``Shannon1948.section16_lagrange_sufficient),
   ("s16:dmc-lagrange", ``Shannon1948.section16_inverse_formula),
   ("s16:dmc-lagrange", ``Shannon1948.section16_inverse_formula_converse),
   ("s16:symmetric", ``Shannon1948.section16_symmetric),
   ("s16:symmetric", ``Shannon1948.section16_fig12a),
   ("s16:symmetric", ``Shannon1948.section16_fig12b),
   ("s16:symmetric", ``Shannon1948.section16_fig12c),
   ("s16:groups", ``Shannon1948.section16_groups),
   ("s17:hamming", ``Shannon1948.section17_capacity),
   ("s17:hamming", ``Shannon1948.section17_hamming),
   ("s17:hamming", ``Shannon1948.section17_hamming_rate),
   ("s17:hamming", ``Shannon1948.hammingBitChannel_blockProb),
   ("s17:hamming", ``Shannon1948.section17_capacity_symbol),
   ("s17:hamming", ``Shannon1948.section17_rate_le),
   ("s17:hamming", ``Shannon1948.section17_capacity_symbol_all),
   ("s17:hamming", ``Shannon1948.section17_hamming_symbol),
   ("s18:examples", ``Shannon1948.section18_sine_stationary),
   ("s18:examples", ``Shannon1948.section18_sine_ergodic),
   ("s18:examples", ``Shannon1948.section18_amplitudeSine_stationary),
   ("s18:examples", ``Shannon1948.section18_amplitudeSine_invariant_subset),
   ("s18:examples", ``Shannon1948.section18_amplitudeSine_not_ergodic),
   ("s18:examples", ``Shannon1948.section18_sumOfSines_stationary),
   ("s18:examples", ``Shannon1948.section18_finite_stationary_iff),
   ("s18:examples", ``Shannon1948.section18_sine_ergodic_continuous),
   ("s18:examples", ``Shannon1948.section18_whiteNoise_converges),
   ("s18:examples", ``Shannon1948.section18_whiteNoise_sample),
   ("s18:examples", ``Shannon1948.section18_whiteNoise_covariance),
   ("s18:examples", ``Shannon1948.section18_whiteNoise_stationary),
   ("s18:examples", ``Shannon1948.section18_whiteNoise_ergodic),
   ("s18:examples", ``Shannon1948.section18_shotNoise_converges),
   ("s18:examples", ``Shannon1948.section18_shotNoise_stationary),
   ("s18:examples", ``Shannon1948.section18_shotNoise_ergodic),
   ("s18:ergodic-theorem", ``Shannon1948.section18_ergodic_theorem),
   ("s18:ergodic-theorem", ``Shannon1948.section18_sine_time_average),
   ("s18:invariant", ``Shannon1948.section18_invariant_stationary),
   ("s18:invariant", ``Shannon1948.section18_invariant_ergodic),
   ("s18:invariant", ``Shannon1948.section18_filter_invariant),
   ("s18:invariant", ``Shannon1948.section18_rectifier_invariant),
   ("s18:invariant", ``Shannon1948.section18_modulation_not_invariant),
   ("s18:invariant", ``Shannon1948.section18_modulation_invariant_period),
   ("s18:invariant", ``Shannon1948.section18_rectifier_stationary),
   ("s18:invariant", ``Shannon1948.section18_rectifier_ergodic),
   ("s18:invariant", ``Shannon1948.section18_invariant_stationary_continuous),
   ("s18:invariant", ``Shannon1948.section18_invariant_ergodic_continuous),
   ("s18:invariant", ``Shannon1948.section18_filter_stationary),
   ("s18:invariant", ``Shannon1948.section18_filter_ergodic),
   ("thm:13", ``Shannon1948.theorem13),
   ("thm:13", ``Shannon1948.theorem13_of_hasFrequenciesBelow),
   ("thm:13", ``Shannon1948.theorem13_sin),
   ("thm:13", ``Shannon1948.section19_band_edge),
   ("thm:13", ``Shannon1948.theorem13_of_fourier),
   ("s19:orthogonal", ``Shannon1948.section19_orthogonal),
   ("s19:coordinates", ``Shannon1948.section19_coordinates_injective),
   ("s19:coordinates", ``Shannon1948.section19_coordinates_surjective),
   ("s19:sphere", ``Shannon1948.section19_duration_dimension),
   ("s19:sphere", ``Shannon1948.section19_sphere),
   ("s20:p1", ``Shannon1948.section20_property1),
   ("s20:p1", ``Shannon1948.section20_property1_uniform),
   ("s20:p2", ``Shannon1948.section20_property2),
   ("s20:p2", ``Shannon1948.section20_property2_eq_iff),
   ("s20:p3", ``Shannon1948.section20_property3),
   ("s20:p4", ``Shannon1948.section20_property4),
   ("s20:p5", ``Shannon1948.section20_property5_condition),
   ("s20:p5", ``Shannon1948.section20_property5_solution),
   ("s20:p5", ``Shannon1948.section20_property5),
   ("s20:p5", ``Shannon1948.section20_property5_eq_iff),
   ("s20:p5", ``Shannon1948.section20_property5_dim),
   ("s20:p5", ``Shannon1948.section20_property5_dim_solution),
   ("s20:p5", ``Shannon1948.section20_property5_dim_eq_iff),
   ("s20:p5", ``Shannon1948.section20_property5_dim_moments),
   ("s20:p6", ``Shannon1948.section20_property6),
   ("s20:p6", ``Shannon1948.section20_property6_dim),
   ("s20:p7", ``Shannon1948.section20_property7),
   ("s20:p7", ``Shannon1948.section20_property7_solution),
   ("s20:p7", ``Shannon1948.section20_property7_eq_iff),
   ("s20:p8", ``Shannon1948.section20_property8),
   ("s20:p8", ``Shannon1948.section20_property8_negative),
   ("s20:p8", ``Shannon1948.section20_property8_difference),
   ("s20:p8", ``Shannon1948.section20_rate_nonneg),
   ("s20:p9", ``Shannon1948.section20_property9),
   ("s20:p9", ``Shannon1948.section20_property9_rotation),
   ("s20:p9", ``Shannon1948.section20_property9_measurePreserving),
   ("s21:entropy-rate", ``Shannon1948.section21_samples_stationary),
   ("s21:entropy-rate", ``Shannon1948.section21_entropy_per_second),
   ("s21:entropy-rate", ``Shannon1948.section21_white_noise),
   ("s21:entropy-rate", ``Shannon1948.section21_white_noise_max),
   ("s21:aep", ``Shannon1948.Examples.section21_sine_samples_not_ergodic),
   ("s21:aep", ``Shannon1948.section21_aep),
   ("s21:aep", ``Shannon1948.section21_aep_of_ergodicSequence),
   ("s21:aep", ``Shannon1948.section21_whiteNoise_hypotheses),
   ("s21:aep", ``Shannon1948.section21_aep_whiteNoise),
   ("s21:volume", ``Shannon1948.section21_volume),
   ("s21:volume", ``Shannon1948.section21_volume_whiteNoise),
   ("s21:volume", ``Shannon1948.section21_volume_of_ergodicSequence),
   ("s21:white-sphere", ``Shannon1948.section21_white_density),
   ("s21:white-sphere", ``Shannon1948.section21_white_outside_sphere),
   ("s21:white-sphere", ``Shannon1948.section21_white_inside_sphere),
   ("s21:white-sphere", ``Shannon1948.section21_white_sphere_volume),
   ("s21:entropy-power", ``Shannon1948.section21_entropy_power_def),
   ("s21:entropy-power", ``Shannon1948.section21_entropy_power_white),
   ("s21:entropy-power", ``Shannon1948.section21_entropy_power_volume),
   ("s21:entropy-power", ``Shannon1948.section21_entropy_power_le),
   ("thm:14", ``Shannon1948.theorem14_frequency),
   ("thm:14", ``Shannon1948.theorem14_jacobian),
   ("thm:14", ``Shannon1948.theorem14_block),
   ("thm:14", ``Shannon1948.theorem14_jacobian_limit),
   ("thm:14", ``Shannon1948.theorem14_cyclic),
   ("thm:14", ``Shannon1948.theorem14),
   ("thm:14", ``Shannon1948.theorem14_of_hasBlockDensities),
   ("thm:14", ``Shannon1948.theorem14_neg_infinity),
   ("thm:14", ``Shannon1948.theorem14_of_summable),
   ("thm:14", ``Shannon1948.theorem14_entropyPower),
   ("thm:14", ``Shannon1948.theorem14_entropyPower_of_summable),
   ("thm:14", ``Shannon1948.theorem14_decibel),
   ("thm:14", ``Shannon1948.theorem14_whiteNoise_triangle),
   ("thm:14", ``Shannon1948.theorem14_whiteNoise_halfBand),
   ("s22:table1", ``Shannon1948.table1_factor_band),
   ("s22:table1", ``Shannon1948.table1_row1_factor),
   ("s22:table1", ``Shannon1948.table1_row1_decibel),
   ("s22:table1", ``Shannon1948.table1_row1_impulse),
   ("s22:table1", ``Shannon1948.table1_row2_factor),
   ("s22:table1", ``Shannon1948.table1_row2_decibel),
   ("s22:table1", ``Shannon1948.table1_row2_impulse),
   ("s22:table1", ``Shannon1948.table1_row3_factor),
   ("s22:table1", ``Shannon1948.table1_row3_factor_approx),
   ("s22:table1", ``Shannon1948.table1_row3_decibel),
   ("s22:table1", ``Shannon1948.table1_row3_impulse),
   ("s22:table1", ``Shannon1948.table1_row4_factor),
   ("s22:table1", ``Shannon1948.table1_row4_decibel),
   ("s22:table1", ``Shannon1948.table1_row4_impulse),
   ("s22:table1", ``Shannon1948.table1_row5_factor),
   ("s22:table1", ``Shannon1948.table1_row5_decibel),
   ("s22:table1", ``Shannon1948.table1_row5_impulse),
   ("s22:table1", ``Shannon1948.table1_rearrangement),
   ("s22:table1", ``Shannon1948.table1_linear),
   ("s22:table1", ``Shannon1948.table1_sawtooth),
   ("s22:table1", ``Shannon1948.table1_reciprocal),
   ("s22:table1", ``Shannon1948.table1_reciprocal_linear),
   ("s22:table1", ``Shannon1948.table1_rpow),
   ("s22:convolution", ``Shannon1948.section22_convolution),
   ("thm:15", ``Shannon1948.appendix6_theorem15),
   ("thm:15", ``Shannon1948.appendix6_entropyPower_le),
   ("thm:15", ``Shannon1948.appendix6_white_noise),
   ("thm:15", ``Shannon1948.appendix6_convolution_normal),
   ("thm:15", ``Shannon1948.appendix6_gaussian),
   ("thm:15", ``Shannon1948.appendix6_gaussian_iff),
   ("thm:15", ``Shannon1948.appendix6_gaussian_lt),
   ("thm:15", ``Shannon1948.appendix6_variation),
   ("thm:15", ``Shannon1948.appendix6_multiply_integrate),
   ("thm:15", ``Shannon1948.appendix6_integral_log),
   ("thm:15", ``Shannon1948.appendix6_ratio),
   ("thm:15", ``Shannon1948.appendix6_multiplier),
   ("thm:15", ``Shannon1948.appendix6_stationary_iff),
   ("thm:15", ``Shannon1948.appendix6_printed_ratio_false),
   ("thm:15", ``Shannon1948.appendix6_printed_condition_false),
   ("thm:15", ``Shannon1948.theorem15),
   ("s22:small-signal", ``Shannon1948.section22_small_signal),
   ("s22:small-signal", ``Shannon1948.section22_gaussian_entropy_power),
   ("s22:small-signal", ``Shannon1948.section22_gaussian_entropy_power_approx),
   ("s22:small-signal", ``Shannon1948.section22_small_signal_upper),
   ("s23:capacity-def", ``Shannon1948.section23_rate),
   ("s23:capacity-def", ``Shannon1948.section23_capacity),
   ("s23:capacity-def", ``Shannon1948.section23_coordinate_independent),
   ("s23:capacity-def", ``Shannon1948.section23_capacity_coordinate_independent),
   ("s23:capacity-def", ``Shannon1948.section23_lower_dimension),
   ("s23:quantization", ``Shannon1948.section23_discrete_subdivisions),
   ("s23:quantization", ``Shannon1948.section23_limit_of_subdivisions),
   ("s23:data-processing", ``Shannon1948.section23_data_processing),
   ("s23:data-processing", ``Shannon1948.section23_rate_le_capacity),
   ("s23:coding", ``Shannon1948.section23_coding),
   ("s23:coding", ``Shannon1948.section23_information_stability_necessary),
   ("s23:coding", ``Shannon1948.section23_coding_memoryless),
   ("s23:coding", ``Shannon1948.section23_information_stable_memoryless),
   ("s23:coding", ``Shannon1948.section23_coding_converse),
   ("s23:coding", ``Shannon1948.section23_coding_converse_cost),
   ("s23:coding", ``Shannon1948.section23_coding_converse_signals),
   ("s23:coding", ``Shannon1948.section23_random_variance),
   ("s23:coding", ``Shannon1948.section23_continuity_not_sufficient),
   ("s23:coding", ``Shannon1948.section24_coding_gaussian),
   ("s23:coding", ``Shannon1948.section24_information_stable_gaussian),
   ("thm:16", ``Shannon1948.section23_additive),
   ("thm:16", ``Shannon1948.theorem16),
   ("thm:16", ``Shannon1948.theorem16_rate),
   ("thm:16", ``Shannon1948.theorem16_capacity),
   ("thm:16", ``Shannon1948.theorem16_capacity_power),
   ("thm:17", ``Shannon1948.theorem17),
   ("thm:17", ``Shannon1948.theorem17_per_second),
   ("thm:17", ``Shannon1948.section24_white_input),
   ("s24:operational", ``Shannon1948.theorem17_achievable),
   ("s24:operational", ``Shannon1948.theorem17_converse_digits),
   ("s24:operational", ``Shannon1948.theorem17_converse),
   ("s24:white-approximation", ``Shannon1948.section24_white_transmitted),
   ("s24:white-approximation", ``Shannon1948.section24_white_approximation),
   ("s24:random-code", ``Shannon1948.section24_most_probable),
   ("s24:random-code", ``Shannon1948.section24_random_code),
   ("s24:no-white-output", ``Shannon1948.section24_no_white_output),
   ("thm:18", ``Shannon1948.theorem18_exists),
   ("thm:18", ``Shannon1948.theorem18),
   ("s24:asymptotic", ``Shannon1948.section24_asymptotic),
   ("s24:asymptotic", ``Shannon1948.section24_white_noise),
   ("s24:asymptotic", ``Shannon1948.section24_gaussian_noise),
   ("thm:19", ``Shannon1948.theorem19),
   ("thm:19", ``Shannon1948.theorem19_converges),
   ("thm:19", ``Shannon1948.theorem19_limit),
   ("thm:19", ``Shannon1948.theorem19_iid),
   ("thm:19", ``Shannon1948.theorem19_gaussian),
   ("thm:19", ``Shannon1948.theorem19_counterexample),
   ("thm:19", ``Shannon1948.theorem19_printed_claim_false),
   ("thm:20", ``Shannon1948.theorem20_lower),
   ("thm:20", ``Shannon1948.theorem20_upper),
   ("thm:20", ``Shannon1948.theorem20_small),
   ("thm:20", ``Shannon1948.section25_capacity_ratio),
   ("s25:entropy-max", ``Shannon1948.section25_peak_max_entropy),
   ("s25:entropy-max", ``Shannon1948.section25_peak_received_near_maximum),
   ("s25:peak-average", ``Shannon1948.section25_le_average),
   ("s25:peak-average", ``Shannon1948.section25_peak_subset_average),
   ("s25:sample-max", ``Shannon1948.section25_sample_max_entropy),
   ("s25:sample-max", ``Shannon1948.section25_received_entropy),
   ("s25:sample-max", ``Shannon1948.section25_received_near_maximum),
   ("s25:triangle-filter", ``Shannon1948.section25_pulse),
   ("s25:triangle-filter", ``Shannon1948.section25_unit_dc),
   ("s25:triangle-filter", ``Shannon1948.section25_peak_limited),
   ("s25:triangle-filter", ``Shannon1948.section25_gain),
   ("s25:triangle-filter", ``Shannon1948.section25_output_entropy),
   ("s26:rate-increases", ``Shannon1948.section26_rate_requirement),
   ("s26:rate-increases", ``Shannon1948.section26_rate_increases),
   ("s26:rate-increases", ``Shannon1948.section26_rate_increases_per_second),
   ("s26:rate-increases", ``Shannon1948.section26_rate_errorFrequency),
   ("s26:exact-recovery", ``Shannon1948.section26_exact_recovery),
   ("s26:exact-recovery", ``Shannon1948.section26_exact_recovery_capacity),
   ("s26:simple-ordering", ``Shannon1948.section26_simple_ordering_not_numerical),
   ("s26:simple-ordering", ``Shannon1948.section26_simple_ordering),
   ("s26:fidelity-representation", ``Shannon1948.section26_fidelity_representation),
   ("s26:fidelity-representation", ``Shannon1948.section26_fidelity_representation_fails),
   ("s26:fidelity-representation", ``Shannon1948.section26_fidelity_representation_flow),
   ("s26:fidelity-representation", ``Shannon1948.section26_fidelity_representation_time),
   ("s26:fidelity-representation", ``Shannon1948.section26_fidelity_representation_filter),
   ("s26:fidelity-representation", ``Shannon1948.section26_fidelity_representation_ergodic),
   ("s26:not-metric", ``Shannon1948.section26_not_metric),
   ("s26:examples", ``Shannon1948.rmsEvaluation_eq_lintegral),
   ("s26:examples", ``Shannon1948.rmsEvaluation_eq_ofReal),
   ("s26:examples", ``Shannon1948.weightedRmsEvaluation_eq_rmsEvaluation),
   ("s26:examples", ``Shannon1948.section26_frequency_weights),
   ("s26:examples", ``Shannon1948.absEvaluation_eq_ofReal),
   ("s26:examples", ``Shannon1948.section26_abs_samples),
   ("s26:examples", ``Shannon1948.section26_abs_not_average),
   ("s26:examples", ``Shannon1948.section26_rms_euclidean),
   ("s27:rate-def", ``Shannon1948.section27_rate),
   ("thm:21", ``Shannon1948.theorem21_general),
   ("thm:21", ``Shannon1948.theorem21_exists),
   ("thm:21", ``Shannon1948.theorem21_ergodic_systems),
   ("thm:21", ``Shannon1948.theorem21),
   ("thm:21", ``Shannon1948.theorem21_channel),
   ("thm:21", ``Shannon1948.theorem21_channel_of_informationStable),
   ("thm:21", ``Shannon1948.theorem21_whiteNoise),
   ("thm:21", ``Shannon1948.theorem21_converse_system),
   ("thm:21", ``Shannon1948.theorem21_converse),
   ("thm:21", ``Shannon1948.theorem21_channel_converse),
   ("thm:21", ``Shannon1948.section27_convex),
   ("thm:21", ``Shannon1948.section27_coercive),
   ("thm:21", ``Shannon1948.section27_whiteNoise),
   ("thm:21", ``Shannon1948.theorem21_memoryless),
   ("thm:21", ``Shannon1948.theorem21_converse_memoryless),
   ("thm:21", ``Shannon1948.theorem21_counterexample_reference),
   ("thm:21", ``Shannon1948.theorem21_counterexample_ergodic),
   ("thm:21", ``Shannon1948.theorem21_counterexample_channel),
   ("thm:21", ``Shannon1948.theorem21_converse_counterexample),
   ("thm:21", ``Shannon1948.theorem21_counterexample_zero_capacity),
   ("thm:21", ``Shannon1948.theorem21_counterexample_equal_rate),
   ("s28:min-max", ``Shannon1948.section28_rate_capacity),
   ("s28:variational", ``Shannon1948.section28_first_variation),
   ("s28:variational", ``Shannon1948.section28_lagrange),
   ("s28:variational", ``Shannon1948.section28_variational_general),
   ("s28:variational", ``Shannon1948.section28_variational),
   ("s28:variational", ``Shannon1948.section28_required_fidelity_general),
   ("s28:variational", ``Shannon1948.section28_required_fidelity),
   ("s28:variational", ``Shannon1948.section28_partial_solution),
   ("s28:variational", ``Shannon1948.section28_minimizer_attains),
   ("s28:variational", ``Shannon1948.section28_difference),
   ("s28:variational", ``Shannon1948.section28_difference_whiteNoise),
   ("s28:variational", ``Shannon1948.section28_difference_counterexample),
   ("s28:max-equivocation", ``Shannon1948.section28_max_equivocation),
   ("s28:max-equivocation", ``Shannon1948.section28_max_equivocation_attained),
   ("thm:22", ``Shannon1948.theorem22),
   ("thm:22", ``Shannon1948.theorem22_attained),
   ("thm:22", ``Shannon1948.theorem22_per_second),
   ("thm:23", ``Shannon1948.theorem23_block),
   ("thm:23", ``Shannon1948.theorem23_lower),
   ("thm:23", ``Shannon1948.theorem23_upper_gaussian_system),
   ("thm:23", ``Shannon1948.theorem23_sphere_code),
   ("thm:23", ``Shannon1948.theorem23_counterexample_one_sphere),
   ("thm:23", ``Shannon1948.theorem23_amplitude_code),
   ("thm:23", ``Shannon1948.theorem23_upper),
   ("thm:23", ``Shannon1948.theorem23),
   ("app7:refinement", ``Shannon1948.appendix7_approximation),
   ("app7:refinement", ``Shannon1948.appendix7_inequality),
   ("app7:refinement", ``Shannon1948.appendix7_replacement),
   ("app7:refinement", ``Shannon1948.appendix7_refinement),
   ("app7:refinement", ``Shannon1948.appendix7_directed),
   ("app7:lub", ``Shannon1948.appendix7_lub),
   ("app7:lub", ``Shannon1948.appendix7_countable_divisions),
   ("app7:lub", ``Shannon1948.appendix7_continuous),
   ("app7:lub", ``Shannon1948.appendix7_continuous_top),
   ("app7:lub", ``Shannon1948.appendix7_discrete),
   ("app7:lub", ``Shannon1948.appendix7_neither_discrete_nor_continuous),
   ("app7:invariance", ``Shannon1948.appendix7_one_to_one),
   ("app7:invariance", ``Shannon1948.appendix7_function),
   ("app7:invariance", ``Shannon1948.appendix7_statistical),
   ("app7:dimension-rate", ``Shannon1948.appendix7_dimension_rate),
   ("app7:dimension-rate", ``Shannon1948.appendix7_numbers_sufficient),
   ("app7:dimension-rate", ``Shannon1948.appendix7_dimension_rate_le),
   ("app7:dimension-rate", ``Shannon1948.appendix7_dimension_rate_whiteNoise),
   ("app7:dimension-rate", ``Shannon1948.appendix7_dimension_rate_le_attained)]

/-- The theorems of the packages that carry the claims of the paper, in the order of the paper. -/
meta def libraryResults : List (String × Name) :=
  [("s1:capacity-def", ``InformationTheory.ConstrainedChannel.exists_hasCapacity),
   ("thm:1", ``InformationTheory.ConstrainedChannel.exists_isGreatest_det),
   ("thm:1", ``InformationTheory.ConstrainedChannel.hasCapacity_log),
   ("app1:same-start", ``InformationTheory.ConstrainedChannel.tendsto_log_numSignalsFrom),
   ("s5:ergodic-graph", ``InformationTheory.UnifilarSource.ae_tendsto_wordFrequency),
   ("s5:periodic", ``MarkovChain.IsStationary.cyclicClass),
   ("s5:periodic", ``Matrix.IsIrreducible.exists_cyclicClass),
   ("s5:mixed", ``MarkovChain.IsStationary.exists_eq_sum_closedClasses),
   ("s5:equilibrium", ``MarkovChain.isStationary_iff_sum_pathProb_cons),
   ("thm:2", ``InformationTheory.eq_neg_mul_sum_log_of_satisfiesGrouping),
   ("thm:2", ``InformationTheory.satisfiesGrouping_neg_mul_sum_log),
   ("s6:p1", ``InformationTheory.entropy_eq_zero_iff),
   ("s6:p1", ``InformationTheory.entropy_pos),
   ("s6:p2", ``InformationTheory.entropy_le_log_card),
   ("s6:p2", ``InformationTheory.entropy_uniform),
   ("s6:p3", ``InformationTheory.entropy_le_entropy_marginalFst_add),
   ("s6:p4", ``InformationTheory.entropy_lt_entropy_update),
   ("s6:p4", ``InformationTheory.entropy_le_entropy_mulVec),
   ("s6:p5", ``InformationTheory.condEntropy_eq_entropy_sub),
   ("s6:p6", ``InformationTheory.condEntropy_le_entropy_marginalSnd),
   ("s6:p6", ``InformationTheory.condEntropy_le_condEntropy_sum),
   ("s7:source-entropy", ``InformationTheory.UnifilarSource.entropy_eq),
   ("thm:3", ``InformationTheory.UnifilarSource.tendsto_sum_probFrom_not_typical_of_lineCount),
   ("thm:3", ``InformationTheory.UnifilarSource.isEquipartitioned_wordProb_of_lineCount),
   ("thm:3", ``InformationTheory.UnifilarSource.isEquipartitioned_wordProb),
   ("thm:3", ``InformationTheory.UnifilarSource.tendsto_sum_wordProb_not_typical),
   ("thm:3", ``InformationTheory.FiniteStateSource.isEquipartitioned_letterLaw),
   ("thm:3", ``InformationTheory.HMMKernel.isEquipartitioned_law),
   ("thm:3", ``InformationTheory.HMMKernel.exists_isEquipartitioned_law),
   ("thm:3", ``InformationTheory.HMMKernel.exists_isEquipartitioned_law_map),
   ("thm:3", ``InformationTheory.exists_tendsto_integral_abs_orbitLaw),
   ("thm:3", ``InformationTheory.HMMKernel.exists_isEquipartitioned_pairLaw),
   ("thm:4", ``InformationTheory.UnifilarSource.tendsto_log_numToAccumulate),
   ("thm:4", ``InformationTheory.FiniteStateSource.tendsto_log_numToAccumulate),
   ("thm:4", ``InformationTheory.IsEquipartitioned.tendsto_log_numToAccumulate),
   ("thm:5", ``InformationTheory.UnifilarSource.antitone_blockEntropy),
   ("thm:5", ``InformationTheory.UnifilarSource.tendsto_blockEntropy),
   ("thm:5", ``InformationTheory.IsEquipartitioned.tendsto_lawBlockEntropy),
   ("thm:5", ``InformationTheory.IsStationaryLaw.antitone_lawBlockEntropy),
   ("thm:6", ``InformationTheory.UnifilarSource.antitone_condLetterEntropy),
   ("thm:6", ``InformationTheory.UnifilarSource.blockEntropy_eq_sum),
   ("thm:6", ``InformationTheory.UnifilarSource.condLetterEntropy_eq),
   ("thm:6", ``InformationTheory.UnifilarSource.condLetterEntropy_le_blockEntropy),
   ("thm:6", ``InformationTheory.IsConsistentLaw.lawBlockEntropy_eq_sum),
   ("thm:6", ``InformationTheory.IsConsistentLaw.lawCondEntropy_eq),
   ("thm:6", ``InformationTheory.IsStationaryLaw.lawCondEntropy_succ_le),
   ("thm:6", ``InformationTheory.IsStationaryLaw.lawCondEntropy_le_lawBlockEntropy),
   ("thm:6", ``InformationTheory.IsStationaryLaw.exists_tendsto),
   ("s8:tandem", ``InformationTheory.Transducer.outputFrom_comp),
   ("thm:7", ``InformationTheory.Transducer.exists_finiteStateSource_letterLaw_eq_outputLaw),
   ("thm:7", ``InformationTheory.Transducer.exists_tendsto_outputEntropy),
   ("thm:7", ``InformationTheory.Transducer.sum_mul_entropyMap_out_le),
   ("thm:8", ``InformationTheory.ConstrainedChannel.isGreatest_entropyPerTime),
   ("thm:8", ``InformationTheory.ConstrainedChannel.entropyPerTime_le),
   ("thm:8", ``InformationTheory.ConstrainedChannel.entropyPerTime_maxEntropicProb),
   ("thm:8", ``InformationTheory.ConstrainedChannel.eq_maxEntropicProb_of_entropyPerTime_eq),
   ("thm:8", ``InformationTheory.ConstrainedChannel.exists_pos_maxEntropicVector),
   ("thm:8", ``InformationTheory.ConstrainedChannel.exists_pos_maxEntropicCovector),
   ("thm:8", ``InformationTheory.ConstrainedChannel.isStationary_maxEntropicProb),
   ("thm:8", ``InformationTheory.ConstrainedChannel.exists_entropyMap_le),
   ("thm:8", ``InformationTheory.ConstrainedChannel.entropy_le_mul_meanDuration_letter),
   ("thm:9", ``InformationTheory.ConstrainedChannel.BlockCode.exists_rate_ge),
   ("thm:9",
    ``InformationTheory.ConstrainedChannel.BlockCode.exists_rate_ge_of_tendsto_shannonLength),
   ("thm:9", ``InformationTheory.ConstrainedChannel.BlockCode.rate_le),
   ("thm:9", ``InformationTheory.ConstrainedChannel.BlockCode.rate_le_of_tendsto),
   ("thm:9", ``InformationTheory.ConstrainedChannel.BlockCode.mul_entropy_le_mul_meanDuration),
   ("thm:9", ``InformationTheory.ConstrainedChannel.eventually_div_meanDuration_le),
   ("thm:9", ``InformationTheory.ConstrainedChannel.eventually_div_meanOutputDuration_le),
   ("s9:shannon-code", ``InformationTheory.isPrefixFree_shannonCodeword),
   ("s9:shannon-code", ``InformationTheory.not_isPrefix_shannonCodeword),
   ("s9:shannon-code", ``InformationTheory.shannonLength_spec),
   ("s9:shannon-code", ``InformationTheory.two_pow_le_and_lt),
   ("s9:shannon-code-rate", ``InformationTheory.entropy_le_sum_shannonLength_mul),
   ("s9:shannon-code-rate", ``InformationTheory.sum_shannonLength_mul_le),
   ("s10:efficiency", ``InformationTheory.ConstrainedChannel.BlockCode.tendsto_signalEntropy_div),
   ("s10:delay",
    ``InformationTheory.ConstrainedChannel.BlockCode.entropy_eq_mul_meanDuration_iff),
   ("s10:delay", ``InformationTheory.ConstrainedChannel.BlockCode.exists_pos_entropy_add_le),
   ("s10:delay", ``InformationTheory.ConstrainedChannel.BlockCode.exists_pos_rate_le),
   ("app3:mixed", ``InformationTheory.tendsto_log_numToAccumulate_mixedLaw),
   ("s10:retained-statistics", ``InformationTheory.IsStationaryLaw.le_entropy_markovSource),
   ("s10:retained-statistics", ``InformationTheory.IsStationaryLaw.eq_markovSource),
   ("s10:retained-statistics",
    ``InformationTheory.ConstrainedChannel.BlockCode.exists_forall_meanDuration_le),
   ("s11:chain", ``InformationTheory.FiniteStateChannel.rates_eq),
   ("s11:noiseless", ``InformationTheory.FiniteStateChannel.IsNoiseless.blockProb_eq_zero),
   ("thm:10", ``InformationTheory.FiniteStateChannel.exists_correctionErrorFreq_lt),
   ("thm:10", ``InformationTheory.FiniteStateChannel.le_correctionErrorFreq),
   ("s12:correction-ineq", ``InformationTheory.condEntropy_sub_condEntropy_le),
   ("s12:correction-ineq", ``InformationTheory.condEntropy_sum_le),
   ("s12:correction-ineq", ``InformationTheory.condEntropy_sum_le_entropy),
   ("s12:rate-forms", ``InformationTheory.MemorylessChannel.mutualInfoOf_eq),
   ("s12:rate-forms", ``InformationTheory.mutualInfo_eq_entropy_add),
   ("s12:capacity-def", ``InformationTheory.FiniteStateChannel.exists_isCapacityFromAll),
   ("s12:capacity-def", ``InformationTheory.MemorylessChannel.isCapacityFromAll_iff_isGreatest),
   ("s12:capacity-def",
    ``InformationTheory.FiniteStateChannel.IsIndecomposable.isCapacityFromAll_iff),
   ("s12:capacity-def",
    ``InformationTheory.FiniteStateChannel.IsIndecomposable.hasNearCapacitySources),
   ("s13:fig9-line", ``InformationTheory.MemorylessChannel.equivocationPoints_inter_line),
   ("s13:fig9-line",
    ``InformationTheory.MemorylessChannel.finite_equivocationPoints_inter_line_iff),
   ("thm:11", ``InformationTheory.BlockCode.eventually_exists_equivocationFrom_lt),
   ("thm:11", ``InformationTheory.BlockCode.eventually_exists_errorFreqFrom_lt),
   ("thm:11", ``InformationTheory.BlockCode.le_liminf_equivocationFrom),
   ("thm:11", ``InformationTheory.BlockCode.exists_equivocation_lt),
   ("thm:11", ``InformationTheory.BlockCode.exists_errorFreq_lt),
   ("thm:11", ``InformationTheory.BlockCode.le_liminf_equivocation),
   ("thm:11", ``InformationTheory.BlockCode.le_equivocation_of_memoryless),
   ("thm:11", ``InformationTheory.MemoryCode.eventually_exists_errorFreqFrom_lt),
   ("thm:11", ``InformationTheory.MemoryCode.eventually_exists_equivocationFrom_lt),
   ("thm:11", ``InformationTheory.MemoryCode.le_liminf_equivocationFrom),
   ("thm:11", ``InformationTheory.MemoryCode.le_equivocation_of_memoryless),
   ("thm:11", ``InformationTheory.Transducer.le_liminf_equivocation),
   ("s13:almost-all",
    ``InformationTheory.FiniteStateChannel.exists_group_tendsto_codebookErrorProbFrom),
   ("s14:delay", ``InformationTheory.MemorylessChannel.exists_pos_le_error),
   ("s14:delay", ``InformationTheory.MemoryCode.exists_pos_le_errorFreq),
   ("thm:12", ``InformationTheory.FiniteStateChannel.le_liminf_log_maxReliableSignalsFrom),
   ("thm:12", ``InformationTheory.FiniteStateChannel.limsup_log_maxReliableSignalsFrom_le),
   ("thm:12",
    ``InformationTheory.FiniteStateChannel.IsIndecomposable.tendsto_log_maxReliableSignalsFrom),
   ("thm:12", ``InformationTheory.MemorylessChannel.tendsto_log_maxReliableSignals),
   ("s16:dmc-lagrange", ``InformationTheory.MemorylessChannel.isGreatest_iff_kkt),
   ("s16:dmc-lagrange", ``InformationTheory.MemorylessChannel.exists_multiplier_of_isGreatest),
   ("s16:dmc-lagrange", ``InformationTheory.MemorylessChannel.isGreatest_of_eq_inverse_formula),
   ("s16:dmc-lagrange", ``InformationTheory.MemorylessChannel.eq_inverse_formula_of_isGreatest),
   ("s16:symmetric", ``InformationTheory.MemorylessChannel.isGreatest_of_symmetric),
   ("s16:groups", ``InformationTheory.MemorylessChannel.isGreatest_of_groups),
   ("s18:examples", ``InformationTheory.isErgodicEnsemble_sincSeries_gaussian),
   ("s18:examples", ``InformationTheory.isStationaryEnsemble_sincSeries_gaussian),
   ("s18:examples", ``InformationTheory.IsPoissonPointProcess.isErgodicEnsemble_shotNoise),
   ("s18:invariant", ``InformationTheory.IsStationaryEnsemble.map),
   ("s18:invariant", ``InformationTheory.IsErgodicEnsemble.map),
   ("s18:invariant", ``InformationTheory.IsStationaryUnder.map_of_isContinuousTimeInvariant),
   ("s18:invariant", ``InformationTheory.IsErgodicUnder.map_of_isContinuousTimeInvariant),
   ("thm:13", ``InformationTheory.HasFrequenciesBelow.tendsto_sum_sinc),
   ("s19:orthogonal", ``InformationTheory.integral_sinc_mul_sinc),
   ("s19:coordinates", ``InformationTheory.isBandLimited_tsum_sinc),
   ("s19:sphere", ``InformationTheory.integral_sum_sinc_sq),
   ("s20:p1", ``InformationTheory.diffEntropy_le_log_measure),
   ("s20:p1", ``InformationTheory.diffEntropy_uniform),
   ("s20:p2", ``InformationTheory.diffEntropy_prod_le_add),
   ("s20:p2", ``InformationTheory.diffEntropy_prod_eq_add_iff),
   ("s20:p3", ``InformationTheory.diffEntropy_le_diffEntropy_kernel),
   ("s20:p4", ``InformationTheory.diffEntropy_prod_eq_add_condDiffEntropy),
   ("s20:p4", ``InformationTheory.condDiffEntropy_le_diffEntropy),
   ("s20:p5", ``InformationTheory.diffEntropy_le_diffEntropy_gaussianPDFReal),
   ("s20:p5", ``InformationTheory.diffEntropy_eq_diffEntropy_gaussianPDFReal_iff),
   ("s20:p5", ``InformationTheory.diffEntropy_le_diffEntropy_gaussianDensity),
   ("s20:p5", ``InformationTheory.diffEntropy_eq_diffEntropy_gaussianDensity_iff),
   ("s20:p5", ``InformationTheory.diffEntropy_le_of_secondMoment),
   ("s20:p6", ``InformationTheory.diffEntropy_gaussianPDFReal),
   ("s20:p6", ``InformationTheory.diffEntropy_gaussianDensity),
   ("s20:p7", ``InformationTheory.diffEntropy_le_log_exp_mul),
   ("s20:p7", ``InformationTheory.diffEntropy_eq_log_exp_mul_iff),
   ("s20:p8", ``InformationTheory.diffEntropy_of_hasFDerivAt_injective),
   ("s20:p8", ``InformationTheory.diffEntropy_sub_condDiffEntropy_of_hasFDerivAt_injective),
   ("s20:p9", ``InformationTheory.diffEntropy_linear),
   ("s20:p9", ``InformationTheory.diffEntropy_orthogonal),
   ("s20:p9", ``InformationTheory.diffEntropy_comp_measurePreserving),
   ("s21:entropy-rate", ``InformationTheory.HasDiffEntropyRate.tendsto_div_time),
   ("s21:entropy-rate", ``InformationTheory.hasDiffEntropyRate_prod_gaussianPDFReal),
   ("s21:entropy-rate", ``InformationTheory.HasDiffEntropyRate.le_log_sqrt),
   ("s21:entropy-rate", ``InformationTheory.diffEntropy_whiteNoiseDensity),
   ("s21:entropy-rate", ``InformationTheory.diffEntropy_le_of_isStationarySequence),
   ("s21:aep", ``InformationTheory.tendsto_measure_abs_neg_log_of_isErgodicEnsemble),
   ("s21:aep", ``InformationTheory.tendsto_measure_abs_neg_log_blockDensity_div_sub),
   ("s21:volume", ``InformationTheory.tendsto_log_minVolume_div),
   ("s21:volume", ``InformationTheory.tendsto_log_minVolume_div_of_tendsto_measure),
   ("s21:white-sphere", ``InformationTheory.tendsto_log_volume_sum_sq_le),
   ("s21:entropy-power", ``InformationTheory.HasDiffEntropyRate.entropyPowerOf_le),
   ("s21:entropy-power", ``InformationTheory.HasDiffEntropyRate.entropyPowerOf_le_of_tendsto),
   ("s21:entropy-power", ``InformationTheory.entropyPower_le_averagePower),
   ("thm:14", ``InformationTheory.HasDiffEntropyRate.exists_of_isFilterOutput),
   ("thm:14", ``InformationTheory.HasDiffEntropyRate.of_isFilterOutput),
   ("s22:convolution", ``InformationTheory.map_add_eq_withDensity_convDensity),
   ("thm:15", ``InformationTheory.entropyPower_add_entropyPower_le),
   ("thm:15", ``InformationTheory.entropyPower_convDensity_le),
   ("thm:15", ``InformationTheory.HasDiffEntropyRate.exists_entropyPowerOf_add_le),
   ("s22:small-signal", ``InformationTheory.tendsto_entropyPower_gaussian_add_sub_div),
   ("s22:small-signal", ``InformationTheory.entropyPower_gaussian_add_le_prod),
   ("s23:capacity-def", ``InformationTheory.mutualInfoMeasure_withDensity_eq_diffEntropy_sub),
   ("s23:quantization", ``InformationTheory.channelCapacity_eq_iSup_partitionMutualInfo),
   ("s23:data-processing", ``InformationTheory.mutualInfoMeasure_compProd_comp_le),
   ("s23:coding", ``InformationTheory.eventually_exists_channelCode_of_informationStable),
   ("s23:coding", ``InformationTheory.eventually_exists_channelCode_of_lt),
   ("s23:coding", ``InformationTheory.eventually_exists_channelCode_spectralGaussian),
   ("s23:coding", ``InformationTheory.exists_pos_le_avgErrorProb_of_hasCapacityPerTime),
   ("s23:coding", ``InformationTheory.exists_pos_le_avgErrorProb_of_lt),
   ("s23:coding", ``InformationTheory.exists_pos_le_avgErrorProb_of_mem),
   ("s23:coding", ``InformationTheory.exists_pos_le_avgErrorProb_of_cost),
   ("thm:16", ``InformationTheory.mutualInfoMeasure_compProd_additiveNoiseKernel),
   ("thm:16", ``InformationTheory.channelCapacity_additiveNoiseKernel_eq_iSup),
   ("thm:16", ``InformationTheory.channelCapacity_additiveNoiseKernel_eq_iSup_of_subset),
   ("thm:16", ``InformationTheory.mutualInfoMeasure_compProd_additiveNoiseKernel_of_measurable),
   ("thm:17", ``InformationTheory.channelCapacity_whiteNoise_powerConstraint),
   ("thm:17", ``InformationTheory.hasCapacityPerTime_whiteNoise),
   ("thm:17", ``InformationTheory.mutualInfoMeasure_whiteNoise_compProd),
   ("s24:operational", ``InformationTheory.exists_pos_le_digitErrors_of_hasCapacityPerTime),
   ("s24:random-code", ``InformationTheory.ae_tendsto_log_maxGoodPrefix),
   ("thm:18", ``InformationTheory.HasCapacityPerTime.mem_Icc_of_additiveNoise),
   ("thm:18", ``InformationTheory.exists_hasCapacityPerTime_additiveNoise),
   ("thm:19",
    ``InformationTheory.HasCapacityPerTime.entropyPowerOf_mul_exp_add_le_of_additiveNoise),
   ("thm:20", ``InformationTheory.le_capacityPerTimeLiminf_peakConstraint),
   ("thm:20", ``InformationTheory.capacityPerTimeLimsup_peakConstraint_le_of_large),
   ("thm:20", ``InformationTheory.tendsto_capacityPerTimeLiminf_div),
   ("thm:20", ``InformationTheory.tendsto_capacityPerTimeLimsup_div),
   ("s25:entropy-max", ``InformationTheory.uniform_mem_peakConstraint),
   ("s25:entropy-max", ``InformationTheory.diffEntropy_le_of_mem_peakConstraint),
   ("s25:entropy-max", ``InformationTheory.diffEntropy_eq_iff_of_mem_peakConstraint),
   ("s25:entropy-max", ``InformationTheory.exists_diffEntropy_received_le_uniform_peakSamples_add),
   ("s25:peak-average", ``InformationTheory.capacityPerTimeLimsup_peakConstraint_le),
   ("s25:peak-average", ``InformationTheory.peakConstraint_subset_powerConstraint),
   ("s25:sample-max", ``InformationTheory.diffEntropy_le_of_sq_le),
   ("s25:sample-max", ``InformationTheory.diffEntropy_uniform_cube),
   ("s25:sample-max", ``InformationTheory.eventually_diffEntropy_received_le),
   ("s25:sample-max", ``InformationTheory.eventually_diffEntropy_received_le_uniform_cube_add),
   ("s25:triangle-filter", ``InformationTheory.abs_tsum_triangle_pulse_le),
   ("s25:triangle-filter", ``InformationTheory.exists_hasDiffEntropyRate_filterSeq_triangle),
   ("s25:triangle-filter", ``InformationTheory.integral_log_triangleGain_sq),
   ("s25:triangle-filter", ``InformationTheory.hasDiffEntropyRate_filterSeq_triangle),
   ("s25:triangle-filter", ``InformationTheory.bandLimitedOfSpectrum_triangle),
   ("s25:triangle-filter", ``InformationTheory.hasSum_half_sinc_sq),
   ("s25:triangle-filter", ``InformationTheory.abs_sum_trianglePulse_sinc_le),
   ("s26:rate-increases", ``InformationTheory.rateAtFidelity_meanSqError_anti),
   ("s26:exact-recovery", ``InformationTheory.mutualInfoMeasure_map_diag_eq_top),
   ("thm:21", ``InformationTheory.eventually_exists_sourceCode_of_le),
   ("thm:21", ``InformationTheory.exists_pos_lt_integral_sourceCode_of_lt),
   ("thm:21", ``InformationTheory.eventually_exists_system_of_le),
   ("thm:21", ``InformationTheory.exists_pos_lt_integral_system_of_lt),
   ("thm:21", ``InformationTheory.exists_pos_lt_integral_of_mutualInfoMeasure_le),
   ("thm:21", ``InformationTheory.eventually_exists_sourceCode_of_concentrated),
   ("thm:21", ``InformationTheory.eventually_exists_concentrated_system_of_hasRatePerTime),
   ("s28:variational", ``InformationTheory.exists_gibbs_form_of_isMinOn),
   ("s28:variational", ``InformationTheory.exists_posterior_density_of_isMinOn),
   ("s28:variational", ``InformationTheory.posterior_density_eq_const_of_isMinOn),
   ("s28:variational", ``InformationTheory.forall_variation_iff_exists_exp_form),
   ("s28:variational", ``InformationTheory.exists_exp_form_of_isMinOn),
   ("s28:variational", ``InformationTheory.exists_posterior_exp_form_of_isMinOn),
   ("s28:variational",
    ``InformationTheory.exists_ae_rnDeriv_eq_exp_of_mutualInfoMeasure_eq_rateAtFidelity),
   ("s28:variational", ``InformationTheory.exists_exp_form_of_mutualInfoMeasure_eq_rateAtFidelity),
   ("s28:variational",
    ``InformationTheory.exists_posterior_exp_form_of_mutualInfoMeasure_eq_rateAtFidelity),
   ("s28:variational", ``InformationTheory.mutualInfoMeasure_eq_rateAtFidelity_of_isMinOn),
   ("s28:variational",
    ``InformationTheory.mutualInfoMeasure_eq_rateAtFidelity_of_posterior_exp_form),
   ("s28:max-equivocation", ``InformationTheory.condDiffEntropy_le_of_meanSqError),
   ("s28:max-equivocation", ``InformationTheory.condDiffEntropy_eq_of_whiteError),
   ("s28:max-equivocation", ``InformationTheory.condDiffEntropy_le_of_sum_sq_error),
   ("thm:22", ``InformationTheory.rateAtFidelity_whiteNoise_meanSqError),
   ("thm:23", ``InformationTheory.ofReal_le_rateAtFidelity_meanSqError),
   ("thm:23", ``InformationTheory.rateAtFidelity_meanSqError_le_of_power),
   ("thm:23", ``InformationTheory.eventually_exists_sphereCode),
   ("thm:23", ``InformationTheory.eventually_exists_amplitudeCode),
   ("app7:refinement", ``InformationTheory.partitionMutualInfo_comp_le),
   ("app7:refinement", ``InformationTheory.exists_common_refinement),
   ("app7:refinement", ``InformationTheory.mul_log_add_div_add_le),
   ("app7:lub", ``InformationTheory.iSupPartitionMutualInfo_eq),
   ("app7:lub", ``InformationTheory.mutualInfoMeasure_eq_mutualInfo),
   ("app7:lub", ``InformationTheory.mutualInfoMeasure_withDensity_eq),
   ("app7:invariance", ``InformationTheory.mutualInfoMeasure_map_prodMap_le),
   ("app7:invariance", ``InformationTheory.mutualInfoMeasure_map_compProd_prodMkLeft_le),
   ("app7:dimension-rate", ``InformationTheory.dimensionRate_le_of_bandLimited),
   ("app7:dimension-rate", ``InformationTheory.hasDimensionRate_whiteNoise)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/Shannon1948/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``Shannon1948Challenge.theorem2,
   ``Shannon1948Challenge.entropy_uniform,
   ``Shannon1948Challenge.equivocation_eq_sub,
   ``Shannon1948Challenge.tendsto_stateMatrix_pow,
   ``Shannon1948Challenge.hasEntropyRate_entropy,
   ``Shannon1948Challenge.theorem3,
   ``Shannon1948Challenge.theorem1,
   ``Shannon1948Challenge.capacity_unconstrained,
   ``Shannon1948Challenge.theorem9,
   ``Shannon1948Challenge.codeRate_example,
   ``Shannon1948Challenge.theorem11,
   ``Shannon1948Challenge.isIndecomposable_of_memoryless,
   ``Shannon1948Challenge.hasErgodicSourcesNear_of_isIndecomposable,
   ``Shannon1948Challenge.theorem12,
   ``Shannon1948Challenge.capacity_binarySymmetric,
   ``Shannon1948Challenge.errorFreq_binarySymmetric,
   ``Shannon1948Challenge.theorem13,
   ``Shannon1948Challenge.isBandLimited_sin,
   ``Shannon1948Challenge.isBandLimited_of_fourier,
   ``Shannon1948Challenge.entropyPower_whiteNoise,
   ``Shannon1948Challenge.theorem15,
   ``Shannon1948Challenge.mutualInfo_of_finite,
   ``Shannon1948Challenge.theorem17,
   ``Shannon1948Challenge.theorem17_coding,
   ``Shannon1948Challenge.theorem21,
   ``Shannon1948Challenge.theorem21_converse,
   ``Shannon1948Challenge.theorem22,
   ``Shannon1948Challenge.rateAtFidelity_whiteNoise_near]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `m` is a module of the paper's library: under the root `Shannon1948` (`Basic/`,
`External/`, the sections), but neither the Challenge nor the Solution. -/
meta def isPaperModule (m : Name) : Bool :=
  (`Shannon1948).isPrefixOf m && m != `Shannon1948.Challenge && m != `Shannon1948.Solution

/-- Whether `m` is a module of the libraries: of the paper's library, its Solution, or under the
root of a library that this repository requires. -/
meta def isLibraryModule (m : Name) : Bool :=
  isPaperModule m || m == `Shannon1948.Solution ||
    [`InformationTheory, `MarkovChains].any (·.isPrefixOf m)

/-- The constants declared in the modules that satisfy `p`. -/
meta def constantsOf (env : Environment) (p : Name → Bool) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if p m then
      for c in d.constNames do
        s := s.insert c
  return s

/-- The constants used by the type and the value of `c`. -/
meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

/-- The external results reached from `root` through constants of the library, without looking
inside the proofs of the external results themselves. `deps` caches the constants of the library
that each constant uses, across calls. -/
meta def externalUses (env : Environment) (library : NameSet) (deps : NameMap (Array Name))
    (root : Name) :
    List Name × NameMap (Array Name) := Id.run do
  let externals := externalResults.map (·.2)
  let mut deps := deps
  let mut visited : NameSet := {}
  let mut stack : List Name := [root]
  let mut found : NameSet := {}
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c then continue
      visited := visited.insert c
      if c != root && externals.contains c then
        found := found.insert c
        continue
      let ds := match deps.find? c with
        | some ds => ds
        | none => (usedConstants env c).filter library.contains
      deps := deps.insert c ds
      for d in ds do
        if !visited.contains d then stack := d :: stack
  return (externalResults.filterMap fun (_, n) => if found.contains n then some n else none, deps)

/-- Where `#audit` writes the routes, relative to the project root (`.lake/` is not committed). -/
meta def routeFile : System.FilePath := ".lake/route_deps.tsv"

/-- The listed results that the proof of `root` uses: those reached from it through constants of
the library, without looking inside the proofs of listed results themselves. -/
meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

/-- Whether `s` has the form of a label of the paper's claims, as `thm:7`, `s12:rate-forms`,
`app3:mixed` or `ext:finite-differences`. -/
meta def isLabel (s : String) : Bool :=
  match s.splitOn ":" with
  | kind :: _ :: _ =>
    ["thm", "ext"].contains kind ||
      ["s", "app"].any fun p => kind.startsWith p && (kind.drop p.length).isNat
  | _ => false

/-- The labels that the docstring of `c` names: its code spans of the form of a label. -/
meta def docLabels (env : Environment) (c : Name) : IO (Array String) := do
  let some doc ← findDocString? env c | return #[]
  let mut out : Array String := #[]
  let mut inside := false
  for part in doc.splitOn "`" do
    if inside && !part.any (fun ch => ch.isWhitespace || ch == ',') && isLabel part then
      out := out.push part
    inside := !inside
  return out

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let library := constantsOf env isLibraryModule
  let mut deps : NameMap (Array Name) := {}
  let mut rows : Array String := #["| Result | Lean | Results from prior work used | Axioms |",
    "| --- | --- | --- | --- |"]
  for (label, n) in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    let (uses, deps') := externalUses env library deps n
    deps := deps'
    let usesStr := if uses.isEmpty then "none" else ", ".intercalate (uses.map fun u => s!"`{u}`")
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {usesStr} | {axStr} |"
  for n in solutionResults ++ (externalResults ++ libraryResults).map (·.2) do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  -- Every declaration of the library, including private and auxiliary ones.
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then
      unless bad.contains c do bad := bad.push c
  -- The routes: for each listed result, its labels and the listed results it uses.
  let listed := paperResults ++ libraryResults ++ externalResults
  let results : NameSet := listed.foldl (fun s p => s.insert p.2) {}
  let mut routes : Array String := #[]
  for (label, n) in listed do
    let labels ← docLabels env n
    let labels := if labels.isEmpty then #[label] else labels
    let uses := resultUses env library results n
    routes := routes.push (s!"{label}\t{n}\t{",".intercalate labels.toList}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile routeFile ("\n".intercalate routes.toList ++ "\n")
  -- The theorems of the paper's library with a label that `paperResults` does not list.
  let mut unlisted : Array String := #[]
  for c in constantsOf env isPaperModule do
    if results.contains c || c.isInternalDetail then continue
    let labels ← docLabels env c
    unless labels.isEmpty do unlisted := unlisted.push s!"{labels[0]!}\t{c}"
  unless unlisted.isEmpty do
    logWarning ("theorems with a label that `paperResults` does not list:\n" ++
      "\n".intercalate unlisted.toList)
  logInfo ("\n".intercalate rows.toList ++
    s!"\n\nChecked {library.size} declarations of the libraries: " ++
    (if bad.isEmpty then "all use only the standard axioms." else "see the error."))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"

end Audit

#audit
