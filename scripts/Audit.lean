module

public meta import Lean.Elab.Command
public meta import Lean.DocString
-- One `import all` line per module of the libraries, so that proofs are visible to the dependency
-- traversal (the module system hides them from a plain `import`): every module of `Hastings1970/`
-- (`Basic/`, `External/` and the paper's library), the paper's Solution in `palomar/`, and every
-- module of the library this repository requires, but no Challenge, which holds a copy of the
-- paper's definitions under the library's names. Generate the lines of this repository with
--   { find Hastings1970 -name '*.lean'; cd palomar && find . -name Solution.lean; } |
--     sed 's#^\./##; s/\.lean$//; s#/#.#g; s/^/import all /' | sort
-- and those of the required library, in its repository, with
--   find MarkovChains MarkovChains.lean -name '*.lean' |
--     sed 's/\.lean$//; s#/#.#g; s/^/import all /' | sort
import all Hastings1970.Basic.MeasureTheory.UnitaryGroup
import all Hastings1970.Basic.Probability.GroupWalk
import all Hastings1970.Basic.Probability.SecondOrderStationary
import all Hastings1970.Defs
import all Hastings1970.DependentSamples.AssessmentOfError
import all Hastings1970.DependentSamples.ElementaryExamples
import all Hastings1970.DependentSamples.Formulation
import all Hastings1970.DependentSamples.GeneralStates
import all Hastings1970.DependentSamples.ImportanceSampling
import all Hastings1970.DependentSamples.Multidimensional
import all Hastings1970.DependentSamples.OrderedDomain
import all Hastings1970.DependentSamples.TransitionMatrix
import all Hastings1970.DependentSamples.VarianceEstimates
import all Hastings1970.External.Bartlett1966.MeanVariance
import all Hastings1970.External.Chung1960.Limits
import all Hastings1970.External.Handscomb1962.Irreversible
import all Hastings1970.External.Hannan1957.VarianceEstimate
import all Hastings1970.External.HansenHurwitzMadow1953.RatioVariance
import all Hastings1970.Introduction
import all Hastings1970.OrthogonalMatrices.Averages
import all Hastings1970.OrthogonalMatrices.IndependentSamples
import all Hastings1970.OrthogonalMatrices.InitialMatrix
import all Hastings1970.OrthogonalMatrices.Rotations
import all Hastings1970.OrthogonalMatrices.Stability
import all Hastings1970.OrthogonalMatrices.VonNeumann
import all Hastings1970.Solution
import all MarkovChains
import all MarkovChains.AdditiveFunctional.CentralLimit
import all MarkovChains.AdditiveFunctional.CharFun
import all MarkovChains.AdditiveFunctional.Moments
import all MarkovChains.Basic
import all MarkovChains.Convergence.Basic
import all MarkovChains.Convergence.Contraction
import all MarkovChains.Convergence.Rate
import all MarkovChains.LargeNumbers.SecondMoment
import all MarkovChains.LargeNumbers.TransitionCount
import all MarkovChains.Period.Basic
import all MarkovChains.PerronFrobenius.Basic
import all MarkovChains.Reversible.Basic
import all MarkovChains.Stationary.Basic

/-!
# Axiom and dependency audit

Run with `lake env lean scripts/Audit.lean` after `lake build`, which builds the modules of this
repository and those that they import, and `lake build MarkovChains`, which builds the other modules
of the required library.

For every claim of the paper, this prints the axioms its theorems depend on and the results from
prior work (`External/`) that they use. It then checks every declaration of the libraries and the
theorems that Palomar's comparator checks. The run fails if any of them depends on an axiom other
than Lean's standard `propext`, `Classical.choice` and `Quot.sound` (a `sorry` shows up as the axiom
`sorryAx`). Its table of results is the source of the report's dependency table.

It also writes the *route* of every claim to `.lake/route_deps.tsv`: the other claims that its proof
uses, found by following the proof through the helper lemmas of the libraries and stopping at the
theorems of the lists below, together with the label that the docstring of each theorem names in
backticks. `scripts/route_check.py` compares these routes with the results that the paper's proofs
use, `docs/Hastings1970/paper_routes.tsv`:

    python3 scripts/route_check.py check docs/Hastings1970/paper_routes.tsv \
      --accept docs/Hastings1970/route_differences.tsv

The results from prior work are claims that the paper states too, so they are in both lists.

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

/-- The results from prior work, with their labels: the theorems proved in `External/`. The
traversal stops at them. -/
meta def externalResults : List (String × Name) :=
  [("2.1:clt", ``External.Chung1960.tendstoInDistribution_timeMean),
   ("2.1:meansquare", ``External.Chung1960.tendsto_meanSquare_timeMean),
   ("2.1:variance", ``External.Bartlett1966.variance_timeMean),
   ("2.1:spectral", ``External.Bartlett1966.tendsto_variance_timeMean),
   ("eq:1", ``External.Hannan1957.integral_varianceEstimate),
   ("2.1:bias", ``External.Hannan1957.integral_varianceEstimate_eq),
   ("2.2:handscomb", ``External.Handscomb1962.IsCyclicInSubsets.vecMul_eq),
   ("2.2:handscomb-irreversible", ``External.Handscomb1962.IsCyclicInSubsets.not_reversible),
   ("2.2:handscomb-example", ``External.Handscomb1962.exists_isCyclicInSubsets_not_reversible),
   ("2.5:ratio-formula", ``External.HansenHurwitzMadow1953.tendsto_variance_ratio)]

/-- The claims of the paper, in the order of the paper. -/
meta def paperResults : List (String × Name) :=
  [("1:factorize", ``Hastings1970.factorization),
   ("1:direct", ``Hastings1970.direct_sampling),
   ("1:importance", ``Hastings1970.importance_sampling),
   ("1:event", ``Hastings1970.event_weights),
   ("1:simulation", ``Hastings1970.simulation_condition),
   ("1:ratios", ``Hastings1970.transitionMatrix_smul),
   ("1:conditional", ``Hastings1970.testRatio_conditional),
   ("2.1:transition", ``Hastings1970.transition_probability),
   ("2.1:unique", ``Hastings1970.unique_stationary),
   ("2.1:clt", ``External.Chung1960.tendstoInDistribution_timeMean),
   ("2.1:meansquare", ``External.Chung1960.tendsto_meanSquare_timeMean),
   ("2.1:estimate", ``Hastings1970.estimate),
   ("2.1:stationary", ``Hastings1970.stationary_start),
   ("2.1:asymptotically-stationary", ``Hastings1970.asymptotically_stationary),
   ("2.1:asymptotically-stationary-mean", ``Hastings1970.asymptotically_stationary_mean),
   ("2.1:periodic", ``Hastings1970.not_asymptotically_stationary),
   ("2.1:initial", ``Hastings1970.asymptotic_variance_initial),
   ("2.1:variance", ``External.Bartlett1966.variance_timeMean),
   ("2.1:spectral", ``External.Bartlett1966.tendsto_variance_timeMean),
   ("2.1:chain-spectral", ``Hastings1970.chain_spectral),
   ("eq:1", ``External.Hannan1957.integral_varianceEstimate),
   ("2.1:bias", ``External.Hannan1957.integral_varianceEstimate_eq),
   ("eq:2", ``Hastings1970.equation2),
   ("2.1:chisquared", ``Hastings1970.blockVariance_chiSquared),
   ("eq:3", ``Hastings1970.equation3),
   ("2.1:chain-blocks", ``Hastings1970.chain_blockCovariance),
   ("eq:4", ``Hastings1970.equation4),
   ("2.2:irreducible", ``Hastings1970.irreducible_iff),
   ("eq:5", ``Hastings1970.equation5),
   ("eq:6", ``Hastings1970.equation6),
   ("2.2:method", ``Hastings1970.hastings_method),
   ("2.2:simulation", ``Hastings1970.simulation),
   ("2.2:metropolis", ``Hastings1970.metropolis_choice),
   ("2.2:barker", ``Hastings1970.barker_choice),
   ("2.2:metropolis-symmetric", ``Hastings1970.metropolis_symmetric),
   ("2.2:barker-symmetric", ``Hastings1970.barker_symmetric),
   ("2.2:equal", ``Hastings1970.acceptance_equal),
   ("2.2:g", ``Hastings1970.general_choice),
   ("2.2:gamma", ``Hastings1970.gGamma_bounds),
   ("2.2:gamma-one", ``Hastings1970.gGamma_one),
   ("2.2:gamma-infinity", ``Hastings1970.gGamma_infinity),
   ("2.2:testratio", ``Hastings1970.acceptance_testRatio),
   ("2.2:rejection-rate", ``Hastings1970.tendsto_integral_rejectionRate),
   ("2.2:rejection", ``Hastings1970.rejection_near_mode),
   ("2.2:cells", ``Hastings1970.ratio_cells),
   ("2.2:densities", ``Hastings1970.density_method),
   ("2.2:metropolis-densities", ``Hastings1970.density_metropolis),
   ("2.2:handscomb", ``External.Handscomb1962.IsCyclicInSubsets.vecMul_eq),
   ("2.2:handscomb-irreversible", ``External.Handscomb1962.IsCyclicInSubsets.not_reversible),
   ("2.2:handscomb-example", ``External.Handscomb1962.exists_isCyclicInSubsets_not_reversible),
   ("2.3:poisson-proposal", ``Hastings1970.poissonProposal_symm_sum),
   ("2.3:poisson-ratios", ``Hastings1970.poisson_ratios),
   ("2.3:poisson", ``Hastings1970.example1),
   ("2.3:normal-proposal", ``Hastings1970.normalProposal_symm_lintegral),
   ("2.3:normal-ratio", ``Hastings1970.normalRatio_eq),
   ("2.3:normal", ``Hastings1970.example2),
   ("2.3:independent", ``Hastings1970.independent_observations),
   ("2.4:random", ``Hastings1970.random_stationary),
   ("2.4:product", ``Hastings1970.product_stationary),
   ("2.4:unique", ``Hastings1970.product_unique),
   ("2.4:observed", ``Hastings1970.observed_process),
   ("2.4:alltimes", ``Hastings1970.all_times),
   ("2.4:product-densities", ``Hastings1970.product_invariant),
   ("2.4:order", ``Hastings1970.example3),
   ("2.4:order-ratios", ``Hastings1970.example3_testRatio),
   ("2.4:gamma-order", ``Hastings1970.gammaOrderDensity_normalizable),
   ("2.5:proportional", ``Hastings1970.weightedMean_ratio),
   ("eq:7", ``Hastings1970.equation7),
   ("2.5:unnormalized", ``Hastings1970.unnormalized_estimate),
   ("2.5:denominator", ``Hastings1970.denominator_one),
   ("2.5:ratio-formula", ``External.HansenHurwitzMadow1953.tendsto_variance_ratio),
   ("2.5:ratiovariance", ``Hastings1970.ratio_variance),
   ("2.5:ratiovariance-estimate", ``Hastings1970.ratio_variance_estimate),
   ("2.5:independent", ``Hastings1970.independent_proposals),
   ("2.6:factors", ``Hastings1970.factor_errors),
   ("2.6:realization", ``Hastings1970.realization_density),
   ("2.6:realization-errors", ``Hastings1970.realization_errors),
   ("2.6:realization-chain", ``Hastings1970.realization_chain),
   ("2.6:missed", ``Hastings1970.missed_region),
   ("3:rotation", ``Hastings1970.rotation_mem),
   ("3:invariant", ``Hastings1970.always_accepted),
   ("3:symmetric-steps", ``Hastings1970.isInvInvariant_laws),
   ("3:factorization-special", ``Hastings1970.exists_eq_prod_rotation),
   ("3:estimate-special", ``Hastings1970.special_estimate),
   ("3:signed-rotation", ``Hastings1970.signedRotation_mem),
   ("3:annihilation", ``Hastings1970.exists_rotation_annihilates),
   ("3:orthogonal-corner", ``Hastings1970.eq_zero_of_column),
   ("3:factorization", ``Hastings1970.exists_eq_prod_signedRotation),
   ("3:irreducible", ``Hastings1970.orthogonal_irreducible),
   ("3:estimate", ``Hastings1970.orthogonal_estimate),
   ("3:norm", ``Hastings1970.euclideanNorm_facts),
   ("3:step-error", ``Hastings1970.step_error),
   ("3:difference-equation", ``Hastings1970.difference_equation),
   ("3:error-bound", ``Hastings1970.error_bound),
   ("3:error-bound-exact", ``Hastings1970.error_bound_exact_start),
   ("3:error-bound-false", ``Hastings1970.printed_error_bound_false),
   ("3:vonneumann", ``Hastings1970.vonNeumann_method),
   ("3:trace", ``Hastings1970.example4),
   ("3:trace-mean", ``Hastings1970.example4_mean),
   ("3:fourier", ``Hastings1970.initialEven_mem),
   ("3:fourier-odd", ``Hastings1970.initialOdd_mem),
   ("3:permutation-matrix", ``Hastings1970.rotation_pi_div_two),
   ("3:permutations", ``Hastings1970.permutation_estimate),
   ("3:frames-law", ``Hastings1970.frameLaw_unique),
   ("3:frames", ``Hastings1970.frame_estimate),
   ("3:unitary-rotation", ``Hastings1970.phasedRotation_mem),
   ("3:unitary-factorization", ``Hastings1970.exists_eq_prod_phasedRotation),
   ("3:unitary-irreducible", ``Hastings1970.unitary_irreducible),
   ("3:unitary-estimate", ``Hastings1970.unitary_estimate),
   ("3:unitary-error-bound", ``Hastings1970.unitary_error_bound),
   ("3:group", ``Hastings1970.group_method),
   ("3:marginal", ``Hastings1970.marginal_method),
   ("3:average", ``Hastings1970.average_method),
   ("3:gramschmidt-equivariant", ``Hastings1970.orthonormalized_mulVec),
   ("3:gramschmidt", ``Hastings1970.gramSchmidt_method),
   ("3:operations", ``Hastings1970.gramSchmidt_count),
   ("3:operations-rotation", ``Hastings1970.rotateRows_count),
   ("3:comparison", ``Hastings1970.comparable_times)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/Hastings1970/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``Hastings1970Challenge.equation6,
   ``Hastings1970Challenge.hastings_method,
   ``Hastings1970Challenge.metropolis_choice,
   ``Hastings1970Challenge.barker_choice,
   ``Hastings1970Challenge.product_method,
   ``Hastings1970Challenge.estimate,
   ``Hastings1970Challenge.equation3,
   ``Hastings1970Challenge.equation7,
   ``Hastings1970Challenge.completeKernel_count,
   ``Hastings1970Challenge.density_method,
   ``Hastings1970Challenge.exists_eq_prod_signedRotation,
   ``Hastings1970Challenge.orthogonal_estimate,
   ``Hastings1970Challenge.error_bound,
   ``Hastings1970Challenge.gramSchmidt_method]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `m` is a module of the libraries: under the root `Hastings1970` (`Basic/`, `External/`,
the paper's library and the Solution) or `MarkovChains`, but not the Challenge. -/
meta def isLibraryModule (m : Name) : Bool :=
  ((`Hastings1970).isPrefixOf m || (`MarkovChains).isPrefixOf m) && m != `Hastings1970.Challenge

/-- The constants declared in the library. -/
meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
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

/-- The claims that the proof of `root` uses: those reached from it through constants
of the library, without looking inside the proofs of claims themselves. -/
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

/-- The code spans of the docstring of `c` that contain no space or comma: the candidates for its
label. -/
meta def docLabels (env : Environment) (c : Name) : IO (Array String) := do
  let some doc ← findDocString? env c | return #[]
  let mut out : Array String := #[]
  let mut inside := false
  for part in doc.splitOn "`" do
    if inside && !part.isEmpty && !part.any (fun ch => ch.isWhitespace || ch == ',') then
      out := out.push part
    inside := !inside
  return out

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let library := libraryConstants env
  let mut deps : NameMap (Array Name) := {}
  let mut rows : Array String := #["| Result | Lean | Results from prior work used | Axioms |",
    "| --- | --- | --- | --- |"]
  for (label, n) in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    let (uses, deps') := externalUses env library deps n
    deps := deps'
    let usesStr := if uses.isEmpty then "–" else ", ".intercalate (uses.map fun u => s!"`{u}`")
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {usesStr} | {axStr} |"
  for n in solutionResults ++ externalResults.map (·.2) do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  -- Every declaration of the library, including private and auxiliary ones.
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  -- The routes: for each claim, its docstring's labels and the results it uses.
  let results : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut routes : Array String := #[]
  for (label, n) in paperResults do
    let labels ← docLabels env n
    let uses := resultUses env library results n
    routes := routes.push (s!"{label}\t{n}\t{",".intercalate labels.toList}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile routeFile ("\n".intercalate routes.toList ++ "\n")
  logInfo ("\n".intercalate rows.toList ++
    s!"\n\nChecked {library.size} declarations of the library: " ++
    (if bad.isEmpty then "all use only the standard axioms." else "see the error."))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"

end Audit

#audit
