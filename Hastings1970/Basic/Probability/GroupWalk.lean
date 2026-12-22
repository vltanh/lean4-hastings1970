module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.Invariance

/-! # Random walks on groups

The walk on a group `G` with step distribution `ν` moves from `g` to `h g`, with `h` of distribution
`ν`. A left invariant measure is invariant for it. On a compact group, when the support of `ν` generates
the group, the time averages of a continuous function along the walk tend to its integral with respect
to the invariant probability measure, in mean square and uniformly in the starting point.

## Main definitions

* `ProbabilityTheory.leftWalk ν`: the transition kernel of the walk.

## Main results

* `ProbabilityTheory.leftWalk_invariant`, `ProbabilityTheory.leftWalk_isReversible`.
* `ProbabilityTheory.eq_of_invariant_leftWalk`: uniqueness of the invariant probability measure.
* `ProbabilityTheory.tendsto_meanSquare_leftWalk`: convergence of the time averages in mean square.
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace ProbabilityTheory

section Kernel

variable {G : Type*} [Group G] [MeasurableSpace G]

/-- The transition kernel of the walk that moves from `g` to `h g`, with `h` of distribution `ν`. -/
noncomputable def leftWalk (ν : Measure G) [SFinite ν] : Kernel G G :=
  (Kernel.const G ν ×ₖ Kernel.id).map fun z ↦ z.1 * z.2

variable [MeasurableMul₂ G] {ν : Measure G} [IsProbabilityMeasure ν] {μ : Measure G} [SFinite μ]
  [μ.IsMulLeftInvariant]

instance : IsMarkovKernel (leftWalk ν) := by
  sorry

/-- A left invariant measure is invariant for the walk. -/
theorem leftWalk_invariant : (leftWalk ν).Invariant μ := by
  sorry

/-- When `h` and `h⁻¹` have the same distribution, the walk satisfies the detailed balance condition
with respect to a left invariant measure. -/
theorem leftWalk_isReversible [MeasurableInv G] [ν.IsInvInvariant] :
    (leftWalk ν).IsReversible μ := by
  sorry

end Kernel

section Compact

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {ν : Measure G} [IsProbabilityMeasure ν] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant]

/-- On a compact group whose elements are products of elements of the support of `ν`, the left
invariant probability measure is the only invariant probability measure of the walk. -/
theorem eq_of_invariant_leftWalk
    (hgen : ∀ g : G, ∃ l : List G, (∀ h ∈ l, h ∈ ν.support) ∧ g = l.prod) {ρ : Measure G}
    [IsProbabilityMeasure ρ] (hρ : (leftWalk ν).Invariant ρ) : ρ = μ := by
  sorry

/-- **Mean ergodic theorem for a walk on a compact group.** If every element of the group is a product
of elements of the support of the step distribution `ν`, the time averages of a continuous function
`f` along the walk `W (t + 1) = E t * W t`, with independent steps `E t` of distribution `ν` and any
starting point, tend to the integral of `f` in mean square. -/
theorem tendsto_meanSquare_leftWalk
    (hgen : ∀ g : G, ∃ l : List G, (∀ h ∈ l, h ∈ ν.support) ∧ g = l.prod) {f : G → ℝ}
    (hf : Continuous f) {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    {E W : ℕ → Ω → G} (hE : ∀ t, HasLaw (E t) ν Pr) (hind : iIndepFun E Pr) (g₀ : G)
    (h0 : ∀ ω, W 0 ω = g₀) (hW : ∀ t ω, W (t + 1) ω = E t ω * W t ω) :
    Tendsto (fun N : ℕ ↦
        ∫ ω, ((∑ t ∈ Finset.Icc 1 N, f (W t ω)) / N - ∫ g, f g ∂μ) ^ 2 ∂Pr) atTop (𝓝 0) := by
  sorry

end Compact

end ProbabilityTheory
