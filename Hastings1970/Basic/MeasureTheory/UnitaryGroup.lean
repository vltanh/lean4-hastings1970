module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Algebra.Star.Unitary

/-! # The unitary groups are compact

For `𝕜 = ℝ` or `ℂ`, the group `Matrix.unitaryGroup n 𝕜` (the orthogonal group for `𝕜 = ℝ`) is
compact, so it has an invariant probability measure, its Haar measure. -/

@[expose] public section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜]

/-- The unitary group of matrices over `ℝ` or `ℂ` is compact: it is closed, and its elements have
entries of modulus at most one. -/
instance UnitaryGroup.compactSpace : CompactSpace (unitaryGroup n 𝕜) := by
  sorry

/-- The matrices of determinant one in the orthogonal group, as a subgroup of it. -/
noncomputable def specialSubgroup (n : Type*) [Fintype n] [DecidableEq n] :
    Subgroup (unitaryGroup n ℝ) :=
  MonoidHom.ker (detMonoidHom.comp (unitaryGroup n ℝ).subtype)

theorem mem_specialSubgroup {H : unitaryGroup n ℝ} : H ∈ specialSubgroup n ↔ H.1.det = 1 :=
  MonoidHom.mem_ker

instance specialSubgroup.compactSpace : CompactSpace (specialSubgroup n) := by
  sorry

end Matrix
