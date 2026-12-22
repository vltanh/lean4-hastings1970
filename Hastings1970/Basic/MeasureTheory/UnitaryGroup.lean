module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Algebra.Star.Unitary

/-! # The unitary groups are compact

For `𝕜 = ℝ` or `ℂ`, the group `Matrix.unitaryGroup n 𝕜` (the orthogonal group for `𝕜 = ℝ`) is
compact and second countable, and so is the group of the orthogonal matrices of determinant one.
Each has an invariant probability measure, its Haar measure. -/

@[expose] public section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜]

/-- The unitary group of matrices over `ℝ` or `ℂ` is compact: it is closed, and its elements have
entries of modulus at most one. -/
instance UnitaryGroup.compactSpace : CompactSpace (unitaryGroup n 𝕜) := by
  refine isCompact_iff_compactSpace.1 (IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ : n ↦ isCompact_univ_pi fun _ : n ↦
      isCompact_closedBall (0 : 𝕜) 1) isClosed_unitary fun U hU i _ j _ ↦ ?_)
  rw [mem_closedBall_zero_iff]
  exact entry_norm_bound_of_unitary hU i j

/-- The unitary group of matrices over `ℝ` or `ℂ` is second countable. -/
instance UnitaryGroup.secondCountableTopology : SecondCountableTopology (unitaryGroup n 𝕜) :=
  have : SecondCountableTopology (Matrix n n 𝕜) :=
    inferInstanceAs (SecondCountableTopology (n → n → 𝕜))
  TopologicalSpace.Subtype.secondCountableTopology _

/-- The matrices of determinant one in the orthogonal group, as a subgroup of it. -/
noncomputable def specialSubgroup (n : Type*) [Fintype n] [DecidableEq n] :
    Subgroup (unitaryGroup n ℝ) :=
  MonoidHom.ker (detMonoidHom.comp (unitaryGroup n ℝ).subtype)

theorem mem_specialSubgroup {H : unitaryGroup n ℝ} : H ∈ specialSubgroup n ↔ H.1.det = 1 :=
  MonoidHom.mem_ker

/-- The matrices of `Matrix.specialSubgroup` are those of Mathlib's special orthogonal group. -/
theorem mem_specialSubgroup_iff_mem_specialOrthogonalGroup {H : unitaryGroup n ℝ} :
    H ∈ specialSubgroup n ↔ H.1 ∈ specialOrthogonalGroup n ℝ := by
  rw [mem_specialSubgroup, mem_specialOrthogonalGroup_iff]
  exact ⟨fun h ↦ ⟨H.2, h⟩, fun h ↦ h.2⟩

/-- The group of the orthogonal matrices of determinant one is second countable. -/
instance specialSubgroup.secondCountableTopology : SecondCountableTopology (specialSubgroup n) :=
  TopologicalSpace.Subtype.secondCountableTopology _

instance specialSubgroup.compactSpace : CompactSpace (specialSubgroup n) := by
  refine isCompact_iff_compactSpace.1 (IsClosed.isCompact ?_)
  have h : (specialSubgroup n : Set (unitaryGroup n ℝ)) = (fun H ↦ H.1.det) ⁻¹' {1} := by
    ext H
    exact mem_specialSubgroup
  rw [h]
  exact isClosed_singleton.preimage continuous_subtypeVal.matrix_det

end Matrix
