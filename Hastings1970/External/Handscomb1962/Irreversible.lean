module

public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Logic.Equiv.Fin.Rotate

/-! # Handscomb 1962: an irreversible transition matrix with a given stationary distribution

D. C. Handscomb, *The Monte Carlo method in quantum statistical mechanics*, Proc. Camb. Phil. Soc.
58 (1962), 594-598, as Hastings (1970), Section 2.2, describes it: the states are subdivided into
finite subsets of equally probable states; the transitions amongst the states of a subset are made
in a cyclic fashion, and all other transitions are reversible. -/

@[expose] public section

namespace External.Handscomb1962

open Finset

variable {S B : Type*} [Fintype S] [DecidableEq S]

/-- The transition matrix `P` moves cyclically inside the subsets `c⁻¹(b)` of equally probable
states: `σ` permutes each subset, from a state `i` the only other state of its subset that `P`
reaches is `σ i`, with a probability `w (c i)` that depends only on the subset, and the transitions
between different subsets satisfy the reversibility condition. -/
structure IsCyclicInSubsets (P : Matrix S S ℝ) (π : S → ℝ) (c : S → B) (σ : Equiv.Perm S)
    (w : B → ℝ) : Prop where
  class_eq : ∀ i, c (σ i) = c i
  equally_probable : ∀ i j, c i = c j → π i = π j
  cyclic : ∀ i j, c i = c j → j ≠ i → P i j = if j = σ i then w (c i) else 0
  reversible : ∀ i j, c i ≠ c j → π i * P i j = π j * P j i

/-- Inside the subset of `j`, the transitions into `j` have the same total probability as the
transitions from `j`: `p_jj`, and `w` when the cycle of `j` has other states. -/
private theorem IsCyclicInSubsets.sum_class_eq {P : Matrix S S ℝ} {π : S → ℝ} {c : S → B}
    {σ : Equiv.Perm S} {w : B → ℝ} (h : IsCyclicInSubsets P π c σ w) (j : S) :
    open scoped Classical in ∑ i with c i = c j, P i j = ∑ i with c i = c j, P j i := by
  classical
  have hj : j ∈ ({i | c i = c j} : Finset S) := by simp
  have hσ : c (σ.symm j) = c j := by rw [← h.class_eq (σ.symm j), Equiv.apply_symm_apply]
  have hin : ∑ i ∈ ({i | c i = c j} : Finset S).erase j, P i j =
      ∑ i ∈ ({i | c i = c j} : Finset S).erase j, if i = σ.symm j then w (c j) else 0 := by
    refine sum_congr rfl fun i hi ↦ ?_
    obtain ⟨hij, hi⟩ := mem_erase.1 hi
    have hi : c i = c j := (mem_filter.1 hi).2
    rw [h.cyclic i j hi hij.symm, hi]
    simp only [Equiv.eq_symm_apply, eq_comm]
  have hout : ∑ i ∈ ({i | c i = c j} : Finset S).erase j, P j i =
      ∑ i ∈ ({i | c i = c j} : Finset S).erase j, if i = σ j then w (c j) else 0 := by
    refine sum_congr rfl fun i hi ↦ ?_
    obtain ⟨hij, hi⟩ := mem_erase.1 hi
    exact h.cyclic j i (mem_filter.1 hi).2.symm hij
  rw [← add_sum_erase _ _ hj, ← add_sum_erase _ _ hj, hin, hout, sum_ite_eq', sum_ite_eq']
  congr 1
  have hiff : σ.symm j = j ↔ σ j = j := by rw [Equiv.symm_apply_eq, eq_comm]
  simp only [mem_erase, mem_filter, mem_univ, hσ, h.class_eq j, and_true, ne_eq, hiff]

/-- **Handscomb's chain** (`2.2:handscomb`), p. 101 of Hastings (1970): `π` is a stationary
distribution of `P`. -/
theorem IsCyclicInSubsets.vecMul_eq {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    {π : S → ℝ} {c : S → B} {σ : Equiv.Perm S} {w : B → ℝ} (h : IsCyclicInSubsets P π c σ w) :
    Matrix.vecMul π P = π := by
  classical
  funext j
  calc ∑ i, π i * P i j
      = ∑ i with c i = c j, π i * P i j + ∑ i with ¬ c i = c j, π i * P i j :=
        (sum_filter_add_sum_filter_not _ _ _).symm
    _ = π j * ∑ i with c i = c j, P i j + ∑ i with ¬ c i = c j, π j * P j i := by
        rw [mul_sum]
        congr 1
        · exact sum_congr rfl fun i hi ↦ by rw [h.equally_probable i j (mem_filter.1 hi).2]
        · exact sum_congr rfl fun i hi ↦ h.reversible i j (mem_filter.1 hi).2
    _ = π j * (∑ i with c i = c j, P j i + ∑ i with ¬ c i = c j, P j i) := by
        rw [h.sum_class_eq j, mul_add, mul_sum _ _ (π j), mul_sum _ _ (π j)]
    _ = π j := by
        rw [sum_filter_add_sum_filter_not, Matrix.sum_row_of_mem_rowStochastic hP, mul_one]

omit [Fintype S] in
/-- **Handscomb's chain is irreversible** (`2.2:handscomb-irreversible`), p. 101 of Hastings (1970):
the reversibility condition fails as soon as some cycle has more than two states and is followed
with positive probability. -/
theorem IsCyclicInSubsets.not_reversible {P : Matrix S S ℝ} {π : S → ℝ} (hπ : ∀ i, 0 < π i)
    {c : S → B} {σ : Equiv.Perm S} {w : B → ℝ} (h : IsCyclicInSubsets P π c σ w) {i : S}
    (hi2 : σ (σ i) ≠ i) (hw : 0 < w (c i)) : ¬ ∀ i j, π i * P i j = π j * P j i := by
  intro hrev
  have hi : σ i ≠ i := fun hi ↦ hi2 (by rw [hi, hi])
  have h1 : P i (σ i) = w (c i) := by
    rw [h.cyclic i (σ i) (h.class_eq i).symm hi, ite_eq_left rfl]
  have h2 : P (σ i) i = 0 := by
    rw [h.cyclic (σ i) i (h.class_eq i) hi.symm, ite_eq_right hi2.symm]
  have := hrev i (σ i)
  rw [h1, h2, mul_zero] at this
  exact (mul_pos (hπ i) hw).ne' this

/-- **An example of an irreversible `P`** (`2.2:handscomb-example`), p. 101 of Hastings (1970): the
cycle on three equally probable states is an irreducible chain of the form that Hastings describes,
and the reversibility condition fails. -/
theorem exists_isCyclicInSubsets_not_reversible :
    ∃ P : Matrix (Fin 3) (Fin 3) ℝ, P ∈ Matrix.rowStochastic ℝ (Fin 3) ∧ P.IsIrreducible ∧
      IsCyclicInSubsets P (fun _ ↦ 1 / 3) (fun _ ↦ ()) (finRotate 3) (fun _ ↦ 1) ∧
      ¬ ∀ i j, (1 / 3 : ℝ) * P i j = 1 / 3 * P j i := by
  have h0 (i j : Fin 3) : (0 : ℝ) ≤ !![0, 1, 0; 0, 0, 1; 1, 0, 0] i j := by
    fin_cases i <;> fin_cases j <;> simp
  have hcyc : IsCyclicInSubsets (!![0, 1, 0; 0, 0, 1; 1, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ)
      (fun _ ↦ 1 / 3) (fun _ ↦ ()) (finRotate 3) fun _ ↦ 1 := by
    refine ⟨fun _ ↦ rfl, fun _ _ _ ↦ rfl, fun i j _ hij ↦ ?_, fun _ _ h ↦ absurd rfl h⟩
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  refine ⟨!![0, 1, 0; 0, 0, 1; 1, 0, 0], ?_, ?_, hcyc, ?_⟩
  · refine Matrix.mem_rowStochastic_iff_sum.2 ⟨h0, fun i ↦ ?_⟩
    fin_cases i <;> simp [Fin.sum_univ_three]
  · have h2 : (!![0, 1, 0; 0, 0, 1; 1, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ) ^ 2 =
        !![0, 0, 1; 1, 0, 0; 0, 1, 0] := by
      rw [pow_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
    have h3 : (!![0, 1, 0; 0, 0, 1; 1, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ) ^ 3 = 1 := by
      rw [pow_succ, h2]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
    refine (Matrix.isIrreducible_iff_exists_pow_pos h0).2 fun i j ↦ ?_
    by_cases h : i = j
    · exact ⟨3, by norm_num, by simp [h3, h]⟩
    by_cases h' : j = i + 1
    · refine ⟨1, one_pos, ?_⟩
      subst h'
      fin_cases i <;> simp
    · refine ⟨2, two_pos, ?_⟩
      rw [h2]
      fin_cases i <;> fin_cases j <;> simp at h h' ⊢
  · exact hcyc.not_reversible (i := 0) (fun _ ↦ by norm_num) (by decide) one_pos

end External.Handscomb1962
