module

public import Hastings1970.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.Algebra.Star.Unitary

/-! # Section 3: elementary orthogonal matrices

The elementary orthogonal matrices `E_ij(θ)`, the matrices `E'_ij(θ)`, and the factorization of an
orthogonal matrix into matrices `E'_ij(θ)`, by annihilation of the off-diagonal elements. The
orthogonal `m × m` matrices are the group `Matrix.unitaryGroup (Fin m) ℝ`. -/

@[expose] public section

namespace Hastings1970

open Matrix

variable {m : ℕ}

/-- The group `Matrix.unitaryGroup (Fin m) ℝ` is the group `O(m)` of the orthogonal matrices. -/
theorem mem_orthogonal_iff {H : Matrix (Fin m) (Fin m) ℝ} :
    H ∈ unitaryGroup (Fin m) ℝ ↔ H * Hᵀ = 1 := by
  sorry

/-- **The matrices `E_ij(θ)`** (`3:rotation`), p. 105: `E_ij(θ)` is orthogonal, with determinant `1`. -/
theorem rotation_mem {i j : Fin m} (hij : i ≠ j) (θ : ℝ) :
    rotation i j θ ∈ unitaryGroup (Fin m) ℝ ∧ (rotation i j θ).det = 1 := by
  sorry

/-- **The matrices `E'_ij(θ)`** (`3:signed-rotation`), p. 106: with `r` one of `i` and `j` and `ε = ±1`,
`E'_ij(θ)` is orthogonal, with determinant `ε`. -/
theorem signedRotation_mem {i j r : Fin m} (hij : i ≠ j) (hr : r = i ∨ r = j) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (θ : ℝ) :
    signedRotation i j r ε θ ∈ unitaryGroup (Fin m) ℝ ∧ (signedRotation i j r ε θ).det = ε := by
  sorry

/-- **Annihilation of an element** (`3:annihilation`), p. 106: for `i ≠ j` and any column `c` there is an
angle `θ` for which the element `(j, c)` of `E_ij(θ) H` is zero; the rows other than `i` and `j` are those
of `H`. -/
theorem exists_rotation_annihilates {i j : Fin m} (hij : i ≠ j) (H : Matrix (Fin m) (Fin m) ℝ)
    (c : Fin m) :
    ∃ θ : ℝ, (rotation i j θ * H) j c = 0 ∧
      ∀ a, a ≠ i → a ≠ j → ∀ b, (rotation i j θ * H) a b = H a b := by
  sorry

/-- **The factorization** (`3:factorization`), p. 106: for `m ≥ 2`, every orthogonal matrix `H` is a
product of matrices of the form `E'_ij(θ)`. -/
theorem exists_eq_prod_signedRotation (hm : 2 ≤ m) {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H ∈ unitaryGroup (Fin m) ℝ) :
    ∃ l : List (Matrix (Fin m) (Fin m) ℝ),
      (∀ E ∈ l, ∃ i j r : Fin m, ∃ ε θ : ℝ, i ≠ j ∧ (r = i ∨ r = j) ∧ (ε = 1 ∨ ε = -1) ∧
        E = signedRotation i j r ε θ) ∧ H = l.prod := by
  sorry

/-- **The factorization with `|H| = 1`** (`3:factorization-special`): for `m ≥ 2`, every orthogonal
matrix with determinant `1` is a product of matrices `E_ij(θ)`, so the process restricted to `|H| = 1` is
irreducible too. -/
theorem exists_eq_prod_rotation (hm : 2 ≤ m) {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H ∈ unitaryGroup (Fin m) ℝ) (hdet : H.det = 1) :
    ∃ l : List (Matrix (Fin m) (Fin m) ℝ),
      (∀ E ∈ l, ∃ i j : Fin m, ∃ θ : ℝ, i ≠ j ∧ E = rotation i j θ) ∧ H = l.prod := by
  sorry

/-- The elementary unitary matrix `U_ij(θ, φ)` (Section 3, (iii)): `u_ii = u_jj = cos θ`,
`u_ij = e^{-iφ} sin θ`, `u_ji = -e^{iφ} sin θ`, and the identity elsewhere. -/
noncomputable def unitaryRotation (i j : Fin m) (θ φ : ℝ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun a b ↦
    if a = i ∧ b = i then (Real.cos θ : ℂ)
    else if a = i ∧ b = j then Complex.exp (-(φ * Complex.I)) * Real.sin θ
    else if a = j ∧ b = i then -Complex.exp (φ * Complex.I) * Real.sin θ
    else if a = j ∧ b = j then (Real.cos θ : ℂ)
    else if a = b then 1 else 0

/-- The matrix `U'_ij(θ, φ)` (Section 3, (iii)): `U_ij(θ, φ)` with its row `i` multiplied by
`e^{iγ}`. -/
noncomputable def phasedRotation (i j : Fin m) (θ φ γ : ℝ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun a b ↦
    (if a = i then Complex.exp (γ * Complex.I) else 1) * unitaryRotation i j θ φ a b

/-- **The matrices `U_ij(θ, φ)` and `U'_ij(θ, φ)`** (`3:unitary-rotation`), p. 107, are unitary. -/
theorem phasedRotation_mem {i j : Fin m} (hij : i ≠ j) (θ φ γ : ℝ) :
    unitaryRotation i j θ φ ∈ unitaryGroup (Fin m) ℂ ∧
      phasedRotation i j θ φ γ ∈ unitaryGroup (Fin m) ℂ := by
  sorry

/-- **The factorization of a unitary matrix** (`3:unitary-factorization`), p. 107: by an annihilation
argument, for `m ≥ 2` every unitary matrix is a product of matrices of the form `U'_ij(θ, φ)`. -/
theorem exists_eq_prod_phasedRotation (hm : 2 ≤ m) {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : U ∈ unitaryGroup (Fin m) ℂ) :
    ∃ l : List (Matrix (Fin m) (Fin m) ℂ),
      (∀ E ∈ l, ∃ i j : Fin m, ∃ θ φ γ : ℝ, i ≠ j ∧ E = phasedRotation i j θ φ γ) ∧
        U = l.prod := by
  sorry

/-- **Permutation matrices** (`3:permutation-matrix`), p. 107: for `θ = π/2`, `E_ij(θ)` interchanges the
rows `i` and `j` of a matrix and changes the sign of one of them. The paper says that `θ = π/2` generates
random permutation matrices: the matrices generated are permutation matrices up to the signs of their
elements. -/
theorem rotation_pi_div_two {i j : Fin m} (hij : i ≠ j) (H : Matrix (Fin m) (Fin m) ℝ) :
    (∀ b, (rotation i j (Real.pi / 2) * H) i b = H j b) ∧
      (∀ b, (rotation i j (Real.pi / 2) * H) j b = -H i b) ∧
      (∀ a, a ≠ i → a ≠ j → ∀ b, (rotation i j (Real.pi / 2) * H) a b = H a b) ∧
      ∀ a b, |rotation i j (Real.pi / 2) a b| = (Equiv.swap i j).permMatrix ℝ a b := by
  sorry

end Hastings1970
