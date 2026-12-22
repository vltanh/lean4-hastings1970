module

public import Hastings1970.Defs
public import Mathlib.LinearAlgebra.Matrix.IsDiag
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
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]

/-- The row `i` of `E_ij(θ) A` is `cos θ` times the row `i` of `A` plus `sin θ` times its row `j`.
-/
theorem rotation_mul_apply_left {n : Type*} {i j : Fin m} (hij : i ≠ j) (θ : ℝ)
    (A : Matrix (Fin m) n ℝ) (b : n) :
    (rotation i j θ * A) i b = Real.cos θ * A i b + Real.sin θ * A j b := by
  rw [Matrix.mul_apply, Finset.sum_eq_add i j hij]
  · simp [rotation, hij.symm]
  · rintro x - ⟨hi, hj⟩
    simp [rotation, hij, hi, hj, Ne.symm hi]
  · simp
  · simp

/-- The row `j` of `E_ij(θ) A` is `-sin θ` times the row `i` of `A` plus `cos θ` times its row `j`.
-/
theorem rotation_mul_apply_right {n : Type*} {i j : Fin m} (hij : i ≠ j) (θ : ℝ)
    (A : Matrix (Fin m) n ℝ) (b : n) :
    (rotation i j θ * A) j b = -Real.sin θ * A i b + Real.cos θ * A j b := by
  rw [Matrix.mul_apply, Finset.sum_eq_add i j hij]
  · simp [rotation, hij.symm]
  · rintro x - ⟨hi, hj⟩
    simp [rotation, hij.symm, hi, hj, Ne.symm hj]
  · simp
  · simp

/-- The rows of `E_ij(θ) A` other than `i` and `j` are those of `A`. -/
theorem rotation_mul_apply_of_ne {n : Type*} {i j a : Fin m} (hi : a ≠ i) (hj : a ≠ j) (θ : ℝ)
    (A : Matrix (Fin m) n ℝ) (b : n) : (rotation i j θ * A) a b = A a b := by
  simp [Matrix.mul_apply, rotation, hi, hj]

/-- `E_ij(0)` is the identity matrix. -/
theorem rotation_zero {i j : Fin m} (hij : i ≠ j) : rotation i j 0 = 1 := by
  ext a b
  rw [← Matrix.mul_one (rotation i j 0)]
  rcases eq_or_ne a i with rfl | hi
  · simp [rotation_mul_apply_left hij]
  rcases eq_or_ne a j with rfl | hj
  · simp [rotation_mul_apply_right hij]
  · rw [rotation_mul_apply_of_ne hi hj]

/-- `E_ij(θ) E_ij(θ') = E_ij(θ + θ')`. -/
theorem rotation_mul_rotation {i j : Fin m} (hij : i ≠ j) (θ θ' : ℝ) :
    rotation i j θ * rotation i j θ' = rotation i j (θ + θ') := by
  ext a b
  rw [← Matrix.mul_one (rotation i j θ'), ← Matrix.mul_one (rotation i j (θ + θ'))]
  rcases eq_or_ne a i with rfl | hi
  · simp only [rotation_mul_apply_left hij, rotation_mul_apply_right hij, Real.cos_add,
      Real.sin_add]
    ring
  rcases eq_or_ne a j with rfl | hj
  · simp only [rotation_mul_apply_left hij, rotation_mul_apply_right hij, Real.cos_add,
      Real.sin_add]
    ring
  · simp only [rotation_mul_apply_of_ne hi hj]

/-- The transpose of `E_ij(θ)` is `E_ij(-θ)`. -/
theorem transpose_rotation {i j : Fin m} (hij : i ≠ j) (θ : ℝ) :
    (rotation i j θ)ᵀ = rotation i j (-θ) := by
  ext a b
  simp only [rotation, transpose_apply, of_apply, Real.cos_neg, Real.sin_neg, neg_neg]
  grind

/-- **The matrices `E_ij(θ)`** (`3:rotation`), p. 105: `E_ij(θ)` is orthogonal, with determinant
`1`. -/
theorem rotation_mem {i j : Fin m} (hij : i ≠ j) (θ : ℝ) :
    rotation i j θ ∈ unitaryGroup (Fin m) ℝ ∧ (rotation i j θ).det = 1 := by
  have h (θ : ℝ) : rotation i j θ * (rotation i j θ)ᵀ = 1 := by
    rw [transpose_rotation hij, rotation_mul_rotation hij, add_neg_cancel, rotation_zero hij]
  refine ⟨mem_orthogonal_iff.2 (h θ), ?_⟩
  have h2 := congrArg det (h (θ / 2))
  rw [det_mul, det_transpose, det_one] at h2
  rw [← add_halves θ, ← rotation_mul_rotation hij, det_mul, h2]

/-- `E'_ij(θ)` is the product of a diagonal matrix, with `ε` in the row `r`, and `E_ij(θ)`. -/
theorem signedRotation_eq (i j r : Fin m) (ε θ : ℝ) :
    signedRotation i j r ε θ = diagonal (fun a ↦ if a = r then ε else 1) * rotation i j θ := by
  ext a b
  rw [diagonal_mul]
  rfl

/-- **The matrices `E'_ij(θ)`** (`3:signed-rotation`), p. 106: for `ε = ±1`, `E'_ij(θ)` is
orthogonal, with determinant `ε`. In the paper the row `r` is `i` or `j`; any row will do. -/
theorem signedRotation_mem {i j r : Fin m} (hij : i ≠ j) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (θ : ℝ) :
    signedRotation i j r ε θ ∈ unitaryGroup (Fin m) ℝ ∧ (signedRotation i j r ε θ).det = ε := by
  rw [signedRotation_eq]
  constructor
  · refine mul_mem (mem_orthogonal_iff.2 ?_) (rotation_mem hij θ).1
    rw [diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    ext a
    rcases hε with rfl | rfl <;> split_ifs <;> simp
  · rw [det_mul, det_diagonal, (rotation_mem hij θ).2, mul_one, Finset.prod_ite_eq' Finset.univ r]
    simp

/-- **Annihilation of an element** (`3:annihilation`), p. 106: for `i ≠ j` and any column `c` there
is an angle `θ` for which the element `(j, c)` of `E_ij(θ) H` is zero; the rows other than `i` and
`j` are those of `H`. -/
theorem exists_rotation_annihilates {i j : Fin m} (hij : i ≠ j) (H : Matrix (Fin m) (Fin m) ℝ)
    (c : Fin m) :
    ∃ θ : ℝ, (rotation i j θ * H) j c = 0 ∧
      ∀ a, a ≠ i → a ≠ j → ∀ b, (rotation i j θ * H) a b = H a b := by
  set z : ℂ := ⟨H i c, H j c⟩
  refine ⟨z.arg, ?_, fun a hi hj b ↦ rotation_mul_apply_of_ne hi hj _ H b⟩
  rw [rotation_mul_apply_right hij]
  have h1 : ‖z‖ * Real.cos z.arg = H i c := Complex.norm_mul_cos_arg z
  have h2 : ‖z‖ * Real.sin z.arg = H j c := Complex.norm_mul_sin_arg z
  rw [← h1, ← h2]
  ring

section Annihilation

variable {𝕜 : Type*} [RCLike 𝕜] {S : Set (Matrix (Fin m) (Fin m) 𝕜)}

/-- A set `S` of matrices has the annihilation property when, for `i ≠ j` and any column `c` of a
matrix `H`, there is `E` in `S` such that the element `(j, c)` of `E H` is zero, the rows of `E H`
other than `i` and `j` are those of `H`, and the rows `i` and `j` of `E H` have a zero in every
column in which the rows `i` and `j` of `H` have one. -/
private def Annihilates (S : Set (Matrix (Fin m) (Fin m) 𝕜)) : Prop :=
  ∀ (H : Matrix (Fin m) (Fin m) 𝕜) (i j c : Fin m), i ≠ j → ∃ E ∈ S, (E * H) j c = 0 ∧
    (∀ a, a ≠ i → a ≠ j → ∀ b, (E * H) a b = H a b) ∧
    ∀ b, H i b = 0 → H j b = 0 → (E * H) i b = 0 ∧ (E * H) j b = 0

/-- The first column that is not yet annihilated, `c`, is annihilated below the diagonal, one
element at a time. -/
private theorem Annihilates.exists_column (hS : Annihilates S) (H : Matrix (Fin m) (Fin m) 𝕜)
    (c : Fin m) (hH : ∀ a b, a ≠ b → a < c ∨ b < c → H a b = 0) (n : ℕ) :
    ∃ l : List (Matrix (Fin m) (Fin m) 𝕜), (∀ E ∈ l, E ∈ S) ∧
      (∀ a b, a ≠ b → a < c ∨ b < c → (l.prod * H) a b = 0) ∧
      ∀ a, c < a → (a : ℕ) < n → (l.prod * H) a c = 0 := by
  induction n with
  | zero => exact ⟨[], by simp, by simpa using hH, by simp⟩
  | succ n ih =>
    obtain ⟨l, hl, hd, hc⟩ := ih
    by_cases hn : (c : ℕ) < n ∧ n < m
    · set j : Fin m := ⟨n, hn.2⟩
      have hcj : c < j := hn.1
      obtain ⟨E, hE, h0, hne, hz⟩ := hS (l.prod * H) c j c hcj.ne
      refine ⟨E :: l, by simpa [hE] using hl, fun a b hab h ↦ ?_, fun a ha han ↦ ?_⟩
      · rw [List.prod_cons, Matrix.mul_assoc]
        by_cases hac : a = c
        · subst hac
          have hb : b < a := h.resolve_left (lt_irrefl a)
          exact (hz b (hd a b hab h) (hd j b (hb.trans hcj).ne' (.inr hb))).1
        by_cases haj : a = j
        · subst haj
          have hb : b < c := h.resolve_left hcj.not_gt
          exact (hz b (hd c b hb.ne' (.inr hb)) (hd j b hab h)).2
        rw [hne a hac haj, hd a b hab h]
      · rw [List.prod_cons, Matrix.mul_assoc]
        by_cases haj : a = j
        · rw [haj, h0]
        have : (a : ℕ) ≠ n := fun h ↦ haj (Fin.ext h)
        rw [hne a ha.ne' haj, hc a ha (by lia)]
    · refine ⟨l, hl, hd, fun a ha han ↦ hc a ha ?_⟩
      have := a.isLt
      have : (c : ℕ) < a := ha
      lia

/-- A unitary matrix whose elements in the column `c` off the diagonal are zero has zeros in the row
`c` off the diagonal. -/
private theorem row_eq_zero {H : Matrix (Fin m) (Fin m) 𝕜} (hH : H ∈ unitaryGroup (Fin m) 𝕜)
    {c : Fin m} (hc : ∀ a, a ≠ c → H a c = 0) {b : Fin m} (hb : b ≠ c) : H c b = 0 := by
  have h1 := congrFun (congrFun (mem_unitaryGroup_iff'.1 hH) c) c
  have h2 := congrFun (congrFun (mem_unitaryGroup_iff'.1 hH) c) b
  rw [Matrix.mul_apply, Finset.sum_eq_single c (fun a _ ha ↦ by simp [hc a ha]) (by simp)] at h1 h2
  rw [Matrix.one_apply_eq] at h1
  rw [Matrix.one_apply_ne hb.symm] at h2
  exact (mul_eq_zero.1 h2).resolve_left (left_ne_zero_of_mul_eq_one h1)

/-- **The first column annihilated** (`3:orthogonal-corner`), p. 106: when the elements of the first
column of an orthogonal matrix below the diagonal are zero, the other elements of the first row are
zero and the diagonal element is `1` or `-1`. -/
theorem eq_zero_of_column {H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hH : H ∈ unitaryGroup (Fin (m + 1)) ℝ) (h : ∀ i, i ≠ 0 → H i 0 = 0) :
    (∀ j, j ≠ 0 → H 0 j = 0) ∧ (H 0 0 = 1 ∨ H 0 0 = -1) := by
  refine ⟨fun j hj ↦ row_eq_zero hH h hj, mul_self_eq_one_iff.1 ?_⟩
  have h1 := congrFun (congrFun (mem_unitaryGroup_iff'.1 hH) 0) 0
  rwa [Matrix.mul_apply, Finset.sum_eq_single 0 (fun i _ hi ↦ by simp [h i hi]) (by simp),
    Matrix.one_apply_eq] at h1

/-- **The annihilation argument**: for a unitary matrix `H` there are matrices of `S` whose product
`R` makes `R H` diagonal, when `S` is a set of unitary matrices with the annihilation property. -/
private theorem Annihilates.exists_isDiag (hS : Annihilates S)
    (hU : ∀ E ∈ S, E ∈ unitaryGroup (Fin m) 𝕜) {H : Matrix (Fin m) (Fin m) 𝕜}
    (hH : H ∈ unitaryGroup (Fin m) 𝕜) :
    ∃ l : List (Matrix (Fin m) (Fin m) 𝕜), (∀ E ∈ l, E ∈ S) ∧ (l.prod * H).IsDiag := by
  suffices h : ∀ k : ℕ, ∃ l : List (Matrix (Fin m) (Fin m) 𝕜), (∀ E ∈ l, E ∈ S) ∧
      ∀ a b : Fin m, a ≠ b → (a : ℕ) < k ∨ (b : ℕ) < k → (l.prod * H) a b = 0 by
    obtain ⟨l, hl, h⟩ := h m
    exact ⟨l, hl, fun a b hab ↦ h a b hab (.inl a.isLt)⟩
  intro k
  induction k with
  | zero => exact ⟨[], by simp, by simp⟩
  | succ k ih =>
    obtain ⟨l, hl, hd⟩ := ih
    by_cases hk : k < m
    · set c : Fin m := ⟨k, hk⟩
      obtain ⟨l', hl', hd', hc⟩ := hS.exists_column (l.prod * H) c hd m
      refine ⟨l' ++ l, fun E hE ↦ (List.mem_append.1 hE).elim (hl' E) (hl E), ?_⟩
      rw [List.prod_append, Matrix.mul_assoc]
      have hcol (a : Fin m) (ha : a ≠ c) : (l'.prod * (l.prod * H)) a c = 0 := by
        rcases ha.lt_or_gt with h | h
        · exact hd' a c ha (.inl h)
        · exact hc a h a.isLt
      have hmem : l'.prod * (l.prod * H) ∈ unitaryGroup (Fin m) 𝕜 :=
        mul_mem (list_prod_mem fun E hE ↦ hU E (hl' E hE))
          (mul_mem (list_prod_mem fun E hE ↦ hU E (hl E hE)) hH)
      intro a b hab h
      by_cases hbc : b = c
      · subst hbc
        exact hcol a hab
      by_cases hac : a = c
      · subst hac
        exact row_eq_zero hmem hcol hbc
      have ha : (a : ℕ) ≠ k := fun h ↦ hac (Fin.ext h)
      have hb : (b : ℕ) ≠ k := fun h ↦ hbc (Fin.ext h)
      exact hd' a b hab (h.imp (fun h ↦ show (a : ℕ) < k by lia) fun h ↦ show (b : ℕ) < k by lia)
    · refine ⟨l, hl, fun a b hab _ ↦ hd a b hab (.inl ?_)⟩
      have := a.isLt
      lia

/-- When `S` is a set of unitary matrices, closed under inversion, with the annihilation property,
every unitary matrix is the product of a product of matrices of `S` and a diagonal unitary matrix.
-/
private theorem Annihilates.exists_eq_prod_mul_diagonal (hS : Annihilates S)
    (hU : ∀ E ∈ S, E ∈ unitaryGroup (Fin m) 𝕜) (hinv : ∀ E ∈ S, star E ∈ S)
    {H : Matrix (Fin m) (Fin m) 𝕜} (hH : H ∈ unitaryGroup (Fin m) 𝕜) :
    ∃ (l : List (Matrix (Fin m) (Fin m) 𝕜)) (d : Fin m → 𝕜), (∀ E ∈ l, E ∈ S) ∧ (∀ i, ‖d i‖ = 1) ∧
      H = l.prod * diagonal d := by
  obtain ⟨l, hl, hd⟩ := hS.exists_isDiag hU hH
  have hR : l.prod ∈ unitaryGroup (Fin m) 𝕜 := list_prod_mem fun E hE ↦ hU E (hl E hE)
  refine ⟨(l.map conjTranspose).reverse, (l.prod * H).diag, ?_, fun i ↦ ?_, ?_⟩
  · intro E hE
    obtain ⟨F, hF, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hE)
    exact hinv F (hl F hF)
  · have h := congrFun (congrFun (mem_unitaryGroup_iff'.1 (mul_mem hR hH)) i) i
    rw [← hd.diagonal_diag, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      diagonal_apply_eq, Matrix.one_apply_eq] at h
    have h' : (‖(l.prod * H).diag i‖ ^ 2 : 𝕜) = 1 := by
      rw [← RCLike.conj_mul, ← h]
      rfl
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast h')
  · rw [hd.diagonal_diag, ← conjTranspose_list_prod, ← Matrix.mul_assoc, ← star_eq_conjTranspose,
      mem_unitaryGroup_iff'.1 hR, Matrix.one_mul]

/-- A diagonal matrix is the product of the diagonal matrices that have one of its diagonal elements
and `1` in the other places. -/
private theorem diagonal_eq_prod_ofFn (d : Fin m → 𝕜) :
    diagonal d = (List.ofFn fun i ↦ diagonal fun a ↦ if a = i then d i else 1).prod := by
  have h := map_list_prod (diagonalRingHom (Fin m) 𝕜)
    (List.ofFn fun i ↦ fun a ↦ if a = i then d i else 1)
  rw [List.map_ofFn, List.prod_ofFn] at h
  refine Eq.trans ?_ h
  rw [diagonalRingHom_apply]
  congr 1
  ext a
  simp

end Annihilation


section Orthogonal

private theorem annihilates_rotation : Annihilates
    {E : Matrix (Fin m) (Fin m) ℝ | ∃ i j : Fin m, ∃ θ : ℝ, i ≠ j ∧ E = rotation i j θ} := by
  intro H i j c hij
  obtain ⟨θ, h0, hne⟩ := exists_rotation_annihilates hij H c
  refine ⟨_, ⟨i, j, θ, hij, rfl⟩, h0, hne, fun b hi hj ↦ ?_⟩
  rw [rotation_mul_apply_left hij, rotation_mul_apply_right hij, hi, hj]
  simp

/-- Every orthogonal matrix is the product of matrices `E_ij(θ)` and of a diagonal matrix with
elements `1` and `-1` on the diagonal. -/
private theorem exists_eq_prod_rotation_mul_diagonal {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H ∈ unitaryGroup (Fin m) ℝ) :
    ∃ (l : List (Matrix (Fin m) (Fin m) ℝ)) (d : Fin m → ℝ),
      (∀ E ∈ l, ∃ i j : Fin m, ∃ θ : ℝ, i ≠ j ∧ E = rotation i j θ) ∧
        (∀ i, d i = 1 ∨ d i = -1) ∧ H = l.prod * diagonal d := by
  obtain ⟨l, d, hl, hd, h⟩ := annihilates_rotation.exists_eq_prod_mul_diagonal
    (by rintro _ ⟨i, j, θ, hij, rfl⟩; exact (rotation_mem hij θ).1)
    (by
      rintro _ ⟨i, j, θ, hij, rfl⟩
      refine ⟨i, j, -θ, hij, ?_⟩
      rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_rotation hij]) hH
  exact ⟨l, d, hl, fun i ↦ eq_or_eq_neg_of_abs_eq (hd i), h⟩

/-- **The factorization** (`3:factorization`), p. 106: for `m ≥ 2`, every orthogonal matrix `H` is a
product of matrices of the form `E'_ij(θ)`. -/
theorem exists_eq_prod_signedRotation (hm : 2 ≤ m) {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H ∈ unitaryGroup (Fin m) ℝ) :
    ∃ l : List (Matrix (Fin m) (Fin m) ℝ),
      (∀ E ∈ l, ∃ i j r : Fin m, ∃ ε θ : ℝ, i ≠ j ∧ (r = i ∨ r = j) ∧ (ε = 1 ∨ ε = -1) ∧
        E = signedRotation i j r ε θ) ∧ H = l.prod := by
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 hm
  obtain ⟨l, d, hl, hd, rfl⟩ := exists_eq_prod_rotation_mul_diagonal hH
  refine ⟨l ++ List.ofFn fun i ↦ diagonal fun a ↦ if a = i then d i else 1, fun E hE ↦ ?_, ?_⟩
  · rcases List.mem_append.1 hE with hE | hE
    · obtain ⟨i, j, θ, hij, rfl⟩ := hl E hE
      exact ⟨i, j, i, 1, θ, hij, .inl rfl, .inl rfl, by simp [signedRotation_eq]⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hE
      obtain ⟨j, hj⟩ := exists_ne i
      exact ⟨i, j, i, d i, 0, hj.symm, .inl rfl, hd i, by
        rw [signedRotation_eq, rotation_zero hj.symm, Matrix.mul_one]⟩
  · rw [List.prod_append, ← diagonal_eq_prod_ofFn]

/-- `E_ij(π)` is the diagonal matrix with `-1` in the places `i` and `j` and `1` in the others. -/
private theorem rotation_pi {i j : Fin m} (hij : i ≠ j) :
    rotation i j Real.pi = diagonal fun a ↦ if a = i ∨ a = j then -1 else 1 := by
  ext a b
  simp only [rotation, of_apply, diagonal_apply, Real.cos_pi, Real.sin_pi, neg_zero]
  grind

/-- A diagonal matrix with an even number of elements `-1` on the diagonal, the others being `1`, is
a product of matrices `E_ij(π)`. -/
private theorem diagonal_eq_prod_rotation (s : Finset (Fin m)) (hs : Even s.card) :
    ∃ l : List (Matrix (Fin m) (Fin m) ℝ),
      (∀ E ∈ l, ∃ i j : Fin m, ∃ θ : ℝ, i ≠ j ∧ E = rotation i j θ) ∧
        (diagonal fun a ↦ if a ∈ s then (-1 : ℝ) else 1) = l.prod := by
  induction s using Finset.strongInduction with
  | H s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · exact ⟨[], by simp, by simp⟩
    obtain ⟨j, hj⟩ : (s.erase i).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hi]
      have := Finset.card_pos.2 ⟨i, hi⟩
      grind
    obtain ⟨hji, hjs⟩ := Finset.mem_erase.1 hj
    obtain ⟨l, hl, h⟩ := ih ((s.erase i).erase j)
      ((Finset.erase_ssubset hj).trans (Finset.erase_ssubset hi)) (by
        rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem hi]
        grind)
    refine ⟨rotation i j Real.pi :: l, ?_, ?_⟩
    · exact List.forall_mem_cons.2 ⟨⟨i, j, _, hji.symm, rfl⟩, hl⟩
    · rw [List.prod_cons, ← h, rotation_pi hji.symm, diagonal_mul_diagonal]
      congr 1
      ext a
      grind

/-- **The factorization with `|H| = 1`** (`3:factorization-special`): every orthogonal matrix with
determinant `1` is a product of matrices `E_ij(θ)`, so the process restricted to `|H| = 1` is
irreducible too. p. 105 uses the matrices `E_ij(θ)` with `|H| = 1`; the paper proves the
factorization only for `E'_ij(θ)`. -/
theorem exists_eq_prod_rotation {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H ∈ unitaryGroup (Fin m) ℝ) (hdet : H.det = 1) :
    ∃ l : List (Matrix (Fin m) (Fin m) ℝ),
      (∀ E ∈ l, ∃ i j : Fin m, ∃ θ : ℝ, i ≠ j ∧ E = rotation i j θ) ∧ H = l.prod := by
  obtain ⟨l, d, hl, hd, rfl⟩ := exists_eq_prod_rotation_mul_diagonal hH
  have hl1 : l.prod.det = 1 := by
    rw [← coe_detMonoidHom, map_list_prod]
    refine List.prod_eq_one fun x hx ↦ ?_
    obtain ⟨E, hE, rfl⟩ := List.mem_map.1 hx
    obtain ⟨i, j, θ, hij, rfl⟩ := hl E hE
    exact (rotation_mem hij θ).2
  have hds : d = fun a ↦ if a ∈ Finset.univ.filter (d · = -1) then (-1 : ℝ) else 1 := by
    ext a
    rcases hd a with h | h <;> simp [h]
  have hs : Even (Finset.univ.filter (d · = -1)).card := by
    rw [det_mul, hl1, one_mul, det_diagonal, hds, Finset.prod_ite_mem, Finset.univ_inter,
      Finset.prod_const] at hdet
    exact (neg_one_pow_eq_one_iff_even (by norm_num)).1 hdet
  obtain ⟨l', hl', h⟩ := diagonal_eq_prod_rotation _ hs
  refine ⟨l ++ l', fun E hE ↦ (List.mem_append.1 hE).elim (hl E) (hl' E), ?_⟩
  rw [List.prod_append, ← h, ← hds]

end Orthogonal


section Unitary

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
`e^{iγ}`. The paper prints `U'_ij(θ, φ)` for `U_ij(θ, φ)` in this definition. -/
noncomputable def phasedRotation (i j : Fin m) (θ φ γ : ℝ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun a b ↦
    (if a = i then Complex.exp (γ * Complex.I) else 1) * unitaryRotation i j θ φ a b

/-- The row `i` of `U_ij(θ, φ) A` is `cos θ` times the row `i` of `A` plus `e^{-iφ} sin θ` times its
row `j`. -/
theorem unitaryRotation_mul_apply_left {n : Type*} {i j : Fin m} (hij : i ≠ j) (θ φ : ℝ)
    (A : Matrix (Fin m) n ℂ) (b : n) :
    (unitaryRotation i j θ φ * A) i b =
      Real.cos θ * A i b + Complex.exp (-(φ * Complex.I)) * Real.sin θ * A j b := by
  rw [Matrix.mul_apply, Finset.sum_eq_add i j hij]
  · simp [unitaryRotation, hij.symm]
  · rintro x - ⟨hi, hj⟩
    simp [unitaryRotation, hij, hi, hj, Ne.symm hi]
  · simp
  · simp

/-- The row `j` of `U_ij(θ, φ) A` is `-e^{iφ} sin θ` times the row `i` of `A` plus `cos θ` times its
row `j`. -/
theorem unitaryRotation_mul_apply_right {n : Type*} {i j : Fin m} (hij : i ≠ j) (θ φ : ℝ)
    (A : Matrix (Fin m) n ℂ) (b : n) :
    (unitaryRotation i j θ φ * A) j b =
      -Complex.exp (φ * Complex.I) * Real.sin θ * A i b + Real.cos θ * A j b := by
  rw [Matrix.mul_apply, Finset.sum_eq_add i j hij]
  · simp [unitaryRotation, hij.symm]
  · rintro x - ⟨hi, hj⟩
    simp [unitaryRotation, hij.symm, hi, hj, Ne.symm hj]
  · simp
  · simp

/-- The rows of `U_ij(θ, φ) A` other than `i` and `j` are those of `A`. -/
theorem unitaryRotation_mul_apply_of_ne {n : Type*} {i j a : Fin m} (hi : a ≠ i) (hj : a ≠ j)
    (θ φ : ℝ) (A : Matrix (Fin m) n ℂ) (b : n) : (unitaryRotation i j θ φ * A) a b = A a b := by
  simp [Matrix.mul_apply, unitaryRotation, hi, hj]

/-- `U_ij(0, φ)` is the identity matrix. -/
theorem unitaryRotation_zero {i j : Fin m} (hij : i ≠ j) (φ : ℝ) : unitaryRotation i j 0 φ = 1 := by
  ext a b
  rw [← Matrix.mul_one (unitaryRotation i j 0 φ)]
  rcases eq_or_ne a i with rfl | hi
  · simp [unitaryRotation_mul_apply_left hij]
  rcases eq_or_ne a j with rfl | hj
  · simp [unitaryRotation_mul_apply_right hij]
  · rw [unitaryRotation_mul_apply_of_ne hi hj]

/-- `U_ij(θ, φ) U_ij(θ', φ) = U_ij(θ + θ', φ)`. -/
theorem unitaryRotation_mul_unitaryRotation {i j : Fin m} (hij : i ≠ j) (θ θ' φ : ℝ) :
    unitaryRotation i j θ φ * unitaryRotation i j θ' φ = unitaryRotation i j (θ + θ') φ := by
  have he : Complex.exp (-(φ * Complex.I)) * Complex.exp (φ * Complex.I) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  ext a b
  rw [← Matrix.mul_one (unitaryRotation i j θ' φ),
    ← Matrix.mul_one (unitaryRotation i j (θ + θ') φ)]
  rcases eq_or_ne a i with rfl | hi
  · simp only [unitaryRotation_mul_apply_left hij, unitaryRotation_mul_apply_right hij,
      Real.cos_add, Real.sin_add, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
    linear_combination (-(Real.sin θ * Real.sin θ' * (1 : Matrix (Fin m) (Fin m) ℂ) a b) : ℂ) * he
  rcases eq_or_ne a j with rfl | hj
  · simp only [unitaryRotation_mul_apply_left hij, unitaryRotation_mul_apply_right hij,
      Real.cos_add, Real.sin_add, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
    linear_combination (-(Real.sin θ * Real.sin θ' * (1 : Matrix (Fin m) (Fin m) ℂ) a b) : ℂ) * he
  · simp only [unitaryRotation_mul_apply_of_ne hi hj]

/-- The conjugate transpose of `U_ij(θ, φ)` is `U_ij(-θ, φ)`. -/
theorem conjTranspose_unitaryRotation {i j : Fin m} (hij : i ≠ j) (θ φ : ℝ) :
    (unitaryRotation i j θ φ)ᴴ = unitaryRotation i j (-θ) φ := by
  have h1 : star (Complex.exp (φ * Complex.I)) = Complex.exp (-(φ * Complex.I)) := by
    rw [RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  have h2 : star (Complex.exp (-(φ * Complex.I))) = Complex.exp (φ * Complex.I) := by
    rw [← h1, star_star]
  ext a b
  simp only [unitaryRotation, conjTranspose_apply, of_apply, Real.cos_neg, Real.sin_neg,
    apply_ite star, star_mul', star_neg, h1, h2, star_one, star_zero, RCLike.star_def,
    Complex.conj_ofReal, Complex.ofReal_neg, mul_neg, neg_mul, neg_neg]
  grind

/-- `U'_ij(θ, φ)` is the product of a diagonal matrix, with `e^{iγ}` in the row `i`, and
`U_ij(θ, φ)`. -/
theorem phasedRotation_eq (i j : Fin m) (θ φ γ : ℝ) :
    phasedRotation i j θ φ γ =
      diagonal (fun a ↦ if a = i then Complex.exp (γ * Complex.I) else 1) *
        unitaryRotation i j θ φ := by
  ext a b
  rw [diagonal_mul]
  rfl

/-- **The matrices `U_ij(θ, φ)` and `U'_ij(θ, φ)`** (`3:unitary-rotation`), p. 107, are unitary.

Departure from the paper, a misprint: the paper obtains `U'_ij(θ, φ)` by multiplying the row `i` "of
`U'_ij(θ, φ)`" by `e^{iγ}`, for `U_ij(θ, φ)`. -/
theorem phasedRotation_mem {i j : Fin m} (hij : i ≠ j) (θ φ γ : ℝ) :
    unitaryRotation i j θ φ ∈ unitaryGroup (Fin m) ℂ ∧
      phasedRotation i j θ φ γ ∈ unitaryGroup (Fin m) ℂ := by
  have h : unitaryRotation i j θ φ ∈ unitaryGroup (Fin m) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_unitaryRotation hij,
      unitaryRotation_mul_unitaryRotation hij, add_neg_cancel, unitaryRotation_zero hij]
  refine ⟨h, ?_⟩
  rw [phasedRotation_eq]
  refine mul_mem (mem_unitaryGroup_iff.2 ?_) h
  rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  ext a
  simp only [Pi.star_apply]
  split_ifs
  · rw [RCLike.star_def, RCLike.mul_conj, Complex.norm_exp_ofReal_mul_I]
    simp
  · simp

private theorem annihilates_unitaryRotation : Annihilates
    {E : Matrix (Fin m) (Fin m) ℂ | ∃ i j : Fin m, ∃ θ φ : ℝ, i ≠ j ∧
      E = unitaryRotation i j θ φ} := by
  intro H i j c hij
  set x := H i c
  set y := H j c
  set z : ℂ := ⟨‖x‖, ‖y‖⟩
  refine ⟨_, ⟨i, j, z.arg, y.arg - x.arg, hij, rfl⟩, ?_,
    fun a hi hj b ↦ unitaryRotation_mul_apply_of_ne hi hj _ _ H b, fun b hi hj ↦ ?_⟩
  · have h1 : ‖z‖ * Real.cos z.arg = ‖x‖ := Complex.norm_mul_cos_arg z
    have h2 : ‖z‖ * Real.sin z.arg = ‖y‖ := Complex.norm_mul_sin_arg z
    have hx : ‖x‖ * Complex.exp (x.arg * Complex.I) = x := Complex.norm_mul_exp_arg_mul_I x
    have hy : ‖y‖ * Complex.exp (y.arg * Complex.I) = y := Complex.norm_mul_exp_arg_mul_I y
    rw [← h1, Complex.ofReal_mul] at hx
    rw [← h2, Complex.ofReal_mul] at hy
    have he : Complex.exp (((y.arg - x.arg : ℝ) : ℂ) * Complex.I) *
        Complex.exp (x.arg * Complex.I) = Complex.exp (y.arg * Complex.I) := by
      rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, sub_add_cancel]
    rw [unitaryRotation_mul_apply_right hij]
    linear_combination (-(‖z‖ * Real.sin z.arg * Real.cos z.arg) : ℂ) * he +
      Complex.exp (((y.arg - x.arg : ℝ) : ℂ) * Complex.I) * Real.sin z.arg * hx -
      Real.cos z.arg * hy
  · rw [unitaryRotation_mul_apply_left hij, unitaryRotation_mul_apply_right hij, hi, hj]
    simp

/-- **The factorization of a unitary matrix** (`3:unitary-factorization`), p. 107: by an
annihilation argument, for `m ≥ 2` every unitary matrix is a product of matrices of the form
`U'_ij(θ, φ)`. -/
theorem exists_eq_prod_phasedRotation (hm : 2 ≤ m) {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : U ∈ unitaryGroup (Fin m) ℂ) :
    ∃ l : List (Matrix (Fin m) (Fin m) ℂ),
      (∀ E ∈ l, ∃ i j : Fin m, ∃ θ φ γ : ℝ, i ≠ j ∧ E = phasedRotation i j θ φ γ) ∧
        U = l.prod := by
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 hm
  obtain ⟨l, d, hl, hd, rfl⟩ := annihilates_unitaryRotation.exists_eq_prod_mul_diagonal
    (by rintro _ ⟨i, j, θ, φ, hij, rfl⟩; exact (phasedRotation_mem hij θ φ 0).1)
    (by
      rintro _ ⟨i, j, θ, φ, hij, rfl⟩
      exact ⟨i, j, -θ, φ, hij, conjTranspose_unitaryRotation hij θ φ⟩) hU
  refine ⟨l ++ List.ofFn fun i ↦ diagonal fun a ↦ if a = i then d i else 1, fun E hE ↦ ?_, ?_⟩
  · rcases List.mem_append.1 hE with hE | hE
    · obtain ⟨i, j, θ, φ, hij, rfl⟩ := hl E hE
      exact ⟨i, j, θ, φ, 0, hij, by simp [phasedRotation_eq]⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hE
      obtain ⟨j, hj⟩ := exists_ne i
      refine ⟨i, j, 0, 0, (d i).arg, hj.symm, ?_⟩
      have h := Complex.norm_mul_exp_arg_mul_I (d i)
      rw [hd i, Complex.ofReal_one, one_mul] at h
      rw [phasedRotation_eq, unitaryRotation_zero hj.symm, Matrix.mul_one, h]
  · rw [List.prod_append, ← diagonal_eq_prod_ofFn]

end Unitary

/-- **Permutation matrices** (`3:permutation-matrix`), p. 107: for `θ = π/2`, `E_ij(θ)` interchanges
the rows `i` and `j` of a matrix and changes the sign of one of them. So when the absolute values of
the elements of `H` are those of the permutation matrix of `σ`, those of `E_ij(π/2) H` and
`E'_ij(π/2) H` are those of the permutation matrix in which the rows `i` and `j` are interchanged.

Departure from the paper: the paper says that `θ = π/2` generates random permutation matrices. The
matrices generated are permutation matrices up to the signs of their elements. -/
theorem rotation_pi_div_two {i j : Fin m} (hij : i ≠ j) (H : Matrix (Fin m) (Fin m) ℝ) :
    (∀ b, (rotation i j (Real.pi / 2) * H) i b = H j b) ∧
      (∀ b, (rotation i j (Real.pi / 2) * H) j b = -H i b) ∧
      (∀ a, a ≠ i → a ≠ j → ∀ b, (rotation i j (Real.pi / 2) * H) a b = H a b) ∧
      ∀ σ : Equiv.Perm (Fin m), (∀ a b, |H a b| = σ.permMatrix ℝ a b) → ∀ a b,
        |(rotation i j (Real.pi / 2) * H) a b| = (σ * Equiv.swap i j).permMatrix ℝ a b ∧
          ∀ r ε, |ε| = 1 → |(signedRotation i j r ε (Real.pi / 2) * H) a b| =
            (σ * Equiv.swap i j).permMatrix ℝ a b := by
  have h1 (b : Fin m) : (rotation i j (Real.pi / 2) * H) i b = H j b := by
    simp [rotation_mul_apply_left hij]
  have h2 (b : Fin m) : (rotation i j (Real.pi / 2) * H) j b = -H i b := by
    simp [rotation_mul_apply_right hij]
  have h3 (a : Fin m) (hi : a ≠ i) (hj : a ≠ j) (b : Fin m) :
      (rotation i j (Real.pi / 2) * H) a b = H a b := rotation_mul_apply_of_ne hi hj _ H b
  refine ⟨h1, h2, h3, fun σ hσ a b ↦ ?_⟩
  have h4 : |(rotation i j (Real.pi / 2) * H) a b| =
      (σ * Equiv.swap i j).permMatrix ℝ a b := by
    have h5 : (σ * Equiv.swap i j).permMatrix ℝ a b =
        σ.permMatrix ℝ (Equiv.swap i j a) b := by
      simp [Equiv.Perm.permMatrix]
    rw [h5, ← hσ]
    rcases eq_or_ne a i with rfl | hi
    · rw [h1, Equiv.swap_apply_left]
    rcases eq_or_ne a j with rfl | hj
    · rw [h2, abs_neg, Equiv.swap_apply_right]
    · rw [h3 a hi hj, Equiv.swap_apply_of_ne_of_ne hi hj]
  refine ⟨h4, fun r ε hε ↦ ?_⟩
  have h6 : (signedRotation i j r ε (Real.pi / 2) * H) a b =
      (if a = r then ε else 1) * (rotation i j (Real.pi / 2) * H) a b := by
    simp [signedRotation, Matrix.mul_apply, Finset.mul_sum, mul_assoc]
  rw [h6, abs_mul, h4]
  split_ifs <;> simp [hε]

end Hastings1970
