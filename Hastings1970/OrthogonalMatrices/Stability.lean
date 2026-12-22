module

public import Hastings1970.OrthogonalMatrices.Rotations
public import Mathlib.Analysis.Matrix.Normed

/-! # Section 3: numerical stability

The computed values of `H(t)` and `E(t)` are `H_c(t) = H(t) + H_e(t)` and `E_c(t) = E(t) + E_e(t)`,
and `H_c(t+1) = E_c(t) H_c(t) + F(t)`. The error `H_e(t)` is measured by the Euclidean norm. The
statements are for orthogonal and unitary matrices together (`𝕜` is `ℝ` or `ℂ`). -/

@[expose] public section

namespace Hastings1970

open Matrix

variable {m : ℕ} {𝕜 : Type*} [RCLike 𝕜]

attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedRing in
/-- The Euclidean norm of Section 3 is the Frobenius norm. -/
theorem euclideanNorm_eq_norm (A : Matrix (Fin m) (Fin m) 𝕜) : euclideanNorm A = ‖A‖ := by
  rw [frobenius_norm_def, euclideanNorm, Real.sqrt_eq_rpow]
  norm_num

/-- `‖A‖² = tr (Aᴴ A)`. -/
private theorem ofReal_sum_norm_sq (A : Matrix (Fin m) (Fin m) 𝕜) :
    ((∑ i, ∑ j, ‖A i j‖ ^ 2 : ℝ) : 𝕜) = (Aᴴ * A).trace := by
  rw [Finset.sum_comm]
  push_cast
  simp [Matrix.trace, Matrix.mul_apply, RCLike.conj_mul]

private theorem euclideanNorm_congr {A B : Matrix (Fin m) (Fin m) 𝕜} (h : Aᴴ * A = Bᴴ * B) :
    euclideanNorm A = euclideanNorm B := by
  have : (∑ i, ∑ j, ‖A i j‖ ^ 2 : ℝ) = ∑ i, ∑ j, ‖B i j‖ ^ 2 := by
    exact_mod_cast (ofReal_sum_norm_sq (𝕜 := 𝕜) A).trans (h ▸ (ofReal_sum_norm_sq B).symm)
  rw [euclideanNorm, euclideanNorm, this]

private theorem euclideanNorm_conjTranspose (A : Matrix (Fin m) (Fin m) 𝕜) :
    euclideanNorm Aᴴ = euclideanNorm A := by
  rw [euclideanNorm, euclideanNorm, Finset.sum_comm]
  simp

attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedRing in
/-- **The Euclidean norm** (`3:norm`), p. 106: it is preserved under orthogonal transformations, and
`‖AB‖ ≤ ‖A‖ ‖B‖` and `‖A + B‖ ≤ ‖A‖ + ‖B‖`. -/
theorem euclideanNorm_facts (A B : Matrix (Fin m) (Fin m) 𝕜) :
    (∀ H ∈ unitaryGroup (Fin m) 𝕜, euclideanNorm (H * A) = euclideanNorm A ∧
      euclideanNorm (A * H) = euclideanNorm A) ∧
      euclideanNorm (A * B) ≤ euclideanNorm A * euclideanNorm B ∧
      euclideanNorm (A + B) ≤ euclideanNorm A + euclideanNorm B := by
  refine ⟨fun H hH ↦ ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [mem_unitaryGroup_iff'] at hH
    refine euclideanNorm_congr ?_
    rw [star_eq_conjTranspose] at hH
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Hᴴ, hH, Matrix.one_mul]
  · rw [mem_unitaryGroup_iff, star_eq_conjTranspose] at hH
    rw [← euclideanNorm_conjTranspose, ← euclideanNorm_conjTranspose A]
    refine euclideanNorm_congr ?_
    rw [conjTranspose_conjTranspose, conjTranspose_conjTranspose, conjTranspose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc H, hH, Matrix.one_mul]
  · rw [euclideanNorm_eq_norm, euclideanNorm_eq_norm, euclideanNorm_eq_norm]
    exact frobenius_norm_mul A B
  · rw [euclideanNorm_eq_norm, euclideanNorm_eq_norm, euclideanNorm_eq_norm]
    exact norm_add_le A B

/-- The computation of Section 3: the exact matrices `H(t+1) = E(t) H(t)`, with `H(0)` and every
`E(t)` orthogonal (or unitary), and the computed ones, `H_c(t) = H(t) + H_e(t)`, `E_c(t) = E(t) +
E_e(t)` and `H_c(t+1) = E_c(t) H_c(t) + F(t)`. -/
structure IsComputation (H He E Ee F : ℕ → Matrix (Fin m) (Fin m) 𝕜) : Prop where
  start : H 0 ∈ unitaryGroup (Fin m) 𝕜
  orthogonal : ∀ t, E t ∈ unitaryGroup (Fin m) 𝕜
  exact : ∀ t, H (t + 1) = E t * H t
  computed : ∀ t, H (t + 1) + He (t + 1) = (E t + Ee t) * (H t + He t) + F t

/-- The matrices `H(t)` are orthogonal. -/
theorem IsComputation.mem {H He E Ee F : ℕ → Matrix (Fin m) (Fin m) 𝕜}
    (h : IsComputation H He E Ee F) (t : ℕ) : H t ∈ unitaryGroup (Fin m) 𝕜 := by
  induction t with
  | zero => exact h.start
  | succ t ih => rw [h.exact]; exact mul_mem (h.orthogonal t) ih

/-- **The error of one step** (`3:step-error`), p. 106: `‖H_e(t+1)‖ ≤ (1 + k) ‖H_e(t)‖ + k`, where
`‖E_e(t)‖ + ‖F(t)‖ ≤ k` for all `t`.

Departure from the paper, a misprint: the paper has `E_c(t)` for `E_e(t)`. -/
theorem step_error {H He E Ee F : ℕ → Matrix (Fin m) (Fin m) 𝕜} (h : IsComputation H He E Ee F)
    {k : ℝ} (hk : ∀ t, euclideanNorm (Ee t) + euclideanNorm (F t) ≤ k) (t : ℕ) :
    euclideanNorm (He (t + 1)) ≤ (1 + k) * euclideanNorm (He t) + k := by
  have hstep : He (t + 1) = Ee t * H t + (E t * He t + Ee t * He t + F t) := by
    have h1 := h.computed t
    rw [h.exact t] at h1
    rw [add_mul, mul_add, mul_add] at h1
    have h2 : He (t + 1) = E t * H t + He (t + 1) - E t * H t := by abel
    rw [h2, h1]
    abel
  have hH := h.mem t
  obtain ⟨hinv, -, -⟩ := euclideanNorm_facts (He t) (He t)
  have h1 : euclideanNorm (Ee t * H t) = euclideanNorm (Ee t) :=
    ((euclideanNorm_facts (Ee t) (Ee t)).1 _ hH).2
  have h2 : euclideanNorm (E t * He t) = euclideanNorm (He t) := (hinv _ (h.orthogonal t)).1
  have h3 : euclideanNorm (Ee t * He t) ≤ euclideanNorm (Ee t) * euclideanNorm (He t) :=
    (euclideanNorm_facts _ _).2.1
  have hF : 0 ≤ euclideanNorm (F t) := Real.sqrt_nonneg _
  have hE : euclideanNorm (Ee t) ≤ k := by linarith [hk t]
  have h4 : euclideanNorm (Ee t) * euclideanNorm (He t) ≤ k * euclideanNorm (He t) :=
    mul_le_mul_of_nonneg_right hE (Real.sqrt_nonneg _)
  have a1 := (euclideanNorm_facts (Ee t * H t) (E t * He t + Ee t * He t + F t)).2.2
  have a2 := (euclideanNorm_facts (E t * He t + Ee t * He t) (F t)).2.2
  have a3 := (euclideanNorm_facts (E t * He t) (Ee t * He t)).2.2
  rw [hstep]
  linarith [hk t]

/-- **The difference equation** (`3:difference-equation`), p. 106: the solution of
`U_{t+1} = (1 + k) U_t + k` is `U_t = (1 + k)^t (1 + U_0) - 1`. -/
theorem difference_equation {k : ℝ} {U : ℕ → ℝ} (hU : ∀ t, U (t + 1) = (1 + k) * U t + k) (t : ℕ) :
    U t = (1 + k) ^ t * (1 + U 0) - 1 := by
  induction t with
  | zero => simp
  | succ t ih => rw [hU, ih, pow_succ]; ring

/-- **The error bound** (`3:error-bound`), p. 106: `‖H_e(t)‖ ≤ U_t`, where `U_t` is the solution of
the difference equation with `U_0 = ‖H_e(0)‖`, that is, `‖H_e(t)‖ ≤ (1 + k)^t (1 + ‖H_e(0)‖) - 1`.

Departure from the paper: the paper prints the bound `(1 + k)^t - 1 + ‖H_e(0)‖`, which does not
solve the difference equation and is not a bound (`printed_error_bound_false`), except when
`H_e(0) = 0` (`error_bound_exact_start`) or `k = 0`. It also prints `‖H_c(t)‖ ≤ U_t` for
`‖H_e(t)‖ ≤ U_t`. -/
theorem error_bound {H He E Ee F : ℕ → Matrix (Fin m) (Fin m) 𝕜} (h : IsComputation H He E Ee F)
    {k : ℝ} (hk : ∀ t, euclideanNorm (Ee t) + euclideanNorm (F t) ≤ k) (t : ℕ) :
    euclideanNorm (He t) ≤ (1 + k) ^ t * (1 + euclideanNorm (He 0)) - 1 := by
  have hk0 : 0 ≤ k := (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans (hk 0)
  -- the solution of the difference equation
  let U : ℕ → ℝ := fun t ↦ Nat.rec (euclideanNorm (He 0)) (fun _ u ↦ (1 + k) * u + k) t
  have hle : euclideanNorm (He t) ≤ U t := by
    induction t with
    | zero => exact le_rfl
    | succ t ih =>
      change _ ≤ (1 + k) * U t + k
      exact (step_error h hk t).trans (by gcongr)
  exact hle.trans_eq (difference_equation (U := U) (fun _ ↦ rfl) t)

/-- **Numerical stability for unitary matrices** (`3:unitary-error-bound`), p. 107: the bound of
`3:error-bound`, which corrects the printed one, holds for the computed values of the unitary
matrices `H(t+1) = U'_ij(θ, φ) H(t)`. The norm is `‖A‖ = (∑ᵢⱼ |a_ij|²)^{1/2}`. -/
theorem unitary_error_bound {H He E Ee F : ℕ → Matrix (Fin m) (Fin m) ℂ}
    (h0 : H 0 ∈ unitaryGroup (Fin m) ℂ)
    (hE : ∀ t, ∃ i j : Fin m, ∃ θ φ γ : ℝ, i ≠ j ∧ E t = phasedRotation i j θ φ γ)
    (hH : ∀ t, H (t + 1) = E t * H t)
    (hc : ∀ t, H (t + 1) + He (t + 1) = (E t + Ee t) * (H t + He t) + F t) {k : ℝ}
    (hk : ∀ t, euclideanNorm (Ee t) + euclideanNorm (F t) ≤ k) (t : ℕ) :
    euclideanNorm (He t) ≤ (1 + k) ^ t * (1 + euclideanNorm (He 0)) - 1 := by
  refine error_bound ⟨h0, fun t ↦ ?_, hH, hc⟩ hk t
  obtain ⟨i, j, θ, φ, γ, hij, h⟩ := hE t
  exact h ▸ (phasedRotation_mem hij θ φ γ).2

/-- **The error bound for an exact start** (`3:error-bound-exact`): when `H_e(0) = 0`, the bound
printed on p. 106 holds: `‖H_e(t)‖ ≤ (1 + k)^t - 1`. -/
theorem error_bound_exact_start {H He E Ee F : ℕ → Matrix (Fin m) (Fin m) 𝕜}
    (h : IsComputation H He E Ee F) (h0 : He 0 = 0) {k : ℝ}
    (hk : ∀ t, euclideanNorm (Ee t) + euclideanNorm (F t) ≤ k) (t : ℕ) :
    euclideanNorm (He t) ≤ (1 + k) ^ t - 1 := by
  have := error_bound h hk t
  have h0' : euclideanNorm (He 0) = 0 := by simp [h0, euclideanNorm]
  rwa [h0', add_zero, mul_one] at this

/-- **The error bound printed on p. 106 is false** (`3:error-bound-false`): for `m = 2` there is a
computation with elementary orthogonal matrices `E(t)` and `F(t) = 0`, and a `k` with `‖E_e(t)‖ +
‖F(t)‖ ≤ k`, for which `‖H_e(1)‖ > (1 + k) - 1 + ‖H_e(0)‖`. -/
theorem printed_error_bound_false :
    ∃ (H He E Ee F : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (k : ℝ), IsComputation H He E Ee F ∧
      (∀ t, ∃ θ, E t = rotation 0 1 θ) ∧
      (∀ t, euclideanNorm (Ee t) + euclideanNorm (F t) ≤ k) ∧
      (1 + k) ^ 1 - 1 + euclideanNorm (He 0) < euclideanNorm (He 1) := by
  have hnorm (c : ℝ) (hc : 0 ≤ c) :
      euclideanNorm (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = √2 * c := by
    simp only [euclideanNorm, Fin.sum_univ_two]
    norm_num
    rw [← two_mul, Real.sqrt_mul (by norm_num), Real.sqrt_sq hc]
  have hrot : rotation (m := 2) 0 1 0 = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [rotation]
  refine ⟨fun _ ↦ 1, fun t ↦ ((2 : ℝ) ^ (t + 1) - 1) • 1, fun _ ↦ 1, fun _ ↦ (1 : ℝ) • 1,
    fun _ ↦ 0, √2, ⟨one_mem _, fun _ ↦ one_mem _, fun _ ↦ by simp, fun t ↦ ?_⟩,
    fun _ ↦ ⟨0, hrot.symm⟩, fun _ ↦ ?_, ?_⟩
  · ext a b
    simp only [one_smul, add_zero, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;> simp <;> ring
  · rw [hnorm 1 zero_le_one]
    simp [euclideanNorm]
  · rw [hnorm _ (by norm_num), hnorm _ (by norm_num)]
    have : 0 < √(2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
    norm_num
    linarith

end Hastings1970
