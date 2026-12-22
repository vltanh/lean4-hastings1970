module

public import Hastings1970.OrthogonalMatrices.Averages
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # Section 3: Example 4

The average of `h₁₁² + ⋯ + h_mm²` over the orthogonal group, and the choice of the initial matrix
`H(0)`. The rows and columns are numbered from `0`, so the paper's `j - 1` is `j`. -/

@[expose] public section

namespace Hastings1970

open Matrix MeasureTheory
open scoped ProbabilityTheory

variable {m : ℕ}

/-- **Example 4** (`3:trace`), p. 107: for `f(H) = h₁₁² + ⋯ + h_mm²`, `J = 1`. For the initial
matrix `H(0) = I` the value of `f` is `m`. -/
theorem example4 (hm : 1 ≤ m) {μ : Measure (unitaryGroup (Fin m) ℝ)} [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] :
    ∫ H, ∑ i, H.1 i i ^ 2 ∂μ = 1 ∧ ∑ i, (1 : Matrix (Fin m) (Fin m) ℝ) i i ^ 2 = m := by
  refine ⟨?_, by simp⟩
  have hint (i c : Fin m) : Integrable (fun H : unitaryGroup (Fin m) ℝ ↦ H.1 i c ^ 2) μ := by
    have hcont : Continuous fun H : unitaryGroup (Fin m) ℝ ↦ H.1 i c ^ 2 :=
      (continuous_subtypeVal.matrix_elem i c).pow 2
    refine Integrable.of_bound hcont.aestronglyMeasurable 1 (ae_of_all _ fun H ↦ ?_)
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (entry_norm_bound_of_unitary H.2 i c)
  have heq (i c : Fin m) : ∫ H, H.1 i c ^ 2 ∂μ = ∫ H, H.1 c c ^ 2 ∂μ := by
    rcases eq_or_ne i c with rfl | hic
    · rfl
    rw [← integral_mul_left_eq_self (fun H : unitaryGroup (Fin m) ℝ ↦ H.1 i c ^ 2)
      ⟨_, (rotation_mem hic (Real.pi / 2)).1⟩]
    refine integral_congr_ae (ae_of_all _ fun H ↦ ?_)
    exact congrArg (· ^ 2) ((rotation_pi_div_two hic H.1).1 c)
  have hcol (c : Fin m) : ∫ H, H.1 c c ^ 2 ∂μ = 1 / m := by
    have h : ∑ i, ∫ H, H.1 i c ^ 2 ∂μ = 1 := by
      rw [← integral_finsetSum _ fun i _ ↦ hint i c]
      have h1 (H : unitaryGroup (Fin m) ℝ) : ∑ i, H.1 i c ^ 2 = 1 := by
        have h2 := congrFun (congrFun (mem_unitaryGroup_iff'.1 H.2) c) c
        rw [Matrix.mul_apply, Matrix.one_apply_eq] at h2
        simpa [pow_two] using h2
      simp [h1]
    simp only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    exact eq_one_div_of_mul_eq_one_right h
  rw [integral_finsetSum _ fun i _ ↦ hint i i]
  simp only [hcol, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_one_div_cancel (by positivity)

private theorem integral_affine {X : Type*} [MeasurableSpace X] {ρ : Measure X}
    [IsProbabilityMeasure ρ] {g : X → ℝ} (hg : Integrable g ρ) (c : ℝ) :
    ∫ x, (1 + c * (g x - 1)) ∂ρ = 1 + c * (∫ x, g x ∂ρ - 1) := by
  have h (x : X) : 1 + c * (g x - 1) = (1 - c) + c * g x := by ring
  simp only [h]
  rw [integral_add (integrable_const _) (hg.const_mul c), integral_const_mul, integral_const,
    probReal_univ, one_smul]
  ring

/-- **The influence of `H(0)` in Example 4** (`3:trace-mean`), p. 107: for `f(H) = h₁₁² + ⋯ + h_mm²`
and the matrices `E'_ij(θ)`, `E f{H(t)} = 1 + (1 - 1/(m-1))^t (f{H(0)} - 1)`. The mean tends to
`J = 1`, slowly when `m` is large, and `f{H(0)} - 1` is `m - 1` for `H(0) = I`.

The paper gives no formula. It says that its estimate is poor "because of the very poor choice for
`H(0)`": with `m = 50`, `N = 1000` and `H(0) = I` the mean of the estimate is about `3.35`. -/
theorem example4_mean (hm : 2 ≤ m) (H₀ : unitaryGroup (Fin m) ℝ) (t : ℕ) :
    ∫ H, ∑ a, H.1 a a ^ 2 ∂(ProbabilityTheory.leftWalk (signedRotationLaw m) ^ t) H₀ =
      1 + (1 - 1 / (m - 1)) ^ t * (∑ a, H₀.1 a a ^ 2 - 1) := by
  have := (isProbabilityMeasure_laws hm).2.1
  have hcont : Continuous fun H : unitaryGroup (Fin m) ℝ ↦ ∑ a, H.1 a a ^ 2 :=
    continuous_finsetSum _ fun a _ ↦ (continuous_subtypeVal.matrix_elem a a).pow 2
  have hbound (H : unitaryGroup (Fin m) ℝ) : ‖∑ a, H.1 a a ^ 2‖ ≤ m := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun a _ ↦ ?_).trans (by simp))
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (entry_norm_bound_of_unitary H.2 a a)
  have hint (ρ : Measure (unitaryGroup (Fin m) ℝ)) [IsFiniteMeasure ρ] :
      Integrable (fun H : unitaryGroup (Fin m) ℝ ↦ ∑ a, H.1 a a ^ 2) ρ :=
    Integrable.of_bound hcont.aestronglyMeasurable m (ae_of_all _ hbound)
  have hmarkov (t : ℕ) : ProbabilityTheory.IsMarkovKernel
      (ProbabilityTheory.leftWalk (signedRotationLaw m) ^ t) := by
    induction t with
    | zero => exact inferInstanceAs (ProbabilityTheory.IsMarkovKernel ProbabilityTheory.Kernel.id)
    | succ t ih =>
      rw [pow_succ']
      exact inferInstanceAs (ProbabilityTheory.IsMarkovKernel (_ ∘ₖ _))
  induction t with
  | zero =>
    rw [pow_zero, show (1 : ProbabilityTheory.Kernel (unitaryGroup (Fin m) ℝ) _) =
      ProbabilityTheory.Kernel.id from rfl, ProbabilityTheory.Kernel.id_apply,
      integral_dirac' _ _ hcont.stronglyMeasurable]
    ring
  | succ t ih =>
    have := hmarkov t
    rw [pow_succ', show ∀ κ η : ProbabilityTheory.Kernel (unitaryGroup (Fin m) ℝ)
      (unitaryGroup (Fin m) ℝ), κ * η = κ ∘ₖ η from fun _ _ ↦ rfl,
      ProbabilityTheory.Kernel.integral_comp (hint _)]
    simp only [ProbabilityTheory.integral_leftWalk hcont.stronglyMeasurable,
      integral_trace_signedRotationLaw hm]
    rw [integral_affine (hint _), ih]
    ring

/-- **Orthogonality of the roots of unity**: for an integer `n` that `m` does not divide, the sum of
`exp(2πi n j / m)` over `j < m` is zero. -/
private theorem sum_exp_eq (hm : m ≠ 0) (n : ℤ) :
    ∑ j : Fin m, Complex.exp (((j * n * (2 * Real.pi / m) : ℝ) : ℂ) * Complex.I) =
      if (m : ℤ) ∣ n then (m : ℂ) else 0 := by
  have hζ := Complex.isPrimitiveRoot_exp m hm
  set ζ := Complex.exp (2 * Real.pi * Complex.I / m)
  have h (j : Fin m) : Complex.exp (((j * n * (2 * Real.pi / m) : ℝ) : ℂ) * Complex.I) =
      (ζ ^ n) ^ (j : ℕ) := by
    rw [← Complex.exp_intCast_mul, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  simp only [h, Fin.sum_univ_eq_sum_range fun j ↦ (ζ ^ n) ^ j]
  split_ifs with hn
  · simp [(hζ.zpow_eq_one_iff_dvd n).2 hn]
  · have h1 : ζ ^ n ≠ 1 := fun h ↦ hn ((hζ.zpow_eq_one_iff_dvd n).1 h)
    have h2 : (ζ ^ n) ^ m = 1 := by
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, hζ.pow_eq_one,
        _root_.one_zpow]
    rw [geom_sum_eq h1, h2, sub_self, zero_div]

/-- The real part of the orthogonality of the roots of unity. -/
private theorem sum_cos_eq (hm : m ≠ 0) (n : ℤ) :
    ∑ j : Fin m, Real.cos (j * n * (2 * Real.pi / m)) = if (m : ℤ) ∣ n then (m : ℝ) else 0 := by
  have h := congrArg Complex.re (sum_exp_eq hm n)
  simp only [Complex.re_sum, Complex.exp_ofReal_mul_I_re] at h
  rw [h]
  split_ifs <;> simp

/-- The imaginary part of the orthogonality of the roots of unity. -/
private theorem sum_sin_eq (hm : m ≠ 0) (n : ℤ) :
    ∑ j : Fin m, Real.sin (j * n * (2 * Real.pi / m)) = 0 := by
  have h := congrArg Complex.im (sum_exp_eq hm n)
  simp only [Complex.im_sum, Complex.exp_ofReal_mul_I_im] at h
  rw [h]
  split_ifs <;> simp

/-- The rows of the matrix are multiples of `cos(2πpj/m)` or `sin(2πpj/m)`, `j = 0, …, m - 1`, with
different pairs of a function and a frequency `p ≤ m/2`. If the squares of the factors are `1/m` for
the frequencies `0` and `m/2`, which belong to cosines, and `2/m` for the others, the matrix is
orthogonal. -/
private theorem mem_unitaryGroup_of_trigonometric (hm : m ≠ 0) {H : Matrix (Fin m) (Fin m) ℝ}
    {r : Fin m → ℝ} {p : Fin m → ℕ} {sine : Fin m → Prop} [DecidablePred sine]
    (hH : ∀ a j, H a j = r a * if sine a then Real.sin (j * p a * (2 * Real.pi / m))
      else Real.cos (j * p a * (2 * Real.pi / m)))
    (hp : ∀ a, 2 * p a ≤ m) (hinj : ∀ a b, (sine a ↔ sine b) → p a = p b → a = b)
    (h0 : ∀ a, p a = 0 ∨ 2 * p a = m → ¬ sine a ∧ r a * r a * m = 1)
    (h1 : ∀ a, p a ≠ 0 → 2 * p a ≠ m → r a * r a * (m / 2) = 1) :
    H ∈ unitaryGroup (Fin m) ℝ := by
  rw [mem_orthogonal_iff]
  ext a b
  have hadd := sum_cos_eq hm (p a + p b)
  have hsub := sum_cos_eq hm (p a - p b)
  have hadd' := sum_sin_eq hm (p a + p b)
  have hsub' := sum_sin_eq hm (p a - p b)
  have e1 (j : Fin m) : (j * ((p a + p b : ℤ) : ℝ) * (2 * Real.pi / m) : ℝ) =
      j * p a * (2 * Real.pi / m) + j * p b * (2 * Real.pi / m) := by push_cast; ring
  have e2 (j : Fin m) : (j * ((p a - p b : ℤ) : ℝ) * (2 * Real.pi / m) : ℝ) =
      j * p a * (2 * Real.pi / m) - j * p b * (2 * Real.pi / m) := by push_cast; ring
  simp only [e1, e2, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib] at hadd hsub hadd' hsub'
  have hpa := hp a
  have hpb := hp b
  have hda : (m : ℤ) ∣ p a + p b ↔ a = b ∧ (p a = 0 ∨ 2 * p a = m) := by
    constructor
    · intro h
      have h' : m ∣ p a + p b := by exact_mod_cast h
      have h2 : p a = p b ∧ (p a = 0 ∨ 2 * p a = m) := by
        rcases Nat.eq_zero_or_pos (p a + p b) with h0 | h0
        · lia
        · have := Nat.le_of_dvd h0 h'
          lia
      refine ⟨hinj a b ?_ h2.1, h2.2⟩
      exact iff_of_false (h0 a h2.2).1 (h0 b (h2.1 ▸ h2.2)).1
    · rintro ⟨rfl, h | h⟩
      · simp [h]
      · exact ⟨1, by lia⟩
  have hds : (m : ℤ) ∣ p a - p b ↔ p a = p b := by
    constructor
    · intro h
      have := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; lia)
      lia
    · intro h
      simp [h]
  simp only [hda] at hadd
  simp only [hds] at hsub
  simp only [Matrix.mul_apply, transpose_apply, hH, Matrix.one_apply, mul_mul_mul_comm (r a),
    ← Finset.mul_sum]
  by_cases hab : a = b
  · subst hab
    by_cases h : p a = 0 ∨ 2 * p a = m
    · obtain ⟨hs, hr⟩ := h0 a h
      simp only [h, hs, ite_true, ite_false, and_self] at hadd hsub ⊢
      linear_combination hr + r a * r a * (hadd + hsub) / 2
    · have hr := h1 a (fun h' ↦ h (.inl h')) (fun h' ↦ h (.inr h'))
      simp only [h, ite_true, ite_false, true_and] at hadd hsub ⊢
      split_ifs
      · linear_combination hr + r a * r a * (hsub - hadd) / 2
      · linear_combination hr + r a * r a * (hadd + hsub) / 2
  · simp only [hab, ite_false, false_and] at hadd ⊢
    by_cases hsa : sine a <;> by_cases hsb : sine b
    · have h : p a ≠ p b := fun h ↦ hab (hinj a b (iff_of_true hsa hsb) h)
      simp only [h, hsa, hsb, ite_true, ite_false] at hsub ⊢
      linear_combination r a * r b * (hsub - hadd) / 2
    · simp only [hsa, hsb, ite_true, ite_false]
      linear_combination r a * r b * (hsub' + hadd') / 2
    · simp only [hsa, hsb, ite_true, ite_false]
      linear_combination r a * r b * (hadd' - hsub') / 2
    · have h : p a ≠ p b := fun h ↦ hab (hinj a b (iff_of_false hsa hsb) h)
      simp only [h, hsa, hsb, ite_false] at hsub ⊢
      linear_combination r a * r b * (hsub + hadd) / 2

private theorem inv_sqrt_mul_self (hm : m ≠ 0) : 1 / √m * (1 / √m) * m = 1 := by
  have : (0 : ℝ) < m := by positivity
  rw [div_mul_div_comm, Real.mul_self_sqrt this.le]
  field_simp

private theorem sqrt_two_div_mul_self (hm : m ≠ 0) : √(2 / m) * √(2 / m) * (m / 2 : ℝ) = 1 := by
  have : (0 : ℝ) < m := by positivity
  rw [Real.mul_self_sqrt (by positivity)]
  field_simp

/-- The initial matrix `H(0)` for `m` even: its rows are `1/√m`, `(1/√m) cos{(j-1)π}`,
`√(2/m) cos{(j-1)(r-2)2π/m}` for `r = 3, …, m/2 + 1` and `√(2/m) sin{(j-1)(s-m/2-1)2π/m}` for
`s = m/2 + 2, …, m`. The factor `√(2/m)` of the sines is printed `√(2/π)` (`initialEven_mem`). -/
noncomputable def initialEven (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun a j ↦
    if (a : ℕ) = 0 then 1 / √m
    else if (a : ℕ) = 1 then 1 / √m * Real.cos (j * Real.pi)
    else if (a : ℕ) ≤ m / 2 then √(2 / m) * Real.cos (j * ((a : ℕ) - 1 : ℕ) * (2 * Real.pi / m))
    else √(2 / m) * Real.sin (j * ((a : ℕ) - m / 2 : ℕ) * (2 * Real.pi / m))

/-- An initial matrix for `m` odd: its rows are `1/√m`, `√(2/m) cos{(j-1)(r-1)2π/m}` for
`r = 2, …, (m+1)/2` and `√(2/m) sin{(j-1)(s-(m+1)/2)2π/m}` for `s = (m+3)/2, …, m`. -/
noncomputable def initialOdd (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun a j ↦
    if (a : ℕ) = 0 then 1 / √m
    else if (a : ℕ) ≤ m / 2 then √(2 / m) * Real.cos (j * (a : ℕ) * (2 * Real.pi / m))
    else √(2 / m) * Real.sin (j * ((a : ℕ) - m / 2 : ℕ) * (2 * Real.pi / m))

/-- **The initial matrix** (`3:fourier`), p. 107: for `m` even the matrix `H(0)` is orthogonal.

Departure from the paper, a misprint: the paper prints `√(2/π)` for the factor `√(2/m)` of the last
rows, the sines. With `√(2/π)` these rows, which exist for `m ≥ 4`, have the squared length `m/π`
instead of `1`. -/
theorem initialEven_mem (hm : Even m) : initialEven m ∈ unitaryGroup (Fin m) ℝ := by
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · rw [mem_orthogonal_iff]
    exact Subsingleton.elim _ _
  have hm0 := hpos.ne'
  obtain ⟨k, hk⟩ := hm
  have hk2 : m / 2 = k := by lia
  refine mem_unitaryGroup_of_trigonometric hm0
    (r := fun a ↦ if (a : ℕ) ≤ 1 then 1 / √m else √(2 / m))
    (p := fun a ↦ if (a : ℕ) = 0 then 0 else if (a : ℕ) = 1 then k
      else if (a : ℕ) ≤ k then a - 1 else a - k)
    (sine := fun a ↦ 1 < (a : ℕ) ∧ k < a) (fun a j ↦ ?_) (fun a ↦ ?_) (fun a b hs hp ↦ ?_)
    (fun a ha ↦ ?_) fun a ha ha' ↦ ?_
  · simp only [initialEven, of_apply, hk2]
    by_cases h0 : (a : ℕ) = 0
    · simp [h0]
    by_cases h1 : (a : ℕ) = 1
    · have h : (j * k * (2 * Real.pi / m) : ℝ) = j * Real.pi := by
        have : (m : ℝ) = 2 * k := by rw [hk]; push_cast; ring
        have : (k : ℝ) ≠ 0 := by norm_cast; lia
        rw [‹(m : ℝ) = _›]
        field_simp
      simp [h1, h]
    have h2 : ¬ (a : ℕ) ≤ 1 := by lia
    have h3 : 1 < (a : ℕ) := by lia
    by_cases h4 : (a : ℕ) ≤ k
    · simp [h0, h1, h2, h4, h4.not_gt]
    · simp [h0, h1, h2, h3, h4, not_le.1 h4]
  · have := a.isLt
    grind
  · have := a.isLt
    have := b.isLt
    apply Fin.ext
    grind
  · have := a.isLt
    have h : (a : ℕ) ≤ 1 := by grind
    exact ⟨by grind, by rw [ite_eq_left h]; exact inv_sqrt_mul_self hm0⟩
  · have h : ¬ (a : ℕ) ≤ 1 := by grind
    rw [ite_eq_right h]
    exact sqrt_two_div_mul_self hm0

/-- **The initial matrix for `m` odd** (`3:fourier-odd`), p. 107: a similar choice may be made. -/
theorem initialOdd_mem (hm : Odd m) : initialOdd m ∈ unitaryGroup (Fin m) ℝ := by
  obtain ⟨k, hk⟩ := hm
  have hm0 : m ≠ 0 := by lia
  have hk2 : m / 2 = k := by lia
  refine mem_unitaryGroup_of_trigonometric hm0
    (r := fun a ↦ if (a : ℕ) = 0 then 1 / √m else √(2 / m))
    (p := fun a ↦ if (a : ℕ) ≤ k then a else a - k)
    (sine := fun a ↦ k < (a : ℕ)) (fun a j ↦ ?_) (fun a ↦ ?_) (fun a b hs hp ↦ ?_)
    (fun a ha ↦ ?_) fun a ha ha' ↦ ?_
  · simp only [initialOdd, of_apply, hk2]
    by_cases h0 : (a : ℕ) = 0
    · simp [h0]
    by_cases h4 : (a : ℕ) ≤ k
    · simp [h0, h4, h4.not_gt]
    · simp [h0, h4, not_le.1 h4]
  · have := a.isLt
    grind
  · have := a.isLt
    have := b.isLt
    apply Fin.ext
    grind
  · have := a.isLt
    have h : (a : ℕ) = 0 := by grind
    exact ⟨by grind, by rw [ite_eq_left h]; exact inv_sqrt_mul_self hm0⟩
  · have h : (a : ℕ) ≠ 0 := by grind
    rw [ite_eq_right h]
    exact sqrt_two_div_mul_self hm0

end Hastings1970
