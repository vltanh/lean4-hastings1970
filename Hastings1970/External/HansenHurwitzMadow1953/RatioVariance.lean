module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Moments.Variance

/-! # Hansen, Hurwitz and Madow 1953: the variance of a ratio estimate

M. H. Hansen, W. N. Hurwitz and W. G. Madow, *Sample Survey Methods and Theory*, vol. 1, Wiley,
1953, p. 164, as Hastings (1970), Section 2.5, uses it: for the ratio `Ȳ / Z̄` of two means, with `I
= E(Ȳ) / E(Z̄)`, `var(Ȳ / Z̄) ≃ {var(Ȳ) - 2 I cov(Ȳ, Z̄) + I² var(Z̄)} / {E(Z̄)}²`. -/

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory

namespace External.HansenHurwitzMadow1953

variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]

/-- The variance changes little when a small variable `R` is added: for every `l > 0`,
`|var(U + R) - var(U)| ≤ l var(U) + (1 + 1 / l) E(R²)`. -/
private theorem abs_variance_add_sub_le {U R : Ω → ℝ} (hU : MemLp U 2 Pr) (hR : MemLp R 2 Pr)
    {l : ℝ} (hl : 0 < l) :
    |Var[U + R; Pr] - Var[U; Pr]| ≤ l * Var[U; Pr] + (1 + 1 / l) * ∫ ω, R ω ^ 2 ∂Pr := by
  have h1 := variance_add hU hR
  have h2 := variance_nonneg (l • U + R) Pr
  have h3 := variance_nonneg (l • U - R) Pr
  rw [variance_add (hU.const_smul l) hR, variance_smul, covariance_smul_left] at h2
  rw [variance_sub (hU.const_smul l) hR, variance_smul, covariance_smul_left] at h3
  have hVR : Var[R; Pr] ≤ ∫ ω, R ω ^ 2 ∂Pr := variance_le_expectation_sq hR.aestronglyMeasurable
  have h4 : |2 * cov[U, R; Pr]| ≤ l * Var[U; Pr] + Var[R; Pr] / l := by
    rw [abs_le]
    constructor <;> rw [← sub_nonneg] <;>
      refine nonneg_of_mul_nonneg_right (a := l) ?_ hl <;> field_simp <;> nlinarith
  have h5 : Var[R; Pr] / l ≤ (∫ ω, R ω ^ 2 ∂Pr) / l := by gcongr
  have h6 := variance_nonneg R Pr
  rw [abs_le] at h4 ⊢
  have h7 : (1 + 1 / l) * ∫ ω, R ω ^ 2 ∂Pr = ∫ ω, R ω ^ 2 ∂Pr + (∫ ω, R ω ^ 2 ∂Pr) / l := by ring
  constructor <;> linarith [h4.1, h4.2]

/-- `E(W²) ≤ (n E(W⁴) + 1 / n) / 2` for every `n > 0`. -/
private theorem integral_sq_le {W : Ω → ℝ} (hW : MemLp W 4 Pr) {n : ℝ} (hn : 0 < n) :
    ∫ ω, W ω ^ 2 ∂Pr ≤ (n * ∫ ω, W ω ^ 4 ∂Pr + 1 / n) / 2 := by
  have h4 : Integrable (fun ω ↦ W ω ^ 4) Pr := by
    simpa using hW.integrable_norm_pow (by norm_num) |>.congr (ae_of_all _ fun ω ↦ by
      simp only [Real.norm_eq_abs]; exact Even.pow_abs (by decide) _)
  have h2 : Integrable (fun ω ↦ W ω ^ 2) Pr :=
    (hW.mono_exponent (by norm_num : (2 : ENNReal) ≤ 4)).integrable_sq
  calc ∫ ω, W ω ^ 2 ∂Pr ≤ ∫ ω, (n * W ω ^ 4 + 1 / n) / 2 ∂Pr := by
        refine integral_mono h2 (((h4.const_mul n).add (integrable_const _)).div_const 2) fun ω ↦ ?_
        have : 0 ≤ n * (W ω ^ 2 - 1 / n) ^ 2 := by positivity
        have h' : n * (W ω ^ 2 - 1 / n) ^ 2 = n * W ω ^ 4 + 1 / n - 2 * W ω ^ 2 := by
          field_simp; ring
        simp only
        linarith
    _ = _ := by
        rw [integral_div, integral_add (h4.const_mul n) (integrable_const _), integral_const_mul]
        simp

/-- **The variance of a ratio** (`2.5:ratio-formula`), Hastings p. 103: let the means `Y N` and `Z
N` tend to `a` and `b > 0` with fourth moments `E(Y N - a)⁴` and `E(Z N - b)⁴` of order `1 / N²`, as
for the means of `N` independent observations or of `N` steps of a Markov chain, and let `Z N` be at
least `c > 0`. Then the two sides of `var(Y / Z) ≃ {var(Y) - 2 I cov(Y, Z) + I² var(Z)} / {E(Z)}²`,
`I = a / b`, which are of order `1 / N`, differ by less: `N` times their difference tends to zero.
-/
theorem tendsto_variance_ratio {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsProbabilityMeasure Pr] {Y Z : ℕ → Ω → ℝ} (hY : ∀ N, Measurable (Y N))
    (hZ : ∀ N, Measurable (Z N)) {a b c C : ℝ} (hc : 0 < c) (hcZ : ∀ N, 0 < N → ∀ ω, c ≤ Z N ω)
    (hYi : ∀ N, MemLp (Y N) 4 Pr) (hZi : ∀ N, MemLp (Z N) 4 Pr)
    (hY4 : ∀ N, 0 < N → ∫ ω, (Y N ω - a) ^ 4 ∂Pr ≤ C / N ^ 2)
    (hZ4 : ∀ N, 0 < N → ∫ ω, (Z N ω - b) ^ 4 ∂Pr ≤ C / N ^ 2) :
    Tendsto (fun N : ℕ ↦ N * Var[Y N / Z N; Pr] -
      N * ((Var[Y N; Pr] - 2 * (a / b) * cov[Y N, Z N; Pr] + (a / b) ^ 2 * Var[Z N; Pr]) /
        (∫ ω, Z N ω ∂Pr) ^ 2)) atTop (𝓝 0) := by
  have hroot : Tendsto (fun N : ℕ ↦ 1 / √(N : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  have hinv : Tendsto (fun N : ℕ ↦ 1 / (N : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h42 : (2 : ENNReal) ≤ 4 := by norm_num
  have hY2 N := (hYi N).mono_exponent h42
  have hZ2 N := (hZi N).mono_exponent h42
  have hint4 {W : Ω → ℝ} (hW : MemLp W 4 Pr) : Integrable (fun ω ↦ W ω ^ 4) Pr := by
    simpa using hW.integrable_norm_pow (by norm_num) |>.congr (ae_of_all _ fun ω ↦ by
      simp only [Real.norm_eq_abs]; exact Even.pow_abs (by decide) _)
  -- the mean of `Z` tends to `b`, which is at least `c`
  have hZb N : MemLp (fun ω ↦ Z N ω - b) 4 Pr := (hZi N).sub (memLp_const b)
  have hEZ : Tendsto (fun N ↦ ∫ ω, Z N ω ∂Pr) atTop (𝓝 b) := by
    have hsq : Tendsto (fun N ↦ (∫ ω, Z N ω ∂Pr - b) ^ 2) atTop (𝓝 0) := by
      have hlim := hinv.const_mul ((C + 1) / 2)
      rw [mul_zero] at hlim
      refine squeeze_zero' (Eventually.of_forall fun N ↦ sq_nonneg _) ?_ hlim
      filter_upwards [eventually_gt_atTop 0] with N hN
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      have h1 := variance_nonneg (fun ω ↦ Z N ω - b) Pr
      rw [variance_eq_sub ((hZb N).mono_exponent h42)] at h1
      have h2 : ∫ ω, Z N ω - b ∂Pr = ∫ ω, Z N ω ∂Pr - b := by
        rw [integral_sub ((hZ2 N).integrable one_le_two) (integrable_const b)]; simp
      have h3 := integral_sq_le (hZb N) hN'
      have h4 : (N : ℝ) * ∫ ω, (Z N ω - b) ^ 4 ∂Pr ≤ C / N := by
        calc (N : ℝ) * ∫ ω, (Z N ω - b) ^ 4 ∂Pr ≤ N * (C / N ^ 2) := by gcongr; exact hZ4 N hN
          _ = C / N := by field_simp
      rw [h2] at h1
      simp only [Pi.pow_apply] at h1
      calc (∫ ω, Z N ω ∂Pr - b) ^ 2 ≤ (C / N + 1 / N) / 2 := by linarith
        _ = (C + 1) / 2 * (1 / N) := by ring
    have h0 : Tendsto (fun N ↦ ∫ ω, Z N ω ∂Pr - b) atTop (𝓝 0) := by
      have := hsq.sqrt
      simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at this
      exact (tendsto_zero_iff_abs_tendsto_zero _).2 this
    simpa using h0.add_const b
  have hcb : c ≤ b := by
    refine ge_of_tendsto hEZ ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    calc c = ∫ _, c ∂Pr := by simp
      _ ≤ _ := integral_mono (integrable_const c) ((hZ2 N).integrable one_le_two) (hcZ N hN)
  have hb : 0 < b := hc.trans_le hcb
  set r := a / b with hr
  have hrb : r * b = a := by rw [hr]; field_simp
  -- `D = Y - r Z = (Y - a) - r (Z - b)`, with moments of the same order
  let D : ℕ → Ω → ℝ := fun N ω ↦ Y N ω - r * Z N ω
  have hD4 N : MemLp (D N) 4 Pr := (hYi N).sub ((hZi N).const_mul r)
  have hD2 N := (hD4 N).mono_exponent h42
  have hVarD N : Var[D N; Pr] =
      Var[Y N; Pr] - 2 * r * cov[Y N, Z N; Pr] + r ^ 2 * Var[Z N; Pr] := by
    have := variance_fun_sub (hY2 N) ((hZ2 N).const_mul r)
    rw [variance_const_mul, covariance_const_mul_right] at this
    rw [this]; ring
  let K : ℝ := 8 * (C + r ^ 4 * C)
  have hDK N (hN : 0 < N) : ∫ ω, D N ω ^ 4 ∂Pr ≤ K / N ^ 2 := by
    have hYa : MemLp (fun ω ↦ Y N ω - a) 4 Pr := (hYi N).sub (memLp_const a)
    calc ∫ ω, D N ω ^ 4 ∂Pr
        ≤ ∫ ω, 8 * ((Y N ω - a) ^ 4 + r ^ 4 * (Z N ω - b) ^ 4) ∂Pr := by
          refine integral_mono (hint4 (hD4 N))
            (((hint4 hYa).add ((hint4 (hZb N)).const_mul _)).const_mul 8) fun ω ↦ ?_
          have h1 : D N ω = (Y N ω - a) + -(r * (Z N ω - b)) := by simp only [D]; linarith
          have h2 (x y : ℝ) : (x + -y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := by
            nlinarith [sq_nonneg (x + y), sq_nonneg (x ^ 2 - y ^ 2), sq_nonneg (x - y),
              mul_nonneg (sq_nonneg (x + y)) (sq_nonneg (x + y)),
              mul_nonneg (sq_nonneg (x + y)) (sq_nonneg (x - y))]
          simp only
          rw [h1, ← mul_pow r]
          exact h2 _ _
      _ = 8 * (∫ ω, (Y N ω - a) ^ 4 ∂Pr + r ^ 4 * ∫ ω, (Z N ω - b) ^ 4 ∂Pr) := by
          rw [integral_const_mul, integral_add (hint4 hYa) ((hint4 (hZb N)).const_mul _),
            integral_const_mul]
      _ ≤ 8 * (C / N ^ 2 + r ^ 4 * (C / N ^ 2)) := by
          have := hY4 N hN
          have := hZ4 N hN
          gcongr
      _ = K / N ^ 2 := by simp only [K]; ring
  have hVD N (hN : 0 < N) : N * Var[D N; Pr] ≤ (K + 1) / 2 := by
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have h1 : Var[D N; Pr] ≤ ∫ ω, D N ω ^ 2 ∂Pr :=
      variance_le_expectation_sq (hD2 N).aestronglyMeasurable
    calc N * Var[D N; Pr] ≤ N * ((N * (K / N ^ 2) + 1 / N) / 2) := by
          have h2 := integral_sq_le (hD4 N) hN'
          have h3 : (N : ℝ) * ∫ ω, D N ω ^ 4 ∂Pr ≤ N * (K / N ^ 2) := by
            gcongr; exact hDK N hN
          gcongr
          linarith
      _ = (K + 1) / 2 := by field_simp
  -- `Y / Z = r + D / b + R`, with `E (R ^ 2)` of order `1 / N ^ 2`
  let R : ℕ → Ω → ℝ := fun N ω ↦ D N ω * (b - Z N ω) / (b * Z N ω)
  have hRsq N (hN : 0 < N) ω :
      R N ω ^ 2 ≤ 1 / (2 * (b * c) ^ 2) * (D N ω ^ 4 + (Z N ω - b) ^ 4) := by
    have hZ' := hcZ N hN ω
    have h1 : R N ω ^ 2 = (D N ω ^ 2 * (Z N ω - b) ^ 2) / (b * Z N ω) ^ 2 := by
      simp only [R, div_pow]; ring
    rw [h1]
    calc (D N ω ^ 2 * (Z N ω - b) ^ 2) / (b * Z N ω) ^ 2
        ≤ (D N ω ^ 2 * (Z N ω - b) ^ 2) / (b * c) ^ 2 := by gcongr
      _ ≤ ((D N ω ^ 4 + (Z N ω - b) ^ 4) / 2) / (b * c) ^ 2 := by
          gcongr
          nlinarith [sq_nonneg (D N ω ^ 2 - (Z N ω - b) ^ 2)]
      _ = _ := by field_simp
  have hRm N : Measurable (R N) := by
    have := hY N; have := hZ N
    simp only [R, D]; fun_prop
  have hdom N : Integrable
      (fun ω ↦ 1 / (2 * (b * c) ^ 2) * (D N ω ^ 4 + (Z N ω - b) ^ 4)) Pr :=
    ((hint4 (hD4 N)).add (hint4 (hZb N))).const_mul _
  have hR2 N (hN : 0 < N) : MemLp (R N) 2 Pr := by
    refine (memLp_two_iff_integrable_sq (hRm N).aestronglyMeasurable).2 ?_
    refine (hdom N).mono' ((hRm N).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hRsq N hN ω
  let M : ℝ := 1 / (2 * (b * c) ^ 2) * (K + C)
  have hRM N (hN : 0 < N) : ∫ ω, R N ω ^ 2 ∂Pr ≤ M / N ^ 2 := by
    calc ∫ ω, R N ω ^ 2 ∂Pr
        ≤ ∫ ω, 1 / (2 * (b * c) ^ 2) * (D N ω ^ 4 + (Z N ω - b) ^ 4) ∂Pr :=
          integral_mono (hR2 N hN).integrable_sq (hdom N) (hRsq N hN)
      _ = 1 / (2 * (b * c) ^ 2) * (∫ ω, D N ω ^ 4 ∂Pr + ∫ ω, (Z N ω - b) ^ 4 ∂Pr) := by
          rw [integral_const_mul, integral_add (hint4 (hD4 N)) (hint4 (hZb N))]
      _ ≤ 1 / (2 * (b * c) ^ 2) * (K / N ^ 2 + C / N ^ 2) := by
          have := hDK N hN
          have := hZ4 N hN
          gcongr
      _ = M / N ^ 2 := by simp only [M]; ring
  have hVq N (hN : 0 < N) : Var[Y N / Z N; Pr] = Var[(fun ω ↦ b⁻¹ * D N ω) + R N; Pr] := by
    have h1 : Y N / Z N = fun ω ↦ r + ((fun ω ↦ b⁻¹ * D N ω) + R N) ω := by
      funext ω
      have hZ0 : Z N ω ≠ 0 := (hc.trans_le (hcZ N hN ω)).ne'
      simp only [Pi.div_apply, Pi.add_apply, R, D]
      field_simp
      ring
    rw [h1, variance_const_add
      (((hD2 N).const_mul b⁻¹).add (hR2 N hN)).aestronglyMeasurable]
  -- the two parts of the difference
  have hfirst : Tendsto (fun N : ℕ ↦ N * Var[Y N / Z N; Pr] - N * (Var[D N; Pr] / b ^ 2)) atTop
      (𝓝 0) := by
    have hlim := ((hroot.const_mul ((K + 1) / (2 * b ^ 2) + M)).add (hinv.const_mul M))
    simp only [mul_zero, add_zero] at hlim
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hs : 0 < √(N : ℝ) := Real.sqrt_pos.2 hN'
    have h1 := abs_variance_add_sub_le ((hD2 N).const_mul b⁻¹) (hR2 N hN) (one_div_pos.2 hs)
    rw [← hVq N hN, variance_const_mul] at h1
    have h2 : N * Var[Y N / Z N; Pr] - N * (Var[D N; Pr] / b ^ 2) =
        N * (Var[Y N / Z N; Pr] - b⁻¹ ^ 2 * Var[D N; Pr]) := by ring
    rw [h2, Real.norm_eq_abs, abs_mul, abs_of_pos hN']
    calc N * |Var[Y N / Z N; Pr] - b⁻¹ ^ 2 * Var[D N; Pr]|
        ≤ N * (1 / √N * (b⁻¹ ^ 2 * Var[D N; Pr]) +
            (1 + 1 / (1 / √N)) * ∫ ω, R N ω ^ 2 ∂Pr) := by gcongr
      _ = 1 / √N * b⁻¹ ^ 2 * (N * Var[D N; Pr]) + (1 + √N) * (N * ∫ ω, R N ω ^ 2 ∂Pr) := by
          rw [one_div_one_div]; ring
      _ ≤ 1 / √N * b⁻¹ ^ 2 * ((K + 1) / 2) + (1 + √N) * (N * (M / N ^ 2)) := by
          have := hVD N hN
          have := hRM N hN
          gcongr
      _ = ((K + 1) / (2 * b ^ 2) + M) * (1 / √N) + M * (1 / N) := by
          have h3 : √(N : ℝ) / N = 1 / √N := Real.sqrt_div_self'
          have h4 : (1 + √N) * (N * (M / N ^ 2)) = M * (1 / N) + M * (√N / N) := by field_simp
          rw [h4, h3]; field_simp; ring
  have hsecond : Tendsto (fun N : ℕ ↦ N * (Var[D N; Pr] / b ^ 2) -
      N * (Var[D N; Pr] / (∫ ω, Z N ω ∂Pr) ^ 2)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun N ↦ (K + 1) / 2 * |1 / b ^ 2 - 1 / (∫ ω, Z N ω ∂Pr) ^ 2|) atTop
        (𝓝 0) := by
      have := ((tendsto_const_nhds (x := 1 / b ^ 2)).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div (hEZ.pow 2) (pow_ne_zero 2 hb.ne'))).abs
      simpa using this.const_mul ((K + 1) / 2)
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop 0] with N hN
    have h2 : N * (Var[D N; Pr] / b ^ 2) - N * (Var[D N; Pr] / (∫ ω, Z N ω ∂Pr) ^ 2) =
        N * Var[D N; Pr] * (1 / b ^ 2 - 1 / (∫ ω, Z N ω ∂Pr) ^ 2) := by ring
    have h3 : 0 ≤ N * Var[D N; Pr] := mul_nonneg (Nat.cast_nonneg _) (variance_nonneg _ _)
    rw [h2, Real.norm_eq_abs, abs_mul, abs_of_nonneg h3]
    gcongr
    exact hVD N hN
  have := hfirst.add hsecond
  rw [add_zero] at this
  refine this.congr fun N ↦ ?_
  rw [← hVarD N]
  ring

end External.HansenHurwitzMadow1953
