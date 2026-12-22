module

public import Hastings1970.DependentSamples.Formulation
public import Hastings1970.External.Bartlett1966.MeanVariance
public import Hastings1970.External.Hannan1957.VarianceEstimate

/-! # Section 2.1: estimates of the variance of the mean

The variance of the mean `Ȳ` of `N` observations of a stationary process, or of `f(X(t))` for a
chain `X(t)`, may be estimated by (1), or by (2) from the means of `L` blocks of `K` observations;
the covariance of two such means by (3). -/

@[expose] public section

namespace Hastings1970

open Filter Topology MeasureTheory ProbabilityTheory Finset
open External.Bartlett1966
open scoped NNReal

universe u

/-- The chi-squared distribution on `n` degrees of freedom: the distribution of the sum of the
squares of `n` independent standard normal variables. -/
noncomputable def chiSquared (n : ℕ) : Measure ℝ :=
  (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map fun z ↦ ∑ i, z i ^ 2

instance (n : ℕ) : IsProbabilityMeasure (chiSquared n) := by
  unfold chiSquared
  infer_instance

section ChiSquared

open InnerProductSpace

/-- The last vector of some orthonormal basis of `ℝ^{n+1}` is `(1, …, 1) / √(n + 1)`. -/
private theorem exists_orthonormalBasis_last (n : ℕ) :
    ∃ b : OrthonormalBasis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin (n + 1))),
      b (Fin.last n) = WithLp.toLp 2 fun _ ↦ 1 / √(n + 1) := by
  set e : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 fun _ ↦ 1 / √(n + 1) with he
  have hnorm : ‖e‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    have h : (√(n + 1 : ℝ)) ^ 2 = n + 1 := Real.sq_sqrt (by positivity)
    simp only [he, Real.norm_eq_abs, sq_abs, div_pow, h, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    field_simp
  have horth : Orthonormal ℝ (({Fin.last n} : Set (Fin (n + 1))).domRestrict fun _ ↦ e) :=
    ⟨fun _ ↦ hnorm, fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b, hb _ rfl⟩

/-- For independent standard normal variables `Z_0, …, Z_n` with mean `Z̄`, the sum
`∑ (Z_i - Z̄)²` has the chi-squared distribution on `n` degrees of freedom. Proof: an orthogonal
transformation whose last co-ordinate is `√(n + 1) Z̄` leaves the law of the variables unchanged,
and the sum is that of the squares of the other co-ordinates. -/
private theorem map_sum_sub_mean_sq (n : ℕ) :
    (Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 1).map
        (fun z : Fin (n + 1) → ℝ ↦ ∑ i, (z i - (∑ j, z j) / (n + 1)) ^ 2) = chiSquared n := by
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_last n
  set F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun z ↦ ∑ i, (z i - (∑ j, z j) / (n + 1)) ^ 2
  have hF : Measurable F := by fun_prop
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  have hsqrt : √(n + 1 : ℝ) ^ 2 = n + 1 := Real.sq_sqrt (by positivity)
  -- The sum is the square of the norm less the square of the last co-ordinate.
  have hFeq (z : EuclideanSpace ℝ (Fin (n + 1))) : F z = ‖z‖ ^ 2 - ⟪b (Fin.last n), z⟫_ℝ ^ 2 := by
    have h1 : ⟪b (Fin.last n), z⟫_ℝ = (∑ j, z j) / √(n + 1) := by
      rw [hb, PiLp.inner_apply, sum_div]
      refine sum_congr rfl fun i _ ↦ ?_
      simp [div_eq_mul_inv]
    rw [h1, div_pow, hsqrt, EuclideanSpace.real_norm_sq_eq]
    simp only [F, sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  have hrot (x : Fin (n + 1) → ℝ) : F (∑ i, x i • b i) = ∑ i : Fin n, x i.castSucc ^ 2 := by
    have h1 : ‖∑ i, x i • b i‖ ^ 2 = ∑ i, x i ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, b.orthonormal.inner_sum]
      simp [sq]
    have h2 : ⟪b (Fin.last n), ∑ i, x i • b i⟫_ℝ = x (Fin.last n) :=
      b.orthonormal.inner_right_fintype x _
    rw [hFeq, h1, h2, Fin.sum_univ_castSucc, add_sub_cancel_right]
  have hpi : (Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 1).map
      (fun x (i : Fin n) ↦ x i.castSucc) = Measure.pi fun _ : Fin n ↦ gaussianReal 0 1 := by
    have h1 := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ gaussianReal 0 1)
      (Fin.last n))
    have h2 := (measurePreserving_snd (μ := gaussianReal 0 1)
      (ν := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)).comp h1
    refine Eq.trans ?_ h2.map_eq
    congr 1
    ext x i
    simp [MeasurableEquiv.piFinSuccAbove, Fin.init]
  calc _ = ((Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 1).map (WithLp.toLp 2)).map F := by
        rw [Measure.map_map hF (by fun_prop)]
        rfl
    _ = ((Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 1).map fun x ↦ ∑ i, x i • b i).map F := by
        rw [map_pi_eq_stdGaussian, stdGaussian_eq_map_pi_orthonormalBasis b]
    _ = (Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 1).map
          ((fun z : Fin n → ℝ ↦ ∑ i, z i ^ 2) ∘ fun x i ↦ x i.castSucc) := by
        rw [Measure.map_map hF (by fun_prop)]
        congr 1
        exact funext hrot
    _ = chiSquared n := by
        rw [← Measure.map_map (by fun_prop) (by fun_prop), hpi, chiSquared]

/-- For independent normal variables `W_0, …, W_n` of mean zero and variance `v > 0`, the sum
`∑ (W_i - W̄)² / v` has the chi-squared distribution on `n` degrees of freedom. -/
private theorem map_sum_sub_mean_sq_div (n : ℕ) {v : ℝ≥0} (hv : 0 < v) :
    (Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 v).map
        (fun w : Fin (n + 1) → ℝ ↦ (∑ i, (w i - (∑ j, w j) / (n + 1)) ^ 2) / (v : ℝ)) =
      chiSquared n := by
  have hv0 : (v : ℝ) ≠ 0 := by positivity
  have hsq : √(v : ℝ) ^ 2 = v := Real.sq_sqrt v.coe_nonneg
  have hg : (gaussianReal 0 1).map (√(v : ℝ) * ·) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      simp [hsq]
  have hpi : (Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 v) =
      (Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 1).map fun z i ↦ √(v : ℝ) * z i := by
    rw [Measure.pi_map_pi fun _ ↦ by fun_prop]
    simp_rw [hg]
  rw [hpi, Measure.map_map (by fun_prop) (by fun_prop), ← map_sum_sub_mean_sq n]
  congr 1
  funext z
  simp only [Function.comp_apply]
  rw [← mul_sum, mul_div_assoc]
  simp_rw [← mul_sub, mul_pow, hsq]
  rw [← mul_sum, mul_div_cancel_left₀ _ hv0]

end ChiSquared

section Blocks

variable {Ω : Type*}

/-- The mean of `N = LK` observations is the mean of the means of the blocks. -/
private theorem timeMean_mul_eq_sum_blockMean (Y : ℕ → Ω → ℝ) (K L : ℕ) (ω : Ω) :
    timeMean Y (L * K) ω = (∑ i ∈ range L, blockMean Y K i ω) / L := by
  have h : ∑ t ∈ Icc 1 (L * K), Y t ω = ∑ i ∈ range L, ∑ t ∈ Icc 1 K, Y (i * K + t) ω := by
    induction L with
    | zero => simp
    | succ L ih =>
      simp_rw [sum_range_succ, ← ih, ← Finset.Ico_add_one_right_eq_Icc]
      rw [Finset.sum_Ico_add (fun t ↦ Y t ω) 1 (K + 1) (L * K), add_comm (L * K) 1,
        Finset.sum_Ico_consecutive _ (by omega) (by omega)]
      congr 2
      ring
  simp only [timeMean, blockMean]
  rw [h, ← Finset.sum_div, div_div, Nat.cast_mul, mul_comm (K : ℝ)]

/-- `∑ (a_i - ā) (b_i - b̄) = ∑ a_i b_i - L ā b̄` for the means of the blocks. -/
private theorem blockCovariance_eq (Y Z : ℕ → Ω → ℝ) (K : ℕ) {L : ℕ} (hL : 0 < L) (ω : Ω) :
    blockCovariance Y Z K L ω = (∑ i ∈ range L, blockMean Y K i ω * blockMean Z K i ω -
      L * (timeMean Y (L * K) ω * timeMean Z (L * K) ω)) / (L * (L - 1)) := by
  have hL0 : (L : ℝ) ≠ 0 := by positivity
  have hY : ∑ i ∈ range L, blockMean Y K i ω = L * timeMean Y (L * K) ω := by
    rw [timeMean_mul_eq_sum_blockMean Y, mul_div_cancel₀ _ hL0]
  have hZ : ∑ i ∈ range L, blockMean Z K i ω = L * timeMean Z (L * K) ω := by
    rw [timeMean_mul_eq_sum_blockMean Z, mul_div_cancel₀ _ hL0]
  rw [blockCovariance]
  congr 1
  simp_rw [sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum, hY, hZ, sum_const, card_range,
    nsmul_eq_mul]
  ring

/-- Subtracting a constant from the process subtracts it from the mean. -/
private theorem timeMean_sub_const (Y : ℕ → Ω → ℝ) (a : ℝ) {N : ℕ} (hN : 0 < N) (ω : Ω) :
    timeMean (fun t ω ↦ Y t ω - a) N ω = timeMean Y N ω - a := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  simp only [timeMean]
  rw [sum_sub_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, sub_div,
    mul_div_cancel_left₀ _ hN0]

/-- The estimate (3) does not change when constants are added to the processes. -/
private theorem blockCovariance_sub_const (Y Z : ℕ → Ω → ℝ) (a b : ℝ) {K L : ℕ} (hK : 0 < K)
    (hL : 0 < L) (ω : Ω) :
    blockCovariance (fun t ω ↦ Y t ω - a) (fun t ω ↦ Z t ω - b) K L ω =
      blockCovariance Y Z K L ω := by
  have hblock (Y : ℕ → Ω → ℝ) (a : ℝ) (i : ℕ) :
      blockMean (fun t ω ↦ Y t ω - a) K i ω = blockMean Y K i ω - a :=
    timeMean_sub_const (fun t ↦ Y (i * K + t)) a hK ω
  simp only [blockCovariance, hblock, timeMean_sub_const _ _ (Nat.mul_pos hL hK),
    sub_sub_sub_cancel_right]

/-- The mean of `N` observations of a process with constant mean has the same mean. -/
private theorem integral_timeMean [MeasurableSpace Ω] {Pr : Measure Ω} {Y : ℕ → Ω → ℝ}
    (hY : ∀ t, Integrable (Y t) Pr) {m : ℝ} (hm : ∀ t, ∫ ω, Y t ω ∂Pr = m) {N : ℕ} (hN : 0 < N) :
    ∫ ω, timeMean Y N ω ∂Pr = m := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  unfold timeMean
  rw [integral_div, integral_finsetSum _ fun t _ ↦ hY t, sum_congr rfl fun t _ ↦ hm t, sum_const,
    Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_div_cancel_left₀ _ hN0]

end Blocks

section Chain

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
  {P : Matrix S S ℝ} {π : S → ℝ}

omit [Fintype S] [DecidableEq S] in
/-- A function of the state of a process with finitely many states is square integrable. -/
private theorem memLp_apply_state [Finite S] {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsProbabilityMeasure Pr] {X : ℕ → Ω → S} (hX : ∀ t, Measurable (X t)) (f : S → ℝ) (t : ℕ) :
    MemLp (fun ω ↦ f (X t ω)) 2 Pr :=
  (MemLp.of_discrete (f := f) (μ := Pr.map (X t))).comp_of_map (hX t).aemeasurable

/-- In the stationary chain the state has the distribution `π` at every time. -/
private theorem integral_apply_state (hP : P ∈ Matrix.rowStochastic ℝ S)
    (hπ : MarkovChain.IsStationary P π) {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsProbabilityMeasure Pr] {X : ℕ → Ω → S} (hX : IsMarkovChain Pr π P X) (h : S → ℝ) (t : ℕ) :
    ∫ ω, h (X t ω) ∂Pr = ∑ i, π i * h i := by
  induction t generalizing h with
  | zero =>
    rw [← integral_map (hX.1 0).aemeasurable (f := h) .of_discrete, integral_fintype .of_finite]
    refine sum_congr rfl fun i _ ↦ ?_
    have h1 : X 0 ⁻¹' {i} = {ω | ∀ t : Fin (0 + 1), X t ω = i} := by
      ext ω
      simp
    rw [measureReal_def, Measure.map_apply (hX.1 0) (measurableSet_singleton i), h1,
      hX.2 0 fun _ ↦ i]
    simp [ENNReal.toReal_ofReal (hπ.1 i)]
  | succ t ih =>
    have h1 := MarkovChain.IsMarkovChain.integral_mul_step hP hX (n := t) (𝕜 := ℝ) (fun _ ↦ 1)
      fun _ j ↦ h j
    simp only [one_mul, RCLike.ofReal_real_eq_id, id_eq] at h1
    rw [h1, ih fun i ↦ ∑ j, P i j * h j]
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    have h2 := congrFun hπ.2.2 j
    simp only [Matrix.vecMul, dotProduct] at h2
    simp_rw [← mul_assoc]
    rw [← sum_mul, h2]

/-- The Markov property over `t` steps: `E[f(X(s)) h(X(s + t))] = E[f(X(s)) (P^t h)(X(s))]`. -/
private theorem integral_mul_apply_state (hP : P ∈ Matrix.rowStochastic ℝ S) {Ω : Type*}
    [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr] {μ : S → ℝ} {X : ℕ → Ω → S}
    (hX : IsMarkovChain Pr μ P X) (f h : S → ℝ) (s t : ℕ) :
    ∫ ω, f (X s ω) * h (X (s + t) ω) ∂Pr =
      ∫ ω, f (X s ω) * (P ^ t).mulVec h (X s ω) ∂Pr := by
  induction t generalizing h with
  | zero => simp
  | succ t ih =>
    have h1 := MarkovChain.IsMarkovChain.integral_mul_step hP hX (n := s + t) (𝕜 := ℝ)
      (fun x ↦ f (x ⟨s, by omega⟩)) fun _ j ↦ h j
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h1
    rw [← add_assoc, h1, pow_succ, ← Matrix.mulVec_mulVec]
    exact ih (P.mulVec h)

/-- The autocovariances of `f(X(t))` for the stationary chain:
`cov(Y(s), Y(s + t)) = ∑_i ∑_k π_i f_i (p^{(t)}_ik - π_k) f_k`. -/
private theorem covariance_apply_state (hP : P ∈ Matrix.rowStochastic ℝ S)
    (hπ : MarkovChain.IsStationary P π) {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsProbabilityMeasure Pr] {X : ℕ → Ω → S} (hX : IsMarkovChain Pr π P X) (f : S → ℝ) (s t : ℕ) :
    cov[fun ω ↦ f (X s ω), fun ω ↦ f (X (s + t) ω); Pr] =
      ∑ i, ∑ k, π i * f i * ((P ^ t) i k - π k) * f k := by
  rw [covariance_eq_sub (memLp_apply_state hX.1 f s) (memLp_apply_state hX.1 f (s + t)),
    integral_apply_state hP hπ hX, integral_apply_state hP hπ hX]
  simp only [Pi.mul_apply]
  rw [integral_mul_apply_state hP hX,
    integral_apply_state hP hπ hX fun i ↦ f i * (P ^ t).mulVec f i, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, mul_sum]
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun k _ ↦ by ring

/-- A sequence within `C √N` of `N c` is asymptotic to `N c`. -/
private theorem tendsto_div_of_abs_sub_le {a : ℕ → ℝ} {c C : ℝ}
    (h : ∀ N : ℕ, |a N - N * c| ≤ C * √N) : Tendsto (fun N : ℕ ↦ a N / N) atTop (𝓝 c) := by
  have hlim : Tendsto (fun N : ℕ ↦ C / √N) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop C
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_
    hlim)
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : a N / N - c = (a N - N * c) / N := by field_simp
  have h2 : C / √N = C * √N / N := by
    rw [div_eq_div_iff (Real.sqrt_pos.2 hN0).ne' hN0.ne', mul_assoc, Real.mul_self_sqrt hN0.le]
  rw [Real.norm_eq_abs, h1, h2, abs_div, abs_of_pos hN0]
  gcongr
  exact h N

/-- **The spectral density of `Y(t) = f(X(t))`** (`2.1:chain-spectral`), p. 99: for an irreducible
aperiodic chain started from `π`, the process `Y` is second-order stationary with absolutely
summable autocovariances. It has a continuous spectral density function `g`, and `var(Ȳ) ≃ 2π g(0) /
N`. For a periodic chain the autocovariances need not tend to zero, and there need be no spectral
density function. -/
theorem chain_spectral (hP : P ∈ Matrix.rowStochastic ℝ S) (hprim : P.IsPrimitive)
    (hπ : MarkovChain.IsStationary P π) (f : S → ℝ) {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsProbabilityMeasure Pr] {X : ℕ → Ω → S} (hX : IsMarkovChain Pr π P X) :
    let Y : ℕ → Ω → ℝ := fun t ω ↦ f (X t ω)
    IsSecondOrderStationary Y Pr ∧ (Summable fun j ↦ |cov[Y 0, Y j; Pr]|) ∧
      ∃ g : ℝ → ℝ, IsSpectralDensity (fun j ↦ cov[Y 0, Y j; Pr]) g ∧ Continuous g ∧
        Tendsto (fun N : ℕ ↦ N * Var[timeMean Y N; Pr]) atTop (𝓝 (2 * Real.pi * g 0)) := by
  intro Y
  have hcov (s t : ℕ) : cov[Y s, Y (s + t); Pr] =
      ∑ i, ∑ k, π i * f i * ((P ^ t) i k - π k) * f k := covariance_apply_state hP hπ hX f s t
  have hstat : IsSecondOrderStationary Y Pr := by
    refine ⟨memLp_apply_state hX.1 f, fun t ↦ ?_, fun s t ↦ ?_⟩
    · exact (integral_apply_state hP hπ hX f t).trans (integral_apply_state hP hπ hX f 0).symm
    · rw [hcov, ← hcov 0 t, zero_add]
  -- The autocovariances decay geometrically.
  have hsum : Summable fun j ↦ |cov[Y 0, Y j; Pr]| := by
    obtain ⟨C, r, -, hr0, hr1, h⟩ := MarkovChain.exists_abs_pow_apply_sub_le hP hprim hπ
    refine ((summable_geometric_of_lt_one hr0 hr1).mul_left
      (∑ i, ∑ k, |π i * f i| * C * |f k|)).of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun j ↦ ?_
    rw [← zero_add j, hcov, zero_add, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
    rw [sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul, abs_mul]
    calc |π i * f i| * |(P ^ j) i k - π k| * |f k| ≤ |π i * f i| * (C * r ^ j) * |f k| := by
          gcongr
          exact h j i k
      _ = |π i * f i| * C * |f k| * r ^ j := by ring
  obtain ⟨hg, hcont⟩ := exists_isSpectralDensity hsum
  exact ⟨hstat, hsum, _, hg, hcont, tendsto_variance_timeMean hstat hg hcont.continuousAt⟩

/-- **Equations (2) and (3) for the chain** (`2.1:chain-blocks`), p. 99: for functions `f` and `h`
of the states of an irreducible chain with any initial distribution, `s_ȲZ̄` estimates `cov(Ȳ, Z̄)`:
with `L` blocks of `K → ∞` observations, `N E(s_ȲZ̄)` and `N cov(Ȳ, Z̄)`, `N = LK`, have the same
limit. -/
theorem chain_blockCovariance (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible)
    (hπ : MarkovChain.IsStationary P π) (f h : S → ℝ) :
    ∃ c : ℝ, ∀ (Ω : Type u) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
      (μ : S → ℝ) (X : ℕ → Ω → S), IsMarkovChain Pr μ P X → ∀ L : ℕ, 2 ≤ L →
        Tendsto (fun K : ℕ ↦ (L * K : ℝ) *
          cov[timeMean (fun t ω ↦ f (X t ω)) (L * K), timeMean (fun t ω ↦ h (X t ω)) (L * K); Pr])
          atTop (𝓝 c) ∧
        Tendsto (fun K : ℕ ↦ (L * K : ℝ) *
          ∫ ω, blockCovariance (fun t ω ↦ f (X t ω)) (fun t ω ↦ h (X t ω)) K L ω ∂Pr)
          atTop (𝓝 c) := by
  obtain ⟨c, C, hC⟩ := MarkovChain.exists_abs_integral_mul_sub_le.{u} hP hirr hπ f h
  obtain ⟨Cf, hCf⟩ := MarkovChain.exists_abs_integral_centredSum_le.{u} hP hirr hπ f
  obtain ⟨Ch, hCh⟩ := MarkovChain.exists_abs_integral_centredSum_le.{u} hP hirr hπ h
  refine ⟨c, fun Ω _ Pr _ μ X hX L hL ↦ ?_⟩
  have hL0 : 0 < L := by omega
  have hL1 : (L : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have hLK : Tendsto (fun K : ℕ ↦ L * K) atTop atTop := tendsto_id.const_mul_atTop' hL0
  set Sf := MarkovChain.centredSum π f
  set Sh := MarkovChain.centredSum π h
  -- The centred processes, whose sums are the centred sums.
  set Y : ℕ → Ω → ℝ := fun t ω ↦ f (X t ω) - ∑ s, f s * π s
  set Z : ℕ → Ω → ℝ := fun t ω ↦ h (X t ω) - ∑ s, h s * π s
  have hYLp (t : ℕ) : MemLp (Y t) 2 Pr :=
    memLp_apply_state hX.1 (fun i ↦ f i - ∑ s, f s * π s) t
  have hZLp (t : ℕ) : MemLp (Z t) 2 Pr :=
    memLp_apply_state hX.1 (fun i ↦ h i - ∑ s, h s * π s) t
  have hprod (N m : ℕ) :
      ∫ ω, timeMean (fun t ↦ Y (m + t)) N ω * timeMean (fun t ↦ Z (m + t)) N ω ∂Pr =
        (∫ ω, Sf (fun t ↦ X (m + t)) N ω * Sh (fun t ↦ X (m + t)) N ω ∂Pr) / N / N := by
    rw [← integral_div, ← integral_div]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    change Sf (fun t ↦ X (m + t)) N ω / N * (Sh (fun t ↦ X (m + t)) N ω / N) = _
    ring
  have hlim : Tendsto (fun N : ℕ ↦ (∫ ω, Sf X N ω * Sh X N ω ∂Pr) / N) atTop (𝓝 c) :=
    tendsto_div_of_abs_sub_le fun N ↦ hC Ω Pr μ X hX N
  have hX' : MarkovChain.IsMarkovChain Pr μ P X := hX
  constructor
  · -- `N cov(Ȳ, Z̄) = E(S^f S^h) / N - E(S^f) E(S^h) / N`, and the means are bounded.
    have hrest : Tendsto (fun N : ℕ ↦ (∫ ω, Sf X N ω ∂Pr) * (∫ ω, Sh X N ω ∂Pr) / N) atTop
        (𝓝 0) := by
      refine squeeze_zero_norm (fun N ↦ ?_)
        (tendsto_natCast_atTop_atTop.const_div_atTop (Cf * Ch))
      rw [norm_div, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_natCast]
      have h1 := hCf Ω Pr μ X hX N
      have h2 := hCh Ω Pr μ X hX N
      have h3 : 0 ≤ Cf := (abs_nonneg _).trans h1
      gcongr
    have hcov : Tendsto (fun N : ℕ ↦ (N : ℝ) *
        cov[timeMean (fun t ω ↦ f (X t ω)) N, timeMean (fun t ω ↦ h (X t ω)) N; Pr]) atTop
        (𝓝 c) := by
      have h1 := hlim.sub hrest
      rw [sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with N hN
      have hN0 : (N : ℝ) ≠ 0 := by positivity
      have hfLp := timeMean_memLp (Pr := Pr) (memLp_apply_state hX.1 f) N
      have hhLp := timeMean_memLp (Pr := Pr) (memLp_apply_state hX.1 h) N
      have h2 : cov[timeMean Y N, timeMean Z N; Pr] =
          cov[timeMean (fun t ω ↦ f (X t ω)) N, timeMean (fun t ω ↦ h (X t ω)) N; Pr] := by
        rw [funext (timeMean_sub_const (fun t ω ↦ f (X t ω)) (∑ s, f s * π s) hN),
          funext (timeMean_sub_const (fun t ω ↦ h (X t ω)) (∑ s, h s * π s) hN),
          covariance_sub_const_left (hfLp.integrable one_le_two),
          covariance_sub_const_right (hhLp.integrable one_le_two)]
      have h3 : ∫ ω, timeMean Y N ω ∂Pr = (∫ ω, Sf X N ω ∂Pr) / N := integral_div _ _
      have h4 : ∫ ω, timeMean Z N ω ∂Pr = (∫ ω, Sh X N ω ∂Pr) / N := integral_div _ _
      have h5 := hprod N 0
      simp only [zero_add] at h5
      rw [← h2, covariance_eq_sub (timeMean_memLp hYLp N) (timeMean_memLp hZLp N), h3, h4]
      simp only [Pi.mul_apply]
      rw [h5]
      field_simp
    refine (hcov.comp hLK).congr fun K ↦ ?_
    simp only [Function.comp_apply, Nat.cast_mul]
  · have hblock (i : ℕ) : Tendsto (fun K : ℕ ↦
        (∫ ω, Sf (fun t ↦ X (i * K + t)) K ω * Sh (fun t ↦ X (i * K + t)) K ω ∂Pr) / K) atTop
        (𝓝 c) :=
      tendsto_div_of_abs_sub_le fun K ↦ hC Ω Pr _ _ (hX'.shift hP (i * K)) K
    have hL2 : (L : ℝ) ≠ 0 := by positivity
    have h1 := ((tendsto_finsetSum (range L) fun i _ ↦ hblock i).sub
      (hlim.comp hLK)).div_const ((L : ℝ) - 1)
    rw [sum_const, card_range, nsmul_eq_mul,
      show (L * c - c) / ((L : ℝ) - 1) = c by field_simp] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with K hK
    have hK0 : (K : ℝ) ≠ 0 := by positivity
    have hprodB (i : ℕ) : ∫ ω, blockMean Y K i ω * blockMean Z K i ω ∂Pr =
        (∫ ω, Sf (fun t ↦ X (i * K + t)) K ω * Sh (fun t ↦ X (i * K + t)) K ω ∂Pr) / K / K :=
      hprod K (i * K)
    have hprodT := hprod (L * K) 0
    simp only [zero_add] at hprodT
    have hintB (i : ℕ) : Integrable (fun ω ↦ blockMean Y K i ω * blockMean Z K i ω) Pr :=
      (timeMean_memLp (Y := fun t ↦ Y (i * K + t)) (fun t ↦ hYLp _) K).integrable_mul
        (timeMean_memLp (Y := fun t ↦ Z (i * K + t)) (fun t ↦ hZLp _) K)
    have hintT : Integrable (fun ω ↦ timeMean Y (L * K) ω * timeMean Z (L * K) ω) Pr :=
      (timeMean_memLp hYLp _).integrable_mul (timeMean_memLp hZLp _)
    have hcentre (ω : Ω) :
        blockCovariance (fun t ω ↦ f (X t ω)) (fun t ω ↦ h (X t ω)) K L ω =
          blockCovariance Y Z K L ω :=
      (blockCovariance_sub_const _ _ _ _ hK hL0 ω).symm
    simp_rw [hcentre, blockCovariance_eq Y Z K hL0]
    rw [integral_div, integral_sub (integrable_finsetSum _ fun i _ ↦ hintB i) (hintT.const_mul _),
      integral_finsetSum _ fun i _ ↦ hintB i, integral_const_mul, hprodT,
      sum_congr rfl fun i _ ↦ hprodB i]
    simp only [Function.comp_apply, Nat.cast_mul, ← sum_div]
    field_simp

/-- **Stability of the estimate (2)** (`2.1:chisquared`), p. 99: `s²_Ȳ` has approximately the
stability of a chi-squared distribution on `L - 1` degrees of freedom. If the asymptotic variance
`v` of the mean is positive, then with `L` blocks of `K → ∞` observations, `(L - 1) s²_Ȳ / (v / N)`,
`N = LK`, converges in distribution to the chi-squared distribution on `L - 1` degrees of freedom.
-/
theorem blockVariance_chiSquared (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible)
    (hπ : MarkovChain.IsStationary P π) (f : S → ℝ) {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsProbabilityMeasure Pr] {μ : S → ℝ} {X : ℕ → Ω → S} (hX : IsMarkovChain Pr μ P X) {v : ℝ}
    (hv : 0 < v) (hvar : Tendsto (fun N : ℕ ↦ N * Var[timeMean (fun t ω ↦ f (X t ω)) N; Pr]) atTop
      (𝓝 v)) {L : ℕ} (hL : 2 ≤ L) :
    TendstoInDistribution
      (fun (K : ℕ) ω ↦ (L - 1) *
        blockCovariance (fun t ω ↦ f (X t ω)) (fun t ω ↦ f (X t ω)) K L ω / (v / (L * K)))
      atTop id (fun _ ↦ Pr) (chiSquared (L - 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
  obtain ⟨v', h'⟩ := MarkovChain.exists_tendstoInDistribution_blocks hP hirr hπ f
  obtain ⟨hvar', hblocks⟩ := h' Ω Pr μ X hX
  set Y : ℕ → Ω → ℝ := fun t ω ↦ f (X t ω)
  set m := ∑ s, f s * π s
  have hYLp (t : ℕ) : MemLp (Y t) 2 Pr := memLp_apply_state hX.1 f t
  -- The two asymptotic variances are the same limit.
  have hvv : v = v' := by
    refine tendsto_nhds_unique hvar (hvar'.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    have h1 : Var[timeMean Y N; Pr] = Var[MarkovChain.centredSum π f X N; Pr] / N ^ 2 := by
      rw [← variance_sub_const (timeMean_memLp hYLp N).aestronglyMeasurable m,
        ← funext (timeMean_sub_const Y m hN), div_eq_mul_inv, ← inv_pow, ← variance_mul_const]
      rfl
    rw [h1]
    field_simp
  subst hvv
  have hv' : 0 < v' := by exact_mod_cast hv
  set g : (Fin (n + 1) → ℝ) → ℝ := fun w ↦ (∑ i, (w i - (∑ j, w j) / (n + 1)) ^ 2) / (v' : ℝ)
    with hg
  have hgc : Continuous g := by fun_prop
  -- The statistic is a continuous function of the centred sums of the blocks.
  have hstat (K : ℕ) (ω : Ω) : (((n + 1 : ℕ) : ℝ) - 1) * blockCovariance Y Y K (n + 1) ω /
      (v' / ((n + 1 : ℕ) * K)) =
      g fun i : Fin (n + 1) ↦ MarkovChain.centredSum π f (fun t ↦ X (i * K + t)) K ω / √K := by
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp [hg]
    have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
    have hn : (n : ℝ) ≠ 0 := by
      have : n ≠ 0 := by omega
      exact_mod_cast this
    have hsq : √(K : ℝ) ^ 2 = K := Real.sq_sqrt hK0.le
    set W : Fin (n + 1) → ℝ := fun i ↦
      MarkovChain.centredSum π f (fun t ↦ X (i * K + t)) K ω / √K with hW
    have hblock (i : Fin (n + 1)) : blockMean (fun t ω ↦ Y t ω - m) K i ω = W i / √K := by
      rw [hW, div_div, ← sq, hsq]
      rfl
    rw [← blockCovariance_sub_const Y Y m m hK (Nat.succ_pos n), blockCovariance,
      timeMean_mul_eq_sum_blockMean, sum_range, sum_range]
    simp_rw [hblock, ← sum_div]
    have hterm (i : Fin (n + 1)) : (W i / √K - (∑ j, W j) / √K / ((n + 1 : ℕ) : ℝ)) *
        (W i / √K - (∑ j, W j) / √K / ((n + 1 : ℕ) : ℝ)) =
        (W i - (∑ j, W j) / (n + 1)) ^ 2 / K := by
      rw [← sq, div_right_comm (∑ j, W j), ← sub_div, div_pow, hsq, Nat.cast_succ]
    simp_rw [hterm, ← sum_div]
    simp only [hg]
    generalize ∑ i, (W i - (∑ j, W j) / (n + 1)) ^ 2 = T
    rw [Nat.cast_succ, add_sub_cancel_right]
    field_simp
  have hlim := (hblocks (n + 1)).continuous_comp hgc
  change TendstoInDistribution _ atTop id (fun _ ↦ Pr) (chiSquared n)
  simp_rw [hstat]
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hlim.forall_aemeasurable
    aemeasurable_id).2 fun φ ↦ ?_
  rw [← map_sum_sub_mean_sq_div n hv', integral_map hgc.aemeasurable (by fun_prop)]
  exact (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hlim.forall_aemeasurable
    hlim.aemeasurable_limit).1 hlim φ

end Chain

section Stationary

variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]

/-- **Equation (3)** (`eq:3`), p. 99: the covariance of the means of two jointly stationary
processes `Y(t)` and `Z(t)` may be estimated by `s_ȲZ̄`. When `N cov(Ȳ, Z̄)` has a limit `c`, as for
processes with summable covariances, `N E(s_ȲZ̄) → c` too, with `N = LK` and `K → ∞`. -/
theorem equation3 {Y Z : ℕ → Ω → ℝ} (h : IsJointlyStationary Y Z Pr) {c : ℝ}
    (hc : Tendsto (fun N : ℕ ↦ N * cov[timeMean Y N, timeMean Z N; Pr]) atTop (𝓝 c)) {L : ℕ}
    (hL : 2 ≤ L) :
    Tendsto (fun K : ℕ ↦ (L * K : ℝ) * ∫ ω, blockCovariance Y Z K L ω ∂Pr) atTop (𝓝 c) := by
  have hL0 : 0 < L := by omega
  have hL1 : (L : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  -- The covariances do not change with the origin of time.
  have hcov (m s t : ℕ) : cov[Y (m + s), Z (m + t); Pr] = cov[Y s, Z t; Pr] := by
    rcases le_total s t with hst | hst
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hst
      rw [← add_assoc, h.cov_left_right, h.cov_left_right]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hst
      rw [← add_assoc, covariance_comm, h.cov_right_left, covariance_comm (Y _), h.cov_right_left]
  -- The means of a block have the covariance of the means of the first `K` observations.
  have hblock (K i : ℕ) : cov[blockMean Y K i, blockMean Z K i; Pr] =
      cov[timeMean Y K, timeMean Z K; Pr] := by
    refine (timeMean_covariance (Y := fun t ↦ Y (i * K + t)) (Z := fun t ↦ Z (i * K + t))
      (fun t ↦ h.memLp_left _) (fun t ↦ h.memLp_right _) K).trans ?_
    rw [timeMean_covariance h.memLp_left h.memLp_right]
    simp_rw [hcov]
  have hmeanY {N : ℕ} (hN : 0 < N) (m : ℕ) :
      ∫ ω, timeMean (fun t ↦ Y (m + t)) N ω ∂Pr = ∫ ω, Y 0 ω ∂Pr :=
    integral_timeMean (fun t ↦ (h.memLp_left _).integrable one_le_two)
      (fun t ↦ h.mean_left _) hN
  have hmeanZ {N : ℕ} (hN : 0 < N) (m : ℕ) :
      ∫ ω, timeMean (fun t ↦ Z (m + t)) N ω ∂Pr = ∫ ω, Z 0 ω ∂Pr :=
    integral_timeMean (fun t ↦ (h.memLp_right _).integrable one_le_two)
      (fun t ↦ h.mean_right _) hN
  have hYLp (N m : ℕ) : MemLp (timeMean (fun t ↦ Y (m + t)) N) 2 Pr :=
    timeMean_memLp (fun t ↦ h.memLp_left _) N
  have hZLp (N m : ℕ) : MemLp (timeMean (fun t ↦ Z (m + t)) N) 2 Pr :=
    timeMean_memLp (fun t ↦ h.memLp_right _) N
  have hprod {N : ℕ} (hN : 0 < N) (m : ℕ) :
      ∫ ω, timeMean (fun t ↦ Y (m + t)) N ω * timeMean (fun t ↦ Z (m + t)) N ω ∂Pr =
        cov[timeMean (fun t ↦ Y (m + t)) N, timeMean (fun t ↦ Z (m + t)) N; Pr] +
          (∫ ω, Y 0 ω ∂Pr) * ∫ ω, Z 0 ω ∂Pr := by
    rw [covariance_eq_sub (hYLp N m) (hZLp N m), hmeanY hN, hmeanZ hN, sub_add_cancel]
    rfl
  have hlim : Tendsto (fun K : ℕ ↦ (L * (K * cov[timeMean Y K, timeMean Z K; Pr]) -
      (L * K : ℕ) * cov[timeMean Y (L * K), timeMean Z (L * K); Pr]) / (L - 1 : ℝ)) atTop
      (𝓝 c) := by
    have h1 := ((hc.const_mul (L : ℝ)).sub
      (hc.comp (tendsto_id.const_mul_atTop' hL0))).div_const ((L : ℝ) - 1)
    rwa [show (L * c - c) / ((L : ℝ) - 1) = c by field_simp] at h1
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with K hK
  have hprodB (i : ℕ) : ∫ ω, blockMean Y K i ω * blockMean Z K i ω ∂Pr =
      cov[timeMean Y K, timeMean Z K; Pr] + (∫ ω, Y 0 ω ∂Pr) * ∫ ω, Z 0 ω ∂Pr := by
    rw [← hblock K i]
    exact hprod hK (i * K)
  have hprodT := hprod (Nat.mul_pos hL0 hK) 0
  simp only [zero_add] at hprodT
  have hintB (i : ℕ) : Integrable (fun ω ↦ blockMean Y K i ω * blockMean Z K i ω) Pr :=
    (hYLp K (i * K)).integrable_mul (hZLp K (i * K))
  have hintT : Integrable (fun ω ↦ timeMean Y (L * K) ω * timeMean Z (L * K) ω) Pr :=
    (timeMean_memLp h.memLp_left _).integrable_mul (timeMean_memLp h.memLp_right _)
  simp_rw [blockCovariance_eq Y Z K hL0]
  rw [integral_div, integral_sub (integrable_finsetSum _ fun i _ ↦ hintB i) (hintT.const_mul _),
    integral_finsetSum _ fun i _ ↦ hintB i, integral_const_mul, hprodT,
    sum_congr rfl fun i _ ↦ hprodB i, sum_const, card_range, nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-- **Equation (2)** (`eq:2`), p. 99: `s²_Ȳ` estimates `var(Ȳ)` for a stationary process. When `N
var(Ȳ)` has a limit `v`, as when there is a spectral density continuous at zero, `N E(s²_Ȳ) → v`
too, with `N = LK` and `K → ∞`. -/
theorem equation2 {Y : ℕ → Ω → ℝ} (h : IsSecondOrderStationary Y Pr) {v : ℝ}
    (hv : Tendsto (fun N : ℕ ↦ N * Var[timeMean Y N; Pr]) atTop (𝓝 v)) {L : ℕ} (hL : 2 ≤ L) :
    Tendsto (fun K : ℕ ↦ (L * K : ℝ) * ∫ ω, blockCovariance Y Y K L ω ∂Pr) atTop (𝓝 v) := by
  refine equation3 ⟨h.memLp, h.memLp, h.mean, h.mean, h.cov, h.cov, h.cov, h.cov⟩ ?_ hL
  refine hv.congr fun N ↦ ?_
  rw [covariance_self (timeMean_memLp h.memLp N).aemeasurable]

end Stationary

end Hastings1970
