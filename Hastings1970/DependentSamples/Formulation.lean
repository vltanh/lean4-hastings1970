module

public import Hastings1970.External.Chung1960.Limits

/-! # Section 2.1: basic formulation of the method

To estimate `I = E_π(f) = ∑_i f(i) π_i`, choose an irreducible transition matrix `P` with stationary
distribution `π`, simulate the chain for the times `t = 1, …, N` and use
`Î = ∑_{t=1}^N f(X(t)) / N`. The estimates of the variance of `Î` are in
`Hastings1970.DependentSamples.VarianceEstimates`. -/

@[expose] public section

namespace Hastings1970

open Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped NNReal

universe u

section Chain

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
  {P : Matrix S S ℝ} {π : S → ℝ}

omit [Fintype S] [DecidableEq S] [DiscreteMeasurableSpace S] in
/-- The weight `μ(i)` of a Markov chain is the probability of `X(0) = i`. -/
theorem IsMarkovChain.measureReal_zero {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    {μ : S → ℝ} {X : ℕ → Ω → S} (hX : IsMarkovChain Pr μ P X) (i : S) :
    Pr.real {ω | X 0 ω = i} = μ i := by
  have h := hX.path 0 fun _ ↦ i
  simp only [univ_eq_empty, prod_empty, mul_one] at h
  rw [measureReal_def, ← ENNReal.toReal_ofReal (hX.nonneg i), ← h]
  congr 2
  ext ω
  simp

/-- The path of the chain from the time `t` on: `X(t), …, X(t + k)` follow the path `x_0, …, x_k`
with probability `pr{X(t) = x_0} p(x_0, x_1) ⋯ p(x_{k-1}, x_k)`. -/
theorem chain_measureReal_path (hP : P ∈ Matrix.rowStochastic ℝ S) {Ω : Type*} [MeasurableSpace Ω]
    {Pr : Measure Ω} [IsProbabilityMeasure Pr] {μ : S → ℝ} {X : ℕ → Ω → S}
    (hX : IsMarkovChain Pr μ P X) (t : ℕ) {k : ℕ} (x : Fin (k + 1) → S) :
    Pr.real {ω | ∀ u : Fin (k + 1), X (t + u) ω = x u} =
      Pr.real {ω | X t ω = x 0} * ∏ u : Fin k, P (x u.castSucc) (x u.succ) := by
  rw [measureReal_def, (MarkovChain.IsMarkovChain.shift hP hX.toMarkovChain t).2 k x,
    MarkovChain.pathProb, ENNReal.toReal_ofReal]
  exact mul_nonneg measureReal_nonneg (prod_nonneg fun _ _ ↦ hP.1 _ _)

omit [DecidableEq S] in
/-- The probabilities `pr{X(t) = i}` of the states add up to one. -/
theorem chain_sum_measureReal {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsProbabilityMeasure Pr] {X : ℕ → Ω → S} (hX : ∀ t, Measurable (X t)) (t : ℕ) :
    ∑ i, Pr.real {ω | X t ω = i} = 1 := by
  have h := sum_measureReal_preimage_singleton (μ := Pr) univ (f := X t)
    fun i _ ↦ hX t (measurableSet_singleton i)
  rw [coe_univ, Set.preimage_univ, probReal_univ] at h
  exact h

omit [DecidableEq S] in
/-- The weights `μ(i)` of a Markov chain add up to one: they are its initial distribution. -/
theorem IsMarkovChain.sum_eq_one {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsProbabilityMeasure Pr] {μ : S → ℝ} {X : ℕ → Ω → S} (hX : IsMarkovChain Pr μ P X) :
    ∑ i, μ i = 1 := by
  simp only [← hX.measureReal_zero, chain_sum_measureReal hX.measurable 0]

/-- **The transition probabilities** (`2.1:transition`), p. 98: `pr{X(t+1) = j | X(t) = i} = p_ij`,
written without the division by `pr{X(t) = i}`, which may be zero. -/
theorem transition_probability (hP : P ∈ Matrix.rowStochastic ℝ S) {Ω : Type*} [MeasurableSpace Ω]
    {Pr : Measure Ω} [IsProbabilityMeasure Pr] {μ : S → ℝ} {X : ℕ → Ω → S}
    (hX : IsMarkovChain Pr μ P X) (t : ℕ) (i j : S) :
    Pr {ω | X t ω = i ∧ X (t + 1) ω = j} = Pr {ω | X t ω = i} * ENNReal.ofReal (P i j) := by
  have h := (MarkovChain.IsMarkovChain.shift hP hX.toMarkovChain t).2 1 ![i, j]
  simp only [MarkovChain.pathProb, Fin.prod_univ_one] at h
  simpa [ENNReal.ofReal_mul, measureReal_def, ENNReal.ofReal_toReal] using h

/-- One step of the chain: `pr{X(t+1) = j} = ∑_i pr{X(t) = i} p_ij`. -/
theorem chain_measureReal_succ (hP : P ∈ Matrix.rowStochastic ℝ S) {Ω : Type*} [MeasurableSpace Ω]
    {Pr : Measure Ω} [IsProbabilityMeasure Pr] {μ : S → ℝ} {X : ℕ → Ω → S}
    (hX : IsMarkovChain Pr μ P X) (t : ℕ) (j : S) :
    Pr.real {ω | X (t + 1) ω = j} = ∑ i, Pr.real {ω | X t ω = i} * P i j := by
  have hset (i : S) : (X t ⁻¹' {i}) ∩ {ω | X (t + 1) ω = j} = {ω | X t ω = i ∧ X (t + 1) ω = j} :=
    rfl
  have h := sum_measureReal_preimage_singleton (μ := Pr.restrict {ω | X (t + 1) ω = j}) univ
    (f := X t) fun i _ ↦ hX.measurable t (measurableSet_singleton i)
  simp only [coe_univ, Set.preimage_univ, measureReal_restrict_apply_univ] at h
  rw [← h]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [measureReal_restrict_apply (hX.measurable t (measurableSet_singleton i)), hset,
    measureReal_def, transition_probability hP hX, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (hP.1 i j)]
  rfl

/-- The distribution of `X(t)` is the distribution of `X(0)` multiplied by `P^t`. -/
theorem chain_measureReal_eq_vecMul_pow (hP : P ∈ Matrix.rowStochastic ℝ S) {Ω : Type*}
    [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr] {μ : S → ℝ} {X : ℕ → Ω → S}
    (hX : IsMarkovChain Pr μ P X) (t : ℕ) (j : S) :
    Pr.real {ω | X t ω = j} = Matrix.vecMul (fun i ↦ Pr.real {ω | X 0 ω = i}) (P ^ t) j := by
  induction t generalizing j with
  | zero => simp
  | succ t ih =>
    rw [chain_measureReal_succ hP hX, pow_succ, ← Matrix.vecMul_vecMul]
    simp only [ih]
    rfl

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
/-- **The stationary distribution** (`2.1:unique`), p. 98: a distribution `π` with `π = πP` is the
unique stationary distribution of the irreducible transition matrix `P`. -/
theorem unique_stationary (hirr : P.IsIrreducible) (hπ : MarkovChain.IsStationary P π)
    {π' : S → ℝ} (hπ' : MarkovChain.IsStationary P π') : π' = π := by
  exact MarkovChain.IsStationary.eq_of_isIrreducible hirr hπ' hπ

/-- **The estimate** (`2.1:estimate`), p. 98: `Î` is asymptotically normally distributed and `Î → I`
in mean square as `N → ∞`, for a finite irreducible chain with any initial distribution. The
variance `v` of the limit is the limit of `N var(Î)`, and does not depend on the initial
distribution. It may be zero, as for a constant `f`; the limit is then the constant zero. -/
theorem estimate (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible)
    (hπ : MarkovChain.IsStationary P π) (f : S → ℝ) :
    ∃ v : ℝ≥0, ∀ {Ω : Type u} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
      {μ : S → ℝ} {X : ℕ → Ω → S}, IsMarkovChain Pr μ P X →
        Tendsto (fun N : ℕ ↦ N * Var[timeMean (fun t ω ↦ f (X t ω)) N; Pr]) atTop (𝓝 v) ∧
        TendstoInDistribution
          (fun (N : ℕ) ω ↦ √N * (timeMean (fun t ω ↦ f (X t ω)) N ω - ∑ i, f i * π i))
          atTop id (fun _ ↦ Pr) (gaussianReal 0 v) ∧
        Tendsto (fun N : ℕ ↦ ∫ ω, (timeMean (fun t ω ↦ f (X t ω)) N ω - ∑ i, f i * π i) ^ 2 ∂Pr)
          atTop (𝓝 0) := by
  obtain ⟨v, hv⟩ := External.Chung1960.tendstoInDistribution_timeMean.{u} hP hirr hπ f
  refine ⟨v, fun {Ω _ Pr _ μ X} hX ↦ ?_⟩
  obtain ⟨hclt, hvar⟩ := hv Ω Pr μ X hX
  exact ⟨hvar, hclt, External.Chung1960.tendsto_meanSquare_timeMean hP hirr hπ f hX⟩

/-- **Stationary start** (`2.1:stationary`), p. 98: when the distribution of `X(0)` is `π` itself,
the process is stationary: `X(t), …, X(t + k)` have the same joint distribution for all `t`. -/
theorem stationary_start (hP : P ∈ Matrix.rowStochastic ℝ S) (hπ : MarkovChain.IsStationary P π)
    {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr] {X : ℕ → Ω → S}
    (hX : IsMarkovChain Pr π P X) (k t : ℕ) (x : Fin (k + 1) → S) :
    Pr {ω | ∀ u : Fin (k + 1), X (t + u) ω = x u} = Pr {ω | ∀ u : Fin (k + 1), X u ω = x u} := by
  have h0 := hX.measureReal_zero
  have ht : Pr.real {ω | X t ω = x 0} = π (x 0) := by
    rw [chain_measureReal_eq_vecMul_pow hP hX]
    simp only [h0, hπ.vecMul_pow]
  rw [(MarkovChain.IsMarkovChain.shift hP hX.toMarkovChain t).2 k x, hX.path k x,
    MarkovChain.pathProb, ht]

/-- **Asymptotic stationarity** (`2.1:asymptotically-stationary`), p. 98: when `P` is irreducible
and aperiodic (`Matrix.IsPrimitive`), `X(t), …, X(t + k)` have in the limit `t → ∞` the joint
distribution that they have for the stationary process, whatever the initial distribution; hence so
do the values `Y(t) = f(X(t))`.

Departure from the paper: the paper claims this for every irreducible chain. It fails for a periodic
chain (`not_asymptotically_stationary`), for which it holds in the mean
(`asymptotically_stationary_mean`). -/
theorem asymptotically_stationary (hP : P ∈ Matrix.rowStochastic ℝ S) (hprim : P.IsPrimitive)
    (hπ : MarkovChain.IsStationary P π) {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsProbabilityMeasure Pr] {μ : S → ℝ} {X : ℕ → Ω → S} (hX : IsMarkovChain Pr μ P X) (k : ℕ) :
    (∀ x : Fin (k + 1) → S, Tendsto (fun t ↦ Pr.real {ω | ∀ u : Fin (k + 1), X (t + u) ω = x u})
      atTop (𝓝 (π (x 0) * ∏ u : Fin k, P (x u.castSucc) (x u.succ)))) ∧
    ∀ (f : S → ℝ) (y : Fin (k + 1) → ℝ),
      Tendsto (fun t ↦ Pr.real {ω | ∀ u : Fin (k + 1), f (X (t + u) ω) = y u}) atTop
        (𝓝 (∑ x : Fin (k + 1) → S with ∀ u, f (x u) = y u,
          π (x 0) * ∏ u : Fin k, P (x u.castSucc) (x u.succ))) := by
  have hpath (x : Fin (k + 1) → S) :
      Tendsto (fun t ↦ Pr.real {ω | ∀ u : Fin (k + 1), X (t + u) ω = x u}) atTop
        (𝓝 (π (x 0) * ∏ u : Fin k, P (x u.castSucc) (x u.succ))) := by
    simp only [chain_measureReal_path hP hX, chain_measureReal_eq_vecMul_pow hP hX _ (x 0)]
    exact (MarkovChain.tendsto_vecMul_pow hP hprim hπ
      ⟨fun _ ↦ measureReal_nonneg, chain_sum_measureReal hX.measurable 0⟩ (x 0)).mul_const _
  refine ⟨hpath, fun f y ↦ ?_⟩
  have hsum (t : ℕ) : Pr.real {ω | ∀ u : Fin (k + 1), f (X (t + u) ω) = y u} =
      ∑ x : Fin (k + 1) → S with ∀ u, f (x u) = y u,
        Pr.real {ω | ∀ u : Fin (k + 1), X (t + u) ω = x u} := by
    have h := sum_measureReal_preimage_singleton (μ := Pr)
      {x : Fin (k + 1) → S | ∀ u, f (x u) = y u} (f := fun ω (u : Fin (k + 1)) ↦ X (t + u) ω)
      fun x _ ↦ measurable_pi_iff.2 (fun u ↦ hX.measurable _) (measurableSet_singleton x)
    convert h.symm using 2 with x
    · ext ω
      simp
    · congr 1
      ext ω
      simp [funext_iff]
  simp only [hsum]
  exact tendsto_finsetSum _ fun x _ ↦ hpath x

/-- The mean of `Î` tends to `E_π(f)`, for every initial distribution. -/
theorem tendsto_integral_timeMean (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible)
    (hπ : MarkovChain.IsStationary P π) (f : S → ℝ) {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsProbabilityMeasure Pr] {μ : S → ℝ} {X : ℕ → Ω → S} (hX : IsMarkovChain Pr μ P X) :
    Tendsto (fun N : ℕ ↦ ∫ ω, timeMean (fun t ω ↦ f (X t ω)) N ω ∂Pr) atTop
      (𝓝 (∑ i, f i * π i)) := by
  obtain ⟨B, hB⟩ := MarkovChain.exists_abs_integral_centredSum_le hP hirr hπ f
  have hlim := tendsto_one_div_atTop_nhds_zero_nat.const_mul B
  rw [mul_zero] at hlim
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hlim)
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hint : Integrable (timeMean (fun t ω ↦ f (X t ω)) N) Pr :=
    (integrable_finsetSum _ fun t _ ↦
      Integrable.of_finite.comp_measurable (hX.measurable t)).div_const _
  have h1 : ∫ ω, timeMean (fun t ω ↦ f (X t ω)) N ω ∂Pr - ∑ i, f i * π i =
      (∫ ω, MarkovChain.centredSum π f X N ω ∂Pr) / N := by
    rw [← integral_div]
    simp only [← timeMean_sub_eq_centredSum_div π f X hN.ne']
    rw [integral_sub hint (integrable_const _)]
    simp
  rw [h1, Real.norm_eq_abs, abs_div, Nat.abs_cast, mul_one_div]
  gcongr
  exact hB _ Pr μ X hX.toMarkovChain N

/-- **Asymptotic stationarity in the mean** (`2.1:asymptotically-stationary-mean`): for every
irreducible `P`, the averages over `t = 1, …, N` of the joint distributions of `X(t), …, X(t + k)`
tend to the joint distribution for the stationary process.

Departure from the paper: this is what remains, for periodic chains, of the claim of p. 98 that the
process is asymptotically stationary. -/
theorem asymptotically_stationary_mean (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible)
    (hπ : MarkovChain.IsStationary P π) {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsProbabilityMeasure Pr] {μ : S → ℝ} {X : ℕ → Ω → S} (hX : IsMarkovChain Pr μ P X) {k : ℕ}
    (x : Fin (k + 1) → S) :
    Tendsto (fun N : ℕ ↦
        (∑ t ∈ Icc 1 N, Pr.real {ω | ∀ u : Fin (k + 1), X (t + u) ω = x u}) / N) atTop
      (𝓝 (π (x 0) * ∏ u : Fin k, P (x u.castSucc) (x u.succ))) := by
  let f : S → ℝ := fun i ↦ if i = x 0 then 1 else 0
  have hint (t : ℕ) : ∫ ω, f (X t ω) ∂Pr = Pr.real {ω | X t ω = x 0} := by
    have : (fun ω ↦ f (X t ω)) = {ω | X t ω = x 0}.indicator 1 := by
      ext ω
      by_cases h : X t ω = x 0 <;> simp [f, h]
    rw [this]
    exact integral_indicator_one (hX.measurable t (measurableSet_singleton (x 0)))
  have hmean (N : ℕ) : ∫ ω, timeMean (fun t ω ↦ f (X t ω)) N ω ∂Pr =
      (∑ t ∈ Icc 1 N, Pr.real {ω | X t ω = x 0}) / N := by
    simp only [timeMean]
    rw [integral_div, integral_finsetSum (f := fun t ω ↦ f (X t ω)) _ fun t _ ↦
      (Integrable.of_finite (f := f)).comp_measurable (hX.measurable t)]
    simp only [hint]
  have hlim := tendsto_integral_timeMean hP hirr hπ f hX
  rw [show ∑ i, f i * π i = π (x 0) by simp [f]] at hlim
  simp only [hmean] at hlim
  simp only [chain_measureReal_path hP hX, ← sum_mul, mul_div_right_comm]
  exact hlim.mul_const _

/-- **A periodic chain is not asymptotically stationary** (`2.1:periodic`): for the irreducible
chain on two states that always changes state, started from one of them, the distribution of `X(t)`
does not converge. The chain exists: it is `X(t) = t mod 2`.

Departure from the paper: this is a counterexample to the claim of p. 98 that the process is
asymptotically stationary for every irreducible `P`. -/
theorem not_asymptotically_stationary :
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ, P ∈ Matrix.rowStochastic ℝ (Fin 2) ∧ P.IsIrreducible ∧
      IsMarkovChain (Measure.dirac ()) (Pi.single 0 1) P (fun t _ ↦ Fin.ofNat 2 t) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
        (X : ℕ → Ω → Fin 2), IsMarkovChain Pr (Pi.single 0 1) P X →
          ¬ ∃ l : ℝ, Tendsto (fun t ↦ Pr.real {ω | X t ω = 0}) atTop (𝓝 l) := by
  have hmem : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.rowStochastic ℝ (Fin 2) := by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp
    · fin_cases i <;> simp
  have hentry (i j : Fin 2) :
      (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) i j = if j = i + 1 then 1 else 0 := by
    fin_cases i <;> fin_cases j <;> simp
  have hnext (t : ℕ) : Fin.ofNat 2 (t + 1) = Fin.ofNat 2 t + 1 := by
    ext
    simp [Fin.val_add]
  refine ⟨!![0, 1; 1, 0], hmem, ?_,
    ⟨fun i ↦ ?_, fun _ ↦ .of_discrete, fun N x ↦ ?_⟩, fun Ω _ Pr _ X hX ↦ ?_⟩
  · rw [Matrix.isIrreducible_iff_exists_pow_pos hmem.1]
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · refine ⟨2, two_pos, ?_⟩
      fin_cases i <;> simp [pow_two, Matrix.mul_apply]
    · refine ⟨1, one_pos, ?_⟩
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · fin_cases i <;> simp
  · by_cases h : ∀ t : Fin (N + 1), Fin.ofNat 2 t = x t
    · have h0 : x 0 = 0 := (h 0).symm
      have h1 (t : Fin N) : x t.succ = x t.castSucc + 1 := by
        rw [← h, ← h]
        exact hnext t
      have h2 : {ω : Unit | ∀ t : Fin (N + 1), Fin.ofNat 2 t = x t} = Set.univ :=
        Set.eq_univ_of_forall fun _ ↦ h
      refine (congrArg _ h2).trans ?_
      simp [h0, h1, hentry]
    · have h2 : (Pi.single 0 1 : Fin 2 → ℝ) (x 0) *
          ∏ t : Fin N, (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) (x t.castSucc) (x t.succ) =
            0 := by
        by_contra hne
        obtain ⟨h3, h4⟩ := mul_ne_zero_iff.1 hne
        have h0 : x 0 = 0 := by
          by_contra h0
          exact h3 (Pi.single_eq_of_ne h0 _)
        refine h fun t ↦ ?_
        induction t using Fin.induction with
        | zero => exact h0.symm
        | succ t ih =>
          have h5 := prod_ne_zero_iff.1 h4 t (mem_univ t)
          rw [hentry, ite_ne_right_iff] at h5
          rw [h5.1, ← ih]
          exact hnext t
      have h6 : {ω : Unit | ∀ t : Fin (N + 1), Fin.ofNat 2 t = x t} = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ ↦ h
      rw [h2, ENNReal.ofReal_zero]
      exact (congrArg _ h6).trans measure_empty
  · have hsucc (t : ℕ) : Pr.real {ω | X (t + 1) ω = 0} = 1 - Pr.real {ω | X t ω = 0} := by
      have h := chain_sum_measureReal (Pr := Pr) hX.measurable t
      rw [Fin.sum_univ_two] at h
      rw [chain_measureReal_succ hmem hX, Fin.sum_univ_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_zero, mul_one, zero_add]
      linarith
    have h0 : Pr.real {ω | X 0 ω = 0} = 1 := by
      rw [hX.measureReal_zero, Pi.single_eq_same]
    have heven (n : ℕ) : Pr.real {ω | X (2 * n) ω = 0} = 1 := by
      induction n with
      | zero => exact h0
      | succ n ih => rw [mul_add, mul_one, hsucc (2 * n + 1), hsucc (2 * n), ih]; norm_num
    have hodd (n : ℕ) : Pr.real {ω | X (2 * n + 1) ω = 0} = 0 := by
      rw [hsucc, heven, sub_self]
    rintro ⟨l, hl⟩
    have h1 : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop :=
      tendsto_id.const_mul_atTop' two_pos
    have hl1 : l = 1 := tendsto_nhds_unique (hl.comp h1) (by simp [Function.comp_def, heven])
    have hl0 : l = 0 := tendsto_nhds_unique (hl.comp ((tendsto_add_atTop_nat 1).comp h1))
      (by simp [Function.comp_def, hodd])
    exact one_ne_zero (hl1.symm.trans hl0)

/-- **The initial distribution** (`2.1:initial`), p. 98: the asymptotic variance of the mean of
`Y(t)`, the limit of `N var(Î)`, exists and is independent of the initial distribution of `X(0)`. -/
theorem asymptotic_variance_initial (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible)
    (hπ : MarkovChain.IsStationary P π) (f : S → ℝ) :
    ∃ v : ℝ, 0 ≤ v ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
      (μ : S → ℝ) (X : ℕ → Ω → S), IsMarkovChain Pr μ P X →
        Tendsto (fun N : ℕ ↦ N * Var[timeMean (fun t ω ↦ f (X t ω)) N; Pr]) atTop (𝓝 v) := by
  obtain ⟨v, hv⟩ := External.Chung1960.tendstoInDistribution_timeMean.{u} hP hirr hπ f
  exact ⟨v, v.2, fun Ω _ Pr _ μ X hX ↦ (hv Ω Pr μ X hX).2⟩

end Chain

end Hastings1970
