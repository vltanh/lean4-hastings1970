module

public import Hastings1970.DependentSamples.GeneralStates
public import Mathlib.Probability.Distributions.Poisson.Basic

/-! # Section 2.3: elementary examples

Example 1 samples from the Poisson distribution, on the infinite set of states `0, 1, …`, and
Example 2 from the standard normal distribution, both with a symmetric `Q`. The paper uses
Metropolis's method in Example 2; in Example 1 it gives `Q` only, and Metropolis's choice of `s_ij`
is made here. -/

@[expose] public section

namespace Hastings1970

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Nat

section Poisson

/-- The transition matrix `Q` of Example 1: `q_ij = 1/2` for `j = i - 1, i + 1` and `i ≠ 0`, and
`q_00 = q_01 = 1/2`. -/
noncomputable def poissonProposal (i j : ℕ) : ℝ≥0∞ :=
  if j = i + 1 ∨ i = j + 1 ∨ (i = 0 ∧ j = 0) then 1 / 2 else 0

/-- The Poisson probabilities `π_i = λ^i e^{-λ} / i!`. -/
noncomputable def poissonDensity (l : ℝ≥0) (i : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((l : ℝ) ^ i * Real.exp (-l) / i !)

/-- The Markov chain of Example 1: Metropolis's method for the Poisson distribution and the
proposals `Q`. -/
noncomputable def poissonChain (l : ℝ≥0) : Kernel ℕ ℕ :=
  completeKernel (acceptedMoves Measure.count poissonProposal
    (metropolisAcceptance (poissonDensity l) poissonProposal))

/-- **Example 1, the matrix `Q`** (`2.3:poisson-proposal`), p. 101: `Q` is a symmetric transition
matrix. -/
theorem poissonProposal_symm_sum (i j : ℕ) :
    poissonProposal i j = poissonProposal j i ∧ ∑' k, poissonProposal i k = 1 := by
  have hhalf : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := ENNReal.add_halves 1
  constructor
  · unfold poissonProposal
    congr 1
    exact propext (by omega)
  · rcases i with _ | i
    · rw [tsum_eq_sum (s := {0, 1}) fun k hk ↦ ?_, Finset.sum_pair zero_ne_one]
      · simpa [poissonProposal] using hhalf
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        exact ite_eq_right (by omega)
    · rw [tsum_eq_sum (s := {i, i + 2}) fun k hk ↦ ?_, Finset.sum_pair (by omega)]
      · simpa [poissonProposal] using hhalf
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        exact ite_eq_right (by omega)

private theorem poissonDensity_pos {l : ℝ≥0} (hl : 0 < l) (i : ℕ) : 0 < poissonDensity l i :=
  ENNReal.ofReal_pos.2 (by positivity)

/-- **Example 1, the ratios** (`2.3:poisson-ratios`), p. 101: `π_{i+1} / π_i = λ / (i + 1)` and
`π_{i-1} / π_i = i / λ`. -/
theorem poisson_ratios {l : ℝ≥0} (hl : 0 < l) (i : ℕ) :
    poissonDensity l (i + 1) / poissonDensity l i = l / (i + 1) ∧
      (1 ≤ i → poissonDensity l (i - 1) / poissonDensity l i = i / l) := by
  have h (i : ℕ) : poissonDensity l (i + 1) / poissonDensity l i = l / (i + 1) := by
    have h1 : (0 : ℝ) < l ^ i * Real.exp (-l) / i ! := by positivity
    have h2 : (l : ℝ) ^ (i + 1) * Real.exp (-l) / (i + 1)! / (l ^ i * Real.exp (-l) / i !) =
        l / (i + 1 : ℕ) := by
      rw [Nat.factorial_succ]
      push_cast
      field_simp
      ring
    rw [poissonDensity, poissonDensity, ← ENNReal.ofReal_div_of_pos h1, h2,
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast]
    push_cast
    rfl
  refine ⟨h i, fun hi ↦ ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have h0 : poissonDensity l i ≠ 0 := (poissonDensity_pos hl i).ne'
  have htop : poissonDensity l i ≠ ∞ := ENNReal.ofReal_ne_top
  rw [Nat.add_sub_cancel, ← ENNReal.inv_div (.inl htop) (.inl h0), h i,
    ENNReal.inv_div (.inl (by finiteness)) (.inl (by positivity))]
  push_cast
  rfl

private theorem withDensity_poissonDensity (l : ℝ≥0) :
    Measure.count.withDensity (poissonDensity l) = poissonMeasure l := by
  refine Measure.ext_of_singleton fun i ↦ ?_
  rw [withDensity_apply _ (.singleton i), lintegral_singleton, Measure.count_singleton, mul_one,
    poissonMeasure_singleton, poissonDensity, mul_comm (Real.exp _)]

/-- Metropolis's method for the Poisson distribution and the symmetric proposals `Q`. -/
private theorem poissonChain_metropolis (l : ℝ≥0) :
    IsMarkovKernel (poissonChain l) ∧ (poissonChain l).IsReversible (poissonMeasure l) ∧
      (poissonChain l).Invariant (poissonMeasure l) := by
  rw [← withDensity_poissonDensity]
  refine density_metropolis .of_discrete (fun _ ↦ ENNReal.ofReal_ne_top) .of_discrete
    (fun i j ↦ ?_) fun i ↦ ?_
  · unfold poissonProposal
    split_ifs <;> finiteness
  · rw [lintegral_count]
    exact (poissonProposal_symm_sum i i).2

/-- The probability of a transition from `i` into a set that does not contain `i`. -/
private theorem poissonChain_apply (l : ℝ≥0) {i : ℕ} {B : Set ℕ} (hi : i ∉ B) :
    poissonChain l i B = ∫⁻ j in B, poissonProposal i j *
      metropolisAcceptance (poissonDensity l) poissonProposal i j ∂Measure.count := by
  have : IsFiniteKernel (acceptedMoves Measure.count poissonProposal
      (metropolisAcceptance (poissonDensity l) poissonProposal)) := by
    refine ⟨1, ENNReal.one_lt_top, fun i ↦ ?_⟩
    rw [acceptedMoves_apply .of_discrete, setLIntegral_univ, ← (poissonProposal_symm_sum i i).2,
      ← lintegral_count]
    exact lintegral_mono fun j ↦ mul_le_of_le_one_right' (min_le_left _ _)
  rw [poissonChain, completeKernel_apply _ .of_discrete, Set.indicator_of_notMem hi, add_zero,
    acceptedMoves_apply .of_discrete]

/-- A transition from `i` to `j ≠ i` that `Q` proposes has probability
`(1/2) min(1, π_j / π_i)`. -/
private theorem poissonChain_singleton (l : ℝ≥0) {i j : ℕ} (hij : j = i + 1 ∨ i = j + 1) :
    poissonChain l i {j} = 1 / 2 * min 1 (poissonDensity l j / poissonDensity l i) := by
  have h1 : poissonProposal i j = 1 / 2 := ite_eq_left (by omega)
  have h2 : poissonProposal j i = 1 / 2 := ite_eq_left (by omega)
  rw [poissonChain_apply l (by simp; omega), lintegral_singleton, Measure.count_singleton, mul_one,
    metropolisAcceptance, h1, h2, ENNReal.mul_div_mul_right _ _ (by simp) (by simp)]

private theorem poissonChain_succ {l : ℝ≥0} (hl : 0 < l) (i : ℕ) :
    poissonChain l i {i + 1} = 1 / 2 * min 1 ((l : ℝ≥0∞) / (i + 1)) := by
  rw [poissonChain_singleton l (.inl rfl), (poisson_ratios hl i).1]

private theorem poissonChain_pred {l : ℝ≥0} (hl : 0 < l) (i : ℕ) (hi : 1 ≤ i) :
    poissonChain l i {i - 1} = 1 / 2 * min 1 ((i : ℝ≥0∞) / l) := by
  rw [poissonChain_singleton l (by omega), (poisson_ratios hl i).2 hi]

private theorem poissonChain_singleton_pos {l : ℝ≥0} (hl : 0 < l) {i j : ℕ}
    (hij : j = i + 1 ∨ i = j + 1) : 0 < poissonChain l i {j} := by
  have hj := poissonDensity_pos hl j
  have hi : poissonDensity l i ≠ ∞ := ENNReal.ofReal_ne_top
  rw [poissonChain_singleton l hij]
  exact ENNReal.mul_pos (by simp) (lt_min one_pos (ENNReal.div_pos hj.ne' hi)).ne'

/-- Every state is reached from every other by steps of `1` or of `-1`. -/
private theorem poissonChain_reach {l : ℝ≥0} (hl : 0 < l) (i j : ℕ) :
    ∃ n : ℕ, 0 < (poissonChain l ^ n) i {j} := by
  have hstep {i j k : ℕ} (h : ∃ n : ℕ, 0 < (poissonChain l ^ n) i {j})
      (hjk : k = j + 1 ∨ j = k + 1) : ∃ n : ℕ, 0 < (poissonChain l ^ n) i {k} := by
    obtain ⟨n, hn⟩ := h
    refine ⟨n + 1, ?_⟩
    rw [Kernel.pow_succ_apply_eq_lintegral _ _ _ (.singleton k)]
    calc 0 < poissonChain l j {k} * (poissonChain l ^ n) i {j} :=
          ENNReal.mul_pos (poissonChain_singleton_pos hl hjk).ne' hn.ne'
      _ = ∫⁻ b in {j}, poissonChain l b {k} ∂(poissonChain l ^ n) i := by
          rw [lintegral_singleton]
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have h0 : ∃ n : ℕ, 0 < (poissonChain l ^ n) i {i} := by
    refine ⟨0, ?_⟩
    rw [pow_zero]
    change 0 < Kernel.id i {i}
    simp [Kernel.id_apply]
  rcases le_total i j with hij | hij
  · induction j, hij using Nat.le_induction with
    | base => exact h0
    | succ j _ ih => exact hstep ih (.inl rfl)
  · induction hij using Nat.decreasingInduction with
    | self => exact h0
    | of_succ j _ ih => exact hstep ih (.inr rfl)

/-- From `i`, the chain moves only to states at distance at most one. -/
private theorem poissonChain_inter (l : ℝ≥0) (i : ℕ) (B : Set ℕ) :
    poissonChain l i B = poissonChain l i (B ∩ {j | j ≤ i + 1 ∧ i ≤ j + 1}) := by
  refine (measure_inter_conull ?_).symm
  rw [poissonChain_apply l (by simp)]
  refine (setLIntegral_congr_fun .of_discrete fun j hj ↦ ?_).trans lintegral_zero
  have : poissonProposal i j = 0 := by
    refine ite_eq_right ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hj
    omega
  simp [this]

/-- **The balance across a cut**: for an invariant probability distribution `ν`, the flow from
`{0, …, i}` to `{i + 1, …}` is the flow in the other direction. -/
private theorem poissonChain_cut {l : ℝ≥0} {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (h : (poissonChain l).Invariant ν) (i : ℕ) :
    ν {i} * poissonChain l i {i + 1} = ν {i + 1} * poissonChain l (i + 1) {i} := by
  have hK := (poissonChain_metropolis l).1
  have key (x : ℕ) : poissonChain l x (Set.Iic i) +
      ({i} : Set ℕ).indicator (fun x ↦ poissonChain l x {i + 1}) x =
      (Set.Iic i).indicator 1 x +
        ({i + 1} : Set ℕ).indicator (fun x ↦ poissonChain l x {i}) x := by
    have hone : poissonChain l x (Set.Iic i) + poissonChain l x (Set.Ioi i) = 1 := by
      rw [← Set.compl_Iic, prob_add_prob_compl .of_discrete]
    rcases lt_trichotomy x i with hx | rfl | hx
    · have h1 : Set.Ioi i ∩ {j | j ≤ x + 1 ∧ x ≤ j + 1} = ∅ := by
        ext j
        simp
        omega
      rw [poissonChain_inter l x (Set.Ioi i), h1, measure_empty, add_zero] at hone
      rw [hone]
      simp [hx.ne, hx.le, (hx.trans (Nat.lt_succ_self i)).ne]
    · have h1 : Set.Ioi x ∩ {j | j ≤ x + 1 ∧ x ≤ j + 1} = {x + 1} := by
        ext j
        simp
        omega
      rw [poissonChain_inter l x (Set.Ioi x), h1] at hone
      simpa using hone
    · rcases (Nat.succ_le_iff.2 hx).eq_or_lt with rfl | hx'
      · have h1 : Set.Iic i ∩ {j | j ≤ i.succ + 1 ∧ i.succ ≤ j + 1} = {i} := by
          ext j
          simp
          omega
        rw [poissonChain_inter l _ (Set.Iic i), h1]
        simp
      · have h1 : Set.Iic i ∩ {j | j ≤ x + 1 ∧ x ≤ j + 1} = ∅ := by
          ext j
          simp
          omega
        rw [poissonChain_inter l _ (Set.Iic i), h1]
        have : x ≠ i + 1 := by omega
        simp [hx.ne', hx, this]
  have hint := lintegral_congr (μ := ν) key
  rw [lintegral_add_left .of_discrete, lintegral_add_left .of_discrete,
    lintegral_indicator .of_discrete, lintegral_indicator .of_discrete,
    lintegral_indicator .of_discrete, lintegral_singleton, lintegral_singleton,
    ← Measure.bind_apply .of_discrete (Kernel.aemeasurable _), h.def] at hint
  simp only [Pi.one_apply, setLIntegral_one] at hint
  rw [mul_comm, mul_comm (ν {i + 1})]
  exact (ENNReal.add_right_inj (measure_ne_top _ _)).1 hint

/-- The balance across the cuts determines `ν` up to a constant, so the Poisson distribution is the
only invariant probability distribution. -/
private theorem eq_poissonMeasure_of_invariant {l : ℝ≥0} (hl : 0 < l) {ν : Measure ℕ}
    [IsProbabilityMeasure ν] (h : (poissonChain l).Invariant ν) : ν = poissonMeasure l := by
  obtain ⟨hK, -, hinv⟩ := poissonChain_metropolis l
  have hprop (i : ℕ) : ν {i} * poissonMeasure l {0} = ν {0} * poissonMeasure l {i} := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have h0 : poissonChain l (i + 1) {i} ≠ 0 := (poissonChain_singleton_pos hl (.inr rfl)).ne'
      refine (ENNReal.mul_left_inj h0 (measure_ne_top _ _)).1 ?_
      calc ν {i + 1} * poissonMeasure l {0} * poissonChain l (i + 1) {i}
          = ν {i + 1} * poissonChain l (i + 1) {i} * poissonMeasure l {0} := by ring
        _ = ν {i} * poissonMeasure l {0} * poissonChain l i {i + 1} := by
            rw [← poissonChain_cut h i]
            ring
        _ = ν {0} * (poissonMeasure l {i} * poissonChain l i {i + 1}) := by
            rw [ih]
            ring
        _ = ν {0} * poissonMeasure l {i + 1} * poissonChain l (i + 1) {i} := by
            rw [poissonChain_cut hinv i]
            ring
  have hsum (ρ : Measure ℕ) [IsProbabilityMeasure ρ] : ∑' i, ρ {i} = 1 := by
    simpa using Measure.tsum_indicator_apply_singleton ρ Set.univ .univ
  have h0 : poissonMeasure l {0} = ν {0} := by
    have := congrArg (fun f : ℕ → ℝ≥0∞ ↦ ∑' i, f i) (funext hprop)
    simpa only [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, hsum, one_mul, mul_one] using this
  have hpos : poissonMeasure l {0} ≠ 0 := by
    rw [← withDensity_poissonDensity, withDensity_apply _ (.singleton 0), lintegral_singleton,
      Measure.count_singleton, mul_one]
    exact (poissonDensity_pos hl 0).ne'
  refine Measure.ext_of_singleton fun i ↦ ?_
  refine (ENNReal.mul_left_inj hpos (measure_ne_top _ _)).1 ?_
  rw [hprop i, ← h0, mul_comm]

/-- **Example 1** (`2.3:poisson`), p. 101: the chain moves from `i` to `i + 1` with probability
`(1/2) min(1, λ / (i + 1))` and from `i ≥ 1` to `i - 1` with probability `(1/2) min(1, i / λ)`; it
is irreducible, and the Poisson distribution is its unique stationary distribution.

Departure from the paper: the paper gives `Q` and the ratios `π_{i+1} / π_i` and `π_{i-1} / π_i`,
and does not say which `s_ij` is used. Metropolis's choice is made here. -/
theorem example1 {l : ℝ≥0} (hl : 0 < l) :
    IsMarkovKernel (poissonChain l) ∧
      (∀ i : ℕ, poissonChain l i {i + 1} = 1 / 2 * min 1 ((l : ℝ≥0∞) / (i + 1))) ∧
      (∀ i : ℕ, 1 ≤ i → poissonChain l i {i - 1} = 1 / 2 * min 1 ((i : ℝ≥0∞) / l)) ∧
      (∀ i j : ℕ, ∃ n : ℕ, 0 < (poissonChain l ^ n) i {j}) ∧
      (poissonChain l).Invariant (poissonMeasure l) ∧
      ∀ ν : Measure ℕ, IsProbabilityMeasure ν → (poissonChain l).Invariant ν →
        ν = poissonMeasure l := by
  obtain ⟨hK, -, hinv⟩ := poissonChain_metropolis l
  have hup := poissonChain_succ hl
  have hdown := poissonChain_pred hl
  exact ⟨hK, hup, hdown, poissonChain_reach hl, hinv, fun ν hν h ↦
    eq_poissonMeasure_of_invariant hl h⟩

end Poisson

section Normal

/-- The proposal density of Example 2: `X'(t)` is uniformly distributed on the interval
`[ε X(t) - Δ, ε X(t) + Δ]`. -/
noncomputable def normalProposal (ε Δ x x' : ℝ) : ℝ≥0∞ :=
  if x' ∈ Set.Icc (ε * x - Δ) (ε * x + Δ) then ENNReal.ofReal (1 / (2 * Δ)) else 0

/-- The test ratio of Example 2: `β = exp(½ [X² - X'²])`. -/
noncomputable def normalRatio (x x' : ℝ) : ℝ := Real.exp ((x ^ 2 - x' ^ 2) / 2)

/-- The Markov process of Example 2: if `β ≥ 1` the new state is `X'`; if `β < 1` it is `X'` with
probability `β` and `X` with probability `1 - β`. -/
noncomputable def normalProcess (ε Δ : ℝ) : Kernel ℝ ℝ :=
  completeKernel (acceptedMoves volume (normalProposal ε Δ)
    fun x x' ↦ if 1 ≤ normalRatio x x' then 1 else ENNReal.ofReal (normalRatio x x'))

/-- **Example 2, the proposals** (`2.3:normal-proposal`), p. 101: both choices, `ε = 1` and
`ε = -1`, give probability densities, and both are symmetric. -/
theorem normalProposal_symm_lintegral {ε Δ : ℝ} (hε : ε = 1 ∨ ε = -1) (hΔ : 0 < Δ) (x x' : ℝ) :
    normalProposal ε Δ x x' = normalProposal ε Δ x' x ∧ ∫⁻ y, normalProposal ε Δ x y = 1 := by
  constructor
  · unfold normalProposal
    congr 1
    simp only [Set.mem_Icc, eq_iff_iff]
    rcases hε with rfl | rfl <;> constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · have h : normalProposal ε Δ x = (Set.Icc (ε * x - Δ) (ε * x + Δ)).indicator
        fun _ ↦ ENNReal.ofReal (1 / (2 * Δ)) := by
      funext y
      simp [normalProposal, Set.indicator_apply]
    rw [h, lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
    congr 1
    field_simp
    ring

/-- **Example 2, the test ratio** (`2.3:normal-ratio`), p. 101: `β` is the ratio of the normal
densities at `X'` and `X`, and comparing `X²` with `X'²` replaces comparing `β` with `1`: the
exponential is needed only when `X'² > X²`. -/
theorem normalRatio_eq (x x' : ℝ) :
    normalRatio x x' = gaussianPDFReal 0 1 x' / gaussianPDFReal 0 1 x ∧
      (1 ≤ normalRatio x x' ↔ x' ^ 2 ≤ x ^ 2) := by
  constructor
  · rw [gaussianPDFReal, gaussianPDFReal, mul_div_mul_left _ _ (by positivity), ← Real.exp_sub,
      normalRatio]
    congr 1
    simp
    ring
  · rw [normalRatio, Real.one_le_exp_iff]
    constructor <;> intro h <;> linarith

/-- **Example 2** (`2.3:normal`), p. 101: with either choice of `Q`, the process is a Markov process
that satisfies the reversibility condition with respect to the standard normal distribution, which
is stationary for it. -/
theorem example2 {ε Δ : ℝ} (hε : ε = 1 ∨ ε = -1) (hΔ : 0 < Δ) :
    IsMarkovKernel (normalProcess ε Δ) ∧ (normalProcess ε Δ).IsReversible (gaussianReal 0 1) ∧
      (normalProcess ε Δ).Invariant (gaussianReal 0 1) := by
  have hq : Measurable (Function.uncurry (normalProposal ε Δ)) := by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_le (by fun_prop) (by fun_prop)).inter
      (measurableSet_le (by fun_prop) (by fun_prop))
  have hq' (x x' : ℝ) : normalProposal ε Δ x x' ≠ ∞ := by
    unfold normalProposal
    split_ifs <;> finiteness
  have h : normalProcess ε Δ = completeKernel (acceptedMoves volume (normalProposal ε Δ)
      (metropolisAcceptance (gaussianPDF 0 1) (normalProposal ε Δ))) := by
    unfold normalProcess acceptedMoves
    congr 2
    funext x x'
    rcases eq_or_ne (normalProposal ε Δ x x') 0 with h0 | h0
    · rw [h0, zero_mul, zero_mul]
    congr 1
    have hx : 0 < gaussianPDFReal 0 1 x := gaussianPDFReal_pos _ _ _ one_ne_zero
    rw [metropolisAcceptance, ← (normalProposal_symm_lintegral hε hΔ x x').1,
      ENNReal.mul_div_mul_right _ _ h0 (hq' x x'), gaussianPDF, gaussianPDF,
      ← ENNReal.ofReal_div_of_pos hx, ← (normalRatio_eq x x').1]
    change (if 1 ≤ normalRatio x x' then 1 else ENNReal.ofReal (normalRatio x x')) = _
    split_ifs with h1
    · rw [min_eq_left (ENNReal.one_le_ofReal.2 h1)]
    · rw [min_eq_right (ENNReal.ofReal_le_one.2 (not_le.1 h1).le)]
  rw [h, gaussianReal_of_var_ne_zero 0 one_ne_zero]
  exact density_metropolis (measurable_gaussianPDF 0 1) (fun _ ↦ gaussianPDF_ne_top) hq hq'
    fun x ↦ (normalProposal_symm_lintegral hε hΔ x x).2

/-- **Example 2, independent observations** (`2.3:independent`), p. 101: the standard deviation of
the mean of `1000` independent observations of the standard normal distribution is `1 / √1000`,
between `0.0316` and `0.0317`.

Departure from the paper, in the last decimal: the paper prints `0.031`, and `1 / √1000`, rounded to
three decimals, is `0.032`. -/
theorem independent_observations {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsProbabilityMeasure Pr] {Z : ℕ → Ω → ℝ} (hZ : ∀ t, HasLaw (Z t) (gaussianReal 0 1) Pr)
    (hind : iIndepFun Z Pr) :
    √(Var[timeMean Z 1000; Pr]) = 1 / √1000 ∧ (0.0316 : ℝ) < 1 / √1000 ∧
      1 / √1000 < (0.0317 : ℝ) := by
  have hL (t : ℕ) : MemLp (Z t) 2 Pr := (hZ t).memLp (memLp_id_gaussianReal 2)
  have hV (t : ℕ) : Var[Z t; Pr] = 1 := by
    rw [(hZ t).variance_eq, variance_id_gaussianReal, NNReal.coe_one]
  have hvar : Var[timeMean Z 1000; Pr] = 1 / 1000 := by
    have h : timeMean Z 1000 = fun ω ↦ (1 / 1000 : ℝ) * (∑ t ∈ Finset.Icc 1 1000, Z t) ω := by
      funext ω
      rw [timeMean, Finset.sum_apply]
      push_cast
      ring
    rw [h, variance_const_mul, IndepFun.variance_sum (fun t _ ↦ hL t)
      fun i _ j _ hij ↦ hind.indepFun hij]
    simp only [hV, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    norm_num
  have hs : 1 / √1000 = √(1 / 1000 : ℝ) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  rw [hvar, hs]
  refine ⟨rfl, ?_, ?_⟩
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

end Normal

end Hastings1970
