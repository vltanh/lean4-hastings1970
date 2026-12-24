module

public import Hastings1970.Introduction

/-! # Section 2.6: assessment of the error

The effect of errors in the one-dimensional distributions of a factorization, and of a sample that
misses the region that contributes most to an integral. -/

@[expose] public section

namespace Hastings1970

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- **Errors in the factors** (`2.6:factors`), p. 104: when, in sampling from each of the
one-dimensional distributions `p_i(x_i)` in turn, the distribution actually sampled is
`p_i(x_i) (1 + y_i)`, `y_i` a function of `x_1, …, x_i`, the samples come from the distribution
`p(x) ∏ᵢ (1 + y_i)`. The hypotheses are that `1 + y_i ≥ 0` and that each `p_i (1 + y_i)` is a
density. -/
theorem factor_errors (μ : Measure X) [SigmaFinite μ] {p : (i : ℕ) → (Fin i → X) → X → ℝ≥0∞}
    (hp : ∀ i, Measurable (Function.uncurry (p i))) {y : (i : ℕ) → (Fin i → X) → X → ℝ}
    (hy : ∀ i, Measurable (Function.uncurry (y i))) (hy1 : ∀ i x z, -1 ≤ y i x z)
    (h1 : ∀ i x, ∫⁻ z, p i x z * ENNReal.ofReal (1 + y i x z) ∂μ = 1) (n : ℕ) :
    sequentialLaw μ (fun i x z ↦ p i x z * ENNReal.ofReal (1 + y i x z)) n =
      (Measure.pi fun _ : Fin n ↦ μ).withDensity fun x ↦
        (∏ i : Fin n, p i (fun j ↦ x (j.castLE i.isLt.le)) (x i)) *
          ENNReal.ofReal (∏ i : Fin n, (1 + y i (fun j ↦ x (j.castLE i.isLt.le)) (x i))) := by
  have hm (i : ℕ) : Measurable (Function.uncurry fun x z ↦
      p i x z * ENNReal.ofReal (1 + y i x z)) :=
    (hp i).mul (measurable_const.add (hy i)).ennreal_ofReal
  rw [(factorization μ hm h1 n).2]
  congr 1
  funext x
  rw [prod_mul_distrib, ENNReal.ofReal_prod_of_nonneg fun i _ ↦ ?_]
  linarith [hy1 i (fun j ↦ x (j.castLE i.isLt.le)) (x i)]

/-- The factors of the density of a realization: the initial density and the transition densities.
-/
private theorem measurable_factor {a : X → ℝ≥0∞} (ha : Measurable a) {r : X → X → ℝ≥0∞}
    (hr : Measurable (Function.uncurry r)) (i : ℕ) :
    Measurable (Function.uncurry fun (x : Fin i → X) z ↦
      if h : i = 0 then a z else r (x ⟨i - 1, by omega⟩) z) := by
  rcases i with _ | i
  · exact ha.comp measurable_snd
  · have hlast : Measurable fun z : (Fin (i + 1) → X) × X ↦ z.1 (Fin.last i) :=
      (measurable_pi_apply _).comp measurable_fst
    exact hr.comp (hlast.prodMk measurable_snd)

/-- **A realization as a single sample** (`2.6:realization`), p. 104: a realization `x_0, …, x_N` of
a Markov process with initial density `a` and transition density `r(x, x')`, on a space of dimension
`d`, is a single sample from a distribution of dimension `(N + 1)d` (the paper has "a single
realization of length `N`" and the dimension `Nd`), whose factors are the steps of the process: its
density is `a(x_0) r(x_0, x_1) ⋯ r(x_{N-1}, x_N)`. A process that keeps its state with positive
probability has a transition density only with respect to a measure with atoms, such as the counting
measure on a finite set of states. -/
theorem realization_density (μ : Measure X) [SigmaFinite μ] {a : X → ℝ≥0∞} (ha : Measurable a)
    (ha1 : ∫⁻ z, a z ∂μ = 1) {r : X → X → ℝ≥0∞} (hr : Measurable (Function.uncurry r))
    (hr1 : ∀ x, ∫⁻ z, r x z ∂μ = 1) (N : ℕ) :
    sequentialLaw μ (fun i x z ↦ if h : i = 0 then a z else r (x ⟨i - 1, by omega⟩) z) (N + 1) =
      (Measure.pi fun _ : Fin (N + 1) ↦ μ).withDensity fun x ↦
        a (x 0) * ∏ t : Fin N, r (x t.castSucc) (x t.succ) := by
  have h1 (i : ℕ) (x : Fin i → X) :
      ∫⁻ z, (if h : i = 0 then a z else r (x ⟨i - 1, by omega⟩) z) ∂μ = 1 := by
    rcases i with _ | i
    · exact ha1
    · exact hr1 _
  rw [(factorization μ (measurable_factor ha hr) h1 (N + 1)).2]
  congr 1
  funext x
  rw [Fin.prod_univ_succ]
  rfl

/-- **Errors in the steps of a Markov process** (`2.6:realization-errors`), p. 104: the analysis of
`2.6:factors` for a realization `x_0, …, x_N` as a single sample. When the initial state is sampled
from `a(x_0) (1 + y_0)` and the step at the time `t` from `r(x_{t-1}, x_t) (1 + y_t)`, `y_t` a
function of `x_0, …, x_t`, the realization has the density
`a(x_0) r(x_0, x_1) ⋯ r(x_{N-1}, x_N) ∏_t (1 + y_t)`. As in `2.6:factors`, the hypotheses are that
`1 + y_t ≥ 0` and that each factor with its error is a density, and as in `2.6:realization`, a
process that keeps its state has transition densities with respect to a measure with atoms. -/
theorem realization_errors (μ : Measure X) [SigmaFinite μ] {a : X → ℝ≥0∞} (ha : Measurable a)
    {r : X → X → ℝ≥0∞} (hr : Measurable (Function.uncurry r)) {y : (i : ℕ) → (Fin i → X) → X → ℝ}
    (hy : ∀ i, Measurable (Function.uncurry (y i))) (hy1 : ∀ i x z, -1 ≤ y i x z)
    (h1 : ∀ i (x : Fin i → X), ∫⁻ z, (if h : i = 0 then a z else r (x ⟨i - 1, by omega⟩) z) *
      ENNReal.ofReal (1 + y i x z) ∂μ = 1) (N : ℕ) :
    sequentialLaw μ (fun i x z ↦ (if h : i = 0 then a z else r (x ⟨i - 1, by omega⟩) z) *
        ENNReal.ofReal (1 + y i x z)) (N + 1) =
      (Measure.pi fun _ : Fin (N + 1) ↦ μ).withDensity fun x ↦
        a (x 0) * (∏ t : Fin N, r (x t.castSucc) (x t.succ)) *
          ENNReal.ofReal (∏ t : Fin (N + 1), (1 + y t (fun j ↦ x (j.castLE t.isLt.le)) (x t))) := by
  rw [factor_errors μ (measurable_factor ha hr) hy hy1 h1 (N + 1)]
  congr 1
  funext x
  rw [Fin.prod_univ_succ]
  rfl

/-- **A realization of a finite chain** (`2.6:realization-chain`), p. 104: a realization
`x_0, …, x_N` of a Markov chain on a finite set of states is a single sample from the distribution
whose factors are the initial distribution and the transition probabilities `p(x_{t-1}, x_t)`. -/
theorem realization_chain {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsProbabilityMeasure Pr] {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S) {μ : S → ℝ}
    {X : ℕ → Ω → S} (hX : IsMarkovChain Pr μ P X) (N : ℕ) :
    Pr.map (fun ω (t : Fin (N + 1)) ↦ X t ω) =
      sequentialLaw Measure.count (fun i x z ↦ if h : i = 0 then ENNReal.ofReal (μ z)
        else ENNReal.ofReal (P (x ⟨i - 1, by omega⟩) z)) (N + 1) := by
  have hP0 (i j : S) : 0 ≤ P i j := Matrix.nonneg_of_mem_rowStochastic hP
  have h0 (i : S) : Pr (X 0 ⁻¹' {i}) = ENNReal.ofReal (μ i) := by
    have : X 0 ⁻¹' {i} = {ω | ∀ t : Fin (0 + 1), X t ω = i} := by
      ext ω
      simp
    simpa [this] using hX.path 0 fun _ ↦ i
  have hμ1 : ∫⁻ z, ENNReal.ofReal (μ z) ∂Measure.count = 1 := by
    rw [lintegral_count, tsum_fintype]
    simp_rw [← h0]
    rw [sum_measure_preimage_singleton univ fun j _ ↦ hX.measurable 0 (.singleton j), coe_univ,
      Set.preimage_univ, measure_univ]
  have hP1 (i : S) : ∫⁻ z, ENNReal.ofReal (P i z) ∂Measure.count = 1 := by
    rw [lintegral_count, tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hP0 i j,
      Matrix.sum_row_of_mem_rowStochastic hP, ENNReal.ofReal_one]
  rw [realization_density Measure.count .of_discrete hμ1 (r := fun x z ↦ ENNReal.ofReal (P x z))
    .of_discrete hP1 N]
  refine Measure.ext_of_singleton fun x ↦ ?_
  have hXm : Measurable fun ω (t : Fin (N + 1)) ↦ X t ω := .of_eval fun t ↦ hX.measurable t
  have hset : (fun ω (t : Fin (N + 1)) ↦ X t ω) ⁻¹' {x} =
      {ω | ∀ t : Fin (N + 1), X t ω = x t} := by
    ext ω
    simp [funext_iff]
  rw [Measure.map_apply hXm (.singleton x), hset, hX.path N x, withDensity_apply _ (.singleton x),
    lintegral_singleton, Measure.pi_singleton, ENNReal.ofReal_mul' (prod_nonneg fun t _ ↦ hP0 _ _),
    ENNReal.ofReal_prod_of_nonneg fun t _ ↦ hP0 _ _]
  simp

/-- **A missed region** (`2.6:missed`), p. 104: with probability `(1 - ε)^N`, `ε` the probability of
the region, no observation falls in it, and then neither the estimate nor the deviations from it
depend on the values of `f` there. -/
theorem missed_region {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    {ν : Measure X} [IsProbabilityMeasure ν] {A : Set X} (hA : MeasurableSet A) {x : ℕ → Ω → X}
    (hx : ∀ i, HasLaw (x i) ν Pr) (hind : iIndepFun x Pr) (N : ℕ) :
    Pr.real {ω | ∀ i ∈ Icc 1 N, x i ω ∉ A} = (1 - ν.real A) ^ N ∧
      ∀ f g : X → ℝ, (∀ z ∉ A, f z = g z) → ∀ ω, (∀ i ∈ Icc 1 N, x i ω ∉ A) →
        timeMean (fun i ω ↦ f (x i ω)) N ω = timeMean (fun i ω ↦ g (x i ω)) N ω ∧
        ∑ i ∈ Icc 1 N, (f (x i ω) - timeMean (fun i ω ↦ f (x i ω)) N ω) ^ 2 =
          ∑ i ∈ Icc 1 N, (g (x i ω) - timeMean (fun i ω ↦ g (x i ω)) N ω) ^ 2 := by
  constructor
  · have hset : {ω | ∀ i ∈ Icc 1 N, x i ω ∉ A} = ⋂ i ∈ Icc 1 N, x i ⁻¹' Aᶜ := by
      ext ω
      simp
    have hlaw (i : ℕ) : Pr (x i ⁻¹' Aᶜ) = ν Aᶜ := by
      rw [← (hx i).map_eq, Measure.map_apply_of_aemeasurable (hx i).aemeasurable hA.compl]
    rw [hset, measureReal_def, hind.measure_inter_preimage_eq_mul _ fun _ _ ↦ hA.compl]
    simp only [hlaw, prod_const, Nat.card_Icc, Nat.add_sub_cancel, ENNReal.toReal_pow]
    rw [← measureReal_def, probReal_compl_eq_one_sub hA]
  · intro f g hfg ω hω
    have h : timeMean (fun i ω ↦ f (x i ω)) N ω = timeMean (fun i ω ↦ g (x i ω)) N ω := by
      simp only [timeMean]
      rw [sum_congr rfl fun i hi ↦ hfg _ (hω i hi)]
    exact ⟨h, by rw [h, sum_congr rfl fun i hi ↦ by rw [hfg _ (hω i hi)]]⟩

end Hastings1970
