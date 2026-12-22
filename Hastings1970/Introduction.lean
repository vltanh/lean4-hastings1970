module

public import Hastings1970.Defs
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Composition.WithDensity
public import Mathlib.Probability.StrongLaw

/-! # Section 1: introduction

General methods for sampling from a distribution with density `p`, or for estimating expectations
`J = ∫ f(x) p(x) dx = E_p(f)` with respect to it, from independent samples. -/

@[expose] public section

namespace Hastings1970

open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

section Factorization

variable {X : Type*} [MeasurableSpace X]

/-- The distribution of `(x_1, …, x_n)` when the co-ordinates are sampled in turn, `x_{i+1}` from
the density `p_i(x_1, …, x_i; ·)` with respect to `μ`. -/
noncomputable def sequentialLaw (μ : Measure X) [SFinite μ]
    (p : (i : ℕ) → (Fin i → X) → X → ℝ≥0∞) : (n : ℕ) → Measure (Fin n → X)
  | 0 => Measure.dirac default
  | n + 1 => ((sequentialLaw μ p n) ⊗ₘ (Kernel.withDensity (Kernel.const _ μ) (p n))).map
      fun z ↦ (Fin.snoc z.1 z.2 : Fin (n + 1) → X)

/-- Appending the last co-ordinate carries the product of `μ^n` and `μ` to `μ^(n + 1)`. -/
private theorem measurePreserving_snoc (μ : Measure X) [SigmaFinite μ] (n : ℕ) :
    MeasurePreserving (fun z : (Fin n → X) × X ↦ (Fin.snoc z.1 z.2 : Fin (n + 1) → X))
      ((Measure.pi fun _ ↦ μ).prod μ) (Measure.pi fun _ ↦ μ) := by
  have h := ((measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) (Fin.last n)).symm _).comp
    (Measure.measurePreserving_swap (μ := Measure.pi fun _ : Fin n ↦ μ) (ν := μ))
  convert h using 1
  funext z
  exact (Fin.insertNth_last' z.2 z.1).symm

/-- The image of a measure with density `F ∘ f`. -/
private theorem map_withDensity_comp {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {ν : Measure Y} {f : Y → Z} (hf : Measurable f) {F : Z → ℝ≥0∞} (hF : Measurable F) :
    (ν.withDensity (F ∘ f)).map f = (ν.map f).withDensity F := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs,
    setLIntegral_map hs hF hf]
  rfl

/-- **Factorization** (`1:factorize`), p. 97: if the distribution is factorized into the product of
one-dimensional conditional distributions, sampling from each in turn gives a sample from the
distribution: `(x_1, …, x_n)` has the density `∏ᵢ p_i(x_i | x_1, …, x_{i-1})`. -/
theorem factorization (μ : Measure X) [SigmaFinite μ] {p : (i : ℕ) → (Fin i → X) → X → ℝ≥0∞}
    (hp : ∀ i, Measurable (Function.uncurry (p i))) (hp1 : ∀ i x, ∫⁻ z, p i x z ∂μ = 1) (n : ℕ) :
    IsProbabilityMeasure (sequentialLaw μ p n) ∧
      sequentialLaw μ p n = (Measure.pi fun _ : Fin n ↦ μ).withDensity fun x ↦
        ∏ i : Fin n, p i (fun j ↦ x (j.castLE i.isLt.le)) (x i) := by
  have hker (n : ℕ) : IsMarkovKernel ((Kernel.const (Fin n → X) μ).withDensity (p n)) := by
    refine ⟨fun x ↦ ⟨?_⟩⟩
    rw [Kernel.withDensity_apply' _ (hp n), setLIntegral_univ, Kernel.const_apply, hp1]
  have hF (n : ℕ) : Measurable fun x : Fin n → X ↦
      ∏ i : Fin n, p i (fun j ↦ x (j.castLE i.isLt.le)) (x i) := by
    refine Finset.measurable_prod _ fun i _ ↦ ?_
    exact (hp i).comp (.prodMk (Measurable.of_eval fun j ↦ measurable_pi_apply (j.castLE i.isLt.le))
      (measurable_pi_apply i))
  induction n with
  | zero =>
    refine ⟨by unfold sequentialLaw; infer_instance, ?_⟩
    rw [Measure.pi_of_empty _ default]
    simp [sequentialLaw]
  | succ n ih =>
    obtain ⟨hprob, ih⟩ := ih
    have hsnoc := measurePreserving_snoc μ n
    refine ⟨?_, ?_⟩
    · exact (Measure.isProbabilityMeasure_map_iff hsnoc.measurable.aemeasurable).2 inferInstance
    rw [sequentialLaw, ih, Measure.withDensity_compProd_withDensity (hF n) (hp n),
      Measure.compProd_const, ← hsnoc.map_eq, ← map_withDensity_comp hsnoc.measurable (hF (n + 1))]
    congr 2
    funext z
    rw [Function.comp_apply, Fin.prod_univ_castSucc]
    congr 1
    · refine prod_congr rfl fun i _ ↦ ?_
      rw [Fin.snoc_castSucc]
      congr 1
      funext j
      exact (Fin.snoc_castSucc (α := fun _ ↦ X) z.2 z.1 (j.castLE i.isLt.le)).symm
    · rw [Fin.snoc_last]
      congr 1
      funext j
      exact (Fin.snoc_castSucc (α := fun _ ↦ X) z.2 z.1 j).symm

end Factorization

section Independent

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {Ω : Type*} [MeasurableSpace Ω]
  {Pr : Measure Ω} [IsProbabilityMeasure Pr]

omit [IsProbabilityMeasure Pr] in
/-- For independent samples from `ν`, the mean of `g(x_i)` has the mean `∫ g dν` and tends to it, by
the strong law of large numbers. -/
private theorem mean_of_samples {ν : Measure X} {g : X → ℝ} (hg : Measurable g)
    (hint : Integrable g ν) {x : ℕ → Ω → X} (hx : ∀ i, HasLaw (x i) ν Pr) (hind : iIndepFun x Pr) :
    (∀ N, 0 < N → ∫ ω, timeMean (fun i ω ↦ g (x i ω)) N ω ∂Pr = ∫ x, g x ∂ν) ∧
      ∀ᵐ ω ∂Pr, Tendsto (fun N ↦ timeMean (fun i ω ↦ g (x i ω)) N ω) atTop (𝓝 (∫ x, g x ∂ν)) := by
  have hgi (i : ℕ) : Integrable (fun ω ↦ g (x i ω)) Pr := (hx i).integrable_comp hint
  have hmean (i : ℕ) : ∫ ω, g (x i ω) ∂Pr = ∫ x, g x ∂ν :=
    (hx i).integral_comp hg.aestronglyMeasurable
  constructor
  · intro N hN
    simp only [timeMean]
    rw [integral_div, integral_finsetSum _ fun i _ ↦ hgi i]
    simp only [hmean, sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
    field_simp
  · have hident (i : ℕ) : IdentDistrib (fun ω ↦ g (x (i + 1) ω)) (fun ω ↦ g (x (0 + 1) ω)) Pr Pr :=
      (IdentDistrib.mk (hx (i + 1)).aemeasurable (hx (0 + 1)).aemeasurable
        ((hx (i + 1)).map_eq.trans (hx (0 + 1)).map_eq.symm)).comp hg
    have hlaw := strong_law_ae_real (fun i ω ↦ g (x (i + 1) ω)) (hgi _)
      (fun i j hij ↦ (hind.indepFun (by simpa using hij)).comp hg hg) hident
    filter_upwards [hlaw] with ω hω
    rw [← hmean (0 + 1)]
    refine hω.congr fun N ↦ ?_
    rw [timeMean, range_eq_Ico, sum_Ico_add' (fun i ↦ g (x i ω)) 0 N 1]
    rfl

omit [IsProbabilityMeasure Pr] in
/-- **Independent samples** (`1:direct`), p. 97: for independent samples `x_1, …, x_N` from the
density `p`, the estimate `Ĵ_1 = ∑ f(x_i) / N` has the mean `J = ∫ f(x) p(x) dx` and tends to `J`
almost surely as `N → ∞`. -/
theorem direct_sampling {p f : X → ℝ} (hp : Measurable p) (hp0 : ∀ x, 0 ≤ p x) (hf : Measurable f)
    (hint : Integrable (fun x ↦ f x * p x) μ) {x : ℕ → Ω → X}
    (hx : ∀ i, HasLaw (x i) (μ.withDensity fun x ↦ ENNReal.ofReal (p x)) Pr)
    (hind : iIndepFun x Pr) :
    (∀ N, 0 < N → ∫ ω, timeMean (fun i ω ↦ f (x i ω)) N ω ∂Pr = ∫ x, f x * p x ∂μ) ∧
      ∀ᵐ ω ∂Pr, Tendsto (fun N ↦ timeMean (fun i ω ↦ f (x i ω)) N ω) atTop
        (𝓝 (∫ x, f x * p x ∂μ)) := by
  have hp' : Measurable fun x ↦ ENNReal.ofReal (p x) := hp.ennreal_ofReal
  have hlt : ∀ᵐ x ∂μ, ENNReal.ofReal (p x) < ∞ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have h (x : X) : (ENNReal.ofReal (p x)).toReal • f x = f x * p x := by
    rw [ENNReal.toReal_ofReal (hp0 x), smul_eq_mul, mul_comm]
  have hint' : Integrable f (μ.withDensity fun x ↦ ENNReal.ofReal (p x)) := by
    rw [integrable_withDensity_iff_integrable_smul' hp' hlt]
    simpa only [h] using hint
  have := mean_of_samples hf hint' hx hind
  rwa [integral_withDensity_eq_integral_toReal_smul hp' hlt, funext h] at this

omit [IsProbabilityMeasure Pr] in
/-- **Importance sampling** (`1:importance`), p. 97: for independent samples `x_1, …, x_N` from a
density `q` that is positive where `f p` does not vanish, the estimate
`Ĵ_2 = ∑ {f(x_i) p(x_i)} / {q(x_i) N}` has the mean `J = ∫ f(x) p(x) dx` and tends to `J` almost
surely as `N → ∞`. -/
theorem importance_sampling {p q f : X → ℝ} (hp : Measurable p) (hq : Measurable q)
    (hf : Measurable f) (hint : Integrable (fun x ↦ f x * p x) μ)
    (hsupp : ∀ x, f x * p x ≠ 0 → 0 < q x) {x : ℕ → Ω → X}
    (hx : ∀ i, HasLaw (x i) (μ.withDensity fun x ↦ ENNReal.ofReal (q x)) Pr)
    (hind : iIndepFun x Pr) :
    (∀ N, 0 < N →
        ∫ ω, timeMean (fun i ω ↦ f (x i ω) * p (x i ω) / q (x i ω)) N ω ∂Pr = ∫ x, f x * p x ∂μ) ∧
      ∀ᵐ ω ∂Pr, Tendsto (fun N ↦ timeMean (fun i ω ↦ f (x i ω) * p (x i ω) / q (x i ω)) N ω) atTop
        (𝓝 (∫ x, f x * p x ∂μ)) := by
  have hq' : Measurable fun x ↦ ENNReal.ofReal (q x) := hq.ennreal_ofReal
  have hlt : ∀ᵐ x ∂μ, ENNReal.ofReal (q x) < ∞ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have h (x : X) : (ENNReal.ofReal (q x)).toReal • (f x * p x / q x) = f x * p x := by
    rcases eq_or_ne (f x * p x) 0 with h0 | h0
    · simp [h0]
    · have hqx := hsupp x h0
      rw [ENNReal.toReal_ofReal hqx.le, smul_eq_mul]
      field_simp
  have hint' : Integrable (fun x ↦ f x * p x / q x)
      (μ.withDensity fun x ↦ ENNReal.ofReal (q x)) := by
    rw [integrable_withDensity_iff_integrable_smul' hq' hlt]
    simpa only [h] using hint
  have hg : Measurable fun x ↦ f x * p x / q x := (hf.mul hp).div hq
  have := mean_of_samples hg hint' hx hind
  rwa [integral_withDensity_eq_integral_toReal_smul hq' hlt, funext h] at this

omit [MeasurableSpace X] [MeasurableSpace Ω] in
/-- **The probability of an event** (`1:event`), p. 97: in estimating the probability of an event
`A`, the only values of the weight `w(x) = p(x) / q(x)` that matter are those for which `x ∈ A`: two
weights that agree on `A` give the same estimate. -/
theorem event_weights {A : Set X} {w w' : X → ℝ} (h : ∀ x ∈ A, w x = w' x) (x : ℕ → Ω → X) (N : ℕ)
    (ω : Ω) :
    timeMean (fun i ω ↦ A.indicator 1 (x i ω) * w (x i ω)) N ω =
      timeMean (fun i ω ↦ A.indicator 1 (x i ω) * w' (x i ω)) N ω := by
  simp only [timeMean]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hi : x i ω ∈ A
  · rw [h _ hi]
  · rw [Set.indicator_of_notMem hi, zero_mul, zero_mul]

omit [IsProbabilityMeasure Pr] in
/-- **Simulation** (`1:simulation`), p. 97: from samples `y_1, …, y_N` of a distribution `ν`, the
values `x_i = g(y_i)` are samples of the distribution of `g(y)`. When samples of the conditional
distribution of `g(y)` given `h(y) = h₀` are wanted, the expected number of the `y_i` that satisfy
the condition is `N pr{h(y) = h₀}`, and the probability that at least one of them does is at most
this number: when `pr{h(y) = h₀}` is small, the condition is rarely satisfied. -/
theorem simulation_condition {Y H Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z] {ν : Measure Y}
    {g : Y → Z} (hg : Measurable g) {h : Y → H} {h₀ : H} (hh : MeasurableSet {y | h y = h₀})
    {y : ℕ → Ω → Y} (hy : ∀ i, HasLaw (y i) ν Pr) (N : ℕ) :
    (∀ i, HasLaw (fun ω ↦ g (y i ω)) (ν.map g) Pr) ∧
      ∫⁻ ω, ∑ i ∈ Icc 1 N, {y | h y = h₀}.indicator 1 (y i ω) ∂Pr = N * ν {y | h y = h₀} ∧
      Pr {ω | ∃ i ∈ Icc 1 N, h (y i ω) = h₀} ≤ N * ν {y | h y = h₀} := by
  have hset : {ω | ∃ i ∈ Icc 1 N, h (y i ω) = h₀} = ⋃ i ∈ Icc 1 N, y i ⁻¹' {y | h y = h₀} := by
    ext ω
    simp
  have hlaw (i : ℕ) : Pr (y i ⁻¹' {y | h y = h₀}) = ν {y | h y = h₀} := by
    rw [← (hy i).map_eq, Measure.map_apply_of_aemeasurable (hy i).aemeasurable hh]
  refine ⟨fun i ↦ ⟨hg.comp_aemeasurable (hy i).aemeasurable, ?_⟩, ?_, ?_⟩
  · rw [← (hy i).map_eq, AEMeasurable.map_map_of_aemeasurable hg.aemeasurable (hy i).aemeasurable]
    rfl
  · have hm : Measurable ({y | h y = h₀}.indicator (1 : Y → ℝ≥0∞)) := measurable_one.indicator hh
    rw [lintegral_finsetSum' (f := fun i ω ↦ {y | h y = h₀}.indicator 1 (y i ω)) _ fun i _ ↦
      hm.comp_aemeasurable (hy i).aemeasurable]
    have h1 (i : ℕ) :
        ∫⁻ ω, {y | h y = h₀}.indicator (1 : Y → ℝ≥0∞) (y i ω) ∂Pr = ν {y | h y = h₀} := by
      rw [← lintegral_map' hm.aemeasurable (hy i).aemeasurable, (hy i).map_eq,
        lintegral_indicator_one hh]
    simp only [h1, sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
  calc Pr {ω | ∃ i ∈ Icc 1 N, h (y i ω) = h₀}
      ≤ ∑ i ∈ Icc 1 N, Pr (y i ⁻¹' {y | h y = h₀}) := hset ▸ measure_biUnion_finset_le _ _
    _ = N * ν {y | h y = h₀} := by
        simp only [hlaw, sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]

end Independent

end Hastings1970
