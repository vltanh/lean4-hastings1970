module

public import Hastings1970.Defs
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

/-! # Section 1: introduction

General methods for sampling from a distribution with density `p`, or for estimating expectations
`J = ∫ f(x) p(x) dx = E_p(f)` with respect to it, from independent samples. -/

@[expose] public section

namespace Hastings1970

open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

section Factorization

variable {X : Type*} [MeasurableSpace X]

/-- The distribution of `(x_1, …, x_n)` when the co-ordinates are sampled in turn, `x_{i+1}` from the
density `p_i(x_1, …, x_i; ·)` with respect to `μ`. -/
noncomputable def sequentialLaw (μ : Measure X) [SFinite μ]
    (p : (i : ℕ) → (Fin i → X) → X → ℝ≥0∞) : (n : ℕ) → Measure (Fin n → X)
  | 0 => Measure.dirac default
  | n + 1 => ((sequentialLaw μ p n) ⊗ₘ (Kernel.withDensity (Kernel.const _ μ) (p n))).map
      fun z ↦ (Fin.snoc z.1 z.2 : Fin (n + 1) → X)

/-- **Factorization** (`1:factorize`), p. 97: if the distribution is factorized into the product of
one-dimensional conditional distributions, sampling from each in turn gives a sample from the
distribution: `(x_1, …, x_n)` has the density `∏ᵢ p_i(x_i | x_1, …, x_{i-1})`. -/
theorem factorization (μ : Measure X) [SigmaFinite μ] {p : (i : ℕ) → (Fin i → X) → X → ℝ≥0∞}
    (hp : ∀ i, Measurable (Function.uncurry (p i))) (hp1 : ∀ i x, ∫⁻ z, p i x z ∂μ = 1) (n : ℕ) :
    IsProbabilityMeasure (sequentialLaw μ p n) ∧
      sequentialLaw μ p n = (Measure.pi fun _ : Fin n ↦ μ).withDensity fun x ↦
        ∏ i : Fin n, p i (fun j ↦ x (j.castLE i.isLt.le)) (x i) := by
  sorry

end Factorization

section Independent

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {Ω : Type*} [MeasurableSpace Ω]
  {Pr : Measure Ω} [IsProbabilityMeasure Pr]

/-- **Independent samples** (`1:direct`), p. 97: for independent samples `x_1, …, x_N` from the density
`p`, the estimate `Ĵ_1 = ∑ f(x_i) / N` has the mean `J = ∫ f(x) p(x) dx` and tends to `J` almost surely
as `N → ∞`. -/
theorem direct_sampling {p f : X → ℝ} (hp : Measurable p) (hp0 : ∀ x, 0 ≤ p x) (hf : Measurable f)
    (hint : Integrable (fun x ↦ f x * p x) μ) {x : ℕ → Ω → X}
    (hx : ∀ i, HasLaw (x i) (μ.withDensity fun x ↦ ENNReal.ofReal (p x)) Pr)
    (hind : iIndepFun x Pr) :
    (∀ N, 0 < N → ∫ ω, timeMean (fun i ω ↦ f (x i ω)) N ω ∂Pr = ∫ x, f x * p x ∂μ) ∧
      ∀ᵐ ω ∂Pr, Tendsto (fun N ↦ timeMean (fun i ω ↦ f (x i ω)) N ω) atTop
        (𝓝 (∫ x, f x * p x ∂μ)) := by
  sorry

/-- **Importance sampling** (`1:importance`), p. 97: for independent samples `x_1, …, x_N` from a
density `q` that is positive where `f p` does not vanish, the estimate
`Ĵ_2 = ∑ {f(x_i) p(x_i)} / {q(x_i) N}` has the mean `J = ∫ f(x) p(x) dx` and tends to `J` almost surely
as `N → ∞`. -/
theorem importance_sampling {p q f : X → ℝ} (hp : Measurable p) (hq : Measurable q)
    (hq0 : ∀ x, 0 ≤ q x) (hf : Measurable f) (hint : Integrable (fun x ↦ f x * p x) μ)
    (hsupp : ∀ x, f x * p x ≠ 0 → 0 < q x) {x : ℕ → Ω → X}
    (hx : ∀ i, HasLaw (x i) (μ.withDensity fun x ↦ ENNReal.ofReal (q x)) Pr)
    (hind : iIndepFun x Pr) :
    (∀ N, 0 < N →
        ∫ ω, timeMean (fun i ω ↦ f (x i ω) * p (x i ω) / q (x i ω)) N ω ∂Pr = ∫ x, f x * p x ∂μ) ∧
      ∀ᵐ ω ∂Pr, Tendsto (fun N ↦ timeMean (fun i ω ↦ f (x i ω) * p (x i ω) / q (x i ω)) N ω) atTop
        (𝓝 (∫ x, f x * p x ∂μ)) := by
  sorry

omit [MeasurableSpace X] [MeasurableSpace Ω] in
/-- **The probability of an event** (`1:event`), p. 97: in estimating the probability of an event `A`, the
only values of the weight `w(x) = p(x) / q(x)` that matter are those for which `x ∈ A`: two weights that
agree on `A` give the same estimate. -/
theorem event_weights {A : Set X} {w w' : X → ℝ} (h : ∀ x ∈ A, w x = w' x) (x : ℕ → Ω → X) (N : ℕ)
    (ω : Ω) :
    timeMean (fun i ω ↦ A.indicator 1 (x i ω) * w (x i ω)) N ω =
      timeMean (fun i ω ↦ A.indicator 1 (x i ω) * w' (x i ω)) N ω := by
  sorry

/-- **Simulation of a conditional distribution** (`1:simulation`), p. 97: when `x = g(y)` is wanted given
`h(y) = h₀`, the probability that the condition is satisfied at least once in `N` samples `y_1, …, y_N` is
at most `N pr{h(y) = h₀}`: when `pr{h(y) = h₀}` is small, it is rarely satisfied even when the sample
size is large. -/
theorem simulation_condition {Y H : Type*} [MeasurableSpace Y] {ν : Measure Y} {h : Y → H} {h₀ : H}
    (hh : MeasurableSet {y | h y = h₀}) {y : ℕ → Ω → Y} (hy : ∀ i, HasLaw (y i) ν Pr) (N : ℕ) :
    Pr {ω | ∃ i ∈ Icc 1 N, h (y i ω) = h₀} ≤ N * ν {y | h y = h₀} := by
  sorry

end Independent

end Hastings1970
