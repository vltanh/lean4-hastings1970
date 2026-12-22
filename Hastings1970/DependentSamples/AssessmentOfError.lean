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
`p(x) ∏ᵢ (1 + y_i)`. -/
theorem factor_errors (μ : Measure X) [SigmaFinite μ] {p : (i : ℕ) → (Fin i → X) → X → ℝ≥0∞}
    (hp : ∀ i, Measurable (Function.uncurry (p i))) {y : (i : ℕ) → (Fin i → X) → X → ℝ}
    (hy : ∀ i, Measurable (Function.uncurry (y i))) (hy1 : ∀ i x z, -1 ≤ y i x z)
    (h1 : ∀ i x, ∫⁻ z, p i x z * ENNReal.ofReal (1 + y i x z) ∂μ = 1) (n : ℕ) :
    sequentialLaw μ (fun i x z ↦ p i x z * ENNReal.ofReal (1 + y i x z)) n =
      (Measure.pi fun _ : Fin n ↦ μ).withDensity fun x ↦
        (∏ i : Fin n, p i (fun j ↦ x (j.castLE i.isLt.le)) (x i)) *
          ENNReal.ofReal (∏ i : Fin n, (1 + y i (fun j ↦ x (j.castLE i.isLt.le)) (x i))) := by
  sorry

/-- **A realization as a single sample** (`2.6:realization`), p. 104: a realization of `N` successive
states of a Markov process with initial density `a` and transition density `r(x, x')`, on a space of
dimension `d`, is a single sample from a distribution of dimension `Nd`, whose factors are the steps
of the process: its density is `a(x_1) r(x_1, x_2) ⋯ r(x_{N-1}, x_N)`. -/
theorem realization_density (μ : Measure X) [SigmaFinite μ] {a : X → ℝ≥0∞} (ha : Measurable a)
    (ha1 : ∫⁻ z, a z ∂μ = 1) {r : X → X → ℝ≥0∞} (hr : Measurable (Function.uncurry r))
    (hr1 : ∀ x, ∫⁻ z, r x z ∂μ = 1) (N : ℕ) :
    sequentialLaw μ (fun i x z ↦ if h : i = 0 then a z else r (x ⟨i - 1, by omega⟩) z) (N + 1) =
      (Measure.pi fun _ : Fin (N + 1) ↦ μ).withDensity fun x ↦
        a (x 0) * ∏ t : Fin N, r (x t.castSucc) (x t.succ) := by
  sorry

/-- **A missed region** (`2.6:missed`), p. 104: if `f` vanishes outside a region of small probability `ε`,
then with probability `(1 - ε)^N` none of `N` independent samples falls in the region; the estimate of
`∫ f(x) p(x) dx` is then `0`, whatever the value of the integral, and so is every deviation of an
observation from it. -/
theorem missed_region {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    {ν : Measure X} [IsProbabilityMeasure ν] {f : X → ℝ} (hf : Measurable f) {x : ℕ → Ω → X}
    (hx : ∀ i, HasLaw (x i) ν Pr) (hind : iIndepFun x Pr) (N : ℕ) :
    Pr.real {ω | ∀ i ∈ Icc 1 N, f (x i ω) = 0} = (1 - ν.real {x | f x ≠ 0}) ^ N ∧
      ∀ ω, (∀ i ∈ Icc 1 N, f (x i ω) = 0) → timeMean (fun i ω ↦ f (x i ω)) N ω = 0 ∧
        ∑ i ∈ Icc 1 N, (f (x i ω) - timeMean (fun i ω ↦ f (x i ω)) N ω) ^ 2 = 0 := by
  sorry

end Hastings1970
