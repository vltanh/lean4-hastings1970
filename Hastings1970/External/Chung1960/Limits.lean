module

public import Hastings1970.Defs
public import MarkovChains

/-! # Chung 1960: limit theorems for finite irreducible Markov chains

K. L. Chung, *Markov Chains with Stationary Transition Probabilities*, Springer, 1960, p. 99, as
Hastings (1970), Section 2.1, uses it: for a finite irreducible Markov chain with stationary
distribution `π`, the mean of `f(X(1)), …, f(X(N))` is asymptotically normally distributed and tends
to `E_π(f)` in mean square, from any initial distribution. -/

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Hastings1970

/-- `Hastings1970.IsMarkovChain` is the property `MarkovChain.IsMarkovChain` of the library
`MarkovChains`, that the path `x_0, …, x_N` has probability `μ(x_0) p(x_0, x_1) ⋯ p(x_{N-1}, x_N)`,
for nonnegative weights `μ`. -/
theorem isMarkovChain_iff {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] {Pr : Measure Ω}
    {μ : S → ℝ} {P : Matrix S S ℝ} {X : ℕ → Ω → S} :
    IsMarkovChain Pr μ P X ↔ (∀ i, 0 ≤ μ i) ∧ MarkovChain.IsMarkovChain Pr μ P X :=
  ⟨fun h ↦ ⟨h.nonneg, h.measurable, h.path⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

/-- A chain satisfies the property `MarkovChain.IsMarkovChain` of the library `MarkovChains`. -/
theorem IsMarkovChain.toMarkovChain {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {Pr : Measure Ω} {μ : S → ℝ} {P : Matrix S S ℝ} {X : ℕ → Ω → S} (hX : IsMarkovChain Pr μ P X) :
    MarkovChain.IsMarkovChain Pr μ P X :=
  (isMarkovChain_iff.1 hX).2

/-- The error `Î - E_π(f)` of the mean of `f(X(1)), …, f(X(N))` is the centred sum
`∑_{t=1}^N (f(X(t)) - E_π(f))` divided by `N`. -/
theorem timeMean_sub_eq_centredSum_div {S Ω : Type*} [Fintype S] (π f : S → ℝ) (X : ℕ → Ω → S)
    {N : ℕ} (hN : N ≠ 0) (ω : Ω) :
    timeMean (fun t ω ↦ f (X t ω)) N ω - ∑ i, f i * π i =
      MarkovChain.centredSum π f X N ω / N := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  rw [timeMean, MarkovChain.centredSum, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hN']

end Hastings1970

namespace External.Chung1960

universe u

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
  {P : Matrix S S ℝ} {π : S → ℝ}

/-- **Asymptotic normality** (`2.1:clt`), Hastings p. 98: there is `v ≥ 0`, the same for every
initial distribution, such that `√N (Î - E_π(f))` converges in distribution to the normal law of
mean zero and variance `v`, and `v` is the limit of `N var(Î)`. The normal law of variance `v = 0`
is the constant zero. -/
theorem tendstoInDistribution_timeMean (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible)
    (hπ : MarkovChain.IsStationary P π) (f : S → ℝ) :
    ∃ v : ℝ≥0, ∀ (Ω : Type u) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
      (μ : S → ℝ) (X : ℕ → Ω → S), Hastings1970.IsMarkovChain Pr μ P X →
        TendstoInDistribution
          (fun (N : ℕ) ω ↦ √N * (Hastings1970.timeMean (fun t ω ↦ f (X t ω)) N ω - ∑ i, f i * π i))
          atTop id (fun _ ↦ Pr) (gaussianReal 0 v) ∧
        Tendsto (fun N : ℕ ↦ N * Var[Hastings1970.timeMean (fun t ω ↦ f (X t ω)) N; Pr]) atTop
          (𝓝 v) := by
  obtain ⟨v, hv⟩ := MarkovChain.exists_tendstoInDistribution_centredSum.{u} hP hirr hπ f
  refine ⟨v, fun Ω _ Pr _ μ X hX ↦ ?_⟩
  obtain ⟨hclt, hvar⟩ := hv Ω Pr μ X hX.toMarkovChain
  constructor
  · convert hclt using 3 with N ω
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    · rw [Hastings1970.timeMean_sub_eq_centredSum_div π f X hN, mul_div_left_comm, ← one_div_div,
        Real.div_sqrt, mul_one_div]
  · refine hvar.congr fun N ↦ ?_
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
    have hfun : Hastings1970.timeMean (fun t ω ↦ f (X t ω)) N =
        fun ω ↦ (N : ℝ)⁻¹ * MarkovChain.centredSum π f X N ω + ∑ i, f i * π i := by
      funext ω
      rw [inv_mul_eq_div, ← Hastings1970.timeMean_sub_eq_centredSum_div π f X hN, sub_add_cancel]
    have hmeas : Measurable (MarkovChain.centredSum π f X N) :=
      Finset.measurable_fun_sum _ fun t _ ↦
        (Measurable.of_discrete.comp (hX.measurable t)).sub_const _
    rw [hfun, variance_add_const (hmeas.const_mul _).aestronglyMeasurable, variance_const_mul]
    field_simp

/-- **Convergence in mean square** (`2.1:meansquare`), Hastings p. 98: `Î → E_π(f)` in mean square
as `N → ∞`. -/
theorem tendsto_meanSquare_timeMean (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible)
    (hπ : MarkovChain.IsStationary P π) (f : S → ℝ) {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsProbabilityMeasure Pr] {μ : S → ℝ} {X : ℕ → Ω → S}
    (hX : Hastings1970.IsMarkovChain Pr μ P X) :
    Tendsto (fun N : ℕ ↦
        ∫ ω, (Hastings1970.timeMean (fun t ω ↦ f (X t ω)) N ω - ∑ i, f i * π i) ^ 2 ∂Pr)
      atTop (𝓝 0) := by
  obtain ⟨c, C, hC⟩ := MarkovChain.exists_abs_integral_mul_sub_le hP hirr hπ f f
  have hbound (N : ℕ) : ∫ ω, MarkovChain.centredSum π f X N ω ^ 2 ∂Pr ≤ N * c + C * √N := by
    have h := (abs_le.1 (hC Ω Pr μ X hX.toMarkovChain N)).2
    simp only [← pow_two] at h
    linarith
  have hlim : Tendsto (fun N : ℕ ↦ c * (N : ℝ)⁻¹ + C * ((√N)⁻¹ * (N : ℝ)⁻¹)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
    have h2 : Tendsto (fun N : ℕ ↦ (√N)⁻¹) atTop (𝓝 0) :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    simpa using (h1.const_mul c).add ((h2.mul h1).const_mul C)
  refine squeeze_zero' (.of_forall fun N ↦ integral_nonneg fun ω ↦ sq_nonneg _) ?_ hlim
  filter_upwards [eventually_ne_atTop 0] with N hN
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  simp only [Hastings1970.timeMean_sub_eq_centredSum_div π f X hN, div_pow]
  rw [integral_div, div_le_iff₀ (by positivity)]
  refine (hbound N).trans_eq ?_
  have hs : √(N : ℝ) ≠ 0 := (Real.sqrt_pos.2 hN').ne'
  field_simp
  linear_combination C * Real.sq_sqrt hN'.le

end External.Chung1960
