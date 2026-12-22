module

public import Hastings1970.OrthogonalMatrices.Averages
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Probability.Independence.InfinitePi

/-! # Section 3: the cosine and the sine of a random angle

Von Neumann's method for `cos θ` and `sin θ`, with `θ` uniformly distributed on `[0, 2π]`. -/

@[expose] public section

namespace Hastings1970

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Rejection -/

section Rejection

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {D : Set X}

/-- The first time at which the sequence `u` is in `D` is measurable. -/
private theorem measurable_firstTime (hD : MeasurableSet D) :
    Measurable fun u : ℕ → X ↦ sInf {n | u n ∈ D} := by
  refine measurable_to_countable' fun n ↦ ?_
  have h : (fun u : ℕ → X ↦ sInf {n | u n ∈ D}) ⁻¹' {n} =
      {u | (u n ∈ D ∧ ∀ k < n, u k ∉ D) ∨ (n = 0 ∧ ∀ k, u k ∉ D)} := by
    ext u
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro rfl
      rcases Set.eq_empty_or_nonempty {n | u n ∈ D} with h | h
      · exact .inr ⟨by rw [h, Nat.sInf_empty], fun k hk ↦ h.subset hk⟩
      · exact .inl ⟨Nat.sInf_mem h, fun k hk ↦ Nat.notMem_of_lt_sInf hk⟩
    · rintro (⟨h1, h2⟩ | ⟨rfl, h⟩)
      · have h3 : sInf {n | u n ∈ D} ∈ {n | u n ∈ D} := Nat.sInf_mem ⟨n, h1⟩
        exact le_antisymm (Nat.sInf_le h1) (not_lt.1 fun h ↦ h2 _ h h3)
      · have : {n | u n ∈ D} = ∅ := Set.eq_empty_of_forall_notMem h
        rw [this, Nat.sInf_empty]
  rw [h]
  have hm (k : ℕ) : MeasurableSet {u : ℕ → X | u k ∈ D} := measurable_pi_apply k hD
  measurability

/-- The value of the sequence `u` at the first time at which it is in `D` is measurable. -/
private theorem measurable_firstValue (hD : MeasurableSet D) :
    Measurable fun u : ℕ → X ↦ u (sInf {n | u n ∈ D}) := by
  have h : Measurable fun p : (ℕ → X) × ℕ ↦ p.1 p.2 :=
    measurable_from_prod_countable_left fun n ↦ measurable_pi_apply n
  exact h.comp (measurable_id.prodMk (measurable_firstTime hD))

variable [IsProbabilityMeasure ν]

/-- The probability that the first `n` terms of an independent sequence are not in `D` and the next
one is in `B`. -/
private theorem infinitePi_first (hD : MeasurableSet D) {B : Set X} (hB : MeasurableSet B) (n : ℕ) :
    Measure.infinitePi (fun _ : ℕ ↦ ν) {u | (∀ k < n, u k ∉ D) ∧ u n ∈ B} =
      (1 - ν D) ^ n * ν B := by
  have h : {u : ℕ → X | (∀ k < n, u k ∉ D) ∧ u n ∈ B} =
      Set.pi (Finset.range (n + 1)) fun k ↦ if k < n then Dᶜ else B := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_range, Set.mem_Iio, Nat.lt_succ_iff]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      split_ifs with hkn
      · exact h1 k hkn
      · rwa [le_antisymm hk (not_lt.1 hkn)]
    · intro h
      refine ⟨fun k hk ↦ ?_, ?_⟩
      · simpa [hk] using h k hk.le
      · simpa using h n le_rfl
  rw [h, Measure.infinitePi_pi _ (by intro k _; split_ifs; exacts [hD.compl, hB]),
    Finset.prod_range_succ]
  simp only [lt_irrefl, ite_false]
  congr 1
  rw [Finset.prod_congr rfl fun k hk ↦ by rw [ite_eq_left (Finset.mem_range.1 hk)],
    Finset.prod_const, Finset.card_range, prob_compl_eq_one_sub hD]

/-- Independent trials with the probability `ν D > 0` of success succeed almost surely. -/
private theorem ae_exists_mem (hD : MeasurableSet D) (h0 : ν D ≠ 0) :
    ∀ᵐ u ∂Measure.infinitePi (fun _ : ℕ ↦ ν), ∃ n, u n ∈ D := by
  rw [ae_iff]
  have hle (n : ℕ) : Measure.infinitePi (fun _ : ℕ ↦ ν) {u | ¬ ∃ n, u n ∈ D} ≤ (1 - ν D) ^ n := by
    refine (measure_mono fun u hu ↦ ?_).trans_eq
      ((infinitePi_first hD MeasurableSet.univ n).trans (by rw [measure_univ, mul_one]))
    exact ⟨fun k _ hk ↦ hu ⟨k, hk⟩, trivial⟩
  refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ?_) hle)
    zero_le
  exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero h0

/-- **Rejection**: the first term in `D` of an independent sequence with distribution `ν` has the
distribution `ν` conditioned on `D`. -/
private theorem map_firstValue (hD : MeasurableSet D) (h0 : ν D ≠ 0) :
    (Measure.infinitePi fun _ : ℕ ↦ ν).map (fun u ↦ u (sInf {n | u n ∈ D})) = ν[|D] := by
  ext A hA
  rw [Measure.map_apply (measurable_firstValue hD) hA, cond_apply hD]
  have h : (fun u : ℕ → X ↦ u (sInf {n | u n ∈ D})) ⁻¹' A
      =ᵐ[Measure.infinitePi fun _ : ℕ ↦ ν] ⋃ n, {u | (∀ k < n, u k ∉ D) ∧ u n ∈ D ∩ A} := by
    filter_upwards [ae_exists_mem hD h0] with u hu
    change u (sInf {n | u n ∈ D}) ∈ A ↔ u ∈ ⋃ n, {u | (∀ k < n, u k ∉ D) ∧ u n ∈ D ∩ A}
    rw [Set.mem_iUnion]
    constructor
    · intro hA
      have h4 : sInf {n | u n ∈ D} ∈ {n | u n ∈ D} := Nat.sInf_mem hu
      exact ⟨_, fun k hk ↦ Nat.notMem_of_lt_sInf hk, h4, hA⟩
    · rintro ⟨n, h1, h2, h3⟩
      have h4 : sInf {n | u n ∈ D} ∈ {n | u n ∈ D} := Nat.sInf_mem ⟨n, h2⟩
      have : sInf {n | u n ∈ D} = n :=
        le_antisymm (Nat.sInf_le h2) (not_lt.1 fun h ↦ h1 _ h h4)
      rwa [this]
  have hm (k : ℕ) {B : Set X} (hB : MeasurableSet B) : MeasurableSet {u : ℕ → X | u k ∈ B} :=
    measurable_pi_apply k hB
  rw [measure_congr h, measure_iUnion]
  · simp only [infinitePi_first hD (hD.inter hA)]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric,
      ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
  · intro n k hnk
    refine Set.disjoint_left.2 fun u hn hk ↦ ?_
    rcases hnk.lt_or_gt with h | h
    · exact hk.1 n h hn.2.1
    · exact hn.1 k h hk.2.1
  · intro n
    have h1 := hm n (hD.inter hA)
    have h2 : MeasurableSet {u : ℕ → X | ∀ k < n, u k ∉ D} := by
      simp only [Set.ofPred_forall]
      exact .iInter fun k ↦ .iInter fun _ ↦ (hm k hD).compl
    exact h2.inter h1

end Rejection

/-- The pair `((u₁² - u₂²) / (u₁² + u₂²), ± 2 u₁ u₂ / (u₁² + u₂²))` computed from `u = (u₁, u₂)`,
the sign being `ε`. -/
noncomputable def vonNeumannPoint (u : ℝ × ℝ) (ε : ℝ) : ℝ × ℝ :=
  ((u.1 ^ 2 - u.2 ^ 2) / (u.1 ^ 2 + u.2 ^ 2), ε * (2 * u.1 * u.2 / (u.1 ^ 2 + u.2 ^ 2)))

/-! ### The angle of a uniform point of the quarter disc -/

/-- The quarter disc `u₁² + u₂² ≤ 1`, `u₁, u₂ ≥ 0`, as a part of the unit square. -/
private def quarterDisc : Set (ℝ × ℝ) :=
  (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∩ {u | u.1 ^ 2 + u.2 ^ 2 ≤ 1}

private theorem measurableSet_disc : MeasurableSet {u : ℝ × ℝ | u.1 ^ 2 + u.2 ^ 2 ≤ 1} :=
  measurableSet_le (by fun_prop) measurable_const

private theorem measurableSet_quarterDisc : MeasurableSet quarterDisc :=
  (measurableSet_Icc.prod measurableSet_Icc).inter measurableSet_disc

/-- In polar coordinates the quarter disc is `r ≤ 1`, `0 ≤ ψ ≤ π/2`. -/
private theorem polar_mem_quarterDisc {r ψ : ℝ} (hr : 0 < r) (hψ : ψ ∈ Set.Ioo (-Real.pi) Real.pi) :
    (r * Real.cos ψ, r * Real.sin ψ) ∈ quarterDisc ↔ r ≤ 1 ∧ ψ ∈ Set.Icc 0 (Real.pi / 2) := by
  have hsq : (r * Real.cos ψ) ^ 2 + (r * Real.sin ψ) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq ψ
  simp only [quarterDisc, Set.mem_inter_iff, Set.mem_prod, Set.mem_Icc, Set.mem_ofPred_eq, hsq]
  constructor
  · rintro ⟨⟨⟨h1, -⟩, h2, -⟩, h3⟩
    refine ⟨(sq_le_one_iff₀ hr.le).1 h3, not_lt.1 fun h ↦ ?_, not_lt.1 fun h ↦ ?_⟩
    · have := Real.sin_neg_of_neg_of_neg_pi_lt h hψ.1
      nlinarith
    · have := Real.cos_neg_of_pi_div_two_lt_of_lt h (by linarith [hψ.2, Real.pi_pos])
      nlinarith
  · rintro ⟨h1, h2, h3⟩
    have hc := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) h3
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi h2 (by linarith [Real.pi_pos])
    exact ⟨⟨⟨mul_nonneg hr.le hc, (mul_le_of_le_one_right hr.le (Real.cos_le_one ψ)).trans h1⟩,
      mul_nonneg hr.le hs, (mul_le_of_le_one_right hr.le (Real.sin_le_one ψ)).trans h1⟩,
      pow_le_one₀ hr.le h1⟩

/-- The integral over the quarter disc of a function of the angle `ψ` alone. -/
private theorem integral_quarterDisc {G : ℝ × ℝ → ℝ} {g : ℝ → ℝ}
    (hG : ∀ r ψ, 0 < r → G (r * Real.cos ψ, r * Real.sin ψ) = g ψ) :
    ∫ u in quarterDisc, G u = 1 / 2 * ∫ ψ in (0 : ℝ)..(Real.pi / 2), g ψ := by
  have hpi := Real.pi_pos
  have hset : MeasurableSet (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (Real.pi / 2)) :=
    measurableSet_Ioc.prod measurableSet_Icc
  have hsub : polarCoord.target ∩ (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (Real.pi / 2)) =
      Set.Ioc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (Real.pi / 2) := by
    refine Set.inter_eq_right.2 ?_
    rintro ⟨r, ψ⟩ ⟨⟨hr, -⟩, h1, h2⟩
    exact ⟨hr, by linarith, by linarith⟩
  have h1 : ∫ r in Set.Ioc (0 : ℝ) 1, r = 1 / 2 := by
    rw [← intervalIntegral.integral_of_le zero_le_one, integral_id]
    norm_num
  rw [← integral_indicator measurableSet_quarterDisc, ← integral_comp_polarCoord_symm,
    setIntegral_congr_fun (g := (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (Real.pi / 2)).indicator
      fun p ↦ p.1 * g p.2) polarCoord.open_target.measurableSet, setIntegral_indicator hset, hsub,
    Measure.volume_eq_prod, setIntegral_prod_mul (fun r ↦ r) g, h1,
    intervalIntegral.integral_of_le (by positivity), integral_Icc_eq_integral_Ioc]
  rintro ⟨r, ψ⟩ ⟨hr, hψ⟩
  have hr : 0 < r := hr
  have h := polar_mem_quarterDisc hr hψ
  change r • quarterDisc.indicator G (r * Real.cos ψ, r * Real.sin ψ) = _
  by_cases hm : r ≤ 1 ∧ ψ ∈ Set.Icc 0 (Real.pi / 2)
  · have hm' : (r, ψ) ∈ Set.Ioc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨⟨hr, hm.1⟩, hm.2⟩
    rw [Set.indicator_of_mem (h.2 hm), Set.indicator_of_mem hm', hG r ψ hr, smul_eq_mul]
  · have hm' : (r, ψ) ∉ Set.Ioc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (Real.pi / 2) :=
      fun h' ↦ hm ⟨h'.1.2, h'.2⟩
    rw [Set.indicator_of_notMem (fun h' ↦ hm (h.1 h')), Set.indicator_of_notMem hm', smul_zero]

/-- The area of the quarter disc is `π/4`. -/
private theorem volume_quarterDisc : volume quarterDisc = ENNReal.ofReal (Real.pi / 4) := by
  have h := integral_quarterDisc (G := fun _ ↦ 1) (g := fun _ ↦ 1) fun _ _ _ ↦ rfl
  rw [setIntegral_const, intervalIntegral.integral_const, smul_eq_mul, mul_one, smul_eq_mul,
    mul_one, sub_zero] at h
  have hfin : volume quarterDisc ≠ ∞ := by
    refine measure_ne_top_of_subset Set.inter_subset_left ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    simp
  rw [← ENNReal.ofReal_toReal hfin]
  congr 1
  rw [← measureReal_def, h]
  ring

/-- At the point with polar coordinates `r` and `ψ` the pair is `(cos 2ψ, ε sin 2ψ)`. -/
private theorem vonNeumannPoint_polar {r : ℝ} (hr : 0 < r) (ψ ε : ℝ) :
    vonNeumannPoint (r * Real.cos ψ, r * Real.sin ψ) ε =
      (Real.cos (2 * ψ), ε * Real.sin (2 * ψ)) := by
  have hsq : (r * Real.cos ψ) ^ 2 + (r * Real.sin ψ) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq ψ
  have hr2 : r ^ 2 ≠ 0 := by positivity
  simp only [vonNeumannPoint, hsq]
  refine Prod.ext ?_ (congrArg (ε * ·) ?_)
  · rw [div_eq_iff hr2, Real.cos_two_mul']
    ring
  · rw [div_eq_iff hr2, Real.sin_two_mul]
    ring

private theorem measurable_vonNeumannPoint :
    Measurable fun p : (ℝ × ℝ) × ℝ ↦ vonNeumannPoint p.1 p.2 := by
  unfold vonNeumannPoint
  fun_prop

/-- The uniform distribution on `{1, -1}`. -/
private theorem uniformOn_signs :
    uniformOn ({1, -1} : Set ℝ) = (2⁻¹ : ℝ≥0∞) • (Measure.dirac 1 + Measure.dirac (-1)) := by
  have h : Disjoint ({1} : Set ℝ) {-1} := by norm_num
  rw [uniformOn, ProbabilityTheory.cond, Measure.count_apply (Set.toFinite _).measurableSet,
    Set.encard_pair (by norm_num), Set.insert_eq,
    Measure.restrict_union h (measurableSet_singleton _), Measure.restrict_singleton,
    Measure.restrict_singleton, Measure.count_singleton, Measure.count_singleton, one_smul,
    one_smul]
  rfl

/-- With `(u₁, u₂)` uniform on the quarter disc and a random sign, the pair computed is distributed
as `(cos θ, sin θ)` with `θ` uniform on `[0, 2π]`: the angle `ψ` of `(u₁, u₂)` is uniform on
`[0, π/2]`, `2ψ` is uniform on `[0, π]`, and the sign extends it to `[0, 2π]`. -/
private theorem map_vonNeumannPoint :
    ((volume[|quarterDisc]).prod (uniformOn {1, -1})).map (fun p ↦ vonNeumannPoint p.1 p.2) =
      angleLaw.map fun θ ↦ (Real.cos θ, Real.sin θ) := by
  have hpi := Real.pi_pos
  have hF' (F : BoundedContinuousFunction (ℝ × ℝ) ℝ) {f : ℝ → ℝ × ℝ} (hf : Continuous f) (a b : ℝ) :
      IntervalIntegrable (fun θ ↦ F (f θ)) volume a b :=
    (F.continuous.comp hf).intervalIntegrable a b
  have hsigns : IsProbabilityMeasure (uniformOn ({1, -1} : Set ℝ)) :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) (Set.insert_nonempty _ _)
  have hangle : IsFiniteMeasure angleLaw := by
    unfold angleLaw
    infer_instance
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F ↦ ?_
  have hR : ∫ x, F x ∂angleLaw.map (fun θ ↦ (Real.cos θ, Real.sin θ)) =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), F (Real.cos θ, Real.sin θ) := by
    rw [integral_map (by fun_prop) F.continuous.aestronglyMeasurable, angleLaw,
      ProbabilityTheory.cond, integral_smul_measure, Real.volume_Icc, sub_zero, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (by positivity), integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by positivity), smul_eq_mul]
  have hsplit : ∫ θ in (0 : ℝ)..(2 * Real.pi), F (Real.cos θ, Real.sin θ) =
      (∫ θ in (0 : ℝ)..Real.pi, F (Real.cos θ, Real.sin θ)) +
        ∫ θ in (0 : ℝ)..Real.pi, F (Real.cos θ, -Real.sin θ) := by
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := Real.pi)
      (fun θ ↦ F (Real.cos θ, Real.sin θ)) (2 * Real.pi)
    simp only [Real.cos_two_pi_sub, Real.sin_two_pi_sub, sub_zero] at h
    rw [h, show 2 * Real.pi - Real.pi = Real.pi by ring]
    exact (intervalIntegral.integral_add_adjacent_intervals (hF' F (by fun_prop) _ _)
      (hF' F (by fun_prop) _ _)).symm
  have hint : Integrable (fun p : (ℝ × ℝ) × ℝ ↦ F (vonNeumannPoint p.1 p.2))
      ((volume[|quarterDisc]).prod (uniformOn {1, -1})) :=
    Integrable.of_bound
      (F.continuous.measurable.comp measurable_vonNeumannPoint).aestronglyMeasurable ‖F‖
      (ae_of_all _ fun p ↦ F.norm_coe_le_norm _)
  rw [hR, hsplit, integral_map measurable_vonNeumannPoint.aemeasurable
    F.continuous.aestronglyMeasurable, integral_prod _ hint]
  have hinner (u : ℝ × ℝ) : ∫ ε, F (vonNeumannPoint u ε) ∂uniformOn {1, -1} =
      (F (vonNeumannPoint u 1) + F (vonNeumannPoint u (-1))) / 2 := by
    rw [uniformOn_signs, integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
      (integrable_dirac (by simp)), integral_dirac, integral_dirac]
    simp
    ring
  simp only [hinner]
  rw [ProbabilityTheory.cond, integral_smul_measure, integral_quarterDisc
    (g := fun ψ ↦ (F (Real.cos (2 * ψ), Real.sin (2 * ψ)) +
      F (Real.cos (2 * ψ), -Real.sin (2 * ψ))) / 2)
    (fun r ψ hr ↦ by simp only [vonNeumannPoint_polar hr, one_mul, neg_one_mul]),
    intervalIntegral.integral_comp_mul_left
      (fun θ ↦ (F (Real.cos θ, Real.sin θ) + F (Real.cos θ, -Real.sin θ)) / 2) two_ne_zero,
    intervalIntegral.integral_div, intervalIntegral.integral_add (hF' F (by fun_prop) _ _)
      (hF' F (by fun_prop) _ _), volume_quarterDisc, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity), mul_zero, mul_div_cancel₀ _ (two_ne_zero' ℝ)]
  simp only [smul_eq_mul]
  field_simp
  ring

/-! ### Von Neumann's method -/

/-- **Von Neumann's method** (`3:vonneumann`), p. 107: let `U n = (U₁, U₂)` be independent pairs of
independent variables uniformly distributed on `[0, 1]`, and let `T` be the first `n` with
`U₁² + U₂² ≤ 1`, which exists with probability one. With a sign `ε` chosen at random, the pair
computed from `U T` is distributed as `(cos θ, sin θ)` with `θ` uniformly distributed on
`[0, 2π]`. -/
theorem vonNeumann_method {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    {U : ℕ → Ω → ℝ × ℝ}
    (hU : ∀ n, HasLaw (U n) (volume[|Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1]) Pr)
    (hind : iIndepFun U Pr) {ε : Ω → ℝ} (hε : HasLaw ε (uniformOn {1, -1}) Pr)
    (hεU : IndepFun ε (fun ω n ↦ U n ω) Pr) {T : Ω → ℕ}
    (hT : ∀ ω, T ω = sInf {n | (U n ω).1 ^ 2 + (U n ω).2 ^ 2 ≤ 1}) :
    (∀ᵐ ω ∂Pr, ∃ n, (U n ω).1 ^ 2 + (U n ω).2 ^ 2 ≤ 1) ∧
      HasLaw (fun ω ↦ vonNeumannPoint (U (T ω) ω) (ε ω))
        (angleLaw.map fun θ ↦ (Real.cos θ, Real.sin θ)) Pr := by
  have hpi := Real.pi_pos
  have hsq : MeasurableSet (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    measurableSet_Icc.prod measurableSet_Icc
  have hvol : volume (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) = 1 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    simp
  have hν : IsProbabilityMeasure (volume[|Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1]) :=
    (hU 0).isProbabilityMeasure_iff.1 inferInstance
  have h0 : volume[|Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1]
      {u : ℝ × ℝ | u.1 ^ 2 + u.2 ^ 2 ≤ 1} ≠ 0 := by
    rw [cond_apply hsq, hvol, inv_one, one_mul]
    change volume quarterDisc ≠ 0
    rw [volume_quarterDisc]
    simpa using by positivity
  have hseq : HasLaw (fun ω n ↦ U n ω)
      (Measure.infinitePi fun _ ↦ volume[|Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1]) Pr :=
    hind.hasLaw_infinitePi hU (aemeasurable_pi_iff.2 fun n ↦ (hU n).aemeasurable)
  constructor
  · have h := ae_exists_mem measurableSet_disc h0
    rw [← hseq.map_eq] at h
    exact ae_of_ae_map hseq.aemeasurable h
  · have hfirst := measurable_firstValue measurableSet_disc
    have hlaw : HasLaw (fun ω ↦ U (T ω) ω) (volume[|quarterDisc]) Pr := by
      have h : HasLaw (fun u : ℕ → ℝ × ℝ ↦ u (sInf {n | u n ∈ {u | u.1 ^ 2 + u.2 ^ 2 ≤ 1}}))
          (volume[|quarterDisc])
          (Measure.infinitePi fun _ ↦ volume[|Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1]) := by
        refine ⟨hfirst.aemeasurable, ?_⟩
        rw [map_firstValue measurableSet_disc h0,
          cond_cond_eq_cond_inter' hsq measurableSet_disc (by rw [hvol]; exact ENNReal.one_ne_top)]
        rfl
      simp only [hT]
      exact h.comp hseq
    have hindep : IndepFun (fun ω ↦ U (T ω) ω) ε Pr := by
      simp only [hT]
      exact (hεU.comp measurable_id hfirst).symm
    have hpair := hindep.hasLaw_prod hlaw hε
    exact HasLaw.comp ⟨measurable_vonNeumannPoint.aemeasurable, map_vonNeumannPoint⟩ hpair

end Hastings1970
