module

public import Hastings1970.DependentSamples.Multidimensional
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Distributions.Gamma

/-! # Section 2.4, Example 3: distributions on an ordered domain

A distribution on `0 ≤ x_1 ≤ ⋯ ≤ x_d < ∞` is sampled by moving the co-ordinates in a fixed sequence,
each inside the interval that its neighbours leave to it. -/

@[expose] public section

namespace Hastings1970

open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal


variable {n : ℕ}

/-- The domain `0 ≤ x_1 ≤ ⋯ ≤ x_d < ∞` of Example 3, `d = n + 1`; the co-ordinates are numbered from
`0`. -/
def orderedDomain (n : ℕ) : Set (Fin (n + 1) → ℝ) := {x | 0 ≤ x 0 ∧ Monotone x}

/-- The accepted moves of the co-ordinate `k`: the new value `z` of `x_k` has the proposal density
`q(x, z)` and is accepted with probability `α(x, x')`, where `x'` is `x` with `z` for `x_k`. -/
noncomputable def coordinateMoves (k : Fin (n + 1)) (q : (Fin (n + 1) → ℝ) → ℝ → ℝ≥0∞)
    (α : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ≥0∞) :
    Kernel (Fin (n + 1) → ℝ) (Fin (n + 1) → ℝ) :=
  (Kernel.id ×ₖ Kernel.withDensity (Kernel.const _ (volume : Measure ℝ))
    fun x z ↦ q x z * α x (Function.update x k z)).map fun y ↦ Function.update y.1 k y.2

section CoordinateMoves

variable {k : Fin (n + 1)} {q : (Fin (n + 1) → ℝ) → ℝ → ℝ≥0∞}
  {α : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ≥0∞}

/-- The proposal density times the acceptance probability is measurable in `x` and the new value
`z` together. -/
private theorem measurable_moveDensity (hq : Measurable (Function.uncurry q))
    (hα : Measurable (Function.uncurry α)) :
    Measurable (Function.uncurry fun x z ↦ q x z * α x (Function.update x k z)) :=
  hq.mul (hα.comp (measurable_fst.prodMk measurable_update'))

/-- The new values of a co-ordinate have total mass at most `1`. -/
private theorem isFiniteKernel_moveValues (hq : Measurable (Function.uncurry q))
    (hq1 : ∀ x, ∫⁻ z, q x z ≤ 1) (hα : Measurable (Function.uncurry α)) (hα1 : ∀ x x', α x x' ≤ 1) :
    IsFiniteKernel (Kernel.withDensity (Kernel.const _ (volume : Measure ℝ))
      fun x z ↦ q x z * α x (Function.update x k z)) := by
  refine ⟨1, ENNReal.one_lt_top, fun x ↦ ?_⟩
  rw [Kernel.withDensity_apply' _ (measurable_moveDensity hq hα), Kernel.const_apply,
    setLIntegral_univ]
  exact (lintegral_mono fun z ↦ mul_le_of_le_one_right' (hα1 _ _)).trans (hq1 x)

/-- The probability of proposing and accepting a new value of `x_k` that takes `x` into `B`. -/
private theorem coordinateMoves_apply (hq : Measurable (Function.uncurry q))
    (hq1 : ∀ x, ∫⁻ z, q x z ≤ 1) (hα : Measurable (Function.uncurry α)) (hα1 : ∀ x x', α x x' ≤ 1)
    (x : Fin (n + 1) → ℝ) {B : Set (Fin (n + 1) → ℝ)} (hB : MeasurableSet B) :
    coordinateMoves k q α x B =
      ∫⁻ z in Function.update x k ⁻¹' B, q x z * α x (Function.update x k z) := by
  have := isFiniteKernel_moveValues (k := k) hq hq1 hα hα1
  rw [coordinateMoves, Kernel.map_apply' _ measurable_update' _ hB,
    Kernel.id_prod_apply' _ _ (measurable_update' hB),
    Kernel.withDensity_apply' _ (measurable_moveDensity hq hα), Kernel.const_apply]
  rfl

/-- The accepted moves of a co-ordinate have total probability at most `1`. -/
private theorem coordinateMoves_univ_le (hq : Measurable (Function.uncurry q))
    (hq1 : ∀ x, ∫⁻ z, q x z ≤ 1) (hα : Measurable (Function.uncurry α)) (hα1 : ∀ x x', α x x' ≤ 1)
    (x : Fin (n + 1) → ℝ) : coordinateMoves k q α x Set.univ ≤ 1 := by
  rw [coordinateMoves_apply hq hq1 hα hα1 x .univ, Set.preimage_univ, setLIntegral_univ]
  exact (lintegral_mono fun z ↦ mul_le_of_le_one_right' (hα1 _ _)).trans (hq1 x)

private theorem isFiniteKernel_coordinateMoves (hq : Measurable (Function.uncurry q))
    (hq1 : ∀ x, ∫⁻ z, q x z ≤ 1) (hα : Measurable (Function.uncurry α))
    (hα1 : ∀ x x', α x x' ≤ 1) : IsFiniteKernel (coordinateMoves k q α) :=
  ⟨1, ENNReal.one_lt_top, coordinateMoves_univ_le hq hq1 hα hα1⟩

/-- **Exchange of the old and the new value of a co-ordinate**: the volume of `ℝ^d` splits at the
co-ordinate `k`, and by Tonelli's theorem `x_k` and the new value `z` can be exchanged. -/
private theorem lintegral_exchange (k : Fin (n + 1)) {F : (Fin (n + 1) → ℝ) → ℝ → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    ∫⁻ x, ∫⁻ z, F x z = ∫⁻ x, ∫⁻ z, F (Function.update x k z) (x k) := by
  have hF' : Measurable (Function.uncurry fun x z ↦ F (Function.update x k z) (x k)) :=
    hF.comp (measurable_update'.prodMk ((measurable_pi_apply k).comp measurable_fst))
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) k).symm
  have key {G : (Fin (n + 1) → ℝ) → ℝ → ℝ≥0∞} (hG : Measurable (Function.uncurry G)) :
      ∫⁻ x, ∫⁻ z, G x z = ∫⁻ y : Fin n → ℝ, ∫⁻ s, ∫⁻ z, G (k.insertNth s y) z := by
    have hG' : Measurable fun x ↦ ∫⁻ z, G x z := hG.lintegral_prod_right'
    rw [← (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) k).symm.lintegral_comp hG']
    exact lintegral_prod_symm' _ (hG'.comp e.measurable)
  rw [key hF, key hF']
  refine lintegral_congr fun y ↦ ?_
  have hm : Measurable (Function.uncurry fun s z ↦ F (k.insertNth s y) z) :=
    hF.comp ((e.measurable.comp (measurable_fst.prodMk measurable_const)).prodMk measurable_snd)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp only [Fin.update_insertNth, Fin.insertNth_apply_same]

/-- **Moves of one co-ordinate**: if the flow `p(x) q(x, z) α(x, x')` from `x` to `x'`, `x'` with
`z` for `x_k`, equals the flow `p(x') q(x', x_k) α(x', x)` from `x'` to `x`, the accepted moves
satisfy the reversibility condition with respect to `p dx`. -/
private theorem isReversible_coordinateMoves {p : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hp : Measurable p)
    (hq : Measurable (Function.uncurry q)) (hq1 : ∀ x, ∫⁻ z, q x z ≤ 1)
    (hα : Measurable (Function.uncurry α)) (hα1 : ∀ x x', α x x' ≤ 1)
    (h : ∀ x z, p x * (q x z * α x (Function.update x k z)) =
      p (Function.update x k z) *
        (q (Function.update x k z) (x k) * α (Function.update x k z) x)) :
    (coordinateMoves k q α).IsReversible (volume.withDensity p) := by
  have hm := measurable_moveDensity (k := k) hq hα
  have hu : Measurable fun y : (Fin (n + 1) → ℝ) × ℝ ↦ Function.update y.1 k y.2 :=
    measurable_update'
  let F (B C : Set (Fin (n + 1) → ℝ)) (x : Fin (n + 1) → ℝ) (z : ℝ) : ℝ≥0∞ :=
    (Prod.fst ⁻¹' B ∩ (fun y ↦ Function.update y.1 k y.2) ⁻¹' C).indicator
      (fun y ↦ p y.1 * (q y.1 y.2 * α y.1 (Function.update y.1 k y.2))) (x, z)
  have hF {B C : Set (Fin (n + 1) → ℝ)} (hB : MeasurableSet B) (hC : MeasurableSet C) :
      Measurable (Function.uncurry (F B C)) :=
    ((hp.comp measurable_fst).mul hm).indicator ((measurable_fst hB).inter (hu hC))
  have key {B C : Set (Fin (n + 1) → ℝ)} (hB : MeasurableSet B) (hC : MeasurableSet C) :
      ∫⁻ x in B, coordinateMoves k q α x C ∂volume.withDensity p = ∫⁻ x, ∫⁻ z, F B C x z := by
    rw [setLIntegral_withDensity_eq_setLIntegral_mul volume hp
      ((coordinateMoves k q α).measurable_coe hC) hB, ← lintegral_indicator hB]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ B
    · have hmx : Measurable fun z ↦ q x z * α x (Function.update x k z) :=
        hm.comp measurable_prodMk_left
      rw [Set.indicator_of_mem hx, Pi.mul_apply, coordinateMoves_apply hq hq1 hα hα1 x hC,
        ← lintegral_const_mul _ hmx, ← lintegral_indicator (measurable_update x hC)]
      refine lintegral_congr fun z ↦ ?_
      by_cases hz : Function.update x k z ∈ C <;> simp [F, hx, hz]
    · simp [F, hx]
  intro B C hB hC
  rw [key hB hC, key hC hB, lintegral_exchange k (hF hB hC)]
  refine lintegral_congr fun x ↦ lintegral_congr fun z ↦ ?_
  have := h x z
  by_cases hx : x ∈ C <;> by_cases hz : Function.update x k z ∈ B <;> simp [F, hx, hz, this]

/-- Completing the accepted moves of one co-ordinate, with equal flows from `x` to `x'` and from
`x'` to `x`, gives a Markov kernel that satisfies the reversibility condition. -/
private theorem completeKernel_coordinateMoves {p : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hp : Measurable p)
    (hq : Measurable (Function.uncurry q)) (hq1 : ∀ x, ∫⁻ z, q x z ≤ 1)
    (hα : Measurable (Function.uncurry α)) (hα1 : ∀ x x', α x x' ≤ 1)
    (h : ∀ x z, p x * (q x z * α x (Function.update x k z)) =
      p (Function.update x k z) *
        (q (Function.update x k z) (x k) * α (Function.update x k z) x)) :
    IsMarkovKernel (completeKernel (coordinateMoves k q α)) ∧
      (completeKernel (coordinateMoves k q α)).IsReversible (volume.withDensity p) := by
  have := isFiniteKernel_coordinateMoves (k := k) hq hq1 hα hα1
  have hA := coordinateMoves_univ_le (k := k) hq hq1 hα hα1
  exact ⟨isMarkovKernel_completeKernel hA,
    isReversible_completeKernel (isReversible_coordinateMoves hp hq hq1 hα hα1 h)⟩

end CoordinateMoves

/-- The value `x_{k-1}` below the co-ordinate `k`, with `x_0 = 0` in the paper's numbering. -/
noncomputable def lowerNeighbour (k : Fin (n + 1)) (x : Fin (n + 1) → ℝ) : ℝ :=
  if h : k = 0 then 0 else x (k.pred h).castSucc

/-- The uniform density on the interval `[a, b]`. -/
noncomputable def uniformDensity (a b z : ℝ) : ℝ≥0∞ :=
  if z ∈ Set.Icc a b then ENNReal.ofReal (1 / (b - a)) else 0

/-- The value `x_{k-1}` does not depend on `x_k`. -/
private theorem lowerNeighbour_update (k : Fin (n + 1)) (x : Fin (n + 1) → ℝ) (z : ℝ) :
    lowerNeighbour k (Function.update x k z) = lowerNeighbour k x := by
  unfold lowerNeighbour
  split_ifs with h
  · rfl
  · exact Function.update_of_ne (Fin.castSucc_pred_lt h).ne _ _

@[fun_prop]
private theorem measurable_lowerNeighbour (k : Fin (n + 1)) : Measurable (lowerNeighbour k) := by
  unfold lowerNeighbour
  split_ifs with h <;> fun_prop

/-- On the ordered domain, `x_{k-1} ≤ x_k`. -/
private theorem lowerNeighbour_le {x : Fin (n + 1) → ℝ} (hx : x ∈ orderedDomain n)
    (k : Fin (n + 1)) : lowerNeighbour k x ≤ x k := by
  unfold lowerNeighbour
  split_ifs with h
  · exact h ▸ hx.1
  · exact hx.2 (Fin.castSucc_pred_lt h).le

private theorem uniformDensity_of_mem {a b z : ℝ} (h : z ∈ Set.Icc a b) :
    uniformDensity a b z = ENNReal.ofReal (1 / (b - a)) := ite_eq_left h

private theorem uniformDensity_of_notMem {a b z : ℝ} (h : z ∉ Set.Icc a b) :
    uniformDensity a b z = 0 := ite_eq_right h

private theorem uniformDensity_ne_top (a b z : ℝ) : uniformDensity a b z ≠ ∞ := by
  unfold uniformDensity
  split_ifs <;> simp

@[fun_prop]
private theorem measurable_uniformDensity {Y : Type*} [MeasurableSpace Y] {a b z : Y → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hz : Measurable z) :
    Measurable fun y ↦ uniformDensity (a y) (b y) (z y) :=
  Measurable.ite ((measurableSet_le ha hz).inter (measurableSet_le hz hb)) (by fun_prop)
    measurable_const

/-- The uniform density has total mass `1` if `a < b`, and `0` otherwise. -/
private theorem lintegral_uniformDensity_le (a b : ℝ) : ∫⁻ z, uniformDensity a b z ≤ 1 := by
  have h : uniformDensity a b = (Set.Icc a b).indicator fun _ ↦ ENNReal.ofReal (1 / (b - a)) := by
    ext z
    simp [uniformDensity, Set.indicator_apply]
  rw [h, lintegral_indicator_const measurableSet_Icc, Real.volume_Icc]
  rcases lt_or_ge a b with hab | hab
  · have : 0 < b - a := sub_pos.2 hab
    rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel this.ne', ENNReal.ofReal_one]
  · simp [ENNReal.ofReal_of_nonpos (sub_nonpos.2 hab)]

/-- With the acceptance probability `min(1, b / a)`, the flow `a min(1, b / a)` is `min(a, b)`. -/
private theorem mul_min_one_div {a b : ℝ≥0∞} (ha : a ≠ ∞) : a * min 1 (b / a) = min a b := by
  rcases eq_or_ne a 0 with rfl | h0
  · simp
  · rw [mul_min, mul_one, ENNReal.mul_div_cancel h0 ha]

/-- The move of the co-ordinate `k ≠ d` in Example 3: `x'_k` is uniformly distributed on
`(x_{k-1}, x_{k+1})` and the test ratio is `p(x') / p(x)`. -/
noncomputable def innerMove (p : (Fin (n + 1) → ℝ) → ℝ≥0∞) (k : Fin n) :
    Kernel (Fin (n + 1) → ℝ) (Fin (n + 1) → ℝ) :=
  completeKernel (coordinateMoves k.castSucc
    (fun x z ↦ uniformDensity (lowerNeighbour k.castSucc x) (x k.succ) z)
    fun x x' ↦ min 1 (p x' / p x))

/-- The move of the co-ordinate `d` in Example 3: `x'_d` is uniformly distributed on
`[½ (x_{d-1} + x_d), 2 x_d - x_{d-1}]` and the test ratio is
`{p(x') (x_d - x_{d-1})} / {p(x) (x'_d - x_{d-1})}`. -/
noncomputable def lastMove (p : (Fin (n + 1) → ℝ) → ℝ≥0∞) :
    Kernel (Fin (n + 1) → ℝ) (Fin (n + 1) → ℝ) :=
  completeKernel (coordinateMoves (Fin.last n)
    (fun x z ↦ uniformDensity ((lowerNeighbour (Fin.last n) x + x (Fin.last n)) / 2)
      (2 * x (Fin.last n) - lowerNeighbour (Fin.last n) x) z)
    fun x x' ↦ min 1
      ((p x' * ENNReal.ofReal (x (Fin.last n) - lowerNeighbour (Fin.last n) x)) /
        (p x * ENNReal.ofReal (x' (Fin.last n) - lowerNeighbour (Fin.last n) x))))

/-- **The test ratios of Example 3** (`2.4:order-ratios`), p. 102: for the moves of `innerMove` and
`lastMove` that can be made, from `x` to `x'` with `z` for the co-ordinate, the ratio
`{p(x') q(x', x)} / {p(x) q(x, x')}` is `p(x') / p(x)` for `k ≠ d` and
`{p(x') (x_d - x_{d-1})} / {p(x) (x'_d - x_{d-1})}` for `k = d`. -/
theorem example3_testRatio (p : (Fin (n + 1) → ℝ) → ℝ≥0∞) (x : Fin (n + 1) → ℝ) (z : ℝ) :
    (∀ k : Fin n, let l := lowerNeighbour k.castSucc x
      let x' := Function.update x k.castSucc z
      l < x k.succ → x k.castSucc ∈ Set.Icc l (x k.succ) → z ∈ Set.Icc l (x k.succ) →
        (p x' * uniformDensity l (x k.succ) (x k.castSucc)) /
          (p x * uniformDensity l (x k.succ) z) = p x' / p x) ∧
    (let l := lowerNeighbour (Fin.last n) x
      let u := x (Fin.last n)
      let x' := Function.update x (Fin.last n) z
      l < u → z ∈ Set.Icc ((l + u) / 2) (2 * u - l) →
        (p x' * uniformDensity ((l + z) / 2) (2 * z - l) u) /
            (p x * uniformDensity ((l + u) / 2) (2 * u - l) z) =
          (p x' * ENNReal.ofReal (u - l)) / (p x * ENNReal.ofReal (z - l))) := by
  refine ⟨fun k ↦ ?_, ?_⟩
  · intro l x' hl hx hz
    have h : 0 < 1 / (x k.succ - l) := one_div_pos.2 (sub_pos.2 hl)
    rw [uniformDensity_of_mem hx, uniformDensity_of_mem hz]
    exact ENNReal.mul_div_mul_right _ _ (ENNReal.ofReal_pos.2 h).ne' ENNReal.ofReal_ne_top
  · intro l u x' hl hz
    have hu : 0 < u - l := sub_pos.2 hl
    have hz' : 0 < z - l := by linarith [hz.1]
    have hU : ENNReal.ofReal (u - l) ≠ 0 := (ENNReal.ofReal_pos.2 hu).ne'
    have hZ : ENNReal.ofReal (z - l) ≠ 0 := (ENNReal.ofReal_pos.2 hz').ne'
    have h0 : ENNReal.ofReal (2 / 3) ≠ 0 := (ENNReal.ofReal_pos.2 (by norm_num)).ne'
    have key {s : ℝ} (hs : 0 < s - l) : ENNReal.ofReal (1 / (2 * s - l - (l + s) / 2)) *
        ENNReal.ofReal (s - l) = ENNReal.ofReal (2 / 3) := by
      have h3 : 2 * s - l - (l + s) / 2 = 3 / 2 * (s - l) := by ring
      rw [h3, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    have hu' : u ∈ Set.Icc ((l + z) / 2) (2 * z - l) :=
      ⟨by linarith [hz.2], by linarith [hz.1]⟩
    rw [uniformDensity_of_mem hu', uniformDensity_of_mem hz,
      ← ENNReal.mul_div_mul_right _ _ (mul_ne_zero hU hZ)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
      ← ENNReal.mul_div_mul_right (p x' * ENNReal.ofReal (u - l)) _ h0 ENNReal.ofReal_ne_top]
    congr 1
    · rw [← key hz']
      ring
    · rw [← key hu]
      ring

/-- The flow of the move of the co-ordinate `k ≠ d` from `x` to `x'` is `min(p(x), p(x'))` times the
uniform density, which has the same value at the old and the new value of `x_k`. -/
private theorem innerMove_flow {p : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hp' : ∀ x, p x ≠ ∞)
    (hdom : ∀ x, x ∉ orderedDomain n → p x = 0) (k : Fin n) {x x' : Fin (n + 1) → ℝ} {z : ℝ}
    (hx' : x' = Function.update x k.castSucc z) :
    p x * (uniformDensity (lowerNeighbour k.castSucc x) (x k.succ) z * min 1 (p x' / p x)) =
      p x' * (uniformDensity (lowerNeighbour k.castSucc x') (x' k.succ) (x k.castSucc) *
        min 1 (p x / p x')) := by
  have hl : lowerNeighbour k.castSucc x' = lowerNeighbour k.castSucc x := by
    rw [hx', lowerNeighbour_update]
  have hu : x' k.succ = x k.succ := by
    rw [hx', Function.update_of_ne (Fin.castSucc_lt_succ).ne']
  have hz : x' k.castSucc = z := by rw [hx', Function.update_self]
  rw [mul_left_comm, mul_min_one_div (hp' x), mul_left_comm (p x'), mul_min_one_div (hp' x'),
    min_comm (p x')]
  rcases eq_or_ne (p x) 0 with h0 | h0
  · simp [h0]
  rcases eq_or_ne (p x') 0 with h0' | h0'
  · simp [h0']
  have hx := not_not.1 (mt (hdom x) h0)
  have hx'' := not_not.1 (mt (hdom x') h0')
  rw [hl, hu, uniformDensity_of_mem ⟨lowerNeighbour_le hx _, hx.2 (Fin.castSucc_lt_succ).le⟩,
    uniformDensity_of_mem ⟨hl ▸ hz ▸ lowerNeighbour_le hx'' _,
      hz ▸ hu ▸ hx''.2 (Fin.castSucc_lt_succ).le⟩]

/-- With `l = x_{d-1}` and `u = x_d`, the proposal density of the co-ordinate `d` is zero at every
`z ≥ l`, unless `l < u` and `l < z`: if `u = l`, the interval `[½ (l + u), 2u - l]` is a point. -/
private theorem uniformDensity_last_eq_zero {l u z : ℝ} (hz : l ≤ z) (h : ¬ (l < u ∧ l < z)) :
    uniformDensity ((l + u) / 2) (2 * u - l) z = 0 := by
  by_cases hm : z ∈ Set.Icc ((l + u) / 2) (2 * u - l)
  · have h1 : u = l := by
      by_contra hne
      have hlu : l < u := lt_of_le_of_ne (by linarith [hm.2]) (Ne.symm hne)
      exact h ⟨hlu, by linarith [hm.1]⟩
    rw [uniformDensity_of_mem hm, h1, show 2 * l - l - (l + l) / 2 = 0 by ring]
    simp
  · exact uniformDensity_of_notMem hm

/-- The flow of the move of the co-ordinate `d` from `x` to `x'` is the minimum of
`p(x) q(x, x')` and `p(x') q(x', x)`. -/
private theorem lastMove_flow {p : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hp' : ∀ x, p x ≠ ∞)
    (hdom : ∀ x, x ∉ orderedDomain n → p x = 0) {x x' : Fin (n + 1) → ℝ} {z : ℝ}
    (hx' : x' = Function.update x (Fin.last n) z) :
    p x * (uniformDensity ((lowerNeighbour (Fin.last n) x + x (Fin.last n)) / 2)
        (2 * x (Fin.last n) - lowerNeighbour (Fin.last n) x) z * min 1
        ((p x' * ENNReal.ofReal (x (Fin.last n) - lowerNeighbour (Fin.last n) x)) /
          (p x * ENNReal.ofReal (x' (Fin.last n) - lowerNeighbour (Fin.last n) x)))) =
      p x' * (uniformDensity ((lowerNeighbour (Fin.last n) x' + x' (Fin.last n)) / 2)
        (2 * x' (Fin.last n) - lowerNeighbour (Fin.last n) x') (x (Fin.last n)) * min 1
        ((p x * ENNReal.ofReal (x' (Fin.last n) - lowerNeighbour (Fin.last n) x')) /
          (p x' * ENNReal.ofReal (x (Fin.last n) - lowerNeighbour (Fin.last n) x')))) := by
  have hl : lowerNeighbour (Fin.last n) x' = lowerNeighbour (Fin.last n) x := by
    rw [hx', lowerNeighbour_update]
  have hz : x' (Fin.last n) = z := by rw [hx', Function.update_self]
  have hx : x = Function.update x' (Fin.last n) (x (Fin.last n)) := by simp [hx']
  rcases eq_or_ne (p x) 0 with h0 | h0
  · simp [h0]
  rcases eq_or_ne (p x') 0 with h0' | h0'
  · simp [h0']
  have h1 := lowerNeighbour_le (not_not.1 (mt (hdom x) h0)) (Fin.last n)
  have h2 := lowerNeighbour_le (not_not.1 (mt (hdom x') h0')) (Fin.last n)
  have hr := (example3_testRatio p x z).2
  have hr' := (example3_testRatio p x' (x (Fin.last n))).2
  simp only [← hx', ← hx, hl, hz] at h2 hr hr' ⊢
  set l := lowerNeighbour (Fin.last n) x
  set u := x (Fin.last n)
  by_cases hlt : l < u ∧ l < z
  · by_cases hm : z ∈ Set.Icc ((l + u) / 2) (2 * u - l)
    · have hm' : u ∈ Set.Icc ((l + z) / 2) (2 * z - l) :=
        ⟨by linarith [hm.2], by linarith [hm.1]⟩
      rw [← hr hlt.1 hm, ← hr' hlt.2 hm', ← mul_assoc, ← mul_assoc,
        mul_min_one_div (ENNReal.mul_ne_top (hp' _) (uniformDensity_ne_top _ _ _)),
        mul_min_one_div (ENNReal.mul_ne_top (hp' _) (uniformDensity_ne_top _ _ _)), min_comm]
    · have hm' : u ∉ Set.Icc ((l + z) / 2) (2 * z - l) := fun hm' ↦
        hm ⟨by linarith [hm'.2], by linarith [hm'.1]⟩
      simp [uniformDensity_of_notMem hm, uniformDensity_of_notMem hm']
  · rw [uniformDensity_last_eq_zero h2 hlt, uniformDensity_last_eq_zero h1 (mt And.symm hlt)]
    simp

/-- **Example 3** (`2.4:order`), p. 102: for a distribution with density `p` on the domain `0 ≤ x_1
≤ ⋯ ≤ x_d`, the move of each co-ordinate `k ≠ d`, with the test ratio `p(x') / p(x)`, and the move
of the co-ordinate `d`, with the test ratio `{p(x') (x_d - x_{d-1})} / {p(x) (x'_d - x_{d-1})}`,
satisfy the reversibility condition, so the distribution is stationary for each, and for the process
that makes them in turn. The density `p` need not be normalized.

Departure from the paper: the paper takes the test ratios from Metropolis's method with densities. A
move of one co-ordinate has no density with respect to the volume, so the reversibility condition is
proved for these moves directly, by integrating over the other co-ordinates. -/
theorem example3 {p : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hp : Measurable p) (hp' : ∀ x, p x ≠ ∞)
    (hdom : ∀ x, x ∉ orderedDomain n → p x = 0) :
    (∀ k : Fin n, IsMarkovKernel (innerMove p k) ∧
      (innerMove p k).IsReversible (volume.withDensity p)) ∧
    IsMarkovKernel (lastMove p) ∧ (lastMove p).IsReversible (volume.withDensity p) ∧
    ((List.ofFn (innerMove p) ++ [lastMove p]).foldl (fun K P ↦ P ∘ₖ K) Kernel.id).Invariant
      (volume.withDensity p) := by
  have hinner (k : Fin n) : IsMarkovKernel (innerMove p k) ∧
      (innerMove p k).IsReversible (volume.withDensity p) := by
    refine completeKernel_coordinateMoves hp ?_ (fun x ↦ lintegral_uniformDensity_le _ _) ?_
      (fun x x' ↦ min_le_left _ _) fun x z ↦ innerMove_flow hp' hdom k rfl
    · exact measurable_uniformDensity (by fun_prop) (by fun_prop) (by fun_prop)
    · exact measurable_const.min ((hp.comp measurable_snd).div (hp.comp measurable_fst))
  have hlast : IsMarkovKernel (lastMove p) ∧
      (lastMove p).IsReversible (volume.withDensity p) := by
    refine completeKernel_coordinateMoves hp ?_ (fun x ↦ lintegral_uniformDensity_le _ _) ?_
      (fun x x' ↦ min_le_left _ _) fun x z ↦ lastMove_flow hp' hdom rfl
    · exact measurable_uniformDensity (by fun_prop) (by fun_prop) (by fun_prop)
    · exact measurable_const.min (Measurable.div (by fun_prop) (by fun_prop))
  refine ⟨hinner, hlast.1, hlast.2, product_invariant _ fun P hP ↦ ?_⟩
  rw [List.mem_append, List.mem_ofFn, List.mem_singleton] at hP
  obtain ⟨k, rfl⟩ | rfl := hP
  · have := (hinner k).1
    exact (hinner k).2.invariant
  · have := hlast.1
    exact hlast.2.invariant

/-- The density of Example 3 (ii) up to its normalizing constant, on `0 ≤ x_1 ≤ ⋯ ≤ x_d`: `∏ᵢ
β_i^{β_i} x_i^{β_i - 1} exp(-β_i x_i) / Γ(β_i)`.

Departure from the paper, a misprint: the paper has `x_i` for `x_1` in the domain. -/
noncomputable def gammaOrderDensity (β x : Fin (n + 1) → ℝ) : ℝ≥0∞ :=
  Set.indicator (orderedDomain n) (fun x ↦ ENNReal.ofReal
    (∏ i, β i ^ β i * x i ^ (β i - 1) * Real.exp (-(β i * x i)) / Real.Gamma (β i))) x

private theorem measurableSet_orderedDomain (n : ℕ) : MeasurableSet (orderedDomain n) := by
  have h : orderedDomain n = {x | 0 ≤ x 0} ∩ ⋂ i : Fin n, {x | x i.castSucc ≤ x i.succ} := by
    ext x
    simp [orderedDomain, Fin.monotone_iff_le_succ]
  rw [h]
  exact (measurableSet_le measurable_const (measurable_pi_apply _)).inter
    (.iInter fun i ↦ measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _))

/-- On the ordered domain the density of Example 3 (ii) is the product of the densities of Gamma
distributions with shape and rate `β_i`. -/
private theorem gammaOrderDensity_eq (β : Fin (n + 1) → ℝ) :
    gammaOrderDensity β =
      (orderedDomain n).indicator fun x ↦ ENNReal.ofReal (∏ i, gammaPDFReal (β i) (β i) (x i)) := by
  ext x
  by_cases hx : x ∈ orderedDomain n
  · rw [gammaOrderDensity, Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    refine congrArg _ (prod_congr rfl fun i _ ↦ ?_)
    rw [gammaPDFReal, ite_eq_left (hx.1.trans (hx.2 (Fin.zero_le i)))]
    ring
  · rw [gammaOrderDensity, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]

/-- The co-ordinate densities of Example 3 (ii) are integrable: their integrals are Gamma
integrals. -/
private theorem integrable_gammaPDFReal {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Integrable (gammaPDFReal a r) := by
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (gammaPDFReal_nonneg ha hr))]
  exact (lintegral_gammaPDF_eq_one ha hr).trans_lt ENNReal.one_lt_top

/-- **Example 3 (ii)** (`2.4:gamma-order`), p. 102: for positive constants `β_i` there is a
normalizing constant `c`, `0 < c < ∞`, for which `c ∏ᵢ β_i^{β_i} x_i^{β_i - 1} exp(-β_i x_i) /
Γ(β_i)` is a probability density on `0 ≤ x_1 ≤ ⋯ ≤ x_d`. -/
theorem gammaOrderDensity_normalizable {β : Fin (n + 1) → ℝ} (hβ : ∀ i, 0 < β i) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ ∫⁻ x, c * gammaOrderDensity β x = 1 := by
  have hm : Measurable (gammaOrderDensity β) := by
    rw [gammaOrderDensity_eq β]
    exact Measurable.indicator (by fun_prop) (measurableSet_orderedDomain n)
  have htop : ∫⁻ x, gammaOrderDensity β x ≠ ∞ := by
    have h : Integrable fun x : Fin (n + 1) → ℝ ↦ ∏ i, gammaPDFReal (β i) (β i) (x i) :=
      Integrable.fintype_prod_dep fun i ↦ integrable_gammaPDFReal (hβ i) (hβ i)
    refine ((lintegral_mono fun x ↦ ?_).trans_lt h.lintegral_lt_top).ne
    rw [gammaOrderDensity_eq β]
    exact Set.indicator_le_self _ _ x
  have h0 : ∫⁻ x, gammaOrderDensity β x ≠ 0 := by
    let U : Set (Fin (n + 1) → ℝ) := {x | 0 < x 0} ∩ ⋂ i : Fin n, {x | x i.castSucc < x i.succ}
    have hU : IsOpen U := (isOpen_lt continuous_const (continuous_apply _)).inter
      (isOpen_iInter_of_finite fun i ↦ isOpen_lt (continuous_apply _) (continuous_apply _))
    have hne : U.Nonempty := ⟨fun i ↦ (i : ℝ) + 1, by simp [U]⟩
    have hsub : U ⊆ Function.support (gammaOrderDensity β) := by
      intro x hx
      have hmono : StrictMono x := Fin.strictMono_iff_lt_succ.2 (by simpa using hx.2)
      have hpos (i : Fin (n + 1)) : 0 < x i :=
        lt_of_lt_of_le hx.1 (hmono.monotone (Fin.zero_le i))
      have hdom : x ∈ orderedDomain n := ⟨(hpos 0).le, hmono.monotone⟩
      rw [Function.mem_support, gammaOrderDensity_eq β, Set.indicator_of_mem hdom]
      exact (ENNReal.ofReal_pos.2
        (prod_pos fun i _ ↦ gammaPDFReal_pos (hβ i) (hβ i) (hpos i))).ne'
    exact ((lintegral_pos_iff_support hm).2
      ((hU.measure_pos volume hne).trans_le (measure_mono hsub))).ne'
  refine ⟨(∫⁻ x, gammaOrderDensity β x)⁻¹, ENNReal.inv_ne_zero.2 htop, ENNReal.inv_ne_top.2 h0, ?_⟩
  rw [lintegral_const_mul _ hm, ENNReal.inv_mul_cancel h0 htop]

end Hastings1970
