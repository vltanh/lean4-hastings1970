module

public import Hastings1970.DependentSamples.TransitionMatrix
public import Mathlib.Probability.Kernel.Irreducible

/-! # Section 2.2: distributions with densities

The method for a distribution with probability element `π(x) dμ(x)` on a general sample space, and
proposals with probability element `q(x, x') dμ(x')`: the ratio `(π_i q_ij) / (π_j q_ji)` is
replaced by `{π(x) q(x, x')} / {π(x') q(x', x)}`. -/

@[expose] public section

namespace Hastings1970

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- **The discrete approximation** (`2.2:cells`), p. 101: when the probability elements are
approximated by `π(x_i) δμ(x_i)`, `p(x_i, x_j) δμ(x_j)` and `q(x_i, x_j) δμ(x_j)`, the cells `δμ`
cancel in the ratio `(π_i q_ij) / (π_j q_ji)`, which is
`{π(x_i) q(x_i, x_j)} / {π(x_j) q(x_j, x_i)}`, and equation (5) becomes
`p(x_i, x_j) = q(x_i, x_j) α_ij` for `i ≠ j`. -/
theorem ratio_cells {S : Type*} [Fintype S] [DecidableEq S] (p : S → ℝ) (q : S → S → ℝ) {δ : S → ℝ}
    (hδ : ∀ i, 0 < δ i) (i j : S) :
    ((p i * δ i) * (q i j * δ j)) / ((p j * δ j) * (q j i * δ i)) =
        (p i * q i j) / (p j * q j i) ∧
      ∀ r α : S → S → ℝ, i ≠ j →
        r i j * δ j = transitionMatrix (Matrix.of fun i j ↦ q i j * δ j) α i j →
          r i j = q i j * α i j := by
  constructor
  · have h := mul_pos (hδ i) (hδ j)
    rw [show p i * δ i * (q i j * δ j) = p i * q i j * (δ i * δ j) by ring,
      show p j * δ j * (q j i * δ i) = p j * q j i * (δ i * δ j) by ring,
      mul_div_mul_right _ _ h.ne']
  · intro r α hij h
    rw [transitionMatrix_of_ne hij, Matrix.of_apply] at h
    exact mul_right_cancel₀ (hδ j).ne' (h.trans (by ring))

section Complete

variable {X : Type*} [MeasurableSpace X]

/-- The completed kernel makes the accepted moves, and stays at `x` with the remaining probability
`1 - A x univ`. -/
theorem completeKernel_apply {A : Kernel X X} [IsSFiniteKernel A] (x : X) {B : Set X}
    (hB : MeasurableSet B) :
    completeKernel A x B = A x B + B.indicator (fun x ↦ 1 - A x Set.univ) x := by
  have hm : Measurable (Function.uncurry fun x (_ : X) ↦ 1 - A x Set.univ) :=
    (measurable_const.sub (A.measurable_coe .univ)).comp measurable_fst
  rw [completeKernel, add_apply, add_apply, Kernel.withDensity_apply' _ hm,
    Kernel.id_apply, setLIntegral_const, Measure.dirac_apply' _ hB]
  by_cases hx : x ∈ B <;> simp [hx]

/-- Completing the accepted moves gives a Markov kernel. -/
theorem isMarkovKernel_completeKernel {A : Kernel X X} [IsSFiniteKernel A]
    (hA : ∀ x, A x Set.univ ≤ 1) : IsMarkovKernel (completeKernel A) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [completeKernel_apply x .univ]
  simpa using add_tsub_cancel_of_le (hA x)

/-- If the accepted moves satisfy the reversibility condition with respect to `π`, so does the
completed kernel: the state is unchanged in the other case, which is reversible for every
distribution. -/
theorem isReversible_completeKernel {A : Kernel X X} [IsSFiniteKernel A] {π : Measure X}
    [SFinite π] (h : A.IsReversible π) :
    (completeKernel A).IsReversible π := by
  have hm : Measurable fun x ↦ 1 - A x Set.univ := measurable_const.sub (A.measurable_coe .univ)
  have key {B C : Set X} (hB : MeasurableSet B) (hC : MeasurableSet C) :
      ∫⁻ x in B, completeKernel A x C ∂π =
        ∫⁻ x in B, A x C ∂π + ∫⁻ x in B ∩ C, 1 - A x Set.univ ∂π := by
    simp_rw [completeKernel_apply _ hC]
    rw [lintegral_add_left (A.measurable_coe hC), lintegral_indicator hC,
      Measure.restrict_restrict hC, Set.inter_comm]
  intro B C hB hC
  rw [key hB hC, key hC hB, h hB hC, Set.inter_comm]

/-- If the accepted moves satisfy the reversibility condition with respect to `π`, the completed
kernel leaves `π` invariant. -/
theorem invariant_completeKernel {A : Kernel X X} [IsSFiniteKernel A]
    (hA : ∀ x, A x Set.univ ≤ 1) {π : Measure X} [SFinite π] (h : A.IsReversible π) :
    (completeKernel A).Invariant π := by
  have := isMarkovKernel_completeKernel hA
  exact (isReversible_completeKernel h).invariant

end Complete

section Densities

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]

/-- Metropolis's acceptance probability for densities, the minimum of `1` and the test ratio
`{π(x') q(x', x)} / {π(x) q(x, x')}`. -/
noncomputable def metropolisAcceptance (p : X → ℝ≥0∞) (q : X → X → ℝ≥0∞) (x x' : X) : ℝ≥0∞ :=
  min 1 ((p x' * q x' x) / (p x * q x x'))

/-- The probability of proposing and accepting a move from `x` into `B`. -/
theorem acceptedMoves_apply {q α : X → X → ℝ≥0∞}
    (h : Measurable (Function.uncurry fun x x' ↦ q x x' * α x x')) (x : X) (B : Set X) :
    acceptedMoves μ q α x B = ∫⁻ x' in B, q x x' * α x x' ∂μ := by
  rw [acceptedMoves, Kernel.withDensity_apply' _ h, Kernel.const_apply]

/-- For finite `a` and `b`, `a / (1 + a / b)` is `1 / (1 / a + 1 / b)`, so it is symmetric. -/
private theorem div_one_add_div_comm {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) :
    a / (1 + a / b) = b / (1 + b / a) := by
  have key {a b : ℝ≥0∞} (ha : a ≠ ∞) : a / (1 + a / b) = (a⁻¹ + b⁻¹)⁻¹ := by
    rcases eq_or_ne a 0 with rfl | h0
    · simp
    · have h : a⁻¹ * (1 + a / b) = a⁻¹ + b⁻¹ := by
        rw [mul_add, mul_one, div_eq_mul_inv, ← mul_assoc, ENNReal.inv_mul_cancel h0 ha, one_mul]
      rw [← h, ENNReal.mul_inv (.inl (by simp [ha])) (.inl (by simp [h0])), inv_inv, div_eq_mul_inv]
  rw [key ha, key hb, add_comm]

/-- Accepted moves with a probability element `p(x) q(x, x') α(x, x')` that is symmetric almost
everywhere satisfy the reversibility condition. -/
private theorem isReversible_acceptedMoves {p : X → ℝ≥0∞} (hp : Measurable p)
    {q α : X → X → ℝ≥0∞} (hq : Measurable (Function.uncurry fun x x' ↦ q x x' * α x x'))
    (h : ∀ᵐ x ∂μ, ∀ᵐ x' ∂μ, p x * (q x x' * α x x') = p x' * (q x' x * α x' x)) :
    (acceptedMoves μ q α).IsReversible (μ.withDensity p) := by
  have hm : Measurable (Function.uncurry fun x x' ↦ p x * (q x x' * α x x')) :=
    (hp.comp measurable_fst).mul hq
  have key {B C : Set X} (hB : MeasurableSet B) (hC : MeasurableSet C) :
      ∫⁻ x in B, acceptedMoves μ q α x C ∂μ.withDensity p =
        ∫⁻ x in B, ∫⁻ x' in C, p x * (q x x' * α x x') ∂μ ∂μ := by
    rw [setLIntegral_withDensity_eq_setLIntegral_mul μ hp ((acceptedMoves μ q α).measurable_coe hC)
      hB]
    refine lintegral_congr fun x ↦ ?_
    rw [Pi.mul_apply, acceptedMoves_apply hq]
    exact (lintegral_const_mul _ (hq.comp measurable_prodMk_left)).symm
  intro B C hB hC
  rw [key hB hC, key hC hB, lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr_ae (ae_restrict_of_ae (h.mono fun x hx ↦ ?_))
  exact lintegral_congr_ae (ae_restrict_of_ae (hx.mono fun x' hx' ↦ hx'.symm))

/-- **The method with densities** (`2.2:densities`), pp. 100-101: for the distribution `π` with
density `p` and proposals with density `q(x, ·)` with respect to `μ`, and `s(x, x')` symmetric with
`α(x, x') ≤ 1` for every `x` and almost every `x'`, the process that moves from `x` to `x'` with
probability element `q(x, x') α(x, x') dμ(x')`, and stays at `x` otherwise, is a Markov process that
satisfies the reversibility condition with respect to `π`; so `π` is a stationary distribution. The
density `p` is finite almost everywhere, as every probability density is, and both densities may be
infinite on sets of measure zero.

Departure from the paper: the paper argues that the densities may be used in place of the
probabilities because the cells of a discrete approximation cancel (`ratio_cells`), "ignoring the
underlying approximation", whose error it does not bound. Here the reversibility condition is proved
for the continuous distributions themselves, by exchanging the order of integration. -/
theorem density_method {p : X → ℝ≥0∞} (hp : Measurable p) (hp' : ∀ᵐ x ∂μ, p x ≠ ∞)
    {q s : X → X → ℝ≥0∞} (hq : Measurable (Function.uncurry q))
    (hq1 : ∀ x, ∫⁻ x', q x x' ∂μ = 1) (hs : Measurable (Function.uncurry s))
    (hsymm : ∀ x x', s x x' = s x' x) (hα : ∀ x, ∀ᵐ x' ∂μ, densityAcceptance p q s x x' ≤ 1) :
    let P := completeKernel (acceptedMoves μ q (densityAcceptance p q s))
    IsMarkovKernel P ∧ P.IsReversible (μ.withDensity p) ∧ P.Invariant (μ.withDensity p) := by
  have hpq : Measurable (Function.uncurry fun x x' ↦ p x * q x x') :=
    (hp.comp measurable_fst).mul hq
  have hα' : Measurable (Function.uncurry (densityAcceptance p q s)) :=
    hs.div (measurable_const.add (hpq.div (hpq.comp measurable_swap)))
  have hqα : Measurable (Function.uncurry fun x x' ↦ q x x' * densityAcceptance p q s x x') :=
    hq.mul hα'
  have hA (x : X) : acceptedMoves μ q (densityAcceptance p q s) x Set.univ ≤ 1 := by
    rw [acceptedMoves_apply hqα, setLIntegral_univ, ← hq1 x]
    exact lintegral_mono_ae ((hα x).mono fun x' h ↦ mul_le_of_le_one_right' h)
  have hrev : (acceptedMoves μ q (densityAcceptance p q s)).IsReversible (μ.withDensity p) := by
    -- `q(x, x')` and `q(x', x)` are finite for almost every pair, since `∫ q(x, x') dμ(x') = 1`
    have hq2 (x : X) : ∀ᵐ x' ∂μ, q x x' ≠ ∞ :=
      (ae_lt_top hq.of_uncurry_left (by simp [hq1 x])).mono fun _ h ↦ h.ne
    have hq3 : ∀ᵐ x ∂μ, ∀ᵐ x' ∂μ, q x' x ≠ ∞ :=
      (Measure.ae_ae_comm (hq (measurableSet_singleton ∞).compl)).1 (.of_forall hq2)
    refine isReversible_acceptedMoves hp hqα ?_
    filter_upwards [hp', hq3] with x hx hx3
    filter_upwards [hp', hq2 x, hx3] with x' hx' hxx' hx'x
    have h (x x' : X) : p x * (q x x' * densityAcceptance p q s x x') =
        s x x' * (p x * q x x' / (1 + p x * q x x' / (p x' * q x' x))) := by
      simp only [densityAcceptance, div_eq_mul_inv]
      ring
    rw [h x x', h x' x, hsymm x x', div_one_add_div_comm (ENNReal.mul_ne_top hx hxx')
      (ENNReal.mul_ne_top hx' hx'x)]
  have : IsFiniteKernel (acceptedMoves μ q (densityAcceptance p q s)) :=
    ⟨1, ENNReal.one_lt_top, hA⟩
  exact ⟨isMarkovKernel_completeKernel hA, isReversible_completeKernel hrev,
    invariant_completeKernel hA hrev⟩

/-- With `a = p(x) q(x, x')` and `b = p(x') q(x', x)`, the symmetric function
`s = min(1, b / a) + min(1, a / b)`, which is `1 + min(b / a, a / b)` when `a, b > 0`, gives the
acceptance probability `s / (1 + a / b) = min(1, b / a)`. -/
private theorem metropolis_div (a b : ℝ≥0∞) :
    (min 1 (b / a) + min 1 (a / b)) / (1 + a / b) = min 1 (b / a) := by
  rcases eq_or_ne a ∞ with rfl | ha
  · rcases eq_or_ne b ∞ with rfl | hb
    · simp
    · simp [ENNReal.top_div_of_ne_top hb, ENNReal.div_top]
  rcases eq_or_ne b ∞ with rfl | hb
  · rcases eq_or_ne a 0 with rfl | ha0
    · simp
    · simp [ENNReal.top_div_of_ne_top ha, ENNReal.div_top]
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  rcases eq_or_ne b 0 with rfl | hb0
  · simp [ENNReal.div_zero ha0]
  have hab : a / b ≠ ∞ := (ENNReal.div_lt_top ha hb0).ne
  rcases le_total a b with h | h
  · have h1 : 1 ≤ b / a := (ENNReal.le_div_iff_mul_le (.inl ha0) (.inl ha)).2 (by simpa)
    have h2 : a / b ≤ 1 := ENNReal.div_le_of_le_mul (by simpa)
    rw [min_eq_left h1, min_eq_right h2]
    exact ENNReal.div_self (by simp) (by finiteness)
  · have h1 : b / a ≤ 1 := ENNReal.div_le_of_le_mul (by simpa)
    have h2 : 1 ≤ a / b := (ENNReal.le_div_iff_mul_le (.inl hb0) (.inl hb)).2 (by simpa)
    have h3 : b / a * (a / b) = 1 := by
      rw [← ENNReal.inv_div (.inl hb) (.inl hb0), ENNReal.inv_mul_cancel]
      · exact (zero_lt_one.trans_le h2).ne'
      · exact hab
    rw [min_eq_right h1, min_eq_left h2]
    exact ((ENNReal.eq_div_iff (by simp) (by finiteness)).2
      (by rw [mul_comm, mul_add, mul_one, h3])).symm

/-- **Metropolis's method with densities** (`2.2:metropolis-densities`), pp. 100-101: the method
with the acceptance probability `min(1, r)`, `r` the test ratio. The conditions on the densities are
those of `density_method`, and the condition on `α` holds for this choice. -/
theorem density_metropolis {p : X → ℝ≥0∞} (hp : Measurable p) (hp' : ∀ᵐ x ∂μ, p x ≠ ∞)
    {q : X → X → ℝ≥0∞} (hq : Measurable (Function.uncurry q))
    (hq1 : ∀ x, ∫⁻ x', q x x' ∂μ = 1) :
    let P := completeKernel (acceptedMoves μ q (metropolisAcceptance p q))
    IsMarkovKernel P ∧ P.IsReversible (μ.withDensity p) ∧ P.Invariant (μ.withDensity p) := by
  have hpq : Measurable (Function.uncurry fun x x' ↦ p x * q x x') :=
    (hp.comp measurable_fst).mul hq
  have hm : Measurable (Function.uncurry (metropolisAcceptance p q)) :=
    measurable_const.min ((hpq.comp measurable_swap).div hpq)
  set s : X → X → ℝ≥0∞ := fun x x' ↦ metropolisAcceptance p q x x' + metropolisAcceptance p q x' x
    with hs
  have h : densityAcceptance p q s = metropolisAcceptance p q := by
    funext x x'
    exact metropolis_div _ _
  rw [← h]
  refine density_method hp hp' hq hq1 (hm.add (hm.comp measurable_swap))
    (fun x x' ↦ add_comm _ _) fun x ↦ .of_forall fun x' ↦ ?_
  rw [h]
  exact min_le_left _ _

/-- On a finite set of states with the counting measure, the kernel with the proposal density `q`
and the acceptance probability `α` is the matrix `P` of equation (5): they have the same transition
probabilities. -/
theorem completeKernel_count {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {Q : Matrix S S ℝ} (hQ : Q ∈ Matrix.rowStochastic ℝ S)
    {α : S → S → ℝ} (hα : ∀ i j, 0 ≤ α i j ∧ α i j ≤ 1) (i j : S) :
    completeKernel (acceptedMoves Measure.count (fun i j ↦ ENNReal.ofReal (Q i j))
        fun i j ↦ ENNReal.ofReal (α i j)) i {j} =
      ENNReal.ofReal (transitionMatrix Q α i j) := by
  have h0 (i j : S) : 0 ≤ Q i j * α i j :=
    mul_nonneg (Matrix.nonneg_of_mem_rowStochastic hQ) (hα i j).1
  have hle (i : S) : ∑ k, Q i k * α i k ≤ 1 := by
    rw [← Matrix.sum_row_of_mem_rowStochastic hQ i]
    exact Finset.sum_le_sum fun k _ ↦
      mul_le_of_le_one_right (Matrix.nonneg_of_mem_rowStochastic hQ) (hα i k).2
  set A := acceptedMoves Measure.count (fun i j ↦ ENNReal.ofReal (Q i j))
    fun i j ↦ ENNReal.ofReal (α i j) with hA
  have hAB (i : S) (B : Set S) :
      A i B = ∫⁻ k in B, ENNReal.ofReal (Q i k * α i k) ∂Measure.count := by
    simp only [hA, acceptedMoves_apply (Measurable.of_discrete), ENNReal.ofReal_mul
      (Matrix.nonneg_of_mem_rowStochastic hQ)]
  have hA1 : A i {j} = ENNReal.ofReal (Q i j * α i j) := by
    rw [hAB, lintegral_singleton, Measure.count_singleton, mul_one]
  have hAu (i : S) : A i Set.univ = ENNReal.ofReal (∑ k, Q i k * α i k) := by
    rw [hAB, setLIntegral_univ, lintegral_count, tsum_fintype,
      ENNReal.ofReal_sum_of_nonneg fun k _ ↦ h0 i k]
  have : IsFiniteKernel A :=
    ⟨1, ENNReal.one_lt_top, fun i ↦ by simpa [hAu i] using hle i⟩
  rw [completeKernel_apply i (.singleton j), hA1]
  rcases eq_or_ne i j with rfl | hij
  · rw [Set.indicator_of_mem (Set.mem_singleton i), hAu, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (Finset.sum_nonneg fun k _ ↦ h0 i k),
      ← ENNReal.ofReal_add (h0 i i) (sub_nonneg.2 (hle i))]
    congr 1
    simp only [transitionMatrix, Matrix.of_apply, ite_true]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    ring
  · rw [Set.indicator_of_notMem (by simpa using hij), add_zero]
    simp [transitionMatrix, hij]

end Densities

end Hastings1970
