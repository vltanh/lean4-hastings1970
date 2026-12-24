module

public import Hastings1970.DependentSamples.Formulation
public import MarkovChains
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Section 2.2: construction of the transition matrix

From the transition matrix `Q` of an arbitrary Markov chain on a finite set of states and a
distribution `π` with `π_i > 0`, the method constructs a transition matrix `P` that satisfies the
reversibility condition (4), and so has `π` as a stationary distribution. The states `0, …, S` of
the paper are any finite type. -/

@[expose] public section

namespace Hastings1970

open Finset Filter Topology MeasureTheory

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **Equation (4)** (`eq:4`), p. 99: if `π_i p_ij = π_j p_ji` for all `i` and `j`, then
`∑_i π_i p_ij = π_j` for all `j`, so `π` is a stationary distribution of `P`. -/
theorem equation4 {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S) {π : S → ℝ}
    (hrev : ∀ i j, π i * P i j = π j * P j i) : Matrix.vecMul π P = π := by
  funext j
  calc Matrix.vecMul π P j = ∑ i, π i * P i j := rfl
    _ = ∑ i, π j * P j i := sum_congr rfl fun i _ ↦ hrev i j
    _ = π j := by rw [← mul_sum, Matrix.sum_row_of_mem_rowStochastic hP, mul_one]

/-- **Irreducibility** (`2.2:irreducible`), p. 99: a transition matrix is irreducible when there is
a positive probability of going from state `i` to state `j` in some finite number of transitions,
for all pairs of states `i` and `j`. -/
theorem irreducible_iff {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S) :
    P.IsIrreducible ↔ ∀ i j, ∃ n, 0 < n ∧ 0 < (P ^ n) i j := by
  exact Matrix.isIrreducible_iff_exists_pow_pos fun _ _ ↦ Matrix.nonneg_of_mem_rowStochastic hP

private theorem transitionMatrix_self {Q : Matrix S S ℝ} {α : S → S → ℝ} (i : S) :
    transitionMatrix Q α i i = 1 - ∑ k ∈ univ.erase i, Q i k * α i k := by
  simp [transitionMatrix]

theorem transitionMatrix_of_ne {Q : Matrix S S ℝ} {α : S → S → ℝ} {i j : S} (h : i ≠ j) :
    transitionMatrix Q α i j = Q i j * α i j := by
  simp [transitionMatrix, h]

/-- **Equation (5)** (`eq:5`), p. 99: for acceptance probabilities `0 ≤ α_ij ≤ 1`, the matrix with
`p_ij = q_ij α_ij` for `i ≠ j` and `p_ii = 1 - ∑_{j ≠ i} p_ij` is a transition matrix. -/
theorem equation5 {Q : Matrix S S ℝ} (hQ : Q ∈ Matrix.rowStochastic ℝ S) {α : S → S → ℝ}
    (hα : ∀ i j, 0 ≤ α i j ∧ α i j ≤ 1) :
    transitionMatrix Q α ∈ Matrix.rowStochastic ℝ S := by
  have h0 (i j : S) : 0 ≤ Q i j := Matrix.nonneg_of_mem_rowStochastic hQ
  refine Matrix.mem_rowStochastic_iff_sum.2 ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rcases eq_or_ne i j with rfl | hij
    · rw [transitionMatrix_self, sub_nonneg]
      calc ∑ k ∈ univ.erase i, Q i k * α i k ≤ ∑ k ∈ univ.erase i, Q i k :=
            sum_le_sum fun k _ ↦ mul_le_of_le_one_right (h0 i k) (hα i k).2
        _ ≤ ∑ k, Q i k := sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun k _ _ ↦ h0 i k
        _ = 1 := Matrix.sum_row_of_mem_rowStochastic hQ i
    · rw [transitionMatrix_of_ne hij]
      exact mul_nonneg (h0 i j) (hα i j).1
  · rw [← add_sum_erase _ _ (mem_univ i), transitionMatrix_self,
      sum_congr rfl fun j hj ↦ transitionMatrix_of_ne (Q := Q) (α := α) (ne_of_mem_erase hj).symm,
      sub_add_cancel]

omit [Fintype S] [DecidableEq S] in
/-- For `i ≠ j` and `q_ij, q_ji > 0`, the flow `π_i q_ij α_ij` from `i` to `j` is
`s_ij / (1 / (π_i q_ij) + 1 / (π_j q_ji))`. -/
private theorem flow_eq {π : S → ℝ} {Q : Matrix S S ℝ} {s : S → S → ℝ} {i j : S} (hi : 0 < π i)
    (hj : 0 < π j) (hij : 0 < Q i j) (hji : 0 < Q j i) :
    π i * (Q i j * acceptance π Q s i j) =
      s i j / (1 / (π i * Q i j) + 1 / (π j * Q j i)) := by
  rw [acceptance, ite_eq_right hji.ne']
  field_simp

/-- **Equation (6)** (`eq:6`), pp. 99-100: with `α_ij = s_ij / (1 + (π_i q_ij) / (π_j q_ji))`, where
`s_ij` is a symmetric function of `i` and `j`, `π_i p_ij = π_j p_ji` for all `i` and `j`. -/
theorem equation6 {π : S → ℝ} (hπ : ∀ i, 0 < π i) {Q : Matrix S S ℝ}
    (hQ : Q ∈ Matrix.rowStochastic ℝ S) {s : S → S → ℝ} (hs : ∀ i j, s i j = s j i) (i j : S) :
    π i * transitionMatrix Q (acceptance π Q s) i j =
      π j * transitionMatrix Q (acceptance π Q s) j i := by
  rcases eq_or_ne i j with rfl | hij
  · rfl
  rw [transitionMatrix_of_ne hij, transitionMatrix_of_ne hij.symm]
  rcases (Matrix.nonneg_of_mem_rowStochastic hQ (i := i) (j := j)).eq_or_lt with h | h
  · simp [acceptance, ← h]
  rcases (Matrix.nonneg_of_mem_rowStochastic hQ (i := j) (j := i)).eq_or_lt with h' | h'
  · simp [acceptance, ← h']
  rw [flow_eq (hπ i) (hπ j) h h', flow_eq (hπ j) (hπ i) h' h, hs i j, add_comm]

/-- **The method** (`2.2:method`), pp. 99-100: with `s_ij` symmetric and chosen so that
`0 ≤ α_ij ≤ 1`, the matrix `P` of (5) and (6) is a transition matrix with stationary distribution
`π`, and `π` is its only stationary distribution when `P` is irreducible. -/
theorem hastings_method {π : S → ℝ} (hπ : ∀ i, 0 < π i) (hπ1 : ∑ i, π i = 1) {Q : Matrix S S ℝ}
    (hQ : Q ∈ Matrix.rowStochastic ℝ S) {s : S → S → ℝ} (hs : ∀ i j, s i j = s j i)
    (hα : ∀ i j, 0 ≤ acceptance π Q s i j ∧ acceptance π Q s i j ≤ 1) :
    transitionMatrix Q (acceptance π Q s) ∈ Matrix.rowStochastic ℝ S ∧
      Matrix.vecMul π (transitionMatrix Q (acceptance π Q s)) = π ∧
      ((transitionMatrix Q (acceptance π Q s)).IsIrreducible →
        ∀ π' : S → ℝ, (∀ i, 0 ≤ π' i) → ∑ i, π' i = 1 →
          Matrix.vecMul π' (transitionMatrix Q (acceptance π Q s)) = π' → π' = π) := by
  have hP := equation5 hQ hα
  have hst := equation4 hP (equation6 hπ hQ hs)
  exact ⟨hP, hst, fun hirr π' h0 h1 h ↦ MarkovChain.IsStationary.eq_of_isIrreducible hirr
    ⟨h0, h1, h⟩ ⟨fun i ↦ (hπ i).le, hπ1, hst⟩⟩

/-- Given `X(t) = i`, the probability of `X(t+1) = k`, whatever the state `J(t)` selected, is
`p_ik`. -/
private theorem sum_step {Q : Matrix S S ℝ} (hQ : Q ∈ Matrix.rowStochastic ℝ S) {α : S → S → ℝ}
    (i k : S) :
    ∑ j, Q i j * ((if k = j then α i j else 0) + if k = i then 1 - α i j else 0) =
      transitionMatrix Q α i k := by
  rcases eq_or_ne i k with rfl | hik
  · simp only [ite_true, mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq, mem_univ, mul_sub,
      mul_one, sum_sub_distrib, Matrix.sum_row_of_mem_rowStochastic hQ, transitionMatrix_self]
    rw [← add_sum_erase _ _ (mem_univ i)]
    ring
  · simp [transitionMatrix_of_ne hik, hik.symm]

/-- **Simulation** (`2.2:simulation`), p. 100. At each time `t`: (i) assume that `X(t) = i` and
select a state `J(t) = j` using the distribution given by the `i`th row of `Q`; (ii) take
`X(t+1) = j` with probability `α_ij` and `X(t+1) = i` with probability `1 - α_ij`. The process `X`
is then a Markov chain with transition matrix `P`. The hypothesis `hstep` states the two steps given
the path so far. -/
theorem simulation {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {Pr : Measure Ω} [IsProbabilityMeasure Pr] {Q : Matrix S S ℝ}
    (hQ : Q ∈ Matrix.rowStochastic ℝ S) {α : S → S → ℝ} (hα : ∀ i j, 0 ≤ α i j ∧ α i j ≤ 1)
    {μ : S → ℝ} (hμ : ∀ i, 0 ≤ μ i) {X J : ℕ → Ω → S} (hX : ∀ t, Measurable (X t))
    (hJ : ∀ t, Measurable (J t)) (h0 : ∀ i, Pr {ω | X 0 ω = i} = ENNReal.ofReal (μ i))
    (hstep : ∀ (t : ℕ) (x : Fin (t + 1) → S) (j k : S),
      Pr {ω | (∀ u : Fin (t + 1), X u ω = x u) ∧ J t ω = j ∧ X (t + 1) ω = k} =
        Pr {ω | ∀ u : Fin (t + 1), X u ω = x u} *
          ENNReal.ofReal (Q (x (Fin.last t)) j *
            ((if k = j then α (x (Fin.last t)) j else 0) +
              if k = x (Fin.last t) then 1 - α (x (Fin.last t)) j else 0))) :
    IsMarkovChain Pr μ (transitionMatrix Q α) X := by
  have hP := equation5 hQ hα
  refine ⟨hμ, hX, fun N ↦ ?_⟩
  induction N with
  | zero =>
    intro x
    have : {ω | ∀ t : Fin (0 + 1), X t ω = x t} = {ω | X 0 ω = x 0} := by
      ext ω
      simp [Fin.forall_fin_one]
    rw [this, h0]
    simp
  | succ N ih =>
    intro x
    set k := x (Fin.last (N + 1)) with hk
    set i := x (Fin.last N).castSucc with hi
    have hm : MeasurableSet {ω | ∀ t : Fin (N + 1 + 1), X t ω = x t} := by
      simp only [Set.ofPred_forall]
      exact .iInter fun t ↦ hX t (.singleton _)
    have hsum : Pr {ω | ∀ t : Fin (N + 1 + 1), X t ω = x t} =
        ∑ j, Pr {ω | (∀ u : Fin (N + 1), X u ω = x u.castSucc) ∧ J N ω = j ∧ X (N + 1) ω = k} := by
      have := sum_measure_preimage_singleton
        (μ := Pr.restrict {ω | ∀ t : Fin (N + 1 + 1), X t ω = x t}) univ
        fun j _ ↦ hJ N (.singleton j)
      rw [coe_univ, Set.preimage_univ, Measure.restrict_apply_univ] at this
      rw [← this]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [Measure.restrict_apply (hJ N (.singleton j))]
      congr 1
      ext ω
      simp only [Fin.forall_fin_succ' (n := N + 1), Set.mem_inter_iff, Set.mem_ofPred_eq,
        Fin.val_castSucc, Fin.val_last, Set.mem_preimage, Set.mem_singleton_iff, k]
      tauto
    have hterm (j : S) : 0 ≤ Q i j * ((if k = j then α i j else 0) +
        if k = i then 1 - α i j else 0) := by
      refine mul_nonneg (Matrix.nonneg_of_mem_rowStochastic hQ) (add_nonneg ?_ ?_)
      · split_ifs
        exacts [(hα i j).1, le_rfl]
      · split_ifs
        exacts [sub_nonneg.2 (hα i j).2, le_rfl]
    calc Pr {ω | ∀ t : Fin (N + 1 + 1), X t ω = x t}
        = ∑ j, Pr {ω | ∀ u : Fin (N + 1), X u ω = x u.castSucc} * ENNReal.ofReal (Q i j *
            ((if k = j then α i j else 0) + if k = i then 1 - α i j else 0)) :=
          hsum.trans (sum_congr rfl fun j _ ↦ hstep N (fun u ↦ x u.castSucc) j k)
      _ = Pr {ω | ∀ u : Fin (N + 1), X u ω = x u.castSucc} *
            ENNReal.ofReal (transitionMatrix Q α i k) := by
          rw [← mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hterm j, sum_step hQ]
      _ = _ := by
          rw [ih fun u ↦ x u.castSucc,
            ← ENNReal.ofReal_mul' (Matrix.nonneg_of_mem_rowStochastic hP),
            Fin.prod_univ_castSucc (n := N), ← mul_assoc]
          rfl

section Choices

variable {π : S → ℝ} {Q : Matrix S S ℝ}

/-- **Metropolis's choice** (`2.2:metropolis`), p. 100: `s_ij^(M)` is symmetric, `0 ≤ α_ij ≤ 1`, and
for a proposed move (`q_ij > 0`) the acceptance probability is `min(1, r)` for the test ratio `r`.
-/
theorem metropolis_choice (hπ : ∀ i, 0 < π i) (hQ : Q ∈ Matrix.rowStochastic ℝ S) (i j : S) :
    metropolisS π Q i j = metropolisS π Q j i ∧
      (0 ≤ acceptance π Q (metropolisS π Q) i j ∧ acceptance π Q (metropolisS π Q) i j ≤ 1) ∧
      (0 < Q i j → acceptance π Q (metropolisS π Q) i j = min 1 (testRatio π Q i j)) := by
  have hi := hπ i
  have hj := hπ j
  rcases (Matrix.nonneg_of_mem_rowStochastic hQ (i := i) (j := j)).eq_or_lt with h | h <;>
    rcases (Matrix.nonneg_of_mem_rowStochastic hQ (i := j) (j := i)).eq_or_lt with h' | h'
  · simp [metropolisS, acceptance, testRatio, ← h, ← h']
  · simp [metropolisS, acceptance, testRatio, ← h, h'.ne']
  · simp [metropolisS, acceptance, testRatio, ← h']
  have ha : 0 < π i * Q i j := mul_pos hi h
  have hb : 0 < π j * Q j i := mul_pos hj h'
  simp only [metropolisS, acceptance, testRatio, h'.ne', ite_false, one_le_div ha, one_le_div hb]
  generalize π i * Q i j = a at ha ⊢
  generalize π j * Q j i = b at hb ⊢
  rcases lt_trichotomy a b with hab | rfl | hab
  · simp only [hab.le, hab.not_ge, ite_true, ite_false]
    rw [div_self (by positivity), min_eq_left ((one_le_div ha).2 hab.le)]
    simp
  · simp only [le_refl, ite_true, div_self ha.ne', min_self]
    norm_num
  · simp only [hab.le, hab.not_ge, ite_true, ite_false]
    have hr : (1 + b / a) / (1 + a / b) = b / a := by
      field_simp
      ring
    have h1 : b / a ≤ 1 := (div_le_one ha).2 hab.le
    rw [hr, min_eq_right h1]
    exact ⟨trivial, ⟨by positivity, h1⟩, fun _ ↦ rfl⟩

/-- **Barker's choice** (`2.2:barker`), p. 100: `s_ij^(B) = 1` is symmetric, `0 ≤ α_ij ≤ 1`, and for
a proposed move (`q_ij > 0`) the acceptance probability is `r / (1 + r)` for the test ratio `r`. -/
theorem barker_choice (hπ : ∀ i, 0 < π i) (hQ : Q ∈ Matrix.rowStochastic ℝ S) (i j : S) :
    barkerS i j = barkerS j i ∧
      (0 ≤ acceptance π Q barkerS i j ∧ acceptance π Q barkerS i j ≤ 1) ∧
      (0 < Q i j →
        acceptance π Q barkerS i j = testRatio π Q i j / (1 + testRatio π Q i j)) := by
  have hi := hπ i
  have hj := hπ j
  refine ⟨rfl, ?_, fun h ↦ ?_⟩
  · have hij := Matrix.nonneg_of_mem_rowStochastic hQ (i := i) (j := j)
    have hji := Matrix.nonneg_of_mem_rowStochastic hQ (i := j) (j := i)
    have : 0 ≤ (π i * Q i j) / (π j * Q j i) := by positivity
    unfold acceptance barkerS
    split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨by positivity, div_le_one_of_le₀ (by linarith) (by linarith)⟩
  · rcases (Matrix.nonneg_of_mem_rowStochastic hQ (i := j) (j := i)).eq_or_lt with h' | h'
    · simp [acceptance, testRatio, ← h']
    · rw [acceptance, ite_eq_right h'.ne', barkerS, testRatio]
      field_simp
      ring

omit [Fintype S] [DecidableEq S] in
/-- **Symmetric `Q`, Metropolis's method** (`2.2:metropolis-symmetric`), p. 100: when `q_ij = q_ji`,
for a proposed move (`q_ij > 0`) `α_ij^(M)` is `1` if `π_j / π_i ≥ 1` and `π_j / π_i` if
`π_j / π_i < 1`. -/
theorem metropolis_symmetric (hπ : ∀ i, 0 < π i) {i j : S} (hq : Q i j = Q j i)
    (hij : 0 < Q i j) :
    acceptance π Q (metropolisS π Q) i j = if 1 ≤ π j / π i then 1 else π j / π i := by
  have hi := hπ i
  have hj := hπ j
  have hr : testRatio π Q i j = π j / π i := by
    rw [testRatio, ← hq, mul_div_mul_right _ _ hij.ne']
  rw [acceptance, ite_eq_right (hq ▸ hij).ne', metropolisS, hr, ← hq,
    mul_div_mul_right _ _ hij.ne', mul_div_mul_right _ _ hij.ne']
  split_ifs
  · exact div_self (by positivity)
  · field_simp
    ring

omit [Fintype S] [DecidableEq S] in
/-- **Symmetric `Q`, Barker's method** (`2.2:barker-symmetric`), p. 100: when `q_ij = q_ji`, for a
proposed move (`q_ij > 0`) `α_ij^(B) = π_j / (π_i + π_j)`. -/
theorem barker_symmetric (hπ : ∀ i, 0 < π i) {i j : S} (hq : Q i j = Q j i) (hij : 0 < Q i j) :
    acceptance π Q barkerS i j = π j / (π i + π j) := by
  have hi := hπ i
  have hj := hπ j
  rw [acceptance, ite_eq_right (hq ▸ hij).ne', barkerS, ← hq, mul_div_mul_right _ _ hij.ne']
  field_simp
  ring

omit [Fintype S] [DecidableEq S] in
/-- **Equally probable states** (`2.2:equal`), p. 100: when `q_ij = q_ji` and `π_j = π_i`, a
proposed move (`q_ij > 0`) is made with probability `1` with Metropolis's method and with
probability `1/2` with Barker's. -/
theorem acceptance_equal (hπ : ∀ i, 0 < π i) {i j : S} (hq : Q i j = Q j i) (hij : 0 < Q i j)
    (hπij : π j = π i) :
    acceptance π Q (metropolisS π Q) i j = 1 ∧ acceptance π Q barkerS i j = 1 / 2 := by
  have hi := hπ i
  rw [metropolis_symmetric hπ hq hij, barker_symmetric hπ hq hij, hπij, div_self hi.ne']
  refine ⟨by simp, ?_⟩
  field_simp
  norm_num

/-- One of the two ratios of `a, b ≥ 0` is at most one. -/
private theorem min_div_div_le_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min (a / b) (b / a) ≤ 1 := by
  rcases le_total a b with h | h
  · exact (min_le_left _ _).trans (div_le_one_of_le₀ h hb)
  · exact (min_le_right _ _).trans (div_le_one_of_le₀ h ha)

/-- **The general choice** (`2.2:g`), p. 100:
`s_ij = g[min{(π_i q_ij)/(π_j q_ji), (π_j q_ji)/(π_i q_ij)}]`, where `0 ≤ g(x) ≤ 1 + x` for
`0 ≤ x ≤ 1` and `g` may itself be symmetric in `i` and `j`, is symmetric and gives `0 ≤ α_ij ≤ 1`.
-/
theorem general_choice (hπ : ∀ i, 0 < π i) (hQ : Q ∈ Matrix.rowStochastic ℝ S)
    {g : S → S → ℝ → ℝ} (hgs : ∀ i j x, g i j x = g j i x)
    (hg : ∀ i j x, 0 ≤ x → x ≤ 1 → 0 ≤ g i j x ∧ g i j x ≤ 1 + x) (i j : S) :
    let s : S → S → ℝ := fun i j ↦
      g i j (min ((π i * Q i j) / (π j * Q j i)) ((π j * Q j i) / (π i * Q i j)))
    s i j = s j i ∧ 0 ≤ acceptance π Q s i j ∧ acceptance π Q s i j ≤ 1 := by
  intro s
  have hi := hπ i
  have hj := hπ j
  have hij := Matrix.nonneg_of_mem_rowStochastic hQ (i := i) (j := j)
  have hji := Matrix.nonneg_of_mem_rowStochastic hQ (i := j) (j := i)
  have hsymm : s i j = s j i := by simp only [s, hgs i j, min_comm]
  refine ⟨hsymm, ?_⟩
  have ha : 0 ≤ π i * Q i j := by positivity
  have hb : 0 ≤ π j * Q j i := by positivity
  have hr : 0 ≤ (π i * Q i j) / (π j * Q j i) := by positivity
  obtain ⟨h0, h1⟩ := hg i j (min ((π i * Q i j) / (π j * Q j i)) ((π j * Q j i) / (π i * Q i j)))
    (le_min hr (by positivity)) (min_div_div_le_one ha hb)
  unfold acceptance
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨div_nonneg h0 (by linarith),
      div_le_one_of_le₀ (h1.trans (by gcongr; exact min_le_left _ _)) (by linarith)⟩

/-- The function `g(x) = 1 + 2 (x / 2)^γ` of Section 2.2. -/
noncomputable def gGamma (γ x : ℝ) : ℝ := 1 + 2 * (x / 2) ^ γ

/-- **The example of `g`** (`2.2:gamma`), p. 100: for a constant `γ ≥ 1`, `g(x) = 1 + 2 (x/2)^γ`
satisfies `0 ≤ g(x) ≤ 1 + x` for `0 ≤ x ≤ 1`. -/
theorem gGamma_bounds {γ : ℝ} (hγ : 1 ≤ γ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    0 ≤ gGamma γ x ∧ gGamma γ x ≤ 1 + x := by
  have h : (x / 2) ^ γ ≤ x / 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_ge' (by positivity : 0 ≤ x / 2) (by linarith)
      zero_le_one hγ
  have h' : 0 ≤ (x / 2) ^ γ := by positivity
  unfold gGamma
  constructor <;> linarith

/-- **`γ = 1`** (`2.2:gamma-one`), p. 100: `g(x) = 1 + 2 (x/2)^γ` with `γ = 1` gives `s_ij^(M)`, for
every pair of states. -/
theorem gGamma_one (hπ : ∀ i, 0 < π i) (hQ : Q ∈ Matrix.rowStochastic ℝ S) (i j : S) :
    gGamma 1 (min ((π i * Q i j) / (π j * Q j i)) ((π j * Q j i) / (π i * Q i j))) =
      metropolisS π Q i j := by
  have hi := hπ i
  have hj := hπ j
  rcases (Matrix.nonneg_of_mem_rowStochastic hQ (i := i) (j := j)).eq_or_lt with h | h
  · simp [gGamma, metropolisS, testRatio, ← h]
  rcases (Matrix.nonneg_of_mem_rowStochastic hQ (i := j) (j := i)).eq_or_lt with h' | h'
  · simp [gGamma, metropolisS, testRatio, ← h']
  have ha : 0 < π i * Q i j := mul_pos hi h
  have hb : 0 < π j * Q j i := mul_pos hj h'
  simp only [gGamma, metropolisS, testRatio, one_le_div ha, Real.rpow_one]
  generalize π i * Q i j = a at ha ⊢
  generalize π j * Q j i = b at hb ⊢
  split_ifs with hab
  · rw [min_eq_left (((div_le_one hb).2 hab).trans ((one_le_div ha).2 hab))]
    ring
  · have hab := (not_le.1 hab).le
    rw [min_eq_right (((div_le_one ha).2 hab).trans ((one_le_div hb).2 hab))]
    ring

omit [Fintype S] [DecidableEq S] in
/-- **`γ = ∞`** (`2.2:gamma-infinity`), p. 100: as `γ → ∞`, `g(x) = 1 + 2 (x/2)^γ` tends to
`1 = s_ij^(B)` for `0 ≤ x ≤ 1`. -/
theorem gGamma_infinity {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (i j : S) :
    Tendsto (fun γ ↦ gGamma γ x) atTop (𝓝 (barkerS i j)) := by
  have := tendsto_rpow_atTop_of_base_lt_one (x / 2) (by linarith) (by linarith)
  simpa [gGamma, barkerS] using (this.const_mul 2).const_add 1

omit [Fintype S] [DecidableEq S] in
/-- **Only the test ratio enters** (`2.2:testratio`), p. 100: for the choices of `s_ij` considered,
the acceptance probability of a proposed move is a function of the test ratio alone, given the pair
of states when `g` depends on it. -/
theorem acceptance_testRatio (hπ : ∀ i, 0 < π i) {π' : S → ℝ} (hπ' : ∀ i, 0 < π' i)
    {Q' : Matrix S S ℝ} (g : S → S → ℝ → ℝ) {i j : S} (hij : 0 < Q i j) (hij' : 0 < Q' i j)
    (h : testRatio π Q i j = testRatio π' Q' i j) :
    acceptance π Q (fun i j ↦
        g i j (min ((π i * Q i j) / (π j * Q j i)) ((π j * Q j i) / (π i * Q i j)))) i j =
      acceptance π' Q' (fun i j ↦
        g i j (min ((π' i * Q' i j) / (π' j * Q' j i))
          ((π' j * Q' j i) / (π' i * Q' i j)))) i j := by
  have hr {π : S → ℝ} {Q : Matrix S S ℝ} (hπ : ∀ i, 0 < π i) (hij : 0 < Q i j) :
      Q j i = 0 ↔ testRatio π Q i j = 0 := by
    simp [testRatio, (hπ i).ne', (hπ j).ne', hij.ne']
  have hinv (π : S → ℝ) (Q : Matrix S S ℝ) :
      (π i * Q i j) / (π j * Q j i) = (testRatio π Q i j)⁻¹ := (inv_div _ _).symm
  simp only [acceptance, hr hπ hij, hr hπ' hij', hinv]
  change (if testRatio π Q i j = 0 then 0 else
      g i j (min (testRatio π Q i j)⁻¹ (testRatio π Q i j)) / (1 + (testRatio π Q i j)⁻¹)) =
    if testRatio π' Q' i j = 0 then 0 else
      g i j (min (testRatio π' Q' i j)⁻¹ (testRatio π' Q' i j)) / (1 + (testRatio π' Q' i j)⁻¹)
  rw [h]

end Choices

/-- The rejection rate of a realization `x_0, …, x_N` (Section 2.2): the proportion of the times `t`
for which `X(t+1) = X(t)`. -/
noncomputable def rejectionRate {N : ℕ} (x : Fin (N + 1) → S) : ℝ :=
  (#{t : Fin N | x t.succ = x t.castSucc} : ℝ) / N

/-- **The rejection rate** (`2.2:rejection-rate`), p. 100: the expected proportion of the times `t`
for which `X(t+1) = X(t)` tends to `∑_i π_i p_ii`, for every initial distribution. The paper defines
the rejection rate, and does not state this limit. -/
theorem tendsto_integral_rejectionRate [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S) (hirr : P.IsIrreducible) {π : S → ℝ}
    (hπ : MarkovChain.IsStationary P π) {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsProbabilityMeasure Pr] {μ : S → ℝ} {X : ℕ → Ω → S} (hX : IsMarkovChain Pr μ P X) :
    Tendsto (fun N : ℕ ↦ ∫ ω, rejectionRate (fun t : Fin (N + 1) ↦ X t ω) ∂Pr) atTop
      (𝓝 (∑ i, π i * P i i)) := by
  -- the probability of a rejection at the time `t`
  let a : ℕ → ℝ := fun t ↦ Pr.real {ω | X (t + 1) ω = X t ω}
  have hm (t : ℕ) : MeasurableSet {ω | X (t + 1) ω = X t ω} :=
    measurableSet_eq_fun (hX.measurable (t + 1)) (hX.measurable t)
  have hpath (t : ℕ) (i : S) : Pr.real {ω | ∀ u : Fin (1 + 1), X (t + u) ω = (fun _ ↦ i) u} =
      Pr.real {ω | X (t + 1) ω = i ∧ X t ω = i} := by
    congr 1
    ext ω
    simp [Fin.forall_fin_two, and_comm]
  have ha (t : ℕ) : a t = ∑ i, Pr.real {ω | X (t + 1) ω = i ∧ X t ω = i} := by
    have h := sum_measureReal_preimage_singleton (μ := Pr.restrict {ω | X (t + 1) ω = X t ω}) univ
      (f := X t) fun i _ ↦ hX.measurable t (measurableSet_singleton i)
    simp only [coe_univ, Set.preimage_univ, measureReal_restrict_apply_univ] at h
    rw [show a t = Pr.real {ω | X (t + 1) ω = X t ω} from rfl, ← h]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [measureReal_restrict_apply (hX.measurable t (measurableSet_singleton i))]
    congr 1
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2.trans h1, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h1.trans h2.symm⟩
  have hlim : Tendsto (fun N : ℕ ↦ (∑ t ∈ Icc 1 N, a t) / N) atTop (𝓝 (∑ i, π i * P i i)) := by
    have h := tendsto_finsetSum univ fun i (_ : i ∈ univ) ↦
      asymptotically_stationary_mean hP hirr hπ hX (k := 1) fun _ ↦ i
    simp only [hpath, Fin.prod_univ_one] at h
    refine h.congr fun N ↦ ?_
    rw [← sum_div, sum_comm]
    simp only [ha]
  -- the times are `0, …, N - 1`, not `1, …, N`
  have hrest : Tendsto (fun N : ℕ ↦ (a 0 - a N) / N) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N ↦ ?_) (tendsto_const_div_atTop_nhds_zero_nat 1)
    rw [norm_div, Real.norm_natCast, Real.norm_eq_abs]
    gcongr
    have h1 (t : ℕ) : 0 ≤ a t ∧ a t ≤ 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
    exact abs_sub_le_iff.2 ⟨by linarith [h1 0, h1 N], by linarith [h1 0, h1 N]⟩
  have hsum := hlim.add hrest
  rw [add_zero] at hsum
  refine hsum.congr fun N ↦ ?_
  have h1 : ∑ t ∈ Icc 1 N, a t + (a 0 - a N) = ∑ t ∈ range N, a t := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_Icc_succ_top (by omega), sum_range_succ, ← ih]
      ring
  rw [← add_div, h1, sum_range]
  have h2 (ω : Ω) : rejectionRate (fun t : Fin (N + 1) ↦ X t ω) =
      (∑ t : Fin N, {ω | X (t + 1) ω = X t ω}.indicator (fun _ ↦ (1 : ℝ)) ω) / N := by
    simp [rejectionRate, Set.indicator_apply]
  simp only [h2]
  rw [integral_div, integral_finsetSum
    (f := fun (t : Fin N) ↦ {ω | X (t + 1) ω = X t ω}.indicator fun _ ↦ (1 : ℝ)) _
    fun t _ ↦ (integrable_const (1 : ℝ)).indicator (hm t)]
  congr 1
  refine sum_congr rfl fun t _ ↦ ?_
  rw [integral_indicator (hm t)]
  simp [a]

/-- **Rejection near a mode** (`2.2:rejection`), p. 100: with Metropolis's method and a symmetric
`Q`, if `π_j / π_i ≤ ε` for every state `j ≠ i` that `Q` proposes from `i`, then `X(t+1) = i` has
probability at least `1 - ε` given `X(t) = i`. -/
theorem rejection_near_mode {π : S → ℝ} (hπ : ∀ i, 0 < π i) {Q : Matrix S S ℝ}
    (hQ : Q ∈ Matrix.rowStochastic ℝ S) (hsymm : ∀ i j, Q i j = Q j i) {i : S} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ j, j ≠ i → 0 < Q i j → π j / π i ≤ ε) :
    1 - ε ≤ transitionMatrix Q (acceptance π Q (metropolisS π Q)) i i := by
  have h0 (j : S) : 0 ≤ Q i j := Matrix.nonneg_of_mem_rowStochastic hQ
  rw [transitionMatrix_self]
  have hsum : ∑ j ∈ univ.erase i, Q i j * acceptance π Q (metropolisS π Q) i j ≤ ε :=
    calc ∑ j ∈ univ.erase i, Q i j * acceptance π Q (metropolisS π Q) i j
        ≤ ∑ j ∈ univ.erase i, Q i j * ε := by
          refine sum_le_sum fun j hj ↦ ?_
          rcases (h0 j).eq_or_lt with hq | hq
          · simp [← hq]
          · have hr : testRatio π Q i j = π j / π i := by
              rw [testRatio, ← hsymm i j, mul_div_mul_right _ _ hq.ne']
            rw [(metropolis_choice hπ hQ i j).2.2 hq, hr]
            exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (h j (ne_of_mem_erase hj) hq))
              hq.le
      _ = (∑ j ∈ univ.erase i, Q i j) * ε := (sum_mul _ _ _).symm
      _ ≤ (∑ j, Q i j) * ε := by
          gcongr
          exacts [fun j _ _ ↦ h0 j, erase_subset _ _]
      _ = ε := by rw [Matrix.sum_row_of_mem_rowStochastic hQ, one_mul]
  linarith

/-- **Proportionality** (`1:ratios`), p. 98, and Section 2.5, p. 103: for the choices of `s_ij`
considered, the matrix `P` depends on `π` only through the ratios `π_j / π_i`, so `π` need only be
known up to a constant of proportionality. -/
theorem transitionMatrix_smul {π : S → ℝ} (Q : Matrix S S ℝ)
    (g : S → S → ℝ → ℝ) {c : ℝ} (hc : 0 < c) :
    let s : (S → ℝ) → S → S → ℝ := fun π i j ↦
      g i j (min ((π i * Q i j) / (π j * Q j i)) ((π j * Q j i) / (π i * Q i j)))
    transitionMatrix Q (acceptance (c • π) Q (s (c • π))) =
      transitionMatrix Q (acceptance π Q (s π)) := by
  intro s
  congr 1
  funext i j
  simp only [acceptance, s, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_div_mul_left _ _ hc.ne']

omit [Fintype S] in
/-- **Conditional distributions** (`1:conditional`), p. 98: they need no special treatment, since
the test ratio of two states of `A` is the same for `π` as for `π` conditioned on `A`. -/
theorem testRatio_conditional {π : S → ℝ} (hπ : ∀ i, 0 < π i) (Q : Matrix S S ℝ) {A : Finset S}
    {i j : S} (hi : i ∈ A) (hj : j ∈ A) :
    testRatio (fun k ↦ if k ∈ A then π k / ∑ l ∈ A, π l else 0) Q i j = testRatio π Q i j := by
  have hZ : 0 < ∑ l ∈ A, π l := sum_pos (fun l _ ↦ hπ l) ⟨i, hi⟩
  simp only [testRatio, hi, hj, ite_true]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_div_div_cancel_right₀ hZ.ne']

end Hastings1970
