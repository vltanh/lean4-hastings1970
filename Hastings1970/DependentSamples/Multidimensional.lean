module

public import Hastings1970.DependentSamples.Formulation
public import Hastings1970.DependentSamples.GeneralStates
public import Hastings1970.External.Chung1960.Limits

/-! # Section 2.4: multidimensional distributions

For a `d`-dimensional distribution, a transition may change all the co-ordinates, one co-ordinate
chosen at random, or one co-ordinate chosen in a fixed sequence. The last method is justified by the
product `P = P_1 ⋯ P_d` of the transition matrices of the co-ordinates. Example 3 is in
`Hastings1970.DependentSamples.OrderedDomain`. -/

@[expose] public section

namespace Hastings1970

open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

section Matrices

variable {S : Type*} [Fintype S] [DecidableEq S] {π : S → ℝ}

/-- **Moves in a fixed sequence** (`2.4:product`), p. 102: if `π P_k = π` for each `k`, then
`π P = π P_1 ⋯ P_d = π P_2 ⋯ P_d = ⋯ = π`. The matrices need not satisfy the reversibility
condition. The list may repeat a matrix, and each matrix may move a group of co-ordinates: the
co-ordinates need not be moved equally often, nor one at a time. -/
theorem product_stationary {Ps : List (Matrix S S ℝ)} (h : ∀ P ∈ Ps, Matrix.vecMul π P = π) :
    Matrix.vecMul π Ps.prod = π := by
  induction Ps with
  | nil => simp
  | cons P Ps ih =>
    rw [List.prod_cons, ← Matrix.vecMul_vecMul, h P List.mem_cons_self]
    exact ih fun Q hQ ↦ h Q (List.mem_cons_of_mem P hQ)

/-- **Uniqueness** (`2.4:unique`), p. 102: if moreover `P = P_1 ⋯ P_d` is irreducible, `π` is its
unique stationary distribution. -/
theorem product_unique {Ps : List (Matrix S S ℝ)} (h : ∀ P ∈ Ps, Matrix.vecMul π P = π)
    (hπ : (∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1) (hirr : Ps.prod.IsIrreducible) {π' : S → ℝ}
    (hπ' : (∀ i, 0 ≤ π' i) ∧ ∑ i, π' i = 1) (hs : Matrix.vecMul π' Ps.prod = π') : π' = π := by
  exact unique_stationary hirr ⟨hπ.1, hπ.2, product_stationary h⟩ ⟨hπ'.1, hπ'.2, hs⟩

/-- **Moves of a co-ordinate chosen at random** (`2.4:random`), p. 102: if the co-ordinate `k` is
selected with probability `w_k` and moved by `P_k`, with `π P_k = π` for each `k`, then `π` is a
stationary distribution of the resulting transition matrix `∑_k w_k P_k`. -/
theorem random_stationary {d : ℕ} {P : Fin d → Matrix S S ℝ}
    (hP : ∀ k, P k ∈ Matrix.rowStochastic ℝ S) (h : ∀ k, Matrix.vecMul π (P k) = π) {w : Fin d → ℝ}
    (hw : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1) :
    ∑ k, w k • P k ∈ Matrix.rowStochastic ℝ S ∧ Matrix.vecMul π (∑ k, w k • P k) = π := by
  constructor
  · rw [Matrix.mem_rowStochastic_iff_sum]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine ⟨fun i j ↦ sum_nonneg fun k _ ↦ mul_nonneg (hw k) ((hP k).1 i j), fun i ↦ ?_⟩
    rw [sum_comm]
    simp only [← mul_sum, Matrix.sum_row_of_mem_rowStochastic (hP _), mul_one, hw1]
  · rw [Matrix.vecMul_sum]
    simp only [Matrix.vecMul_smul, h, ← sum_smul, hw1, one_smul]

/-- The process `X` moves the co-ordinates in the order `1, …, d, 1, …, d, …`: from time `t` to time
`t + 1` it uses the transition matrix `P_k`, `k - 1` the remainder of `t` modulo `d`. Its initial
distribution is `μ`, with nonnegative weights. -/
structure IsCyclicChain {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S] (Pr : Measure Ω)
    (μ : S → ℝ) {d : ℕ} [NeZero d] (P : Fin d → Matrix S S ℝ) (X : ℕ → Ω → S) : Prop where
  /-- The weights of the initial distribution are nonnegative. -/
  nonneg : ∀ i, 0 ≤ μ i
  /-- The states `X(t)` are random variables. -/
  measurable : ∀ t, Measurable (X t)
  /-- The probability of a path, with the matrices `P_1, …, P_d` used in turn. -/
  path : ∀ (N : ℕ) (x : Fin (N + 1) → S), Pr {ω | ∀ t : Fin (N + 1), X t ω = x t} =
    ENNReal.ofReal (μ (x 0) * ∏ t : Fin N, P (Fin.ofNat d t) (x t.castSucc) (x t.succ))

variable [MeasurableSpace S] [DiscreteMeasurableSpace S] {Ω : Type*} [MeasurableSpace Ω]
  {Pr : Measure Ω} [IsProbabilityMeasure Pr] {d : ℕ} [NeZero d]

/-- The event `E` depends only on the states `X(0), …, X(n)`. -/
private def IsPastEvent (X : ℕ → Ω → S) (n : ℕ) (E : Set Ω) : Prop :=
  ∀ ω ω', (∀ k ≤ n, X k ω = X k ω') → ω ∈ E → ω' ∈ E

omit [DecidableEq S] [IsProbabilityMeasure Pr] in
/-- One step of a process that uses the matrix `Q_t` from time `t` to time `t + 1`: an event that
depends on `X(0), …, X(n)`, on which `X(n) = i`, is followed by `X(n + 1) = j` with probability
`Q_n(i, j)`. -/
private theorem measure_inter_step {Q : ℕ → Matrix S S ℝ} (hQ : ∀ t i j, 0 ≤ Q t i j) {μ : S → ℝ}
    {X : ℕ → Ω → S} (hXm : ∀ t, Measurable (X t))
    (hX : ∀ (N : ℕ) (x : Fin (N + 1) → S), Pr {ω | ∀ t : Fin (N + 1), X t ω = x t} =
      ENNReal.ofReal (μ (x 0) * ∏ t : Fin N, Q t (x t.castSucc) (x t.succ)))
    {n : ℕ} {E : Set Ω} (hE : IsPastEvent X n E) {i : S} (hi : ∀ ω ∈ E, X n ω = i) (j : S) :
    Pr (E ∩ {ω | X (n + 1) ω = j}) = Pr E * ENNReal.ofReal (Q n i j) := by
  classical
  let Φ : Ω → Fin (n + 1) → S := fun ω k ↦ X k ω
  have hΦ : Measurable Φ := measurable_pi_iff.2 fun k ↦ hXm k
  let A : Finset (Fin (n + 1) → S) := {x | ∃ ω ∈ E, Φ ω = x}
  have hA : E = Φ ⁻¹' A := by
    ext ω
    simp only [A, coe_filter, mem_univ, true_and, Set.mem_preimage, Set.mem_ofPred]
    refine ⟨fun h ↦ ⟨ω, h, rfl⟩, fun ⟨ω', h, h'⟩ ↦ hE ω' ω (fun k hk ↦ ?_) h⟩
    exact congrFun h' ⟨k, Nat.lt_succ_of_le hk⟩
  have hsum (ν : Measure Ω) : ν E = ∑ x ∈ A, ν (Φ ⁻¹' {x}) := by
    rw [sum_measure_preimage_singleton A fun x _ ↦ hΦ (measurableSet_singleton x), ← hA]
  have hB : MeasurableSet {ω | X (n + 1) ω = j} := hXm (n + 1) (measurableSet_singleton j)
  rw [← Measure.restrict_apply' hB, hsum, hsum Pr, sum_mul]
  refine sum_congr rfl fun x hx ↦ ?_
  have hlast : x (Fin.last n) = i := by
    obtain ⟨ω, hω, rfl⟩ := (mem_filter.1 hx).2
    exact hi ω hω
  have hset : Φ ⁻¹' {x} = {ω | ∀ t : Fin (n + 1), X t ω = x t} := by
    ext ω
    simp [Φ, funext_iff]
  have hsnoc : Φ ⁻¹' {x} ∩ {ω | X (n + 1) ω = j} =
      {ω | ∀ t : Fin (n + 1 + 1), X t ω = (Fin.snoc x j : Fin (n + 1 + 1) → S) t} := by
    rw [hset]
    ext ω
    simp [Fin.forall_fin_succ']
  have h0 : (Fin.snoc x j : Fin (n + 1 + 1) → S) 0 = x 0 :=
    Fin.snoc_castSucc (α := fun _ ↦ S) j x 0
  rw [Measure.restrict_apply' hB, hsnoc, hX, hset, hX, ← ENNReal.ofReal_mul' (hQ n i j),
    Fin.prod_univ_castSucc, h0, mul_assoc]
  simp only [Fin.succ_castSucc, Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc,
    Fin.val_last, hlast]

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
/-- A product of matrices with nonnegative entries has nonnegative entries. -/
private theorem prod_map_nonneg {Q : ℕ → Matrix S S ℝ} (hQ : ∀ t i j, 0 ≤ Q t i j) (L : List ℕ)
    (i j : S) : 0 ≤ (L.map Q).prod i j := by
  induction L generalizing i j with
  | nil =>
    rw [List.map_nil, List.prod_nil, Matrix.one_apply]
    split_ifs
    exacts [zero_le_one, le_rfl]
  | cons k L ih =>
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply]
    exact sum_nonneg fun l _ ↦ mul_nonneg (hQ _ _ _) (ih l j)

omit [IsProbabilityMeasure Pr] in
/-- A block of `m` steps of a process that uses the matrix `Q_t` from time `t` to time `t + 1`: an
event that depends on `X(0), …, X(n)`, on which `X(n) = i`, is followed by `X(n + m) = j` with
probability `(Q_n ⋯ Q_{n+m-1})(i, j)`. -/
private theorem measure_inter_block {Q : ℕ → Matrix S S ℝ} (hQ : ∀ t i j, 0 ≤ Q t i j) {μ : S → ℝ}
    {X : ℕ → Ω → S} (hXm : ∀ t, Measurable (X t))
    (hX : ∀ (N : ℕ) (x : Fin (N + 1) → S), Pr {ω | ∀ t : Fin (N + 1), X t ω = x t} =
      ENNReal.ofReal (μ (x 0) * ∏ t : Fin N, Q t (x t.castSucc) (x t.succ)))
    {n : ℕ} {E : Set Ω} (hE : IsPastEvent X n E) {i : S} (hi : ∀ ω ∈ E, X n ω = i) (m : ℕ) (j : S) :
    Pr (E ∩ {ω | X (n + m) ω = j}) =
      Pr E * ENNReal.ofReal (((List.range m).map fun k ↦ Q (n + k)).prod i j) := by
  induction m generalizing j with
  | zero =>
    rcases eq_or_ne i j with rfl | hij
    · have hE' : E ∩ {ω | X n ω = i} = E := Set.inter_eq_left.2 hi
      simp [hE']
    · have hE' : E ∩ {ω | X n ω = j} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω hω ↦ hij ((hi ω hω.1).symm.trans hω.2)
      simp [hE', hij]
  | succ m ih =>
    have hnonneg (l : S) : 0 ≤ ((List.range m).map fun k ↦ Q (n + k)).prod i l :=
      prod_map_nonneg (fun k ↦ hQ (n + k)) _ i l
    have hpast (l : S) : IsPastEvent X (n + m) (E ∩ {ω | X (n + m) ω = l}) := by
      rintro ω ω' h ⟨h1, h2⟩
      exact ⟨hE ω ω' (fun k hk ↦ h k (hk.trans (Nat.le_add_right n m))) h1,
        (h (n + m) le_rfl).symm.trans h2⟩
    have hB (l : S) : MeasurableSet {ω | X (n + m) ω = l} := hXm _ (measurableSet_singleton l)
    have hsum := sum_measure_preimage_singleton
      (μ := Pr.restrict (E ∩ {ω | X (n + (m + 1)) ω = j})) univ (f := X (n + m)) fun l _ ↦ hB l
    rw [coe_univ, Set.preimage_univ, Measure.restrict_apply_univ] at hsum
    rw [← hsum, List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, Matrix.mul_apply,
      ENNReal.ofReal_sum_of_nonneg fun l _ ↦ mul_nonneg (hnonneg l) (hQ _ _ _), mul_sum]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [ENNReal.ofReal_mul (hnonneg l), ← mul_assoc, ← ih l,
      ← measure_inter_step hQ hXm hX (hpast l) (fun ω hω ↦ hω.2) j, Set.inter_right_comm,
      Set.inter_comm _ {ω | X (n + m) ω = l}]
    exact Measure.restrict_apply (hB l)

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S] in
/-- The matrices of a block of `d` steps from a multiple of `d` on are `P_1, …, P_d`. -/
private theorem map_range_eq_ofFn (P : Fin d → Matrix S S ℝ) (n : ℕ) :
    (List.range d).map (fun k ↦ P (Fin.ofNat d (d * n + k))) = List.ofFn P := by
  refine List.ext_getElem (by simp) fun k h1 h2 ↦ ?_
  have hk : k < d := by simpa using h2
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  congr 1
  ext
  simp [Nat.mod_eq_of_lt hk]

omit [IsProbabilityMeasure Pr] in
/-- **The observed process** (`2.4:observed`), p. 102: observed only at the times `0, d, 2d, …`, the
process is a Markov process with transition matrix `P = P_1 ⋯ P_d`. -/
theorem observed_process {P : Fin d → Matrix S S ℝ} (hP : ∀ k, P k ∈ Matrix.rowStochastic ℝ S)
    {μ : S → ℝ} {X : ℕ → Ω → S} (hX : IsCyclicChain Pr μ P X) :
    IsMarkovChain Pr μ (List.ofFn P).prod fun n ↦ X (d * n) := by
  refine ⟨hX.nonneg, fun n ↦ hX.measurable (d * n), fun N ↦ ?_⟩
  have hM : (List.ofFn P).prod ∈ Matrix.rowStochastic ℝ S :=
    Submonoid.list_prod_mem _ fun Q hQ ↦ by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hQ
      exact hP k
  induction N with
  | zero =>
    intro x
    have h := hX.path 0 x
    simpa using h
  | succ N ih =>
    intro x
    obtain ⟨y, j, rfl⟩ : ∃ (y : Fin (N + 1) → S) (j : S), x = Fin.snoc y j :=
      ⟨Fin.init x, x (Fin.last _), (Fin.snoc_init_self x).symm⟩
    let E : Set Ω := {ω | ∀ t : Fin (N + 1), X (d * t) ω = y t}
    have hE : IsPastEvent X (d * N) E := fun ω ω' h hω t ↦
      (h _ (Nat.mul_le_mul_left d (Nat.le_of_lt_succ t.2))).symm.trans (hω t)
    have hset : {ω | ∀ t : Fin (N + 1 + 1), X (d * t) ω = (Fin.snoc y j : Fin (N + 1 + 1) → S) t} =
        E ∩ {ω | X (d * N + d) ω = j} := by
      ext ω
      simp [E, Fin.forall_fin_succ', mul_add]
    have h0 : (Fin.snoc y j : Fin (N + 1 + 1) → S) 0 = y 0 :=
      Fin.snoc_castSucc (α := fun _ ↦ S) j y 0
    rw [hset, measure_inter_block (Q := fun t ↦ P (Fin.ofNat d t)) (fun t ↦ (hP _).1)
      hX.measurable hX.path hE (fun ω hω ↦ hω (Fin.last N)) d j, map_range_eq_ofFn, ih y,
      ← ENNReal.ofReal_mul' (hM.1 _ _), Fin.prod_univ_castSucc, h0, mul_assoc]
    simp only [Fin.succ_castSucc, Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last]

/-- The transition matrix of the pair of `t` modulo `d` and `X(t)`: from `(k, x)` to `(k + 1, y)`
with probability `P_{k+1}(x, y)`, the matrices being numbered from `1`. -/
private noncomputable def cyclicMatrix (P : Fin d → Matrix S S ℝ) :
    Matrix (Fin d × S) (Fin d × S) ℝ :=
  Matrix.of fun u v ↦ if v.1 = u.1 + 1 then P u.1 u.2 v.2 else 0

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
/-- The transition matrix of the pair of `t` modulo `d` and `X(t)` has rows of sum one. -/
private theorem cyclicMatrix_mem {P : Fin d → Matrix S S ℝ}
    (hP : ∀ k, P k ∈ Matrix.rowStochastic ℝ S) :
    cyclicMatrix P ∈ Matrix.rowStochastic ℝ (Fin d × S) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
  · simp only [cyclicMatrix, Matrix.of_apply]
    split_ifs
    exacts [(hP _).1 _ _, le_rfl]
  · simp [cyclicMatrix, Fintype.sum_prod_type, Matrix.sum_row_of_mem_rowStochastic (hP _)]

omit [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S] in
/-- The stationary distribution of the pair of `t` modulo `d` and `X(t)` is `π(x) / d`. -/
private theorem isStationary_cyclicMatrix {P : Fin d → Matrix S S ℝ} (hπ : ∀ i, 0 ≤ π i)
    (hπ1 : ∑ i, π i = 1) (h : ∀ k, Matrix.vecMul π (P k) = π) :
    MarkovChain.IsStationary (cyclicMatrix P) fun u ↦ π u.2 / d := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  refine ⟨fun u ↦ div_nonneg (hπ _) (Nat.cast_nonneg d), ?_, ?_⟩
  · simp [Fintype.sum_prod_type, ← sum_div, hπ1, hd]
  · ext ⟨l, y⟩
    have hk (k : Fin d) : ∑ x, π x / d * cyclicMatrix P (k, x) (l, y) =
        if l - 1 = k then π y / d else 0 := by
      have hy : ∑ x, π x * P k x y = π y := congrFun (h k) y
      by_cases hlk : l = k + 1
      · have hlk' : l - 1 = k := sub_eq_iff_eq_add.2 hlk
        simp only [cyclicMatrix, Matrix.of_apply, ite_eq_left hlk, ite_eq_left hlk',
          div_mul_eq_mul_div, ← sum_div, hy]
      · have hlk' : l - 1 ≠ k := fun h' ↦ hlk (sub_eq_iff_eq_add.1 h')
        simp only [cyclicMatrix, Matrix.of_apply, ite_eq_right hlk, ite_eq_right hlk',
          mul_zero, sum_const_zero]
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, hk, sum_ite_eq, mem_univ, ite_true]

/-- The remainder modulo `d` of the time `t + 1` follows that of the time `t`. -/
private theorem ofNat_succ (t : ℕ) : Fin.ofNat d (t + 1) = Fin.ofNat d t + 1 := by
  ext
  simp [Fin.val_add]

omit [Fintype S] [DecidableEq S] [DiscreteMeasurableSpace S] [IsProbabilityMeasure Pr] in
/-- The pair of `t` modulo `d` and `X(t)` is a Markov chain. -/
private theorem isMarkovChain_cyclicMatrix {P : Fin d → Matrix S S ℝ} {μ : S → ℝ} {X : ℕ → Ω → S}
    (hX : IsCyclicChain Pr μ P X) :
    IsMarkovChain Pr (fun u ↦ if u.1 = 0 then μ u.2 else 0) (cyclicMatrix P)
      fun t ω ↦ (Fin.ofNat d t, X t ω) := by
  refine ⟨fun u ↦ ?_, fun t ↦ measurable_const.prodMk (hX.measurable t), fun N z ↦ ?_⟩
  · split_ifs
    exacts [hX.nonneg _, le_rfl]
  by_cases hz : ∀ t : Fin (N + 1), (z t).1 = Fin.ofNat d t
  · have hset : {ω | ∀ t : Fin (N + 1), (Fin.ofNat d t, X t ω) = z t} =
        {ω | ∀ t : Fin (N + 1), X t ω = (z t).2} := by
      ext ω
      simp only [Set.mem_ofPred, Prod.ext_iff, ← hz, true_and]
    have h0 : (z 0).1 = 0 := by simpa using hz 0
    have hμ : (if (z 0).1 = 0 then μ (z 0).2 else 0) = μ (z 0).2 := ite_eq_left h0
    rw [hset, hX.path N fun t ↦ (z t).2, hμ]
    congr 2
    refine prod_congr rfl fun t _ ↦ ?_
    have h1 : (z t.castSucc).1 = Fin.ofNat d t := hz t.castSucc
    have h2 : (z t.succ).1 = Fin.ofNat d t + 1 := by rw [hz, Fin.val_succ, ofNat_succ]
    simp only [cyclicMatrix, Matrix.of_apply, h1, h2, ite_true]
  · have hset : {ω | ∀ t : Fin (N + 1), (Fin.ofNat d t, X t ω) = z t} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω ↦ hz fun t ↦ (congrArg Prod.fst (hω t)).symm
    rw [hset, measure_empty, eq_comm, ENNReal.ofReal_eq_zero]
    refine le_of_eq (by_contra fun hne ↦ hz fun t ↦ ?_)
    rw [mul_eq_zero, not_or, prod_eq_zero_iff] at hne
    induction t using Fin.induction with
    | zero =>
      have h0 : (z 0).1 = 0 := by_contra fun h ↦ hne.1 (ite_eq_right h)
      simp [h0]
    | succ t ih =>
      have h1 : (z t.succ).1 = (z t.castSucc).1 + 1 :=
        by_contra fun h ↦ hne.2 ⟨t, mem_univ t, ite_eq_right h⟩
      rw [h1, ih, Fin.val_succ, ofNat_succ, Fin.val_castSucc]

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
/-- When the matrices used from time `a` to time `a + m` lead from `x` to `y`, the pair of the time
modulo `d` and the state goes from `(a, x)` to `(a + m, y)` in `m` steps. -/
private theorem cyclicMatrix_pow_pos_of_prod {P : Fin d → Matrix S S ℝ}
    (hP : ∀ k, P k ∈ Matrix.rowStochastic ℝ S) (a m : ℕ) {x y : S}
    (hxy : 0 < ((List.range m).map fun k ↦ P (Fin.ofNat d (a + k))).prod x y) :
    0 < (cyclicMatrix P ^ m) (Fin.ofNat d a, x) (Fin.ofNat d (a + m), y) := by
  induction m generalizing y with
  | zero =>
    obtain rfl : x = y := by
      by_contra h
      simp [h] at hxy
    simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, Matrix.mul_apply] at hxy
    obtain ⟨l, -, hl⟩ := exists_ne_zero_of_sum_ne_zero hxy.ne'
    have h1 := prod_map_nonneg (Q := fun k ↦ P (Fin.ofNat d (a + k))) (fun _ ↦ (hP _).1)
      (List.range m) x l
    refine Matrix.pow_add_apply_pos (cyclicMatrix_mem hP).1
      (ih (h1.lt_of_ne' (left_ne_zero_of_mul hl))) ?_
    rw [pow_one, ← add_assoc, ofNat_succ]
    simpa [cyclicMatrix] using ((hP _).1 l y).lt_of_ne' (right_ne_zero_of_mul hl)

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
/-- From each pair `(a, x)` the moves of the times `a, …, a + m - 1` lead to some pair
`(a + m, y)`. -/
private theorem exists_cyclicMatrix_pow_pos_right {P : Fin d → Matrix S S ℝ}
    (hP : ∀ k, P k ∈ Matrix.rowStochastic ℝ S) (a m : ℕ) (x : S) :
    ∃ y, 0 < (cyclicMatrix P ^ m) (Fin.ofNat d a, x) (Fin.ofNat d (a + m), y) := by
  induction m with
  | zero => exact ⟨x, by simp⟩
  | succ m ih =>
    obtain ⟨l, hl⟩ := ih
    obtain ⟨y, -, hy⟩ := exists_ne_zero_of_sum_ne_zero (s := univ)
      (f := P (Fin.ofNat d (a + m)) l)
      (by rw [Matrix.sum_row_of_mem_rowStochastic (hP _)]; exact one_ne_zero)
    refine ⟨y, Matrix.pow_add_apply_pos (cyclicMatrix_mem hP).1 hl ?_⟩
    rw [pow_one, ← add_assoc, ofNat_succ]
    simpa [cyclicMatrix] using ((hP _).1 l y).lt_of_ne' hy

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
/-- Each pair `(a + m, w)` is reached from some pair `(a, z)` by the moves of the times
`a, …, a + m - 1`, because `π P_k = π` and `π_w > 0`. -/
private theorem exists_cyclicMatrix_pow_pos_left {P : Fin d → Matrix S S ℝ}
    (hP : ∀ k, P k ∈ Matrix.rowStochastic ℝ S) (hπ : ∀ i, 0 < π i)
    (h : ∀ k, Matrix.vecMul π (P k) = π) (a m : ℕ) (w : S) :
    ∃ z, 0 < (cyclicMatrix P ^ m) (Fin.ofNat d a, z) (Fin.ofNat d (a + m), w) := by
  induction m generalizing w with
  | zero => exact ⟨w, by simp⟩
  | succ m ih =>
    have hw : ∑ l, π l * P (Fin.ofNat d (a + m)) l w = π w := congrFun (h _) w
    obtain ⟨l, -, hl⟩ := exists_ne_zero_of_sum_ne_zero (hw.trans_ne (hπ w).ne')
    obtain ⟨z, hz⟩ := ih l
    refine ⟨z, Matrix.pow_add_apply_pos (cyclicMatrix_mem hP).1 hz ?_⟩
    rw [pow_one, ← add_assoc, ofNat_succ]
    simpa [cyclicMatrix] using ((hP _).1 l w).lt_of_ne' (right_ne_zero_of_mul hl)

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
/-- The chain of the pairs of `t` modulo `d` and `X(t)` is irreducible: from `(k, x)` the moves
`P_{k+1}, …, P_d` lead to some `(0, y)`, the powers of `P_1 ⋯ P_d` lead from there to each `(0, z)`,
and each `(l, w)` is reached from some `(0, z)`. -/
private theorem isIrreducible_cyclicMatrix {P : Fin d → Matrix S S ℝ}
    (hP : ∀ k, P k ∈ Matrix.rowStochastic ℝ S) (hπ : ∀ i, 0 < π i)
    (h : ∀ k, Matrix.vecMul π (P k) = π) (hirr : (List.ofFn P).prod.IsIrreducible) :
    (cyclicMatrix P).IsIrreducible := by
  have hC := (cyclicMatrix_mem hP).1
  rw [Matrix.isIrreducible_iff_exists_pow_pos hC]
  rintro ⟨k, x⟩ ⟨l, w⟩
  obtain ⟨y, hy⟩ := exists_cyclicMatrix_pow_pos_right hP k (d - k) x
  obtain ⟨z, hz⟩ := exists_cyclicMatrix_pow_pos_left hP hπ h 0 l w
  obtain ⟨n, -, hn⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hirr.nonneg).1 hirr y z
  have hpow (n : ℕ) : ((List.range (d * n)).map fun k ↦ P (Fin.ofNat d (0 + k))).prod =
      (List.ofFn P).prod ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [mul_add, mul_one, List.range_add, List.map_append, List.prod_append, ih, pow_succ,
        List.map_map]
      congr 2
      simpa [Function.comp_def] using map_range_eq_ofFn P n
  have hyz := cyclicMatrix_pow_pos_of_prod hP 0 (d * n) (x := y) (y := z) (by rwa [hpow])
  have hk : Fin.ofNat d k = k := by ext; simp
  have hl : Fin.ofNat d (0 + l) = l := by ext; simp
  have h1 : Fin.ofNat d (k + (d - k)) = 0 := by
    rw [Nat.add_sub_of_le k.2.le]
    ext
    simp
  have h2 : Fin.ofNat d (0 + d * n) = 0 := by ext; simp
  have h3 : Fin.ofNat d 0 = 0 := by ext; simp
  rw [hk, h1] at hy
  rw [h3, h2] at hyz
  rw [h3, hl] at hz
  exact ⟨d - k + d * n + l, by have := k.2; omega,
    Matrix.pow_add_apply_pos hC (Matrix.pow_add_apply_pos hC hy hyz) hz⟩

/-- **Averages over all times** (`2.4:alltimes`), p. 102: the observed values of `f` may be averaged
at all times `t` of the original process: if `π P_k = π` for each `k`, `π_i > 0`, and `P_1 ⋯ P_d` is
irreducible, the average tends to `E_π(f)` in mean square. -/
theorem all_times {P : Fin d → Matrix S S ℝ} (hP : ∀ k, P k ∈ Matrix.rowStochastic ℝ S)
    (hπ : ∀ i, 0 < π i) (hπ1 : ∑ i, π i = 1) (h : ∀ k, Matrix.vecMul π (P k) = π)
    (hirr : (List.ofFn P).prod.IsIrreducible) (f : S → ℝ) {μ : S → ℝ} {X : ℕ → Ω → S}
    (hX : IsCyclicChain Pr μ P X) :
    Tendsto (fun N : ℕ ↦ ∫ ω, (timeMean (fun t ω ↦ f (X t ω)) N ω - ∑ i, f i * π i) ^ 2 ∂Pr) atTop
      (𝓝 0) := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have hlim := External.Chung1960.tendsto_meanSquare_timeMean (cyclicMatrix_mem hP)
    (isIrreducible_cyclicMatrix hP hπ h hirr)
    (isStationary_cyclicMatrix (fun i ↦ (hπ i).le) hπ1 h) (fun u ↦ f u.2)
    (isMarkovChain_cyclicMatrix hX)
  have hmean : ∑ u : Fin d × S, f u.2 * (π u.2 / d) = ∑ i, f i * π i := by
    simp only [Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_sum]
    exact sum_congr rfl fun i _ ↦ by field_simp
  rwa [hmean] at hlim

end Matrices

/-- **Moves in a fixed sequence, general sample spaces** (`2.4:product-densities`), p. 102: a
distribution that is stationary for each of the kernels `P_1, …, P_d` is stationary for the process
that uses them in turn. -/
theorem product_invariant {X : Type*} [MeasurableSpace X] {π : Measure X} (Ps : List (Kernel X X))
    (h : ∀ P ∈ Ps, P.Invariant π) : (Ps.foldl (fun K P ↦ P ∘ₖ K) Kernel.id).Invariant π := by
  have hacc (K : Kernel X X) (hK : K.Invariant π) :
      (Ps.foldl (fun K P ↦ P ∘ₖ K) K).Invariant π := by
    induction Ps generalizing K with
    | nil => exact hK
    | cons P Ps ih =>
      exact ih (fun Q hQ ↦ h Q (List.mem_cons_of_mem P hQ)) _
        ((h P List.mem_cons_self).comp hK)
  exact hacc Kernel.id Measure.bind_dirac

end Hastings1970
