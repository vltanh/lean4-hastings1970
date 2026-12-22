module

public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Topology.UniformSpace.Ascoli

/-! # Random walks on groups

The walk on a group `G` with step distribution `ν` moves from `g` to `h g`, with `h` of distribution
`ν`. A left invariant measure is invariant for it. On a compact group, when the support of `ν`
generates the group, the time averages of a continuous function along the walk tend to its integral
with respect to the invariant probability measure, in mean square, for every starting point.

## Main definitions

* `ProbabilityTheory.leftWalk ν`: the transition kernel of the walk.

## Main results

* `ProbabilityTheory.leftWalk_invariant`, `ProbabilityTheory.leftWalk_isReversible`.
* `ProbabilityTheory.exists_pow_leftWalk_pos`: the walk reaches every nonempty open set with
  positive probability.
* `ProbabilityTheory.eq_of_invariant_leftWalk`: uniqueness of the invariant probability measure.
* `ProbabilityTheory.tendsto_meanSquare_leftWalk`: convergence of the time averages in mean square.
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace ProbabilityTheory

section Kernel

variable {G : Type*} [Group G] [MeasurableSpace G]

/-- The transition kernel of the walk that moves from `g` to `h g`, with `h` of distribution `ν`. -/
noncomputable def leftWalk (ν : Measure G) [SFinite ν] : Kernel G G :=
  (Kernel.const G ν ×ₖ Kernel.id).map fun z ↦ z.1 * z.2

variable [MeasurableMul₂ G] {ν : Measure G} [IsProbabilityMeasure ν] {μ : Measure G} [SFinite μ]
  [μ.IsMulLeftInvariant]

instance : IsMarkovKernel (leftWalk ν) :=
  Kernel.IsMarkovKernel.map _ measurable_mul

/-- The law of the next position of the walk from `g` is the image of the step distribution under
right multiplication by `g`. -/
theorem leftWalk_apply (ν : Measure G) [SFinite ν] (g : G) :
    leftWalk ν g = ν.map (· * g) := by
  rw [leftWalk, Kernel.map_apply _ measurable_mul, Kernel.prod_apply, Kernel.const_apply,
    Kernel.id_apply, Measure.prod_dirac, Measure.map_map measurable_mul (by fun_prop)]
  rfl

/-- The probability that the walk moves from `g` into `A` is that of the steps `h` with
`h g ∈ A`. -/
theorem leftWalk_apply' (ν : Measure G) [SFinite ν] (g : G) {A : Set G} (hA : MeasurableSet A) :
    leftWalk ν g A = ν {h | h * g ∈ A} := by
  rw [leftWalk_apply, Measure.map_apply (measurable_mul_const g) hA]
  rfl

/-- The integral of a function over the next position of the walk from `g`. -/
theorem integral_leftWalk {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : G → F}
    (hf : StronglyMeasurable f) (g : G) :
    ∫ x, f x ∂(leftWalk ν g) = ∫ h, f (h * g) ∂ν := by
  rw [leftWalk_apply, integral_map (by fun_prop) hf.aestronglyMeasurable]

omit [μ.IsMulLeftInvariant] in
/-- The mass that the walk moves from `A` to `B`, as an integral over the step. -/
private theorem setLIntegral_leftWalk {A B : Set G} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    ∫⁻ g in A, leftWalk ν g B ∂μ = ∫⁻ h, μ {g | g ∈ A ∧ h * g ∈ B} ∂ν := by
  have h1 : ∀ g, A.indicator (fun g ↦ leftWalk ν g B) g =
      ∫⁻ h, {z : G × G | z.2 ∈ A ∧ z.1 * z.2 ∈ B}.indicator 1 (h, g) ∂ν := fun g ↦ by
    by_cases hg : g ∈ A
    · have h2 : MeasurableSet {h | h * g ∈ B} := measurable_mul_const g hB
      rw [Set.indicator_of_mem hg, leftWalk_apply' ν g hB, ← lintegral_indicator_one h2]
      refine lintegral_congr fun h ↦ ?_
      by_cases h3 : h * g ∈ B <;> simp [Set.indicator, hg, h3]
    · simp [Set.indicator, hg]
  have hS : MeasurableSet {z : G × G | z.2 ∈ A ∧ z.1 * z.2 ∈ B} :=
    (measurable_snd hA).inter (measurable_mul hB)
  rw [← lintegral_indicator hA, lintegral_congr h1, lintegral_lintegral_swap]
  · refine lintegral_congr fun h ↦ ?_
    exact lintegral_indicator_one (measurable_prodMk_left (x := h) hS)
  · exact ((measurable_one.indicator hS).comp measurable_swap).aemeasurable

/-- A left invariant measure is invariant for the walk. -/
theorem leftWalk_invariant : (leftWalk ν).Invariant μ := by
  ext A hA
  rw [Measure.bind_apply hA (Kernel.aemeasurable _), ← setLIntegral_univ,
    setLIntegral_leftWalk .univ hA]
  calc ∫⁻ h, μ {g | g ∈ Set.univ ∧ h * g ∈ A} ∂ν = ∫⁻ _, μ A ∂ν := by
        refine lintegral_congr fun h ↦ ?_
        rw [← measure_preimage_mul μ h A]
        simp [Set.preimage]
    _ = μ A := by simp

/-- When `h` and `h⁻¹` have the same distribution, the walk satisfies the detailed balance condition
with respect to a left invariant measure. -/
theorem leftWalk_isReversible [MeasurableInv G] [ν.IsInvInvariant] :
    (leftWalk ν).IsReversible μ := by
  intro A B hA hB
  rw [setLIntegral_leftWalk hA hB, setLIntegral_leftWalk hB hA,
    ← lintegral_inv_eq_self (μ := ν) fun h ↦ μ {g | g ∈ B ∧ h * g ∈ A}]
  refine lintegral_congr fun h ↦ ?_
  rw [← measure_preimage_mul μ h {g | g ∈ B ∧ h⁻¹ * g ∈ A}]
  congr 1
  ext g
  simp [and_comm]

end Kernel

section Compact

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {ν : Measure G} [IsProbabilityMeasure ν] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant]

/-! ### The transition operator on continuous functions -/

omit [Group G] [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G] in
private theorem integrable_continuousMap (ρ : Measure G) [IsFiniteMeasure ρ] (f : C(G, ℝ)) :
    Integrable f ρ :=
  .of_bound f.continuous.aestronglyMeasurable ‖f‖ (.of_forall f.norm_coe_le_norm)

omit [T2Space G] in
private theorem continuous_integral_mul (ν : Measure G) [IsProbabilityMeasure ν] (f : C(G, ℝ)) :
    Continuous fun g ↦ ∫ h, f (h * g) ∂ν :=
  continuous_of_dominated (bound := fun _ ↦ ‖f‖)
    (fun g ↦ (f.continuous.comp (continuous_mul_const g)).aestronglyMeasurable)
    (fun _ ↦ .of_forall fun _ ↦ f.norm_coe_le_norm _) (integrable_const _)
    (.of_forall fun h ↦ f.continuous.comp (continuous_const_mul h))

/-- The transition operator `(P f)(g) = ∫ f (h g) ν(dh)` of the walk on the continuous functions. -/
private noncomputable def walkOp (ν : Measure G) [IsProbabilityMeasure ν] :
    C(G, ℝ) →L[ℝ] C(G, ℝ) :=
  LinearMap.mkContinuous
    { toFun f := ⟨fun g ↦ ∫ h, f (h * g) ∂ν, continuous_integral_mul ν f⟩
      map_add' f₁ f₂ := by
        ext g
        exact integral_add
          (integrable_continuousMap ν (f₁.comp ⟨_, continuous_mul_const g⟩))
          (integrable_continuousMap ν (f₂.comp ⟨_, continuous_mul_const g⟩))
      map_smul' c f := by
        ext g
        exact integral_const_mul c _ } 1 fun f ↦ by
    rw [one_mul]
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun g ↦ ?_
    simpa using norm_integral_le_of_norm_le_const (μ := ν)
      (.of_forall fun h ↦ f.norm_coe_le_norm (h * g))

omit [T2Space G] in
private theorem walkOp_apply (f : C(G, ℝ)) (g : G) : walkOp ν f g = ∫ h, f (h * g) ∂ν := rfl

omit [T2Space G] in
private theorem norm_walkOp_le (f : C(G, ℝ)) : ‖walkOp ν f‖ ≤ ‖f‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun g ↦ ?_
  simpa [walkOp_apply] using norm_integral_le_of_norm_le_const (μ := ν)
    (.of_forall fun h ↦ f.norm_coe_le_norm (h * g))

omit [T2Space G] in
private theorem norm_walkOp_pow_le (f : C(G, ℝ)) (n : ℕ) : ‖(walkOp ν ^ n) f‖ ≤ ‖f‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact (norm_walkOp_le _).trans ih

omit [T2Space G] in
/-- An invariant measure gives `P f` and `f` the same integral. -/
private theorem integral_walkOp {ρ : Measure G} [IsProbabilityMeasure ρ]
    (hρ : (leftWalk ν).Invariant ρ) (f : C(G, ℝ)) : ∫ g, walkOp ν f g ∂ρ = ∫ g, f g ∂ρ := by
  have h1 : (leftWalk ν ∘ₖ Kernel.const Unit ρ) () = ρ := by
    rw [← Measure.comp_eq_comp_const_apply, hρ.def]
  have h2 := Kernel.integral_comp (η := leftWalk ν) (κ := Kernel.const Unit ρ) (a := ())
    (integrable_continuousMap _ f)
  rw [h1, Kernel.const_apply] at h2
  rw [h2]
  exact integral_congr_ae (.of_forall fun g ↦
    (integral_leftWalk f.continuous.stronglyMeasurable g).symm)

omit [T2Space G] in
private theorem integral_walkOp_pow {ρ : Measure G} [IsProbabilityMeasure ρ]
    (hρ : (leftWalk ν).Invariant ρ) (f : C(G, ℝ)) (n : ℕ) :
    ∫ g, (walkOp ν ^ n) f g ∂ρ = ∫ g, f g ∂ρ := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, integral_walkOp hρ, ih]

omit [T2Space G] in
/-- **Maximum principle.** When the products of elements of the support of `ν` are all of the group,
a continuous function that is fixed by the transition operator is constant. -/
private theorem eq_const_of_walkOp_eq
    (hgen : ∀ g : G, ∃ l : List G, (∀ h ∈ l, h ∈ ν.support) ∧ g = l.prod) {F : C(G, ℝ)}
    (hF : walkOp ν F = F) : ∃ c : ℝ, F = ContinuousMap.const G c := by
  obtain ⟨g₀, -, hg₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty F.continuous.continuousOn
  have hmax : ∀ g, F g ≤ F g₀ := fun g ↦ hg₀ (Set.mem_univ g)
  -- the maximum points are stable under left multiplication by the support
  have hstep : ∀ g, F g = F g₀ → ∀ h ∈ ν.support, F (h * g) = F g₀ := by
    intro g hg h hh
    have hc : Continuous fun h ↦ F g₀ - F (h * g) :=
      continuous_const.sub (F.continuous.comp (continuous_mul_const g))
    have hint : ∫ h, (F g₀ - F (h * g)) ∂ν = 0 := by
      have h1 : ∫ h, F (h * g) ∂ν = F g₀ := by
        rw [← walkOp_apply, hF, hg]
      have h2 : Integrable (fun h ↦ F (h * g)) ν :=
        integrable_continuousMap ν (F.comp ⟨_, continuous_mul_const g⟩)
      rw [integral_sub (integrable_const _) h2, h1]
      simp
    have hae := (integral_eq_zero_iff_of_nonneg (fun h ↦ sub_nonneg.2 (hmax (h * g)))
      (integrable_continuousMap ν ⟨_, hc⟩)).1 hint
    by_contra hne
    have hU : {h | F g₀ - F (h * g) ≠ 0} ∈ 𝓝 h :=
      (isOpen_ne_fun hc continuous_const).mem_nhds fun h0 ↦ hne (sub_eq_zero.1 h0).symm
    exact (Measure.mem_support_iff_forall h |>.1 hh _ hU).ne' (ae_iff.1 hae)
  have hlist : ∀ l : List G, (∀ h ∈ l, h ∈ ν.support) → F (l.prod * g₀) = F g₀ := by
    intro l
    induction l with
    | nil => simp
    | cons h l ih =>
      intro hl
      rw [List.prod_cons, mul_assoc]
      exact hstep _ (ih fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)) h
        (hl h List.mem_cons_self)
  refine ⟨F g₀, ContinuousMap.ext fun g ↦ ?_⟩
  obtain ⟨l, hl, hg⟩ := hgen (g * g₀⁻¹)
  have h1 := hlist l hl
  rwa [← hg, inv_mul_cancel_right] at h1

/-! ### Uniform convergence of the averages -/

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- **Arzelà–Ascoli** for the functions with a given bound and a given modulus of continuity. -/
private theorem isCompact_setOf_dist_le (C : ℝ) {d : G → G → ℝ}
    (hd : ∀ g, Tendsto (d g) (𝓝 g) (𝓝 0)) :
    IsCompact {F : C(G, ℝ) | (∀ g, F g ∈ Metric.closedBall 0 C) ∧
      ∀ g g', dist (F g) (F g') ≤ d g g'} := by
  refine ArzelaAscoli.isCompact_of_equicontinuous _ ?_ fun g ↦
    Metric.equicontinuousAt_of_continuity_modulus (d g) (hd g) _
      (.of_forall fun g' F ↦ F.2.2 g g')
  have himage : ContinuousMap.toFun '' {F : C(G, ℝ) | (∀ g, F g ∈ Metric.closedBall 0 C) ∧
      ∀ g g', dist (F g) (F g') ≤ d g g'} = (Set.univ.pi fun _ ↦ Metric.closedBall 0 C) ∩
        {F : G → ℝ | ∀ g g', dist (F g) (F g') ≤ d g g'} := by
    ext F
    constructor
    · rintro ⟨F, hF, rfl⟩
      exact ⟨fun g _ ↦ hF.1 g, hF.2⟩
    · rintro ⟨hF1, hF2⟩
      refine ⟨⟨F, continuous_iff_continuousAt.2 fun g ↦ ?_⟩, ⟨fun g ↦ hF1 g trivial, hF2⟩, rfl⟩
      refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun g' ↦ ?_)
        (hd g))
      rw [dist_comm]
      exact hF2 g g'
  rw [himage]
  refine (isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 C).inter_right ?_
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun g ↦ isClosed_iInter fun g' ↦
    isClosed_le ((continuous_apply g).dist (continuous_apply g')) continuous_const

omit [T2Space G] in
/-- The variation of `P ^ n f` between `g` and `g'` is at most that of the right translates
of `f`. -/
private theorem abs_walkOp_pow_sub_le (f : C(G, ℝ)) {g g' : G} {δ : ℝ}
    (h : ∀ x, |f (x * g) - f (x * g')| ≤ δ) (n : ℕ) (x : G) :
    |(walkOp ν ^ n) f (x * g) - (walkOp ν ^ n) f (x * g')| ≤ δ := by
  induction n generalizing x with
  | zero => exact h x
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, walkOp_apply, walkOp_apply]
    set F := (walkOp ν ^ n) f
    have hint : ∀ y, Integrable (fun h ↦ F (h * y)) ν := fun y ↦
      integrable_continuousMap ν (F.comp ⟨_, continuous_mul_const y⟩)
    rw [← integral_sub (hint _) (hint _), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := δ) (.of_forall fun h ↦ ?_)).trans (by simp)
    rw [← mul_assoc, ← mul_assoc]
    exact ih (h * x)

/-- The average `(1 / N) ∑_{1 ≤ t ≤ N} P ^ t f`. -/
private noncomputable def walkAverage (ν : Measure G) [IsProbabilityMeasure ν] (f : C(G, ℝ))
    (N : ℕ) : C(G, ℝ) :=
  (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, (walkOp ν ^ (k + 1)) f

omit [T2Space G] in
private theorem walkAverage_apply (f : C(G, ℝ)) (N : ℕ) (g : G) :
    walkAverage ν f N g = (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, (walkOp ν ^ (k + 1)) f g := by
  simp [walkAverage]

omit [T2Space G] in
private theorem norm_walkOp_walkAverage_sub_le (f : C(G, ℝ)) (N : ℕ) :
    ‖walkOp ν (walkAverage ν f N) - walkAverage ν f N‖ ≤ 2 * ‖f‖ / N := by
  have h1 : walkOp ν (walkAverage ν f N) - walkAverage ν f N =
      (N : ℝ)⁻¹ • ((walkOp ν ^ (N + 1)) f - (walkOp ν ^ 1) f) := by
    rw [← Finset.sum_range_sub (fun k ↦ (walkOp ν ^ (k + 1)) f), Finset.sum_sub_distrib,
      smul_sub, walkAverage, map_smul, map_sum]
    simp only [pow_succ' (walkOp ν) (_ + 1), mul_apply_eq_comp]
  rw [h1, norm_smul, norm_inv, Real.norm_natCast, div_eq_inv_mul, two_mul]
  gcongr
  exact (norm_sub_le _ _).trans (add_le_add (norm_walkOp_pow_le f _) (norm_walkOp_pow_le f _))

omit [T2Space G] in
private theorem integral_walkAverage {ρ : Measure G} [IsProbabilityMeasure ρ]
    (hρ : (leftWalk ν).Invariant ρ) (f : C(G, ℝ)) {N : ℕ} (hN : N ≠ 0) :
    ∫ g, walkAverage ν f N g ∂ρ = ∫ g, f g ∂ρ := by
  simp only [walkAverage_apply]
  rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ integrable_continuousMap ρ _]
  simp only [integral_walkOp_pow hρ, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hN)]

private theorem eq_of_mapClusterPt_of_tendsto {X Y : Type*} [TopologicalSpace X] [T2Space X]
    {l : Filter Y} {u : Y → X} {x y : X} (hx : MapClusterPt x l u) (hy : Tendsto u l (𝓝 y)) :
    x = y :=
  eq_of_nhds_neBot (NeBot.mono hx (inf_le_inf_left _ hy))

omit [Group G] [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G] in
private theorem continuous_integral_continuousMap (ρ : Measure G) [IsProbabilityMeasure ρ] :
    Continuous fun F : C(G, ℝ) ↦ ∫ g, F g ∂ρ := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun F F' ↦ ?_).continuous
  rw [dist_eq_norm, ← integral_sub (integrable_continuousMap ρ F) (integrable_continuousMap ρ F')]
  refine (norm_integral_le_of_norm_le_const (C := dist F F') (.of_forall fun g ↦ ?_)).trans
    (by simp)
  rw [← dist_eq_norm]
  exact ContinuousMap.dist_apply_le_dist g

omit [T2Space G] in
/-- The averages of a continuous function over the first `N` steps of the walk tend to its integral,
uniformly in the starting point. -/
private theorem tendsto_walkAverage
    (hgen : ∀ g : G, ∃ l : List G, (∀ h ∈ l, h ∈ ν.support) ∧ g = l.prod) (f : C(G, ℝ)) :
    Tendsto (walkAverage ν f) atTop (𝓝 (ContinuousMap.const G (∫ g, f g ∂μ))) := by
  -- the right translates of `f` depend continuously on the translation
  let Φ : C(G, C(G, ℝ)) :=
    ContinuousMap.curry ⟨fun z : G × G ↦ f (z.2 * z.1), by fun_prop⟩
  have hd : ∀ g, Tendsto (fun g' ↦ dist (Φ g) (Φ g')) (𝓝 g) (𝓝 0) := fun g ↦ by
    have h1 : Continuous fun g' ↦ dist (Φ g) (Φ g') := continuous_const.dist Φ.continuous
    simpa using h1.tendsto g
  refine (isCompact_setOf_dist_le ‖f‖ hd).tendsto_nhds_of_unique_mapClusterPt
    (.of_forall fun N ↦ ⟨fun g ↦ ?_, fun g g' ↦ ?_⟩) fun F _ hF ↦ ?_
  · rcases eq_or_ne N 0 with rfl | hN
    · simp [walkAverage_apply]
    rw [mem_closedBall_zero_iff, walkAverage_apply, norm_mul, norm_inv, Real.norm_natCast,
      inv_mul_le_iff₀ (by positivity)]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ ‖f‖ fun k _ ↦ ?_).trans ?_)
    · exact (ContinuousMap.norm_coe_le_norm _ g).trans (norm_walkOp_pow_le f _)
    · simp
  · rcases eq_or_ne N 0 with rfl | hN
    · simp [walkAverage_apply]
    rw [Real.dist_eq, walkAverage_apply, walkAverage_apply, ← mul_sub, ← Finset.sum_sub_distrib,
      abs_mul, abs_inv, Nat.abs_cast, inv_mul_le_iff₀ (by positivity)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ (dist (Φ g) (Φ g')) fun k _ ↦ ?_).trans ?_)
    · have h1 := abs_walkOp_pow_sub_le (ν := ν) f (g := g) (g' := g') (δ := dist (Φ g) (Φ g'))
        (fun x ↦ ContinuousMap.dist_apply_le_dist (f := Φ g) (g := Φ g') x) (k + 1) 1
      rwa [one_mul, one_mul] at h1
    · simp
  · -- a cluster point is fixed by the transition operator
    have h1 : walkOp ν F - F = 0 := by
      have h2 : MapClusterPt (walkOp ν F - F) atTop
          fun N ↦ walkOp ν (walkAverage ν f N) - walkAverage ν f N :=
        hF.continuousAt_comp (f := fun A ↦ walkOp ν A - A) (by fun_prop)
      have h3 : Tendsto (fun N ↦ walkOp ν (walkAverage ν f N) - walkAverage ν f N) atTop (𝓝 0) :=
        squeeze_zero_norm (norm_walkOp_walkAverage_sub_le f)
          (tendsto_const_div_atTop_nhds_zero_nat _)
      exact eq_of_mapClusterPt_of_tendsto h2 h3
    obtain ⟨c, rfl⟩ := eq_const_of_walkOp_eq hgen (sub_eq_zero.1 h1)
    have h2 : MapClusterPt (∫ _, c ∂μ) atTop fun N ↦ ∫ g, walkAverage ν f N g ∂μ :=
      hF.continuousAt_comp (f := fun F : C(G, ℝ) ↦ ∫ g, F g ∂μ)
        (continuous_integral_continuousMap μ).continuousAt
    have h3 : Tendsto (fun N ↦ ∫ g, walkAverage ν f N g ∂μ) atTop (𝓝 (∫ g, f g ∂μ)) :=
      tendsto_const_nhds.congr' ((eventually_ne_atTop 0).mono fun N hN ↦
        (integral_walkAverage leftWalk_invariant f hN).symm)
    have h4 := eq_of_mapClusterPt_of_tendsto h2 h3
    rw [integral_const, probReal_univ, one_smul] at h4
    rw [h4]

/-- On a compact group whose elements are products of elements of the support of `ν`, the left
invariant probability measure is the only invariant probability measure of the walk. -/
theorem eq_of_invariant_leftWalk
    (hgen : ∀ g : G, ∃ l : List G, (∀ h ∈ l, h ∈ ν.support) ∧ g = l.prod) {ρ : Measure G}
    [IsProbabilityMeasure ρ] (hρ : (leftWalk ν).Invariant ρ) : ρ = μ := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  have h1 := ((continuous_integral_continuousMap ρ).tendsto _).comp
    (tendsto_walkAverage (μ := μ) hgen f.toContinuousMap)
  have h2 : Tendsto (fun N ↦ ∫ g, walkAverage ν f.toContinuousMap N g ∂ρ) atTop
      (𝓝 (∫ g, f g ∂ρ)) :=
    tendsto_const_nhds.congr' ((eventually_ne_atTop 0).mono fun N hN ↦
      (integral_walkAverage hρ f.toContinuousMap hN).symm)
  simpa using tendsto_nhds_unique h2 h1

omit [CompactSpace G] [T2Space G] in
/-- The walk from `g` is in every neighborhood of `h₁ ⋯ h_n g` after `n` steps with positive
probability, when the `h_i` are in the support of the step distribution. -/
private theorem pow_leftWalk_pos {l : List G} (hl : ∀ h ∈ l, h ∈ ν.support) (g : G) {U : Set G}
    (hU : IsOpen U) (h : l.prod * g ∈ U) : 0 < (leftWalk ν ^ l.length) g U := by
  induction l generalizing U with
  | nil =>
    have h1 : g ∈ U := by simpa using h
    rw [List.length_nil, pow_zero, show (1 : Kernel G G) = Kernel.id from rfl, Kernel.id_apply,
      Measure.dirac_apply_of_mem h1]
    exact one_pos
  | cons a l ih =>
    rw [List.prod_cons, mul_assoc] at h
    obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.1
      ((hU.preimage continuous_mul).mem_nhds (show (a, l.prod * g) ∈ _ from h))
    obtain ⟨W', hW', hWo, hgW⟩ := mem_nhds_iff.1 hW
    have h1 := ih (fun h hh ↦ hl h (List.mem_cons_of_mem _ hh)) hWo hgW
    have h2 : 0 < ν V := (Measure.mem_support_iff_forall a).1 (hl a List.mem_cons_self) V hV
    rw [List.length_cons, Kernel.pow_succ_apply_eq_lintegral _ _ _ hU.measurableSet]
    calc 0 < ν V * (leftWalk ν ^ l.length) g W' := ENNReal.mul_pos h2.ne' h1.ne'
      _ = ∫⁻ _ in W', ν V ∂((leftWalk ν ^ l.length) g) := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ b in W', leftWalk ν b U ∂((leftWalk ν ^ l.length) g) := by
        refine setLIntegral_mono (Kernel.measurable_coe _ hU.measurableSet) fun b hb ↦ ?_
        rw [leftWalk_apply' _ _ hU.measurableSet]
        exact measure_mono fun x hx ↦ hVW (Set.mk_mem_prod hx (hW' hb))
      _ ≤ _ := setLIntegral_le_lintegral _ _

omit [CompactSpace G] [T2Space G] in
/-- When every element of the group is a product of elements of the support of `ν`, the walk reaches
every nonempty open set, from every starting point, in some positive number of steps with positive
probability. -/
theorem exists_pow_leftWalk_pos
    (hgen : ∀ g : G, ∃ l : List G, (∀ h ∈ l, h ∈ ν.support) ∧ g = l.prod) (g : G) {U : Set G}
    (hU : IsOpen U) (hne : U.Nonempty) : ∃ n, 0 < n ∧ 0 < (leftWalk ν ^ n) g U := by
  obtain ⟨u, hu⟩ := hne
  by_contra! hcon
  -- If no positive number of steps leads to `U`, then none does from almost every first state.
  have h1 (n : ℕ) : ∀ᵐ b ∂leftWalk ν g, (leftWalk ν ^ n) b U = 0 := by
    have h2 := hcon (n + 1) n.succ_pos
    rw [pow_succ, show ∀ κ η : Kernel G G, κ * η = κ ∘ₖ η from fun _ _ ↦ rfl,
      Kernel.comp_apply' _ _ _ hU.measurableSet] at h2
    exact (lintegral_eq_zero_iff (Kernel.measurable_coe _ hU.measurableSet)).1
      (le_antisymm h2 bot_le)
  obtain ⟨b, hb⟩ := (ae_all_iff.2 h1).exists
  obtain ⟨l, hl, h⟩ := hgen (u * b⁻¹)
  exact (pow_leftWalk_pos hl b hU (by rwa [← h, inv_mul_cancel_right])).ne' (hb l.length)

/-! ### Convergence in mean square -/

/-- The square of a sum, with the products of different terms grouped by the first index. -/
private theorem sum_range_sq (y : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ Finset.range N, y i) ^ 2 = ∑ i ∈ Finset.range N, y i ^ 2 +
      2 * ∑ i ∈ Finset.range N, ∑ k ∈ Finset.range (N - 1 - i), y i * y (i + (k + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : ∀ i ∈ Finset.range N, ∑ k ∈ Finset.range (N + 1 - 1 - i), y i * y (i + (k + 1)) =
        ∑ k ∈ Finset.range (N - 1 - i), y i * y (i + (k + 1)) + y i * y N := fun i hi ↦ by
      have h2 := Finset.mem_range.1 hi
      rw [show N + 1 - 1 - i = N - 1 - i + 1 by lia, Finset.sum_range_succ,
        show i + (N - 1 - i + 1) = N by lia]
    rw [Finset.sum_range_succ, add_sq, ih, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_mul]
    simp
    ring

section Path

variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
  {E W : ℕ → Ω → G}

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [BorelSpace G] [MeasurableSpace Ω] in
/-- The position of the walk at time `s ≤ t` is a function of the first `t` steps. -/
private theorem exists_eq_steps [MeasurableMul₂ G] {g₀ : G} (h0 : ∀ ω, W 0 ω = g₀)
    (hW : ∀ t ω, W (t + 1) ω = E t ω * W t ω) (t s : ℕ) (hst : s ≤ t) :
    ∃ w : (Finset.range t → G) → G, Measurable w ∧ ∀ ω, W s ω = w fun i ↦ E i ω := by
  induction s with
  | zero => exact ⟨fun _ ↦ g₀, measurable_const, h0⟩
  | succ s ih =>
    obtain ⟨w, hw, hwW⟩ := ih (by lia)
    exact ⟨fun x ↦ x ⟨s, Finset.mem_range.2 hst⟩ * w x, (measurable_pi_apply _).mul hw,
      fun ω ↦ by rw [hW, hwW]⟩

omit [CompactSpace G] [T2Space G] [IsProbabilityMeasure ν] [IsProbabilityMeasure Pr] in
private theorem aemeasurable_walk (hE : ∀ t, HasLaw (E t) ν Pr) {g₀ : G} (h0 : ∀ ω, W 0 ω = g₀)
    (hW : ∀ t ω, W (t + 1) ω = E t ω * W t ω) (t : ℕ) : AEMeasurable (W t) Pr := by
  obtain ⟨w, hw, hwW⟩ := exists_eq_steps h0 hW t t le_rfl
  rw [funext hwW]
  exact hw.comp_aemeasurable (.of_eval fun i ↦ (hE i).aemeasurable)

omit [T2Space G] in
/-- The one-step identity `E[ψ(W s) χ(W (t + 1))] = E[ψ(W s) (P χ)(W t)]` for `s ≤ t`: the step
`E t` is independent of `(W s, W t)`. -/
private theorem integral_mul_walk_succ (hE : ∀ t, HasLaw (E t) ν Pr) (hind : iIndepFun E Pr)
    {g₀ : G} (h0 : ∀ ω, W 0 ω = g₀) (hW : ∀ t ω, W (t + 1) ω = E t ω * W t ω) (ψ χ : C(G, ℝ))
    {s t : ℕ} (hst : s ≤ t) :
    ∫ ω, ψ (W s ω) * χ (W (t + 1) ω) ∂Pr = ∫ ω, ψ (W s ω) * walkOp ν χ (W t ω) ∂Pr := by
  obtain ⟨w₁, hw₁, hW₁⟩ := exists_eq_steps h0 hW t s hst
  obtain ⟨w₂, hw₂, hW₂⟩ := exists_eq_steps h0 hW t t le_rfl
  have hW₁₂ : AEMeasurable (fun ω ↦ (W s ω, W t ω)) Pr :=
    (aemeasurable_walk hE h0 hW s).prodMk (aemeasurable_walk hE h0 hW t)
  have hindep : IndepFun (fun ω ↦ (W s ω, W t ω)) (E t) Pr := by
    have h1 := (hind.indepFun_finset₀ (Finset.range t) {t} (by simp)
      fun i ↦ (hE i).aemeasurable).comp (hw₁.prodMk hw₂)
      (measurable_pi_apply (⟨t, Finset.mem_singleton_self t⟩ : ({t} : Finset ℕ)))
    refine h1.congr (.of_forall fun ω ↦ ?_) (.of_forall fun ω ↦ rfl)
    simp [hW₁, hW₂]
  have hmap := hindep.map_prod_eq_prod_map_map hW₁₂ (hE t).aemeasurable
  rw [(hE t).map_eq] at hmap
  have hcont : Continuous fun z : (G × G) × G ↦ ψ z.1.1 * χ (z.2 * z.1.2) := by fun_prop
  have hcont' : Continuous fun z : G × G ↦ ψ z.1 * walkOp ν χ z.2 := by fun_prop
  calc ∫ ω, ψ (W s ω) * χ (W (t + 1) ω) ∂Pr
      = ∫ z, ψ z.1.1 * χ (z.2 * z.1.2) ∂(Pr.map fun ω ↦ ((W s ω, W t ω), E t ω)) := by
        rw [integral_map (hW₁₂.prodMk (hE t).aemeasurable) hcont.aestronglyMeasurable]
        simp only [hW]
    _ = ∫ z, ψ z.1 * walkOp ν χ z.2 ∂(Pr.map fun ω ↦ (W s ω, W t ω)) := by
        have hint : Integrable (fun z : (G × G) × G ↦ ψ z.1.1 * χ (z.2 * z.1.2))
            ((Pr.map fun ω ↦ (W s ω, W t ω)).prod ν) :=
          integrable_continuousMap _ ⟨_, hcont⟩
        rw [hmap, integral_prod _ hint]
        simp only [integral_const_mul, walkOp_apply]
    _ = ∫ ω, ψ (W s ω) * walkOp ν χ (W t ω) ∂Pr :=
        integral_map hW₁₂ hcont'.aestronglyMeasurable

omit [T2Space G] in
/-- `E[ψ(W s) χ(W (s + n))] = E[ψ(W s) (P ^ n χ)(W s)]`. -/
private theorem integral_mul_walk_add (hE : ∀ t, HasLaw (E t) ν Pr) (hind : iIndepFun E Pr)
    {g₀ : G} (h0 : ∀ ω, W 0 ω = g₀) (hW : ∀ t ω, W (t + 1) ω = E t ω * W t ω) (ψ χ : C(G, ℝ))
    (s n : ℕ) :
    ∫ ω, ψ (W s ω) * χ (W (s + n) ω) ∂Pr = ∫ ω, ψ (W s ω) * (walkOp ν ^ n) χ (W s ω) ∂Pr := by
  induction n generalizing χ with
  | zero => rfl
  | succ n ih =>
    rw [← add_assoc, integral_mul_walk_succ hE hind h0 hW ψ χ (Nat.le_add_right s n), ih,
      pow_succ, mul_apply_eq_comp]

end Path

omit [T2Space G] in
/-- The mean square of a sum over the first `N` steps of the walk is bounded by means of the
averages of the iterates of the transition operator. -/
private theorem integral_sum_walk_sq_le {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsProbabilityMeasure Pr] {E W : ℕ → Ω → G} (hE : ∀ t, HasLaw (E t) ν Pr)
    (hind : iIndepFun E Pr) {g₀ : G} (h0 : ∀ ω, W 0 ω = g₀)
    (hW : ∀ t ω, W (t + 1) ω = E t ω * W t ω) (φ : C(G, ℝ)) (N : ℕ) :
    ∫ ω, (∑ t ∈ Finset.Icc 1 N, φ (W t ω)) ^ 2 ∂Pr ≤
      N * ‖φ‖ ^ 2 + 2 * (‖φ‖ * ∑ n ∈ Finset.range N, n * ‖walkAverage ν φ n‖) := by
  have hint : ∀ (ψ χ : C(G, ℝ)) (s t : ℕ), Integrable (fun ω ↦ ψ (W s ω) * χ (W t ω)) Pr := by
    intro ψ χ s t
    have h1 : AEMeasurable (fun ω ↦ (W s ω, W t ω)) Pr :=
      (aemeasurable_walk hE h0 hW s).prodMk (aemeasurable_walk hE h0 hW t)
    have hcont : Continuous fun z : G × G ↦ ψ z.1 * χ z.2 := by fun_prop
    exact (integrable_continuousMap (Pr.map fun ω ↦ (W s ω, W t ω)) ⟨_, hcont⟩).comp_aemeasurable h1
  have hsq : ∀ ω, (∑ t ∈ Finset.Icc 1 N, φ (W t ω)) ^ 2 =
      ∑ i ∈ Finset.range N, φ (W (i + 1) ω) * φ (W (i + 1) ω) +
        2 * ∑ i ∈ Finset.range N, ∑ k ∈ Finset.range (N - 1 - i),
          φ (W (i + 1) ω) * φ (W (i + 1 + (k + 1)) ω) := fun ω ↦ by
    have h1 : ∑ t ∈ Finset.Icc 1 N, φ (W t ω) = ∑ i ∈ Finset.range N, φ (W (i + 1) ω) := by
      rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun t ↦ φ (W t ω)) 0 N 1]
      rfl
    rw [h1, sum_range_sq]
    simp only [sq, add_right_comm _ (_ + 1) 1]
  simp only [hsq]
  rw [integral_add (integrable_finsetSum _ fun i _ ↦ hint _ _ _ _)
      ((integrable_finsetSum _ fun i _ ↦
        integrable_finsetSum _ fun k _ ↦ hint _ _ _ _).const_mul _),
    integral_const_mul, integral_finsetSum _ fun i _ ↦ hint _ _ _ _,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦ hint _ _ _ _]
  have hle : ∀ ψ χ : C(G, ℝ), ∀ s, ∫ ω, ψ (W s ω) * χ (W s ω) ∂Pr ≤ ‖ψ‖ * ‖χ‖ := by
    intro ψ χ s
    have h1 := norm_integral_le_of_norm_le_const (μ := Pr) (C := ‖ψ‖ * ‖χ‖)
      (f := fun ω ↦ ψ (W s ω) * χ (W s ω)) (.of_forall fun ω ↦ by
        rw [norm_mul]
        exact mul_le_mul (ψ.norm_coe_le_norm _) (χ.norm_coe_le_norm _) (norm_nonneg _)
          (norm_nonneg _))
    rw [probReal_univ, mul_one] at h1
    exact (le_abs_self _).trans h1
  gcongr ?_ + 2 * ?_
  · refine (Finset.sum_le_card_nsmul _ _ (‖φ‖ ^ 2) fun i _ ↦ ?_).trans (by simp)
    rw [sq]
    exact hle φ φ _
  · rw [Finset.mul_sum,
      ← Finset.sum_range_reflect fun n : ℕ ↦ ‖φ‖ * (n * ‖walkAverage ν φ n‖)]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    set m := N - 1 - i
    have h1 : ∫ ω, ∑ k ∈ Finset.range m, φ (W (i + 1) ω) * φ (W (i + 1 + (k + 1)) ω) ∂Pr =
        ∫ ω, φ (W (i + 1) ω) * ((m : ℝ) • walkAverage ν φ m) (W (i + 1) ω) ∂Pr := by
      rw [integral_finsetSum _ fun k _ ↦ hint _ _ _ _]
      simp only [integral_mul_walk_add hE hind h0 hW]
      rw [← integral_finsetSum _ fun k _ ↦ hint _ _ _ _]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      rcases eq_or_ne m 0 with hm | hm
      · simp [hm]
      · simp only [ContinuousMap.smul_apply, walkAverage_apply, smul_eq_mul]
        rw [mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 hm), Finset.mul_sum]
    rw [h1]
    refine (hle _ _ _).trans_eq ?_
    rw [norm_smul, Real.norm_natCast]

omit [T2Space G] in
/-- **Mean ergodic theorem for a walk on a compact group.** If every element of the group is a
product of elements of the support of the step distribution `ν`, the time averages of a continuous
function `f` along the walk `W (t + 1) = E t * W t`, with independent steps `E t` of distribution
`ν` and any starting point, tend to the integral of `f` in mean square. -/
theorem tendsto_meanSquare_leftWalk
    (hgen : ∀ g : G, ∃ l : List G, (∀ h ∈ l, h ∈ ν.support) ∧ g = l.prod) {f : G → ℝ}
    (hf : Continuous f) {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    {E W : ℕ → Ω → G} (hE : ∀ t, HasLaw (E t) ν Pr) (hind : iIndepFun E Pr) (g₀ : G)
    (h0 : ∀ ω, W 0 ω = g₀) (hW : ∀ t ω, W (t + 1) ω = E t ω * W t ω) :
    Tendsto (fun N : ℕ ↦
        ∫ ω, ((∑ t ∈ Finset.Icc 1 N, f (W t ω)) / N - ∫ g, f g ∂μ) ^ 2 ∂Pr) atTop (𝓝 0) := by
  set c := ∫ g, f g ∂μ with hc
  let φ : C(G, ℝ) := ⟨fun g ↦ f g - c, hf.sub continuous_const⟩
  have hφ : ∫ g, φ g ∂μ = 0 := by
    have h1 : ∫ g, (f g - c) ∂μ = 0 := by
      have h2 : Integrable f μ := integrable_continuousMap μ ⟨f, hf⟩
      rw [integral_sub h2 (integrable_const _)]
      simp [hc]
    exact h1
  have hav : Tendsto (fun N ↦ ‖walkAverage ν φ N‖) atTop (𝓝 0) := by
    have h1 := (tendsto_walkAverage (μ := μ) hgen φ).norm
    rw [hφ] at h1
    simpa [show ContinuousMap.const G (0 : ℝ) = 0 from rfl] using h1
  have hlim : Tendsto (fun N : ℕ ↦ ‖φ‖ ^ 2 / N +
      2 * ‖φ‖ * ((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖walkAverage ν φ n‖)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (‖φ‖ ^ 2)).add
      (hav.cesaro.const_mul (2 * ‖φ‖))
  refine squeeze_zero' (.of_forall fun N ↦ integral_nonneg fun ω ↦ sq_nonneg _)
    ((eventually_gt_atTop 0).mono fun N hN ↦ ?_) hlim
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have h1 : ∀ ω, ((∑ t ∈ Finset.Icc 1 N, f (W t ω)) / N - c) ^ 2 =
      ((N : ℝ) ^ 2)⁻¹ * (∑ t ∈ Finset.Icc 1 N, φ (W t ω)) ^ 2 := fun ω ↦ by
    have h2 : ∑ t ∈ Finset.Icc 1 N, φ (W t ω) = ∑ t ∈ Finset.Icc 1 N, f (W t ω) - N * c := by
      simp [φ, Finset.sum_sub_distrib]
    rw [h2]
    field_simp
  simp only [h1]
  rw [integral_const_mul]
  calc ((N : ℝ) ^ 2)⁻¹ * ∫ ω, (∑ t ∈ Finset.Icc 1 N, φ (W t ω)) ^ 2 ∂Pr
      ≤ ((N : ℝ) ^ 2)⁻¹ * (N * ‖φ‖ ^ 2 +
          2 * (‖φ‖ * (N * ∑ n ∈ Finset.range N, ‖walkAverage ν φ n‖))) := by
        refine mul_le_mul_of_nonneg_left ((integral_sum_walk_sq_le hE hind h0 hW φ N).trans ?_)
          (by positivity)
        rw [Finset.mul_sum (Finset.range N) _ (N : ℝ)]
        gcongr with n hn
        exact (Finset.mem_range.1 hn).le
    _ = _ := by field_simp

end Compact

end ProbabilityTheory
