module

public import Hastings1970.OrthogonalMatrices.Averages
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure

/-! # Section 3: independent orthogonal vectors

The Gram-Schmidt orthonormalization of vectors of independent standard normal variates, and the
numbers of arithmetic operations of the two methods. -/

@[expose] public section

namespace Hastings1970

open Matrix MeasureTheory ProbabilityTheory InnerProductSpace

section Law

variable {m k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]

/-- The isometry of the Euclidean space given by an orthogonal matrix. -/
private theorem exists_isometry_mulVec {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H ∈ unitaryGroup (Fin m) ℝ) :
    ∃ L : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m),
      ∀ x, L (WithLp.toLp 2 x) = WithLp.toLp 2 (H *ᵥ x) := by
  have hH' : Hᵀ * H = 1 := by
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      mem_unitaryGroup_iff'.1 hH
  refine ⟨((toEuclideanLin H).isometryOfInner fun x y ↦ ?_).toLinearIsometryEquiv rfl,
    fun x ↦ rfl⟩
  simp only [toEuclideanLin, toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [dotProduct_mulVec, vecMul_mulVec, hH', vecMul_one]

/-- Gram-Schmidt orthogonalization commutes with a linear isometry. -/
private theorem gramSchmidt_isometry {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : E ≃ₗᵢ[ℝ] E) (f : Fin k → E) (i : Fin k) :
    InnerProductSpace.gramSchmidt ℝ (fun i ↦ L (f i)) i =
      L (InnerProductSpace.gramSchmidt ℝ f i) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [gramSchmidt_def, gramSchmidt_def ℝ f, map_sub, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [ih j (Finset.mem_Iio.1 hj), Submodule.starProjection_singleton,
      Submodule.starProjection_singleton, L.inner_map_map, L.norm_map, map_smul]

/-- **The transformed vectors** (`3:gramschmidt-equivariant`): an orthogonal transformation of the
`x_i` transforms the `y_i` in the same way. The paper does not state this step of what "is easy to
see" on p. 108, that the joint distribution of the `y_i` is unchanged by an orthogonal
transformation. -/
theorem orthonormalized_mulVec {H : Matrix (Fin m) (Fin m) ℝ} (hH : H ∈ unitaryGroup (Fin m) ℝ)
    (x : Fin k → Fin m → ℝ) :
    orthonormalized (fun i ↦ H *ᵥ x i) = H * orthonormalized x := by
  obtain ⟨L, hL⟩ := exists_isometry_mulVec hH
  ext a i
  have h : InnerProductSpace.gramSchmidt ℝ (fun i ↦ WithLp.toLp 2 (H *ᵥ x i)) i =
      L (InnerProductSpace.gramSchmidt ℝ (fun i ↦ WithLp.toLp 2 (x i)) i) := by
    simp only [← hL]
    exact gramSchmidt_isometry L _ i
  have h' : L (gramSchmidtNormed ℝ (fun i ↦ WithLp.toLp 2 (x i)) i) = WithLp.toLp 2
      (H *ᵥ WithLp.ofLp (gramSchmidtNormed ℝ (fun i ↦ WithLp.toLp 2 (x i)) i)) := by
    rw [← hL]
  simp only [orthonormalized, of_apply, Matrix.mul_apply]
  rw [gramSchmidtNormed, h, L.norm_map, ← map_smul]
  change L (gramSchmidtNormed ℝ (fun i ↦ WithLp.toLp 2 (x i)) i) a = _
  rw [h']
  rfl

/-- The law of `k` independent vectors of `m` independent standard normal variates. -/
private noncomputable def normalVectors (m k : ℕ) : Measure (Fin k → Fin m → ℝ) :=
  Measure.pi fun _ ↦ Measure.pi fun _ ↦ gaussianReal 0 1

private instance : IsProbabilityMeasure (normalVectors m k) := by
  unfold normalVectors
  infer_instance

/-- The vectors `x_i` of independent standard normal variates `x_ij` have the law
`normalVectors`. -/
private theorem hasLaw_normalVectors {x : Fin k → Fin m → Ω → ℝ}
    (hx : ∀ i j, HasLaw (x i j) (gaussianReal 0 1) Pr)
    (hind : iIndepFun (fun (p : Fin k × Fin m) ↦ x p.1 p.2) Pr) :
    HasLaw (fun ω i j ↦ x i j ω) (normalVectors m k) Pr := by
  have hm : AEMeasurable (fun ω (p : Fin k × Fin m) ↦ x p.1 p.2 ω) Pr :=
    .of_eval fun p ↦ (hx p.1 p.2).aemeasurable
  refine ⟨.of_eval fun i ↦ .of_eval fun j ↦ (hx i j).aemeasurable, ?_⟩
  have h := (iIndepFun_iff_map_fun_eq_pi_map (f := fun (p : Fin k × Fin m) ↦ x p.1 p.2)
    fun p ↦ (hx p.1 p.2).aemeasurable).1 hind
  simp only [(hx _ _).map_eq] at h
  have h' := Measure.infinitePi_map_curry fun (_ : Fin k) (_ : Fin m) ↦ gaussianReal 0 1
  simp only [Measure.infinitePi_eq_pi] at h'
  rw [normalVectors, ← h', ← h, AEMeasurable.map_map_of_aemeasurable
    (MeasurableEquiv.measurable _).aemeasurable hm]
  rfl

/-- An orthogonal transformation of the vectors leaves the law `normalVectors` unchanged. -/
private theorem normalVectors_map_mulVec {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H ∈ unitaryGroup (Fin m) ℝ) :
    (normalVectors m k).map (fun x i ↦ H *ᵥ x i) = normalVectors m k := by
  have hHm : Measurable fun x : Fin m → ℝ ↦ H *ᵥ x :=
    (continuous_const.matrix_mulVec continuous_id).measurable
  have h : (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).map (fun x ↦ H *ᵥ x) =
      Measure.pi fun _ : Fin m ↦ gaussianReal 0 1 := by
    obtain ⟨L, hL⟩ := exists_isometry_mulVec hH
    apply (MeasurableEquiv.toLp 2 (Fin m → ℝ)).map_measurableEquiv_injective
    change Measure.map (WithLp.toLp 2) (Measure.map _ _) = Measure.map (WithLp.toLp 2) _
    rw [Measure.map_map (by fun_prop) hHm, map_pi_eq_stdGaussian, ← stdGaussian_map L,
      ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    ext1 x
    exact (hL x).symm
  have : SigmaFinite ((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).map fun x ↦ H *ᵥ x) := by
    rw [h]
    infer_instance
  rw [normalVectors, Measure.pi_map_pi (f := fun _ x ↦ H *ᵥ x) fun _ ↦ hHm.aemeasurable]
  simp only [h]

/-- The law of `m` independent standard normal variates is absolutely continuous. -/
private theorem pi_gaussianReal_absolutelyContinuous (m : ℕ) :
    (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) ≪ (volume : Measure (Fin m → ℝ)) := by
  induction m with
  | zero => rw [volume_pi, Measure.pi_of_empty, Measure.pi_of_empty]
  | succ m ih =>
    have h1 := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ gaussianReal 0 1) 0
    have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    rw [← (h1.symm _).map_eq, ← (h2.symm _).map_eq]
    exact ((gaussianReal_absolutelyContinuous 0 one_ne_zero).prod ih).map
      (MeasurableEquiv.measurable _)

/-- `k ≤ m` vectors of independent standard normal variates are linearly independent with
probability one. -/
private theorem ae_linearIndependent (hk : k ≤ m) :
    ∀ᵐ x ∂normalVectors m k, LinearIndependent ℝ x := by
  induction k with
  | zero => exact ae_of_all _ fun x ↦ linearIndependent_empty_type
  | succ k ih =>
    have hopen (n : ℕ) : MeasurableSet {x : Fin n → Fin m → ℝ | LinearIndependent ℝ x} :=
      isOpen_setOfPred_linearIndependent.measurableSet
    have h1 := measurePreserving_piFinSuccAbove
      (fun _ : Fin (k + 1) ↦ Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) (Fin.last k)
    have hset : MeasurableSet {z : (Fin m → ℝ) × (Fin k → Fin m → ℝ) |
        LinearIndependent ℝ (Fin.snoc z.2 z.1 : Fin (k + 1) → Fin m → ℝ)} := by
      refine hopen (k + 1) |>.preimage (f := fun z : (Fin m → ℝ) × (Fin k → Fin m → ℝ) ↦
        (Fin.snoc z.2 z.1 : Fin (k + 1) → Fin m → ℝ)) ?_
      refine .of_eval fun i ↦ ?_
      induction i using Fin.lastCases with
      | last => simpa using measurable_fst
      | cast i =>
        simp only [Fin.snoc_castSucc]
        exact (measurable_pi_apply i).comp measurable_snd
    have h2 : ∀ᵐ z ∂((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod (normalVectors m k)),
        LinearIndependent ℝ (Fin.snoc z.2 z.1 : Fin (k + 1) → Fin m → ℝ) := by
      rw [Measure.ae_prod_iff_ae_ae hset, Measure.ae_ae_comm hset]
      filter_upwards [ih (Nat.le_of_succ_le hk)] with v hv
      have hne : Submodule.span ℝ (Set.range v) ≠ ⊤ := by
        intro htop
        have h3 := finrank_range_le_card (R := ℝ) v
        rw [Set.finrank, htop, finrank_top, Module.finrank_fin_fun, Fintype.card_fin] at h3
        omega
      have h0 := pi_gaussianReal_absolutelyContinuous m (Measure.addHaar_submodule volume _ hne)
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with a ha
      exact hv.finSnoc ha
    refine (h1.quasiMeasurePreserving.ae h2).mono fun x hx ↦ ?_
    have h3 : (Fin.snoc (Fin.init x) (x (Fin.last k)) : Fin (k + 1) → Fin m → ℝ) = x :=
      Fin.snoc_init_self x
    rw [← h3]
    convert hx using 3
    · simp
    · rfl

/-- The orthonormalized vectors are measurable functions of the given vectors. -/
private theorem measurable_orthonormalized :
    Measurable (orthonormalized : (Fin k → Fin m → ℝ) → Matrix (Fin m) (Fin k) ℝ) := by
  have h (i : Fin k) : Measurable fun x : Fin k → Fin m → ℝ ↦
      InnerProductSpace.gramSchmidt ℝ (fun i ↦ WithLp.toLp 2 (x i)) i := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      simp only [gramSchmidt_def _ _ i, Submodule.starProjection_singleton]
      have hi : Measurable fun x : Fin k → Fin m → ℝ ↦ WithLp.toLp 2 (x i) := by fun_prop
      refine hi.sub (Finset.measurable_sum _ fun j hj ↦ ?_)
      have hj' := ih j (Finset.mem_Iio.1 hj)
      exact ((hj'.inner hi).div (hj'.norm.pow_const 2)).smul hj'
  refine .of_eval fun a ↦ .of_eval fun i ↦ ?_
  have h' : Measurable fun x : Fin k → Fin m → ℝ ↦
      gramSchmidtNormed ℝ (fun i ↦ WithLp.toLp 2 (x i)) i := (h i).norm.inv.smul (h i)
  exact (measurable_pi_apply a).comp ((WithLp.measurable_ofLp 2 _).comp h')

/-- The orthonormalization of linearly independent vectors is orthonormal. -/
private theorem orthonormalized_transpose_mul {x : Fin k → Fin m → ℝ}
    (hx : LinearIndependent ℝ x) : (orthonormalized x)ᵀ * orthonormalized x = 1 := by
  have h : LinearIndependent ℝ fun i ↦ WithLp.toLp 2 (x i) :=
    hx.map' (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap (LinearEquiv.ker _)
  have h' := orthonormal_iff_ite.1 (gramSchmidtNormed_orthonormal h)
  ext i j
  rw [Matrix.one_apply, ← h' i j, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

/-- **Independent orthogonal vectors** (`3:gramschmidt`), p. 108: let `x_ij` (`i = 1, …, k`;
`j = 1, …, m`) be independent standard normal variates. The vectors `y_i` given by a Gram-Schmidt
orthonormalization of the `x_i` are orthonormal with probability one, their joint distribution is
unchanged by an arbitrary orthogonal transformation, and it is the invariant distribution of `k`
orthogonal vectors in `m` dimensions. -/
theorem gramSchmidt_method (hk : k ≤ m) {μ : Measure (unitaryGroup (Fin m) ℝ)}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {x : Fin k → Fin m → Ω → ℝ}
    (hx : ∀ i j, HasLaw (x i j) (gaussianReal 0 1) Pr)
    (hind : iIndepFun (fun (p : Fin k × Fin m) ↦ x p.1 p.2) Pr) :
    let Y : Ω → Matrix (Fin m) (Fin k) ℝ := fun ω ↦ orthonormalized fun i j ↦ x i j ω
    (∀ᵐ ω ∂Pr, (Y ω)ᵀ * Y ω = 1) ∧
      (∀ H ∈ unitaryGroup (Fin m) ℝ, (Pr.map Y).map (H * ·) = Pr.map Y) ∧
      HasLaw Y (frameLaw hk μ) Pr := by
  intro Y
  have hX := hasLaw_normalVectors hx hind
  have hYm : AEMeasurable Y Pr := measurable_orthonormalized.comp_aemeasurable hX.aemeasurable
  have hY : Pr.map Y = (normalVectors m k).map orthonormalized := by
    rw [← hX.map_eq, AEMeasurable.map_map_of_aemeasurable
      measurable_orthonormalized.aemeasurable hX.aemeasurable]
    rfl
  have h1 : ∀ᵐ ω ∂Pr, (Y ω)ᵀ * Y ω = 1 := by
    have h := ae_linearIndependent hk
    rw [← hX.map_eq] at h
    filter_upwards [ae_of_ae_map hX.aemeasurable h] with ω hω
    exact orthonormalized_transpose_mul hω
  have h2 : ∀ H ∈ unitaryGroup (Fin m) ℝ, (Pr.map Y).map (H * ·) = Pr.map Y := by
    intro H hH
    have hHm : Measurable fun V : Matrix (Fin m) (Fin k) ℝ ↦ H * V :=
      (continuous_const.matrix_mul continuous_id).measurable
    have hHx : Measurable fun (x : Fin k → Fin m → ℝ) i ↦ H *ᵥ x i :=
      .of_eval fun i ↦ (continuous_const.matrix_mulVec (continuous_apply i)).measurable
    rw [hY, Measure.map_map hHm measurable_orthonormalized]
    conv_rhs => rw [← normalVectors_map_mulVec hH, Measure.map_map measurable_orthonormalized hHx]
    congr 1
    ext1 x
    exact (orthonormalized_mulVec hH x).symm
  refine ⟨h1, h2, hYm, ?_⟩
  have : IsProbabilityMeasure (Pr.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hYm).2 inferInstance
  have hset : MeasurableSet {V : Matrix (Fin m) (Fin k) ℝ | Vᵀ * V = 1} :=
    (isClosed_eq (continuous_id.matrix_transpose.matrix_mul continuous_id)
      continuous_const).measurableSet
  exact (frameLaw_unique hk).2.2 _ this ((ae_map_iff hYm hset).2 h1) h2

end Law

section Operations

/-- The result of a computation, with the numbers of arithmetic operations (additions, subtractions,
multiplications and divisions) and of square roots that it uses. -/
structure Counted (α : Type*) where
  /-- The result. -/
  value : α
  /-- The number of arithmetic operations. -/
  arithmetic : ℕ
  /-- The number of square roots. -/
  roots : ℕ

namespace Counted

instance : Monad Counted where
  pure a := ⟨a, 0, 0⟩
  bind x f :=
    ⟨(f x.value).value, x.arithmetic + (f x.value).arithmetic, x.roots + (f x.value).roots⟩

/-- An addition. -/
noncomputable def add (a b : ℝ) : Counted ℝ := ⟨a + b, 1, 0⟩

/-- A subtraction. -/
noncomputable def sub (a b : ℝ) : Counted ℝ := ⟨a - b, 1, 0⟩

/-- A multiplication. -/
noncomputable def mul (a b : ℝ) : Counted ℝ := ⟨a * b, 1, 0⟩

/-- A division. -/
noncomputable def div (a b : ℝ) : Counted ℝ := ⟨a / b, 1, 0⟩

/-- A square root. -/
noncomputable def sqrt (a : ℝ) : Counted ℝ := ⟨√a, 0, 1⟩

/-- The computation of every element of a vector. -/
def vector {n : ℕ} {α : Type*} (f : Fin n → Counted α) : Counted (Fin n → α) :=
  ⟨fun i ↦ (f i).value, ∑ i, (f i).arithmetic, ∑ i, (f i).roots⟩

/-- The sum of `n + 1` numbers, by `n` additions. -/
noncomputable def sum : {n : ℕ} → (Fin (n + 1) → ℝ) → Counted ℝ
  | 0, x => pure (x 0)
  | _ + 1, x => do add (← sum (Fin.init x)) (x (Fin.last _))

/-- The scalar product of two vectors. -/
noncomputable def dot {n : ℕ} (x y : Fin (n + 1) → ℝ) : Counted ℝ := do
  sum (← vector fun a ↦ mul (x a) (y a))

/-- The rows `i` and `j` of `E_ij(θ) H`, computed from the rows `u` and `v` of the `m × k` matrix
`H` and from `c = cos θ` and `s = sin θ`. The other rows are unchanged. -/
noncomputable def rotateRows {k : ℕ} (c s : ℝ) (u v : Fin k → ℝ) :
    Counted ((Fin k → ℝ) × (Fin k → ℝ)) := do
  let u' ← vector fun b ↦ do add (← mul c (u b)) (← mul s (v b))
  let v' ← vector fun b ↦ do sub (← mul c (v b)) (← mul s (u b))
  pure (u', v')

/-- `x - (y₁ · x) y₁ - ⋯ - (y_k · x) y_k`. -/
noncomputable def subtractProjections {n : ℕ} (x : Fin (n + 1) → ℝ) :
    {k : ℕ} → (Fin k → Fin (n + 1) → ℝ) → Counted (Fin (n + 1) → ℝ)
  | 0, _ => pure x
  | _ + 1, y => do
    let v ← subtractProjections x (Fin.init y)
    let r ← dot (y (Fin.last _)) x
    vector fun a ↦ do sub (v a) (← mul r (y (Fin.last _) a))

/-- `x / |x|`. -/
noncomputable def normalize {n : ℕ} (x : Fin (n + 1) → ℝ) : Counted (Fin (n + 1) → ℝ) := do
  let r ← sqrt (← dot x x)
  vector fun a ↦ div (x a) r

/-- The Gram-Schmidt orthonormalization of `k` vectors. -/
noncomputable def gramSchmidt {n : ℕ} :
    {k : ℕ} → (Fin k → Fin (n + 1) → ℝ) → Counted (Fin k → Fin (n + 1) → ℝ)
  | 0, x => pure x
  | _ + 1, x => do
    let y ← gramSchmidt (Fin.init x)
    let z ← normalize (← subtractProjections (x (Fin.last _)) y)
    pure (Fin.snoc y z)

end Counted

universe u

@[simp] private theorem Counted.value_pure {α : Type u} (a : α) :
    (pure a : Counted α).value = a := rfl

@[simp] private theorem Counted.arithmetic_pure {α : Type u} (a : α) :
    (pure a : Counted α).arithmetic = 0 := rfl

@[simp] private theorem Counted.roots_pure {α : Type u} (a : α) :
    (pure a : Counted α).roots = 0 := rfl

@[simp] private theorem Counted.value_bind {α β : Type u} (x : Counted α) (f : α → Counted β) :
    (x >>= f).value = (f x.value).value := rfl

@[simp] private theorem Counted.arithmetic_bind {α β : Type u} (x : Counted α)
    (f : α → Counted β) :
    (x >>= f).arithmetic = x.arithmetic + (f x.value).arithmetic := rfl

@[simp] private theorem Counted.roots_bind {α β : Type u} (x : Counted α) (f : α → Counted β) :
    (x >>= f).roots = x.roots + (f x.value).roots := rfl

/-- **The operations of the Markov chain method** (`3:operations-rotation`), p. 108: the
multiplication of an `m × k` matrix by `E_ij(θ)` requires `6k` arithmetic operations, once the
cosine and the sine of `θ` are known. -/
theorem rotateRows_count {m k : ℕ} {i j : Fin m} (hij : i ≠ j) (θ : ℝ)
    (H : Matrix (Fin m) (Fin k) ℝ) :
    let r := Counted.rotateRows (Real.cos θ) (Real.sin θ) (H i) (H j)
    rotation i j θ * H = (H.updateRow i r.value.1).updateRow j r.value.2 ∧
      r.arithmetic = 6 * k ∧ r.roots = 0 := by
  intro r
  refine ⟨?_, ?_, ?_⟩
  · have hr1 : r.value.1 = fun b ↦ Real.cos θ * H i b + Real.sin θ * H j b := rfl
    have hr2 : r.value.2 = fun b ↦ Real.cos θ * H j b - Real.sin θ * H i b := rfl
    rw [hr1, hr2]
    ext a b
    rw [Matrix.mul_apply]
    by_cases haj : a = j
    · subst haj
      rw [updateRow_self, Fintype.sum_eq_add i a hij]
      · simp [rotation, hij.symm]
        ring
      · rintro c ⟨hci, hca⟩
        simp [rotation, hij.symm, hci, hca, hca.symm]
    rw [updateRow_ne haj]
    by_cases hai : a = i
    · subst hai
      rw [updateRow_self, Fintype.sum_eq_add a j hij]
      · simp [rotation, hij.symm]
      · rintro c ⟨hca, hcj⟩
        simp [rotation, hij, hca, hcj, hca.symm]
    · rw [updateRow_ne hai, Fintype.sum_eq_single a]
      · simp [rotation, hai, haj]
      · intro c hc
        simp [rotation, hai, haj, hc.symm]
  · simp [r, Counted.rotateRows, Counted.vector, Counted.mul, Counted.add, Counted.sub]
    ring
  · simp [r, Counted.rotateRows, Counted.vector, Counted.mul, Counted.add, Counted.sub]

/-- The sum of `n + 1` numbers uses `n` additions. -/
private theorem Counted.sum_spec {n : ℕ} (x : Fin (n + 1) → ℝ) :
    (Counted.sum x).value = ∑ a, x a ∧ (Counted.sum x).arithmetic = n ∧
      (Counted.sum x).roots = 0 := by
  induction n with
  | zero => simp [Counted.sum]
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih (Fin.init x)
    simp [Counted.sum, Counted.add, h1, h2, h3, Fin.sum_univ_castSucc, Fin.init]

/-- The scalar product in `n + 1` dimensions uses `2n + 1` operations. -/
private theorem Counted.dot_spec {n : ℕ} (x y : Fin (n + 1) → ℝ) :
    (Counted.dot x y).value = ∑ a, x a * y a ∧ (Counted.dot x y).arithmetic = 2 * n + 1 ∧
      (Counted.dot x y).roots = 0 := by
  obtain ⟨h1, h2, h3⟩ := Counted.sum_spec fun a ↦ x a * y a
  refine ⟨?_, ?_, ?_⟩
  · simpa [Counted.dot, Counted.vector, Counted.mul] using h1
  · simp [Counted.dot, Counted.vector, Counted.mul, h2]
    ring
  · simp [Counted.dot, Counted.vector, Counted.mul, h3]

/-- The subtraction of `k` projections uses `k (4n + 3)` operations. -/
private theorem Counted.subtractProjections_spec {n k : ℕ} (x : Fin (n + 1) → ℝ)
    (y : Fin k → Fin (n + 1) → ℝ) :
    (∀ a, (Counted.subtractProjections x y).value a = x a - ∑ i, (∑ b, y i b * x b) * y i a) ∧
      (Counted.subtractProjections x y).arithmetic = k * (4 * n + 3) ∧
      (Counted.subtractProjections x y).roots = 0 := by
  induction k with
  | zero => simp [Counted.subtractProjections]
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih (Fin.init y)
    obtain ⟨d1, d2, d3⟩ := Counted.dot_spec (y (Fin.last k)) x
    refine ⟨fun a ↦ ?_, ?_, ?_⟩
    · simp [Counted.subtractProjections, Counted.vector, Counted.mul, Counted.sub, h1, d1,
        Fin.sum_univ_castSucc, Fin.init, sub_sub]
    · simp [Counted.subtractProjections, Counted.vector, Counted.mul, Counted.sub, h2, d2]
      ring
    · simp [Counted.subtractProjections, Counted.vector, Counted.mul, Counted.sub, h3, d3]

/-- The normalization of a vector uses `3n + 2` operations and one square root. -/
private theorem Counted.normalize_spec {n : ℕ} (x : Fin (n + 1) → ℝ) :
    (∀ a, (Counted.normalize x).value a = x a / √(∑ b, x b * x b)) ∧
      (Counted.normalize x).arithmetic = 3 * n + 2 ∧ (Counted.normalize x).roots = 1 := by
  obtain ⟨d1, d2, d3⟩ := Counted.dot_spec x x
  refine ⟨fun a ↦ ?_, ?_, ?_⟩
  · simp [Counted.normalize, Counted.vector, Counted.div, Counted.sqrt, d1]
  · simp [Counted.normalize, Counted.vector, Counted.div, Counted.sqrt, d2]
    ring
  · simp [Counted.normalize, Counted.vector, Counted.div, Counted.sqrt, d3]

/-- The Gram-Schmidt vectors of the first `k` of `k + 1` vectors. -/
private theorem gramSchmidt_castSucc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (f : Fin (k + 1) → E) (i : Fin k) :
    InnerProductSpace.gramSchmidt ℝ f i.castSucc =
      InnerProductSpace.gramSchmidt ℝ (fun j : Fin k ↦ f j.castSucc) i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [gramSchmidt_def, gramSchmidt_def, Fin.Iio_castSucc, Finset.sum_map]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Fin.coe_castSuccEmb, ih j (Finset.mem_Iio.1 hj)]

/-- The projection on the line of `v`, in terms of the normalized vector. -/
private theorem starProjection_normalized {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v x : E) :
    (ℝ ∙ v).starProjection x = inner ℝ (‖v‖⁻¹ • v) x • (‖v‖⁻¹ • v) := by
  rw [Submodule.starProjection_singleton, real_inner_smul_left, smul_smul]
  congr 1
  simp only [RCLike.ofReal_real_eq_id, id_eq, div_eq_mul_inv]
  ring

/-- The last Gram-Schmidt vector, in terms of the orthonormalized preceding vectors. -/
private theorem gramSchmidt_last {n k : ℕ} (x : Fin (k + 1) → Fin n → ℝ) (a : Fin n) :
    InnerProductSpace.gramSchmidt ℝ (fun i ↦ WithLp.toLp 2 (x i)) (Fin.last k) a =
      x (Fin.last k) a - ∑ i, (∑ b, orthonormalized (Fin.init x) b i * x (Fin.last k) b) *
        orthonormalized (Fin.init x) a i := by
  rw [gramSchmidt_def, Fin.Iio_last_eq_map, Finset.sum_map]
  simp only [Fin.coe_castSuccEmb, gramSchmidt_castSucc, starProjection_normalized]
  simp [orthonormalized, gramSchmidtNormed, Fin.init, PiLp.inner_apply, mul_comm]

/-- The orthonormalization of the first `k` of `k + 1` vectors. -/
private theorem orthonormalized_castSucc {n k : ℕ} (x : Fin (k + 1) → Fin n → ℝ) (a : Fin n)
    (i : Fin k) : orthonormalized x a i.castSucc = orthonormalized (Fin.init x) a i := by
  simp only [orthonormalized, of_apply, gramSchmidtNormed, gramSchmidt_castSucc]
  rfl

/-- The computed vectors are the orthonormalized vectors, also when the `x_i` are linearly dependent
(then a vector to normalize is `0`, and `0 / 0 = 0`), with the numbers of operations of the `k`
steps. -/
private theorem Counted.gramSchmidt_spec {n k : ℕ} (x : Fin k → Fin (n + 1) → ℝ) :
    (∀ i a, (Counted.gramSchmidt x).value i a = orthonormalized x a i) ∧
      (Counted.gramSchmidt x).roots = k ∧
      2 * (Counted.gramSchmidt x).arithmetic + k * (k + 1) =
        2 * (2 * (n + 1) * k ^ 2 + (n + 1) * k) := by
  induction k with
  | zero => simp [Counted.gramSchmidt]
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih (Fin.init x)
    set y := (Counted.gramSchmidt (Fin.init x)).value with hy
    obtain ⟨p1, p2, p3⟩ := Counted.subtractProjections_spec (x (Fin.last k)) y
    set v := (Counted.subtractProjections (x (Fin.last k)) y).value with hv
    obtain ⟨z1, z2, z3⟩ := Counted.normalize_spec v
    have hv' : ∀ a, v a =
        InnerProductSpace.gramSchmidt ℝ (fun i ↦ WithLp.toLp 2 (x i)) (Fin.last k) a := by
      intro a
      rw [gramSchmidt_last, p1]
      simp only [h1]
    refine ⟨fun i a ↦ ?_, ?_, ?_⟩
    · simp only [Counted.gramSchmidt, value_bind, value_pure, ← hy, ← hv]
      induction i using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last, z1]
        simp only [orthonormalized, of_apply, gramSchmidtNormed, PiLp.smul_apply, smul_eq_mul,
          EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs, hv', RCLike.ofReal_real_eq_id, id_eq,
          ← pow_two, div_eq_inv_mul]
      | cast i => rw [Fin.snoc_castSucc, h1, orthonormalized_castSucc]
    · simp only [Counted.gramSchmidt, roots_bind, roots_pure, ← hy, ← hv, h2, p3, z3]
    · simp only [Counted.gramSchmidt, arithmetic_bind, arithmetic_pure, ← hy, ← hv, p2, z2]
      linarith

/-- **The operations of the Gram-Schmidt method** (`3:operations`), p. 108: the orthonormalization
of `k` vectors in `m = n + 1` dimensions, which are given by `mk` standard normal deviates, requires
`k` square roots and approximately `2mk²` arithmetic operations: the number is `2mk² + mk -
k(k+1)/2`, which for `k ≤ m` is between `2mk²` and `2mk² + mk`. -/
theorem gramSchmidt_count {n k : ℕ} (x : Fin k → Fin (n + 1) → ℝ) :
    let r := Counted.gramSchmidt x
    (∀ i a, r.value i a = orthonormalized x a i) ∧ r.roots = k ∧
      r.arithmetic + k * (k + 1) / 2 = 2 * (n + 1) * k ^ 2 + (n + 1) * k ∧
      (k ≤ n + 1 → 2 * (n + 1) * k ^ 2 ≤ r.arithmetic ∧
        r.arithmetic ≤ 2 * (n + 1) * k ^ 2 + (n + 1) * k) := by
  intro r
  obtain ⟨h1, h2, h3⟩ := Counted.gramSchmidt_spec x
  have hdiv : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
  have h4 : r.arithmetic + k * (k + 1) / 2 = 2 * (n + 1) * k ^ 2 + (n + 1) * k := by
    change 2 * r.arithmetic + _ = _ at h3
    omega
  refine ⟨h1, h2, h4, fun hk ↦ ?_⟩
  have h5 : k * (k + 1) / 2 ≤ (n + 1) * k := by
    have : k * (k + 1) ≤ 2 * ((n + 1) * k) := by nlinarith [Nat.zero_le k, Nat.zero_le n]
    omega
  omega

/-- **The comparison of the two methods** (`3:comparison`), p. 108: let `f` be evaluated only at the
times `T, 2T, …`. The arithmetic operations of the Markov chain method between two evaluations, `T`
times the `C = 6k` operations of a step, are as many as `2mk²` when `T = mk/3`. They are as many as
the operations `A` of a Gram-Schmidt orthonormalization, for `k ≤ m`, at a `T` between `mk/3` and
`mk/3 + m/6`. The count leaves out the `mk` normal deviates and the `k` square roots of the one
method, and the cosines and sines of the other. -/
theorem comparable_times {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n + 1) (x : Fin k → Fin (n + 1) → ℝ)
    {i j : Fin (n + 1)} (hij : i ≠ j) (θ : ℝ) (H : Matrix (Fin (n + 1)) (Fin k) ℝ) :
    let m : ℝ := n + 1
    let C : ℝ := (Counted.rotateRows (Real.cos θ) (Real.sin θ) (H i) (H j)).arithmetic
    let A : ℝ := (Counted.gramSchmidt x).arithmetic
    (∀ T : ℝ, T * C = 2 * m * k ^ 2 ↔ T = m * k / 3) ∧
      ∀ T : ℝ, T * C = A → m * k / 3 ≤ T ∧ T ≤ m * k / 3 + m / 6 := by
  intro m C A
  have hC : C = 6 * k := by
    have h := (rotateRows_count hij θ H).2.1
    simp only [C, h]
    push_cast
    ring
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨h1, h2⟩ := (gramSchmidt_count x).2.2.2 hkn
  have h1' : 2 * m * k ^ 2 ≤ A := by simpa [m] using Nat.cast_le (α := ℝ).2 h1
  have h2' : A ≤ 2 * m * k ^ 2 + m * k := by simpa [m] using Nat.cast_le (α := ℝ).2 h2
  refine ⟨fun T ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun T h ↦ ⟨?_, ?_⟩⟩
  · rw [hC] at h
    refine mul_right_cancel₀ (b := (6 * k : ℝ)) (by positivity) (h.trans ?_)
    ring
  · rw [hC, h]
    ring
  · rw [hC] at h
    refine le_of_mul_le_mul_right (a := (6 * k : ℝ)) ?_ (by positivity)
    linarith
  · rw [hC] at h
    refine le_of_mul_le_mul_right (a := (6 * k : ℝ)) ?_ (by positivity)
    linarith

end Operations

end Hastings1970
