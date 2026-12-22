module

public import Hastings1970.OrthogonalMatrices.Averages
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Section 3: independent orthogonal vectors

The Gram-Schmidt orthonormalization of vectors of independent standard normal variates, and the numbers
of arithmetic operations of the two methods. -/

@[expose] public section

namespace Hastings1970

open Matrix MeasureTheory ProbabilityTheory InnerProductSpace

section Law

variable {m k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]

/-- **The transformed vectors** (`3:gramschmidt-equivariant`), p. 108: an orthogonal transformation of
the `x_i` transforms the `y_i` in the same way. -/
theorem orthonormalized_mulVec {H : Matrix (Fin m) (Fin m) ℝ} (hH : H ∈ unitaryGroup (Fin m) ℝ)
    (x : Fin k → Fin m → ℝ) :
    orthonormalized (fun i ↦ H *ᵥ x i) = H * orthonormalized x := by
  sorry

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
  sorry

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
  bind x f := ⟨(f x.value).value, x.arithmetic + (f x.value).arithmetic, x.roots + (f x.value).roots⟩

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

/-- The rows `i` and `j` of `E_ij(θ) H`, computed from the rows `u` and `v` of the `m × k` matrix `H`
and from `c = cos θ` and `s = sin θ`. The other rows are unchanged. -/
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

/-- **The operations of the Markov chain method** (`3:operations-rotation`), p. 108: the multiplication
of an `m × k` matrix by `E_ij(θ)` requires `6k` arithmetic operations, once the cosine and the sine of
`θ` are known. -/
theorem rotateRows_count {m k : ℕ} {i j : Fin m} (hij : i ≠ j) (θ : ℝ)
    (H : Matrix (Fin m) (Fin k) ℝ) :
    let r := Counted.rotateRows (Real.cos θ) (Real.sin θ) (H i) (H j)
    rotation i j θ * H = (H.updateRow i r.value.1).updateRow j r.value.2 ∧
      r.arithmetic = 6 * k ∧ r.roots = 0 := by
  sorry

/-- **The operations of the Gram-Schmidt method** (`3:operations`), p. 108: the orthonormalization of `k`
vectors in `m = n + 1` dimensions, which are given by `mk` standard normal deviates, requires `k` square
roots and approximately `2mk²` arithmetic operations: the number is `2mk² + mk - k(k+1)/2`, which for
`k ≤ m` is between `2mk²` and `2mk² + mk`. -/
theorem gramSchmidt_count {n k : ℕ} (x : Fin k → Fin (n + 1) → ℝ) :
    let r := Counted.gramSchmidt x
    (∀ i a, r.value i a = orthonormalized x a i) ∧ r.roots = k ∧
      r.arithmetic + k * (k + 1) / 2 = 2 * (n + 1) * k ^ 2 + (n + 1) * k ∧
      (k ≤ n + 1 → 2 * (n + 1) * k ^ 2 ≤ r.arithmetic ∧
        r.arithmetic ≤ 2 * (n + 1) * k ^ 2 + (n + 1) * k) := by
  sorry

/-- **The comparison of the two methods** (`3:comparison`), p. 108: when `f` is evaluated only at the
times `T, 2T, …`, the `6kT` operations of the Markov chain method between two evaluations are as many as
the `2mk²` operations of the Gram-Schmidt method when `T = mk/3`. -/
theorem comparable_times {m k T : ℝ} (hk : 0 < k) : 6 * k * T = 2 * m * k ^ 2 ↔ T = m * k / 3 := by
  sorry

end Operations

end Hastings1970
