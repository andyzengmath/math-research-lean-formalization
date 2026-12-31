module

public import GlobalResolutions.BarZeroFormFaces
public import GlobalResolutions.BarFramedInputs

@[expose] public section

/-!
# The two actions of a vertex cochain

A unary zero-form contributes only on vertices. Its left and right
actions by convolution use the first and last vertex of each simplex.
-/

open CategoryTheory
open scoped Simplicial Matrix.Norms.Operator
open GlobalResolutions.Kernel.Twist

noncomputable section

namespace GlobalResolutions.Kernel.Bar.ClosedSlot

variable {p k l : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- Evaluate the degree-zero component at each vertex. -/
def atVertices (g : Forms E A p) (x : E) : Raw.Cochain (Δ[p] : SSet.{0}) A :=
  ⟨fun q σ => if q = 0 then g 0 (x, vertex (σ 0)) ![] else 0⟩

theorem faceSeries_unary (m : Fin 1 → ℤ) {f : Input 1 → Forms E A p} {x : E}
    (h : ZeroFormAt (f (.inr 0)) x) :
    faceSeries m f x = atVertices (f (.inr 0)) x :=
  faceSeries_zeroForm_unary m h

variable (g : Forms E A p) (x : E)

/-- The inner differential has no face in dimension one. -/
theorem differential_atVertices : Raw.differential (atVertices g x) = 0 := by
  apply Raw.Cochain.ext
  intro q σ
  match q with
  | 0 => rfl
  | 1 => rfl
  | q + 2 => simp [atVertices, Prism.innerCochain, Prism.inner]

section

variable [Raw.Coeff A]

theorem atVertices_mul (hg : atVertices g x ∈ Raw.grade _ A 0)
    (V : Raw.Cochain (Δ[p] : SSet.{0}) A) (q : ℕ) (σ : (Δ[p] : SSet.{0}) _⦋q⦌) :
    (atVertices g x * V).val q σ = g 0 (x, vertex (σ 0)) ![] * V.val q σ := by
  rw [Raw.Cochain.mul_val]
  cases q with
  | zero => simp [atVertices]
  | succ q =>
    have hh : g 0 (x, vertex (σ 0)) ![] ∈ Raw.Coeff.grade 0 :=
      hg 0 (Prism.slice 0 0 (by omega) σ)
    rw [Raw.splits_succ_left]
    simp only [atVertices, ite_true, Nat.succ_ne_zero, ite_false, map_zero, zero_mul,
      Raw.splits_zero, add_zero, Raw.slice_full]
    change Raw.twist (q + 1) (g 0 (x, vertex (σ 0)) ![]) * V.val (q + 1) σ = _
    rw [Raw.twist_apply _ hh, zero_mul, koszul_zero, one_smul]

theorem mul_atVertices (V : Raw.Cochain (Δ[p] : SSet.{0}) A)
    (q : ℕ) (σ : (Δ[p] : SSet.{0}) _⦋q⦌) :
    (V * atVertices g x).val q σ = V.val q σ * g 0 (x, vertex (σ (Fin.last q))) ![] := by
  rw [Raw.Cochain.mul_val]
  cases q with
  | zero => simp [atVertices]
  | succ q =>
    rw [Raw.splits_succ_right]
    simp only [atVertices, ite_true, Nat.succ_ne_zero, ite_false, mul_zero, Raw.splits_zero,
      zero_add, Raw.twist_zero, Raw.slice_full]
    rfl

end

/-- A morphism of total degree zero has a vertex part of internal degree zero. -/
theorem atVertices_grade {n : Type*} [Fintype n] [DecidableEq n]
    {obj : n → Fin (l + 1)} {grade : n → ℤ} {path : Fin (k + 1) → Fin (l + 1)}
    {m : Fin k → ℤ} {f : Input k → Forms E (Matrix n n ℝ) p} {x : E}
    (h : FramedAt obj grade path m f x) (i : Fin k) (hi : m i = 0) :
    letI := Raw.matrixCoeff ℝ grade
    atVertices (f (.inr i)) x ∈ Raw.grade _ (Matrix n n ℝ) 0 := by
  let _ := Raw.matrixCoeff ℝ grade
  intro q σ
  cases q with
  | zero =>
    apply mem_matrixCoeff_iff.mpr
    intro r c hrc
    have hw := (h (.inr i) 0 _ (vertex_mem_ordered (σ 0)) ![] r c hrc).2.2
    simpa [inputDegree, hi] using hw
  | succ q => exact (Raw.Coeff.grade _).zero_mem

end GlobalResolutions.Kernel.Bar.ClosedSlot
