module

public import GlobalResolutions.FrameGradedMatrix
public import GlobalResolutions.FrameGradedSplit
public import GlobalResolutions.FrameTensorRange

@[expose] public section

/-!
# The graded fiber at each evaluation
-/

open scoped DirectSum TensorProduct Matrix.Norms.Operator

noncomputable section

namespace GlobalResolutions.Kernel.Bar.ProjectiveFrame

open GradedIndex

namespace GradedSplit

variable {k : ℕ} {G A : Type*} [CommRing A]
    {M : Fin (k + 1) → G → Type*} [∀ j g, AddCommGroup (M j g)] [∀ j g, Module A (M j g)]
    [Fintype G] [DecidableEq G] (Q : GradedSplit A M)
    {X : Type*} (ev : X → A →+* ℝ) (d : Fin (k + 1) → G → ℕ) (j : Fin (k + 1)) (z : X)

/-- The fiber in the common matrix algebra. This equivalence uses the free presentation
and the coordinate dimensions, independently of the chosen smooth frame. -/
def fiberEquiv :
    letI := (ev z).toAlgebra
    (⨁ g, ℝ ⊗[A] M j g) ≃ₗ[ℝ] LinearMap.range
      (gradedProjection (Q.evaluated ev) d j z).mulVecLin := by
  let : Algebra A ℝ := (ev z).toAlgebra
  exact (tensor_sum_range (Q.split j) (free Q.n d j)).choose

theorem fiberEquiv_lof :
    letI := (ev z).toAlgebra
    ∀ g (v : M j g), (Q.fiberEquiv ev d j z
      (DirectSum.lof ℝ G (fun l => ℝ ⊗[A] M j l) g (1 ⊗ₜ[A] v))).val =
        (inclusion (free Q.n d j)).mulVec
          (fun b => ev z (Q.i j b.1 (Pi.single g v b.1) b.2)) := by
  let : Algebra A ℝ := (ev z).toAlgebra
  exact (tensor_sum_range (Q.split j) (free Q.n d j)).choose_spec

/-- On an evaluated section the entry in its own degree is the original free coordinate. -/
theorem fiberEquiv_entry :
    letI := (ev z).toAlgebra
    ∀ g (v : M j g) (i : Fin (Q.n j g)), (Q.fiberEquiv ev d j z
      (DirectSum.lof ℝ G (fun l => ℝ ⊗[A] M j l) g (1 ⊗ₜ[A] v))).val
        (free Q.n d j ⟨g, i⟩) = ev z (Q.i j g v i) := by
  let : Algebra A ℝ := (ev z).toAlgebra
  intro g v i
  rw [Q.fiberEquiv_lof, inclusion_mulVec, Pi.single_eq_same]

/-- Every tensor of one homogeneous piece is supported in that piece of this occurrence. -/
theorem fiberEquiv_support :
    letI := (ev z).toAlgebra
    ∀ g (v : ℝ ⊗[A] M j g) r, (Q.fiberEquiv ev d j z
      (DirectSum.lof ℝ G (fun l => ℝ ⊗[A] M j l) g v)).val r ≠ 0 →
        ∃ i, r = free Q.n d j ⟨g, i⟩ := by
  let : Algebra A ℝ := (ev z).toAlgebra
  intro g v r
  contrapose!
  intro hr
  induction v using TensorProduct.inductionOn with
  | add v w hv hw =>
    rw [map_add, map_add, Submodule.coe_add, Pi.add_apply, hv, hw, add_zero]
  | tmul t v =>
    have he : t ⊗ₜ[A] v = t • ((1 : ℝ) ⊗ₜ[A] v) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [he, map_smul, map_smul, Submodule.coe_smul_of_tower, Pi.smul_apply, Q.fiberEquiv_lof]
    suffices (inclusion (free Q.n d j)).mulVec
        (fun b => ev z (Q.i j b.1 (Pi.single g v b.1) b.2)) r = 0 by rw [this, smul_zero]
    apply Finset.sum_eq_zero
    rintro ⟨g', i⟩ _
    by_cases hg : g' = g
    · subst g'
      simp [inclusion, hr]
    · simp [Pi.single_eq_of_ne hg]

end GradedSplit

end GlobalResolutions.Kernel.Bar.ProjectiveFrame
