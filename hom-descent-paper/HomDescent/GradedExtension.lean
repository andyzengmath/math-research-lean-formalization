module

public import HomDescent.Balanced
public import HomDescent.Generators

/-!
# Scalar extension of graded maps

The balanced tensor of a coefficient and a module vector carries their
total degree. For a map of degree `n`, twisting the coefficient by parity
to the power `n` gives the sign required by graded left linearity.
-/

@[expose] public section

noncomputable section
namespace HomDescent

universe w

variable {A K : Type*} [Ring A] [Algebra ℂ A] [TopologicalSpace A]
  [Ring K] [Algebra ℂ K] [TopologicalSpace K]
  {D : Curved.Coefficients A} {D' : Curved.Coefficients K}
  {M : Type*} [AddCommGroup M] [Module ℂ M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousConstSMul ℂ M]
  {L : Type w} [AddCommGroup L] [Module ℂ L] [TopologicalSpace L]
  [IsTopologicalAddGroup L] [ContinuousConstSMul ℂ L]

/-- A completed balanced extension graded by closed spans of homogeneous tensors. -/
structure GradedExtension (π : A →ₐ[ℂ] K) (X : Curved.Connection D M)
    (X' : Curved.Connection D' L) extends BalancedExtension π X.act X'.act where
  grade : ∀ r, X'.grade r = (Submodule.span ℂ
    {z : L | ∃ i j : ℤ, i + j = r ∧ ∃ α ∈ D'.grade i, ∃ x ∈ X.grade j,
      z = X'.act α (vector x)}).topologicalClosure

namespace GradedExtension

variable {π : A →ₐ[ℂ] K} {X : Curved.Connection D M} {X' : Curved.Connection D' L}
  (E : GradedExtension π X X')

include E in
theorem grade_closed (r : ℤ) : IsClosed (X'.grade r : Set L) := by
  rw [E.grade]
  exact Submodule.isClosed_topologicalClosure _

theorem tmul_grade {i j : ℤ} {α : K} {x : M} (hα : α ∈ D'.grade i) (hx : x ∈ X.grade j) :
    X'.act α (E.vector x) ∈ X'.grade (i + j) := by
  rw [E.grade]
  refine Submodule.le_topologicalClosure _ (Submodule.subset_span ?_)
  exact ⟨i, j, rfl, α, hα, x, hx, rfl⟩

theorem vector_grade {i : ℤ} {x : M} (hx : x ∈ X.grade i) : E.vector x ∈ X'.grade i := by
  have h := E.tmul_grade D'.one_grade hx
  rw [map_one X'.act, one_apply_eq_self, zero_add] at h
  exact h

variable {N : Type*} [AddCommGroup N] [Module ℂ N] [TopologicalSpace N]
  [IsTopologicalAddGroup N] [ContinuousConstSMul ℂ N]
  {L₂ : Type w} [AddCommGroup L₂] [Module ℂ L₂] [TopologicalSpace L₂]
  [IsTopologicalAddGroup L₂] [ContinuousConstSMul ℂ L₂]
  {Y : Curved.Connection D N} {Y' : Curved.Connection D' L₂}
  (F : GradedExtension π Y Y')
  (hπ : ∀ i a, a ∈ D.grade i → π a ∈ D'.grade i)
  {n : ℤ} (f : X.hom Y n)

/-- The bilinear formula before passing to the balanced tensor. -/
def signedForm : K →ₗ[ℂ] M →ₗ[ℂ] L₂ :=
  LinearMap.mk₂ ℂ (fun α x ↦ Y'.act (D'.twist n α) (F.vector (f.val x)))
    (by intros; simp only [map_add, add_apply])
    (by intros; simp only [map_smul, smul_apply])
    (by intros; simp only [map_add])
    (by intros; simp only [map_smul])

theorem signedForm_joint : Continuous fun p : K × M ↦ F.signedForm f p.1 p.2 :=
  F.joint.comp (((D'.twist n).continuous.comp continuous_fst).prodMk
    (f.val.continuous.comp continuous_snd))

include hπ in
private theorem vector_act (a : A) (x : M) :
    Y'.act (D'.twist n (π a)) (F.vector (f.val x)) = F.vector (f.val (X.act a x)) := by
  have ha : a ∈ ⨆ i, D.grade i := by rw [D.spans]; exact Submodule.mem_top
  refine Submodule.iSup_induction D.grade (motive := fun a ↦
    Y'.act (D'.twist n (π a)) (F.vector (f.val x)) = F.vector (f.val (X.act a x))) ha ?_ ?_ ?_
  · intro i c hc
    rw [D'.twist_grade n (hπ i c hc), map_smul Y'.act, smul_apply,
      f.property.2 i c hc x, map_smul F.vector, F.equivariant]
  · simp only [map_zero, zero_apply]
  · intro a b ha hb
    simp only [map_add, add_apply, ha, hb]

include hπ in
theorem signedForm_balance (α : K) (a : A) (x : M) :
    F.signedForm f (α * π a) x = F.signedForm f α (X.act a x) := by
  change Y'.act (D'.twist n (α * π a)) (F.vector (f.val x)) =
    Y'.act (D'.twist n α) (F.vector (f.val (X.act a x)))
  rw [D'.twist_mul, map_mul Y'.act, mul_apply_eq_comp, F.vector_act hπ f a x]

def liftMap : L →L[ℂ] L₂ :=
  E.toBalancedExtension.lift F.model (F.signedForm f)
    (F.signedForm_joint f) (F.signedForm_balance hπ f)

private theorem liftMap_tmul (α : K) (x : M) :
    E.liftMap F hπ f (X'.act α (E.vector x)) =
      Y'.act (D'.twist n α) (F.vector (f.val x)) :=
  E.toBalancedExtension.lift_tmul F.model (F.signedForm f)
    (F.signedForm_joint f) (F.signedForm_balance hπ f) α x

private theorem liftMap_grade (r : ℤ) :
    X'.grade r ≤ (Y'.grade (r + n)).comap (E.liftMap F hπ f).toLinearMap := by
  rw [E.grade]
  refine Submodule.topologicalClosure_minimal _ ?_ ?_
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, j, rfl, α, hα, x, hx, rfl⟩
    change E.liftMap F hπ f (X'.act α (E.vector x)) ∈ Y'.grade (i + j + n)
    rw [E.liftMap_tmul, D'.twist_grade n hα, map_smul Y'.act, smul_apply, add_assoc]
    exact (Y'.grade _).smul_mem _ (F.tmul_grade hα (f.property.1 j x hx))
  · exact (F.grade_closed _).preimage (E.liftMap F hπ f).continuous

theorem liftMap_mem : E.liftMap F hπ f ∈ X'.hom Y' n := by
  refine ⟨fun r _ hz ↦ E.liftMap_grade F hπ f r hz, ?_⟩
  intro i α hα z
  have h : (E.liftMap F hπ f).comp (X'.act α) =
      (-1 : ℂ) ^ (n * i) • (Y'.act α).comp (E.liftMap F hπ f) := by
    apply E.toBalancedExtension.hom_ext F.model
    intro γ x
    change E.liftMap F hπ f (X'.act α (X'.act γ (E.vector x))) =
      (-1 : ℂ) ^ (n * i) • Y'.act α (E.liftMap F hπ f (X'.act γ (E.vector x)))
    have mul : X'.act α (X'.act γ (E.vector x)) = X'.act (α * γ) (E.vector x) := by
      rw [map_mul X'.act, mul_apply_eq_comp]
    rw [mul, E.liftMap_tmul, E.liftMap_tmul, D'.twist_mul, D'.twist_grade n hα,
      map_mul Y'.act, map_smul Y'.act, mul_apply_eq_comp, smul_apply]
  exact DFunLike.congr_fun h z

/-- Extension of a continuous degree-`n` graded map over a grade-preserving algebra map. -/
def extend : X'.hom Y' n := ⟨E.liftMap F hπ f, E.liftMap_mem F hπ f⟩

theorem extend_tmul (α : K) (x : M) :
    (E.extend F hπ f).val (X'.act α (E.vector x)) =
      Y'.act (D'.twist n α) (F.vector (f.val x)) :=
  E.liftMap_tmul F hπ f α x

theorem extend_vector (x : M) : (E.extend F hπ f).val (E.vector x) = F.vector (f.val x) := by
  have h := E.extend_tmul F hπ f 1 x
  rw [D'.twist_grade n D'.one_grade, mul_zero, zpow_zero, one_smul,
    map_one X'.act, map_one Y'.act, one_apply_eq_self, one_apply_eq_self] at h
  exact h

end GradedExtension
end HomDescent
