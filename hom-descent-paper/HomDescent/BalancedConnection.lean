module

public import HomDescent.GradedExtension

/-!
# The connection on a completed balanced tensor

Section 2 defines the connection on elementary tensors by differentiating
the two factors with the left-module sign. The balancing equation gives a
continuous operator on the completion. Its values on projected vectors
determine the connection and its square.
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

theorem Curved.Coefficients.d_one (D : Curved.Coefficients A) : D.d 1 = 0 := by
  have h : D.d 1 = D.d 1 + D.d 1 := by
    simpa only [one_mul, mul_one, map_one] using D.leibniz 1 1
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

/-- The dense coefficient projection shared by all modules at the chosen level. -/
structure CoefficientProjection (D : Curved.Coefficients A) (D' : Curved.Coefficients K) where
  coeff : A →ₐ[ℂ] K
  dense : DenseRange coeff
  grade : ∀ i a, a ∈ D.grade i → coeff a ∈ D'.grade i
  chain : ∀ a, D'.d (coeff a) = coeff (D.d a)
  curvature : coeff D.c = D'.c

theorem CoefficientProjection.parity (p : CoefficientProjection D D') (a : A) :
    D'.parity (p.coeff a) = p.coeff (D.parity a) := by
  have ha : a ∈ ⨆ i, D.grade i := by rw [D.spans]; exact Submodule.mem_top
  refine Submodule.iSup_induction D.grade
    (motive := fun x ↦ D'.parity (p.coeff x) = p.coeff (D.parity x)) ha ?_ ?_ ?_
  · intro i x hx
    rw [D'.sign i _ (p.grade i x hx), D.sign i x hx, map_smul p.coeff]
  · simp only [map_zero]
  · intro x y hx hy
    simp only [map_add, hx, hy]

/-- Scalar extension data with just a graded representation on the completed side. -/
structure BalancedConnectionData (p : CoefficientProjection D D') (X : Curved.Connection D M)
    (Y : Curved.Representation D' L) extends BalancedExtension p.coeff X.act Y.act where
  grade : ∀ r, Y.grade r = (Submodule.span ℂ
    {z : L | ∃ i j : ℤ, i + j = r ∧ ∃ α ∈ D'.grade i, ∃ x ∈ X.grade j,
      z = Y.act α (vector x)}).topologicalClosure

namespace BalancedConnectionData

variable {p : CoefficientProjection D D'} {X : Curved.Connection D M}
  {Y : Curved.Representation D' L} (E : BalancedConnectionData p X Y)

/-- The elementary-tensor formula as a complex-bilinear map. -/
def form : K →ₗ[ℂ] M →ₗ[ℂ] L :=
  LinearMap.mk₂ ℂ (fun α x ↦
    Y.act (D'.d α) (E.vector x) + Y.act (D'.parity α) (E.vector (X.d x)))
    (by intros; simp only [map_add, add_apply]; abel)
    (by intros; simp only [map_smul, smul_apply, smul_add])
    (by intros; simp only [map_add]; abel)
    (by intros; simp only [map_smul, smul_add])

theorem form_apply (α : K) (x : M) : E.form α x =
    Y.act (D'.d α) (E.vector x) + Y.act (D'.parity α) (E.vector (X.d x)) := rfl

theorem form_joint : Continuous fun p : K × M ↦ E.form p.1 p.2 := by
  have h₁ : Continuous fun p : K × M ↦ Y.act (D'.d p.1) (E.vector p.2) :=
    E.joint.comp ((D'.d.continuous.comp continuous_fst).prodMk continuous_snd)
  have h₂ : Continuous fun p : K × M ↦ Y.act (D'.parity p.1) (E.vector (X.d p.2)) :=
    E.joint.comp ((D'.continuous_parity.comp continuous_fst).prodMk
      (X.d.continuous.comp continuous_snd))
  exact h₁.add h₂

theorem form_balance (α : K) (a : A) (x : M) :
    E.form (α * p.coeff a) x = E.form α (X.act a x) := by
  rw [E.form_apply, E.form_apply, D'.leibniz, p.chain, map_mul D'.parity,
    p.parity, X.leibniz]
  simp only [map_add, add_apply, E.equivariant, map_mul Y.act, mul_apply_eq_comp, add_assoc]

/-- The induced differential is the unique continuous lift of the balanced formula. -/
def inducedD : L →L[ℂ] L :=
  E.toBalancedExtension.lift E.model E.form E.form_joint E.form_balance

theorem inducedD_tmul (α : K) (x : M) :
    E.inducedD (Y.act α (E.vector x)) =
      Y.act (D'.d α) (E.vector x) + Y.act (D'.parity α) (E.vector (X.d x)) :=
  E.toBalancedExtension.lift_tmul E.model E.form E.form_joint E.form_balance α x

theorem inducedD_vector (x : M) : E.inducedD (E.vector x) = E.vector (X.d x) := by
  have h := E.inducedD_tmul 1 x
  rw [map_one Y.act, one_apply_eq_self, D'.d_one, map_zero Y.act, zero_apply, zero_add,
    map_one D'.parity, map_one Y.act, one_apply_eq_self] at h
  exact h

theorem vector_ext {f g : L →L[ℂ] L} (h : ∀ x, f (E.vector x) = g (E.vector x)) : f = g := by
  let _ : T2Space L := E.model.hausdorff
  have dense := E.toBalancedExtension.dense p.dense
  exact ContinuousLinearMap.ext (congrFun (dense.equalizer f.continuous g.continuous (funext h)))

theorem inducedD_leibniz (α : K) (z : L) :
    E.inducedD (Y.act α z) = Y.act (D'.d α) z + Y.act (D'.parity α) (E.inducedD z) := by
  have h : E.inducedD.comp (Y.act α) =
      Y.act (D'.d α) + (Y.act (D'.parity α)).comp E.inducedD := by
    apply E.vector_ext
    intro x
    rw [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.comp_apply,
      E.inducedD_tmul, E.inducedD_vector]
  exact DFunLike.congr_fun h z

include E in
theorem grade_closed (r : ℤ) : IsClosed (Y.grade r : Set L) := by
  rw [E.grade]
  exact Submodule.isClosed_topologicalClosure _

theorem tmul_grade {i j : ℤ} {α : K} {x : M} (hα : α ∈ D'.grade i) (hx : x ∈ X.grade j) :
    Y.act α (E.vector x) ∈ Y.grade (i + j) := by
  rw [E.grade]
  refine Submodule.le_topologicalClosure _ (Submodule.subset_span ?_)
  exact ⟨i, j, rfl, α, hα, x, hx, rfl⟩

/-- Each summand of the elementary formula raises total degree by one. -/
theorem inducedD_grade (r : ℤ) :
    Y.grade r ≤ (Y.grade (r + 1)).comap E.inducedD.toLinearMap := by
  rw [E.grade r]
  refine Submodule.topologicalClosure_minimal _ ?_ ?_
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, j, rfl, α, hα, x, hx, rfl⟩
    change E.inducedD (Y.act α (E.vector x)) ∈ Y.grade (i + j + 1)
    rw [E.inducedD_tmul]
    apply Submodule.add_mem
    · rw [show i + j + 1 = i + 1 + j by omega]
      exact E.tmul_grade (D'.d_grade i α hα) hx
    · rw [add_assoc]
      exact E.tmul_grade (D'.parity_mem hα) (X.d_grade j x hx)
  · exact (E.grade_closed _).preimage E.inducedD.continuous

def connection : Curved.Connection D' L where
  toRepresentation := Y
  d := E.inducedD
  d_grade i _ hx := E.inducedD_grade i hx
  leibniz := E.inducedD_leibniz

theorem connection_tmul {i : ℤ} {α : K} (hα : α ∈ D'.grade i) (x : M) :
    E.connection.d (Y.act α (E.vector x)) =
      Y.act (D'.d α) (E.vector x) + (-1 : ℂ) ^ i • Y.act α (E.vector (X.d x)) := by
  change E.inducedD (Y.act α (E.vector x)) = _
  rw [E.inducedD_tmul, D'.sign i α hα, map_smul Y.act, smul_apply]

theorem vector_chain (x : M) : E.connection.d (E.vector x) = E.vector (X.d x) :=
  E.inducedD_vector x

theorem connection_curved (hX : X.IsCurved) : E.connection.IsCurved := by
  have h : E.inducedD.comp E.inducedD = Y.act D'.c := by
    apply E.vector_ext
    intro x
    rw [ContinuousLinearMap.comp_apply, E.inducedD_vector, E.inducedD_vector,
      hX x, E.equivariant, p.curvature]
  exact fun z ↦ DFunLike.congr_fun h z

/-- Use the constructed connection in the scalar-extension API for graded Hom. -/
def gradedExtension : GradedExtension p.coeff X E.connection where
  toBalancedExtension := E.toBalancedExtension
  grade := E.grade

@[simp] theorem gradedExtension_vector (x : M) : E.gradedExtension.vector x = E.vector x := rfl

/-- A connection on the same representation agreeing on projected vectors is unique. -/
theorem connection_unique (Z : Curved.Connection D' L) (same : Z.toRepresentation = Y)
    (chain : ∀ x, Z.d (E.vector x) = E.vector (X.d x)) : Z = E.connection := by
  have eq : Z.d = E.connection.d := E.vector_ext fun x ↦ (chain x).trans (E.vector_chain x).symm
  rcases Z with ⟨Y₀, d, _, _⟩
  change Y₀ = Y at same
  change d = E.connection.d at eq
  subst Y₀
  subst d
  rfl

end BalancedConnectionData
end HomDescent
