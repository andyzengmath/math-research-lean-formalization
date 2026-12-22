module

public import HomDescent.GradedModels

/-!
# The regular action on a completed free tensor

Left multiplication on the coefficient factor gives the completed action.
The fiber grading specifies the completed grades by closed spans, so the
smooth grading suffices to induce the free connection of Section 2.
-/

@[expose] public section

noncomputable section
namespace HomDescent.BaseChange

universe u v w

variable {A K : Type*} [Ring A] [Algebra ℂ A] [TopologicalSpace A]
  [Ring K] [Algebra ℂ K] [TopologicalSpace K]
  {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {B : Type v} [NormedAddCommGroup B] [NormedSpace ℂ B]
  {M : Type*} [AddCommGroup M] [Module ℂ M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousConstSMul ℂ M]
  {P : Projective.{u,v,w} V B} {D : Curved.Coefficients A}

section Regular

variable {π : A →ₐ[ℂ] K} (G : BaseChange π P M)

/-- Left multiplication on the coefficient factor in normed coordinates. -/
def regularL : V →L[ℂ] P.X →L[ℂ] P.X := (P.mapL P).comp G.mul

theorem regularL_tmul (α γ : K) (b : B) :
    G.regularL (G.e α) (P.tmul (G.e γ) b) = P.tmul (G.e (α * γ)) b := by
  change P.map P (G.mul (G.e α)) (P.tmul (G.e γ) b) = _
  rw [P.map_tmul, G.mul_eq]

/-- The unital algebra action on the completed tensor. -/
def regularAction : K →ₐ[ℂ] (P.X →L[ℂ] P.X) :=
  AlgHom.ofLinearMap (G.regularL.comp G.e.toContinuousLinearMap).toLinearMap
    (by
      change G.regularL (G.e 1) = 1
      apply P.hom_ext
      intro v b
      obtain ⟨γ, rfl⟩ := G.e.surjective v
      rw [G.regularL_tmul, one_mul, one_apply_eq_self])
    (by
      intro α γ
      change G.regularL (G.e (α * γ)) = G.regularL (G.e α) * G.regularL (G.e γ)
      apply P.hom_ext
      intro v b
      obtain ⟨δ, rfl⟩ := G.e.surjective v
      simp only [mul_apply_eq_comp, G.regularL_tmul, mul_assoc])

theorem regularAction_apply (α : K) :
    G.regularAction α = P.map P (G.mul (G.e α)) := rfl

theorem regularAction_tmul (α γ : K) (b : B) :
    G.regularAction α (P.tmul (G.e γ) b) = P.tmul (G.e (α * γ)) b :=
  G.regularL_tmul α γ b

theorem regularAction_continuous : Continuous fun p : K × P.X ↦ G.regularAction p.1 p.2 := by
  have h : Continuous (fun p : K × P.X ↦ G.regularL (G.e p.1)) :=
    G.regularL.continuous.comp (G.e.continuous.comp continuous_fst)
  change Continuous fun p : K × P.X ↦ G.regularL (G.e p.1) p.2
  exact h.clm_apply continuous_snd

theorem regularAction_generator (α : K) (b : B) :
    G.regularAction α (G.project (G.tmul 1 b)) = P.tmul (G.e α) b :=
  G.beta_generator α b

variable (D' : Curved.Coefficients K)

section Grades

variable (fiber : ℤ → Submodule ℂ B)

/-- The total grade of the completed free module. -/
def regularGrade (r : ℤ) : Submodule ℂ P.X :=
  (Submodule.span ℂ
    {z : P.X | ∃ i j : ℤ, i + j = r ∧ ∃ α ∈ D'.grade i, ∃ b ∈ fiber j,
      z = P.tmul (G.e α) b}).topologicalClosure

theorem regularGrade_closed (r : ℤ) : IsClosed (G.regularGrade D' fiber r : Set P.X) := by
  unfold regularGrade
  exact Submodule.isClosed_topologicalClosure _

theorem regularAction_grade {i j : ℤ} {α : K} {z : P.X}
    (hα : α ∈ D'.grade i) (hz : z ∈ G.regularGrade D' fiber j) :
    G.regularAction α z ∈ G.regularGrade D' fiber (i + j) := by
  suffices h : G.regularGrade D' fiber j ≤
      (G.regularGrade D' fiber (i + j)).comap (G.regularAction α).toLinearMap from h hz
  rw [regularGrade]
  refine Submodule.topologicalClosure_minimal _ ?_
    ((G.regularGrade_closed D' fiber _).preimage (G.regularAction α).continuous)
  apply Submodule.span_le.mpr
  rintro _ ⟨q, h, rfl, γ, hγ, b, hb, rfl⟩
  change G.regularAction α (P.tmul (G.e γ) b) ∈ G.regularGrade D' fiber (i + (q + h))
  rw [G.regularAction_tmul, regularGrade]
  refine Submodule.le_topologicalClosure _ (Submodule.subset_span ?_)
  exact ⟨i + q, h, add_assoc i q h, α * γ, D'.mul_grade hα hγ, b, hb, rfl⟩

/-- The completed representation determined by multiplication and the fiber grades. -/
def regularRepresentation : Curved.Representation D' P.X where
  grade := G.regularGrade D' fiber
  act := G.regularAction
  act_grade hα hz := G.regularAction_grade D' fiber hα hz

@[simp] theorem regularRepresentation_act :
    (G.regularRepresentation D' fiber).act = G.regularAction := rfl

end Grades

/-- Free grading data required only on the smooth side. -/
structure SmoothGrading (X : Curved.Representation D M) where
  fiber : ℤ → Submodule ℂ B
  act_eq : G.act = X.act
  smooth : ∀ r, X.grade r = (Submodule.span ℂ
    {x : M | ∃ i j : ℤ, i + j = r ∧ ∃ a ∈ D.grade i, ∃ b ∈ fiber j,
      x = G.tmul a b}).topologicalClosure

/-- Complete a smooth free grading using the regular action. -/
def modelGrading {X : Curved.Representation D M} (H : G.SmoothGrading X) :
    G.ModelGrading X (G.regularRepresentation D' H.fiber) where
  fiber := H.fiber
  act_eq := H.act_eq
  regular := G.regularAction_tmul
  smooth := H.smooth
  level _ := rfl

end Regular

variable {D' : Curved.Coefficients K} (p : CoefficientProjection D D')
  (X : Curved.Connection D M) (G : BaseChange p.coeff P M)
  (H : G.SmoothGrading X.toRepresentation)

/-- The balanced realization for the canonical completed representation. -/
def freeConnectionData : BalancedConnectionData p X (G.regularRepresentation D' H.fiber) :=
  G.connectionData p X (G.modelGrading D' H)

@[simp] theorem freeConnectionData_vector (x : M) :
    (G.freeConnectionData p X H).vector x = G.project x := rfl

/-- The connection induced on the completed free module. -/
def freeConnection : Curved.Connection D' P.X := (G.freeConnectionData p X H).connection

@[simp] theorem freeConnection_act : (G.freeConnection p X H).act = G.regularAction := rfl

theorem freeConnection_generator (b : B) :
    (G.freeConnection p X H).d (P.tmul (G.e 1) b) = G.project (X.d (G.tmul 1 b)) := by
  have h := (G.freeConnectionData p X H).vector_chain (G.tmul 1 b)
  rw [G.freeConnectionData_vector, G.project_tmul, map_one p.coeff] at h
  exact h

/-- The signed tensor formula for a homogeneous coefficient and a fiber generator. -/
theorem freeConnection_tmul {i : ℤ} {α : K} (hα : α ∈ D'.grade i) (b : B) :
    (G.freeConnection p X H).d (P.tmul (G.e α) b) =
      P.tmul (G.e (D'.d α)) b +
        (-1 : ℂ) ^ i • G.regularAction α (G.project (X.d (G.tmul 1 b))) := by
  rw [← G.regularAction_generator α b, ← G.regularAction_generator (D'.d α) b]
  exact (G.freeConnectionData p X H).connection_tmul hα (G.tmul 1 b)

end HomDescent.BaseChange
