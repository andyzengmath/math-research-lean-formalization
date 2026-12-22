module

public import HomDescent.BalancedModels
public import HomDescent.BalancedConnection

/-!
# Graded scalar extension for free modules and summands

The smooth and completed free tensors use the same fiber grading. Projecting
the coefficient preserves degree, and the smooth generators recover every
homogeneous pure tensor at the completed level. A graded splitting transfers
the resulting closed-span identity to a summand. Both constructions take
place on representations, before choosing the completed connection.
-/

@[expose] public section

noncomputable section
namespace HomDescent

universe u v w

variable {A K : Type*} [Ring A] [Algebra ℂ A] [TopologicalSpace A]
  [Ring K] [Algebra ℂ K] [TopologicalSpace K] {π : A →ₐ[ℂ] K}
  {D : Curved.Coefficients A} {D' : Curved.Coefficients K}
  {M : Type*} [AddCommGroup M] [Module ℂ M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousConstSMul ℂ M]
  {L : Type w} [AddCommGroup L] [Module ℂ L] [TopologicalSpace L]
  [IsTopologicalAddGroup L] [ContinuousConstSMul ℂ L]

namespace BaseChange

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {B : Type v} [NormedAddCommGroup B] [NormedSpace ℂ B]
  {P : Projective.{u,v,w} V B} (G : BaseChange π P M)

/-- The two regular actions and the free tensor gradings, specified on the common fiber. -/
structure ModelGrading (X : Curved.Representation D M) (X' : Curved.Representation D' P.X) where
  fiber : ℤ → Submodule ℂ B
  act_eq : G.act = X.act
  regular : ∀ α γ b, X'.act α (P.tmul (G.e γ) b) = P.tmul (G.e (α * γ)) b
  smooth : ∀ r, X.grade r = (Submodule.span ℂ
    {x : M | ∃ i j : ℤ, i + j = r ∧ ∃ a ∈ D.grade i, ∃ b ∈ fiber j,
      x = G.tmul a b}).topologicalClosure
  level : ∀ r, X'.grade r = (Submodule.span ℂ
    {z : P.X | ∃ i j : ℤ, i + j = r ∧ ∃ α ∈ D'.grade i, ∃ b ∈ fiber j,
      z = P.tmul (G.e α) b}).topologicalClosure

section Representations

variable {X : Curved.Representation D M} {X' : Curved.Representation D' P.X}
  (H : G.ModelGrading X X') (hπ : ∀ i a, a ∈ D.grade i → π a ∈ D'.grade i)

include H in
theorem level_grade_closed (r : ℤ) : IsClosed (X'.grade r : Set P.X) := by
  rw [H.level]
  exact Submodule.isClosed_topologicalClosure _

include H hπ in
/-- Coefficient projection preserves the grade on the full smooth tensor. -/
theorem project_grade {r : ℤ} {x : M} (hx : x ∈ X.grade r) : G.project x ∈ X'.grade r := by
  suffices h : X.grade r ≤ (X'.grade r).comap G.project.toLinearMap from h hx
  rw [H.smooth]
  refine Submodule.topologicalClosure_minimal _ ?_
    ((G.level_grade_closed H r).preimage G.project.continuous)
  apply Submodule.span_le.mpr
  rintro _ ⟨i, j, hij, a, ha, b, hb, rfl⟩
  change G.project (G.tmul a b) ∈ X'.grade r
  rw [G.project_tmul, H.level]
  refine Submodule.le_topologicalClosure _ (Submodule.subset_span ?_)
  exact ⟨i, j, hij, π a, hπ i a ha, b, hb, rfl⟩

include H hπ in
/-- The graded free tensor realizes the closed spans for balanced scalar extension. -/
theorem grade_span (r : ℤ) :
    X'.grade r = (Submodule.span ℂ
      {z : P.X | ∃ i j : ℤ, i + j = r ∧ ∃ α ∈ D'.grade i, ∃ x ∈ X.grade j,
        z = X'.act α (G.project x)}).topologicalClosure := by
  apply le_antisymm
  · rw [H.level]
    apply Submodule.topologicalClosure_mono
    apply Submodule.span_mono
    rintro _ ⟨i, j, hij, α, hα, b, hb, rfl⟩
    refine ⟨i, j, hij, α, hα, G.tmul 1 b, ?_, ?_⟩
    · rw [H.smooth]
      refine Submodule.le_topologicalClosure _ (Submodule.subset_span ?_)
      exact ⟨0, j, zero_add j, 1, D.one_grade, b, hb, rfl⟩
    · rw [G.action_project X'.act H.regular, G.beta_generator]
  · refine Submodule.topologicalClosure_minimal _ ?_ (G.level_grade_closed H r)
    apply Submodule.span_le.mpr
    rintro _ ⟨i, j, rfl, α, hα, x, hx, rfl⟩
    exact X'.act_grade hα (G.project_grade H hπ hx)

/-- Express the free balanced extension in the actions of the two representations. -/
def balancedModel : BalancedExtension π X.act X'.act :=
  let E := G.balancedExtension X'.act H.regular
  { model := E.model
    vector := G.project
    joint := E.joint
    equivariant := by rw [← H.act_eq]; exact E.equivariant
    span := E.span
    universal := by rw [← H.act_eq]; exact E.universal }

@[simp] theorem balancedModel_vector (x : M) : (G.balancedModel H).vector x = G.project x := rfl

end Representations

section Induced

variable (p : CoefficientProjection D D') (X : Curved.Connection D M)
  {Y : Curved.Representation D' P.X} (F : BaseChange p.coeff P M)
  (H : F.ModelGrading X.toRepresentation Y)

/-- Free input for the induced connection on the completed representation. -/
def connectionData : BalancedConnectionData p X Y where
  toBalancedExtension := F.balancedModel H
  grade := F.grade_span H p.grade

@[simp] theorem connectionData_vector (x : M) :
    (F.connectionData p X H).vector x = F.project x := rfl

end Induced

/-- Free grading data on the underlying representations of two connections. -/
abbrev Grading (X : Curved.Connection D M) (X' : Curved.Connection D' P.X) :=
  G.ModelGrading X.toRepresentation X'.toRepresentation

variable {X : Curved.Connection D M} {X' : Curved.Connection D' P.X}
  (H : G.Grading X X') (hπ : ∀ i a, a ∈ D.grade i → π a ∈ D'.grade i)

/-- The free graded model with the specified smooth and completed connections. -/
def gradedExtension : GradedExtension π X X' where
  toBalancedExtension := G.balancedModel H
  grade := G.grade_span H hπ

@[simp] theorem gradedExtension_vector (x : M) :
    (G.gradedExtension H hπ).vector x = G.project x := rfl

theorem gradedExtension_tmul (α : K) (a : A) (b : B) :
    X'.act α ((G.gradedExtension H hπ).vector (G.tmul a b)) = P.tmul (G.e (α * π a)) b := by
  rw [G.gradedExtension_vector, G.action_project X'.act H.regular, G.beta_tmul]

end BaseChange

variable {N : Type*} [AddCommGroup N] [Module ℂ N] [TopologicalSpace N]
  [IsTopologicalAddGroup N] [ContinuousConstSMul ℂ N]
  {J : Type w} [AddCommGroup J] [Module ℂ J] [TopologicalSpace J]
  [IsTopologicalAddGroup J] [ContinuousConstSMul ℂ J]

/-- A continuous equivariant splitting which preserves grades in both directions. -/
structure EquivariantRetract.PreservesGrades (Y : Curved.Representation D N)
    (X : Curved.Representation D M) (s : EquivariantRetract Y.act X.act) : Prop where
  incl_grade : ∀ r y, y ∈ Y.grade r → s.incl y ∈ X.grade r
  retr_grade : ∀ r x, x ∈ X.grade r → s.retr x ∈ Y.grade r

namespace EquivariantRetract.PreservesGrades

variable {X : Curved.Representation D M} {Y : Curved.Representation D N}
  {s : EquivariantRetract Y.act X.act} (h : EquivariantRetract.PreservesGrades Y X s)

include h in
theorem grade_map (r : ℤ) : Y.grade r = (X.grade r).map s.retr.toLinearMap := by
  apply le_antisymm
  · intro y hy
    exact ⟨s.incl y, h.incl_grade r y hy, s.split y⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact h.retr_grade r x hx

include h in
theorem grade_comap (r : ℤ) : Y.grade r = (X.grade r).comap s.incl.toLinearMap := by
  apply SetLike.ext
  intro y
  constructor
  · exact h.incl_grade r y
  · intro hy
    have hy' := h.retr_grade r (s.incl y) hy
    rwa [s.split] at hy'

end EquivariantRetract.PreservesGrades

namespace BalancedExtension

variable {X : Curved.Representation D M} {X' : Curved.Representation D' L}
  {Y : Curved.Representation D N} {Y' : Curved.Representation D' J}
  (E : BalancedExtension π X.act X'.act)
  (grade : ∀ r, X'.grade r = (Submodule.span ℂ
    {z : L | ∃ i j : ℤ, i + j = r ∧ ∃ α ∈ D'.grade i, ∃ x ∈ X.grade j,
      z = X'.act α (E.vector x)}).topologicalClosure)
  (s : EquivariantRetract Y.act X.act) (t : EquivariantRetract Y'.act X'.act)
  (commute : ∀ x, E.vector (s.incl (s.retr x)) = t.incl (t.retr (E.vector x)))
  (hs : EquivariantRetract.PreservesGrades Y X s)
  (ht : EquivariantRetract.PreservesGrades Y' X' t)

include grade commute hs ht in
/-- The ambient grade projects onto the closed span of the summand's elementary tensors. -/
theorem summand_grade (r : ℤ) :
    Y'.grade r = (Submodule.span ℂ
      {z : J | ∃ i j : ℤ, i + j = r ∧ ∃ α ∈ D'.grade i, ∃ y ∈ Y.grade j,
        z = Y'.act α (t.retr (E.vector (s.incl y)))}).topologicalClosure := by
  apply le_antisymm
  · rw [ht.grade_map, Submodule.map_le_iff_le_comap, grade]
    refine Submodule.topologicalClosure_minimal _ ?_ ?_
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, j, hij, α, hα, x, hx, rfl⟩
      apply Submodule.mem_comap.mpr
      refine Submodule.le_topologicalClosure _ (Submodule.subset_span ?_)
      refine ⟨i, j, hij, α, hα, s.retr x, hs.retr_grade j x hx, ?_⟩
      change t.retr (X'.act α (E.vector x)) = _
      rw [t.retr_act, commute, t.split]
    · exact (Submodule.isClosed_topologicalClosure _).preimage t.retr.continuous
  · refine Submodule.topologicalClosure_minimal _ ?_ ?_
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, j, rfl, α, hα, y, hy, rfl⟩
      have hx : X'.act α (E.vector (s.incl y)) ∈ X'.grade (i + j) := by
        rw [grade]
        refine Submodule.le_topologicalClosure _ (Submodule.subset_span ?_)
        exact ⟨i, j, rfl, α, hα, s.incl y, hs.incl_grade j y hy, rfl⟩
      have h := ht.retr_grade (i + j) _ hx
      rwa [t.retr_act] at h
    · rw [ht.grade_comap, grade]
      exact (Submodule.isClosed_topologicalClosure _).preimage t.incl.continuous

end BalancedExtension

/-- A grade-preserving splitting on the underlying representations of connections. -/
abbrev EquivariantRetract.Graded (Y : Curved.Connection D N) (X : Curved.Connection D M)
    (s : EquivariantRetract Y.act X.act) :=
  EquivariantRetract.PreservesGrades Y.toRepresentation X.toRepresentation s

namespace BalancedConnectionData

variable {p : CoefficientProjection D D'}
  {X : Curved.Connection D M} {X' : Curved.Representation D' L}
  {Y : Curved.Connection D N} {Y' : Curved.Representation D' J}
  (E : BalancedConnectionData p X X')
  (s : EquivariantRetract Y.act X.act) (t : EquivariantRetract Y'.act X'.act)
  (model : BanachModel J)
  (commute : ∀ x, E.vector (s.incl (s.retr x)) = t.incl (t.retr (E.vector x)))
  (hs : EquivariantRetract.Graded Y X s) (ht : EquivariantRetract.PreservesGrades Y' X' t)

/-- Split the graded extension before constructing the connection on the completed summand. -/
def summand : BalancedConnectionData p Y Y' where
  toBalancedExtension := E.toBalancedExtension.summand s t model commute
  grade := E.toBalancedExtension.summand_grade (X := X.toRepresentation) (X' := X')
    (Y := Y.toRepresentation) (Y' := Y') E.grade s t commute hs ht

@[simp] theorem summand_vector (y : N) :
    (E.summand s t model commute hs ht).vector y = t.retr (E.vector (s.incl y)) := rfl

theorem summand_incl (y : N) :
    t.incl ((E.summand s t model commute hs ht).vector y) = E.vector (s.incl y) :=
  E.toBalancedExtension.summand_incl s t model commute y

theorem summand_retr (x : M) :
    (E.summand s t model commute hs ht).vector (s.retr x) = t.retr (E.vector x) :=
  E.toBalancedExtension.summand_retr s t model commute x

end BalancedConnectionData

namespace GradedExtension

variable {X : Curved.Connection D M} {X' : Curved.Connection D' L}
  {Y : Curved.Connection D N} {Y' : Curved.Connection D' J}
  (E : GradedExtension π X X')
  (s : EquivariantRetract Y.act X.act) (t : EquivariantRetract Y'.act X'.act)
  (model : BanachModel J)
  (commute : ∀ x, E.vector (s.incl (s.retr x)) = t.incl (t.retr (E.vector x)))
  (hs : EquivariantRetract.Graded Y X s) (ht : EquivariantRetract.Graded Y' X' t)

include E ht in
theorem summand_grade_closed (r : ℤ) : IsClosed (Y'.grade r : Set J) := by
  rw [ht.grade_comap]
  exact (E.grade_closed r).preimage t.incl.continuous

/-- The split graded model with the specified connections on the summand. -/
def summand : GradedExtension π Y Y' where
  toBalancedExtension := E.toBalancedExtension.summand s t model commute
  grade := E.toBalancedExtension.summand_grade (X := X.toRepresentation)
    (X' := X'.toRepresentation) (Y := Y.toRepresentation) (Y' := Y'.toRepresentation)
    E.grade s t commute hs ht

@[simp] theorem summand_vector (y : N) :
    (E.summand s t model commute hs ht).vector y = t.retr (E.vector (s.incl y)) := rfl

theorem summand_incl (y : N) :
    t.incl ((E.summand s t model commute hs ht).vector y) = E.vector (s.incl y) :=
  E.toBalancedExtension.summand_incl s t model commute y

theorem summand_retr (x : M) :
    (E.summand s t model commute hs ht).vector (s.retr x) = t.retr (E.vector x) :=
  E.toBalancedExtension.summand_retr s t model commute x

end GradedExtension
end HomDescent
