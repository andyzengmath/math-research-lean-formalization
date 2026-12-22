module

public import HomDescent.BalancedConnection

/-!
# Independence of the completed realization

Two realizations of balanced scalar extension for one smooth module have
a unique continuous identification on projected vectors. The identification
respects the grading, coefficient action and induced differential.
-/

@[expose] public section

noncomputable section
namespace HomDescent.BalancedConnectionData

universe w

variable {A K : Type*} [Ring A] [Algebra ℂ A] [TopologicalSpace A]
  [Ring K] [Algebra ℂ K] [TopologicalSpace K]
  {D : Curved.Coefficients A} {D' : Curved.Coefficients K}
  {p : CoefficientProjection D D'}
  {M : Type*} [AddCommGroup M] [Module ℂ M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousConstSMul ℂ M]
  {L J : Type w}
  [AddCommGroup L] [Module ℂ L] [TopologicalSpace L]
  [IsTopologicalAddGroup L] [ContinuousConstSMul ℂ L]
  [AddCommGroup J] [Module ℂ J] [TopologicalSpace J]
  [IsTopologicalAddGroup J] [ContinuousConstSMul ℂ J]
  {X : Curved.Connection D M} {Y : Curved.Representation D' L} {Z : Curved.Representation D' J}
  (E : BalancedConnectionData p X Y) (F : BalancedConnectionData p X Z)

/-- Extend the identity on the common smooth module. -/
def identify : E.connection.hom F.connection 0 :=
  E.gradedExtension.extend F.gradedExtension p.grade (n := 0)
    ⟨ContinuousLinearMap.id ℂ M, X.id_mem⟩

theorem identify_vector (x : M) : (E.identify F).val (E.vector x) = F.vector x :=
  E.gradedExtension.extend_vector F.gradedExtension p.grade (n := 0)
    ⟨ContinuousLinearMap.id ℂ M, X.id_mem⟩ x

theorem identify_tmul (α : K) (x : M) :
    (E.identify F).val (Y.act α (E.vector x)) = Z.act α (F.vector x) := by
  have h := E.gradedExtension.extend_tmul F.gradedExtension p.grade (n := 0)
    ⟨ContinuousLinearMap.id ℂ M, X.id_mem⟩ α x
  rw [Curved.Coefficients.twist, ite_eq_left Even.zero, ContinuousLinearMap.id_apply] at h
  exact h

theorem identify_unique (T : L →L[ℂ] J) (h : ∀ x, T (E.vector x) = F.vector x) :
    T = (E.identify F).val := by
  let _ : T2Space J := F.model.hausdorff
  have dense := E.toBalancedExtension.dense p.dense
  apply ContinuousLinearMap.ext
  exact congrFun (dense.equalizer T.continuous (E.identify F).val.continuous
    (funext fun x ↦ (h x).trans (E.identify_vector F x).symm))

theorem identify_inverse :
    (F.identify E).val.comp (E.identify F).val = ContinuousLinearMap.id ℂ L := by
  apply E.vector_ext
  intro x
  rw [ContinuousLinearMap.comp_apply, E.identify_vector, F.identify_vector,
    ContinuousLinearMap.id_apply]

theorem identify_grade {i : ℤ} {y : L} (h : y ∈ Y.grade i) :
    (E.identify F).val y ∈ Z.grade i := by
  have hy := (E.identify F).property.1 i y h
  rw [add_zero] at hy
  exact hy

/-- In particular this compares the images obtained from two graded presentations. -/
def gradedIso : Curved.GradedIso Y Z where
  e := ContinuousLinearEquiv.ofContinuousLinearMap (E.identify F).val (F.identify E).val
    (F.identify_inverse E) (E.identify_inverse F)
  grade i y := by
    refine ⟨fun hy ↦ E.identify_grade F hy, fun hy ↦ ?_⟩
    have h := F.identify_grade E (i := i) (y := (E.identify F).val y) hy
    have eq : (F.identify E).val ((E.identify F).val y) = y :=
      DFunLike.congr_fun (E.identify_inverse F) y
    rwa [eq] at h
  act a y := by
    have h : (E.identify F).val.comp (Y.act a) = (Z.act a).comp (E.identify F).val := by
      apply E.toBalancedExtension.hom_ext F.model
      intro α x
      have act (γ : K) : Y.act a (Y.act γ (E.vector x)) = Y.act (a * γ) (E.vector x) := by
        rw [map_mul, mul_apply_eq_comp]
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, act, E.identify_tmul,
        E.identify_tmul, map_mul, mul_apply_eq_comp]
    exact DFunLike.congr_fun h y

theorem gradedIso_vector (x : M) : (E.gradedIso F).e (E.vector x) = F.vector x :=
  E.identify_vector F x

theorem gradedIso_chain (z : L) :
    (E.gradedIso F).e (E.connection.d z) = F.connection.d ((E.gradedIso F).e z) := by
  have h : (E.identify F).val.comp E.connection.d =
      F.connection.d.comp (E.identify F).val := by
    let _ : T2Space J := F.model.hausdorff
    have dense := E.toBalancedExtension.dense p.dense
    apply ContinuousLinearMap.ext
    apply congrFun
    apply dense.equalizer (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _)
    funext x
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, E.vector_chain,
      E.identify_vector, F.vector_chain]
  exact DFunLike.congr_fun h z

end HomDescent.BalancedConnectionData
