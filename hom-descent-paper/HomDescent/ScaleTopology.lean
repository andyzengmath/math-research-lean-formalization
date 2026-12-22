module

public import HomDescent.ScaleTensor

/-!
# The original seminorms and the shifted coefficient readings

The unshifted seminorm of any homogeneous component is controlled by a
shifted product norm. The shifted projections are continuous in the original
topology. On a single component, inclusion and projection identify the two
separated completions isometrically, even for a seminorm with kernel.
-/

@[expose] public section

noncomputable section
namespace HomDescent.FormScale

universe u

variable {A : Type u} [Ring A] [Algebra ℂ A] [TopologicalSpace A]
  {D : Curved.Coefficients A} {b N : ℕ} (F : FormScale D b N)

theorem raw_le_read (q : Fin (N + 1)) (r : ℕ) (x : A) :
    F.p q.val r (F.part q.val x) ≤ ‖F.read r x‖ := by
  refine le_trans ?_ (norm_le_pi_norm (F.read r x) q)
  rw [F.read_apply, F.fiber_norm]
  exact F.mono q.val (show r ≤ F.index r q.val from Nat.le_add_left r _) _

/-- The shifted readings define the topology of the original graded seminorms. -/
theorem defining_of_withSeminorms
    (h : WithSeminorms (fun z : Fin (N + 1) × ℕ ↦
      (F.p z.1.val z.2).comp (F.part z.1.val).toLinearMap)) : F.Defining := by
  let _ := h.isTopologicalAddGroup
  unfold Defining
  refine h.congr ?_ ?_
  · intro n
    obtain ⟨s, c, _, hc⟩ := Seminorm.bound_of_continuous h
      ((normSeminorm ℂ (F.V n)).comp (F.read n)) (F.proj n).continuous.norm
    exact ⟨s, c, fun x ↦ hc x⟩
  · rintro ⟨q, r⟩
    refine ⟨{r}, 1, ?_⟩
    rw [Finset.sup_singleton, one_smul]
    exact fun x ↦ F.raw_le_read q r x

/-- Complete the homogeneous subspace for the restriction of its own seminorm. -/
def gradeFiber (q r : ℕ) : DenseReading (D.grade q) :=
  DenseReading.ofSeminorm ((F.p q r).comp (D.grade q).subtype)

theorem gradeFiber_norm (q r : ℕ) (x : D.grade q) :
    ‖(F.gradeFiber q r).read x‖ = F.p q r x.val :=
  DenseReading.norm_read _ _

/-- Projection with codomain the actual homogeneous subspace. -/
def gradePart (q : ℕ) : A →ₗ[ℂ] D.grade q :=
  LinearMap.codRestrict (D.grade q) (F.part q).toLinearMap (F.mem q)

theorem gradePart_val (q : ℕ) (x : A) : (F.gradePart q x).val = F.part q x := rfl

theorem gradePart_self (q : ℕ) (x : D.grade q) : F.gradePart q x.val = x := by
  apply Subtype.ext
  rw [F.gradePart_val, F.pure _ _ _ x.property, ite_eq_left rfl]

theorem fiber_norm_subtype (q r : ℕ) (x : D.grade q) :
    ‖(F.fiber q r).read x.val‖ = ‖(F.gradeFiber q r).read x‖ := by
  rw [F.fiber_norm, F.gradeFiber_norm, F.pure _ _ _ x.property, ite_eq_left rfl]

/-- Extend inclusion of the homogeneous subspace. -/
def fiberIncl (q r : ℕ) : (F.gradeFiber q r).E →L[ℂ] (F.fiber q r).E :=
  (F.gradeFiber q r).extend ((F.fiber q r).read.comp (D.grade q).subtype) ⟨1, fun x ↦ by
    rw [one_mul]
    exact (F.fiber_norm_subtype q r x).le⟩

theorem fiberIncl_read (q r : ℕ) (x : D.grade q) :
    F.fiberIncl q r ((F.gradeFiber q r).read x) = (F.fiber q r).read x.val := by
  unfold fiberIncl
  rw [DenseReading.extend_read]
  rfl

/-- Extend the degree projection from the total algebra. -/
def fiberProj (q r : ℕ) : (F.fiber q r).E →L[ℂ] (F.gradeFiber q r).E :=
  (F.fiber q r).extend ((F.gradeFiber q r).read.comp (F.gradePart q)) ⟨1, fun x ↦ by
    rw [one_mul, F.fiber_norm]
    exact (F.gradeFiber_norm q r (F.gradePart q x)).le⟩

theorem fiberProj_read (q r : ℕ) (x : A) :
    F.fiberProj q r ((F.fiber q r).read x) = (F.gradeFiber q r).read (F.gradePart q x) := by
  unfold fiberProj
  rw [DenseReading.extend_read]
  rfl

/-- The completion of the grade and the completion for the pulled-back
seminorm on the total algebra are canonically linearly isometric. -/
def fiberEquiv (q r : ℕ) : (F.gradeFiber q r).E ≃ₗᵢ[ℂ] (F.fiber q r).E := by
  have right : (F.fiberIncl q r).comp (F.fiberProj q r) = ContinuousLinearMap.id ℂ _ := by
    apply (F.fiber q r).ext_read
    intro a
    rw [ContinuousLinearMap.comp_apply, F.fiberProj_read, F.fiberIncl_read, F.gradePart_val,
      F.fiber_part, ite_eq_left rfl, ContinuousLinearMap.id_apply]
  have left : (F.fiberProj q r).comp (F.fiberIncl q r) = ContinuousLinearMap.id ℂ _ := by
    apply (F.gradeFiber q r).ext_read
    intro x
    rw [ContinuousLinearMap.comp_apply, F.fiberIncl_read, F.fiberProj_read, F.gradePart_self,
      ContinuousLinearMap.id_apply]
  let e := ContinuousLinearEquiv.ofContinuousLinearMap (F.fiberIncl q r) (F.fiberProj q r)
    right left
  refine ⟨e.toLinearEquiv, fun x ↦ ?_⟩
  change ‖F.fiberIncl q r x‖ = ‖x‖
  refine (F.gradeFiber q r).dense.induction_on x
    (isClosed_eq (F.fiberIncl q r).continuous.norm continuous_norm) ?_
  intro a
  rw [F.fiberIncl_read, F.fiber_norm_subtype]

theorem fiberEquiv_read (q r : ℕ) (x : D.grade q) :
    F.fiberEquiv q r ((F.gradeFiber q r).read x) = (F.fiber q r).read x.val :=
  F.fiberIncl_read q r x

theorem fiberEquiv_symm_read (q r : ℕ) (x : A) :
    (F.fiberEquiv q r).symm ((F.fiber q r).read x) =
      (F.gradeFiber q r).read (F.gradePart q x) :=
  F.fiberProj_read q r x

end HomDescent.FormScale
