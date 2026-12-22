module

public import HomDescent.RegroupGrade
public import HomDescent.ScaleTensor
public import HomDescent.SmoothLift

/-!
# Finite free coordinates on the smooth tensor

The scalar coordinate pairings extend to the smooth tensor by its universal
property. Expanding in the coordinate vectors gives the inverse. The closed
span grading then amounts to placing each coefficient in the grade shifted
by the degree of its generator.
-/

@[expose] public section

noncomputable section
namespace HomDescent.FormScale

variable {A : Type} [Ring A] [Algebra ℂ A] [UniformSpace A] [T2Space A]
  {D : Curved.Coefficients A} {b N : ℕ} (F : FormScale D b N)

include F in
/-- Each nonnegative smooth grade is the fixed subspace of its projection. -/
theorem smooth_grade_closed (i : ℤ) : IsClosed (D.grade i : Set A) := by
  by_cases hi : i < 0
  · rw [F.outside i (Or.inl hi), Submodule.bot_coe]
    exact isClosed_singleton
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, i = (q : ℤ) :=
    ⟨i.toNat, (Int.toNat_of_nonneg (le_of_not_gt hi)).symm⟩
  have eq : (D.grade q : Set A) = {a | F.part q a = a} := by
    ext a
    change a ∈ D.grade q ↔ F.part q a = a
    constructor
    · intro ha
      rw [F.pure q _ a ha, ite_eq_left rfl]
    · intro ha
      rw [← ha]
      exact F.mem q a
  rw [eq]
  exact isClosed_eq (F.part q).continuous continuous_id

variable [IsUniformAddGroup A] [CompleteSpace A] [PolynormableSpace ℂ A]
  (ht : F.Defining) (ι : Type) [Fintype ι]

include ht in
theorem exists_finiteCoordinate (i : ι) :
    ∃ T : F.Smooth (ι → ℂ) →L[ℂ] A,
      ∀ a v, T (F.pureTensor (ι → ℂ) a v) = v i • a := by
  let f : A →ₗ[ℂ] (ι → ℂ) →ₗ[ℂ] A :=
    LinearMap.mk₂ ℂ (fun (a : A) (v : ι → ℂ) ↦ v i • a)
      (fun a c v ↦ smul_add (v i) a c)
      (fun z a v ↦ smul_comm (v i) z a)
      (fun a v w ↦ add_smul (v i) (w i) a)
      (fun z a v ↦ mul_smul z (v i) a)
  have cont : Continuous fun p : A × (ι → ℂ) ↦ f p.1 p.2 := by
    change Continuous fun p : A × (ι → ℂ) ↦ p.2 i • p.1
    exact ((continuous_apply i).comp continuous_snd).smul continuous_fst
  exact ((F.projections (ι → ℂ) ht).lift f cont).exists

/-- Extend the coordinate pairings from elementary tensors. -/
def finiteTensorMap : F.Smooth (ι → ℂ) →L[ℂ] (ι → A) :=
  ContinuousLinearMap.pi fun i ↦ (F.exists_finiteCoordinate ht ι i).choose

theorem finiteTensorMap_pure (a : A) (v : ι → ℂ) :
    F.finiteTensorMap ht ι (F.pureTensor (ι → ℂ) a v) = fun i ↦ v i • a :=
  funext fun i ↦ (F.exists_finiteCoordinate ht ι i).choose_spec a v

theorem finiteTensorMap_sum [DecidableEq ι] (x : ι → A) :
    F.finiteTensorMap ht ι (∑ i, F.pureTensor (ι → ℂ) (x i) (Pi.single i 1)) = x := by
  rw [map_sum]
  funext i
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp only [F.finiteTensorMap_pure, Pi.single_eq_same, one_smul]
  · intro j _ hj
    simp only [F.finiteTensorMap_pure, Pi.single_eq_of_ne hj.symm, zero_smul]

/-- Evaluation of the curried pure-tensor map at a fixed fiber vector. -/
def finiteTensorInsert (v : ι → ℂ) : A →L[ℂ] F.Smooth (ι → ℂ) :=
  (ContinuousLinearMap.applyₗ (F.Smooth (ι → ℂ)) (RingHom.id ℂ) v).comp
    (F.projections (ι → ℂ) ht).tmul

omit [T2Space A] [IsUniformAddGroup A] [CompleteSpace A] [PolynormableSpace ℂ A] in
theorem finiteTensorInsert_apply (v : ι → ℂ) (a : A) :
    F.finiteTensorInsert ht ι v a = F.pureTensor (ι → ℂ) a v := rfl

/-- The smooth tensor with a finite coordinate space is the product of
one copy of the smooth algebra for each generator. -/
def finiteTensorEquiv : F.Smooth (ι → ℂ) ≃L[ℂ] (ι → A) := by
  classical
  let g : (ι → A) →L[ℂ] F.Smooth (ι → ℂ) :=
    ∑ i : ι, (F.finiteTensorInsert ht ι (Pi.single i 1)).comp (ContinuousLinearMap.proj i)
  have hg (x : ι → A) : g x = ∑ i, F.pureTensor (ι → ℂ) (x i) (Pi.single i 1) := by
    simp only [g, sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      F.finiteTensorInsert_apply]
  refine ContinuousLinearEquiv.ofContinuousLinearMap (F.finiteTensorMap ht ι) g ?_ ?_
  · apply ContinuousLinearMap.ext
    intro x
    rw [ContinuousLinearMap.comp_apply, hg, F.finiteTensorMap_sum, ContinuousLinearMap.id_apply]
  · apply ContinuousLinearMap.ext_on (F.pure_dense (ι → ℂ))
    rintro _ ⟨⟨a, v⟩, rfl⟩
    change g (F.finiteTensorMap ht ι (F.pureTensor (ι → ℂ) a v)) = F.pureTensor (ι → ℂ) a v
    rw [F.finiteTensorMap_pure, hg]
    have term (i : ι) : F.pureTensor (ι → ℂ) (v i • a) (Pi.single i 1) =
        F.pureTensor (ι → ℂ) a (Pi.single i (v i)) := by
      rw [map_smul, LinearMap.smul_apply, ← map_smul, ← Pi.single_smul', smul_eq_mul, mul_one]
    simp_rw [term]
    rw [← map_sum, Finset.univ_sum_single]

theorem finiteTensorEquiv_pure (a : A) (v : ι → ℂ) :
    F.finiteTensorEquiv ht ι (F.pureTensor (ι → ℂ) a v) = fun i ↦ v i • a :=
  F.finiteTensorMap_pure ht ι a v

theorem finiteTensorEquiv_symm_apply [DecidableEq ι] (x : ι → A) :
    (F.finiteTensorEquiv ht ι).symm x = ∑ i, F.pureTensor (ι → ℂ) (x i) (Pi.single i 1) := by
  apply (F.finiteTensorEquiv ht ι).injective
  rw [(F.finiteTensorEquiv ht ι).apply_symm_apply]
  exact (F.finiteTensorMap_sum ht ι x).symm

/-- Each individual coordinate gives a pure tensor of the required total
degree. Conversely the coordinate conditions are closed and hold on generators. -/
theorem finiteTensorEquiv_grade (degree : ι → ℤ) (r : ℤ) (x : F.Smooth (ι → ℂ)) :
    (∀ i, F.finiteTensorEquiv ht ι x i ∈ D.grade (r - degree i)) ↔
      x ∈ (Submodule.span ℂ {z : F.Smooth (ι → ℂ) |
        ∃ q j : ℤ, q + j = r ∧ ∃ a ∈ D.grade q,
          ∃ v ∈ Fibers.byDegree (fun _ : ι ↦ ℂ) degree j,
            z = F.pureTensor (ι → ℂ) a v}).topologicalClosure := by
  classical
  constructor
  · intro hx
    let e := F.finiteTensorEquiv ht ι
    have expand : x = ∑ i, F.pureTensor (ι → ℂ) (e x i) (Pi.single i 1) :=
      (e.symm_apply_apply x).symm.trans (F.finiteTensorEquiv_symm_apply ht ι (e x))
    rw [expand]
    apply Submodule.le_topologicalClosure
    apply Submodule.sum_mem
    intro i _
    refine Submodule.subset_span ⟨r - degree i, degree i, sub_add_cancel _ _, e x i, hx i,
      Pi.single i 1, ?_, rfl⟩
    intro j hj
    exact Pi.single_eq_of_ne (fun h : j = i ↦ hj (congrArg degree h)) _
  · intro hx i
    let p : F.Smooth (ι → ℂ) →L[ℂ] A :=
      (ContinuousLinearMap.proj i).comp (F.finiteTensorEquiv ht ι).toContinuousLinearMap
    let U := (D.grade (r - degree i)).comap p.toLinearMap
    have closed : IsClosed (U : Set (F.Smooth (ι → ℂ))) :=
      (F.smooth_grade_closed _).preimage p.continuous
    refine Submodule.topologicalClosure_minimal _ ?_ closed hx
    apply Submodule.span_le.mpr
    rintro _ ⟨q, j, hqj, a, ha, v, hv, rfl⟩
    change F.finiteTensorEquiv ht ι (F.pureTensor (ι → ℂ) a v) i ∈ D.grade (r - degree i)
    simp only [F.finiteTensorEquiv_pure]
    by_cases h : degree i = j
    · rw [h, ← hqj, add_sub_cancel_right]
      exact (D.grade q).smul_mem _ ha
    · rw [hv i h, zero_smul]
      exact Submodule.zero_mem _

end HomDescent.FormScale
