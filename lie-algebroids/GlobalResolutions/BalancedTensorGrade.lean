module

public import GlobalResolutions.BalancedTensor

@[expose] public section

/-!
# Total degree on the balanced extension

Each degree selector respects the full balancing relation. It fixes its
own summand and kills all the others. The pure tensors span, even when
infinitely many pairs of degrees contribute to the same summand.
-/

open scoped TensorProduct

noncomputable section

namespace GlobalResolutions.Kernel.Balanced

variable {A B M : Type*}
  [Ring A] [Algebra ℝ A] [Ring B] [Algebra ℝ B] [AddCommGroup M] [Module ℝ M]
  {α : RingGrade A} {β : RingGrade B}
  (V : Right α M) (f : ScalarMap α β)

/-- The span in the quotient of homogeneous tensors of total degree n. -/
def totalPart (n : ℤ) : Submodule ℝ (Extension V f) :=
  Submodule.span ℝ {z | ∃ (i j : ℤ) (x : M) (b : B),
    x ∈ V.grade.part i ∧ b ∈ β.grade.part j ∧ i + j = n ∧ z = gen V f x b}

private def selectDegree (n : ℤ) : M →ₗ[ℝ] B →ₗ[ℝ] Extension V f :=
  V.grade.liftPieces fun i =>
    (β.grade.liftPieces fun j => if i + j = n then (gen V f).flip else 0).flip

private theorem selectDegree_of_mem (n : ℤ) {i j : ℤ} {x : M} {b : B}
    (hx : x ∈ V.grade.part i) (hb : b ∈ β.grade.part j) :
    selectDegree V f n x b = if i + j = n then gen V f x b else 0 := by
  rw [selectDegree, V.grade.liftPieces_of_mem _ hx, LinearMap.flip_apply,
    β.grade.liftPieces_of_mem _ hb]
  split <;> rfl

private theorem selectDegree_balance (n : ℤ) (x : M) (a : A) (b : B) :
    selectDegree V f n (V.act x a) b = selectDegree V f n x (f.hom a * b) := by
  induction x using V.grade.induction with
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
  | hom i x hx =>
    induction a using α.grade.induction with
    | add u v hu hv => simp only [map_add, LinearMap.add_apply, add_mul, hu, hv]
    | hom j a ha =>
      induction b using β.grade.induction with
      | add u v hu hv => simp only [mul_add, map_add, hu, hv]
      | hom k b hb =>
        rw [selectDegree_of_mem V f n (V.act_mem hx ha) hb,
          selectDegree_of_mem V f n hx (β.mul_mem (f.preserves ha) hb),
          add_assoc, balance]

private def degreeProjection (n : ℤ) : Extension V f →ₗ[ℝ] Extension V f :=
  lift V f (selectDegree V f n) (selectDegree_balance V f n)

private theorem degreeProjection_part (n : ℤ) {k : ℤ} {z : Extension V f}
    (hz : z ∈ totalPart V f k) :
    degreeProjection V f n z = if k = n then z else 0 := by
  induction hz using Submodule.span_induction with
  | mem z h =>
    obtain ⟨i, j, x, b, hx, hb, rfl, rfl⟩ := h
    rw [degreeProjection, lift_gen, selectDegree_of_mem V f n hx hb]
  | zero => simp
  | add u v _ _ hu hv =>
    rw [map_add, hu, hv]
    split <;> simp
  | smul a u _ hu =>
    rw [map_smul, hu]
    split <;> simp

private theorem independent : iSupIndep (totalPart V f) := by
  refine iSupIndep_def.mpr fun n => Submodule.disjoint_def.mpr ?_
  have hk : (⨆ j, ⨆ (_ : j ≠ n), totalPart V f j) ≤ LinearMap.ker (degreeProjection V f n) := by
    refine iSup_le fun j => iSup_le fun hj => ?_
    intro z hz
    exact LinearMap.mem_ker.mpr ((degreeProjection_part V f n hz).trans (ite_eq_right hj))
  intro z hz h
  have hfix := (degreeProjection_part V f n hz).trans (ite_eq_left rfl)
  exact hfix.symm.trans (LinearMap.mem_ker.mp (hk h))

theorem total_internal : DirectSum.IsInternal (totalPart V f) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (independent V f)
    (Submodule.eq_top_iff'.mpr ?_)
  intro z
  induction z using gen_induction V f with
  | add u v hu hv => exact Submodule.add_mem _ hu hv
  | one x b =>
    induction x using V.grade.induction with
    | add u v hu hv =>
      rw [map_add, LinearMap.add_apply]
      exact Submodule.add_mem _ hu hv
    | hom i x hx =>
      induction b using β.grade.induction with
      | add u v hu hv =>
        rw [map_add]
        exact Submodule.add_mem _ hu hv
      | hom j b hb =>
        exact Submodule.mem_iSup_of_mem (i + j)
          (Submodule.subset_span ⟨i, j, x, b, hx, hb, rfl, rfl⟩)

/-- The integer grading of the balanced extension. -/
def totalGrade : Grading (Extension V f) where
  part := totalPart V f
  decomp := (total_internal V f).chooseDecomposition

theorem gen_mem {i j : ℤ} {x : M} {b : B}
    (hx : x ∈ V.grade.part i) (hb : b ∈ β.grade.part j) :
    gen V f x b ∈ (totalGrade V f).part (i + j) :=
  Submodule.subset_span ⟨i, j, x, b, hx, hb, rfl, rfl⟩

/-- Test a property in a fixed total degree on pure generators and sums.
Scalar multiples can be absorbed into the first tensor factor. -/
@[elab_as_elim]
theorem grade_induction {n : ℤ} {P : Extension V f → Prop} {z : Extension V f}
    (hz : z ∈ (totalGrade V f).part n)
    (one : ∀ (i j : ℤ) (x : M) (b : B), x ∈ V.grade.part i → b ∈ β.grade.part j →
      i + j = n → P (gen V f x b))
    (add : ∀ u v, P u → P v → P (u + v)) : P z := by
  change z ∈ totalPart V f n at hz
  suffices h : ∀ r : ℝ, P (r • z) by simpa only [one_smul] using h 1
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, j, x, b, hx, hb, h, rfl⟩ := hy
    intro r
    simpa only [map_smul, LinearMap.smul_apply] using
      one i j (r • x) b ((V.grade.part i).smul_mem r hx) hb h
  | zero =>
    intro r
    simpa only [smul_zero, map_zero, LinearMap.zero_apply] using
      one 0 n 0 0 (zero_mem _) (zero_mem _) (zero_add n)
  | add u v _ _ hu hv =>
    intro r
    rw [smul_add]
    exact add _ _ (hu r) (hv r)
  | smul a u _ hu =>
    intro r
    rw [smul_smul]
    exact hu _

end GlobalResolutions.Kernel.Balanced
