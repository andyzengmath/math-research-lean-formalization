module

public import GlobalResolutions.PolynomialFaces

@[expose] public section

/-!
# Polynomial forms in affine simplex coordinates

Dropping coordinate zero identifies the affine span of the standard simplex
with a real coordinate space. The missing coordinate is one minus the sum
of the others at points, and minus their sum on tangent vectors. These two
formulas give mutually inverse changes of coordinates for polynomial forms.
-/

noncomputable section

namespace GlobalResolutions.Poly

/-- Substitution of a polynomial map into a polynomial coefficient. -/
theorem IsPoly.comp {ι κ V : Type} [AddCommGroup V] [Module ℝ V]
    {f : (ι → ℝ) → V} {g : (κ → ℝ) → ι → ℝ} (hf : IsPoly f) (hg : IsPoly g) :
    IsPoly (fun x => f (g x)) := by
  induction hf with
  | const v => exact .const v
  | add _ _ ih ik => exact ih.add ik
  | coord _ i ih => exact (hg.map (LinearMap.proj i)).smul ih

variable {n p : ℕ}

/-- The independent coordinates of a point or tangent vector. -/
def dropZero (n : ℕ) : (Fin (n + 1) → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ

@[simp] theorem dropZero_apply (x : Fin (n + 1) → ℝ) (i : Fin n) :
    dropZero n x i = x i.succ := rfl

/-- Restore coordinate zero so that the sum of a tangent vector is zero. -/
def insertTangent (n : ℕ) : (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  let coord : Fin n → (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj
  ContinuousLinearMap.pi (Fin.cons (-(∑ i, coord i)) coord)

@[simp] theorem insertTangent_zero (v : Fin n → ℝ) :
    insertTangent n v 0 = -(∑ i, v i) := by
  simp [insertTangent, sum_apply]

@[simp] theorem insertTangent_succ (v : Fin n → ℝ) (i : Fin n) :
    insertTangent n v i.succ = v i := by
  simp [insertTangent]

/-- Restore coordinate zero so that the sum of a point is one. -/
def insertPoint (x : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  insertTangent n x + Pi.single 0 1

@[simp] theorem insertPoint_zero (x : Fin n → ℝ) :
    insertPoint x 0 = 1 - ∑ i, x i := by
  simp [insertPoint, sub_eq_add_neg, add_comm]

@[simp] theorem insertPoint_succ (x : Fin n → ℝ) (i : Fin n) :
    insertPoint x i.succ = x i := by
  simp [insertPoint]

theorem insertPoint_mem (x : Fin n → ℝ) : Point Finset.univ (insertPoint x) := by
  simp [Point, Fin.sum_univ_succ]

theorem insertTangent_mem (v : Fin n → ℝ) : Tangent Finset.univ (insertTangent n v) := by
  simp [Tangent, Fin.sum_univ_succ]

@[simp] theorem dropZero_insertPoint (x : Fin n → ℝ) : dropZero n (insertPoint x) = x :=
  funext (insertPoint_succ x)

@[simp] theorem dropZero_insertTangent (v : Fin n → ℝ) :
    dropZero n (insertTangent n v) = v :=
  funext (insertTangent_succ v)

private theorem eq_of_sum_of_dropZero {x y : Fin (n + 1) → ℝ}
    (hs : ∑ i, x i = ∑ i, y i) (he : dropZero n x = dropZero n y) : x = y := by
  have ht (i : Fin n) : x i.succ = y i.succ := congrFun he i
  funext i
  cases i using Fin.cases with
  | zero =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hs
    simp only [ht] at hs
    exact add_right_cancel hs
  | succ j => exact ht j

theorem insertPoint_dropZero {x : Fin (n + 1) → ℝ} (hx : Point Finset.univ x) :
    insertPoint (dropZero n x) = x :=
  eq_of_sum_of_dropZero ((insertPoint_mem _).1.trans hx.1.symm) (dropZero_insertPoint _)

theorem insertTangent_dropZero {v : Fin (n + 1) → ℝ} (hv : Tangent Finset.univ v) :
    insertTangent n (dropZero n v) = v :=
  eq_of_sum_of_dropZero ((insertTangent_mem _).1.trans hv.1.symm) (dropZero_insertTangent _)

theorem insertPoint_hasFDerivAt (x : Fin n → ℝ) :
    HasFDerivAt insertPoint (insertTangent n) x :=
  (insertTangent n).hasFDerivAt.add_const (Pi.single 0 1)

theorem insertPoint_poly (n : ℕ) : IsPoly (insertPoint (n := n)) :=
  (IsPoly.linear (insertTangent n).toLinearMap).add (IsPoly.const (Pi.single 0 1))

/-- The coordinate pullback descends because each lifted tuple is tangent. -/
def chartLinear (n p : ℕ) :
    Form (Finset.univ : Finset (Fin (n + 1))) p →ₗ[ℝ] Ambient (Fin n) p :=
  let pull : Ambient (Fin (n + 1)) p →ₗ[ℝ] Ambient (Fin n) p :=
    { toFun := fun α =>
        ⟨fun x => (α.val (insertPoint x)).compContinuousLinearMap (insertTangent n),
          ((Ambient.poly α).comp (insertPoint_poly n)).map
            (ContinuousAlternatingMap.compContinuousLinearMapₗ (insertTangent n))⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have h : faceKernel (ι := Fin (n + 1)) Finset.univ p ≤ LinearMap.ker pull := by
    intro α hα
    change Vanishes Finset.univ α.val at hα
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    funext x
    apply ContinuousAlternatingMap.ext
    intro v
    exact hα _ (insertPoint_mem x) _ (fun i => insertTangent_mem (v i))
  Submodule.liftQ (R := ℝ) (M := Ambient (Fin (n + 1)) p) (R₂ := ℝ)
    (M₂ := Ambient (Fin n) p) (τ₁₂ := RingHom.id ℝ) (faceKernel Finset.univ p) pull h

/-- Polynomial forms on the full affine simplex in its n independent coordinates. -/
def chartEquiv (n p : ℕ) :
    Form (Finset.univ : Finset (Fin (n + 1))) p ≃ₗ[ℝ] Ambient (Fin n) p where
  toLinearMap := chartLinear n p
  invFun α := trace Finset.univ p (Ambient.pull (dropZero n) α)
  left_inv α := by
    obtain ⟨α, rfl⟩ := trace_surjective _ _ α
    apply (trace_eq_iff _ _ _).mpr
    intro x hx v hv
    change α.val (insertPoint (dropZero n x)) (insertTangent n ∘ dropZero n ∘ v) = α.val x v
    rw [insertPoint_dropZero hx]
    exact congrArg (α.val x) (funext fun i => insertTangent_dropZero (hv i))
  right_inv α := by
    apply Subtype.ext
    funext x
    apply ContinuousAlternatingMap.ext
    intro v
    change α.val (dropZero n (insertPoint x)) (dropZero n ∘ insertTangent n ∘ v) = α.val x v
    rw [dropZero_insertPoint]
    exact congrArg (α.val x) (funext fun i => dropZero_insertTangent (v i))

theorem chartEquiv_trace_apply (α : Ambient (Fin (n + 1)) p) (x : Fin n → ℝ)
    (v : Fin p → Fin n → ℝ) :
    (chartEquiv n p (trace Finset.univ p α)).val x v =
      α.val (insertPoint x) (insertTangent n ∘ v) := rfl

@[simp] theorem chartEquiv_symm_apply (α : Ambient (Fin n) p) :
    (chartEquiv n p).symm α = trace Finset.univ p (Ambient.pull (dropZero n) α) := rfl

end GlobalResolutions.Poly
