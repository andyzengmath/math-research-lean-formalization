module

public import GlobalResolutions.ObjectEdgeTransport
public import GlobalResolutions.TransportEstimate

@[expose] public section

/-!
# The actual edge series on affine subintervals

Restriction pulls the one-form back with its signed speed. Evaluating
the object series from a to b gives forward transport up to a times the
inverse at b. The formula also covers reversed and collapsed intervals.
-/

open Set
open GlobalResolutions.Cohesive
open scoped ContDiff

noncomputable section

namespace GlobalResolutions.Kernel.Twist

variable {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (m : Fin 0 → ℤ) (f : Components (Input 0) E A 0) (x : E)

/-- Pull back every relative form along `t ↦ a + t * (b - a)`, at fixed
external parameter. Each tangent is multiplied by the signed speed. -/
def subinterval (a b : ℝ) : Components (Input 0) E A 0 :=
  fun i d z =>
    (f i d (z.1, fun _ => a + z.2 0 * (b - a))).compContinuousLinearMap
      ((b - a) • ContinuousLinearMap.id ℝ (Times 1))

theorem subinterval_apply (a b : ℝ) (i : Input 0) (d : Fin 2) (t : Times 1)
    (v : Fin d.val → Times 1) :
    subinterval f a b i d (x, t) v =
      (b - a) ^ d.val • f i d (x, fun _ => a + t 0 * (b - a)) v := by
  change (f i d _ (fun j => (b - a) • v j)) = _
  rw [ContinuousAlternatingMap.map_smul_univ]
  simp

@[simp] theorem subinterval_full : subinterval f 0 1 = f := by
  funext i d z
  apply ContinuousAlternatingMap.ext
  intro v
  have ht : (fun _ : Fin 1 => z.2 0) = z.2 := funext fun i => by rw [Fin.eq_zero i]
  rw [show z = (z.1,z.2) from rfl, subinterval_apply]
  simp [ht]

theorem edgeCoefficient_subinterval (a b : ℝ) :
    edgeCoefficient (subinterval f a b) x = intervalCoefficient (edgeCoefficient f x) a b := by
  funext t
  rw [edgeCoefficient, subinterval_apply]
  simp [edgeCoefficient, intervalCoefficient]

variable [CompleteSpace A] {a b c : ℝ} {U : ℝ → A}
    (hK : ContinuousOn (edgeCoefficient f x) (Icc 0 1))

include hK

/-- The transport equation on the reparameterized edge identifies both
vertex factors, including the factor at a nonzero initial point. -/
theorem objectValue_subinterval (hU : TransportOn (Icc 0 1) (edgeCoefficient f x) U)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    objectValue m (subinterval f a b) x = U a * Ring.inverse (U b) := by
  have hk := intervalCoefficient_continuous hK ha hb
  have hu := hU.interval ha hb
  rw [← edgeCoefficient_subinterval] at hk hu
  rw [objectValue_edge_inverse m _ _ hk hu, one_mul, add_sub_cancel,
    Ring.inverse_mul (Or.inl (hU.invertible b hb)), Ring.inverse_inverse (hU.invertible a ha)]

/-- Multiplication uses the front segment on the left, with the common
endpoint in the middle. No ordering of the three points is needed. -/
theorem objectValue_subinterval_mul (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) :
    objectValue m (subinterval f a b) x * objectValue m (subinterval f b c) x =
      objectValue m (subinterval f a c) x := by
  obtain ⟨U, hU⟩ := exists_transport (left_mem_Icc.mpr zero_le_one) hK
  rw [objectValue_subinterval m f x hK hU ha hb, objectValue_subinterval m f x hK hU hb hc,
    objectValue_subinterval m f x hK hU ha hc, mul_assoc,
    Ring.inverse_mul_cancel_left _ _ (hU.invertible _ hb)]

theorem objectValue_subinterval_self (ha : a ∈ Icc (0 : ℝ) 1) :
    objectValue m (subinterval f a a) x = 1 := by
  obtain ⟨U, hU⟩ := exists_transport (left_mem_Icc.mpr zero_le_one) hK
  rw [objectValue_subinterval m f x hK hU ha ha, Ring.mul_inverse_cancel _ (hU.invertible _ ha)]

/-- Inverse transport from the moving endpoint back to zero has a right
multiplication equation. The series gives a solution even at the endpoints. -/
theorem objectValue_edge_equation :
    let R := fun t => objectValue m (subinterval f 0 t) x
    R 0 = 1 ∧ R 1 = objectValue m f x ∧
      ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt R (R t * edgeCoefficient f x t) (Icc 0 1) t := by
  intro R
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  refine ⟨objectValue_subinterval_self m f x hK h0, by simp [R], ?_⟩
  obtain ⟨U, hU⟩ := exists_transport h0 hK
  have he : EqOn R (fun t => Ring.inverse (U t)) (Icc 0 1) := by
    intro t ht
    dsimp only [R]
    rw [objectValue_subinterval m f x hK hU h0 ht, hU.initial, one_mul]
  intro t ht
  rw [he ht]
  exact (hU.inverse_deriv ht).congr (fun _ hs => he hs) (he ht)

/-- The forward equation along the reversed path has terminal value the
original object edge. -/
theorem objectValue_reversed_transport :
    ∃ H, H 0 = 1 ∧ H 1 = objectValue m f x ∧
      ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (edgeCoefficient f x (1 - t) * H t)
        (Icc 0 1) t := by
  obtain ⟨U, hU⟩ := exists_transport (left_mem_Icc.mpr zero_le_one) hK
  refine ⟨fun t => U (1 - t) * Ring.inverse (U 1), hU.reverse.initial, ?_, ?_⟩
  · simp only [objectValue_edge_inverse m f x hK hU, sub_self, hU.initial, one_mul]
  · intro t ht
    simpa only [neg_mul, neg_neg] using hU.reverse.equation t ht

omit hK in
/-- The uniform quadratic remainder of the actual restricted edge series. -/
theorem objectValue_subinterval_bound (h : ContDiffOn ℝ 1 (edgeCoefficient f x) (Icc 0 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
      ‖objectValue m (subinterval f a b) x - (1 + (b - a) • edgeCoefficient f x a)‖ ≤
        C * |b - a| ^ 2 := by
  obtain ⟨U, hU⟩ := exists_transport (left_mem_Icc.mpr zero_le_one) h.continuousOn
  obtain ⟨C, hC, bound⟩ := hU.interval_bound h
  refine ⟨C, hC, fun a b ha hb => ?_⟩
  rw [objectValue_subinterval m f x h.continuousOn hU ha hb]
  exact bound a b ha hb

end GlobalResolutions.Kernel.Twist
