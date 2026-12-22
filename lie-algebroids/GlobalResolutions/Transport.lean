module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.NoncommRing

@[expose] public section

/-!
# Parallel transport and the intertwining equation

In the bounded-operator setting of Section 6, composition is multiplication in a
real normed algebra. Derivatives are taken within the parameter set so the
arguments also apply at both endpoints of a closed interval.
-/

noncomputable section

namespace GlobalResolutions.Cohesive

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  {s : Set ℝ} {K K₀ U U₀ V D : ℝ → A}

/-- Invertible transport based at time zero for the coefficient `K`. -/
structure TransportOn (s : Set ℝ) (K U : ℝ → A) : Prop where
  initial : U 0 = 1
  invertible : ∀ t ∈ s, IsUnit (U t)
  equation : ∀ t ∈ s, HasDerivWithinAt U (-(K t * U t)) s t

/-- Coefficient remaining after separating the degree-zero transport. -/
def reduced (K K₀ U₀ : ℝ → A) (t : ℝ) : A :=
  Ring.inverse (U₀ t) * (K t - K₀ t) * U₀ t

/-- The failure of the transported map to intertwine `D 0` and `D t`. -/
def defect (D U : ℝ → A) (t : ℝ) : A := D t * U t - U t * D 0

namespace TransportOn

theorem continuousOn (hU : TransportOn s K U) : ContinuousOn U s :=
  fun t ht => (hU.equation t ht).continuousWithinAt

/-- Recombine the degree-zero transport and the positive-degree correction. -/
theorem mul (hU : TransportOn s K₀ U₀) (hV : TransportOn s (reduced K K₀ U₀) V) :
    TransportOn s K (fun t => U₀ t * V t) where
  initial := by rw [hU.initial, hV.initial, one_mul]
  invertible t ht := (hU.invertible t ht).mul (hV.invertible t ht)
  equation t ht := by
    have he : U₀ t * reduced K K₀ U₀ t = (K t - K₀ t) * U₀ t := by
      unfold reduced
      rw [← mul_assoc, Ring.mul_inverse_cancel_left _ _ (hU.invertible t ht)]
    have hd := (hU.equation t ht).fun_mul (hV.equation t ht)
    rw [mul_neg (U₀ t), ← mul_assoc (U₀ t), he] at hd
    convert hd using 1
    noncomm_ring

/-- The time component of the gauge change on a differentiable family. -/
theorem apply_deriv (hU : TransportOn s K U) {t : ℝ} (ht : t ∈ s) {x : ℝ → A} {x' : A}
    (hx : HasDerivWithinAt x x' s t) :
    HasDerivWithinAt (fun z => U z * x z) (U t * x' - K t * (U t * x t)) s t := by
  convert (hU.equation t ht).fun_mul hx using 1
  noncomm_ring

/-- Flatness gives the same linear equation for the intertwining defect. -/
theorem defect_deriv (hU : TransportOn s K U) {t : ℝ} (ht : t ∈ s)
    (hD : HasDerivWithinAt D (D t * K t - K t * D t) s t) :
    HasDerivWithinAt (defect D U) (-(K t * defect D U t)) s t := by
  have hu := hU.equation t ht
  unfold defect
  convert (hD.fun_mul hu).fun_sub (hu.mul_const (D 0)) using 1
  noncomm_ring

variable [CompleteSpace A]

theorem inverse_deriv (hU : TransportOn s K U) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun z => Ring.inverse (U z)) (Ring.inverse (U t) * K t) s t := by
  have hu := hU.invertible t ht
  have hi : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ A (Ring.inverse (U t)) (Ring.inverse (U t))) (U t) := by
    obtain ⟨u, he⟩ := hu
    rw [← he, Ring.inverse_unit]
    exact hasFDerivAt_ringInverse (𝕜 := ℝ) u
  have hd := hi.comp_hasDerivWithinAt t (hU.equation t ht)
  change HasDerivWithinAt _ (-(Ring.inverse (U t) * (-(K t * U t)) * Ring.inverse (U t))) s t at hd
  rw [mul_neg, neg_mul, neg_neg, ← mul_assoc, Ring.mul_inverse_cancel_right _ _ hu] at hd
  exact hd

theorem reduced_continuousOn (hU : TransportOn s K₀ U₀) (hK : ContinuousOn K s)
    (hK₀ : ContinuousOn K₀ s) : ContinuousOn (reduced K K₀ U₀) s := by
  have hi : ContinuousOn (fun t => Ring.inverse (U₀ t)) s :=
    fun _ ht => (hU.inverse_deriv ht).continuousWithinAt
  exact (hi.mul (hK.sub hK₀)).mul hU.continuousOn

/-- Uniqueness for the homogeneous initial value problem follows by differentiating
`U⁻¹ F` and applying the mean value inequality on the convex parameter set. -/
theorem zero_solution (hU : TransportOn s K U) (hs : Convex ℝ s) (h0 : 0 ∈ s)
    {F : ℝ → A} (hf0 : F 0 = 0) (hf : ∀ t ∈ s, HasDerivWithinAt F (-(K t * F t)) s t) :
    ∀ t ∈ s, F t = 0 := by
  let Y := fun t => Ring.inverse (U t) * F t
  have hY : ∀ t ∈ s, HasDerivWithinAt Y 0 s t := by
    intro t ht
    have hy := (hU.inverse_deriv ht).fun_mul (hf t ht)
    rw [mul_assoc, mul_neg, add_neg_cancel] at hy
    exact hy
  intro t ht
  have hle := hs.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := fun _ => (0 : A))
    (C := 0) hY (by simp) h0 ht
  have hy0 : Y 0 = 0 := by simp [Y, hf0]
  rw [hy0, sub_zero, zero_mul] at hle
  have hy : Y t = 0 := norm_le_zero_iff.mp hle
  have he := congrArg (fun z => U t * z) hy
  simpa only [Y, Ring.mul_inverse_cancel_left _ _ (hU.invertible t ht), mul_zero] using he

/-- Flat differentiable operator families intertwine with their value at time zero. -/
theorem intertwine (hU : TransportOn s K U) (hs : Convex ℝ s) (h0 : 0 ∈ s)
    (hD : ∀ t ∈ s, HasDerivWithinAt D (D t * K t - K t * D t) s t) :
    ∀ t ∈ s, D t * U t = U t * D 0 := by
  have hf0 : defect D U 0 = 0 := by simp [defect, hU.initial]
  intro t ht
  exact sub_eq_zero.mp (hU.zero_solution hs h0 hf0 (fun z hz => hU.defect_deriv hz (hD z hz)) t ht)

end TransportOn

end GlobalResolutions.Cohesive
