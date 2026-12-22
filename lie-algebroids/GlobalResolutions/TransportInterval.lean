module

public import GlobalResolutions.LinearTransport

@[expose] public section

/-!
# Transport on affine subintervals

The parameter runs from zero to one even for a reversed or
constant subinterval. Both endpoints use within derivatives.
-/

open Set

noncomputable section

namespace GlobalResolutions.Cohesive

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {K U : ℝ → A}

/-- Pull back the time component by the affine path from `a` to `b`. -/
def intervalCoefficient (K : ℝ → A) (a b : ℝ) (t : ℝ) : A :=
  (b - a) • K (a + t * (b - a))

variable {a b : ℝ}

theorem intervalCoefficient_continuous (hK : ContinuousOn K (Icc 0 1))
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (intervalCoefficient K a b) (Icc 0 1) :=
  continuousOn_const.smul (hK.comp
    (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
    (fun _ ht => (convex_Icc _ _).add_smul_sub_mem ha hb ht))

namespace TransportOn

/-- Rebase at a point of the interval and run at a constant signed speed. -/
theorem interval (hU : TransportOn (Icc 0 1) K U)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    TransportOn (Icc 0 1) (intervalCoefficient K a b)
      (fun t => U (a + t * (b - a)) * Ring.inverse (U a)) where
  initial := by simp [Ring.mul_inverse_cancel _ (hU.invertible _ ha)]
  invertible t ht :=
    (hU.invertible _ ((convex_Icc _ _).add_smul_sub_mem ha hb ht)).mul
      (hU.invertible a ha).ringInverse
  equation t ht := by
    let z := fun s : ℝ => a + s * (b - a)
    have hz : MapsTo z (Icc 0 1) (Icc 0 1) :=
      fun _ hs => (convex_Icc _ _).add_smul_sub_mem ha hb hs
    have hd : HasDerivAt z (b - a) t := by
      simpa [z] using (((hasDerivAt_id' t).mul_const (b - a)).const_add a)
    have h := (hU.equation (z t) (hz ht)).scomp t hd.hasDerivWithinAt hz
    simpa only [intervalCoefficient, Function.comp_def, z, smul_neg, neg_mul, smul_mul_assoc,
      mul_assoc] using h.mul_const (Ring.inverse (U a))

/-- Forward transport along the reversed path, with its own initial value one. -/
theorem reverse (hU : TransportOn (Icc 0 1) K U) :
    TransportOn (Icc 0 1) (fun t => -K (1 - t))
      (fun t => U (1 - t) * Ring.inverse (U 1)) := by
  have h := hU.interval (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
  unfold intervalCoefficient at h
  simpa [sub_eq_add_neg] using h

/-- The initial condition and equation determine the path on the given set. -/
theorem unique [CompleteSpace A] {s : Set ℝ} (hU : TransportOn s K U)
    (hs : Convex ℝ s) (h0 : (0 : ℝ) ∈ s) {V : ℝ → A} (hV : V 0 = 1)
    (hD : ∀ t ∈ s, HasDerivWithinAt V (-(K t * V t)) s t) :
    EqOn V U s := by
  have hz : ∀ t ∈ s, HasDerivWithinAt (fun z => V z - U z)
      (-(K t * (V t - U t))) s t := by
    intro t ht
    rw [mul_sub, neg_sub]
    simpa [sub_eq_add_neg, add_comm] using
      (hD t ht).fun_sub (hU.equation t ht)
  intro t ht
  exact sub_eq_zero.mp (hU.zero_solution hs h0 (by rw [hV, hU.initial, sub_self]) hz t ht)

end TransportOn

end GlobalResolutions.Cohesive
