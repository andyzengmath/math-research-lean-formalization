module

public import GlobalResolutions.IgusaFixedTime
public import GlobalResolutions.OrderedCubeSlice
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-!
# Time slices of the joint derivative

The joint derivative in the integrand represents the one-variable
velocity for almost every height and almost every time. Choose these
height fibers before choosing the endpoints of the integral.
-/

open MeasureTheory Set

noncomputable section

namespace GlobalResolutions.Kernel.Bar.IgusaTime

variable {d n : ℕ}

/-- One full-measure set of heights for every choice of the retained times. -/
theorem ae_differentiable_fibers (n d : ℕ) :
    ∀ᵐ w ∂measure n d, ∀ᵐ s ∂volume, DifferentiableAt ℝ theta (s, w.2) := by
  obtain ⟨_, h⟩ := theta_fderiv_finite d
  have hw : ∀ᵐ z : Times d ∂volume, ∀ᵐ s ∂volume, DifferentiableAt ℝ theta (s, z) := by
    rw [Measure.volume_eq_prod] at h
    exact Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae (h.mono fun _ ht => ht.1))
  refine ae_restrict_of_ae ?_
  rw [Measure.volume_eq_prod]
  exact Measure.quasiMeasurePreserving_snd.ae hw

variable {E A : Type*} {P : Set E} {x : E}

section Additive

variable [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- The exterior derivative on the time column of the joint path jet. -/
def rate (g : Form E A (d + 1) 0) (x : E) (z : Times d) (s : ℝ) : A :=
  exteriorDerivative g (x, theta (s, z)) (fun _ => fderiv ℝ theta (s, z) (1, 0))

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Form E A (d + 1) 0}

theorem integral_rate [CompleteSpace A] (hg : SmoothForm P g) (hx : x ∈ P)
    {z : Times d} (hz : z ∈ cube d)
    (hd : ∀ᵐ s ∂volume, DifferentiableAt ℝ theta (s, z))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntegrableOn (rate g x z) (Icc a b) ∧
      (∫ s in Icc a b, rate g x z s) = value g x z b - value g x z a :=
  integral_value_of_deriv hg hx hz
    (hd.mono fun _ ht hs => hasDerivAt_value hg hx hz hs ht) ha hab hb

end Additive

open OrderedSlice

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] {g : Form E A (d + 1) 0}

/-- Keep the two surrounding factors in their given order. -/
theorem ae_integral_rate (i : Fin (n + 1)) (hg : SmoothForm P g) (hx : x ∈ P) :
    ∀ᵐ w ∂measure n d, ∀ L R : A,
      (∫ s in Icc (lower i w.1) (upper i w.1), L * rate g x w.2 s * R) =
        L * value g x w.2 (upper i w.1) * R - L * value g x w.2 (lower i w.1) * R := by
  filter_upwards [ae_restrict_mem ((measurable_ordered n).prod (measurable_cube d)),
    ae_differentiable_fibers n d] with w hw hd
  obtain ⟨hi, he⟩ := integral_rate hg hx hw.2 hd (lower_mem i hw.1.1).1
    (lower_le_upper i hw.1) (upper_mem i hw.1.1).2
  intro L R
  let T := ((ContinuousLinearMap.mul ℝ A).flip R).comp (ContinuousLinearMap.mul ℝ A L)
  exact (T.integral_comp_comm hi.integrable).trans ((congrArg T he).trans (map_sub T _ _))

end GlobalResolutions.Kernel.Bar.IgusaTime
