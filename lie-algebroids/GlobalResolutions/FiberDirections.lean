module

public import GlobalResolutions.ScalarFormDirections
public import GlobalResolutions.FiberSmooth

@[expose] public section

/-!
# Testing fiber-valued forms on fixed directions

One can test each dual label on each fixed tuple of ambient simplex
directions. The resulting condition is equivalent to joint smoothness
of the full contracted field of alternating maps.
-/

open Set
open GlobalResolutions.Kernel.Bar
open GlobalResolutions.Kernel.Bar.MCFunctions
open scoped ContDiff Manifold

namespace GlobalResolutions.Kernel.CE.FiberForm

variable {A G : Type*} [CommRing A] [AddCommGroup G] [Module A G] {p k : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D K M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace K] [TopologicalSpace M] [ChartedSpace K M]

theorem smoothOn_iff_apply {P : Set E} {χ : P → ↥(ordered p) → A →+* ℝ}
    (b : FiberForm χ G (Times p) k) :
    SmoothOn b ↔ ∀ l v, Joint 𝓘(ℝ, ℝ) (fun x t => contract b l x t v) :=
  forall_congr' fun l => joint_alternating_iff_apply
    (fun x t => (Fiber.test (χ x t) l).compAlternatingMap (b x t))

theorem smoothIn_iff_apply (J : ModelWithCorners ℝ D K) {χ : M → ↥(ordered p) → A →+* ℝ}
    (b : FiberForm χ G (Times p) k) :
    SmoothIn J b ↔ ∀ l v, ChartJoint J 𝓘(ℝ, ℝ) (fun x t => contract b l x t v) :=
  forall_congr' fun l => chartJoint_alternating_iff_apply J
    (fun x t => (Fiber.test (χ x t) l).compAlternatingMap (b x t))

end GlobalResolutions.Kernel.CE.FiberForm
