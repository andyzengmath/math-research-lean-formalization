module

public import GlobalResolutions.ProjectedCovariantLaws
public import GlobalResolutions.ProjectedRealization
public import GlobalResolutions.ProjectedCommutator

@[expose] public section

/-!
# Differentials from the projected generator equations
-/

namespace GlobalResolutions.Kernel.Bar.Projected

variable {p : ℕ} {E R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    {x : E} {P K U V : Forms E R p}

theorem projected_leibniz (hp : Projection x P) (K : Forms E R p)
    (hu : SmoothSliceAt U x) (hf : Fixed x P U) (hv : SmoothSliceAt V x) (m : ℤ) :
    EqOnSlice x (action P K (product m U V))
      (product (m + 1) (action P K U) V + (-1 : ℝ) ^ m • product m U (differential V)) := by
  have h₁ := covariant_ambient hp K (hu.product hv m) (hf.product V m)
  have h₂ := (covariant_ambient hp K hu hf).product (V := V) (V' := V)
    (fun _ _ _ => rfl) (m + 1)
  exact h₁.symm.trans ((covariant_leibniz _ hu hv m).trans (h₂.add (fun _ _ _ => rfl)))

/-- Only the action of the curvature on the image enters the square. -/
theorem Generators.action_square (g : Generators x P K) (hp : Projection x P)
    (hu : SmoothSliceAt U x) (hf : Fixed x P U) :
    EqOnSlice x (action P K (action P K U)) 0 := by
  obtain ⟨hs, hv⟩ := action_maps hp g.smooth g.fixed hu
  have he := (covariant_ambient hp K hu hf).symm
  have hc := he.differential.add (EqOnSlice.product (U := ambient P K) (U' := ambient P K)
    (fun _ _ _ => rfl) he 1)
  refine (covariant_ambient hp K hs hv).symm.trans (hc.trans ?_)
  refine (covariant_square (smooth_ambient hp g.smooth) hu).trans ?_
  refine (product_restrict (B := 0) hf (g.flat hp) 2).trans ?_
  intro d t ht
  have hz := product_smul_left 2 K U 0
  rw [zero_smul ℝ K, zero_smul ℝ (product 2 K U)] at hz
  rw [hz]

end GlobalResolutions.Kernel.Bar.Projected
