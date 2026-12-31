module

public import GlobalResolutions.BarExtension
public import GlobalResolutions.FrameIntertwiner
public import GlobalResolutions.FrameSubdivision

@[expose] public section

/-!
# One mesh of invertible comparisons
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace GlobalResolutions.Kernel.Bar.ProjectiveFrame

variable {E R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing R] [NormedAlgebra ℝ R] {p : ℕ} {S : Set E} {P : E × Times p → R}

/-- The source projection is fixed at the chosen parameter and the first
vertex. The first factor compares it to the projection at the varying
parameter and the same vertex. -/
def radial (P : E × Times p → R) (x : E) (r : ℕ → ℝ) (n : ℕ) (z : E × Times p) : R :=
  composite (P (x, 0)) (fun i => P (z.1, r i • z.2)) n

variable [CompleteSpace R]

/-- Use an ambient extension only to choose the mesh. Idempotence is
required on the given parameter set times the closed simplex. -/
theorem radial_units (hp : Extends (S ×ˢ ordered p) P)
    (hi : ∀ z ∈ S ×ˢ ordered p, P z * P z = P z) {x : E} (hx : x ∈ S) :
    ∃ (U : Set E) (n : ℕ) (r : ℕ → ℝ), IsOpen U ∧ x ∈ U ∧ r n = 1 ∧
      (∀ i ≤ n, r i ∈ Icc (0 : ℝ) 1) ∧
      ∀ z ∈ (S ∩ U) ×ˢ ordered p, IsUnit (radial P x r n z) := by
  obtain ⟨W, H, hW, hsub, hH, he⟩ := hp
  have hc (t : Times p) (ht : t ∈ ordered p) : ContinuousAt H (x, t) :=
    (hH.contDiffAt (hW.mem_nhds (hsub ⟨hx, ht⟩))).continuousAt
  have hid (t : Times p) (ht : t ∈ ordered p) : H (x, t) * H (x, t) = H (x, t) := by
    rw [← he (x := (x, t)) ⟨hx, ht⟩]
    exact hi _ ⟨hx, ht⟩
  have seed : ∀ᶠ y in 𝓝 x, IsUnit (step (H (x, 0)) (H (y, 0))) :=
    eventually_step_isUnit (z := x) (P := fun _ => H (x, 0)) (Q := fun y => H (y, 0))
      continuousAt_const
      ((hc 0 (origin_mem p)).comp (f := fun y => (y, 0)) (by fun_prop))
      rfl (hid 0 (origin_mem p))
  obtain ⟨V, hv, hV, hxV⟩ := mem_nhds_iff.mp seed
  let good (y : E) (t : Times p) (a b : ℝ) := IsUnit (step (H (y, a • t)) (H (y, b • t)))
  have hstep (t : Times p) (ht : t ∈ ordered p) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ∀ᶠ z in 𝓝 ((x, (0 : ℝ)), (t, s)), good z.1.1 z.2.1 z.2.2 (z.2.2 + z.1.2) := by
    let a := fun z : (E × ℝ) × Times p × ℝ => (z.1.1, z.2.2 • z.2.1)
    let b := fun z : (E × ℝ) × Times p × ℝ => (z.1.1, (z.2.2 + z.1.2) • z.2.1)
    have ha : Continuous a := by
      unfold a
      fun_prop
    have hb : Continuous b := by
      unfold b
      fun_prop
    let z := ((x, (0 : ℝ)), (t, s))
    have hab : a z = b z := by simp [a, b, z]
    have hca : ContinuousAt H (a z) := hc _ (radial_mem ht hs)
    have hcb : ContinuousAt H (b z) := hab ▸ hca
    exact eventually_step_isUnit (hca.comp ha.continuousAt) (hcb.comp hb.continuousAt)
      (congrArg H hab) (hid _ (radial_mem ht hs))
  obtain ⟨U, n, r, hU, hxU, h0, hn, hr, hu⟩ := uniform_subdivision (P := good) hstep
  refine ⟨V ∩ U, n, r, hV.inter hU, ⟨hxV, hxU⟩, hn, hr, ?_⟩
  rintro ⟨y, t⟩ ⟨⟨hy, hyV, hyU⟩, ht⟩
  apply composite_isUnit
  · dsimp only
    rw [h0, zero_smul, he (x := (x, 0)) ⟨hx, origin_mem p⟩, he (x := (y, 0)) ⟨hy, origin_mem p⟩]
    exact hv hyV
  · intro i hi
    dsimp only
    rw [he (x := (y, r i • t)) ⟨hy, radial_mem ht (hr i hi.le)⟩,
      he (x := (y, r (i + 1) • t)) ⟨hy, radial_mem ht (hr _ hi)⟩]
    exact hu y hyU t ht i hi

end GlobalResolutions.Kernel.Bar.ProjectiveFrame
