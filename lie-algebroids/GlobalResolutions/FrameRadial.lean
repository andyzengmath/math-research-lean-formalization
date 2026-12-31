module

public import GlobalResolutions.FrameExtension
public import GlobalResolutions.FrameNearby

@[expose] public section

/-!
# Smooth conjugation over a whole simplex

The same finite mesh works on a parameter neighborhood. Its factors
extend smoothly across the faces, as does the inverse of their product.
-/

open Set Filter
open scoped ContDiff Topology

namespace GlobalResolutions.Kernel.Bar.ProjectiveFrame

variable {E R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing R] [NormedAlgebra ℝ R] {p : ℕ} {S : Set E} {P : E × Times p → R}

private theorem extends_step {F G : E → R} (hF : Extends S F) (hG : Extends S G) :
    Extends S (fun z => step (F z) (G z)) :=
  (hG.mul hF).add (((extends_const 1).sub hG).mul ((extends_const 1).sub hF))

theorem extends_radial (hp : Extends (S ×ˢ ordered p) P) (x : E) {n : ℕ} {r : ℕ → ℝ}
    (hr : ∀ i ≤ n, r i ∈ Icc (0 : ℝ) 1) :
    Extends (S ×ˢ ordered p) (radial P x r n) := by
  have h (i : ℕ) (hi : r i ∈ Icc (0 : ℝ) 1) :
      Extends (S ×ˢ ordered p) (fun z => P (z.1, r i • z.2)) :=
    hp.comp (S := S ×ˢ ordered p) (f := fun z : E × Times p => (z.1, r i • z.2))
      (by fun_prop)
      (fun _ hz => ⟨hz.1, radial_mem hz.2 hi⟩)
  induction n with
  | zero => exact extends_step (extends_const (P (x, 0))) (h 0 (hr 0 le_rfl))
  | succ n ih =>
    exact (extends_step (h n (hr n (Nat.le_succ n))) (h _ (hr (n + 1) le_rfl))).mul
      (ih fun i hi => hr i (Nat.le_succ_of_le hi))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAlgebra ℝ R] in
theorem radial_mul (hi : ∀ z ∈ S ×ˢ ordered p, P z * P z = P z) {x : E} (hx : x ∈ S)
    {n : ℕ} {r : ℕ → ℝ} (hn : r n = 1) (hr : ∀ i ≤ n, r i ∈ Icc (0 : ℝ) 1)
    {z : E × Times p} (hz : z ∈ S ×ˢ ordered p) :
    radial P x r n z * P (x, 0) = P z * radial P x r n z := by
  have he := composite_mul (q := fun i => P (z.1, r i • z.2)) (n := n)
    (hi (x, 0) ⟨hx, origin_mem p⟩) (fun i h => hi _ ⟨hz.1, radial_mem hz.2 (hr i h)⟩)
  simpa only [hn, one_smul, Prod.mk.eta, radial] using he

/-- A single smooth ambient change from the idempotent at the first vertex
over x to the idempotent at every point of each nearby simplex. -/
theorem local_conjugation [CompleteSpace R] (hp : Extends (S ×ˢ ordered p) P)
    (hi : ∀ z ∈ S ×ˢ ordered p, P z * P z = P z) {x : E} (hx : x ∈ S) :
    ∃ (U : Set E) (F G : E × Times p → R), IsOpen U ∧ x ∈ U ∧
      Extends ((S ∩ U) ×ˢ ordered p) F ∧ Extends ((S ∩ U) ×ˢ ordered p) G ∧
      ∀ z ∈ (S ∩ U) ×ˢ ordered p,
        F z * G z = 1 ∧ G z * F z = 1 ∧ F z * P (x, 0) = P z * F z := by
  obtain ⟨U, n, r, hU, hxU, hn, hr, hu⟩ := radial_units hp hi hx
  have hF : Extends ((S ∩ U) ×ˢ ordered p) (radial P x r n) :=
    (extends_radial hp x hr).mono fun _ hz => ⟨hz.1.1, hz.2⟩
  refine ⟨U, _, _, hU, hxU, hF, hF.inverse hu, fun z hz => ?_⟩
  exact ⟨Ring.mul_inverse_cancel _ (hu z hz), Ring.inverse_mul_cancel _ (hu z hz),
    radial_mul hi hx hn hr ⟨hz.1.1, hz.2⟩⟩

end GlobalResolutions.Kernel.Bar.ProjectiveFrame
