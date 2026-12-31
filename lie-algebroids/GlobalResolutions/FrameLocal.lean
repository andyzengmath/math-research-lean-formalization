module

public import GlobalResolutions.FrameBasis
public import GlobalResolutions.FrameImage
public import GlobalResolutions.FrameRadial

@[expose] public section

/-!
# Smooth frames for images of idempotents
-/

open Set
open scoped ContDiff Matrix.Norms.Operator

namespace GlobalResolutions.Kernel.Bar.ProjectiveFrame

variable {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype n] [DecidableEq n] {S : Set E} {p : ℕ} {P : E × Times p → Matrix n n ℝ}

/-- Vary the columns of a basis of the starting image by the smooth
comparison. Vary its coordinate rows by the inverse on the right. -/
theorem local_frame (hp : Extends (S ×ˢ ordered p) P)
    (hi : ∀ z ∈ S ×ˢ ordered p, P z * P z = P z) {x : E} (hx : x ∈ S) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃ (d : ℕ) (C : E × Times p → Matrix n (Fin d) ℝ)
        (D : E × Times p → Matrix (Fin d) n ℝ), FrameOn ((S ∩ U) ×ˢ ordered p) P C D := by
  obtain ⟨d, i, r, hir, hri⟩ := basis_split (hi (x, 0) ⟨hx, origin_mem p⟩)
  obtain ⟨U, F, G, ho, hm, hf, hg, hc⟩ := local_conjugation hp hi hx
  refine ⟨U, ho, hm, d, fun z => F z * i, fun z => r * G z,
    hf.matrix_mul (extends_const i), (extends_const r).matrix_mul hg, ?_⟩
  intro z hz
  obtain ⟨hfg, hgf, he⟩ := hc z hz
  constructor
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc i, hir, ← Matrix.mul_assoc, he,
      Matrix.mul_assoc, hfg, Matrix.mul_one]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (G z), hgf, Matrix.one_mul, hri]

/-- Smoothness of each entry locally up to the faces suffices. -/
theorem local_frame_of_entries [FiniteDimensional ℝ E]
    (hp : ∀ i j, ∀ z ∈ S ×ˢ ordered p,
      ∃ (W : Set (E × Times p)) (a : E × Times p → ℝ), IsOpen W ∧ z ∈ W ∧
        ContDiffOn ℝ ∞ a W ∧ EqOn (fun y => P y i j) a ((S ×ˢ ordered p) ∩ W))
    (hi : ∀ z ∈ S ×ˢ ordered p, P z * P z = P z) {x : E} (hx : x ∈ S) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃ (d : ℕ) (C : E × Times p → Matrix n (Fin d) ℝ)
        (D : E × Times p → Matrix (Fin d) n ℝ), FrameOn ((S ∩ U) ×ˢ ordered p) P C D :=
  local_frame (extends_matrix fun i j => glue_extensions (hp i j)) hi hx

end GlobalResolutions.Kernel.Bar.ProjectiveFrame
