module

public import Submersion.Fiber.Square
public import Submersion.Fiber.Sampling

/-!
# Encoding a smooth real function on the plane fibers

Rescale each larger ball into a fixed square, take the two Fourier
transforms and put the resulting complex signal into its own
pair of real intervals.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Fiber

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def size (n : ℕ) : ℝ := (n:ℝ) + 1
theorem size_pos (n : ℕ) : 0 < size n := by unfold size; positivity

def signals (f : Smooth (E × Plane)) (n : ℕ) := encode (tile (size n) f)

theorem signals_add (f g : Smooth (E × Plane)) : signals (f+g) = signals f + signals g := by
  funext n z
  let r := size n
  have e : tile r (f+g) = tile r f + tile r g := by
    funext y
    have sum (u) : (f+g).val u = f.val u + g.val u := rfl
    simp only [tile, sum, Pi.add_apply, mul_add, Complex.ofReal_add]
  change encode (tile r (f+g)) z = _
  rw [e]
  exact encode_add (tile_square _ _) (tile_square _ _) z

theorem signals_scale (a : Smooth E) (f : Smooth (E × Plane)) :
    signals (projection E Plane a * f) = fun n z ↦ (a.val z.1:ℂ) * signals f n z := by
  funext n z
  let r := size n
  have e : tile r (projection E Plane a * f) =
      fun y ↦ (a.val y.1.1:ℂ) * tile r f y := by
    funext y
    have prod (u) : (projection E Plane a * f).val u = a.val u.1 * f.val u := rfl
    simp only [tile, prod, Complex.ofReal_mul]
    ring
  change encode (tile r (projection E Plane a * f)) z = _
  rw [e]
  exact encode_scale (fun x ↦ (a.val x : ℂ)) (tile r f) z

variable [FiniteDimensional ℝ E]

def transmit (f : Smooth (E × Plane)) : Smooth (E × ℝ) :=
  ⟨send (signals f), smooth_send (fun n ↦ (tile_square (size n) f).rapid.signal_smooth)⟩

theorem transmit_add (f g : Smooth (E × Plane)) : transmit (f+g) = transmit f + transmit g := by
  apply Subtype.ext
  funext z
  change send (signals (f+g)) z = _
  rw [signals_add, send_add]
  rfl

theorem transmit_scale (a : Smooth E) (f : Smooth (E × Plane)) :
    transmit (projection E Plane a * f) = projection E ℝ a * transmit f := by
  apply Subtype.ext
  funext z
  change send (signals (projection E Plane a * f)) z = _
  rw [signals_scale, send_scale]
  rfl

end Submersion.Fiber
