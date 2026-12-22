module

public import Submersion.Formal.Image
public import Submersion.PowerIdeal.Graded.Detection

/-!
# Translating the power model to the origin and restricting back

A split linear inclusion places the three-variable model in any
base dimension at least three. Flat errors restrict to flat errors
at the original model center.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Formal.Generators

open PowerIdeal PowerIdeal.Graded

variable {d : ℕ} (n : ℕ) (I : Space →L[ℝ] Coord d) (R : Coord d →L[ℝ] Space)

def down : Smooth (Coord d) →+* Smooth Space :=
  pull (fun x ↦ I (x - center n)) (I.contDiff.comp (contDiff_id.sub contDiff_const))

def up : Smooth Space →+* Smooth (Coord d) :=
  pull (fun x ↦ center n + R x) (contDiff_const.add R.contDiff)

def modelRow : Fin 4 → Base d :=
  fun i ↦ germ (𝓝 0) (up n R (model n i))

theorem down_up (sec : ∀ x, R (I x) = x) (b : Smooth Space) :
    down n I (up n R b) = b := by
  apply Subtype.ext
  funext x
  change b.val (center n + R (I (x - center n))) = b.val x
  rw [sec, add_comm, sub_add_cancel]

theorem down_flat {f : Smooth (Coord d)} (h : base d f = 0) :
    Flat (center n) (down n I f) := by
  apply flat_of_frechet
  intro k
  change iteratedFDeriv ℝ k (fun x ↦ (f.val ∘ I) (x - center n)) (center n) = 0
  rw [iteratedFDeriv_comp_sub, sub_self, I.iteratedFDeriv_comp_right (smooth f) 0 (by simp),
    map_zero, base_zero_iff.mp h 0 (mem_singleton _) k]
  apply ContinuousMultilinearMap.ext
  intro v
  rfl

theorem down_detect {f g : Smooth (Coord d)} (h : base d f = base d g) :
    detect n (down n I f) = detect n (down n I g) := by
  have h0 := down_flat n I (f := f-g) (by rw [map_sub, h, sub_self])
  rw [map_sub] at h0
  apply congrArg (readPiece _ _)
  funext t
  have hz := h0 (letters t)
  rw [PowerIdeal.jet_sub] at hz
  rw [Graded.taylor, Graded.taylor, sub_eq_zero.mp hz]

theorem down_relation (sec : ∀ x, R (I x) = x) (f : Fin 4 → Smooth (Coord d))
    (h : ∑ i, modelRow n R i * germ (𝓝 0) (f i) = 0) :
    liftAt n (fun i ↦ down n I (f i)) := by
  let p (x : Space) := I (x - center n)
  have sp : ContDiff ℝ ∞ p := I.contDiff.comp (contDiff_id.sub contDiff_const)
  have tend : Tendsto p (𝓝 (center n)) (𝓝 0) := by
    simpa [p] using sp.continuous.tendsto (center n)
  have e := congrArg (germPull p sp tend) h
  simp only [modelRow, map_sum, map_mul, map_zero, germPull_germ] at e
  change (∑ i, germ (𝓝 (center n)) (down n I (up n R (model n i))) *
    germ _ (down n I (f i))) = 0 at e
  simp only [down_up n I R sec] at e
  exact e

end Submersion.Formal.Generators
