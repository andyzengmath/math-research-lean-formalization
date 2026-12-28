module

public import Resolution.Basic
public import Mathlib.RingTheory.Jacobson.Ideal

/-!
# The smooth germs form a local ring

A smooth function that does not vanish at a point has a smooth inverse near it. So the germs that
vanish at the point are contained in the Jacobson radical of the ring of smooth germs, and
Nakayama's lemma applies to them.
-/

@[expose] public section

open Filter Topology

namespace Resolution

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The ideal of the smooth germs at `p` that vanish at the point `p`. -/
def vanishingIdeal (p : X) : Ideal (SmoothGerm p) where
  carrier := {g | ∃ (f : X → ℝ) (hf : SmoothNear f p), germAt hf = g ∧ f p = 0}
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl, zf⟩ ⟨g, hg, rfl, zg⟩
    exact ⟨fun x ↦ f x + g x, hf.add hg, rfl, by simp only [zf, zg, add_zero]⟩
  zero_mem' := ⟨fun _ ↦ 0, .const 0, rfl, rfl⟩
  smul_mem' := by
    rintro a _ ⟨f, hf, rfl, zf⟩
    obtain ⟨g, hg, rfl⟩ := exists_germAt a
    exact ⟨fun x ↦ g x * f x, hg.mul hf, rfl, by simp only [zf, mul_zero]⟩

variable {p : X}

theorem germAt_mem_vanishingIdeal {f : X → ℝ} {hf : SmoothNear f p} :
    germAt hf ∈ vanishingIdeal p ↔ f p = 0 := by
  refine ⟨?_, fun h ↦ ⟨f, hf, rfl, h⟩⟩
  rintro ⟨g, hg, eq, zero⟩
  rw [← (germAt_eq_iff.mp eq).self_of_nhds, zero]

/-- The germ of a function that does not vanish at the point is invertible. -/
theorem isUnit_germAt {f : X → ℝ} {hf : SmoothNear f p} (h : f p ≠ 0) : IsUnit (germAt hf) := by
  refine IsUnit.of_mul_eq_one (germAt (hf.inv h)) ?_
  refine (germAt_eq_iff (hf := hf.mul (hf.inv h)) (hg := .const 1)).mpr ?_
  filter_upwards [hf.contDiffAt.continuousAt.eventually_ne h] with x hx
  exact mul_inv_cancel₀ hx

/-- The germs that vanish at the point lie in the Jacobson radical. -/
theorem vanishingIdeal_le_jacobson (p : X) : vanishingIdeal p ≤ Ring.jacobson (SmoothGerm p) := by
  rintro _ ⟨f, hf, rfl, zero⟩
  refine Ring.mem_jacobson_iff.mpr fun b ↦ ?_
  obtain ⟨g, hg, rfl⟩ := exists_germAt b
  exact isUnit_germAt (hf := (hf.mul hg).add (.const 1)) (by simp [zero])

end Resolution
