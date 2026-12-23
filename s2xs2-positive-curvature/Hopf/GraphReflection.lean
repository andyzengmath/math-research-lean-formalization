import Hopf.GraphResponse
import Hopf.Parity

/-!
# Reflection of the moving plane at zero tilt

The base and both angular inputs are fixed, whereas each axial input
changes sign. The slope differential of the divided time change therefore
vanishes there at all admissible times.
-/

noncomputable section
namespace Hopf.Ambient.Deformation
open Cheeger Slope

private theorem mirror_anchor {z : Anchor} (hz : z ∈ anchors) (he : tiltSq z = 0) :
    mirror z.1 = z.1 ∧ mirror (torusU z.1 z.2) = torusU z.1 z.2 ∧
      mirror (torusV z.1 z.2) = torusV z.1 z.2 ∧
      ∀ r s, mirror (axial z.2 r s) = -axial z.2 r s := by
  obtain ⟨a, b⟩ := tilt_zero he
  simp only [eA, eB, dot, one_mul, zero_mul, add_zero, zero_add] at a b
  have m := hz.2.1
  have x := hz.2.2.1
  have y := hz.2.2.2
  simp [dot, a, b] at m x y
  have hn : z.2.2.2 ≠ 0 := by intro e; simp [e] at m
  refine ⟨(mirror_fixed_iff _).mpr ⟨?_, ?_⟩, (mirror_fixed_iff _).mpr ?_,
    (mirror_fixed_iff _).mpr ?_, ?_⟩
  · simpa [zs, dot, eC] using x.resolve_left hn
  · simpa [zt, dot, eC] using y.resolve_left hn
  · simp [zs, zt, dot, eC, torusU, cross, a, b, zero3]
  · simp [zs, zt, dot, eC, torusV, cross, a, b, zero3]
  · intro r s
    have coords (p : E) : mirror p =
        ((p.1.1, p.1.2.1, -p.1.2.2), (p.2.1, p.2.2.1, -p.2.2.2)) := rfl
    rw [coords]
    ext <;> simp [axial, a, b]

attribute [local irreducible] sectionValue graphResponse slopeCovector

theorem angle_even {z : Anchor} (hz : z ∈ anchors) (he : tiltSq z = 0)
    {t : ℝ} (ht : Admissible t 0) (α β γ δ s : ℝ) :
    sec t 0 (angleGraph z hz α β γ δ (-s)) = sec t 0 (angleGraph z hz α β γ δ s) := by
  obtain ⟨p, u, v, a⟩ := mirror_anchor hz he
  let x := angleGraph z hz α β γ δ s
  have h := sectionValue_mirror (r := 0) (t := t) (by simpa using ht) z.1 hz.1 x.u x.v
  simp only [neg_zero, p, x, angleGraph, map_add, map_smul, u, v, stepU, stepV, a, smul_neg] at h
  simpa only [sec, angleGraph, stepU, stepV, neg_smul] using h

theorem slopeCovector_equator {z : Anchor} (hz : z ∈ anchors) (he : tiltSq z = 0)
    {t : ℝ} (ht : Admissible t 0) : slopeCovector t z 0 = 0 := by
  apply ContinuousLinearMap.ext
  intro w
  by_cases ht₀ : t = 0
  · subst t
    obtain ⟨a, b⟩ := tilt_zero he
    rw [slopeCovector_zero hz, graphL, mixed, a, b]
    simp
  let x := angleGraph z hz w.1 w.2.1 w.2.2.1 w.2.2.2
  let f : ℝ → ℝ := fun s ↦ graphResponse t z (s • w)
  have e (s : ℝ) : 18 * sec t 0 (x s) = 18 * sec 0 0 (x s) + t^2 * f s := by
    dsimp only [f]
    rw [graphResponse_smul hz]
    exact section_time ht (x s)
  have even : (f ∘ fun s ↦ -s) = f := by
    funext s
    have h := e (-s)
    have a {r : ℝ} (hr : Admissible r 0) : sec r 0 (x (-s)) = sec r 0 (x s) :=
      angle_even hz he hr _ _ _ _ s
    rw [a ht, a admissible_zero, e s] at h
    exact mul_left_cancel₀ (pow_ne_zero 2 ht₀) (add_left_cancel h.symm)
  have g : HasDerivAt f (slopeCovector t z 0 w) 0 := by
    simpa only [zero_smul] using slope_line hz ht w 0
  have n : HasDerivAt (fun s : ℝ ↦ -s) (-1) 0 := (hasDerivAt_id' 0).neg
  have k := g.comp_of_eq 0 n (by simp)
  rw [even] at k
  rw [zero_apply]
  linarith only [k.unique g]

end Hopf.Ambient.Deformation
