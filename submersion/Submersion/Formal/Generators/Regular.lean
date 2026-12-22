module

public import Submersion.Formal.Generators.Coordinates

/-!
# Cancellation and restriction for the two coordinate germs

The derivative of the product recovers the unknown factor on the
zero hyperplane. For division by the first coordinate, the Taylor
constant term covers the intersection of the two hyperplanes.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Formal.Generators

open MvPowerSeries

theorem cancel {i : Fin 2} {r : Base 2} (e : z i * r = 0) : r = 0 := by
  obtain ⟨f, rfl⟩ := germ_surjective _ r
  rw [z, ← map_mul, ← map_zero (germ _), germ_eq] at e
  rw [← map_zero (germ _), germ_eq]
  filter_upwards [e, e.fderiv (𝕜 := ℝ)] with x hx hd
  change x i * f.val x = 0 at hx
  change f.val x = 0
  by_cases h : x i = 0
  · have df : (D (axis i) (coordinate i * f)).val x = 0 := by
      change fderiv ℝ (coordinate i * f).val x (axis i) = 0
      rw [hd, show (0 : Smooth (Coord 2)).val = Function.const _ 0 from rfl, fderiv_const]
      rfl
    rw [D_mul] at df
    change x i * _ + f.val x * (D (axis i) (coordinate i)).val x = 0 at df
    simpa [h, coordinate_diff] using df
  exact (mul_eq_zero.mp hx).resolve_left h

theorem along_axis {f : Smooth (Coord 2)} (e : f.val 0 = 0)
    (x : Coord 2) (h : cut 0 x 1 * f.val (cut 0 x) = 0) : f.val (cut 0 x) = 0 := by
  rcases mul_eq_zero.mp h with k | k
  · have z : cut 0 x = 0 := by
      funext j
      fin_cases j
      · exact cut_self 0 x
      · exact k
    rw [z, e]
  exact k

theorem shift {r t : Base 2} (e : z 1 * r = z 0 * t)
    (h : constantCoeff (baseMap 2 r) = 0) : z 0 ∣ r := by
  obtain ⟨f, rfl⟩ := germ_surjective _ r
  obtain ⟨g, rfl⟩ := germ_surjective _ t
  rw [baseMap_germ] at h
  have f0 := (expand_constant axis 0 f).symm.trans h
  obtain ⟨u, hu⟩ := divide 0 f
  rw [z, z, ← map_mul, ← map_mul, germ_eq] at e
  refine ⟨germ _ u, ?_⟩
  rw [z, ← map_mul, germ_eq]
  filter_upwards [(cut_near 0).eventually e] with x hx
  change cut 0 x 1 * f.val (cut 0 x) = cut 0 x 0 * g.val (cut 0 x) at hx
  rw [cut_self, zero_mul] at hx
  have d := hu x
  rw [along_axis f0 x hx, sub_zero] at d
  exact d

theorem var_ne_zero (i : Fin 2) : (X i : Series 2) ≠ 0 := by
  intro e
  have h := coeff_index_single_self_X (R := ℝ) i
  rw [e, coeff_zero] at h
  exact zero_ne_one h

theorem shift_series {u v : Series 2} (e : X 1 * u = X 0 * v) : X 0 ∣ u := by
  apply X_dvd_iff.mpr
  intro m hm
  have div : X (0 : Fin 2) ∣ X 1 * u := ⟨v,e⟩
  have a := X_dvd_iff.mp div (Finsupp.single 1 1 + m) (by simp [hm])
  rw [X, coeff_add_monomial_mul, one_mul] at a
  exact a

end Submersion.Formal.Generators
