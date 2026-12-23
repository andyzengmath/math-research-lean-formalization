import Hopf.Tensors

/-!
# Symmetry and linearity

The identities hold on the full ambient space, so they can also be
differentiated using the ambient extension of the metric.
-/

namespace Hopf.Ambient

open Std Lean.Grind

variable {R : Type} [Field R]

private theorem solve_pair (p w₁ w₂ : V6 R) :
    dot (solve3 p (orbitAdj p w₁)) (orbitAdj p w₂) =
    dot (solve3 p (orbitAdj p w₂)) (orbitAdj p w₁) := by
  generalize orbitAdj p w₁ = a
  generalize orbitAdj p w₂ = b
  rw [dot_comm (solve3 p a), dot_comm (solve3 p b)]
  simp only [solve3, dot_scale_right, dot_add_right, Field.div_eq_mul_inv]
  rw [dot_comm b a, dot_comm a p.1, dot_comm a p.2, dot_comm b p.1, dot_comm b p.2]
  grobner

theorem star_ambient_symm (p u v : V6 R) : star p u v = star p v u := by
  have scale (s : R) (x y : V6 R) : dot6 (scale6 s x) y = s * dot6 x y := by
    rw [dot6_comm, dot6_scale_right, dot6_comm y]
  simp only [star, starOp, scale, dot6_sub_left, orbit_adjoint]
  rw [dot6_comm u v, solve_pair p u v]

variable (t r : R) (p : V6 R) (P : V6 R → V6 R → R) (u v w : V6 R)

theorem initial_symm : initial t p u v = initial t p v u := by
  unfold initial
  rw [star_ambient_symm p u v]
  simp only [hLabel, kLabel, symProd]
  grobner

theorem deformed_symm : deformed t r p P u v = deformed t r p P v u := by
  unfold deformed
  rw [initial_symm t p u v]
  simp only [pTerm, qTerm, symProd]
  grobner

private theorem iota_combine (a b : R) :
    iota (add6 (scale6 a v) (scale6 b w)) =
      add6 (scale6 a (iota v)) (scale6 b (iota w)) := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · simp only [iota, add6, scale6, add3, scale3]
      grobner
    · apply Prod.ext <;> simp only [iota, add6, scale6, add3, scale3] <;> grobner

private theorem hLabel_linear (e : V3 R) (a b : R) :
    hLabel e p u (add6 (scale6 a v) (scale6 b w)) =
      a * hLabel e p u v + b * hLabel e p u w := by
  simp only [hLabel, symProd, rhoX, rhoY, nuX, nuY, add6, scale6,
    dot_add_right, dot_scale_right]
  grobner

private theorem kLabel_linear (e : V3 R) (a b : R) :
    kLabel e p u (add6 (scale6 a v) (scale6 b w)) =
      a * kLabel e p u v + b * kLabel e p u w := by
  simp only [kLabel, symProd, rhoX, rhoY, add6, scale6, dot_add_right, dot_scale_right]
  grobner

theorem initial_linear (a b : R) :
    initial t p u (add6 (scale6 a v) (scale6 b w)) =
      a * initial t p u v + b * initial t p u w := by
  simp only [initial, iota_combine, hLabel_linear, kLabel_linear, star_add_right,
    star_scale_right]
  simp only [rhoY, add6, scale6, dot_add_right, dot_scale_right]
  grobner

theorem deformed_linear (a b : R) :
    deformed t r p P u (add6 (scale6 a v) (scale6 b w)) =
      a * deformed t r p P u v + b * deformed t r p P u w := by
  simp only [deformed, initial_linear]
  simp only [pTerm, qTerm, symProd, lam, rhoY, add6, scale6, dot_add_right, dot_scale_right]
  grobner

theorem deformed_origin : deformed 0 0 p P u v = star p u v := by
  unfold deformed initial
  grobner

end Hopf.Ambient
