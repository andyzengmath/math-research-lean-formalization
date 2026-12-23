import Hopf.NormalCommutator

/-!
# Displacement and slope blocks of the transverse differential

The derivative of the columns is taken before projecting to an entry. Thus the
coordinate formulas use the same directional derivatives as `firstPart`.
-/

noncomputable section

namespace Hopf.Ambient.Normal
open Surface

/-- Dual normal covariant derivative in direction `i`, for a column of value `c`
and directional derivative `c'`. -/
def dualD (g : Data) (i : Param) (c c' : Cov) : Cov :=
  c' - c.comp (g.B.inverse.comp (g.U i))

/-- Evaluation subtracts the contraction with the raised normal connection coefficient. -/
theorem dualD_apply (g : Data) (i : Param) (c c' : Cov) (v : Param) :
    dualD g i c c' v = c' v - c (g.B.inverse (g.U i v)) := rfl

/-- The Jacobi columns of a constant field use only its displacement. -/
theorem J_const (g : Data) (z x : Param) :
    J (fun _ ↦ g) (fun _ ↦ z) x = J₀ g (z, 0, 0) := by
  have dc (a : Param) : d a (fun _ : Param ↦ z) = fun _ ↦ 0 := by
    funext y
    simp [d]
  simp [J, columns, jacobi, J₀, dc, d]

/-- Displacement block of the transverse differential at an arbitrary column field. -/
theorem L_displacement (g : Data) (D : Param → Columns) (x z : Param) :
    L g D x (z, 0, 0) =
      κ * Ecol D x z + crossG g (D x) (J (fun _ ↦ g) (fun _ ↦ z) x) := by
  rw [J_const, crossG_comm g (D x)]
  simp [L, firstPart]

private theorem crossG_raised (g : Data) (hi : g.B.IsInvertible)
    (hs : ∀ a b, g.B a b = g.B b a) (C D : Columns) :
    crossG g C D = κ * (2 * D.2.1 (g.B.inverse C.2.1) -
      D.2.2 (g.B.inverse C.1) - D.1 (g.B.inverse C.2.2)) := by
  have swap (c f : Cov) : c (g.B.inverse f) = f (g.B.inverse c) := by
    calc
      c (g.B.inverse f) = g.B (g.B.inverse c) (g.B.inverse f) := by rw [hi.self_apply_inverse]
      _ = g.B (g.B.inverse f) (g.B.inverse c) := hs _ _
      _ = _ := by rw [hi.self_apply_inverse]
  rw [crossG_expand, swap C.2.1 D.2.1, swap C.1 D.2.2]
  ring

/-- The displacement and both slope blocks of the transverse differential.
The slope blocks are differences of dual covariant derivatives of the columns. -/
theorem L_blocks (g : Data) (hi : g.B.IsInvertible) (hs : ∀ a b, g.B a b = g.B b a)
    (D : Param → Columns) (x z u v : Param) :
    L g D x (z, u, v) =
      κ * Ecol D x z + crossG g (D x) (J (fun _ ↦ g) (fun _ ↦ z) x) +
        2 * κ * (dualD g eU (D x).2.2 (d eU D x).2.2 u -
          dualD g eV (D x).2.1 (d eV D x).2.1 u) +
        2 * κ * (dualD g eV (D x).1 (d eV D x).1 v -
          dualD g eU (D x).2.1 (d eU D x).2.1 v) := by
  rw [← L_displacement]
  simp [L, firstPart, crossG_raised g hi hs, J₀, dualD_apply, map_add]
  ring

end Hopf.Ambient.Normal
