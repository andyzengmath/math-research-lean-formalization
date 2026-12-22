module

public import GlobalResolutions.AffineEdgeODE
public import GlobalResolutions.AffineBoundary

@[expose] public section

/-!
# Undoing the flat correction along a segment

Equivariance transports the generator at the fixed base point through
the moving potential. This cancels the correction in the derivative
of the product, with the initial inverse on the right.
-/

open NormedSpace Set
open scoped Matrix Matrix.Norms.Operator
open GlobalResolutions.Kernel.Bar

noncomputable section

namespace GlobalResolutions.Affine

theorem boundary_deriv (m : Plane) {h : ℝ → ℝ} {w t : ℝ} {I : Set ℝ}
    (dh : HasDerivWithinAt h w I t) :
    HasDerivWithinAt (fun s => (boundary m (h s)).matrix)
      (w • (Z m * (boundary m (h t)).matrix)) I t := by
  simp only [← exp_boundary]
  exact (hasDerivAt_exp_smul_const' (Z m) (h t)).scomp_hasDerivWithinAt t dh

private theorem gauge_cancel (A : Mat₂) (g : PosAff) (m : Plane) (w : ℝ) (B : Mat₂) :
    (A - w • Z (g • m)) * g.matrix * B + g.matrix * (w • (Z m * B)) = A * (g.matrix * B) := by
  have hz : g.matrix * Z m = Z (g • m) * g.matrix := Z_equivariant g m
  rw [sub_mul, sub_mul, mul_smul_comm, ← mul_assoc g.matrix, hz,
    smul_mul_assoc, smul_mul_assoc, sub_add_cancel, mul_assoc]

/-- Differentiate the product in the ambient matrix algebra. The
constant k can supply arbitrary right initial normalization. -/
theorem gauge_product_deriv (m : Plane) (k : PosAff) {g : ℝ → PosAff} {h : ℝ → ℝ}
    {A : Mat₂} {w t : ℝ} {I : Set ℝ}
    (dg : HasDerivWithinAt (fun s => (g s).matrix)
      ((A - w • Z (g t • m)) * (g t).matrix) I t)
    (dh : HasDerivWithinAt h w I t) :
    HasDerivWithinAt (fun s => (g s * boundary m (h s) * k).matrix)
      (A * (g t * boundary m (h t) * k).matrix) I t := by
  have hd := (dg.mul (boundary_deriv m dh)).mul_const k.matrix
  rw [gauge_cancel, mul_assoc A] at hd
  simp only [PosAff.matrix_mul]
  exact hd

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {S : Set V} {p q : V} {a b ξ ζ u : OneForm V} {g : V → PosAff}

/-- Transport for the original edge equation, up to every time in
the closed interval. The potential g solves the corrected equation. -/
theorem edgeSolution_gauge (m : Plane) (cv : Convex ℝ S) (hp : p ∈ S) (hq : q ∈ S)
    (ha : Extends S a) (hb : Extends S b) (hu : Extends S u)
    (hg : HasLogDerivative S ξ ζ g)
    (hc : ∀ z ∈ S, ∀ v, formMatrix ξ ζ z v = formMatrix a b z v - u z v • Z (g z • m))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    edgeSolution p q a b t =
      g (edgePoint p q t) * boundary m (edgeIntegral p q u t) * (g p)⁻¹ := by
  let P := fun s => (g (edgePoint p q s) * boundary m (edgeIntegral p q u s) * (g p)⁻¹).matrix
  have hi : P 0 = 1 := by simp [P, PosAff.matrix_one]
  apply PosAff.matrix_injective
  symm
  refine edgeSolution_unique cv hp hq ha hb hi ?_ ht
  intro s hs
  have hm := edgePoint_mapsTo cv hp hq
  have dg := hg.along hm hs (edgePoint_deriv p q s).hasDerivWithinAt
  rw [hc _ (hm hs)] at dg
  exact gauge_product_deriv (g := g ∘ edgePoint p q) m (g p)⁻¹ dg
    (edgeIntegral_deriv cv hp hq hu hs)

end GlobalResolutions.Affine
