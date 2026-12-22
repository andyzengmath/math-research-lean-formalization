module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Linear maps prescribed separately on the real eigenspaces

The prescribed operation may depend on the eigenvalue and can take
values in another space. The evaluation rule applies to every vector
in the eigenspace, including eigenvalues of higher multiplicity.
-/

@[expose] public section

noncomputable section

namespace Submersion.Interval.Local.Rational

open Module
open scoped InnerProductSpace

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {A : E →ₗ[ℝ] E}

namespace Modes

variable (h : A.IsSymmetric)

abbrev basis := h.eigenvectorBasis (rfl : finrank ℝ E = finrank ℝ E)
abbrev weight := h.eigenvalues (rfl : finrank ℝ E = finrank ℝ E)

theorem unit (i : Fin (finrank ℝ E)) : ‖basis h i‖ = 1 := (basis h).orthonormal.norm_eq_one i

theorem eigen (i : Fin (finrank ℝ E)) : A (basis h i) = weight h i • basis h i := by
  exact h.apply_eigenvectorBasis rfl i

theorem expand (v : E) : ∑ i, ⟪basis h i, v⟫_ℝ • basis h i = v := by
  simpa only [OrthonormalBasis.repr_apply_apply] using (basis h).sum_repr v

theorem map_expand (T : E →ₗ[ℝ] F) (v : E) :
    ∑ i, ⟪basis h i, v⟫_ℝ • T (basis h i) = T v := by
  simpa only [map_sum, map_smul] using congrArg T (expand h v)

def assemble (f : ℝ → E →ₗ[ℝ] F) : E →ₗ[ℝ] F :=
  ∑ i, (innerₛₗ ℝ (basis h i)).smulRight (f (weight h i) (basis h i))

theorem act (f : ℝ → E →ₗ[ℝ] F) {r : ℝ} {v : E} (e : A v = r • v) :
    assemble h f v = f r v := by
  rw [assemble, LinearMap.sum_apply, ← map_expand h (f r) v]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ⟪basis h i, v⟫_ℝ • f (weight h i) (basis h i) = _
  by_cases p : weight h i = r
  · rw [p]
  have z := h (basis h i) v
  rw [eigen, e, real_inner_smul_left, real_inner_smul_right] at z
  have orth := (mul_eq_zero.mp (show (weight h i - r) * ⟪basis h i, v⟫_ℝ = 0 by
    rw [sub_mul, z, sub_self])).resolve_left (sub_ne_zero.mpr p)
  rw [orth, zero_smul, zero_smul]

include h in
theorem ext (S T : E →ₗ[ℝ] F)
    (e : ∀ (r : ℝ) (v : E), ‖v‖ = 1 → A v = r • v → S v = T v) : S = T := by
  apply LinearMap.ext
  intro v
  rw [← map_expand h S v, ← map_expand h T v]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (_ • ·) (e _ _ (unit h i) (eigen h i))

include h in
theorem norm_on (T : E →ₗ[ℝ] F) {B : ℝ}
    (e : ∀ (r : ℝ) (v : E), ‖v‖ = 1 → A v = r • v → ‖T v‖ ≤ B) (v : E) :
    ‖T v‖ ≤ (finrank ℝ E : ℝ) * B * ‖v‖ := by
  rw [← map_expand h T v]
  refine (norm_sum_le _ _).trans ?_
  have b (i) : ‖⟪basis h i, v⟫_ℝ • T (basis h i)‖ ≤ B * ‖v‖ := by
    have c := norm_inner_le_norm (𝕜 := ℝ) (basis h i) v
    rw [unit, one_mul] at c
    rw [norm_smul, mul_comm B]
    exact mul_le_mul c (e _ _ (unit h i) (eigen h i)) (norm_nonneg _) (norm_nonneg _)
  simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc] using
    Finset.sum_le_card_nsmul Finset.univ _ _ (fun i _ ↦ b i)

end Modes

end Submersion.Interval.Local.Rational
