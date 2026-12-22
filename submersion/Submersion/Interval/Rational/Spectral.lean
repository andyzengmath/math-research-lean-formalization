module

public import Submersion.Interval.Rational.Modes
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Quantitative spectral separation without a gap hypothesis

The projection onto small singular values commutes with every symmetry
of the Gram operator. This includes the complex structure on a real
Hilbert sum. The norm estimates allow a dimension factor.
-/

@[expose] public section

noncomputable section

namespace Submersion.Interval.Local.Rational

open Module
open scoped InnerProductSpace

namespace Modes

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : E →ₗ[ℝ] E} (h : A.IsSymmetric)

def cut (t : ℝ) : E →ₗ[ℝ] E :=
  assemble h fun r ↦ if r ≤ t then LinearMap.id else 0

theorem cut_act (t : ℝ) {v : E} {r : ℝ} (e : A v = r • v) :
    cut h t v = if r ≤ t then v else 0 := by
  rw [cut, act h _ e]
  split <;> rfl

theorem cut_idem (t : ℝ) (v : E) : cut h t (cut h t v) = cut h t v := by
  have c : (cut h t).comp (cut h t) = cut h t := by
    apply ext h
    intro r x _ e
    rw [LinearMap.comp_apply, cut_act h t e]
    split
    · rw [cut_act h t e, ite_eq_left ‹r ≤ t›]
    · exact map_zero _
  exact DFunLike.congr_fun c v

theorem cut_symm (t : ℝ) : (cut h t).IsSymmetric := by
  intro x y
  simp only [cut, assemble, LinearMap.sum_apply, LinearMap.smulRight_apply, sum_inner,
    inner_sum, real_inner_smul_left, real_inner_smul_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split
  · change ⟪basis h i, x⟫_ℝ * ⟪basis h i, y⟫_ℝ = ⟪basis h i, y⟫_ℝ * ⟪x, basis h i⟫_ℝ
    rw [real_inner_comm (basis h i) x, mul_comm]
  · simp

theorem cut_commute (t : ℝ) (J : E →ₗ[ℝ] E) (e : ∀ v, A (J v) = J (A v)) (v : E) :
    cut h t (J v) = J (cut h t v) := by
  have c : (cut h t).comp J = J.comp (cut h t) := by
    apply ext h
    intro r x _ eq
    have ej : A (J x) = r • J x := by rw [e, eq, map_smul]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, cut_act h t ej, cut_act h t eq]
    split <;> simp
  exact DFunLike.congr_fun c v

end Modes

namespace Separate

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (X : E →ₗ[ℝ] F) {δ : ℝ}

def gram := (LinearMap.adjoint X).comp X

theorem symmetric : (gram X).IsSymmetric := LinearMap.isSymmetric_adjoint_comp_self X

def proj (δ : ℝ) := Modes.cut (symmetric X) (δ^2)

theorem energy (x y : E) : ⟪gram X x, y⟫_ℝ = ⟪X x, X y⟫_ℝ :=
  LinearMap.adjoint_inner_left X y (X x)

theorem eigen_sq {r : ℝ} {v : E} (unit : ‖v‖ = 1) (e : gram X v = r • v) :
    ‖X v‖^2 = r := by
  rw [← real_inner_self_eq_norm_sq, ← energy, e, real_inner_smul_left,
    real_inner_self_eq_norm_sq, unit, one_pow, mul_one]

theorem small (p : 0 < δ) (v : E) :
    ‖X (proj X δ v)‖ ≤ (finrank ℝ E : ℝ) * δ * ‖v‖ := by
  apply Modes.norm_on (symmetric X) (X.comp (proj X δ))
  intro r x unit e
  rw [LinearMap.comp_apply, proj, Modes.cut_act _ _ e]
  split
  · exact (sq_le_sq₀ (norm_nonneg _) p.le).mp ((eigen_sq X unit e).trans_le ‹r ≤ δ^2›)
  · simpa using p.le

theorem large_component (p : 0 < δ) (v : E) {r : ℝ} {x : E}
    (unit : ‖x‖ = 1) (e : gram X x = r • x) :
    δ * ‖⟪x, v⟫_ℝ • (x - proj X δ x)‖ ≤ ‖X v‖ := by
  rw [proj, Modes.cut_act _ _ e]
  split
  · simp
  rw [sub_zero, norm_smul, unit, mul_one]
  have l : δ < ‖X x‖ := (sq_lt_sq₀ p.le (norm_nonneg _)).mp
    (by rw [eigen_sq X unit e]; exact not_le.mp ‹¬r ≤ δ^2›)
  have h := norm_inner_le_norm (𝕜 := ℝ) (X x) (X v)
  rw [← energy, e, real_inner_smul_left, ← eigen_sq X unit e, norm_mul,
    Real.norm_of_nonneg (sq_nonneg _), sq, mul_assoc] at h
  exact (mul_le_mul_of_nonneg_right l.le (norm_nonneg _)).trans
    ((mul_le_mul_iff_of_pos_left (p.trans l)).mp h)

theorem large (p : 0 < δ) (v : E) :
    δ * ‖v - proj X δ v‖ ≤ (finrank ℝ E : ℝ) * ‖X v‖ := by
  let T := (LinearMap.id : E →ₗ[ℝ] E) - proj X δ
  let u (i) := Modes.basis (symmetric X) i
  change δ * ‖T v‖ ≤ _
  rw [← Modes.map_expand (symmetric X) T v]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) p.le).trans ?_
  rw [Finset.mul_sum]
  have e (i) : δ * ‖⟪u i, v⟫_ℝ • T (u i)‖ ≤ ‖X v‖ :=
    large_component X p v (Modes.unit (symmetric X) i) (Modes.eigen (symmetric X) i)
  simpa only [u, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    Finset.sum_le_card_nsmul Finset.univ _ _ (fun i _ ↦ e i)

end Separate

end Submersion.Interval.Local.Rational
