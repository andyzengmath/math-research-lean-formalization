module

public import Submersion.Interval.Rational.Spectral
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Complex-linear operations on the real Hilbert sum

Work with real and imaginary parts. Commutation with a quarter turn
characterizes the block form needed for the spectral projection.
-/

@[expose] public section

noncomputable section

namespace Submersion.Interval.Local.Rational

open Module
open scoped InnerProductSpace

abbrev Twin (E : Type) := WithLp 2 (E × E)

def pair {E : Type} (x y : E) : Twin E := WithLp.toLp 2 (x, y)

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def reL (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Twin E →ₗ[ℝ] E :=
  (WithLp.fstL 2 ℝ E E).toLinearMap

def imL (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Twin E →ₗ[ℝ] E :=
  (WithLp.sndL 2 ℝ E E).toLinearMap

def axis (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : E →ₗ[ℝ] Twin E :=
  (WithLp.linearEquiv 2 ℝ (E × E)).symm.toLinearMap.comp (LinearMap.inl ℝ E E)

def coupled (A B : E →ₗ[ℝ] F) : Twin E →ₗ[ℝ] Twin F :=
  (WithLp.linearEquiv 2 ℝ (F × F)).symm.toLinearMap.comp
    (((A.comp (reL E)) - B.comp (imL E)).prod (B.comp (reL E) + A.comp (imL E)))

def turn (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Twin E →ₗ[ℝ] Twin E :=
  coupled 0 LinearMap.id

theorem coupled_apply (A B : E →ₗ[ℝ] F) (x y : E) :
    coupled A B (pair x y) = pair (A x - B y) (B x + A y) := rfl

theorem axis_apply (x : E) : axis E x = pair x 0 := rfl

theorem turn_apply (x y : E) : turn E (pair x y) = pair (-y) x := by
  simp [turn, coupled_apply]

theorem turn_inner (u v : Twin E) : ⟪turn E u, v⟫_ℝ = -⟪u, turn E v⟫_ℝ := by
  change ⟪turn E (pair u.fst u.snd), pair v.fst v.snd⟫_ℝ =
    -⟪pair u.fst u.snd, turn E (pair v.fst v.snd)⟫_ℝ
  rw [turn_apply, turn_apply]
  simp only [pair, WithLp.prod_inner_apply, inner_neg_left, inner_neg_right]
  ring

theorem coupled_turn (A B : E →ₗ[ℝ] F) (u : Twin E) :
    coupled A B (turn E u) = turn F (coupled A B u) := by
  change coupled A B (turn E (pair u.fst u.snd)) =
    turn F (coupled A B (pair u.fst u.snd))
  rw [turn_apply, coupled_apply, coupled_apply, turn_apply]
  simp only [map_neg]
  congr 1 <;> abel

theorem resolve (u : Twin E) :
    u = axis E u.fst + turn E (axis E u.snd) := by
  rw [axis_apply, axis_apply, turn_apply]
  apply WithLp.ofLp_injective 2
  apply Prod.ext <;> simp [pair]

omit [InnerProductSpace ℝ E] in
theorem pair_le (x y : E) : ‖pair x y‖ ≤ ‖x‖ + ‖y‖ := by
  rw [WithLp.prod_norm_eq_of_L2]
  change √(‖x‖^2 + ‖y‖^2) ≤ _
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity, by nlinarith [mul_nonneg (norm_nonneg x) (norm_nonneg y)]⟩

theorem twin_dim [FiniteDimensional ℝ E] :
    finrank ℝ (Twin E) = finrank ℝ E + finrank ℝ E := by
  rw [(WithLp.linearEquiv 2 ℝ (E × E)).finrank_eq, Module.finrank_prod]

structure Invariant (P : Twin E →ₗ[ℝ] Twin E) : Prop where
  symm : P.IsSymmetric
  idem : ∀ x, P (P x) = P x
  rotate : ∀ x, P (turn E x) = turn E (P x)

theorem spectral_invariant [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (A B : E →ₗ[ℝ] F) (δ : ℝ) : Invariant (Separate.proj (coupled A B) δ) := by
  let X := coupled A B
  have comm (x) : Separate.gram X (turn E x) = turn E (Separate.gram X x) := by
    apply ext_inner_right ℝ
    intro y
    rw [Separate.energy, turn_inner, Separate.energy]
    unfold X
    rw [coupled_turn, turn_inner, coupled_turn]
  have h := Separate.symmetric X
  exact ⟨Modes.cut_symm h _, Modes.cut_idem h _, Modes.cut_commute h _ _ comm⟩

end Submersion.Interval.Local.Rational
