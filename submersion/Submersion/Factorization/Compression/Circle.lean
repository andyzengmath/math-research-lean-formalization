module

public import Submersion.Factorization.Compression.Primitive
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.LinearCombination

/-!
# Acceleration of the replacement unit curve in the plane
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Compression

open Real

abbrev Space (p : ℕ) := EuclideanSpace ℝ (Fin p)

def pair (a b : ℝ) : Space 2 := WithLp.toLp 2 ![a,b]

theorem pair_sq (a b : ℝ) : ‖pair a b‖^2 = a^2 + b^2 := by
  simp [EuclideanSpace.norm_sq_eq, pair, Fin.sum_univ_two, Real.norm_eq_abs]

theorem pair_deriv {f g : ℝ → ℝ} {a b x : ℝ} (u : HasDerivAt f a x) (v : HasDerivAt g b x) :
    HasDerivAt (fun t ↦ pair (f t) (g t)) (pair a b) x := by
  have d : HasDerivAt (fun t ↦ ![f t,g t]) ![a,b] x := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact u
    · exact v
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap
  exact L.hasFDerivAt.comp_hasDerivAt x d

def circle (φ : ℝ → ℝ) (t : ℝ) := pair (cos (φ t)) (sin (φ t))

variable {I : Set ℝ} {h φ : ℝ → ℝ} {x : ℝ}

theorem Phase.velocity (p : Phase I h φ) (hx : x ∈ I) :
    deriv (circle φ) x = pair (-sin (φ x) * h x) (cos (φ x) * h x) :=
  (pair_deriv (p.slope _ hx).cos (p.slope _ hx).sin).deriv

theorem Phase.motion (p : Phase I h φ) : Motion I (circle φ) h := by
  refine ⟨⟨p.op, contDiffOn_euclidean.mpr ?_, ?_⟩, p.speed, ?_⟩
  · intro i
    fin_cases i
    · exact p.regular.cos
    · exact p.regular.sin
  · intro t _
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 2 ≠ 0)).mp
    rw [circle, pair_sq, cos_sq_add_sin_sq, one_pow]
  intro x hx
  rw [p.velocity hx, pair_sq, mul_pow, mul_pow, neg_sq, ← add_mul, sin_sq_add_cos_sq, one_mul]

theorem Phase.acceleration (p : Phase I h φ) (hx : x ∈ I) :
    ‖deriv (deriv (circle φ)) x‖^2 = h x ^ 4 + deriv h x ^ 2 := by
  have near : deriv (circle φ) =ᶠ[𝓝 x]
      fun t ↦ pair (-sin (φ t) * h t) (cos (φ t) * h t) :=
    (p.op.eventually_mem hx).mono fun _ ht ↦ p.velocity ht
  have d := p.slope x hx
  have dh := ((p.speed.contDiffAt (p.op.mem_nhds hx)).differentiableAt one_ne_zero).hasDerivAt
  rw [near.deriv_eq, (pair_deriv (d.sin.fun_neg.fun_mul dh) (d.cos.fun_mul dh)).deriv, pair_sq]
  linear_combination (h x ^ 4 + deriv h x ^ 2) * cos_sq_add_sin_sq (φ x)

end Submersion.Factorization.Compression
