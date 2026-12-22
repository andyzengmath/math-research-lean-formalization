module

public import Submersion.Factorization.Squares

/-!
# Changes of sign across a vanishing jet

At a point where the jet vanishes, a curve equal locally to either
sign on the puncture inherits the prescribed finite regularity.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.ScalarAux

variable {I : Set ℝ} {g u : ℝ → ℝ} {n : ℕ}

def Signs (u g : ℝ → ℝ) : Prop :=
  ∀ᶠ x in 𝓝 (0 : ℝ), x ≠ 0 → (u =ᶠ[𝓝 x] g) ∨ (u =ᶠ[𝓝 x] -g)

theorem Signs.derivative (s : Signs u g) : Signs (deriv u) (deriv g) := by
  filter_upwards [s] with x hx ne
  rcases hx ne with a | b
  · exact Or.inl a.deriv
  · right
    filter_upwards [b.deriv] with t ht
    rw [ht]
    exact deriv.fun_neg

theorem Signs.zero (s : Signs u g) (e : u 0 = 0) (b : g 0 = 0)
    (d : HasDerivAt g 0 0) : HasDerivAt u 0 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at d ⊢
  simp only [zero_add, b, e, sub_zero, smul_zero] at d ⊢
  refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
  filter_upwards [s, d.def hc] with x hx bound
  by_cases h : x = 0
  · simp [h, e]
  rcases hx h with a | a
  · rwa [a.eq_of_nhds]
  · rwa [a.eq_of_nhds, Pi.neg_apply, norm_neg]

theorem regular_of_signs (op : IsOpen I) (pu : ContDiffOn ℝ ∞ u (I \ {0}))
    (s : Signs u g) (z : u 0 = 0) (sg : ContDiffAt ℝ (↑(n+1)) g 0)
    (v : ∀ j ≤ n+1, iteratedDeriv j g 0 = 0) : ContDiffOn ℝ n u I := by
  induction n generalizing u g
  all_goals
    have gd := (sg.differentiableAt (by simp)).hasDerivAt
    rw [show deriv g 0 = 0 by simpa using v 1 (by omega)] at gd
    have ud := s.zero z (by simpa using v 0 (by omega)) gd
    have dif : DifferentiableOn ℝ u I := by
      intro x hx
      apply DifferentiableAt.differentiableWithinAt
      by_cases h : x = 0
      · exact h.symm ▸ ud.differentiableAt
      · exact (pu.contDiffAt ((op.sdiff isClosed_singleton).mem_nhds
          ⟨hx, h⟩)).differentiableAt (by simp)
  case zero => simpa using dif.continuousOn
  case succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen op]
    exact ⟨dif, by simp, ih (pu.deriv_of_isOpen (op.sdiff isClosed_singleton) (by simp))
      s.derivative ud.deriv (sg.derivWithin (by simp)) fun j hj ↦ by
        rw [← iteratedDeriv_succ']
        exact v _ (by omega)⟩

end Submersion.Factorization.ScalarAux
