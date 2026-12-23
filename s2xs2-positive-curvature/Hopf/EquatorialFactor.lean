import Hopf.ShapeContraction
import Hopf.FactorRegularity

/-!
# Vanishing of the divided angular symbols at zero tilt

At nonzero time, use the exact time factor and the equatorial connection.
At time zero the two normal covectors of each symbol vanish because both
axis labels vanish.
-/

noncomputable section
namespace Hopf.Ambient.Deformation

attribute [local irreducible] chartMetric angularGamma gamma

theorem tilt_zero {z : Anchor} (h : tiltSq z = 0) : dot eA z.2 = 0 ∧ dot eB z.2 = 0 := by
  unfold tiltSq at h
  constructor <;> nlinarith [sq_nonneg (dot eA z.2), sq_nonneg (dot eB z.2)]

private theorem polar_coordinates {z : Anchor} (hz : z ∈ anchors) (h : tiltSq z = 0) :
    zs z.1 = 0 ∧ zt z.1 = 0 ∧
      U z = z.2.2.2 • Eu z.1 ∧ V z = z.2.2.2 • Ev z.1 := by
  obtain ⟨a, b⟩ := tilt_zero h
  have m := hz.2.1
  have x := hz.2.2.1
  have y := hz.2.2.2
  simp only [eA, eB, dot, one_mul, zero_mul, add_zero, zero_add] at a b
  simp [dot, a, b] at m x y
  have hn : z.2.2.2 ≠ 0 := by intro e; simp [e] at m
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [zs, dot, eC] using x.resolve_left hn
  · simpa [zt, dot, eC] using y.resolve_left hn
  · ext <;> simp [U, Eu, eC, torusU, zero3, cross, a, b]
  · ext <;> simp [V, Ev, eC, torusV, zero3, cross, a, b]

theorem equator_symbols {t : ℝ} {z : Anchor} (ht : Admissible t 0)
    (hz : z ∈ anchors) (h : tiltSq z = 0) :
    let W := angularGamma t z.1
    W (U z) (U z) = 0 ∧ W (U z) (V z) = 0 ∧ W (V z) (V z) = 0 := by
  by_cases ht0 : t = 0
  · subst t
    obtain ⟨a, b⟩ := tilt_zero h
    obtain ⟨hu, hw, hv⟩ := normal_columns hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
    have inj := (chartMetric_positive admissible_zero hz.1).invertible.injective
    dsimp only [U, V]
    simp only [a, b, neg_zero, zero_mul, add_zero, sub_zero] at hu hw hv
    refine ⟨?_, ?_, ?_⟩ <;> apply inj <;> rw [map_zero] <;> apply ContinuousLinearMap.ext
    · exact hu
    · exact hw
    · exact hv
  obtain ⟨hs, ht', hu, hv⟩ := polar_coordinates hz h
  have eq (u v : E) (a : u = U z ∨ u = V z) (b : v = U z ∨ v = V z) :
      angularGamma t z.1 u v = 0 := by
    have g := gamma_factor t hz.1 hz.2.1 hz.2.2.1 hz.2.2.2 a b
    have zero : gamma (chartMetric t 0 z.1) 0 u v = 0 := by
      have k := equator_gamma ht z.1 hz.1 hs ht'
      rcases a with rfl | rfl <;> rcases b with rfl | rfl <;>
        simp only [hu, hv, map_smul, smul_apply, k _ _ (.inl rfl) (.inl rfl),
          k _ _ (.inl rfl) (.inr rfl), k _ _ (.inr rfl) (.inl rfl),
          k _ _ (.inr rfl) (.inr rfl), smul_zero]
    exact (smul_eq_zero.mp (g.symm.trans zero)).resolve_left (pow_ne_zero _ ht0)
  exact ⟨eq _ _ (.inl rfl) (.inl rfl), eq _ _ (.inl rfl) (.inr rfl),
    eq _ _ (.inr rfl) (.inr rfl)⟩

end Hopf.Ambient.Deformation
