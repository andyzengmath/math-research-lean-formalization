module

public import Submersion.Interval.Fractions.Shift

/-!
# Quadratic expansion with a weighted error term

After n+1 divided differences the residual has an affine multiplier.
Both coefficients gain powers of the radius, while the vector-valued
function it multiplies stays bounded through the desired order.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Fractions

open Local

variable {a z c β ρ B K : ℝ} {m n : ℕ}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {f : ℝ → V}

def stretch (a : ℝ) := a+1+(a+1)

theorem shift_uniform (ha : 0 < a) (hz : |z| ≤ a+1) (m : ℕ) :
    Bound (window a) m (fun t ↦ t-z) (stretch a) :=
  (shift_bound ha m z).weaken (add_le_add_right hz _)

def Approx (a z β ρ : ℝ) (m n : ℕ) (B K : ℝ) (f : ℝ → V) : Prop :=
  ∃ (G R : ℝ → V) (u v : V) (α γ : ℝ),
    Bound (window a) m G K ∧ Bound (window a) m R B ∧ ‖u‖ ≤ K ∧ ‖v‖ ≤ K ∧
    Rational.Small ρ (n+1) K α γ ∧
    ∀ t ∈ window a, f t = quad z β t • G t + (u + (t-z) • v) + (α + (t-z)*γ) • R t

theorem first_approx (ha : 0 < a) (h : Radius a z c β ρ)
    (b : Bound (window a) (m+1) f B) : Approx a z β ρ m 0 B (max 1 B) f := by
  have p := h.positive
  have k : 0 ≤ max 1 B := zero_le_one.trans (le_max_left _ _)
  have l : Rational.Small ρ 1 1 (z-c) 1 := by
    constructor
    · simpa [Real.norm_eq_abs] using h.real
    simp
  refine ⟨fun _ ↦ 0, divided c f, f c, 0, z-c, 1, Bound.zero k,
    divided_bound ha h.center.mem b, (value b h.center.mem).trans (le_max_right _ _),
    by simp, l.weaken p.le (le_max_left _ _), ?_⟩
  intro t ht
  rw [← sub_add_cancel (f t) (f c), identity ha h.center.mem b ht]
  module

def grow (a : ℝ) (m : ℕ) (B K : ℝ) :=
  max (B+2*K) (2^m * stretch a * K + K + 2^m * K * B)

theorem next_approx (ha : 0 < a) (h : Radius a z c β ρ) (k : 0 ≤ K)
    (b : Bound (window a) (m+(n+1+1)) f B)
    (u : Approx a z β ρ m n B K (divided c f)) :
    Approx a z β ρ m (n+1) B (grow a m B K) f := by
  obtain ⟨G, R, u, v, α, γ, bg, br, bu, bv, s, eq⟩ := u
  have hb := h.imag.trans h.high
  have le : 2*K ≤ grow a m B K :=
    (le_add_of_nonneg_left b.jets.1).trans (le_max_left _ _)
  have kd : ∀ w : V, ‖w‖ ≤ K → ‖(z-c) • w‖ ≤ K := by
    intro w l
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) h.center.gap).trans l
  have kb : ‖β^2 • v‖ ≤ K := by
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ h.pos.le hb)).trans bv
  have kj := (h.unweighted k s).2
  have sc := shift_uniform ha ((abs_le.mpr h.center.mem).trans
    (show a ≤ a+1 by linarith)) m
  have next := ((sc.smul bg).add (constant_bound m bv)).add ((constant_bound m kj).smul br)
  refine ⟨_, R, f c + ((z-c) • u - β^2 • v), u + (z-c) • v,
    (z-c) • α - β^2 • γ, α + (z-c) • γ, next.weaken (le_max_right _ _), br,
    ?_, ?_, (h.contract s).weaken h.positive.le le, ?_⟩
  · apply le_trans _ (le_max_left _ _)
    exact (norm_add_le _ _).trans (add_le_add (value b h.center.mem)
      ((norm_sub_le _ _).trans (by linarith [kd u bu])))
  · exact (norm_add_le _ _).trans ((add_le_add bu (kd _ bv)).trans (by linarith))
  intro t ht
  rw [← sub_add_cancel (f t) (f c), identity ha h.center.mem b ht, eq t ht]
  simp only [quad, smul_eq_mul]
  module

theorem approximation (ha : 0 < a) (m n : ℕ) (pb : 0 ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z c β ρ, Radius a z c β ρ →
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (f : ℝ → V),
      Bound (window a) (m+(n+1)) f B → Approx a z β ρ m n B K f := by
  induction n with
  | zero =>
    exact ⟨max 1 B, pb.trans (le_max_right _ _), fun _ _ _ _ h _ _ _ _ _ ↦ first_approx ha h⟩
  | succ n ih =>
    obtain ⟨K, k, step⟩ := ih
    refine ⟨grow a m B K, le_trans (by positivity) (le_max_left _ _), ?_⟩
    intro z c β ρ h V _ _ _ f b
    exact next_approx ha h k b
      (step z c β ρ h V _ (divided_bound ha h.center.mem (n := m+(n+1)) b))

end Submersion.Interval.Fractions
