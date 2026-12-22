module

public import Submersion.Factorization.Lift.Slopes

/-!
# Bounded and rapid rank-one splittings in all finite dimensions

At the boundary of the high-speed region the two smooth amplitudes
already agree on a neighborhood. Thus the component choices give
smooth functions without any finiteness assumption at the endpoint.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Lift

variable {p q : ℕ} [NeZero p] [NeZero q] {δ ε x : ℝ} {F : Fin p → Fin q → ℝ → ℝ}
  {n : Fin p → ℝ → ℝ} {m : Fin q → ℝ → ℝ}

def Admissible (F : Fin p → Fin q → ℝ → ℝ) (ε : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ Ioo 0 ε, f =ᶠ[𝓝 x] small F ∨ (f =ᶠ[𝓝 x] large F ∧ Slow F x)

theorem select (h : Tail F δ ε) :
    ∃ a b, Admissible (rev F) ε a ∧ Admissible F ε b ∧
      ∀ x ∈ Ioo 0 ε, a x * b x = mag F x := by
  classical
  let a (x) := if rightLarge F ε x then small F x else large F x
  let b (x) := if rightLarge F ε x then large F x else small F x
  refine ⟨a, b, ?_, ?_, ?_⟩
  · intro x hx
    rw [small_rev, large_rev]
    by_cases hz : x ∈ zone F ε
    · by_cases r : rightLarge F ε x
      · left
        filter_upwards [rightLarge.local_const h hz] with y hy
        exact ite_eq_left (hy.mpr r)
      · refine Or.inr ⟨?_, (rightLarge.valid h hx).2 r⟩
        filter_upwards [rightLarge.local_const h hz] with y hy
        exact ite_eq_right (mt hy.mp r)
    · left
      filter_upwards [coincide h hx hz] with y hy
      simp [a, hy]
  · intro x hx
    by_cases hz : x ∈ zone F ε
    · by_cases r : rightLarge F ε x
      · refine Or.inr ⟨?_, (rightLarge.valid h hx).1 r⟩
        filter_upwards [rightLarge.local_const h hz] with y hy
        exact ite_eq_left (hy.mpr r)
      · left
        filter_upwards [rightLarge.local_const h hz] with y hy
        exact ite_eq_right (mt hy.mp r)
    · left
      filter_upwards [coincide h hx hz] with y hy
      simp [b, hy]
  · intro x hx
    unfold a b
    split
    · exact amplitudes h.curve (h.sub hx)
    · exact (mul_comm _ _).trans (amplitudes h.curve (h.sub hx))

theorem Admissible.smooth {f} (c : RankOneCurve δ F) (sub : Ioo 0 ε ⊆ Ioo 0 δ)
    (a : Admissible F ε f) : ContDiffOn ℝ ∞ f (Ioo 0 ε) := by
  intro x hx
  have mem := isOpen_Ioo.mem_nhds (sub hx)
  apply ContDiffAt.contDiffWithinAt
  rcases a x hx with eq | ⟨eq, _⟩
  · exact ((small_smooth c).contDiffAt mem).congr_of_eventuallyEq eq
  · exact ((large_smooth c).contDiffAt mem).congr_of_eventuallyEq eq

theorem Admissible.bound {f} (h : Tail F δ ε) (a : Admissible F ε f) (hx : x ∈ Ioo 0 ε) :
    |f x| ≤ 2 * count p q := by
  rcases a x hx with eq | ⟨eq, _⟩
  · rw [eq.eq_of_nhds, abs_of_pos (small_pos h.curve (h.sub hx))]
    exact (small_le h.curve (h.sub hx)).trans (value_le h hx)
  · rw [eq.eq_of_nhds, abs_of_pos (large_pos h.curve (h.sub hx))]
    exact value_le h hx

theorem Admissible.cost {f} (a : Admissible F ε f) (pol : Polar F δ n m)
    (hx : x ∈ Ioo 0 ε) (g : x ∈ Ioo 0 δ) (j) :
    |f x| * |deriv (m j) x| ≤
      2 * count p q * scale p q + scale p q * (200 * count p q ^ 2) := by
  rcases a x hx with eq | ⟨eq, slow⟩
  · rw [eq.eq_of_nhds, abs_of_pos (small_pos pol.curve g)]
    have s : 0 ≤ scale p q := zero_le_one.trans scale_one
    exact (pol.small_cost g j).trans (le_add_of_nonneg_right (by positivity))
  · rw [eq.eq_of_nhds, abs_of_pos (large_pos pol.curve g)]
    exact pol.large_cost g slow j

theorem Admissible.bounded {f} (a : Admissible F ε f) (pol : Polar F δ n m)
    (h : Tail F δ ε) (j) : BoundedFactor ε (fun x ↦ f x * m j x) := by
  have sf := a.smooth h.curve h.sub
  have sm := (pol.right j).mono h.sub
  obtain ⟨B, b⟩ := slopes h
  let C := 2 * count p q * scale p q + scale p q * (200 * count p q ^ 2)
  refine ⟨sf.mul sm, max (2 * count p q) (B + C), ?_⟩
  filter_upwards [Ioo_mem_nhdsGT h.pos] with x hx
  have unit := unit_bound (pol.right_unit x (h.sub hx)) j
  have slope : |deriv f x| ≤ B := by
    rcases a x hx with eq | ⟨eq, _⟩
    · rw [eq.deriv_eq]
      exact (b x hx).2
    · rw [eq.deriv_eq]
      exact (b x hx).1
  rw [Real.norm_eq_abs, abs_mul, ((dh sf hx).fun_mul (dh sm hx)).deriv, Real.norm_eq_abs]
  constructor
  · exact ((mul_le_of_le_one_right (abs_nonneg _) unit).trans (a.bound h hx)).trans
      (le_max_left _ _)
  · refine (abs_add_le _ _).trans (le_max_of_le_right ?_)
    rw [abs_mul, abs_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) unit).trans slope)
      (a.cost pol hx (h.sub hx) j)

/-- The bounded lifting proposition, in the form needed for scalar division. -/
theorem bounded_lifts : BoundedLifts p q := by
  intro δ F c
  obtain ⟨n, m, pol⟩ := polar c
  obtain ⟨ε, h⟩ := tail c
  obtain ⟨a, b, ha, hb, prod⟩ := select h
  refine ⟨ε, ⟨h.pos, by linarith [h.le, h.pos]⟩, fun i x ↦ a x * n i x,
    fun j x ↦ b x * m j x, ha.bounded pol.flip h.flip, hb.bounded pol h, ?_⟩
  intro x hx i j
  rw [pol.split x (h.sub hx), ← prod x hx]
  ring

/-- Theorem II. A single smooth pair and tail work for every decay power. -/
theorem rapid_splitting : RapidSplitting p q := rapid_of_bounded bounded_lifts

end Submersion.Factorization.Lift
