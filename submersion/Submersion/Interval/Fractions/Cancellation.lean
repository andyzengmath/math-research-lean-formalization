module

public import Submersion.Interval.Fractions.Secants

/-!
# Removing a true zero without changing the degree bound

Divide the numerator by the corresponding monic linear polynomial.
The two quotients agree off the center, and continuity fixes the
value at the center as well.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Fractions

open Local Polynomial

variable {a z : ℝ} {b r D : ℕ} {Z : ℝ → Mat b r}

theorem cancel_entry (ha : 0 < a) (hz : z ∈ window a)
    (h : Entries a D Z) (e : Z z = 0) :
    Entries a D (divided z Z) := by
  intro i j
  obtain ⟨P, Q, d, dq, eq⟩ := h i j
  have root : P.eval z = 0 := by
    have f := (eq z hz).2.eq_of_nhds
    rw [e, Pi.zero_apply, Pi.zero_apply] at f
    exact (div_eq_zero_iff.mp f.symm).resolve_right (eq z hz).1
  let R := dividedPoly P z
  have dr : R.natDegree ≤ D := by unfold R; rw [divided_degree]; omega
  refine ⟨R, Q, dr, dq, fun x hx ↦ ⟨(eq x hx).1, ?_⟩⟩
  have away : ∀ᶠ t in 𝓝[≠] x, t ≠ z := by
    by_cases p : x = z
    · subst x
      exact self_mem_nhdsWithin
    exact eventually_ne_nhdsWithin p
  have near : ∀ᶠ t in 𝓝[≠] x, divided z Z t i j = R.eval t / Q.eval t := by
    filter_upwards [away, eventually_nhdsWithin_of_eventually_nhds (eq x hx).2,
      eventually_nhdsWithin_of_eventually_nhds (closed_identity ha hz h.smooth hx)]
      with t ne ht he
    rw [e, sub_zero] at he
    have he' : Z t i j = (t-z) * divided z Z t i j :=
      congrFun (congrFun he i) j
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    rw [← he', ht, ← mul_div_assoc]
    simp only [R, divided_identity, root, sub_zero]
  have u : ContinuousAt (fun t ↦ divided z Z t i j) x :=
    (continuousAt_apply j _).comp
      ((continuousAt_apply i _).comp (closed_division_smooth ha hz h.smooth hx).continuousAt)
  have v : ContinuousAt (fun t ↦ R.eval t / Q.eval t) x :=
    (smooth_eval R).continuous.continuousAt.div
      (smooth_eval Q).continuous.continuousAt (eq x hx).1
  have atx := tendsto_nhds_unique_of_eventuallyEq
    u.continuousWithinAt v.continuousWithinAt near
  filter_upwards [eventually_nhdsWithin_iff.mp near] with t ht
  by_cases p : t = x
  · subst t
    exact atx
  exact ht p

end Submersion.Interval.Fractions
