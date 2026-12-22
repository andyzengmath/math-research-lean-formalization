module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Operator.Asymptotics
public import Submersion.Factorization.Lift.Splitting

/-!
# The rapid splitting theorem with Euclidean norms

The two maps take values in the real Euclidean spaces of the stated
dimensions. Their derivatives and zero extensions are vector-valued.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Asymptotics
open scoped ContDiff

namespace Submersion.Factorization.Lift

variable {p q : ℕ} {δ : ℝ}

def vector (a : Fin p → ℝ → ℝ) (x : ℝ) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (fun i ↦ a i x)

theorem vector_rapid {a : Fin p → ℝ → ℝ} (h : ∀ i, Rapid (a i)) :
    Rapid (vector a) := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin p ↦ ℝ)).symm.toContinuousLinearMap
  apply rapid_iff.mpr
  intro n
  exact (L.isBigO_comp (fun x i ↦ a i x) (𝓝 (0 : ℝ))).trans
    (isBigO_pi.mpr fun i ↦ rapid_iff.mp (h i) n)

structure FirstJet (δ : ℝ) (a : ℝ → EuclideanSpace ℝ (Fin p)) : Prop where
  vanish : ∀ x ≤ 0, a x = 0
  punctured : ContDiffOn ℝ ∞ a (Ioo 0 δ)
  extension : ContDiffOn ℝ 1 a (Ioo (-δ) δ)
  value_zero : a 0 = 0
  slope_zero : deriv a 0 = 0
  rapid : Rapid a
  rapid_deriv : Rapid (deriv a)

theorem vector_jet {a : Fin p → ℝ → ℝ} (pos : 0 < δ) (h : ∀ i, RapidFactor δ (a i)) :
    FirstJet δ (vector a) := by
  have ra := vector_rapid (a := a) fun i ↦ (h i).2.2.2.1
  have rd := vector_rapid (a := fun i ↦ deriv (a i)) fun i ↦ (h i).2.2.2.2
  have d : Rapid (deriv (vector a)) := by
    let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin p ↦ ℝ)).symm.toContinuousLinearMap
    intro n
    filter_upwards [rd n, Ioo_mem_nhds (neg_lt_zero.mpr pos) pos] with x hx hx'
    have dh : HasDerivAt (fun y i ↦ a i y) (fun i ↦ deriv (a i) x) x := by
      apply hasDerivAt_pi.mpr
      intro i
      exact (((h i).2.2.1.contDiffAt (isOpen_Ioo.mem_nhds hx')).differentiableAt
        (by simp)).hasDerivAt
    have eq : deriv (vector a) x = vector (fun i ↦ deriv (a i)) x :=
      (L.hasFDerivAt.comp_hasDerivAt x dh).deriv
    rwa [eq]
  refine ⟨fun x hx ↦ PiLp.ext (fun i ↦ (h i).1 x hx), ?_, ?_, ra.zero, d.zero, ra, d⟩
  · exact contDiffOn_euclidean.mpr fun i ↦ (h i).2.1
  · exact contDiffOn_euclidean.mpr fun i ↦ (h i).2.2.1

def total (a : ℝ → EuclideanSpace ℝ (Fin p)) (b : ℝ → EuclideanSpace ℝ (Fin q))
    (x : ℝ) := ‖a x‖ + ‖b x‖ + ‖deriv a x‖ + ‖deriv b x‖

theorem FirstJet.total_rapid {a : ℝ → EuclideanSpace ℝ (Fin p)}
    {b : ℝ → EuclideanSpace ℝ (Fin q)} (ha : FirstJet δ a) (hb : FirstJet δ b) :
    Rapid (total a b) := by
  apply rapid_iff.mpr
  intro n
  exact ((((rapid_iff.mp ha.rapid n).norm_left.add
    (rapid_iff.mp hb.rapid n).norm_left).add (rapid_iff.mp ha.rapid_deriv n).norm_left).add
      (rapid_iff.mp hb.rapid_deriv n).norm_left)

variable [NeZero p] [NeZero q] {F : Fin p → Fin q → ℝ → ℝ}

/-- Theorem II, including the displayed sum of four Euclidean norms. -/
theorem rapid_vectors (c : RankOneCurve δ F) :
    ∃ ε ∈ Ioc 0 δ, ∃ a : ℝ → EuclideanSpace ℝ (Fin p), ∃ b : ℝ → EuclideanSpace ℝ (Fin q),
      FirstJet ε a ∧ FirstJet ε b ∧
      (∀ x ∈ Ioo 0 ε, ∀ i j, F i j x = a x i * b x j) ∧
      ∀ N : ℕ, total a b =O[𝓝 0] (fun x ↦ x ^ N) := by
  obtain ⟨ε, he, a, b, ha, hb, eq⟩ := rapid_splitting δ F c
  have la := vector_jet he.1 ha
  have lb := vector_jet he.1 hb
  exact ⟨ε, he, vector a, vector b, la, lb, eq, rapid_iff.mp (la.total_rapid lb)⟩

/-- The bounds 2 and 1210 in the bounded lifting proposition follow even
with any prescribed positive upper bound on the sum of the four norms. -/
theorem bounded_vectors (c : RankOneCurve δ F) {r : ℝ} (hr : 0 < r) :
    ∃ ε ∈ Ioc 0 δ, ∃ a : ℝ → EuclideanSpace ℝ (Fin p), ∃ b : ℝ → EuclideanSpace ℝ (Fin q),
      ContDiffOn ℝ ∞ a (Ioo 0 ε) ∧ ContDiffOn ℝ ∞ b (Ioo 0 ε) ∧
      ∀ x ∈ Ioo 0 ε, (∀ i j, F i j x = a x i * b x j) ∧ total a b x < r := by
  obtain ⟨ε, he, a, b, ha, hb, eq, _⟩ := rapid_vectors c
  have near := ((ha.total_rapid hb 1).and (gt_mem_nhds hr)).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  obtain ⟨s, hs, sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp near
  have le : Ioo 0 (min s ε) ⊆ Ioo 0 ε := Ioo_subset_Ioo_right (min_le_right _ _)
  refine ⟨min s ε, ⟨lt_min hs he.1, (min_le_right _ _).trans he.2⟩, a, b, ha.punctured.mono le,
    hb.punctured.mono le, ?_⟩
  intro x hx
  obtain ⟨l, g⟩ := sub (Ioo_subset_Ioo_right (min_le_left _ _) hx)
  rw [pow_one, Real.norm_of_nonneg hx.1.le] at l
  exact ⟨eq x (le hx), ((le_abs_self _).trans l).trans_lt g⟩

end Submersion.Factorization.Lift
