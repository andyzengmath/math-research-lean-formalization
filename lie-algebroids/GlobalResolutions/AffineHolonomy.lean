module

public import GlobalResolutions.AffineGauge
public import GlobalResolutions.AffineMC

@[expose] public section

/-!
# Holonomy of the original affine Maurer–Cartan simplex

The edge solution is defined from a and b, independently of the center.
For every center the normalized corrected potential and one integral of
the radial primitive recover that same solution.
-/

open NormedSpace Set
open scoped Matrix Matrix.Norms.Operator ContDiff Manifold
open GlobalResolutions.Kernel GlobalResolutions.Kernel.Bar

noncomputable section

namespace GlobalResolutions.Affine

theorem edgeIntegral_reverse {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p q : V) (u : OneForm V) : edgeIntegral q p u 1 = -edgeIntegral p q u 1 := by
  have h (t : ℝ) : edgePoint p q (1 - t) = edgePoint q p t := by
    unfold edgePoint
    rw [sub_smul, one_smul, ← add_sub_assoc, add_sub_cancel, ← neg_sub q p, smul_neg]
    exact sub_eq_add_neg _ _
  have e := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun s => u (edgePoint p q s) (q - p)) 1
  simp only [h, sub_self, sub_zero] at e
  unfold edgeIntegral
  rw [← e]
  simp_rw [← neg_sub q p, map_neg, intervalIntegral.integral_neg]

namespace MCSimplex

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {n : ℕ}

variable (s : MCSimplex E M n)

def point (r : M) (p : Times n) : Plane := (s.x (r, p), s.y (r, p))

def normalized (o : Times n) (r : M) (z : Times n) : PosAff := s.solution o (fun _ => 1) (r, z)

def holonomy (r : M) (p q : Times n) : PosAff :=
  edgeHolonomy p q (s.a.curry r) (s.b.curry r)

@[simp] theorem normalized_center (o : Times n) (r : M) : s.normalized o r o = 1 :=
  potential_initial _ _ _ _

@[simp] theorem holonomy_refl (r : M) (p : Times n) : s.holonomy r p p = 1 :=
  edgeHolonomy_refl _ _ _

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  {o p q : Times n}

theorem holonomy_smooth (hp : p ∈ ordered n) (hq : q ∈ ordered n) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun r => (s.holonomy r p q).a) ∧
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun r => (s.holonomy r p q).b) :=
  edgeHolonomy_smooth (convex_ordered n) hp hq s.smooth_a s.smooth_b

/-- The gauge formula at every intermediate time, including both
endpoints. The center need not lie on the segment. -/
theorem gauged_edge (ho : o ∈ ordered n) (hp : p ∈ ordered n) (hq : q ∈ ordered n)
    (r : M) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let g := s.normalized o r
    let u := (s.primitive o).curry r
    edgeSolution p q (s.a.curry r) (s.b.curry r) t =
      g (edgePoint p q t) * boundary (s.point r o) (edgeIntegral p q u t) * (g p)⁻¹ := by
  obtain ⟨hu, _, _, _, _, _, _, slices⟩ :=
    s.flat_solution ho (fun _ => 1) contMDiff_const contMDiff_const
  obtain ⟨hc, _, _, hd, _, _, orbit⟩ := slices r
  refine edgeSolution_gauge (s.point r o) (convex_ordered n) hp hq
    (s.smooth_a.slice r) (s.smooth_b.slice r) (hu.slice r) hd ?_ ht
  intro z hz v
  have e := orbit z hz
  rw [inv_one, one_smul] at e
  rw [hc]
  exact congrArg (fun m => formMatrix (s.a.curry r) (s.b.curry r) z v -
    s.primitive o (r, z) v • Z m) e

theorem gauged_holonomy (ho : o ∈ ordered n) (hp : p ∈ ordered n) (hq : q ∈ ordered n)
    (r : M) :
    let g := s.normalized o r
    let u := (s.primitive o).curry r
    s.holonomy r p q = g q * boundary (s.point r o) (edgeIntegral p q u 1) * (g p)⁻¹ := by
  simpa only [edgePoint_one, holonomy, edgeHolonomy] using s.gauged_edge ho hp hq r (right_mem_Icc.mpr zero_le_one)

/-- Equation (affine-gauged-holonomy) with the actual matrix exponential
and the positively parametrized integral from p to q. -/
theorem gauged_holonomy_matrix (ho : o ∈ ordered n) (hp : p ∈ ordered n) (hq : q ∈ ordered n)
    (r : M) :
    let g := s.normalized o r
    (s.holonomy r p q).matrix = (g q).matrix *
      exp ((∫ t in (0 : ℝ)..1, s.primitive o (r, edgePoint p q t) (q - p)) • Z (s.point r o)) *
        (g p)⁻¹.matrix := by
  rw [s.gauged_holonomy ho hp hq, PosAff.matrix_mul, PosAff.matrix_mul, exp_boundary]
  rfl

/-- On an edge issuing from the center the integral vanishes. -/
theorem root_holonomy (ho : o ∈ ordered n) (hp : p ∈ ordered n) (r : M) :
    s.holonomy r o p = s.normalized o r p := by
  have he : edgeIntegral o p ((s.primitive o).curry r) 1 = 0 := by
    have h : EqOn (fun t => s.primitive o (r, edgePoint o p t) (p - o)) (fun _ => 0)
        (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]
      exact fun _ ht => radialTwo_edge (convex_ordered n) ho
        (extends_differentiable (s.smooth_β.slice r)).continuousOn hp ht
    exact (intervalIntegral.integral_congr h).trans (by simp)
  rw [s.gauged_holonomy ho ho hp, he, boundary_zero, s.normalized_center, inv_one, mul_one,
    mul_one]

theorem holonomy_base (hp : p ∈ ordered n) (hq : q ∈ ordered n) (r : M) :
    s.point r q = s.holonomy r p q • s.point r p := by
  rw [s.root_holonomy hp hq]
  obtain ⟨_, _, _, _, _, _, _, slices⟩ :=
    s.flat_solution hp (fun _ => 1) contMDiff_const contMDiff_const
  obtain ⟨_, _, _, _, _, _, orbit⟩ := slices r
  have e := orbit q hq
  rw [inv_one, one_smul] at e
  exact e

theorem holonomy_reverse (hp : p ∈ ordered n) (hq : q ∈ ordered n) (r : M) :
    s.holonomy r q p = (s.holonomy r p q)⁻¹ := by
  rw [s.gauged_holonomy hp hq hp, edgeIntegral_reverse, boundary_neg,
    s.gauged_holonomy hp hp hq, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]

/-- The rooted composition law with the negative opposite-edge integral.
Identifying that integral with a surface integral is a separate step. -/
theorem rooted_composition (ho : o ∈ ordered n) (hp : p ∈ ordered n) (hq : q ∈ ordered n)
    (r : M) :
    s.holonomy r o q = s.holonomy r p q * s.holonomy r o p *
      boundary (s.point r o) (-edgeIntegral p q ((s.primitive o).curry r) 1) := by
  rw [s.root_holonomy ho hq, s.root_holonomy ho hp, s.gauged_holonomy ho hp hq,
    inv_mul_cancel_right, boundary_neg, mul_inv_cancel_right]

end MCSimplex
end GlobalResolutions.Affine
