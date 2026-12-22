module

public import Submersion.Factorization.Gram
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# The Hilbert–Schmidt norm on a pair of columns

Use the Hilbert sum of two copies of the target. The associated bounded
operator from the Euclidean plane has an explicit adjoint.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Positive

open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {I : Set ℝ} {a b : ℝ → H}

omit [InnerProductSpace ℝ H] in
theorem rapid_pair (ha : Rapid a) (hb : Rapid b) :
    Rapid (fun t ↦ (a t, b t)) :=
  rapid_iff.mpr fun n ↦ (rapid_iff.mp ha n).prod_left (rapid_iff.mp hb n)

theorem rapid_congr {V : Type} [NormedAddCommGroup V] {u v : ℝ → V}
    (eq : u =ᶠ[𝓝 0] v) (h : Rapid v) : Rapid u := by
  intro n
  filter_upwards [eq, h n] with t ht le
  rwa [ht]

theorem pair_rate (op : IsOpen I) (mem : 0 ∈ I)
    (ha : DifferentiableOn ℝ a I) (hb : DifferentiableOn ℝ b I) :
    deriv (fun t ↦ (a t, b t)) =ᶠ[𝓝 0] fun t ↦ (deriv a t, deriv b t) := by
  filter_upwards [op.eventually_mem mem] with t ht
  have m := op.mem_nhds ht
  exact (((ha.differentiableAt m).hasDerivAt).prodMk
    ((hb.differentiableAt m).hasDerivAt)).deriv

theorem pair_jet (op : IsOpen I) (mem : 0 ∈ I) (ha : SecondJet I a) (hb : SecondJet I b) :
    SecondJet I (fun t ↦ WithLp.toLp 2 (a t, b t)) := by
  have d := pair_rate op mem (ha.regular.differentiableOn (by simp))
    (hb.regular.differentiableOn (by simp))
  have dif {u : ℝ → H} (h : SecondJet I u) : DifferentiableOn ℝ (deriv u) I :=
    (h.regular.deriv_of_isOpen op
      (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiableOn (by simp)
  have e := d.deriv.trans (pair_rate op mem (dif ha) (dif hb))
  have prod : SecondJet I (fun t ↦ (a t, b t)) :=
    ⟨ha.smooth.prodMk hb.smooth, ha.regular.prodMk hb.regular, rapid_pair ha.value hb.value,
      rapid_congr d (rapid_pair ha.velocity hb.velocity),
      rapid_congr e (rapid_pair ha.acceleration hb.acceleration)⟩
  exact prod.map (WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.toContinuousLinearMap op mem

abbrev Plane := WithLp 2 (ℝ × ℝ)

def columns (u : WithLp 2 (H × H)) : Plane →L[ℝ] H :=
  (WithLp.fstL 2 ℝ ℝ ℝ).smulRight u.fst + (WithLp.sndL 2 ℝ ℝ ℝ).smulRight u.snd

theorem columns_apply (u : WithLp 2 (H × H)) (z : Plane) :
    columns u z = z.fst • u.fst + z.snd • u.snd := rfl

theorem columns_norm (u : WithLp 2 (H × H)) :
    ‖u‖ = √(‖columns u (WithLp.toLp 2 (1, 0))‖^2 +
      ‖columns u (WithLp.toLp 2 (0, 1))‖^2) := by
  simp [columns_apply, WithLp.prod_norm_eq_of_L2]

variable [CompleteSpace H]

theorem columns_adjoint (u : WithLp 2 (H × H)) (x : H) :
    ContinuousLinearMap.adjoint (columns u) x =
      WithLp.toLp 2 (⟪u.fst, x⟫_ℝ, ⟪u.snd, x⟫_ℝ) := by
  apply ext_inner_right ℝ
  intro z
  rw [ContinuousLinearMap.adjoint_inner_left, columns_apply,
    inner_add_right, real_inner_smul_right, real_inner_smul_right,
    WithLp.prod_inner_apply, WithLp.ofLp_toLp]
  simp only [Real.inner_apply, real_inner_comm u.fst x, real_inner_comm u.snd x]
  rw [mul_comm z.fst, mul_comm z.snd]
  rfl

theorem columns_gram (u : WithLp 2 (H × H)) (x : H) :
    (columns u ∘L ContinuousLinearMap.adjoint (columns u)) x =
      ⟪u.fst, x⟫_ℝ • u.fst + ⟪u.snd, x⟫_ℝ • u.snd := by
  rw [ContinuousLinearMap.comp_apply, columns_adjoint, columns_apply]
  rfl

end Submersion.Factorization.Positive
