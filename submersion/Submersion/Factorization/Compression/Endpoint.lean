module

public import Submersion.Factorization.Compression.Bounds

/-!
# C² extension at the common flat point

The input factor need only extend with two continuous derivatives.
Its first derivative is rapid and its second derivative vanishes.
These two facts suffice to extend the compressed curve.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Compression

open Submersion.Interval Interval.Local.Rational GramJets

variable {I : Set ℝ}

theorem extend_two {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {D : ℝ → V}
    (op : IsOpen I) (s : ContDiffOn ℝ 2 D (I \ {0})) (r : Rapid D) (v : Rapid (deriv D))
    (c : ContinuousAt (deriv (deriv D)) 0) : ContDiffOn ℝ 2 D I := by
  have o := op.sdiff (isClosed_singleton (x := (0:ℝ)))
  have first : ContDiffOn ℝ 1 (deriv D) (I \ {0}) := s.deriv_of_isOpen o (by norm_num)
  have second : ContDiffOn ℝ 0 (deriv (deriv D)) (I \ {0}) :=
    first.deriv_of_isOpen o (by simp)
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen op]
  refine ⟨?_, by simp, ?_⟩
  · intro x hx
    apply DifferentiableAt.differentiableWithinAt
    by_cases z : x = 0
    · subst x
      exact r.hasDerivAt.differentiableAt
    exact (s.contDiffAt (o.mem_nhds ⟨hx,z⟩)).differentiableAt (by simp)
  rw [← zero_add 1, contDiffOn_succ_iff_deriv_of_isOpen op, contDiffOn_zero]
  refine ⟨?_, by simp, ?_⟩
  · intro x hx
    apply DifferentiableAt.differentiableWithinAt
    by_cases z : x = 0
    · subst x
      exact v.hasDerivAt.differentiableAt
    exact (first.contDiffAt (o.mem_nhds ⟨hx,z⟩)).differentiableAt one_ne_zero
  intro x hx
  apply ContinuousAt.continuousWithinAt
  by_cases z : x = 0
  · exact z.symm ▸ c
  exact (second.contDiffAt (o.mem_nhds ⟨hx,z⟩)).continuousAt

variable {p k : ℕ} {C E : ℝ → Mat p k} {D : ℝ → Mat p 2} {G : ℝ → Op p}

theorem Replacement.other (a : Replacement I G C D) (op : IsOpen I)
    (e : EqOn E C (I \ {0})) : Replacement I G E D := by
  refine ⟨a.zero, a.regular, a.factor, fun x hx ↦ ?_⟩
  have near := e.eventuallyEq_of_mem ((op.sdiff isClosed_singleton).mem_nhds hx)
  have b := a.compare x hx
  exact ⟨by rw [near.eq_of_nhds, b.value], by rw [near.deriv_eq, b.first],
    by rw [near.deriv.deriv_eq]; exact b.second⟩

theorem Replacement.extend (a : Replacement I G C D) (g : PositiveCurve I G)
    (eq : ∀ t ∈ I \ {0}, GramJets.gram (C t) = entries (G t))
    (s : ContDiffOn ℝ 2 C I) : ContDiffOn ℝ 2 D I := by
  have near := g.op.mem_nhds g.mem
  have rc := continuous_gram_rapid g (s.continuousOn.continuousAt near) eq
  obtain ⟨fast, z⟩ := finite_order_decay (r := 2) g.op g.mem (by simpa using s) rc
  have cv : Rapid (deriv C) := by simpa using fast 1 (by decide)
  have ca : deriv (deriv C) 0 = 0 := by simpa [iteratedDeriv_succ] using z
  have rd := gram_rapid g a.factor
  have vd : Rapid (deriv D) := by
    apply rapid_iff.mpr
    intro N
    apply Asymptotics.IsBigO.trans _ (rapid_iff.mp cv N)
    apply Asymptotics.IsBigO.of_bound (√((p:ℝ)*k))
    filter_upwards [near] with x hx
    by_cases e : x = 0
    · subst x
      rw [rd.hasDerivAt.deriv, norm_zero]
      positivity
    exact norm_frobenius_bound (a.compare _ ⟨hx,e⟩).first.le
  apply extend_two g.op a.regular rd vd
  have vc : ContDiffOn ℝ 1 (deriv C) I := s.deriv_of_isOpen g.op (by norm_num)
  have cc := ((vc.deriv_of_isOpen g.op (show (0 : WithTop ℕ∞) + 1 ≤ 1 by simp)
    ).continuousOn.continuousAt near).norm.tendsto.const_mul (√((p:ℝ)*k))
  rw [ca, norm_zero, mul_zero] at cc
  rw [ContinuousAt, vd.hasDerivAt.deriv, tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) _ cc
  filter_upwards [near] with x hx
  by_cases e : x = 0
  · subst x
    rw [vd.hasDerivAt.deriv, norm_zero]
    positivity
  exact norm_frobenius_bound (a.compare _ ⟨hx,e⟩).second

end Submersion.Factorization.Compression
