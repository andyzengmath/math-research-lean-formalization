module

public import Submersion.Factorization.Positive.Rates

/-!
# A smooth angular speed on the punctured interval

Only its germ at the puncture is prescribed. A smooth cutoff allows arbitrary
behavior of the input and of the scalar denominators elsewhere.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Positive

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {U I : Set ℝ} {G : ℝ → H →L[ℝ] H} {w : ℝ → H} {L : ℝ → ℝ} {x : ℝ}

theorem Jet.Bounds.den {J : Jet H} {l : ℝ} (b : J.Bounds l) :
    J.Q l ^ 2 + J.area ≠ 0 := by
  have p := b.Q_pos
  rw [b.area_sq]
  positivity

def angular (w : ℝ → H) (L : ℝ → ℝ) (x : ℝ) := (jet w x).omega (L x)

theorem Root.angular_deriv (a : Root U G w) (hx : x ∈ U) (s : ContDiff ℝ ∞ L)
    (b : (jet w x).Bounds (L x)) :
    HasDerivAt (angular w L) ((jet w x).omegaRate (L x) (deriv L x)) x := by
  obtain ⟨df, dz, da, db⟩ := a.invariants hx
  have d := (s.differentiable (by simp) x).hasDerivAt
  have e : HasDerivAt (fun t ↦ (jet w t).energy (L t))
      ((jet w x).energyRate (L x) (deriv L x)) x :=
    corrected_deriv df dz da db (a.denom hx s) d b.D_pos.ne'
  have q := e.sqrt b.energy_pos.ne'
  exact (adjust_deriv q (a.area hx) b.den).fun_div df b.fp.ne'

theorem Root.angular_smooth (a : Root U G w) (hx : x ∈ U) (s : ContDiff ℝ ∞ L)
    (b : (jet w x).Bounds (L x)) : ContDiffAt ℝ ∞ (angular w L) x := by
  have s₁ : ContDiffOn ℝ ∞ (deriv w) U := a.smooth.deriv_of_isOpen a.op (by simp)
  have s₂ : ContDiffOn ℝ ∞ (deriv (deriv w)) U := s₁.deriv_of_isOpen a.op (by simp)
  have s₃ : ContDiffOn ℝ ∞ (deriv (deriv (deriv w))) U :=
    s₂.deriv_of_isOpen a.op (by simp)
  have n := a.op.mem_nhds hx
  have sw := a.smooth.contDiffAt n
  have sv := s₁.contDiffAt n
  have sa := s₂.contDiffAt n
  have sc := s₃.contDiffAt n
  have l := s.contDiffAt (x := x)
  have k (r : ℝ) : ContDiffAt ℝ ∞ (fun _ : ℝ ↦ r) x := contDiffAt_const
  have f : ContDiffAt ℝ ∞ (fun t ↦ (jet w t).f) x := sw.inner ℝ sw
  have z : ContDiffAt ℝ ∞ (fun t ↦ (jet w t).z) x := sw.inner ℝ sv
  have A : ContDiffAt ℝ ∞ (fun t ↦ (jet w t).A) x := (sv.inner ℝ sv).add (sw.inner ℝ sa)
  have B : ContDiffAt ℝ ∞ (fun t ↦ (jet w t).B) x :=
    (sv.inner ℝ sa).add ((sw.inner ℝ sc).div_const 3)
  have m : ContDiffAt ℝ ∞ (fun t ↦ (jet w t).area) x :=
    (f.mul (sv.inner ℝ sv)).sub (z.pow 2)
  have D : ContDiffAt ℝ ∞ (fun t ↦ (jet w t).D (L t)) x :=
    A.add (((k 4).mul l).mul (sw.norm ℝ b.nonzero))
  have nz := b.D_pos.ne'
  have e : ContDiffAt ℝ ∞ (fun t ↦ (jet w t).energy (L t)) x :=
    (((f.mul A).sub (z.pow 2)).sub ((B.mul (z.pow 3)).fun_div (D.pow 2)
      (pow_ne_zero 2 nz))).add ((((k 100).mul (l.pow 2)).mul (f.pow 2)).fun_div D nz)
  have q := e.sqrt b.energy_pos.ne'
  have r := q.pow 2
  exact (q.mul ((r.sub m).fun_div (r.add m) b.den)).fun_div f b.fp.ne'

/-- Cut off the explicit angular velocity within the region of valid estimates. -/
theorem Root.speed (a : Root (I \ {0}) G w) (g : PositiveCurve I G) :
    ∃ L v : ℝ → ℝ, Rapid L ∧ ContDiffOn ℝ ∞ v (I \ {0}) ∧
      ∀ᶠ x in 𝓝[≠] (0:ℝ), (jet w x).Budget (L x) (deriv L x) ∧
        v x = (jet w x).omega (L x) ∧
        HasDerivAt v ((jet w x).omegaRate (L x) (deriv L x)) x := by
  obtain ⟨L, s, f, b⟩ := a.budget g
  obtain ⟨ε, p, sub⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp b)
  let χ : ContDiffBump (0:ℝ) := ⟨ε/4, ε/2, by positivity, by linarith⟩
  let v (t) := χ t * angular w L t
  refine ⟨L, v, f, ?_, ?_⟩
  · intro x hx
    apply ContDiffAt.contDiffWithinAt
    by_cases ht : x ∈ Metric.ball (0:ℝ) ε
    · exact χ.contDiff.contDiffAt.mul (a.angular_smooth hx s ((sub ht) hx.2).toBounds)
    · have out : x ∉ tsupport χ := by
        rw [χ.tsupport_eq]
        exact fun h ↦ ht (Metric.closedBall_subset_ball (show χ.rOut < ε by
          change ε/2 < ε
          linarith) h)
      apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp out] with y hy
      change χ y = 0 at hy
      simp [v, hy]
  · have eq : v =ᶠ[𝓝 (0:ℝ)] angular w L := by
      filter_upwards [χ.eventuallyEq_one] with y hy
      change χ y = 1 at hy
      simp [v, hy]
    filter_upwards [b, windows g.op g.mem,
      eq.eventuallyEq_nhds.filter_mono nhdsWithin_le_nhds] with x hx i e
    exact ⟨hx, e.eq_of_nhds, (a.angular_deriv i.1 s hx.toBounds).congr_of_eventuallyEq e⟩

end Submersion.Factorization.Positive
