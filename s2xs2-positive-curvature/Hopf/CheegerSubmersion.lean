import Hopf.CheegerAngularPath
import Hopf.CheegerAngularVelocity

/-!
# The submersion on all tangent velocities

The left angular component parametrizes all derivatives of paths of rotations.
The differential along every product path restricts to a linear isometry from the
orthogonal complement of the fiber to the tangent space at the image.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric

variable {R : End3} {p : E} {t : ℝ}

theorem smooth_action : ContDiff ℝ ∞ (fun z : End3 × E ↦ turn z.1 z.2) :=
  (contDiff_fst.clm_apply contDiff_snd.fst).prodMk (contDiff_fst.clm_apply contDiff_snd.snd)

theorem sphere_velocity {c : ℝ → E} {u : E} (hc : ∀ s, unitSphereProduct (c s))
    (hd : HasDerivAt c u 0) : tangentAt (c 0) u := by
  have h {q : ℝ → Vec} {w : Vec} (hq : ∀ s, dot (q s) (q s) = 1)
      (hw : HasDerivAt q w 0) : dot (q 0) w = 0 := by
    have d := derivDot hw hw
    simp_rw [hq] at d
    have e := d.unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))
    rw [dot_comm w] at e
    linarith
  exact ⟨h (fun s ↦ (hc s).1) (derivFst hd), h (fun s ↦ (hc s).2) (derivSnd hd)⟩

theorem sphere_realized (hp : unitSphereProduct p) {u : E} (hu : tangentAt p u) :
    ∃ c : ℝ → E, (∀ s, unitSphereProduct (c s)) ∧ c 0 = p ∧
      ContDiff ℝ ∞ c ∧ HasDerivAt c u 0 := by
  have ht (s : ℝ) : tangentAt p (s • u) :=
    ⟨(dot_scale_right _ _ _).trans (by rw [hu.1, mul_zero]),
      (dot_scale_right _ _ _).trans (by rw [hu.2, mul_zero])⟩
  refine ⟨fun s ↦ chart p (s • u), fun s ↦ chart_unit _ _ hp (ht s), by simp [chart_zero],
    contDiff_iff_contDiffAt.mpr fun _ ↦ smooth_chart contDiffAt_const
      (contDiffAt_id.smul contDiffAt_const), ?_⟩
  have h : ContDiffAt ℝ ∞ (chart p) 0 := smooth_chart contDiffAt_const contDiffAt_id
  have d : HasDerivAt (fun s : ℝ ↦ s • u) u 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const u
  exact ((h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 d
    (by simp)).congr_deriv (chart_fderiv_zero p u)

/-- Every source tangent vector occurs and acts on the base by the stated differential. -/
theorem action_realized (hp : unitSphereProduct p) (hR : Rotation3 R) {X : Total}
    (hx : tangentAt p X.1) :
    ∃ (c : ℝ → E) (A : ℝ → End3), (∀ s, unitSphereProduct (c s)) ∧ c 0 = p ∧
      ContDiff ℝ ∞ c ∧ ContDiff ℝ ∞ A ∧ HasDerivAt c X.1 0 ∧ angularPath A R X.2 ∧
      HasDerivAt (fun s ↦ turn (A s) (c s)) (actionDerivative R p X) 0 := by
  obtain ⟨c, hc, he, hs, hd⟩ := sphere_realized hp hx
  obtain ⟨A, ha, hsm⟩ := angular_realized hR X.2
  refine ⟨c, A, hc, he, hs, hsm, hd, ha, ?_⟩
  simpa only [he, Prod.mk.eta] using action_derivative ha hd

theorem all_action_velocities {c : ℝ → E} {A : ℝ → End3}
    (hc : ∀ s, unitSphereProduct (c s)) (ha : ∀ s, Rotation3 (A s))
    (hd : DifferentiableAt ℝ c 0) (he : DifferentiableAt ℝ A 0) :
    ∃! X : Total, tangentAt (c 0) X.1 ∧ HasDerivAt c X.1 0 ∧ angularPath A (A 0) X.2 ∧
      HasDerivAt (fun s ↦ turn (A s) (c s)) (actionDerivative (A 0) (c 0) X) 0 := by
  obtain ⟨w, hw, hu⟩ := angular_velocity ha he
  refine ⟨(deriv c 0, w), ⟨sphere_velocity hc hd.hasDerivAt, hd.hasDerivAt, hw,
    action_derivative hw hd.hasDerivAt⟩, ?_⟩
  exact fun X h ↦ Prod.ext (h.2.1.unique hd.hasDerivAt) (hu _ h.2.2.1)

theorem submersion (ht : 0 < t) (hR : Rotation3 R) (p : E) :
    (∀ u, tangentAt (turn R p) u →
      ∃! X : Total, tangentAt p X.1 ∧ actionDerivative R p X = u ∧
        ∀ Y, actionDerivative R p Y = 0 → upstairs t X Y = 0) ∧
    ∀ X Y : Total, (∀ V, actionDerivative R p V = 0 → upstairs t X V = 0) →
      (∀ V, actionDerivative R p V = 0 → upstairs t Y V = 0) →
      metric t (turn R p) (actionDerivative R p X) (actionDerivative R p Y) = upstairs t X Y := by
  have hor {X : Total} (h : ∀ V, actionDerivative R p V = 0 → upstairs t X V = 0) :
      ∀ b, upstairs t X (vertical p b) = 0 :=
    fun b ↦ h _ ((kernel_action hR _ _).mpr ⟨b,rfl⟩)
  constructor
  · intro u hu
    refine ⟨rightLift t R p u, ⟨rightLift_tangent hR ht.le hu, action_rightLift hR ht.le p u,
      ?_⟩, fun Y h ↦ rightLift_unique hR ht (hor h.2.2) h.2.1⟩
    intro V hv
    obtain ⟨b,rfl⟩ := (kernel_action hR _ _).mp hv
    exact rightLift_horizontal ht R p u b
  · intro X Y hx hy
    rw [← rightLift_isometry hR ht, ← rightLift_unique hR ht (hor hx) rfl,
      ← rightLift_unique hR ht (hor hy) rfl]

end Hopf.Ambient.Cheeger.Parametric
