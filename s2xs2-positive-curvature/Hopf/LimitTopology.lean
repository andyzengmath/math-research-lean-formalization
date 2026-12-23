import Hopf.CheegerTransition
import Hopf.LimitTopologyImports

/-!
# Uniform topology on metrics restricted to the sphere product

Evaluate quadratic forms on the compact set of unit tangent vectors. Its sup metric
gives the uniform balls and induces the corresponding topology on smooth metrics.
-/

namespace Hopf.Ambient.Cheeger.Parametric.Comparison

open Set Metric Filter
open scoped Topology

/-- Tangent vectors normalized by the ambient product norm. -/
def UnitTangents : Set (E × E) :=
  {z | unitSphereProduct z.1 ∧ tangentAt z.1 z.2 ∧ ‖z.2‖ = 1}

/-- Uniform additive error on the tangent quadratic evaluations. -/
def UniformBall (G H : E → Form) (η : ℝ) : Prop :=
  ∀ z ∈ UnitTangents, |H z.1 z.2 z.2 - G z.1 z.2 z.2| < η

/-- Uniform convergence on the unit tangent vectors along an arbitrary filter. -/
def UniformLimit {ι : Type} (l : Filter ι) (A : ι → E → Form) (G : E → Form) : Prop :=
  TendstoUniformlyOn (fun i z ↦ A i z.1 z.2 z.2) (fun z ↦ G z.1 z.2 z.2) l UnitTangents

theorem compact_unitTangents : IsCompact UnitTangents := by
  let K := {p : E | unitSphereProduct p} ×ˢ sphere (0 : E) 1
  have hK : IsCompact K := compact_product.prod (isCompact_sphere _ _)
  have ht : IsClosed {z : E × E | tangentAt z.1 z.2} := by
    change IsClosed ({z : E × E | dot z.1.1 z.2.1 = 0} ∩ {z | dot z.1.2 z.2.2 = 0})
    apply IsClosed.inter
    · exact isClosed_eq (f := fun z : E × E ↦ dot z.1.1 z.2.1) (by unfold dot; fun_prop)
        continuous_const
    · exact isClosed_eq (f := fun z : E × E ↦ dot z.1.2 z.2.2) (by unfold dot; fun_prop)
        continuous_const
  have heq : UnitTangents = K ∩ {z : E × E | tangentAt z.1 z.2} := by
    ext z
    change (_ ∧ _ ∧ ‖z.2‖ = 1) ↔ (_ ∧ z.2 ∈ sphere (0 : E) 1) ∧ _
    rw [mem_sphere_zero_iff_norm]
    exact ⟨fun h ↦ ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h ↦ ⟨h.1.1, h.2, h.1.2⟩⟩
  exact heq ▸ hK.inter_right ht

instance : CompactSpace ↥UnitTangents := isCompact_iff_compactSpace.mp compact_unitTangents

theorem uniformLimit_iff {ι : Type} {l : Filter ι} {A : ι → E → Form} {G : E → Form} :
    UniformLimit l A G ↔ ∀ η > 0, ∀ᶠ i in l, UniformBall G (A i) η := by
  rw [UniformLimit, Metric.tendstoUniformlyOn_iff]
  simp only [UniformBall, Real.dist_eq, abs_sub_comm (G _ _ _)]

/-- Continuous representatives require continuity only of the restricted diagonal evaluation. -/
def unitTangentEval (G : E → Form)
    (hG : ContinuousOn (fun z : E × E ↦ G z.1 z.2 z.2) UnitTangents) :
    C(↥UnitTangents, ℝ) :=
  ⟨_, continuousOn_iff_continuous_domRestrict.mp hG⟩

theorem continuousOn_unitTangentEval {G : E → Form}
    (hG : ∀ p, unitSphereProduct p → ContinuousAt G p) :
    ContinuousOn (fun z : E × E ↦ G z.1 z.2 z.2) UnitTangents := by
  intro z hz
  have hc := (hG z.1 hz.1).comp continuousAt_fst
  exact ((hc.clm_apply continuousAt_snd).clm_apply continuousAt_snd).continuousWithinAt

/-- Diagonal evaluation of a smooth metric on the sphere product. -/
def metricUnitTangentEval (G : {G : E → Form // MetricOnProduct G}) : C(↥UnitTangents, ℝ) :=
  unitTangentEval G.1 (continuousOn_unitTangentEval fun p hp ↦ (G.2.smooth p hp).continuousAt)

theorem uniformBall_iff_dist_lt {G H : E → Form} {η : ℝ} (hη : 0 < η)
    (a b : C(↥UnitTangents, ℝ)) (ha : ∀ z, a z = G z.1.1 z.1.2 z.1.2)
    (hb : ∀ z, b z = H z.1.1 z.1.2 z.1.2) :
    UniformBall G H η ↔ dist a b < η := by
  rw [dist_comm a b, ContinuousMap.dist_lt_iff hη]
  simp only [Real.dist_eq, ha, hb, Subtype.forall, UniformBall]

/-- The uniform topology on smooth ambient representatives, evaluated on tangent vectors. -/
abbrev metricC0Topology : TopologicalSpace {G : E → Form // MetricOnProduct G} :=
  TopologicalSpace.induced metricUnitTangentEval inferInstance

theorem isOpen_uniformBall (G : {G : E → Form // MetricOnProduct G}) {η : ℝ} (hη : 0 < η) :
    IsOpen[metricC0Topology] {H | UniformBall G.1 H.1 η} := by
  refine ⟨ball (metricUnitTangentEval G) η, isOpen_ball, ?_⟩
  ext H
  rw [mem_preimage, mem_ball, dist_comm]
  exact (uniformBall_iff_dist_lt hη _ _ (fun _ ↦ rfl) (fun _ ↦ rfl)).symm

theorem uniformBall_mem_nhds (G : {G : E → Form // MetricOnProduct G}) {η : ℝ} (hη : 0 < η) :
    {H | UniformBall G.1 H.1 η} ∈ @nhds _ metricC0Topology G := by
  let : TopologicalSpace {G : E → Form // MetricOnProduct G} := metricC0Topology
  apply (isOpen_uniformBall G hη).mem_nhds
  intro z _
  simpa only [sub_self, abs_zero] using hη

end Hopf.Ambient.Cheeger.Parametric.Comparison
