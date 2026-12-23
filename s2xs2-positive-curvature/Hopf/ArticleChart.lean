import Hopf.CheegerRecenter
import Hopf.CheegerFirst

/-!
# Sectional curvature of every independent pair in every chart
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Article

open Cheeger Cheeger.Parametric Deformation

open Normal (Space)

variable {p : E} {t r : ℝ}

/-- Two independent coordinate vectors at any chart parameter give a tangent frame. -/
theorem chart_frame (hp : unitSphereProduct p) (B : TangentBasis p) (z u v : Space)
    (huv : LinearIndependent ℝ ![u,v]) :
    ∃ x : Frame ℝ, localPoint B z = x.p ∧
      fderiv ℝ (localPoint B) z u = x.u ∧ fderiv ℝ (localPoint B) z v = x.v := by
  let L := fderiv ℝ (localPoint B) z
  have tangent (a : Space) : tangentAt (localPoint B z) (L a) := by
    change L a ∈ {w | tangentAt (localPoint B z) w}
    rw [← localPoint_fderiv_range B hp z]
    exact ⟨a,rfl⟩
  have h : Independent (L u) (L v) := by
    intro a b he
    change a • L u + b • L v = 0 at he
    have hs : a • u + b • v = 0 := by
      apply localPoint_fderiv_injective B hp z
      rw [map_add,map_smul,map_smul,map_zero]
      exact he
    have h₀ := Fintype.linearIndependent_iff.mp huv ![a,b] (by
      rw [Fin.sum_univ_two]
      exact hs)
    exact ⟨h₀ 0,h₀ 1⟩
  exact ⟨⟨_,_,_,localPoint_unit B hp z,tangent u,tangent v,h⟩,rfl,rfl,rfl⟩

/-- The metric is smooth and positive definite. Its sectional curvature is computed
from the curvature commutator of the four-dimensional pullback metric. -/
def PositiveChart (A : Normal.Tensor) : Prop :=
  ContDiff ℝ ∞ A ∧
    (∀ z, Normal.sym (A z) ∧ ∀ u, u ≠ 0 → 0 < A z u u) ∧
    ∀ z u v, LinearIndependent ℝ ![u,v] → 0 < localSection A z u v

/-- This quantifies over every center of the sphere product and every tangent basis.
Existence of a chart at each point is part of the statement. -/
def PositiveMetric (G : E → Form) : Prop :=
  MetricOnProduct G ∧ ∀ p, unitSphereProduct p → Nonempty (TangentBasis p) ∧
    ∀ B : TangentBasis p, PositiveChart (chartForm G B)

attribute [local irreducible] gForm familySection localSection

theorem positive_of_planes (ha : Admissible t r) (h : ∀ P, 0 < familySection t r P) :
    PositiveMetric (gForm t r) := by
  have hG := rotation_metric ha
  refine ⟨hG,fun p hp ↦ ⟨tangent_basis hp,fun B ↦ ?_⟩⟩
  refine ⟨chartForm_smooth B hp hG.smooth,fun z ↦ ⟨?_,chartForm_positive B hp hG.positive z⟩,?_⟩
  · exact fun a b ↦ hG.symmetric (localPoint B z) (localPoint_unit B hp z)
      (fderiv ℝ (localPoint B) z a) (fderiv ℝ (localPoint B) z b)
  · intro z u v huv
    obtain ⟨x,he,hu,hv⟩ := chart_frame hp B z u v huv
    exact lt_of_lt_of_eq (h (plane x)) (family_local ha B hp x he hu hv)

end Hopf.Ambient.Article
