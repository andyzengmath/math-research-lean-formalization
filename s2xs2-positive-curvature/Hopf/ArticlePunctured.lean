import Hopf.LimitTheorem

/-!
# The corollary for a family given only away from zero
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Article

open Cheeger Cheeger.Parametric Deformation

open Cheeger.Parametric.Comparison

/-- For convergence on a deleted neighborhood the conclusion holds on the same
deleted side. The comparison radius is independent of both deformation parameters. -/
theorem punctured {H : ℝ → E → Form}
    (h : UniformLimit (𝓝[≠] 0) H ((1/2 : ℝ) • metric 1) ∨
      UniformLimit (𝓝[≠] 0) H (fun _ ↦ euclidean)) :
    ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧ ∀ s, 0 < |s| → |s| < δ → ∀ τ r, |τ| < ε → |r| < ε →
      Admissible τ r ∧ ¬Homothetic (gForm τ r) (H s) := by
  obtain ⟨ε,hε,hh⟩ := two_backgrounds h
  obtain ⟨δ,hδ,hi⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hh)
  refine ⟨δ,ε,hδ,hε,fun s hn hs ↦ ?_⟩
  exact hi (by simpa [Real.dist_eq] using hs : dist s 0 < δ) (abs_pos.mp hn)

end Hopf.Ambient.Article
