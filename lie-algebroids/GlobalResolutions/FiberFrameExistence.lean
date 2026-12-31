module

public import GlobalResolutions.SmoothPoint
public import GlobalResolutions.FrameProjective

@[expose] public section

/-!
# Frames along a jointly smooth base family

Each entry of the evaluated projection extends smoothly near each
parameter and simplex point. The local frame theorem then gives a
single frame over the whole simplex near a fixed parameter.
-/

open Set
open GlobalResolutions.Kernel.Bar
open GlobalResolutions.Kernel.Bar.MCFunctions
open GlobalResolutions.Kernel.Bar.ProjectiveFrame
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace GlobalResolutions.Kernel.CE

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ F H} {P : Set X} {p n : ℕ} {σ : P → ↥(ordered p) → N}
    {G : Type*} [AddCommGroup G] [Module C^∞⟮I, N; ℝ⟯ G]
    {i : G →ₗ[C^∞⟮I, N; ℝ⟯] Fin n → C^∞⟮I, N; ℝ⟯}
    {r : (Fin n → C^∞⟮I, N; ℝ⟯) →ₗ[C^∞⟮I, N; ℝ⟯] G}

theorem exists_local_frame (h : Joint I σ) (hi : r.comp i = LinearMap.id) (x : P) :
    ∃ U : Set X, IsOpen U ∧ x.val ∈ U ∧
      ∃ (d : ℕ) (C : X × Times p → Matrix (Fin n) (Fin d) ℝ)
        (D : X × Times p → Matrix (Fin d) (Fin n) ℝ),
        FrameOn ((P ∩ U) ×ˢ ordered p)
          (onProduct (fun y t => (fiberPoint I (σ y t)).mapMatrix (projection i r))) C D := by
  let Q := fun y t => (fiberPoint I (σ y t)).mapMatrix (projection i r)
  refine local_frame_of_entries (P := onProduct Q) ?_ ?_ x.property
  · rintro j k ⟨y, t⟩ ⟨hy, ht⟩
    obtain ⟨W, g, ho, hm, hg, he⟩ :=
      h.comp (projection i r j k).contMDiff ⟨y, hy⟩ ⟨t, ht⟩
    refine ⟨W, g, ho, hm, contMDiffOn_iff_contDiffOn.mp hg, ?_⟩
    rintro ⟨z, s⟩ ⟨⟨hz, hs⟩, hw⟩
    exact (congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M j k)
      (onProduct_apply Q ⟨z, hz⟩ ⟨s, hs⟩)).trans (he ⟨z, hz⟩ ⟨s, hs⟩ hw)
  · rintro ⟨y, t⟩ ⟨hy, ht⟩
    rw [onProduct_apply Q ⟨y, hy⟩ ⟨t, ht⟩]
    dsimp only [Q]
    rw [← map_mul, projection_mul hi]

end GlobalResolutions.Kernel.CE
