module

public import GlobalResolutions.FiberFrameExistence
public import GlobalResolutions.FamilyCoordinates

@[expose] public section

/-!
# The local frame criterion over a closed simplex

The neighborhood and frame can be chosen before the field or its form
degree. The fiber dimension is determined on that neighborhood.
-/

open Set
open GlobalResolutions.Kernel.Balanced
open GlobalResolutions.Kernel.Bar
open GlobalResolutions.Kernel.Bar.MCFunctions
open scoped TensorProduct ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel.CE

open ProjectiveFrame
open scoped Matrix.Norms.Operator

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ F H} {P : Set X} {p : ℕ} {σ : P → ↥(ordered p) → N}
    (h : Joint I σ)
    {G : Type*} [AddCommGroup G] [Module C^∞⟮I, N; ℝ⟯ G]
    {n k : ℕ} {i : G →ₗ[C^∞⟮I, N; ℝ⟯] Fin n → C^∞⟮I, N; ℝ⟯}
    {r : (Fin n → C^∞⟮I, N; ℝ⟯) →ₗ[C^∞⟮I, N; ℝ⟯] G} (hi : r.comp i = LinearMap.id)

include h hi in
theorem smoothOn_iff_frame {d : ℕ} {Q : X × Times p → Matrix (Fin n) (Fin n) ℝ}
    {C : X × Times p → Matrix (Fin n) (Fin d) ℝ}
    {D : X × Times p → Matrix (Fin d) (Fin n) ℝ}
    (hf : FrameOn (P ×ˢ ordered p) Q C D)
    (hQ : ∀ (x : P) (t : ordered p), Q (x.val, t.val) =
      (fiberPoint I (σ x t)).mapMatrix (projection i r))
    (e : ∀ x t, Fiber (fiberPoint I (σ x t)) G ≃ₗ[ℝ] (Fin d → ℝ))
    (he : ∀ x t g, e x t (Fiber.sectionValue (fiberPoint I (σ x t)) g) =
      (D (x.val, t.val)).mulVec (fiberPoint I (σ x t) ∘ i g))
    (b : Along I σ G k) :
    FiberForm.SmoothOn b ↔ FiberForm.SmoothColumns (fun x t v => e x t (b x t v)) :=
  (smoothOn_iff_coordinates h hi b).trans
    (FiberForm.smoothColumns_iff_frameEquiv hi hf hQ e he b)

include h hi in
theorem exists_family_frame [FiniteDimensional ℝ X] (x : P) :
    ∃ U : Set X, IsOpen U ∧ x.val ∈ U ∧
      let τ := fun y : ↥(P ∩ U) => σ ⟨y.val, y.property.1⟩
      ∃ (d : ℕ) (e : ∀ y t, Fiber (fiberPoint I (τ y t)) G ≃ₗ[ℝ] (Fin d → ℝ)),
        (∀ g : G, Joint 𝓘(ℝ, Fin d → ℝ) (fun y t =>
          e y t (Fiber.sectionValue (fiberPoint I (τ y t)) g))) ∧
        ∀ k (b : Along I τ G k), FiberForm.SmoothOn b ↔
          FiberForm.SmoothColumns (fun y t v => e y t (b y t v)) := by
  obtain ⟨U, ho, hx, d, C, D, hf⟩ := exists_local_frame h hi x
  let τ := fun y : ↥(P ∩ U) => σ ⟨y.val, y.property.1⟩
  have ht : Joint I τ := h.change (SmoothParameter.restrict inter_subset_left)
  have hQ (y : ↥(P ∩ U)) (t : ordered p) :
      onProduct (fun z s => (fiberPoint I (σ z s)).mapMatrix (projection i r)) (y.val, t.val) =
        (fiberPoint I (τ y t)).mapMatrix (projection i r) :=
    onProduct_apply _ ⟨y.val, y.property.1⟩ t
  obtain ⟨e, he⟩ := FiberForm.exists_frameEquiv hi hf hQ
  refine ⟨U, ho, hx, d, e, fun g => ?_, fun _ => smoothOn_iff_frame ht hi hf hQ e he⟩
  have hcoord (j : Fin n) : Joint 𝓘(ℝ, ℝ) (fun y t => (i g j) (τ y t)) :=
    ht.comp (i g j).contMDiff
  have hs := FiberForm.joint_mulVec (u := fun y t => fiberPoint I (τ y t) ∘ i g) hf.2.1 hcoord
  exact (congrArg (Joint 𝓘(ℝ, Fin d → ℝ))
    (funext fun y => funext fun t => he y t g)).mpr hs

end GlobalResolutions.Kernel.CE
