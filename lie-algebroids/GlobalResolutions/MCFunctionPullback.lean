module

public import GlobalResolutions.MCFunctions
public import GlobalResolutions.MCJointPullback
public import GlobalResolutions.ScalarFamilyGluing
public import GlobalResolutions.FrameManifold

@[expose] public section

/-!
# Evaluation and naturality of the function map
-/

open Set
open scoped ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel.Bar.MCFunctions

open ScalarFamily

variable {E F H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    [TopologicalSpace N] [ChartedSpace H N] {I : ModelWithCorners ℝ F H}
    {P : Set E} {p q : ℕ} {σ : P → ↥(ordered p) → N} (hσ : Joint I σ)

/-- Evaluation agrees with the ring maps used to evaluate a free splitting. -/
theorem functions_eval (x : P) (t : ordered p) :
    (point x t).hom.toRingHom.comp (functions hσ).hom.toRingHom =
      ContMDiffMap.evalRingHom (I := I) (I' := 𝓘(ℝ, ℝ)) (n := ∞) (R := ℝ) (σ x t) :=
  RingHom.ext fun f => point_functions hσ f x t

theorem functions_unique (u : Balanced.ScalarMap
    (Balanced.RingGrade.base C^∞⟮I, N; 𝓘(ℝ, ℝ), ℝ⟯) (ringGrade P p))
    (hu : ∀ f (x : P) (t : ordered p), (point x t).hom (u.hom f) = f (σ x t)) :
    u = functions hσ :=
  map_ext point ext_zero fun f x t => (hu f x t).trans (point_functions hσ f x t).symm

theorem functions_change {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {Q : Set D} {g : D → E} (hg : SmoothParameter g Q P) :
    functions (hσ.change hg) = (change hg p).comp (functions hσ) := by
  refine (functions_unique _ _ fun f y t => ?_).symm
  exact (point_change hg y t _).trans (point_functions hσ f _ _)

theorem functions_pullback (τ : SimplexMap p q) :
    functions (hσ.simplex τ) = (pullback τ P).comp (functions hσ) := by
  refine (functions_unique _ _ fun f x t => ?_).symm
  exact (point_pullback τ x t _).trans (point_functions hσ f _ _)

theorem functions_restrict {S : Set E} (h : S ⊆ P) :
    functions (hσ.change (SmoothParameter.restrict h)) =
      (restrict h p).comp (functions hσ) :=
  functions_change hσ _

theorem d_functions_change {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {Q : Set D} {g : D → E} (hg : SmoothParameter g Q P)
    (f : C^∞⟮I, N; 𝓘(ℝ, ℝ), ℝ⟯) :
    d Q p ((functions (hσ.change hg)).hom f) =
      (change hg p).hom (d P p ((functions hσ).hom f)) := by
  rw [functions_change hσ hg]
  exact (change_commutes hg p _).symm

theorem d_functions_pullback (τ : SimplexMap p q) (f : C^∞⟮I, N; 𝓘(ℝ, ℝ), ℝ⟯) :
    d P q ((functions (hσ.simplex τ)).hom f) =
      (pullback τ P).hom (d P p ((functions hσ).hom f)) := by
  rw [functions_pullback hσ τ]
  exact (pullback_commutes τ P _).symm

theorem functions_representative (f : C^∞⟮I, N; 𝓘(ℝ, ℝ), ℝ⟯)
    {u : E × Times p → ℝ} (hu : SmoothParameter u (P ×ˢ ordered p) univ)
    (he : ∀ (x : P) (t : ordered p), u (x.val, t.val) = f (σ x t)) :
    (functions hσ).hom f = ofFunction hu :=
  ext_zero (pullFunction_mem hσ f) (ofFunction_mem hu) fun x t =>
    (point_functions hσ f x t).trans (he x t).symm

/-- For a base map in ambient coordinates the pullback has the precise
extended evaluation representatives used in projective frames. -/
theorem functions_of_ambient [FiniteDimensional ℝ E] {u : E × Times p → N}
    (hu : Joint I (fun (x : P) (t : ordered p) => u (x.val, t.val)))
    (f : C^∞⟮I, N; 𝓘(ℝ, ℝ), ℝ⟯) :
    (functions hu).hom f =
      ofForm (ProjectiveFrame.smoothForms_asForm
        (ProjectiveFrame.extends_evaluation ((joint_iff I P u).mp hu) f)) :=
  functions_representative hu f (SmoothParameter.of_extends (mapsTo_univ _ _)
    (ProjectiveFrame.extends_evaluation ((joint_iff I P u).mp hu) f)) (fun _ _ => rfl)

end GlobalResolutions.Kernel.Bar.MCFunctions
