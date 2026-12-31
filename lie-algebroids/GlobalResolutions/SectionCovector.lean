module

public import GlobalResolutions.SectionPull
public import GlobalResolutions.DualFiber

@[expose] public section

/-!
# Local covectors from global labels

For a smooth map into the base, a field of real covectors is smooth
when its values on sections are smooth. It then comes from a unique
tensor of global dual labels with functions on the domain.
-/

open scoped TensorProduct ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel.CE

theorem Fiber.dualEquiv_apply {A G : Type*} [CommRing A] [AddCommGroup G] [Module A G]
    [Module.Finite A G] [Module.Projective A G] (χ : A →+* ℝ)
    (z : Fiber χ (G →ₗ[A] A)) (g : G) :
    Fiber.dualEquiv χ G z (Fiber.sectionValue χ g) =
      Fiber.test χ (Module.evalEquiv A G g) z := by
  let L : Fiber χ (G →ₗ[A] A) →ₗ[ℝ] ℝ :=
    { toFun t := Fiber.dualEquiv χ G t (Fiber.sectionValue χ g)
      map_add' x y := by rw [map_add, LinearMap.add_apply]
      map_smul' a x := by rw [map_smul, LinearMap.smul_apply]; rfl }
  have h : L = Fiber.test χ (Module.evalEquiv A G g) := by
    apply Fiber.covector_ext
    intro l
    change Fiber.dualEquiv χ G (Fiber.sectionValue χ l) (Fiber.sectionValue χ g) = _
    rw [Fiber.dualEquiv_sectionValue, Fiber.test_sectionValue, Fiber.test_sectionValue]
    rfl
  exact LinearMap.congr_fun h z

variable {D K M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace K] [TopologicalSpace M] [ChartedSpace K M] {J : ModelWithCorners ℝ D K}
    {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N] {I : ModelWithCorners ℝ F H}
    {φ : M → N} (hφ : ContMDiff J I ∞ φ)
    {G : Type*} [AddCommGroup G] [Module C^∞⟮I, N; ℝ⟯ G]
    [Module.Finite C^∞⟮I, N; ℝ⟯ G] [Module.Projective C^∞⟮I, N; ℝ⟯ G]

def sectionDualEval (z : SectionTensor hφ (G →ₗ[C^∞⟮I, N; ℝ⟯] C^∞⟮I, N; ℝ⟯)) (x : M) :
    Fiber (fiberPoint I (φ x)) G →ₗ[ℝ] ℝ :=
  Fiber.dualEquiv _ G (sectionEval hφ z x)

theorem sectionDualEval_tmul (l : G →ₗ[C^∞⟮I, N; ℝ⟯] C^∞⟮I, N; ℝ⟯)
    (f : C^∞⟮J, M; ℝ⟯) (x : M) :
    sectionDualEval hφ (sectionTmul hφ l f) x = f x • Fiber.test (fiberPoint I (φ x)) l := by
  rw [sectionDualEval, sectionEval_tmul, map_smul, Fiber.dualEquiv_sectionValue]

theorem sectionDualEval_existsUnique_iff
    (l : ∀ x : M, Fiber (fiberPoint I (φ x)) G →ₗ[ℝ] ℝ) :
    (∃! z, sectionDualEval hφ z = l) ↔
      ∀ g : G, ContMDiff J 𝓘(ℝ, ℝ) ∞ (fun x => l x (Fiber.sectionValue (fiberPoint I (φ x)) g)) := by
  let b := fun x => (Fiber.dualEquiv (fiberPoint I (φ x)) G).symm (l x)
  have he (z) : sectionDualEval hφ z = l ↔ sectionEval hφ z = b :=
    ⟨fun h => funext fun x => (Fiber.dualEquiv _ G).eq_symm_apply.mpr (congrFun h x),
      fun h => funext fun x => (Fiber.dualEquiv _ G).eq_symm_apply.mp (congrFun h x)⟩
  refine (existsUnique_congr he).trans ((sectionEval_existsUnique_iff hφ b).trans ?_)
  have eval (x : M) (g : G) :
      Fiber.test (fiberPoint I (φ x)) (Module.evalEquiv C^∞⟮I, N; ℝ⟯ G g) (b x) =
        l x (Fiber.sectionValue (fiberPoint I (φ x)) g) := by
    rw [← Fiber.dualEquiv_apply]
    simp only [b, LinearEquiv.apply_symm_apply]
  constructor
  · intro h g
    simpa only [eval] using h (Module.evalEquiv C^∞⟮I, N; ℝ⟯ G g)
  · intro h m
    obtain ⟨g, rfl⟩ := (Module.evalEquiv C^∞⟮I, N; ℝ⟯ G).surjective m
    simpa only [eval] using h g

theorem sectionDualEval_change {Y L R : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [TopologicalSpace L] [TopologicalSpace R] [ChartedSpace L R]
    {J' : ModelWithCorners ℝ Y L} {ψ : R → M} (hψ : ContMDiff J' J ∞ ψ)
    (z : SectionTensor hφ (G →ₗ[C^∞⟮I, N; ℝ⟯] C^∞⟮I, N; ℝ⟯)) (y : R) :
    sectionDualEval (hφ.comp hψ) (sectionChange hφ hψ z) y = sectionDualEval hφ z (ψ y) :=
  congrArg (Fiber.dualEquiv _ G) (sectionEval_change hφ hψ z y)

end GlobalResolutions.Kernel.CE
