module

public import GlobalResolutions.SmoothPoint

@[expose] public section

/-!
# Global sections of the projected fibers

A fiber field comes from a unique element of the module exactly when its
contractions are smooth functions. In any finite free presentation one
can instead check smoothness of the ambient coordinate column.
-/

open GlobalResolutions.Kernel.Bar.ProjectiveFrame
open scoped ContDiff Manifold

namespace GlobalResolutions.Kernel.CE

private theorem projection_apply_evaluated {A G : Type*} [CommRing A]
    [AddCommGroup G] [Module A G] {n : ℕ} (χ : A →+* ℝ)
    (i : G →ₗ[A] Fin n → A) (r : (Fin n → A) →ₗ[A] G) (c : Fin n → A) :
    χ ∘ i (r c) = Matrix.toLin' (χ.mapMatrix (projection i r)) (χ ∘ c) := by
  funext j
  rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply, projection, RingHom.mapMatrix_apply,
    ← RingHom.map_mulVec, LinearMap.toMatrix'_mulVec]
  rfl

variable {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ F H} {G : Type*} [AddCommGroup G] [Module C^∞⟮I, N; ℝ⟯ G]

private theorem smooth_test_of_section {b : ∀ y : N, Fiber (fiberPoint I y) G} {g : G}
    (hg : ∀ y, Fiber.sectionValue (fiberPoint I y) g = b y)
    (l : G →ₗ[C^∞⟮I, N; ℝ⟯] C^∞⟮I, N; ℝ⟯) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => Fiber.test (fiberPoint I y) l (b y)) := by
  have he : (fun y => Fiber.test (fiberPoint I y) l (b y)) = ⇑(l g) := by
    funext y
    rw [← hg y, Fiber.test_sectionValue, fiberPoint_apply]
  rw [he]
  exact (l g).contMDiff

/-- Smooth ambient coordinates assemble into a column of smooth functions.
The retraction of that column is the unique section with the given values. -/
theorem existsUnique_section_iff_coordinates {n : ℕ}
    {i : G →ₗ[C^∞⟮I, N; ℝ⟯] Fin n → C^∞⟮I, N; ℝ⟯}
    {r : (Fin n → C^∞⟮I, N; ℝ⟯) →ₗ[C^∞⟮I, N; ℝ⟯] G}
    (hi : r.comp i = LinearMap.id) (b : ∀ y : N, Fiber (fiberPoint I y) G) :
    (∃! g : G, ∀ y, Fiber.sectionValue (fiberPoint I y) g = b y) ↔
      ContMDiff I 𝓘(ℝ, Fin n → ℝ) ∞
        (fun y j => Fiber.test (fiberPoint I y) ((LinearMap.proj j).comp i) (b y)) := by
  rw [contMDiff_pi_module_iff]
  constructor
  · rintro ⟨g, hg, _⟩ j
    exact smooth_test_of_section hg ((LinearMap.proj j).comp i)
  · intro hs
    let c : Fin n → C^∞⟮I, N; ℝ⟯ :=
      fun j => ⟨fun y => Fiber.test (fiberPoint I y) ((LinearMap.proj j).comp i) (b y), hs j⟩
    refine ⟨r c, fun y => ?_, fun g hg => ?_⟩
    · obtain ⟨J, R, hRJ, hJR, hJ⟩ := Fiber.split (fiberPoint I y) hi
      apply LinearMap.injective_of_comp_eq_id J R hRJ
      have he : J (Fiber.sectionValue (fiberPoint I y) (r c)) = fiberPoint I y ∘ i (r c) :=
        funext fun j => (hJ _ j).trans
          (Fiber.test_sectionValue (fiberPoint I y) ((LinearMap.proj j).comp i) (r c))
      have hc : fiberPoint I y ∘ c = J (b y) := (funext (hJ (b y))).symm
      rw [he, projection_apply_evaluated, hc, ← hJR, LinearMap.comp_apply,
        ← LinearMap.comp_apply R J, hRJ, LinearMap.id_apply]
    · have he : i g = c := by
        funext j
        apply ContMDiffMap.ext
        intro y
        change fiberPoint I y (((LinearMap.proj j).comp i) g) =
          Fiber.test (fiberPoint I y) ((LinearMap.proj j).comp i) (b y)
        rw [← hg y, Fiber.test_sectionValue]
      exact (LinearMap.congr_fun hi g).symm.trans (congrArg r he)

/-- Intrinsic characterization of the global sections by smooth dual tests. -/
theorem existsUnique_section_iff [Module.Finite C^∞⟮I, N; ℝ⟯ G]
    [Module.Projective C^∞⟮I, N; ℝ⟯ G] (b : ∀ y : N, Fiber (fiberPoint I y) G) :
    (∃! g : G, ∀ y, Fiber.sectionValue (fiberPoint I y) g = b y) ↔
      ∀ l : G →ₗ[C^∞⟮I, N; ℝ⟯] C^∞⟮I, N; ℝ⟯,
        ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => Fiber.test (fiberPoint I y) l (b y)) := by
  constructor
  · rintro ⟨g, hg, _⟩
    exact smooth_test_of_section hg
  · intro hs
    obtain ⟨n, r, i, _, _, hi⟩ :=
      Module.Finite.exists_comp_eq_id_of_projective C^∞⟮I, N; ℝ⟯ G
    apply (existsUnique_section_iff_coordinates hi b).mpr
    exact contMDiff_pi_module_iff.mpr fun j => hs ((LinearMap.proj j).comp i)

end GlobalResolutions.Kernel.CE
