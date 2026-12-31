module

public import GlobalResolutions.FiberSample
public import GlobalResolutions.TensorReconstruction

@[expose] public section

/-!
# Alternating forms in the fibers of a module

The scalar ring acts at each point through its own evaluation. A tensor
of a section with a scalar form gives an alternating map into the actual
real tensor fiber. Contracting with a dual label recovers a scalar field.
-/

open scoped TensorProduct

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {A X T : Type*} [CommRing A]

/-- A field of alternating maps, before imposing any regularity. -/
abbrev FiberForm (χ : X → T → A →+* ℝ) (G U : Type*)
    [AddCommGroup G] [Module A G] [NormedAddCommGroup U] [NormedSpace ℝ U] (k : ℕ) :=
  ∀ x t, U [⋀^Fin k]→ₗ[ℝ] Fiber (χ x t) G

namespace FiberForm

variable {G M U : Type*} [AddCommGroup G] [Module A G] [AddCommGroup M] [Module A M]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {k : ℕ} {χ : X → T → A →+* ℝ}

def contract (b : FiberForm χ G U k) (l : G →ₗ[A] A) (x : X) (t : T)
    (v : Fin k → U) : ℝ :=
  Fiber.test (χ x t) l (b x t v)

theorem ext [Module.Finite A G] [Module.Projective A G] {b c : FiberForm χ G U k}
    (h : ∀ l x t v, contract b l x t v = contract c l x t v) : b = c := by
  funext x t
  apply AlternatingMap.ext
  exact fun v => Fiber.ext fun l => h l x t v

variable (χ : X → T → A →+* ℝ) (w : X → T → M →+ (U [⋀^Fin k]→L[ℝ] ℝ))
    (hw : ∀ x t (a : A) m v, w x t (a • m) v = χ x t a * w x t m v)

/-- Evaluate the two factors at the same point. -/
def evaluate (z : G ⊗[A] M) : FiberForm χ G U k :=
  fun x t => Fiber.sample (χ x t) (w x t) (hw x t) z

theorem evaluate_tmul (g : G) (m : M) (x : X) (t : T) (v : Fin k → U) :
    evaluate χ w hw (g ⊗ₜ[A] m) x t v = w x t m v • Fiber.sectionValue (χ x t) g :=
  Fiber.sample_tmul _ _ _ _ _ _

theorem evaluate_add (z z' : G ⊗[A] M) :
    evaluate χ w hw (z + z') = evaluate χ w hw z + evaluate χ w hw z' :=
  funext fun x => funext fun t => map_add (Fiber.sample (χ x t) (w x t) (hw x t)) z z'

theorem contract_evaluate [Module.Finite A G] [Module.Projective A G]
    (z : G ⊗[A] M) (l : G →ₗ[A] A) (x : X) (t : T) (v : Fin k → U) :
    contract (evaluate χ w hw z) l x t v = w x t (tensorPair A G M z l) v :=
  Fiber.sample_test _ _ _ _ _ _

end FiberForm

end GlobalResolutions.Kernel.CE
