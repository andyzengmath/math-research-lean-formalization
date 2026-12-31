module

public import GlobalResolutions.CEUniversal
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Algebra.Bilinear

@[expose] public section

/-!
# Actions of the signed quotient on real vector spaces

The real scalar action supplies the additive inverses. Using this action
keeps the original module structure when the target is a tensor product.
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

variable {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (F : ∀ i, G i →ₗ[ℝ] Module.End ℝ M)
    (hF : ∀ i j (x : G i) (y : G j) t,
      F i x (F j y t) = (koszul (degree i * degree j) : ℝ) • F j y (F i x t))

/-- Apply a signed representation to a fixed vector. -/
def orbit (v : M) : Split ℝ G →ₗ[ℝ] M :=
  let _ : AddCommGroup M := Module.addCommMonoidToAddCommGroup ℝ
  (lift ℝ G (T := Module.End ℝ M) F
    (fun i j x y => LinearMap.ext (hF i j x y))).toLinearMap.flip v

theorem orbit_one (v : M) : orbit G F hF v 1 = v := by
  let _ : AddCommGroup M := Module.addCommMonoidToAddCommGroup ℝ
  rw [orbit, LinearMap.flip_apply, AlgHom.toLinearMap_apply, map_one]
  rfl

theorem orbit_cons (v : M) (i : ℕ) (x : G i) (z : Split ℝ G) :
    orbit G F hF v (symbol ℝ G i x * z) = F i x (orbit G F hF v z) := by
  let _ : AddCommGroup M := Module.addCommMonoidToAddCommGroup ℝ
  simp only [orbit, LinearMap.flip_apply, AlgHom.toLinearMap_apply, map_mul]
  have h : Signed ℝ G (T := Module.End ℝ M) F :=
    fun a b y w => LinearMap.ext (hF a b y w)
  exact congrArg (fun D : Module.End ℝ M => D (orbit G F hF v z))
    (lift_symbol ℝ G (T := Module.End ℝ M) F h i x)

end GlobalResolutions.Kernel.CE
