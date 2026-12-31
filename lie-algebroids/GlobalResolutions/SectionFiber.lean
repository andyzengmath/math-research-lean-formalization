module

public import GlobalResolutions.CETensorPair
public import GlobalResolutions.FrameFiber
public import Mathlib.RingTheory.TensorProduct.Finite

@[expose] public section

/-!
# Real point fibers and their dual tests

Each fiber carries its own scalar evaluation. Testing against global dual
sections separates its points, even when the rank varies with the point.
-/

open scoped TensorProduct

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {A : Type*} [CommRing A]

/-- The real tensor fiber at a ring homomorphism. -/
def Fiber (χ : A →+* ℝ) (G : Type*) [AddCommGroup G] [Module A G] :=
  letI := χ.toAlgebra
  ℝ ⊗[A] G

namespace Fiber

variable (χ : A →+* ℝ) {G : Type*} [AddCommGroup G] [Module A G]

instance instAddCommGroup : AddCommGroup (Fiber χ G) :=
  let : Algebra A ℝ := χ.toAlgebra
  (inferInstance : AddCommGroup (ℝ ⊗[A] G))

instance instModule : Module ℝ (Fiber χ G) :=
  let : Algebra A ℝ := χ.toAlgebra
  (inferInstance : Module ℝ (ℝ ⊗[A] G))

instance instFinite [Module.Finite A G] : Module.Finite ℝ (Fiber χ G) :=
  let : Algebra A ℝ := χ.toAlgebra
  Module.Finite.base_change A ℝ G

/-- A section has value `1 ⊗ g` at the point. -/
def sectionValue : G →+ Fiber χ G :=
  let : Algebra A ℝ := χ.toAlgebra
  (TensorProduct.mk A ℝ G 1).toAddMonoidHom

theorem sectionValue_smul (a : A) (g : G) :
    sectionValue χ (a • g) = χ a • sectionValue χ g := by
  let : Algebra A ℝ := χ.toAlgebra
  change (1 : ℝ) ⊗ₜ[A] (a • g) = algebraMap A ℝ a • ((1 : ℝ) ⊗ₜ[A] g)
  rw [← TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one]
  exact TensorProduct.tmul_eq_smul_one_tmul _ _

/-- Base change of an algebraic dual section to a real covector. -/
def test (l : G →ₗ[A] A) : Fiber χ G →ₗ[ℝ] ℝ :=
  let : Algebra A ℝ := χ.toAlgebra
  (TensorProduct.AlgebraTensorModule.rid A ℝ ℝ).toLinearMap.comp (l.baseChange ℝ)

theorem test_sectionValue (l : G →ₗ[A] A) (g : G) :
    test χ l (sectionValue χ g) = χ (l g) := by
  let : Algebra A ℝ := χ.toAlgebra
  exact (Algebra.algebraMap_eq_smul_one (R := A) (A := ℝ) (l g)).symm

theorem covector_ext {χ : A →+* ℝ} {L K : Fiber χ G →ₗ[ℝ] ℝ}
    (h : ∀ g, L (sectionValue χ g) = K (sectionValue χ g)) : L = K := by
  let : Algebra A ℝ := χ.toAlgebra
  apply (LinearMap.liftBaseChangeEquiv (R := A) (M := G) (N := ℝ) ℝ).symm.injective
  exact LinearMap.ext h

theorem test_add (l m : G →ₗ[A] A) : test χ (l + m) = test χ l + test χ m := by
  apply covector_ext
  intro g
  rw [test_sectionValue, LinearMap.add_apply, map_add, LinearMap.add_apply,
    test_sectionValue, test_sectionValue]

theorem test_smul (a : A) (l : G →ₗ[A] A) : test χ (a • l) = χ a • test χ l := by
  apply covector_ext
  intro g
  rw [test_sectionValue, LinearMap.smul_apply, smul_eq_mul, map_mul,
    LinearMap.smul_apply, test_sectionValue, smul_eq_mul]

/-- At a surjective evaluation every fiber covector is the value of a dual section. -/
theorem test_surjective [Module.Projective A G] (hχ : Function.Surjective χ) :
    Function.Surjective (test χ (G := G)) := by
  let : Algebra A ℝ := χ.toAlgebra
  intro L
  obtain ⟨l, hl⟩ := Module.projective_lifting_property (Algebra.linearMap A ℝ)
    ((LinearMap.liftBaseChangeEquiv (R := A) (M := G) (N := ℝ) ℝ).symm L) hχ
  refine ⟨l, covector_ext fun g => ?_⟩
  rw [test_sectionValue]
  exact LinearMap.congr_fun hl g

/-- In a free presentation, each ambient coordinate is the corresponding dual test. -/
theorem split {n : ℕ} {i : G →ₗ[A] Fin n → A} {r : (Fin n → A) →ₗ[A] G}
    (h : r.comp i = LinearMap.id) :
    ∃ (I : Fiber χ G →ₗ[ℝ] Fin n → ℝ) (R : (Fin n → ℝ) →ₗ[ℝ] Fiber χ G),
      R.comp I = LinearMap.id ∧
      I.comp R = Matrix.toLin' (χ.mapMatrix (Bar.ProjectiveFrame.projection i r)) ∧
      ∀ z j, I z j = test χ ((LinearMap.proj j).comp i) z := by
  let : Algebra A ℝ := χ.toAlgebra
  obtain ⟨I, R, hRI, hIR, hI⟩ := Bar.ProjectiveFrame.fiber_split h
  refine ⟨I, R, hRI, hIR, fun z j => ?_⟩
  have he : (LinearMap.proj j).comp I = test χ ((LinearMap.proj j).comp i) := by
    apply covector_ext
    intro g
    rw [test_sectionValue]
    exact congrFun (hI g) j
  exact LinearMap.congr_fun he z

variable [Module.Finite A G] [Module.Projective A G]

theorem test_eq_pair (l : G →ₗ[A] A) (z : Fiber χ G) :
    letI := χ.toAlgebra
    test χ l z = tensorPair A G ℝ (TensorProduct.comm A ℝ G z) l := by
  let : Algebra A ℝ := χ.toAlgebra
  change ℝ ⊗[A] G at z
  induction z using TensorProduct.inductionOn with
  | tmul r g => rfl
  | add x y hx hy =>
    refine (map_add (test χ l) x y).trans ((congrArg₂ (· + ·) hx hy).trans ?_)
    rw [map_add, map_add, LinearMap.add_apply]

@[ext] theorem ext {χ : A →+* ℝ} {x y : Fiber χ G}
    (h : ∀ l, test χ l x = test χ l y) : x = y := by
  let : Algebra A ℝ := χ.toAlgebra
  apply (TensorProduct.comm A ℝ G).injective
  apply (tensorPair A G ℝ).injective
  apply LinearMap.ext
  intro l
  rw [← test_eq_pair, ← test_eq_pair]
  exact h l

end Fiber

end GlobalResolutions.Kernel.CE
