module

public import GlobalResolutions.CECochainDegree
public import GlobalResolutions.CECogeneratorWeight
public import GlobalResolutions.CECoderivationProjection
public import Mathlib.RingTheory.Derivation.Basic

@[expose] public section

/-!
# The anchor as a cochain of real endomorphisms
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

variable {A : Type*} [CommRing A] [Algebra ℝ A]
    (ρ : G 0 →ₗ[ℝ] Derivation ℝ A A)

/-- Forget the derivation law only after evaluating the anchor on slot zero. -/
def anchorEnd : (⨁ i, G i) →ₗ[ℝ] Module.End ℝ A where
  toFun x := (ρ (x 0)).toLinearMap
  map_add' x y := by
    rw [DirectSum.add_apply, map_add]
    rfl
  map_smul' a x := by
    rw [DirectSum.smul_apply, map_smul]
    rfl

/-- The cochain ϑ first projects to letters and then reads slot zero. -/
def anchorCochain : Split ℝ G →ₗ[ℝ] Module.End ℝ A :=
  (anchorEnd G ρ).comp (cogeneratorProjection ℝ G)

theorem anchorCochain_leibniz (z : Split ℝ G) (a b : A) :
    anchorCochain G ρ z (a * b) =
      anchorCochain G ρ z a * b + a * anchorCochain G ρ z b := by
  change ρ _ (a * b) = _
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_comm, mul_comm b]
  rfl

theorem anchorCochain_degree : CochainDegree G 1 (anchorCochain G ρ) := by
  intro d z hz h
  have he : Homogeneous ℝ G d (linearPart ℝ G (cogeneratorProjection ℝ G z)) := by
    rw [linearPart_cogeneratorProjection]
    exact arityProjection_homogeneous ℝ G 1 hz
  have h0 := (homogeneous_linearPart_iff G _ _).mp he 0 (by simpa [degree] using h)
  change (ρ (cogeneratorProjection ℝ G z 0)).toLinearMap = 0
  rw [h0, map_zero]
  rfl

theorem anchorCochain_one : anchorCochain G ρ 1 = 0 :=
  anchorCochain_degree G ρ homogeneous_one one_ne_zero

theorem anchorCochain_linearPart (x : ⨁ i, G i) :
    anchorCochain G ρ (linearPart ℝ G x) = anchorEnd G ρ x := by
  rw [anchorCochain, LinearMap.comp_apply, cogeneratorProjection_linearPart]

theorem anchorCochain_symbol (x : G 0) :
    anchorCochain G ρ (symbol ℝ G 0 x) = (ρ x).toLinearMap := by
  rw [← linearPart_of, anchorCochain_linearPart]
  change (ρ ((DirectSum.of G 0 x) 0)).toLinearMap = _
  rw [DirectSum.of_eq_same]

theorem anchorCochain_mul (i j : ℕ) (x : G i) (y : G j) :
    anchorCochain G ρ (symbol ℝ G i x * symbol ℝ G j y) = 0 := by
  rw [anchorCochain, LinearMap.comp_apply, ← linearPart_of ℝ G i x,
    cogeneratorProjection_linearPart_mul, constantTerm_symbol, zero_smul, map_zero]

end GlobalResolutions.Kernel.CE
