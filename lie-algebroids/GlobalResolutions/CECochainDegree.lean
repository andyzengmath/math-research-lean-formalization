module

public import GlobalResolutions.CECoderivationSquare

@[expose] public section

/-!
# Homogeneous cochains on the real suspension
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The target lies in degree zero. A cochain of CE degree `p` can be nonzero
only on the summand of suspended weight `p`. -/
def CochainDegree (p : ℤ) (f : Split ℝ G →ₗ[ℝ] V) : Prop :=
  ∀ ⦃d z⦄, Homogeneous ℝ G d z → p ≠ d → f z = 0

variable {G} {p : ℤ} {f g : Split ℝ G →ₗ[ℝ] V}

theorem CochainDegree.add (hf : CochainDegree G p f) (hg : CochainDegree G p g) :
    CochainDegree G p (f + g) := by
  intro d z hz h
  rw [LinearMap.add_apply, hf hz h, hg hz h, add_zero]

theorem CochainDegree.sign (hf : CochainDegree G p f) :
    f.comp (weightSign G (-1)) = koszul p • f := by
  apply LinearMap.ext
  intro z
  induction z using (grading ℝ G).grade.induction with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | hom d z hz =>
    have h := (mem_grading ℝ G).mp hz
    rw [LinearMap.comp_apply, weightSign_apply G _ h, neg_one_mul, koszul_neg, map_zsmul,
      LinearMap.smul_apply]
    by_cases he : p = d
    · rw [he]
    · rw [hf h he, smul_zero, smul_zero]

variable (G) in
theorem weightSign_neg_one_twice (z : Split ℝ G) :
    weightSign G (-1) (weightSign G (-1) z) = z := by
  induction z using (grading ℝ G).grade.induction with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | hom d z hz =>
    have h := (mem_grading ℝ G).mp hz
    rw [weightSign_apply G _ h, map_zsmul, weightSign_apply G _ h, smul_smul, koszul_sq,
      one_smul]

end GlobalResolutions.Kernel.CE
