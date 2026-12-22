module

public import GlobalResolutions.BarForms
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry

@[expose] public section

/-!
# Ordered wedge of two relative forms

The product first evaluates the two blocks of vectors and multiplies their
values in the given order. Alternating over the whole list counts each
shuffle a! b! times. Both operations below are continuous linear or bilinear,
also when one or both blocks are empty.
-/

open Set
open scoped ContDiff

noncomputable section

namespace GlobalResolutions.Kernel.Bar

variable {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {p a b : ℕ}

/-- Multiply the values on two consecutive blocks, before alternating. -/
def blockMul (f : Times p [⋀^Fin a]→L[ℝ] A) (g : Times p [⋀^Fin b]→L[ℝ] A) :
    Times p [×(a + b)]→L[ℝ] A :=
  let mulRight := (ContinuousLinearMap.mul ℝ A).flip.compContinuousMultilinearMap
    g.toContinuousMultilinearMap
  ContinuousMultilinearMap.domDomCongr finSumFinEquiv
    (mulRight.flipLinear.compContinuousMultilinearMap f.toContinuousMultilinearMap).uncurrySum

theorem blockMul_apply (f : Times p [⋀^Fin a]→L[ℝ] A)
    (g : Times p [⋀^Fin b]→L[ℝ] A) (v : Fin (a + b) → Times p) :
    blockMul f g v = f (fun i => v (Fin.castAdd b i)) * g (fun j => v (Fin.natAdd a j)) :=
  rfl

private theorem bounded_blockMul (A : Type*) [NormedRing A] [NormedAlgebra ℝ A] (p a b : ℕ) :
    IsBoundedBilinearMap ℝ (fun fg : (Times p [⋀^Fin a]→L[ℝ] A) ×
      (Times p [⋀^Fin b]→L[ℝ] A) => blockMul fg.1 fg.2) where
  add_left f f' g := by ext v; simp [blockMul_apply, add_mul]
  smul_left c f g := by ext v; simp [blockMul_apply]
  add_right f g g' := by ext v; simp [blockMul_apply, mul_add]
  smul_right c f g := by ext v; simp [blockMul_apply]
  bound := by
    refine ⟨1, zero_lt_one, fun f g => ?_⟩
    rw [one_mul]
    apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    intro v
    rw [blockMul_apply, Fin.prod_univ_add, mul_mul_mul_comm]
    exact (norm_mul_le _ _).trans (mul_le_mul (f.le_opNorm _) (g.le_opNorm _) (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)))

/-- The wedge uses the full signed permutation sum divided by the two
block factorials. -/
def wedge (f : Form E A p a) (g : Form E A p b) : Form E A p (a + b) :=
  fun y => ((a.factorial : ℝ) * b.factorial)⁻¹ •
    ContinuousMultilinearMap.alternatizationL (blockMul (f y) (g y))

theorem wedge_apply (f : Form E A p a) (g : Form E A p b)
    (y : E × Times p) (v : Fin (a + b) → Times p) :
    wedge f g y v = ((a.factorial : ℝ) * b.factorial)⁻¹ •
      ∑ σ : Equiv.Perm (Fin (a + b)), Equiv.Perm.sign σ •
        (f y (fun i => v (σ (Fin.castAdd b i))) * g y (fun j => v (σ (Fin.natAdd a j)))) := by
  rw [wedge, smul_apply, ContinuousMultilinearMap.alternatizationL_apply]
  rfl

/-- Reindexing by a permutation cancels its sign when one block is empty. -/
private theorem sign_cancel {c : ℕ} (h : a = c) (f : Times p [⋀^Fin a]→L[ℝ] A)
    (v : Fin c → Times p) (σ : Equiv.Perm (Fin c)) :
    Equiv.Perm.sign σ • f (fun i => v (σ (Fin.cast h i))) =
      f (fun i => v (Fin.cast h i)) := by
  subst c
  exact (f.toAlternatingMap.map_congr_perm v σ).symm

private theorem normalized_const_sum {c : ℕ} (h : a = c) (z : A) (f : Equiv.Perm (Fin c) → A)
    (hf : ∀ σ, Equiv.Perm.sign σ • f σ = z) :
    (a.factorial : ℝ)⁻¹ • (∑ σ, Equiv.Perm.sign σ • f σ) = z := by
  subst c
  simp_rw [hf]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ]
  exact inv_smul_smul₀ (by positivity) z

theorem wedge_zero_right (f : Form E A p a) (g : Form E A p 0)
    (y : E × Times p) (v : Fin a → Times p) :
    wedge f g y v = f y v * g y 0 := by
  rw [wedge_apply, Nat.factorial_zero, Nat.cast_one, mul_one]
  refine normalized_const_sum rfl _ _ ?_
  intro σ
  rw [← smul_mul_assoc, Fin.castAdd_zero, sign_cancel]
  congr 2
  exact Subsingleton.elim _ _

theorem wedge_zero_left (f : Form E A p 0) (g : Form E A p b)
    (y : E × Times p) (v : Fin (0 + b) → Times p) :
    wedge f g y v = f y 0 * g y (fun j => v (Fin.natAdd 0 j)) := by
  rw [wedge_apply, Nat.factorial_zero, Nat.cast_one, one_mul]
  refine normalized_const_sum (Nat.zero_add b).symm _ _ ?_
  intro σ
  rw [← mul_smul_comm, Fin.natAdd_zero, sign_cancel]
  congr 2
  exact Subsingleton.elim _ _

@[simp] theorem wedge_zero_zero (f g : Form E A p 0) (y : E × Times p) (v : Fin 0 → Times p) :
    wedge f g y v = f y v * g y v := by
  rw [wedge_zero_right, Subsingleton.elim v 0]

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}

theorem SmoothForm.wedge {f : Form E A p a} {g : Form E A p b}
    (hf : SmoothForm P f) (hg : SmoothForm P g) : SmoothForm P (wedge f g) := by
  intro y hy
  obtain ⟨U, u, hU, hyU, hu, eu⟩ := hf y hy
  obtain ⟨V, v, hV, hyV, hv, ev⟩ := hg y hy
  refine ⟨U ∩ V, Bar.wedge u v, hU.inter hV, ⟨hyU, hyV⟩, ?_, ?_⟩
  · have h := (bounded_blockMul A p a b).contDiff.comp_contDiffOn
      ((hu.mono inter_subset_left).prodMk (hv.mono inter_subset_right))
    exact (contDiffOn_const (c := ((a.factorial : ℝ) * b.factorial)⁻¹)).smul
      (h.continuousLinearMap_comp (ContinuousMultilinearMap.alternatizationL
        (𝕜 := ℝ) (ι := Fin (a + b)) (E := Times p) (F := A)))
  · intro z hz
    rw [Bar.wedge, Bar.wedge, eu ⟨hz.1, hz.2.1⟩, ev ⟨hz.1, hz.2.2⟩]

end GlobalResolutions.Kernel.Bar
