module

public import Resolution.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Smooth matrix-valued functions

Sums, products, determinants and adjugates of matrices whose entries are smooth near a point have
entries that are smooth near this point. The same holds for the inverse of a matrix that is
invertible at the point (`SmoothMatrix.inv`). Two functions that are continuous near a point and
agree on a set that is dense near it agree near this point.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Matrix

namespace Resolution

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {p : X} {l m n : Type}

namespace SmoothMatrix

theorem const (M : Matrix m n ℝ) : SmoothMatrix (fun _ : X ↦ M) p := fun _ _ ↦ .const _

theorem add {M N : X → Matrix m n ℝ} (hM : SmoothMatrix M p) (hN : SmoothMatrix N p) :
    SmoothMatrix (fun x ↦ M x + N x) p := fun i j ↦ (hM i j).add (hN i j)

theorem sub {M N : X → Matrix m n ℝ} (hM : SmoothMatrix M p) (hN : SmoothMatrix N p) :
    SmoothMatrix (fun x ↦ M x - N x) p := fun i j ↦ (hM i j).sub (hN i j)

theorem smul {a : X → ℝ} {M : X → Matrix m n ℝ} (ha : SmoothNear a p) (hM : SmoothMatrix M p) :
    SmoothMatrix (fun x ↦ a x • M x) p := fun i j ↦ ha.mul (hM i j)

theorem sum {ι : Type*} {s : Finset ι} {M : ι → X → Matrix m n ℝ}
    (h : ∀ i ∈ s, SmoothMatrix (M i) p) : SmoothMatrix (fun x ↦ ∑ i ∈ s, M i x) p := by
  intro i j
  simp only [Matrix.sum_apply]
  exact SmoothNear.sum fun k hk ↦ h k hk i j

theorem submatrix {l' : Type} {M : X → Matrix m n ℝ} (hM : SmoothMatrix M p) (f : l → m)
    (g : l' → n) : SmoothMatrix (fun x ↦ (M x).submatrix f g) p := fun i j ↦ hM (f i) (g j)

theorem mul [Fintype m] {M : X → Matrix l m ℝ} {N : X → Matrix m n ℝ} (hM : SmoothMatrix M p)
    (hN : SmoothMatrix N p) : SmoothMatrix (fun x ↦ M x * N x) p := by
  intro i j
  simp only [Matrix.mul_apply]
  exact SmoothNear.sum fun k _ ↦ (hM i k).mul (hN k j)

theorem mulVec [Fintype m] [Fintype n] {M : X → Matrix m n ℝ} {z : X → n → ℝ}
    (hM : SmoothMatrix M p) (hz : SmoothNear z p) : SmoothNear (fun x ↦ M x *ᵥ z x) p := by
  refine SmoothNear.pi_iff.mpr fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  exact SmoothNear.sum fun k _ ↦ (hM i k).mul (SmoothNear.pi_iff.mp hz k)

theorem det [Fintype n] [DecidableEq n] {M : X → Matrix n n ℝ} (hM : SmoothMatrix M p) :
    SmoothNear (fun x ↦ (M x).det) p := by
  simp only [Matrix.det_apply']
  exact SmoothNear.sum fun σ _ ↦ (SmoothNear.const _).mul (SmoothNear.prod fun i _ ↦ hM (σ i) i)

theorem adjugate [Fintype n] [DecidableEq n] {M : X → Matrix n n ℝ} (hM : SmoothMatrix M p) :
    SmoothMatrix (fun x ↦ (M x).adjugate) p := by
  intro i j
  simp only [Matrix.adjugate_apply]
  refine det fun a b ↦ ?_
  by_cases h : a = j
  · subst h
    simpa using SmoothNear.const _
  · simpa [Matrix.updateRow_ne h] using hM a b

/-- Let the entries of a square matrix be smooth near a point, and let the matrix be invertible at
this point. Then the entries of the inverse matrix are smooth near this point. -/
theorem inv [Fintype n] [DecidableEq n] {M : X → Matrix n n ℝ} (hM : SmoothMatrix M p)
    (ne : (M p).det ≠ 0) : SmoothMatrix (fun x ↦ (M x)⁻¹) p := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  exact .smul (hM.det.inv ne) hM.adjugate

/-- A matrix that is smooth near `p` is smooth near all points near `p`. -/
theorem eventually [Finite m] [Finite n] {M : X → Matrix m n ℝ} (h : SmoothMatrix M p) :
    ∀ᶠ q in 𝓝 p, SmoothMatrix M q :=
  eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ (h i j).eventually

end SmoothMatrix

theorem SmoothNear.continuousAt {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : X → F}
    (h : SmoothNear f p) : ContinuousAt f p := h.contDiffAt.continuousAt

omit [NormedSpace ℝ X] in
/-- Two functions continuous near `p` that agree on a set dense near `p` agree near `p`. -/
theorem eventuallyEq_of_frequently {F : Type} [TopologicalSpace F] [T2Space F] {f g : X → F}
    (hf : ∀ᶠ x in 𝓝 p, ContinuousAt f x) (hg : ∀ᶠ x in 𝓝 p, ContinuousAt g x)
    (h : ∀ᶠ x in 𝓝 p, ∃ᶠ x' in 𝓝 x, f x' = g x') : f =ᶠ[𝓝 p] g := by
  filter_upwards [hf, hg, h] with x cf cg hx
  exact tendsto_nhds_unique_of_frequently_eq cf cg hx

end Resolution
