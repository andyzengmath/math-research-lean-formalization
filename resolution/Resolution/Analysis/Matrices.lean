module

public import Resolution.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Smooth matrix-valued functions

Products, determinants and adjugates of matrices whose entries are smooth near a point.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ContDiff Matrix

namespace Resolution

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {p : X} {l m n : Type}

namespace SmoothMatrix

theorem const (M : Matrix m n ℝ) : SmoothMatrix (fun _ : X ↦ M) p := fun _ _ ↦ .const _

theorem congr {M N : X → Matrix m n ℝ} (h : SmoothMatrix M p) (e : N =ᶠ[𝓝 p] M) :
    SmoothMatrix N p := fun i j ↦ (h i j).congr <| e.mono fun x hx ↦ by simp only [hx]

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

theorem comp {M : Y → Matrix m n ℝ} {q : X → Y} (hM : SmoothMatrix M (q p))
    (hq : SmoothNear q p) : SmoothMatrix (fun x ↦ M (q x)) p := fun i j ↦ (hM i j).comp hq

theorem continuousAt {M : X → Matrix m n ℝ} (hM : SmoothMatrix M p) (i : m) (j : n) :
    ContinuousAt (fun x ↦ M x i j) p := (hM i j).contDiffAt.continuousAt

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
