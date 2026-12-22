module

public import GlobalResolutions.SimplexSupport
public import Mathlib.Topology.Algebra.Monoid.FunOnFinite

@[expose] public section

/-!
# Barycentric maps on affine faces

A function on vertices acts by summing the coordinates in each fiber.
The same linear map sends points and tangent vectors to the target face,
and its restriction depends only on the function on the source face.
-/

noncomputable section

namespace GlobalResolutions.Poly

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
    {S : Finset ι} {T : Finset κ} {x : ι → ℝ}

/-- Linear extension of a map on the vertices in barycentric coordinates. -/
def bary (f : ι → κ) : (ι → ℝ) →L[ℝ] (κ → ℝ) :=
  ⟨FunOnFinite.linearMap ℝ ℝ f, FunOnFinite.continuous_linearMap ℝ ℝ f⟩

theorem bary_apply [DecidableEq κ] (f : ι → κ) (x : ι → ℝ) (j : κ) :
    bary f x j = ∑ i with f i = j, x i :=
  FunOnFinite.linearMap_apply_apply ℝ ℝ f x j

@[simp] theorem bary_id_apply (x : ι → ℝ) : bary id x = x :=
  DFunLike.congr_fun (FunOnFinite.linearMap_id ℝ ℝ ι) x

theorem bary_comp_apply (f : ι → κ) (g : κ → τ) (x : ι → ℝ) :
    bary (g ∘ f) x = bary g (bary f x) :=
  DFunLike.congr_fun (FunOnFinite.linearMap_comp ℝ ℝ f g) x

@[simp] theorem bary_single [DecidableEq ι] [DecidableEq κ] (f : ι → κ) (i : ι) :
    bary f (Pi.single i 1) = Pi.single (f i) 1 :=
  FunOnFinite.linearMap_piSingle ℝ ℝ f i 1

theorem sum_bary (f : ι → κ) (x : ι → ℝ) : ∑ j, bary f x j = ∑ i, x i := by
  classical
  simp only [bary_apply]
  exact Finset.sum_fiberwise Finset.univ f x

private theorem bary_support (f : ι → κ) (h : ∀ i ∈ S, f i ∈ T)
    (hx : ∀ i, i ∉ S → x i = 0) : ∀ j, j ∉ T → bary f x j = 0 := by
  classical
  intro j hj
  rw [bary_apply]
  refine Finset.sum_eq_zero fun i hi => hx i fun hiS => hj ?_
  rw [← (Finset.mem_filter.mp hi).2]
  exact h i hiS

theorem Point.bary (hx : Point S x) (f : ι → κ) (h : ∀ i ∈ S, f i ∈ T) :
    Point T (bary f x) :=
  ⟨(sum_bary f x).trans hx.1, bary_support f h hx.2⟩

theorem Tangent.bary (hx : Tangent S x) (f : ι → κ) (h : ∀ i ∈ S, f i ∈ T) :
    Tangent T (bary f x) :=
  ⟨(sum_bary f x).trans hx.1, bary_support f h hx.2⟩

theorem bary_congr (f g : ι → κ) (h : ∀ i ∈ S, f i = g i) (hx : ∀ i, i ∉ S → x i = 0) :
    bary f x = bary g x := by
  classical
  funext j
  simp only [bary_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · rw [h i hi]
  · simp [hx i hi]

end GlobalResolutions.Poly
