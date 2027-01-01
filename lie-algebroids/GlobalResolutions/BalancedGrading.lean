module

public import GlobalResolutions.Sign
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.DirectSum.Decomposition

@[expose] public section

/-!
# Integer gradings of real vector spaces

A grading is an internal direct sum. Elements have finite support, but the set of
nonzero summands need not be bounded in either direction.
-/

noncomputable section

namespace GlobalResolutions.Kernel.Balanced

variable {M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]

/-- A grading of a real vector space by the integers: a family of subspaces `part i` whose direct
sum is the whole space. -/
structure Grading (M : Type*) [AddCommGroup M] [Module ℝ M] where
  /-- The elements of degree `i`. -/
  part : ℤ → Submodule ℝ M
  /-- The decomposition of an element into its homogeneous components. -/
  decomp : DirectSum.Decomposition part

namespace Grading

variable (G : Grading M)

@[elab_as_elim]
theorem induction {P : M → Prop} (x : M)
    (hom : ∀ (i : ℤ) (v : M), v ∈ G.part i → P v)
    (add : ∀ u v, P u → P v → P (u + v)) : P x := by
  let _ := G.decomp
  exact DirectSum.Decomposition.inductionOn G.part (motive := P)
    (hom 0 0 (zero_mem _)) (fun {i} u => hom i u u.property) add x

/-- Assemble degree-dependent operators without choosing a homogeneous expansion. -/
def liftPieces (F : ℤ → M →ₗ[ℝ] N) : M →ₗ[ℝ] N :=
  let _ := G.decomp
  (DirectSum.toModule ℝ ℤ N (fun i => (F i).comp (G.part i).subtype)).comp
    (DirectSum.decomposeLinearEquiv G.part).toLinearMap

theorem liftPieces_of_mem (F : ℤ → M →ₗ[ℝ] N) {i : ℤ} {x : M}
    (hx : x ∈ G.part i) : G.liftPieces F x = F i x := by
  let _ := G.decomp
  let u : G.part i := ⟨x, hx⟩
  change (DirectSum.toModule ℝ ℤ N (fun j => (F j).comp (G.part j).subtype))
    (DirectSum.decomposeLinearEquiv G.part u) = F i x
  rw [DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.toModule_lof]
  rfl

/-- The linear map which multiplies an element of degree `i` by `(-1) ^ i`. -/
def parity : M →ₗ[ℝ] M :=
  G.liftPieces fun i => koszul i • LinearMap.id

theorem parity_of_mem {i : ℤ} {x : M} (hx : x ∈ G.part i) :
    G.parity x = koszul i • x := by
  rw [parity, G.liftPieces_of_mem _ hx]
  rfl

end Grading

end GlobalResolutions.Kernel.Balanced
