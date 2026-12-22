module

public import GlobalResolutions.BarInputCochain
public import GlobalResolutions.BarTargetCochain
public import GlobalResolutions.BarRearrange

@[expose] public section

/-!
# Twisting the framed identities on all faces

The remaining analytic input is a family of equations on individual
finite words. Its quantifier includes each positive-dimensional face
of the given simplex. At vertices the two sums agree by finite
evaluation. Normal convergence gives the passage to the infinite sums.
-/

open CategoryTheory
open scoped Simplicial
open GlobalResolutions.Kernel.Twist
open GlobalResolutions.Raw (Cochain signedProduct)

noncomputable section

namespace GlobalResolutions.Kernel.Bar

variable {p k : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (m : Fin k → ℤ) (f : Input k → Forms E A p)

/-- The outstanding Stokes identities, each on a single homogeneous word
on a nonzero-dimensional face, including the whole simplex. -/
def FaceWordIdentities (x : E) : Prop :=
  ∀ {q : ℕ} (e : Face p q), 0 < q → ∀ z : ExpansionIndex q k, Contributing z →
    outputWord m (fun i => e.pull (f i)) z x = inputWord m (fun i => e.pull (f i)) z x

theorem faceWordIdentities_vertex (f : Input k → Forms E A 0) (x : E) :
    FaceWordIdentities m f x := by
  intro q e hq
  exact (not_le.mpr hq e.dim_le).elim

theorem FaceWordIdentities.pull {m : Fin k → ℤ} {f : Input k → Forms E A p}
    {x : E} (h : FaceWordIdentities m f x)
    {q : ℕ} (e : Face p q) : FaceWordIdentities m (fun i => e.pull (f i)) x := by
  intro r g
  simpa only [Face.pull_comp] using h (e.comp g)

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace A] {P : Set E} (hf : ∀ i, SmoothForms P (f i)) (hP : UniqueDiffOn ℝ P)
    {x : E} (hx : x ∈ P) (hflat : FlatAt f x)

include hf hP hx hflat

/-- At one simplex only the identities on that simplex are needed. -/
theorem outputSum_of_flat
    (hw : 0 < p → ∀ z, Contributing z → outputWord m f z x = inputWord m f z x) :
    outputSum m f x = homTerms m f x + compositionTerms m f x :=
  (sums_eq_of_contributing m f hf hP hx hw).trans (inputSum_of_flat m f hf hP hx hflat)

/-- The same original inputs work on every face. On the auxiliary
cochains the signed equation holds also at noninjective simplices by
normalization of the zero extension. -/
theorem cochain_equation (hw : FaceWordIdentities m f x) :
    targetCochain m f x = homCochain m f x + compositionCochain m f x := by
  refine Face.ext_normalized (targetCochain_normalized m f x)
    ((homCochain_normalized m f x).add (compositionCochain_normalized m f x)) ?_
  intro q e
  rw [targetCochain_apply, Raw.Cochain.add_val, homCochain_apply m f hf hx,
    compositionCochain_apply]
  exact outputSum_of_flat m _ (fun i => (hf i).pull e) hP hx (hflat.pull hf hx e) (hw e)

end GlobalResolutions.Kernel.Bar
