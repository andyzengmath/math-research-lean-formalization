module

public import GlobalResolutions.BarSimplexProduct
public import GlobalResolutions.BarAlgebraInputForms

@[expose] public section

/-!
# Relative differentiation along all simplex operators

The derivative in the simplex variables uses the closed ordered
simplex, including its boundary. It commutes with any affine
simplex pullback even if the image lies in a proper face.
-/

open GlobalResolutions.Kernel.Twist

namespace GlobalResolutions.Kernel.Bar

variable {p q k : ℕ} {E A R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

section Differential

variable [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem formComponent_differential_succ (f : Forms E A p) (a : ℕ) :
    formComponent (differential f) (a + 1) = exteriorDerivative (formComponent f a) := by
  apply formComponent_eq
  intro h
  rw [formComponent, dite_eq_left (by omega : a < p + 1)]
  exact differential_succ f ⟨a, by omega⟩

namespace SimplexMap

variable (σ : SimplexMap p q) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} {x : E} {t : Times q}

/-- Differentiate each summand with the other arguments held fixed. -/
theorem pull_exteriorDerivative {a : ℕ} {f : Form E A p a}
    (hf : SmoothForm P f) (hx : x ∈ P) (ht : t ∈ ordered q) :
    σ.pullForm (exteriorDerivative f) (x, t) =
      exteriorDerivative (σ.pullForm f) (x, t) := by
  apply ContinuousAlternatingMap.ext
  intro v
  change exteriorDerivative f (x, σ.map t) (σ.linear ∘ v) = _
  have hm := σ.mapsTo_ordered ht
  rw [hf.exteriorDerivative_apply hx hm, (hf.pullSimplex σ).exteriorDerivative_apply hx ht]
  have hd := (hf.contDiffWithinAt hx hm).differentiableWithinAt (by simp)
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := hd.continuousAlternatingMap_apply_const (i.removeNth (σ.linear ∘ v))
  have hc := (h.hasFDerivWithinAt.comp t (σ.hasFDerivAt t).hasFDerivWithinAt
    σ.mapsTo_ordered).fderivWithin (uniqueDiffOn_ordered q t ht)
  congr 1
  exact (congrArg (fun L : Times q →L[ℝ] A => L (v i)) hc).symm

theorem pull_differential {f : Forms E A p} (hf : SmoothForms P f) (hx : x ∈ P)
    (b : Fin (q + 1)) (ht : t ∈ ordered q) :
    σ.pull (differential f) b (x, t) = differential (σ.pull f) b (x, t) := by
  cases b using Fin.cases with
  | zero =>
    change σ.pullForm (formComponent (differential f) 0) (x, t) = _
    rw [formComponent, dite_eq_left (Nat.succ_pos p)]
    rfl
  | succ i =>
    change σ.pullForm (formComponent (differential f) (i.val + 1)) (x, t) =
      exteriorDerivative (σ.pullForm (formComponent f i.val)) (x, t)
    rw [formComponent_differential_succ]
    exact σ.pull_exteriorDerivative (hf.formComponent i.val) hx ht

end SimplexMap

end Differential

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {x : E} {t : Times q}

namespace SimplexMap

variable (σ : SimplexMap p q)

theorem pull_curvature {f : Forms E R p} (hf : SmoothForms P f) (hx : x ∈ P)
    (b : Fin (q + 1)) (ht : t ∈ ordered q) :
    σ.pull (curvature f) b (x, t) = curvature (σ.pull f) b (x, t) := by
  simp only [curvature, pull_add, pull_product, Pi.add_apply, σ.pull_differential hf hx b ht]

theorem pull_homDifferential (m : ℤ) (target source : Forms E R p) {φ : Forms E R p}
    (hφ : SmoothForms P φ) (hx : x ∈ P) (b : Fin (q + 1)) (ht : t ∈ ordered q) :
    σ.pull (homDifferential m target φ source) b (x, t) =
      homDifferential m (σ.pull target) (σ.pull φ) (σ.pull source) b (x, t) := by
  simp only [homDifferential, pull_add, pull_sub, pull_smul, pull_product,
    Pi.sub_apply, Pi.add_apply, σ.pull_differential hφ hx b ht]

end SimplexMap

/-- Only the structure forms require smoothness to transport flatness. -/
theorem FlatAt.pullSimplex {f : Input k → Forms E R p} (flat : FlatAt f x)
    (hf : ∀ a, SmoothForms P (f (.inl a))) (hx : x ∈ P) (σ : SimplexMap p q) :
    FlatAt (fun i => σ.pull (f i)) x := by
  intro a b t ht
  rw [← σ.pull_curvature (hf a) hx b ht]
  apply ContinuousAlternatingMap.ext
  intro v
  rw [SimplexMap.pull_apply, formComponent]
  split
  · rw [flat a _ _ (σ.mapsTo_ordered ht)]
    rfl
  · rfl

end GlobalResolutions.Kernel.Bar
