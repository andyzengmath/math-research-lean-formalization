module

public import GlobalResolutions.BarAlgebraInputForms
public import GlobalResolutions.BarFaces

@[expose] public section

/-!
# Restricting a flat family to an affine face

Each splitting of a degree on the face fits in the ambient dimension.
The derivative of the affine face map is constant, so the relative
exterior derivative commutes with restriction on the closed simplex.
The parameter stays fixed throughout.
-/

open GlobalResolutions.Kernel.Twist

namespace GlobalResolutions.Kernel.Bar

variable {E A R : Type*} {p q k : ℕ} [NormedRing R] [NormedAlgebra ℝ R]

namespace Face

variable (e : Face p q)

/-- A splitting of a face degree cannot involve a component above that degree. -/
private def degreeSplittings (b : Fin (q + 1)) :
    {s : Fin (q + 1) × Fin (q + 1) // s.1.val + s.2.val = b.val} ≃
      {s : Fin (p + 1) × Fin (p + 1) // s.1.val + s.2.val = b.val} where
  toFun s := ⟨(s.val.1.castLE (Nat.succ_le_succ e.dim_le),
    s.val.2.castLE (Nat.succ_le_succ e.dim_le)), s.property⟩
  invFun s := ⟨(⟨s.val.1.val, by have h := s.property; omega⟩,
    ⟨s.val.2.val, by have h := s.property; omega⟩), s.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The two factors keep their order and their internal crossing sign. -/
theorem pull_product (m : ℤ) (f g : Forms E R p) :
    e.pull (product m f g) = product m (e.pull f) (e.pull g) := by
  funext b ⟨x,t⟩
  apply ContinuousAlternatingMap.ext
  intro v
  rw [pull_apply, product_eval, product_eval]
  symm
  refine Fintype.sum_equiv (e.degreeSplittings b) _ _ fun s => ?_
  rw [wedge_apply, wedge_apply]
  rfl

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {x : E} {t : Times q}

section Differential

variable [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- Apply the chain rule with all tangent arguments except the differentiated
one held fixed. The same derivative within the simplex works at its boundary. -/
theorem pull_exteriorDerivative {a : ℕ} {f : Form E A p a}
    (hf : SmoothForm P f) (hx : x ∈ P) (ht : t ∈ ordered q) :
    e.pullForm (exteriorDerivative f) (x, t) = exteriorDerivative (e.pullForm f) (x, t) := by
  apply ContinuousAlternatingMap.ext
  intro v
  change exteriorDerivative f (x, e.map t) (e.linear ∘ v) = _
  have hm := e.mapsTo_ordered ht
  rw [hf.exteriorDerivative_apply hx hm, (hf.pull e).exteriorDerivative_apply hx ht]
  have hd := (hf.contDiffWithinAt hx hm).differentiableWithinAt (by simp)
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := hd.continuousAlternatingMap_apply_const (i.removeNth (e.linear ∘ v))
  have hc := (h.hasFDerivWithinAt.comp t (e.hasFDerivAt t).hasFDerivWithinAt
    e.mapsTo_ordered).fderivWithin (uniqueDiffOn_ordered q t ht)
  congr 1
  exact (congrArg (fun L : Times q →L[ℝ] A => L (v i)) hc).symm

theorem pull_differential {f : Forms E A p} (hf : SmoothForms P f) (hx : x ∈ P)
    (b : Fin (q + 1)) (ht : t ∈ ordered q) :
    e.pull (differential f) b (x, t) = differential (e.pull f) b (x, t) := by
  cases b using Fin.cases with
  | zero => rfl
  | succ i =>
    exact e.pull_exteriorDerivative (hf (i.castSucc.castLE (Nat.succ_le_succ e.dim_le))) hx ht

end Differential

theorem pull_curvature {f : Forms E R p} (hf : SmoothForms P f) (hx : x ∈ P)
    (b : Fin (q + 1)) (ht : t ∈ ordered q) :
    e.pull (curvature f) b (x, t) = curvature (e.pull f) b (x, t) := by
  apply ContinuousAlternatingMap.ext
  intro v
  change e.pull (differential f) b (x, t) v + e.pull (product 1 f f) b (x, t) v = _
  rw [e.pull_differential hf hx b ht, e.pull_product]
  rfl

theorem pull_homDifferential (m : ℤ) (target source : Forms E R p) {φ : Forms E R p}
    (hφ : SmoothForms P φ) (hx : x ∈ P) (b : Fin (q + 1)) (ht : t ∈ ordered q) :
    e.pull (homDifferential m target φ source) b (x, t) =
      homDifferential m (e.pull target) (e.pull φ) (e.pull source) b (x, t) := by
  apply ContinuousAlternatingMap.ext
  intro v
  change e.pull (differential φ) b (x, t) v + e.pull (product 1 target φ) b (x, t) v -
    (-1 : ℝ) ^ m • e.pull (product m φ source) b (x, t) v = _
  rw [e.pull_differential hφ hx b ht, e.pull_product, e.pull_product]
  rfl

end Face

/-- Flatness of the original structure forms suffices on every face, including a vertex. -/
theorem FlatAt.pull [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {x : E}
    {f : Input k → Forms E R p} (flat : FlatAt f x)
    (hf : ∀ i, SmoothForms P (f i)) (hx : x ∈ P) (e : Face p q) :
    FlatAt (fun i => e.pull (f i)) x := by
  intro a b t ht
  rw [← e.pull_curvature (hf (.inl a)) hx b ht]
  apply ContinuousAlternatingMap.ext
  intro v
  rw [Face.pull_apply, flat a _ _ (e.mapsTo_ordered ht)]
  rfl

end GlobalResolutions.Kernel.Bar
