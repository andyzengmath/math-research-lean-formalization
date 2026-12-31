module

public import GlobalResolutions.UpperJets
public import GlobalResolutions.UpperJetScale
public import GlobalResolutions.UpperCut

@[expose] public section

/-!
# Top coefficient on the product of the two domains

Evaluate the original word on the two lists of jets, retaining the
time-first order. The block lengths can be specified by equalities
so the formula applies directly at a cut in a word of fixed length.
-/

open MeasureTheory GlobalResolutions.Kernel.Upper

noncomputable section

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {l r a b N m : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- Each argument receives the axis of its original label on the product. -/
def blockTop {q : Fin (l + r) → ℕ} (f : ∀ i, Coefficient E A (a + b + 1) (q i))
    (s : ℕ) (x : E) (w : (Times l × Times a) × (Times r × Times b)) : A :=
  jetTop f s x (axes l r a b) (blockJets w)

/-- The same top coefficient on the product with the original sizes specified. -/
def blockTopOfEq (hn : l + r = N) (hm : a + b = m)
    {q : Fin N → ℕ} (f : ∀ i, Coefficient E A (m + 1) (q i)) (s : ℕ) (x : E) :
    (Times l × Times a) × (Times r × Times b) → A := by
  subst N m
  exact blockTop f s x

/-- The two jets absorb the Jacobian at every ordered cut, almost everywhere. -/
theorem ae_blockTop {q : Fin (l + r) → ℕ} (f : ∀ i, Coefficient E A (a + b + 1) (q i))
    (s : ℕ) (x : E) :
    ∀ᵐ w ∂(measure l a).prod (measure r b),
      blockTop f s x w = Upper.weight l r (seam a b) •
        jetTop f s x direction (upperJet (heightIndex a b) (chart l r a b (seam a b) w)) := by
  filter_upwards [ae_chart_jets l r a b] with w hw
  rw [blockTop, ← hw]
  exact jetTop_chart _ _ _ _ _

theorem ae_blockTop_of_eq (hn : l + r = N) (hm : a + b = m)
    (j : Fin (m + 1)) (hj : j.val = a)
    {q : Fin N → ℕ} (f : ∀ i, Coefficient E A (m + 1) (q i)) (s : ℕ) (x : E) :
    ∀ᵐ w ∂(measure l a).prod (measure r b),
      blockTopOfEq hn hm f s x w = Upper.weight l r (seam a b) •
        jetTop f s x direction (upperJet j (chartOfEq hn hm (seam a b) w)) := by
  subst N m
  have h : j = heightIndex a b := Fin.ext hj
  subst j
  exact ae_blockTop f s x

end GlobalResolutions.Kernel.TimeShuffle.Raw
