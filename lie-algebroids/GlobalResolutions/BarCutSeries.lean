module

public import GlobalResolutions.BarCutLabels
public import GlobalResolutions.BarExtension
public import GlobalResolutions.BarSeries
public import GlobalResolutions.BarSuspension

@[expose] public section

/-!
# Ordered products at cuts in inserted words

The two restrictions use the same input forms on the simplex of dimension
p + q. For a cut at object a the front word has k − a morphisms and the
back word has a. Both words contain at least one letter, also when a side
has arity zero. Their insertion counts and form degrees vary independently.
-/

open GlobalResolutions.Kernel.Twist

noncomputable section

namespace GlobalResolutions.Kernel.Bar

variable {k : ℕ}

/-- All homogeneous choices for a word containing at least one letter. -/
abbrev NonemptyExpansion (p k : ℕ) :=
  {z : ExpansionIndex p k // 0 < (blocks z.1).length}

/-- Independent form degrees for the front and back factors at a cut. -/
abbrev CutDegrees (p q : ℕ) (a : Fin (k + 1)) (z : CutPair a) :=
  (Fin (blocks z.1.val).length → Fin (p + 1)) × (Fin (blocks z.2.val).length → Fin (q + 1))

abbrev CutExpansion (p q k : ℕ) := Σ u : Cut k, CutDegrees p q u.index u.pair

/-- Carry the two degree choices through the occurrence bijection and
attach each to its own insertion counts. -/
def cutExpansionEquiv (p q k : ℕ) :
    CutExpansion p q k ≃
      Σ a : Fin (k + 1), NonemptyExpansion p (k - a.val) × NonemptyExpansion q a.val := by
  refine (Equiv.sigmaCongrLeft (β := fun z : Σ a : Fin (k + 1), CutPair a =>
    CutDegrees p q z.1 z.2) (cutEquiv k)).trans ?_
  refine (Equiv.sigmaAssoc (CutDegrees p q)).trans ?_
  refine Equiv.sigmaCongrRight fun a => ?_
  exact
    { toFun := fun z =>
        (⟨⟨z.1.1.val, z.2.1⟩, z.1.1.property⟩, ⟨⟨z.1.2.val, z.2.2⟩, z.1.2.property⟩)
      invFun := fun z =>
        ⟨(⟨z.1.val.1, z.1.property⟩, ⟨z.2.val.1, z.2.property⟩), (z.1.val.2, z.2.val.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

variable {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (p q : ℕ) (m : Fin k → ℤ) (f : Input k → Forms E A (p + q))

def cutFront (a : Fin (k + 1)) (i : Input (k - a.val)) : Forms E A p :=
  (Face.front p q).pull (f (frontInput a i))

def cutBack (a : Fin (k + 1)) (i : Input a.val) : Forms E A q :=
  (Face.back p q).pull (f (backInput a i))

/-- The two factors occur in the same order as in the original word. -/
def cutTerm (u : Cut k) (x : E) : A :=
  (-1 : ℝ) ^ cutSign m u.index p q •
    (word (frontDegrees m u.index) (cutFront p q f u.index) u.pair.1.val x *
      word (backDegrees m u.index) (cutBack p q f u.index) u.pair.2.val x)

/-- The raw product on one fixed pair of simplex degrees, summed over the common object. -/
def cuts (x : E) : A :=
  ∑ a : Fin (k + 1), (-1 : ℝ) ^ cutSign m a p q •
    (series (frontDegrees m a) (cutFront p q f a) x *
      series (backDegrees m a) (cutBack p q f a) x)

/-- The homogeneous summand before grouping either factor. -/
def cutExpanded (z : CutExpansion p q k) (x : E) : A :=
  (-1 : ℝ) ^ cutSign m z.1.index p q •
    (expanded (frontDegrees m z.1.index) (cutFront p q f z.1.index)
      ⟨z.1.pair.1.val, z.2.1⟩ x *
     expanded (backDegrees m z.1.index) (cutBack p q f z.1.index)
      ⟨z.1.pair.2.val, z.2.2⟩ x)

theorem cutTerm_eq_sum (u : Cut k) (x : E) :
    cutTerm p q m f u x = ∑ b : CutDegrees p q u.index u.pair, cutExpanded p q m f ⟨u, b⟩ x := by
  simp only [cutTerm, cutExpanded, word_eq_sum, Fintype.sum_prod_type, Finset.sum_mul_sum,
    Finset.smul_sum]

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace A] {P : Set E}

theorem normal_nonempty_expanded {p : ℕ} (m : Fin k → ℤ) (f : Input k → Forms E A p)
    (hf : ∀ i, SmoothForms P (f i)) (hP : UniqueDiffOn ℝ P) :
    Normal P (fun z : NonemptyExpansion p k => expanded m f z.val) (series m f) := by
  refine (normal_expanded m f hf hP).subtype (fun z => 0 < (blocks z.1).length) ?_
  intro z hz
  cases p with
  | zero => exact word_empty m f z.1 (Nat.eq_zero_of_not_pos hz)
  | succ p =>
    funext x
    rw [expanded_succ, contribution, ite_eq_right hz]
    rfl

variable (hf : ∀ i, SmoothForms P (f i)) (hP : UniqueDiffOn ℝ P)

include hf in
theorem extends_cuts : Extends P (cuts p q m f) := by
  unfold cuts
  apply extends_sum
  intro a _
  have hl := extends_series (frontDegrees m a) (cutFront p q f a) (fun i => (hf _).pull _)
  have hr := extends_series (backDegrees m a) (cutBack p q f a) (fun i => (hf _).pull _)
  exact (hl.mul hr).smul _

include hf hP

/-- Normal convergence over all original cuts, including cuts inside a structure block. -/
theorem normal_cuts : Normal P (cutTerm p q m f) (cuts p q m f) := by
  have h (a : Fin (k + 1)) :=
    ((normal_nonempty (frontDegrees m a) (cutFront p q f a) (fun i => (hf _).pull _) hP).mul
      (normal_nonempty (backDegrees m a) (cutBack p q f a) (fun i => (hf _).pull _) hP)
      hP).smul hP ((-1 : ℝ) ^ cutSign m a p q)
  exact (Normal.sigma (J := CutPair) h hP).reindex (cutEquiv k) _ (fun _ => rfl)

/-- The same limit for arbitrary finite subsets of cuts with homogeneous assignments. -/
theorem normal_cuts_expanded : Normal P (cutExpanded p q m f) (cuts p q m f) := by
  have h (a : Fin (k + 1)) :=
    ((normal_nonempty_expanded (frontDegrees m a) (cutFront p q f a)
      (fun i => (hf _).pull _) hP).mul
      (normal_nonempty_expanded (backDegrees m a) (cutBack p q f a)
        (fun i => (hf _).pull _) hP) hP).smul hP ((-1 : ℝ) ^ cutSign m a p q)
  exact (Normal.sigma (J := fun a : Fin (k + 1) =>
      NonemptyExpansion p (k - a.val) × NonemptyExpansion q a.val) h hP).reindex
    (cutExpansionEquiv p q k) _ (fun _ => rfl)

end GlobalResolutions.Kernel.Bar
