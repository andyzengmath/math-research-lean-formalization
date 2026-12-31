module

public import GlobalResolutions.ProjectedEdgeAlgebra
public import GlobalResolutions.ProjectedActionLaws
public import GlobalResolutions.ProjectedGenerators

@[expose] public section

/-!
# The generator equations suffice on a closed edge
-/

namespace GlobalResolutions.Kernel.Bar.Projected

variable {E R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {x : E}
    {P K U V : Forms E R 1}

theorem product_add_left {p : ℕ} (m : ℤ) (U V W : Forms E R p) :
    product m (U + V) W = product m U W + product m V W := by
  funext d y
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [product_eval, wedge_shuffle, Pi.add_apply, add_apply, add_mul, smul_add,
    Finset.sum_add_distrib]

/-- The relative action obeys the full matrix Leibniz rule on the edge. -/
theorem action_leibniz (hz : ZeroFormAt P x) (K : Forms E R 1)
    (hu : SmoothSliceAt U x) (hf : Fixed x P U) (hv : SmoothSliceAt V x) (m : ℤ) :
    EqOnSlice x (action P K (product m U V))
      (product (m + 1) (action P K U) V + (-1 : ℝ) ^ m • product m U (differential V)) := by
  intro d t ht
  have h := grassmann_leibniz hz hu hv hf m d ht
  simp only [grassmann, Pi.add_apply] at h
  simp only [action, edge_assoc 1 m, add_comm 1 m, product_add_left, Pi.add_apply, h, add_assoc]

/-- The generator equations force square zero on all smooth inputs. The two
terms containing dU carry opposite signs, including for mixed degrees of U. -/
theorem edge_square (hp : Projection x P) (g : Generators x P K)
    (hu : SmoothSliceAt U x) :
    EqOnSlice x (action P K (action P K U)) 0 := by
  have h1 := action_leibniz hp.zero K g.smooth g.fixed hu 1
  have h0 := action_leibniz hp.zero K hp.smooth hp.fixed hu.differential 0
  rw [zpow_one, neg_one_smul ℝ (product 1 K (differential U))] at h1
  rw [zpow_zero, one_smul ℝ (product 0 P (differential (differential U)))] at h0
  have hr := action_add P K (g.smooth.product hu 1) (hp.smooth.product hu.differential 0)
  intro d t ht
  have he : product 2 (action P K K) U d (x, t) = 0 := by
    ext v
    simp only [product_eval, wedge_shuffle, g.square _ t ht, Pi.zero_apply, zero_apply,
      zero_mul, smul_zero, Finset.sum_const_zero]
  have hd : product 0 P (differential (differential U)) d (x, t) = 0 := by
    ext v
    rw [hp.zero.product_left _ _ ht, FrameChange.differential_twice hu d ht]
    exact mul_zero _
  have hk := g.retract.product (V := differential U) (V' := differential U)
    (fun _ _ _ => rfl) 1 d t ht
  change action P K (product 1 K U + product 0 P (differential U)) d (x, t) = 0
  rw [hr d t ht, Pi.add_apply, Pi.add_apply, h1 d t ht, h0 d t ht]
  simp only [Pi.add_apply, Pi.neg_apply, zero_add, show (1 : ℤ) + 1 = 2 from rfl,
    he, hd, hk, add_zero, neg_add_cancel]

section Graded

open scoped Matrix.Norms.Operator

variable {l : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    {obj : n → Fin (l + 1)} {grade : n → ℤ} {a : Fin (l + 1)}
    {P K : Forms E (Matrix n n ℝ) 1}

/-- On a closed edge the projected generator equations classify the possible
values on P of an operator of degree one. The canonical action realizes them. -/
theorem edge_iff (hp : Projection x P) (hs : FramedSlot obj grade a a 0 P x) :
    (Generators x P K ∧ FramedSlot obj grade a a 1 K x) ↔
      Operator obj grade a x P (action P K) ∧ EqOnSlice x (action P K P) K := by
  constructor
  · rintro ⟨g, hk⟩
    refine ⟨?_, g.retract⟩
    exact ⟨fun {_ _} _ _ he => action_congr P K he,
      fun {_} hu _ => action_maps hp g.smooth g.fixed hu,
      fun {_ _ _} hu _ hf => action_slot hs hk hu hf,
      fun {_ _ _ m} hu hf _ hv => action_leibniz hp.zero K hu hf hv m,
      fun {_} hu _ => edge_square hp g hu⟩
  · rintro ⟨h, he⟩
    obtain ⟨hu, hf⟩ := h.maps hp.smooth hp.fixed
    refine ⟨⟨hu.congr he, ?_, he,
      (h.congr hu hf he).symm.trans (h.square hp.smooth hp.fixed)⟩, ?_⟩
    · intro d t ht v
      rw [← he d t ht]
      exact hf d t ht v
    · intro d t ht v
      rw [← he d t ht]
      exact h.degree hp.smooth hp.fixed hs d t ht v

end Graded

end GlobalResolutions.Kernel.Bar.Projected
