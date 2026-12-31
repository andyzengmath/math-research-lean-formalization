module

public import GlobalResolutions.ScalarOperations

@[expose] public section

/-!
# Degree support in every simplex dimension

The word component requires dimension one plus its suspended degree.
Each term of the bar equation requires one further degree. When that
integer is negative all terms vanish on every simplex.
-/

namespace GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar

variable {N n p : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

section

variable {q : Fin N → ℕ} (f : ∀ i, Bar.Form E A p (q i)) (x : E)

theorem component_zero_of_degree (h : 1 + Cut.surplus q ≠ (p : ℤ)) :
    component f x = 0 :=
  by_contra fun hn => h (component_degree hn)

theorem component_negative (h : 1 + Cut.surplus q < 0) : component f x = 0 :=
  component_zero_of_degree f x (by omega)

theorem omitted_zero_of_degree {d : ℕ} (f : ∀ i, Bar.Form E A (d + 1) (q i)) (x : E)
    (v : Fin (d + 2)) (h : 2 + Cut.surplus q ≠ ((d + 1 : ℕ) : ℤ)) :
    component (fun i => (Bar.Face.omitVertex v).pullForm (f i)) x = 0 :=
  component_zero_of_degree _ x (by omega)

theorem omissions_zero_of_degree (h : 2 + Cut.surplus q ≠ (p : ℤ)) :
    omissions f x = 0 := by
  cases p with
  | zero => rfl
  | succ d =>
    exact Finset.sum_eq_zero fun v _ => smul_eq_zero_of_right _ (omitted_zero_of_degree f x v h)

theorem derived_zero_of_degree (i : Fin N) (h : 2 + Cut.surplus q ≠ (p : ℤ)) :
    component (derived f i) x = 0 := by
  apply component_zero_of_degree
  rw [Cut.surplus_raised]
  omega

end

variable {q : Fin (n + 1) → ℕ} (f : ∀ i, Bar.Form E A p (q i)) (x : E)

theorem merged_zero_of_degree (i : Fin n) (h : 2 + Cut.surplus q ≠ (p : ℤ)) :
    component (merged f i) x = 0 := by
  apply component_zero_of_degree
  rw [Cut.surplus_merged]
  omega

theorem orderedCup_zero_of_degree (i : Fin n) (h : 2 + Cut.surplus q ≠ (p : ℤ)) :
    orderedCup f x i = 0 :=
  by_contra fun hn => h (orderedCup_degree f x i hn)

theorem negative_equation_terms (h : 2 + Cut.surplus q < 0) :
    omissions f x = 0 ∧ (∀ i, orderedCup f x i = 0) ∧
      (∀ i, component (derived f i) x = 0) ∧ ∀ i, component (merged f i) x = 0 := by
  have hd : 2 + Cut.surplus q ≠ (p : ℤ) := by omega
  exact ⟨omissions_zero_of_degree f x hd, fun i => orderedCup_zero_of_degree f x i hd,
    fun i => derived_zero_of_degree f x i hd, fun i => merged_zero_of_degree f x i hd⟩

end GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar
