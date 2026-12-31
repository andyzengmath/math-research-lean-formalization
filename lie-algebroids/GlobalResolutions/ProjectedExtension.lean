module

public import GlobalResolutions.ProjectedRealization
public import GlobalResolutions.ProjectedEdge

@[expose] public section

/-!
# The graded extension and its uniqueness on projected columns
-/

open scoped Matrix.Norms.Operator

namespace GlobalResolutions.Kernel.Bar.Projected

variable {p l : ℕ} {E n : Type*} [Fintype n] [DecidableEq n]
    {obj : n → Fin (l + 1)} {grade : n → ℤ} {a : Fin (l + 1)} {x : E}
    {P U V : Forms E (Matrix n n ℝ) p}
    {D : Forms E (Matrix n n ℝ) p → Forms E (Matrix n n ℝ) p}

namespace Operator

variable (h : Operator obj grade a x P D) (hp : Projection x P)
    (hs : FramedSlot obj grade a a 0 P x)

include h hp hs

theorem ambient_slot : FramedSlot obj grade a a 1 (ambient P (D P)) x := by
  have hk := h.degree hp.smooth hp.fixed hs
  have hd := FrameChange.differential_slot hs hp.smooth
  exact fun d t ht v => Submodule.sub_mem _ (hk d t ht v) (hd d t ht v)

/-- Testing an extension on the generator matrix suffices for every smooth column. -/
theorem extends_iff (A : Forms E (Matrix n n ℝ) p) :
    (∀ U, SmoothSliceAt U x → Fixed x P U → EqOnSlice x (covariant A U) (D U)) ↔
      EqOnSlice x (covariant A P) (D P) := by
  exact ⟨fun H => H P hp.smooth hp.fixed, fun he _ hu hf =>
    (covariant_of_columns hp he hu hf).trans (h.action_eq hp hs hu hf).symm⟩

end Operator

/-- Every ambient representative has the same right restriction. Its values
on the complementary summand may vary. -/
theorem restriction_unique {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    {P A : Forms E R p} {D : Forms E R p → Forms E R p} (hp : Projection x P)
    (ha : ∀ U, SmoothSliceAt U x → Fixed x P U → EqOnSlice x (covariant A U) (D U)) :
    EqOnSlice x (product 1 A P) (ambient P (D P)) := by
  intro d t ht
  exact eq_sub_iff_add_eq'.mpr (ha P hp.smooth hp.fixed d t ht)

/-- The projected derivative on any graded image is a differential on an edge. -/
theorem edge_operator {P : Forms E (Matrix n n ℝ) 1} (hp : Projection x P)
    (hs : FramedSlot obj grade a a 0 P x) :
    Operator obj grade a x P (grassmann P) where
  congr {_ _} _ _ he := EqOnSlice.product (U := P) (U' := P)
    (fun _ _ _ => rfl) he.differential 0
  maps {_} hu _ := ⟨hp.smooth.product hu.differential 0, hp.project _⟩
  degree {_ _ _} hu _ h := by
    have hf := hs.product (FrameChange.differential_slot h hu)
    rw [zero_add] at hf
    exact hf
  leibniz {_ _ _ m} hu hf _ hv d _ ht := grassmann_leibniz hp.zero hu hv hf m d ht
  square {U} _ _ d _ ht := grassmann_square P U d ht

end GlobalResolutions.Kernel.Bar.Projected
