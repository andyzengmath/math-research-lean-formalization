module

public import GlobalResolutions.BarSmoothSlice

@[expose] public section

/-!
# Relative forms at a fixed parameter

The products and differentials only use values on the closed simplex.
A constant parameter family supplies the smooth extensions for each operation.
-/

namespace GlobalResolutions.Kernel.Bar.SmoothSliceAt

variable {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {p : ℕ}
    {f g : Forms E A p} {x : E}

theorem congr (hf : SmoothSliceAt f x)
    (he : ∀ d t, t ∈ ordered p → f d (x, t) = g d (x, t)) :
    SmoothSliceAt g x := by
  intro d t ht
  obtain ⟨U, a, ho, hm, ha, h⟩ := hf d t ht
  exact ⟨U, a, ho, hm, ha, fun s hs => (he d s hs.1).symm.trans (h hs)⟩

theorem differentiableWithinAt (hf : SmoothSliceAt f x) (d : Fin (p + 1))
    {t : Times p} (ht : t ∈ ordered p) :
    DifferentiableWithinAt ℝ (fun s => f d (x, s)) (ordered p) t :=
  ((hf.freeze d).contDiffWithinAt (Set.mem_univ (0 : ℝ)) ht).differentiableWithinAt
    (by simp)

theorem add (hf : SmoothSliceAt f x) (hg : SmoothSliceAt g x) :
    SmoothSliceAt (f + g) x := by
  have h : SmoothForms Set.univ (changeParameter (fun _ : ℝ => x) (f + g)) :=
    fun d => (hf.freeze d).add (hg.freeze d)
  exact h.slice (Set.mem_univ (0 : ℝ))

theorem product (hf : SmoothSliceAt f x) (hg : SmoothSliceAt g x) (m : ℤ) :
    SmoothSliceAt (Bar.product m f g) x := by
  have h := hf.freeze.product hg.freeze m
  rw [changeParameter_product] at h
  exact h.slice (Set.mem_univ (0 : ℝ))

theorem differential (hf : SmoothSliceAt f x) :
    SmoothSliceAt (Bar.differential f) x := by
  have h := hf.freeze.differential
  rw [changeParameter_differential] at h
  exact h.slice (Set.mem_univ (0 : ℝ))

end GlobalResolutions.Kernel.Bar.SmoothSliceAt
