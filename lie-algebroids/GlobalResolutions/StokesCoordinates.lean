module

public import GlobalResolutions.BarDifferential
public import GlobalResolutions.StokesFaces
public import GlobalResolutions.StokesMaps
public import GlobalResolutions.StokesSlices
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

/-!
# Integrating coordinate derivatives up to the boundary

Take derivatives within the full closed box. Each inserted line stays
in that box, including when the interval of ordered times degenerates.
-/

open Set MeasureTheory

namespace GlobalResolutions.Kernel.Stokes

variable {N n d m : ℕ} {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem isCompact_domain (N d : ℕ) : IsCompact (domain N d) :=
  (isCompact_ordered _).prod (isCompact_univ_pi fun _ => isCompact_Icc)

private theorem uniqueDiffOn_cube (d : ℕ) : UniqueDiffOn ℝ (cube d) :=
  uniqueDiffOn_convex (convex_pi fun _ _ => convex_Icc _ _)
    ((Bar.interior_ordered_nonempty d).mono
      (interior_mono (show ordered d ⊆ cube d from fun _ h => h.1)))

theorem uniqueDiffOn_box (N d : ℕ) : UniqueDiffOn ℝ (cube N ×ˢ cube d) :=
  (uniqueDiffOn_cube N).prod (uniqueDiffOn_cube d)

theorem continuousOn_partial {F : Times N × Times d → A}
    (hF : ContDiffOn ℝ 1 F (cube N ×ˢ cube d)) (v : Times N × Times d) :
    ContinuousOn (fun x => fderivWithin ℝ F (cube N ×ˢ cube d) x v) (cube N ×ˢ cube d) :=
  (hF.continuousOn_fderivWithin (uniqueDiffOn_box N d) le_rfl).clm_apply continuousOn_const

private theorem hasDerivAt_insertNth (i : Fin (n + 1)) (w : Times n) (s : ℝ) :
    HasDerivAt (fun u => i.insertNth u w : ℝ → Times (n + 1)) (Pi.single i 1) s := by
  refine hasDerivAt_pi.mpr fun j => ?_
  rcases i.eq_self_or_eq_succAbove j with h | ⟨a, h⟩ <;> subst j
  · simpa using hasDerivAt_id' s
  · simpa [i.succAbove_ne] using hasDerivAt_const s (w a)

variable [CompleteSpace A]

/-- The two time traces omit consecutive vertices, in increasing vertex order. -/
theorem integral_time_partial (i : Fin (n + 1)) {F : Times (n + 1) × Times d → A}
    (hF : ContDiffOn ℝ 1 F (cube (n + 1) ×ˢ cube d)) :
    (∫ x, fderivWithin ℝ F (cube (n + 1) ×ˢ cube d) x (Pi.single i 1, 0)
        ∂measure (n + 1) d) =
      (∫ w, F (timeFace d i.castSucc w) ∂measure n d) -
        ∫ w, F (timeFace d i.succ w) ∂measure n d := by
  have hd := hF.differentiableOn one_ne_zero
  have r := integral_time_deriv i hF.continuousOn
    (continuousOn_partial hF (Pi.single i 1, 0)) (by
      intro w hw s hs
      have h := (hasDerivAt_insertNth i w.1 s).prodMk (hasDerivAt_const s w.2)
      have hm : MapsTo (fun u => (i.insertNth u w.1, w.2)) (Icc (0 : ℝ) 1)
          (cube (n + 1) ×ˢ cube d) :=
        fun _ hu => ⟨OrderedSlice.insertNth_mem_cube i hu hw.1, hw.2⟩
      exact (hd _ (hm hs)).hasFDerivWithinAt.comp_hasDerivWithinAt s h.hasDerivWithinAt hm)
  simpa only [insert_upper, insert_lower, timeFace] using r

/-- A height derivative integrates to the upper trace minus the lower trace. -/
theorem integral_height_partial (j : Fin (m + 1)) {F : Times N × Times (m + 1) → A}
    (hF : ContDiffOn ℝ 1 F (cube N ×ˢ cube (m + 1))) :
    (∫ x, fderivWithin ℝ F (cube N ×ˢ cube (m + 1)) x (0, Pi.single j 1)
        ∂measure N (m + 1)) =
      (∫ w, F (heightFace N j 1 w) ∂measure N m) -
        ∫ w, F (heightFace N j 0 w) ∂measure N m := by
  refine integral_height_deriv j hF.continuousOn
    (continuousOn_partial hF (0, Pi.single j 1)) ?_
  intro w hw s hs
  have h := (hasDerivAt_const s w.1).prodMk (hasDerivAt_insertNth j w.2 s)
  have hm : MapsTo (fun u => (w.1, j.insertNth u w.2)) (Icc (0 : ℝ) 1)
      (cube N ×ˢ cube (m + 1)) :=
    fun _ hu => ⟨hw.1, OrderedSlice.insertNth_mem_cube j hu hw.2⟩
  exact (hF.differentiableOn one_ne_zero _ (hm hs)).hasFDerivWithinAt.comp_hasDerivWithinAt
    s h.hasDerivWithinAt hm

end GlobalResolutions.Kernel.Stokes
