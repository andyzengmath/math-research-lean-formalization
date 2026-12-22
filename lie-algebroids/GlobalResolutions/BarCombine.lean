module

public import GlobalResolutions.BarExtension

@[expose] public section

/-!
# Combining the two sides of the bar equation

Absolute normal convergence holds for arbitrary finite subsets of each
disjoint union. One can also combine contributions on a common index,
as when grouping the terms attached to the same homogeneous word.
-/

open GlobalResolutions.Kernel.Twist

namespace GlobalResolutions.Kernel

variable {E A I J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] {P : Set E}
    {t u : I → E → A} {v : J → E → A} {s w : E → A}

namespace Twist.Normal

theorem neg (h : Normal P t s) (hP : UniqueDiffOn ℝ P) :
    Normal P (fun i x => -t i x) (fun x => -s x) := by
  simpa only [neg_one_smul] using h.smul hP (-1 : ℝ)

theorem sub (h : Normal P t s) (g : Normal P u w) (hP : UniqueDiffOn ℝ P) :
    Normal P (fun i x => t i x - u i x) (fun x => s x - w x) := by
  simpa only [sub_eq_add_neg] using h.add (g.neg hP) hP

/-- Each summand retains its own index in the disjoint union. -/
theorem disjointSum (h : Normal P t s) (g : Normal P v w) (hP : UniqueDiffOn ℝ P) :
    Normal P (Sum.elim t v) (fun x => s x + w x) := by
  have hl : Normal P (Sum.elim t (0 : J → E → A)) s := by
    refine h.extend_zero .inl _ (fun _ => rfl) ?_
    rintro (i | j) hn
    · exact (hn ⟨i, rfl⟩).elim
    · rfl
  have hr : Normal P (Sum.elim (0 : I → E → A) v) w := by
    refine g.extend_zero .inr _ (fun _ => rfl) ?_
    rintro (i | j) hn
    · rfl
    · exact (hn ⟨j, rfl⟩).elim
  refine (hl.add hr hP).congr_terms ?_
  rintro (i | j) x _ <;> simp

end Twist.Normal

namespace Bar.Extends

theorem neg (h : Extends P s) : Extends P (fun x => -s x) := by
  simpa only [neg_one_smul] using h.smul (-1 : ℝ)

theorem sub (h : Extends P s) (g : Extends P w) : Extends P (fun x => s x - w x) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

end Bar.Extends

end GlobalResolutions.Kernel
