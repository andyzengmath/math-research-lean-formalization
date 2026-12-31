module

public import GlobalResolutions.ProjectedMorphism
public import GlobalResolutions.ProjectedAction

@[expose] public section

/-!
# Maps out of a projected module
-/

open scoped Matrix.Norms.Operator

namespace GlobalResolutions.Kernel.Bar.Projected

variable {p l : ℕ} {E n : Type*} [Fintype n] [DecidableEq n]
    {obj : n → Fin (l + 1)} {grade : n → ℤ} {a b c : Fin (l + 1)} {m r : ℤ} {x : E}
    {P Q S U V W : Forms E (Matrix n n ℝ) p}
    {Φ Ψ D F : Forms E (Matrix n n ℝ) p → Forms E (Matrix n n ℝ) p}

namespace Morphism

variable (h : Morphism obj grade a b m x P Q Φ) (hq : Projection x Q)
    (sq : FramedSlot obj grade b b 0 Q x)

include h hq sq

/-- Evaluation on Q determines the action on every smooth projected matrix. -/
theorem action_eq (hu : SmoothSliceAt U x) (hf : Fixed x Q U) :
    EqOnSlice x (Φ U) (product m (Φ Q) U) := by
  have h0 := h.linear hq.smooth hq.fixed sq hu
  rw [add_zero] at h0
  exact (h.congr hu hf (hf.eq hq.zero).symm).trans h0

theorem slot : FramedSlot obj grade a b m (Φ Q) x := by
  simpa only [add_zero] using h.degree hq.smooth hq.fixed sq

/-- A representative is supported on the target on the left and on the source
on the right. This is stronger than support in the two free blocks. -/
theorem supported :
    Fixed x P (Φ Q) ∧ EqOnSlice x (product m (Φ Q) Q) (Φ Q) :=
  ⟨(h.maps hq.smooth hq.fixed).2, (h.action_eq hq sq hq.smooth hq.fixed).symm⟩

theorem eq_iff (g : Morphism obj grade a b m x P Q Ψ) :
    (∀ U, SmoothSliceAt U x → Fixed x Q U → EqOnSlice x (Φ U) (Ψ U)) ↔
      EqOnSlice x (Φ Q) (Ψ Q) := by
  refine ⟨fun e => e Q hq.smooth hq.fixed, ?_⟩
  intro e U hu hf
  exact (h.action_eq hq sq hu hf).trans
    ((e.product (fun _ _ _ => rfl) m).trans (g.action_eq hq sq hu hf).symm)

theorem map_add (hu : SmoothSliceAt U x) (hf : Fixed x Q U) (hv : SmoothSliceAt V x)
    (hg : Fixed x Q V) : EqOnSlice x (Φ (U + V)) (Φ U + Φ V) := by
  intro d t ht
  rw [h.action_eq hq sq (hu.add hv) (hf.add hg) d t ht, product_add_right,
    Pi.add_apply, Pi.add_apply, ← h.action_eq hq sq hu hf d t ht, ← h.action_eq hq sq hv hg d t ht]
  rfl

theorem map_smul (hu : SmoothSliceAt U x) (hf : Fixed x Q U) (c : ℝ) :
    EqOnSlice x (Φ (c • U)) (c • Φ U) := by
  intro d t ht
  rw [h.action_eq hq sq (hu.smul c) (hf.smul c) d t ht, product_smul_right, Pi.smul_apply,
    Pi.smul_apply, ← h.action_eq hq sq hu hf d t ht]
  rfl

end Morphism

end GlobalResolutions.Kernel.Bar.Projected
