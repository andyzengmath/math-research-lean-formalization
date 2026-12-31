module

public import GlobalResolutions.ProjectedCommutator
public import GlobalResolutions.ProjectedMapAction
public import GlobalResolutions.ProjectedGenerators

@[expose] public section

/-!
# Linearity on the domain of the commutator
-/

open scoped Matrix.Norms.Operator

namespace GlobalResolutions.Kernel.Bar.Projected

variable {p l : ℕ} {E n : Type*} [Fintype n] [DecidableEq n]
    {obj : n → Fin (l + 1)} {grade : n → ℤ} {a b c : Fin (l + 1)} {m r : ℤ} {x : E}
    {P Q S U V W : Forms E (Matrix n n ℝ) p}
    {Φ Ψ D F : Forms E (Matrix n n ℝ) p → Forms E (Matrix n n ℝ) p}

theorem Morphism.map_sub_smul (h : Morphism obj grade a b m x P Q Φ)
    (hq : Projection x Q) (sq : FramedSlot obj grade b b 0 Q x)
    (hu : SmoothSliceAt U x) (hf : Fixed x Q U) (hv : SmoothSliceAt V x) (hg : Fixed x Q V)
    (c : ℝ) : EqOnSlice x (Φ (U - c • V)) (Φ U - c • Φ V) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_smul c V, ← neg_smul c (Φ V)]
  exact (h.map_add hq sq hu hf (hv.smul (-c)) (hg.smul (-c))).trans
    (EqOnSlice.add (fun _ _ _ => rfl) (h.map_smul hq sq hv hg (-c)))

theorem Operator.map_sub_smul (h : Operator obj grade a x P D)
    (hp : Projection x P) (sp : FramedSlot obj grade a a 0 P x)
    (hu : SmoothSliceAt U x) (hf : Fixed x P U) (hv : SmoothSliceAt V x) (hg : Fixed x P V)
    (c : ℝ) : EqOnSlice x (D (U - c • V)) (D U - c • D V) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_smul c V, ← neg_smul c (D V)]
  exact (h.map_add hp sp hu hf (hv.smul (-c)) (hg.smul (-c))).trans
    (EqOnSlice.add (fun _ _ _ => rfl) (h.map_smul hp sp hv hg (-c)))

end GlobalResolutions.Kernel.Bar.Projected
