module

public import GlobalResolutions.ProjectedHomRestriction
public import GlobalResolutions.ProjectedMapDifferential
public import GlobalResolutions.ProjectedExtension

@[expose] public section

/-!
# The Hom matrix on the projected source
-/

open scoped Matrix.Norms.Operator

namespace GlobalResolutions.Kernel.Bar.Projected

variable {p l : ℕ} {E n : Type*} [Fintype n] [DecidableEq n]
    {obj : n → Fin (l + 1)} {grade : n → ℤ} {a b c : Fin (l + 1)} {m r : ℤ} {x : E}
    {P Q S U V W : Forms E (Matrix n n ℝ) p}
    {Φ Ψ D F : Forms E (Matrix n n ℝ) p → Forms E (Matrix n n ℝ) p}

namespace Morphism

variable (h : Morphism obj grade a b m x P Q Φ)
    (hd : Operator obj grade a x P D) (hf : Operator obj grade b x Q F)
    (hq : Projection x Q) (sq : FramedSlot obj grade b b 0 Q x)
variable (hp : Projection x P) (sp : FramedSlot obj grade a a 0 P x)

include h hd hf hq sq hp sp

/-- Arbitrary ambient representatives give the same commutator on the
source columns. Testing each connection just on its projection suffices. -/
theorem commutator_extension {A B : Forms E (Matrix n n ℝ) p}
    (ha : EqOnSlice x (covariant A P) (D P)) (hb : EqOnSlice x (covariant B Q) (F Q)) :
    EqOnSlice x (commutator m D Φ F Q)
      (product (m + 1) (homDifferential m A (Φ Q) B) Q) := by
  obtain ⟨hy, hP⟩ := h.maps hq.smooth hq.fixed
  obtain ⟨hfq, hQ⟩ := hf.maps hq.smooth hq.fixed
  have ht := ((hd.extends_iff hp sp A).mpr ha _ hy hP).symm
  have hs := (h.action_eq hq sq hfq hQ).trans
    (EqOnSlice.product (fun _ _ _ => rfl) hb.symm m)
  exact (ht.sub (hs.smul _)).trans
    (hom_restriction hq.smooth hy (h.supported hq sq).2 A B).symm

/-- The representative of the Hom differential includes the final source projection. -/
theorem commutator_restrict :
    EqOnSlice x (commutator m D Φ F Q)
      (product (m + 1)
        (homDifferential m (ambient P (D P)) (Φ Q) (ambient Q (F Q))) Q) :=
  h.commutator_extension hd hf hq sq hp sp
    (hd.restrict hp sp hp.smooth hp.fixed) (hf.restrict hq sq hq.smooth hq.fixed)

/-- On every projected input the unrestricted ambient Hom matrix has the correct action. -/
theorem commutator_on_fixed (hu : SmoothSliceAt U x) (hU : Fixed x Q U) :
    EqOnSlice x (commutator m D Φ F U)
      (product (m + 1) (homDifferential m (ambient P (D P)) (Φ Q) (ambient Q (F Q))) U) := by
  have he := h.commutator_restrict hd hf hq sq hp sp
  refine ((h.commutator_map hd hf hq sq).action_eq hq sq hu hU).trans ?_
  refine (he.product (fun _ _ _ => rfl) (m + 1)).trans ?_
  let H := homDifferential m (ambient P (D P)) (Φ Q) (ambient Q (F Q))
  have hr : EqOnSlice x H H := fun _ _ _ => rfl
  simpa only [product_assoc, add_zero] using hr.product (hU.eq hq.zero) (m + 1)

end Morphism

end GlobalResolutions.Kernel.Bar.Projected
