module

public import GlobalResolutions.ProjectedAction

@[expose] public section

/-!
# Operations on the image of a graded projection
-/

open scoped Matrix.Norms.Operator

namespace GlobalResolutions.Kernel.Bar.Projected

variable {p : ℕ} {E R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    {x : E} {P K U V : Forms E R p}

theorem action_congr (P K : Forms E R p) (he : EqOnSlice x U V) :
    EqOnSlice x (action P K U) (action P K V) := by
  have ha : EqOnSlice x K K := fun _ _ _ => rfl
  have hb : EqOnSlice x P P := fun _ _ _ => rfl
  intro d t ht
  rw [action, action, Pi.add_apply, Pi.add_apply, ha.product he 1 d t ht,
    hb.product he.differential 0 d t ht]
  rfl

theorem action_add (P K : Forms E R p) (hu : SmoothSliceAt U x) (hv : SmoothSliceAt V x) :
    EqOnSlice x (action P K (U + V)) (action P K U + action P K V) := by
  have hs : EqOnSlice x (differential (U + V)) (differential U + differential V) :=
    fun d t ht => (FrameChange.differential_of_sum (A := U + V) hu hv (fun _ _ _ => rfl) d ht).symm
  have hp : EqOnSlice x P P := fun _ _ _ => rfl
  intro d t ht
  simp only [action, product_add_right, Pi.add_apply, hp.product hs 0 d t ht]
  abel

theorem action_maps (hp : Projection x P) (hk : SmoothSliceAt K x)
    (hf : Fixed x P K) (hu : SmoothSliceAt U x) :
    SmoothSliceAt (action P K U) x ∧ Fixed x P (action P K U) :=
  ⟨(hk.product hu 1).add (hp.smooth.product hu.differential 0),
    (hf.product U 1).add (hp.project _)⟩

theorem action_slot {l : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    {obj : n → Fin (l + 1)} {grade : n → ℤ} {a b : Fin (l + 1)} {m : ℤ}
    {P K U : Forms E (Matrix n n ℝ) p}
    (hp : FramedSlot obj grade a a 0 P x) (hk : FramedSlot obj grade a a 1 K x)
    (hu : SmoothSliceAt U x) (hs : FramedSlot obj grade a b m U x) :
    FramedSlot obj grade a b (m + 1) (action P K U) x := by
  have h1 := hk.product hs
  have h2 := hp.product (FrameChange.differential_slot hs hu)
  rw [add_comm 1] at h1
  rw [zero_add] at h2
  exact fun d t ht v => Submodule.add_mem _ (h1 d t ht v) (h2 d t ht v)

end GlobalResolutions.Kernel.Bar.Projected
