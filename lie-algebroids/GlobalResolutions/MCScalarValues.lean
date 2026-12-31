module

public import GlobalResolutions.ScalarSliceRelabel

@[expose] public section

/-!
# Values of functions and one-forms on a scalar slice

Evaluating at a fixed parameter uses only its label. The relative
differential and every simplex pullback can be tested in all simplex
directions, including at boundary points.
-/

noncomputable section

namespace GlobalResolutions.Kernel.Bar.ScalarSlice

variable {X : Type*} {x : X} {p q : ℕ} {U : Forms X ℝ p}

theorem ext_zero {a b : Space x p} (ha : a ∈ part x p 0) (hb : b ∈ part x p 0)
    (h : ∀ t : ordered p, (point x t).hom a = (point x t).hom b) : a = b := by
  apply ext
  intro k t
  by_cases hk : (k.val : ℤ) = 0
  · rw [show k = 0 from Fin.ext (Nat.cast_eq_zero.mp hk)]
    apply ContinuousAlternatingMap.ext
    intro w
    rw [Subsingleton.elim (α := Fin 0 → Times p) w ![]]
    exact h t
  · exact (ha k hk t).trans (hb k hk t).symm

/-- Evaluate the degree-one component. The zero-simplex has only the zero direction. -/
def oneValue (x : X) (t : ordered p) (v : Times p) : Space x p →ₗ[ℝ] ℝ :=
  if h : 1 < p + 1 then
    { toFun := fun a => eval ⟨1, h⟩ t a (fun _ => v)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  else 0

theorem oneValue_ofForm (hu : SmoothSliceAt U x) (t : ordered p) (v : Times p) :
    oneValue x t v (ofForm hu) = formComponent U 1 (x, t.val) (fun _ => v) := by
  cases p <;> rfl

theorem ext_one {a b : Space x p} (ha : a ∈ part x p 1) (hb : b ∈ part x p 1)
    (h : ∀ (t : ordered p) (v : Times p), oneValue x t v a = oneValue x t v b) :
    a = b := by
  apply ext
  intro k t
  by_cases hk : (k.val : ℤ) = 1
  · have hp : 1 < p + 1 := by omega
    rw [show k = ⟨1, hp⟩ from Fin.ext (show k.val = 1 by omega)]
    apply ContinuousAlternatingMap.ext
    intro w
    have hw : w = fun _ => w 0 := funext fun i => congrArg w (Subsingleton.elim i 0)
    rw [hw]
    have he := h t (w 0)
    rwa [oneValue, dite_eq_left hp] at he
  · exact (ha k hk t).trans (hb k hk t).symm

theorem oneValue_d_ofForm (hu : SmoothSliceAt U x) (t : ordered p) (v : Times p) :
    oneValue x t v (d x p (ofForm hu)) =
      fderivWithin ℝ (fun s => U 0 (x, s) ![]) (ordered p) t.val v := by
  rw [d_ofForm, oneValue_ofForm]
  cases p with
  | zero =>
    rw [Subsingleton.elim v 0, map_zero]
    rfl
  | succ p =>
    change exteriorDerivative (U 0) (x, t.val) (fun _ => v) = _
    erw [exteriorDerivative_zero_form _ _ t.property]
    rfl

theorem oneValue_relabel {Y : Type*} (y : Y) (t : ordered p) (v : Times p) (a : Space x p) :
    oneValue y t v ((relabel x y p).hom a) = oneValue x t v a := by
  cases p <;> rfl

theorem oneValue_pullback (σ : SimplexMap p q) (t : ordered q) (v : Times q) (a : Space x p) :
    oneValue x t v ((pullback σ x).hom a) =
      oneValue x ⟨σ.map t, σ.mapsTo_ordered t.property⟩ (σ.linear v) a := by
  obtain ⟨U, hu, rfl⟩ := exists_rep a
  rw [pullback_ofForm, oneValue_ofForm, oneValue_ofForm, σ.formComponent_pull]
  rfl

theorem oneValue_mul {a : Space x p} (ha : a ∈ part x p 0) (b : Space x p)
    (t : ordered p) (v : Times p) :
    oneValue x t v (a * b) = (point x t).hom a * oneValue x t v b := by
  obtain ⟨U, hu, rfl⟩ := exists_rep a
  obtain ⟨V, hv, rfl⟩ := exists_rep b
  have hi := (ofForm_mem hu).mp ha
  have hz : ZeroFormAt U x := fun k hk => hi k (fun h => hk (Fin.ext (Nat.cast_eq_zero.mp h)))
  rw [mul_ofForm hu hv hi, oneValue_ofForm, point_apply, eval_ofForm, oneValue_ofForm]
  unfold formComponent
  split
  · exact hz.product_left V _ t.property _
  · exact (mul_zero _).symm

end GlobalResolutions.Kernel.Bar.ScalarSlice
