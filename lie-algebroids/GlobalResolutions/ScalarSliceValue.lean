module

public import GlobalResolutions.MCScalarValues

@[expose] public section

/-!
# Evaluation of relative scalar forms in all degrees

The degree stays fixed when the simplex dimension changes. Components
above that dimension vanish, so every simplex operator acts on values
by its linear part in each direction.
-/

noncomputable section

namespace GlobalResolutions.Kernel.Bar.ScalarSlice

variable {X : Type*} {x : X} {p q k : ℕ} {U : Forms X ℝ p}

/-- The continuous alternating form at a point of the closed simplex. -/
def alternating (x : X) (k : ℕ) (t : ordered p) :
    Space x p →ₗ[ℝ] (Times p [⋀^Fin k]→L[ℝ] ℝ) :=
  if h : k < p + 1 then eval ⟨k, h⟩ t else 0

/-- Evaluate the form on a tuple of simplex directions. -/
def value (x : X) (k : ℕ) (t : ordered p) (v : Fin k → Times p) : Space x p →ₗ[ℝ] ℝ :=
  (ContinuousAlternatingMap.apply ℝ (Times p) ℝ v).toLinearMap.comp (alternating x k t)

theorem value_apply (x : X) (k : ℕ) (t : ordered p) (v : Fin k → Times p) (a : Space x p) :
    value x k t v a = alternating x k t a v := rfl

theorem alternating_ofForm (hu : SmoothSliceAt U x) (k : ℕ) (t : ordered p) :
    alternating x k t (ofForm hu) = formComponent U k (x, t.val) := by
  rw [alternating, formComponent]
  split <;> rfl

theorem value_ofForm (hu : SmoothSliceAt U x) (k : ℕ) (t : ordered p) (v : Fin k → Times p) :
    value x k t v (ofForm hu) = formComponent U k (x, t.val) v := by
  rw [value_apply, alternating_ofForm]

theorem ext_value {a b : Space x p} (ha : a ∈ part x p k) (hb : b ∈ part x p k)
    (h : ∀ (t : ordered p) (v : Fin k → Times p), value x k t v a = value x k t v b) :
    a = b := by
  apply ext
  intro d t
  by_cases hd : (d.val : ℤ) = k
  · have hk : k < p + 1 := by omega
    rw [show d = ⟨k, hk⟩ from Fin.ext (show d.val = k by omega)]
    apply ContinuousAlternatingMap.ext
    intro v
    simpa only [value_apply, alternating, dite_eq_left hk] using h t v
  · exact (ha d hd t).trans (hb d hd t).symm

theorem value_zero (t : ordered p) (v : Fin 0 → Times p) (a : Space x p) :
    value x 0 t v a = (point x t).hom a := by
  rw [Subsingleton.elim (α := Fin 0 → Times p) v ![], value_apply, alternating,
    dite_eq_left (Nat.succ_pos p)]
  rfl

theorem value_one (t : ordered p) (v : Fin 1 → Times p) (a : Space x p) :
    value x 1 t v a = oneValue x t (v 0) a := by
  have hv : v = fun _ => v 0 := funext fun i => congrArg v (Subsingleton.elim i 0)
  rw [hv]
  cases p <;> rfl

theorem value_above (hk : p < k) (t : ordered p) (v : Fin k → Times p) (a : Space x p) :
    value x k t v a = 0 := by
  rw [value_apply, alternating, dite_eq_right (by omega)]
  rfl

theorem value_mul {a : Space x p} (ha : a ∈ part x p 0) (b : Space x p) (k : ℕ)
    (t : ordered p) (v : Fin k → Times p) :
    value x k t v (a * b) = (point x t).hom a * value x k t v b := by
  obtain ⟨U, hu, rfl⟩ := exists_rep a
  obtain ⟨V, hv, rfl⟩ := exists_rep b
  have hi := (ofForm_mem hu).mp ha
  have hz : ZeroFormAt U x := fun d hd => hi d (fun h => hd (Fin.ext (Nat.cast_eq_zero.mp h)))
  rw [mul_ofForm hu hv hi, value_ofForm, point_apply, eval_ofForm, value_ofForm]
  unfold formComponent
  split
  · exact hz.product_left V _ t.property _
  · exact (mul_zero _).symm

theorem value_relabel {Y : Type*} (y : Y) (k : ℕ) (t : ordered p)
    (v : Fin k → Times p) (a : Space x p) :
    value y k t v ((relabel x y p).hom a) = value x k t v a := by
  rw [value_apply, value_apply, alternating, alternating]
  split <;> rfl

theorem alternating_pullback (σ : SimplexMap p q) (k : ℕ) (t : ordered q) (a : Space x p) :
    alternating x k t ((pullback σ x).hom a) =
      (alternating x k ⟨σ.map t, σ.mapsTo_ordered t.property⟩ a).compContinuousLinearMap
        σ.linear := by
  obtain ⟨U, hu, rfl⟩ := exists_rep a
  rw [pullback_ofForm, alternating_ofForm, alternating_ofForm, σ.formComponent_pull]
  rfl

theorem value_pullback (σ : SimplexMap p q) (k : ℕ) (t : ordered q)
    (v : Fin k → Times q) (a : Space x p) :
    value x k t v ((pullback σ x).hom a) =
      value x k ⟨σ.map t, σ.mapsTo_ordered t.property⟩ (fun i => σ.linear (v i)) a := by
  rw [value_apply, alternating_pullback]
  rfl

end GlobalResolutions.Kernel.Bar.ScalarSlice
