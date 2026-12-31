module

public import GlobalResolutions.StokesFaces
public import GlobalResolutions.StokesMaps

@[expose] public section

/-!
# The tangent along a time collision

Each endpoint omits a single direction. At an interior face a single
retained axis maps to the sum of the two adjoining time axes.
-/

open Function

namespace GlobalResolutions.Kernel.Stokes

variable {n m : ℕ}

private theorem tangent_time (m : ℕ) (k : Fin (n + 2)) (a : Fin n) :
    (timeTangent (m + 1) k ∘ timeAxes n m) (timeOrder n m (.inl a)) =
      ((Bar.Face.omitVertex k).linear (Pi.single a 1), 0) := by
  rw [Function.comp_apply, timeAxes_apply]
  rfl

private theorem tangent_height (k : Fin (n + 2)) (b : Fin (m + 1)) :
    (timeTangent (m + 1) k ∘ timeAxes n m) (timeOrder n m (.inr b)) =
      (0, Pi.single b 1) := by
  rw [Function.comp_apply, timeAxes_apply]
  exact Prod.ext (map_zero (Bar.Face.omitVertex k).linear) rfl

theorem tangent_first (n m : ℕ) :
    timeTangent (m + 1) (0 : Fin (n + 2)) ∘ timeAxes n m =
      omitTime m (0 : Fin (n + 1)) := by
  funext k
  obtain ⟨a | b, rfl⟩ := (timeOrder n m).surjective k
  · rw [tangent_time, omitTime_left, linear_first, Fin.zero_succAbove]
  · rw [tangent_height, omitTime_right]

theorem tangent_last (n m : ℕ) :
    timeTangent (m + 1) (Fin.last (n + 1)) ∘ timeAxes n m =
      omitTime m (Fin.last n) := by
  funext k
  obtain ⟨a | b, rfl⟩ := (timeOrder n m).surjective k
  · rw [tangent_time, omitTime_left, linear_last, Fin.succAbove_last_apply]
  · rw [tangent_height, omitTime_right]

variable {A V : Type*} [Add A] [Add V]

/-- The evaluation is additive in one direction at a time. -/
def Adds {k : ℕ} (F : (Fin k → V) → A) : Prop :=
  ∀ v i a b, F (update v i (a + b)) = F (update v i a) + F (update v i b)

/-- On the face with two equal times, add the two coefficients *before*
passing to a limit. The shared axis differentiates both copies of the time. -/
theorem collision (i : Fin n)
    (F : (Fin (n + 1 + m) → Times (n + 1) × Times (m + 1)) → A)
    (hF : Adds F) :
    F (timeTangent (m + 1) i.castSucc.succ ∘ timeAxes n m) =
      F (omitTime m i.succ) + F (omitTime m i.castSucc) := by
  let k := timeOrder n m (.inl i)
  let v := timeTangent (m + 1) i.castSucc.succ ∘ timeAxes n m
  let u := omitTime m i.succ
  let w := omitTime m i.castSucc
  have hv : v k = u k + w k := by
    dsimp only [v, k, u, w]
    rw [tangent_time, linear_dup, omitTime_left, omitTime_left,
      Fin.succAbove_succ_self, Fin.succAbove_castSucc_self, Prod.mk_add_mk, zero_add]
  have h : ∀ l, l ≠ k → u l = v l ∧ w l = v l := by
    intro l hl
    obtain ⟨a | b, rfl⟩ := (timeOrder n m).surjective l
    · have ha : a ≠ i := fun e => hl (by rw [e])
      dsimp only [v, u, w]
      rw [tangent_time, omitTime_left, omitTime_left]
      exact ⟨by rw [linear_dup_ne_succ i a ha], by rw [linear_dup_ne i a ha]⟩
    · dsimp only [v, u, w]
      rw [tangent_height, omitTime_right, omitTime_right]
      exact ⟨rfl, rfl⟩
  have hu : u = update v k (u k) := eq_update_iff.mpr ⟨rfl, fun l hl => (h l hl).1⟩
  have hw : w = update v k (w k) := eq_update_iff.mpr ⟨rfl, fun l hl => (h l hl).2⟩
  have hs := hF v k (u k) (w k)
  rw [← hv, update_eq_self, ← hu, ← hw] at hs
  exact hs

end GlobalResolutions.Kernel.Stokes
