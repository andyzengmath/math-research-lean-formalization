module

public import GlobalResolutions.HeightSample
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-!
# Missing time directions on a height face

Varying one time fixes every other slot. If that slot has degree zero
or the path is locally constant in time, every assignment gives zero.
-/

open Filter
open scoped Topology

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {n m : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {q : Fin (n + 1) → ℕ} (p : ℝ × Times (m + 1) → Times (m + 2))
    (f : ∀ k, Coefficient E A (m + 1) (q k)) (r : ℕ) (x : E) (j : Fin (m + 1)) (c : ℝ)
    (w : Times (n + 1) × Times m) (i : Fin (n + 1))

private theorem heightTop_zero_of_missing_time
    (h : 0 < q i → ∀ᶠ t in 𝓝 (w.1 i),
      p (t, j.insertNth c w.2) = p (w.1 i, j.insertNth c w.2)) :
    heightTop p f r x j c w = 0 := by
  rw [heightTop_jet, jetTop]
  refine Finset.sum_eq_zero fun e _ => smul_eq_zero_of_right _ ?_
  obtain ⟨⟨k, a⟩, ha⟩ := e.surjective (.inl i)
  apply List.prod_eq_zero
  refine List.mem_ofFn.mpr ⟨k, ?_⟩
  apply ContinuousAlternatingMap.map_coord_zero _ a
  rw [ha]
  let v : Times (n + 1) × Times m := (Pi.single i 1, 0)
  let g := heightSample p j c k
  change fderiv ℝ g w v = 0
  by_cases hg : DifferentiableAt ℝ g w
  · have he : (fun s : ℝ => g (w + s • v)) =ᶠ[𝓝 0] fun _ => g w := by
      by_cases hk : k = i
      · subst k
        have ht : Continuous (fun s : ℝ => w.1 i + s) := continuous_const.add continuous_id
        filter_upwards [(ht.tendsto' 0 _ (add_zero _)).eventually (h a.pos)] with s hs
        simpa [g, v, heightSample, sampleTime, Stokes.heightFace] using hs
      · exact Eventually.of_forall fun s => by
          simp [g, v, heightSample, sampleTime, Stokes.heightFace, Pi.single_eq_of_ne hk]
    have hl : HasDerivAt (fun s : ℝ => w + s • v) v 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add w
    have hd := hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
    exact hd.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq he)
  · rw [fderiv_zero_of_not_differentiableAt hg]
    rfl

/-- A locally constant time slice kills the face coefficient at the given height. -/
theorem heightTop_zero_of_stationary
    (h : ∀ᶠ t in 𝓝 (w.1 i), p (t, j.insertNth c w.2) = p (w.1 i, j.insertNth c w.2)) :
    heightTop p f r x j c w = 0 :=
  heightTop_zero_of_missing_time p f r x j c w i (fun _ => h)

/-- A zero-form has no argument for its own time. -/
theorem heightTop_zero_of_zero_form (h : q i = 0) : heightTop p f r x j c w = 0 :=
  heightTop_zero_of_missing_time p f r x j c w i (fun hi => (hi.ne' h).elim)

end GlobalResolutions.Kernel.TimeShuffle.Raw
