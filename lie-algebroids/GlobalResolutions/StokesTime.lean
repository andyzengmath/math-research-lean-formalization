module

public import GlobalResolutions.StokesCollision
public import GlobalResolutions.StokesCoordinates
public import GlobalResolutions.StokesTraces

@[expose] public section

/-!
# Oriented sum of the time traces

Integrate before regrouping. At each interior time face multilinearity
gives a single pullback on the smaller time simplex.
-/

open Set MeasureTheory

namespace GlobalResolutions.Kernel.Stokes

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {n m : ℕ}

/-- The lower trace at one time has the same sign as the upper trace
at the following time. The last lower trace has sign `(-1)^(n+1)`. -/
theorem signed_traces (U L : Fin (n + 1) → A) (B : Fin (n + 2) → A)
    (h0 : B 0 = U 0)
    (hp : ∀ i : Fin n, B i.castSucc.succ = U i.succ + L i.castSucc)
    (hn : B (Fin.last (n + 1)) = L (Fin.last n)) :
    (∑ i : Fin (n + 1), (-1 : ℝ) ^ i.val • (U i - L i)) =
      ∑ k : Fin (n + 2), (-1 : ℝ) ^ k.val • B k := by
  simp only [smul_sub, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_succ (fun i => (-1 : ℝ) ^ i.val • U i),
    Fin.sum_univ_castSucc (fun i => (-1 : ℝ) ^ i.val • L i),
    Fin.sum_univ_succ (fun k => (-1 : ℝ) ^ k.val • B k),
    Fin.sum_univ_castSucc (fun i : Fin (n + 1) => (-1 : ℝ) ^ i.succ.val • B i.succ)]
  simp only [Fin.val_zero, pow_zero, one_smul, h0, hp, Fin.succ_last, hn, Fin.val_last,
    Fin.val_succ, Fin.val_castSucc, pow_succ, mul_neg_one, neg_smul, smul_add,
    Finset.sum_neg_distrib, Finset.sum_add_distrib]
  abel

variable {W : Times (n + 1) × Times (m + 1) →
    (Fin (n + 1 + m) → Times (n + 1) × Times (m + 1)) → A}
    (hW : ∀ v, ContDiffOn ℝ 1 (fun x => W x v) (cube (n + 1) ×ˢ cube (m + 1)))

include hW

private theorem integrable_time_face (k : Fin (n + 2))
    (v : Fin (n + 1 + m) → Times (n + 1) × Times (m + 1)) :
    Integrable (fun w => W (timeFace (m + 1) k w) v) (measure n (m + 1)) := by
  have hc : Continuous (timeFace (m + 1) k) :=
    ((Bar.Face.omitVertex k).contDiff.continuous.comp continuous_fst).prodMk continuous_snd
  apply ContinuousOn.integrableOn_compact (isCompact_domain n (m + 1))
  refine (hW v).continuousOn.comp' hc.continuousOn ?_
  intro w hw
  have h := mapsTo_timeFace (m + 1) k hw
  exact ⟨h.1.1, h.2⟩

/-- The signed time derivatives give both endpoints and one tangential integral
for each adjacent pair of times. The case of a single time has just the endpoints. -/
theorem integral_time_sum [CompleteSpace A]
    (ha : ∀ x ∈ domain (n + 1) (m + 1), Adds (W x)) :
    (∑ i : Fin (n + 1), (-1 : ℝ) ^ i.val •
      ∫ x, fderivWithin ℝ (fun y => W y (omitTime m i)) (cube (n + 1) ×ˢ cube (m + 1))
          x (Pi.single i 1, 0) ∂measure (n + 1) (m + 1)) =
      ∑ k : Fin (n + 2), (-1 : ℝ) ^ k.val •
        ∫ w, timeTrace W k w ∂measure n (m + 1) := by
  simp only [integral_time_partial _ (hW _)]
  refine signed_traces
    (fun i => ∫ w, W (timeFace _ i.castSucc w) (omitTime m i) ∂measure n (m + 1))
    (fun i => ∫ w, W (timeFace _ i.succ w) (omitTime m i) ∂measure n (m + 1))
    _ ?_ ?_ ?_
  · simp only [timeTrace, tangent_first, Fin.castSucc_zero]
  · intro i
    simp only [Fin.castSucc_succ]
    rw [← integral_add (integrable_time_face hW _ _) (integrable_time_face hW _ _)]
    apply setIntegral_congr_fun ((measurable_ordered _).prod (measurable_cube _))
    intro w hw
    exact collision i _ (ha _ (mapsTo_timeFace (m + 1) i.castSucc.succ hw))
  · simp only [timeTrace, tangent_last, Fin.succ_last]

end GlobalResolutions.Kernel.Stokes
