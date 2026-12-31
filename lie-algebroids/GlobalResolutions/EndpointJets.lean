module

public import GlobalResolutions.StokesMaps
public import GlobalResolutions.IgusaTangents

@[expose] public section

/-!
# The samples after fixing an endpoint time

On either outer time face all the remaining samples are the
original shorter-word maps on the whole parameter space.
Their `fderiv` values agree even at a crease.
-/

open GlobalResolutions.Kernel.Stokes

noncomputable section

namespace GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint

variable {n m : ℕ}

/-- The clipped path and its derivative after the time substitution. -/
def jets (k : Fin (n + 2)) (w : Times n × Times (m + 1)) :
    Fin (n + 1) → TangentJet (Times n × Times (m + 1)) (m + 1) :=
  affineSamples theta
    (fun i => sampleTimeL (m + 1) i (timeFace (m + 1) k 0))
    (fun i => (sampleTimeL (m + 1) i).comp (timeTangent (m + 1) k)) w

theorem jets_first (w : Times n × Times (m + 1)) (j : Fin n) :
    jets 0 w j.succ = affineSamples theta 0 (sampleTimeL (m + 1)) w j := by
  simp only [jets, affineSamples, ContinuousLinearMap.comp_apply, ← map_add,
    ← timeFace_affine, Pi.zero_apply, zero_add]
  simp only [sampleTimeL_apply, sampleTime, timeFace, Bar.Face.map_omitVertex,
    Fin.not_lt_zero, ite_false, Fin.cons_succ]

theorem jets_last (w : Times n × Times (m + 1)) (j : Fin n) :
    jets (Fin.last (n + 1)) w j.castSucc = affineSamples theta 0 (sampleTimeL (m + 1)) w j := by
  simp only [jets, affineSamples, ContinuousLinearMap.comp_apply, ← map_add,
    ← timeFace_affine, Pi.zero_apply, zero_add]
  simp only [sampleTimeL_apply, sampleTime, timeFace, Bar.Face.map_omitVertex,
    Fin.castSucc_lt_last, ite_true, Fin.snoc_castSucc]

theorem jets_first_vertex {w : Times n × Times (m + 1)} (hz : w.2 ∈ cube (m + 1)) :
    (jets 0 w 0).1 = Bar.vertex 0 := by
  simp only [jets, affineSamples, ContinuousLinearMap.comp_apply, ← map_add,
    ← timeFace_affine]
  simp only [sampleTimeL_apply, sampleTime, timeFace, Bar.Face.map_omitVertex,
    Fin.not_lt_zero, ite_false, Fin.cons_zero, theta_end hz]
  ext
  simp [Bar.vertex]

theorem jets_last_vertex {w : Times n × Times (m + 1)} (hz : w.2 ∈ cube (m + 1)) :
    (jets (Fin.last (n + 1)) w (Fin.last n)).1 = Bar.vertex (Fin.last (m + 2)) := by
  simp only [jets, affineSamples, ContinuousLinearMap.comp_apply, ← map_add,
    ← timeFace_affine]
  simp only [sampleTimeL_apply, sampleTime, timeFace, Bar.Face.map_omitVertex,
    Fin.castSucc_lt_last, ite_true, Fin.snoc_last, theta_start hz]
  ext
  simp [Bar.vertex, Fin.castSucc_lt_last]

end GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint
