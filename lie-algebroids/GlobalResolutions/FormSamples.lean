module

public import GlobalResolutions.FormSlot
public import GlobalResolutions.IgusaDifferential
public import GlobalResolutions.SampledProducts
public import GlobalResolutions.SlotSampling

@[expose] public section

/-!
# Sampling differential forms in a fixed simplex dimension

Each letter sees the point and differential of the same path with d
cube directions. The auxiliary compact set depends only on d. The
number of ordered times is unrestricted.
-/

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace GlobalResolutions.Kernel

theorem isCompact_ordered (p : ℕ) : IsCompact (ordered p) :=
  (isCompact_univ_pi (fun _ : Fin p => isCompact_Icc)).inter_right isClosed_antitone

/-- All sampled jets lie in this set almost everywhere. -/
def jetDomain (d : ℕ) : Set (PathJet d) :=
  ordered (d + 1) ×ˢ Metric.closedBall 0 ((d : ℝ) + 1)

theorem isCompact_jetDomain (d : ℕ) : IsCompact (jetDomain d) :=
  (isCompact_ordered _).prod (isCompact_closedBall _ _)

/-- The joint time and cube arguments for the pullback in a single slot. -/
def pathSamples (d : ℕ) : Samples (jetDomain d) d where
  atSlot i w := (theta (sampleTime d i w), fderiv ℝ theta (sampleTime d i w))
  measurable := by
    intro N i
    have q := quasiMeasurePreserving_sampleTime d i
    exact ((measurable_theta d).aestronglyMeasurable.comp_quasiMeasurePreserving q).prodMk
      ((measurable_theta_fderiv d).aestronglyMeasurable.comp_quasiMeasurePreserving q)
  mem := by
    intro N i
    filter_upwards [ae_sampleTime_mem d i] with w hw
    refine ⟨theta_mem_ordered hw.1 hw.2, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    simpa using norm_fderiv_le_of_lipschitz ℝ (x₀ := sampleTime d i w) (lipschitz_theta d)

variable {I J B L E A F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing A] [NormedAlgebra ℝ A] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {d k a : ℕ} {r : I → ℕ} {formDegree : L → ℕ}

/-- A homogeneous coefficient form of degree r+1 on the ordered simplex. -/
abbrev Coefficient (E A : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A] (d r : ℕ) :=
  E × Times (d + 1) → Times (d + 1) [⋀^Fin (r + 1)]→L[ℝ] A

/-- A slot label selects the form and assigns the remaining vector arguments. -/
abbrev DirectionLabel (d : ℕ) (r : I → ℕ) := Σ i, Fin (r i) → Fin d

def sampleCoefficient (f : ∀ i, Coefficient E A d (r i)) (l : DirectionLabel d r) :
    E × PathJet d → A :=
  slotEval (f l.1) (fun j => Pi.single (l.2 j) 1)

namespace Expansion

variable {U : Set E} {W : Set (E × Times (d + 1))}
    (S : Expansion (DirectionLabel d r) J B L formDegree (d + 1) k a)
    (f : ∀ i, Coefficient E A d (r i)) (π : B → A →L[ℝ] F)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) W) (hin : U ×ˢ ordered (d + 1) ⊆ W)

/-- The ordered products obtained by evaluating actual relative forms. -/
def formProducts : ProductFamily U (fun _ => A) F J L formDegree (d + 1) k a :=
  S.products (pathSamples d) (sampleCoefficient f) π
    (fun i => contDiffOn_slotEval _ (hf i.1)) (fun _ h => hin ⟨h.1, h.2.1⟩)

/-- Joint smoothness near the parameter-simplex product suffices for the
uniform bounds, including the zeroth derivative. -/
theorem form_controlled [Finite I] [Fintype J] [Finite B] [FiniteDimensional ℝ E]
    [CompleteSpace F] (hW : IsOpen W) (hU : IsOpen U) :
    ((S.formProducts f π hf hin).family hU).Controlled :=
  S.controlled (pathSamples d) (sampleCoefficient f) π
    (fun i => contDiffOn_slotEval _ (hf i.1)) (fun _ h => hin ⟨h.1, h.2.1⟩)
    (hW.preimage (continuous_fst.prodMk continuous_snd.fst)) (isCompact_jetDomain d) hU

end Expansion

end GlobalResolutions.Kernel
