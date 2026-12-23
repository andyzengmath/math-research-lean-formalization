import Hopf.NormalCommutator
import Hopf.NormalCutoff
import Hopf.NormalPrescription

/-!
# Longitude lifts and periods of the normal commutators

Changing the longitude by a locally constant offset preserves each commutator.
Every common parameter period descends to the corresponding commutator field.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Normal
open Surface

section Lifts

variable {x : Param} {u : Param → ℝ} {k : ℝ}

section Calculus
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {F H : Param → W}

private theorem split_lift (hu : u =ᶠ[𝓝 x] fun y ↦ y.1 + k) (F : Param → W) :
    (fun y ↦ u y • F y) =ᶠ[𝓝 x] fun y ↦ y.1 • F y + k • F y :=
  hu.mono fun y hy ↦ by simp only [hy, add_smul]

private theorem d_add_smul (hF : DifferentiableAt ℝ F x) (hH : DifferentiableAt ℝ H x)
    (k : ℝ) (a : Param) :
    d a (fun y ↦ F y + k • H y) x = d a F x + k • d a H x :=
  DFunLike.congr_fun (hF.hasFDerivAt.add (hH.hasFDerivAt.const_smul k)).fderiv a

private theorem dd_add_smul (hF : ContDiffAt ℝ ∞ F x) (hH : ContDiffAt ℝ ∞ H x)
    (k : ℝ) (a b : Param) :
    d a (d b (fun y ↦ F y + k • H y)) x = d a (d b F) x + k • d a (d b H) x := by
  have he := ((eventually_diff hF).and (eventually_diff hH)).mono
    (fun _ hy ↦ d_add_smul hy.1 hy.2 k b)
  exact (d_congr he a).trans (d_add_smul ((smooth_d hF b).differentiableAt (by simp))
    ((smooth_d hH b).differentiableAt (by simp)) k a)

private theorem d_periodic {p : Param} (hF : Function.Periodic F p) (a : Param) :
    Function.Periodic (d a F) p := by
  intro y
  unfold d
  rw [← fderiv_comp_add_right (f := F) p, funext hF]

end Calculus

variable {f : Param → Param} {D : Param → Columns}

theorem jet_weight_lift (hf : ContDiffAt ℝ ∞ f x) (hu : u =ᶠ[𝓝 x] fun y ↦ y.1 + k) :
    jet (fun y ↦ u y • f y) x = u x • jet f x + slope (f x) := by
  have he := split_lift hu f
  have hw : ContDiffAt ℝ ∞ (fun y ↦ y.1 • f y) x := contDiffAt_fst.smul hf
  calc
    _ = jet (fun y ↦ y.1 • f y) x + k • jet f x := by
      simp only [jet, he.eq_of_nhds, d_congr he, d_add_smul
        (hw.differentiableAt (by simp)) (hf.differentiableAt (by simp)),
        Prod.smul_mk, Prod.mk_add_mk]
    _ = _ := by rw [jet_weight hf, hu.eq_of_nhds, add_smul, add_right_comm]

theorem J_weight_lift (g : Param → Data) (hf : ContDiffAt ℝ ∞ f x)
    (hu : u =ᶠ[𝓝 x] fun y ↦ y.1 + k) :
    J g (fun y ↦ u y • f y) x = u x • J g f x + T g f x := by
  have he := split_lift hu f
  have hw : ContDiffAt ℝ ∞ (fun y ↦ y.1 • f y) x := contDiffAt_fst.smul hf
  calc
    _ = J g (fun y ↦ y.1 • f y) x + k • J g f x := by
      ext <;>
        simp [J, columns, jacobi, he.eq_of_nhds, dd_congr he, d_congr he,
          dd_add_smul hw hf, d_add_smul (hw.differentiableAt (by simp))
            (hf.differentiableAt (by simp)), map_add, map_smul] <;> ring
    _ = _ := by rw [J_weight g hf, hu.eq_of_nhds, add_smul, add_right_comm]

theorem L_weight_lift (g : Data) (hd : ContDiffAt ℝ ∞ D x)
    (hu : u =ᶠ[𝓝 x] fun y ↦ y.1 + k) (v : Motion) :
    L g (fun y ↦ u y • D y) x v = u x * L g D x v + comm D x v := by
  have hw : ContDiffAt ℝ ∞ (fun y ↦ y.1 • D y) x := contDiffAt_fst.smul hd
  have hk : ContDiffAt ℝ ∞ (fun y ↦ k • D y) x := hd.const_smul k
  rw [L_congr g (split_lift hu D), L_add g hw hk,
    L_weight g hd, L_smul g hd, hu.eq_of_nhds]
  ring

theorem T_periodic {g : Param → Data} {p : Param}
    (hg : Function.Periodic g p) (hf : Function.Periodic f p) : Function.Periodic (T g f) p := by
  intro y
  simp only [T, hg y, hf y, d_periodic hf eU y, d_periodic hf eV y]

theorem comm_periodic {p : Param} (hd : Function.Periodic D p) (v : Motion) :
    Function.Periodic (fun y ↦ comm D y v) p := by
  intro y
  simp only [comm, hd y, d_periodic hd eU y, d_periodic hd eV y]

theorem slope_periodic {p : Param} (hf : Function.Periodic f p) :
    Function.Periodic (slope ∘ f) p := hf.comp slope

end Lifts

/-- The supporting tube can be chosen arbitrarily small without losing any periods. -/
theorem supported_prescription {δ : ℝ} (hd : 0 < δ) {W : Param → Columns}
    (hw : ContDiff ℝ ∞ W) :
    ∃ P : Tensor, ContDiff ℝ ∞ P ∧ (∀ x, TangentZero P x) ∧ D P = W ∧
      (∀ p, Function.Periodic W p → Function.Periodic P (hor p)) ∧
      ∀ y z : Param, δ^2 ≤ z.1^2 + z.2^2 → P (y,z) = 0 := by
  have hc := smooth_latitudeCutoff δ
  refine ⟨prescribe W (latitudeCutoff δ), smooth_prescribe hw hc, ?_, ?_,
    fun _ h ↦ periodic_prescribe h, ?_⟩
  · exact fun _ ↦ tangentZero_prescribe (.of_forall fun _ ↦ hw.contDiffAt)
      (.of_forall fun _ ↦ hc.contDiffAt)
  · funext x
    exact D_prescribe hw.contDiffAt hc.contDiffAt (latitudeCutoff_near δ).self_of_nhds
  · exact fun _ z h ↦ prescribe_zero_of_cutoff W _ (latitudeCutoff_outside hd z h)

end Hopf.Ambient.Normal
