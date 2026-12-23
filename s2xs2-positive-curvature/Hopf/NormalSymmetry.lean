import Hopf.NormalCurl
import Hopf.NormalPairing
import Hopf.NormalRaising

/-!
# The angular terms in the first and second variations
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Normal
open Surface

variable {M P : Tensor} {x : Param}

private theorem trace_congr {F H : Param → Param → Param → ℝ}
    (he : ∀ i j, F i j =ᶠ[𝓝 x] H i j) : traceCurl F x = traceCurl H x := by
  simp only [traceCurl, angularCurl, dd_congr (he _ _)]

theorem trace_constant {F : Param → Param → Param → ℝ} {c : Param → Param → ℝ}
    (he : ∀ i j, F i j =ᶠ[𝓝 x] fun _ ↦ c i j) : traceCurl F x = 0 := by
  rw [trace_congr (H := fun i j _ ↦ c i j) he]
  have h (a : Param) (b : ℝ) : d a (fun _ ↦ b) = fun _ ↦ 0 := by
    funext y
    simp [d]
  simp [traceCurl, angularCurl, h]

theorem Adapted.angular_zero (h : Adapted M x) : angularTerm M x 0 = 0 := by
  rw [angularTerm_zero]
  exact trace_constant (F := restriction M) (c := fun i j ↦ restriction M i j x)
    fun i j ↦ h.flat.mono fun _ hy ↦ hy i j

theorem TangentZero.angular_zero (h : TangentZero P x) : angularTerm P x 0 = 0 := by
  rw [angularTerm_zero]
  exact trace_constant (F := restriction P) (c := fun _ _ ↦ 0)
    fun i j ↦ h.vanish.mono fun _ hy ↦ hy i j

theorem Adapted.angular_first (h : Adapted M x) (a : Motion) :
    d a (angularTerm M x) 0 = 0 := by
  rw [h.diff_angularTerm]
  exact trace_constant (c := fun _ _ ↦ 0) (h.firstEntry_zero _)

theorem Regular.angular_first (h : Regular P x) (a : Motion) :
    d a (angularTerm P x) 0 = -2 * contraction (affine x a) (D P) x := by
  rw [h.diff_angularTerm]
  exact curl_firstEntry h (.of_forall fun _ ↦ (smooth_affine x a).contDiffAt)

theorem Regular.angular_mixed (h : Regular M x) (a b : Motion) :
    d a (d b (angularTerm M x)) 0 =
      -2 * contraction (affine x a) (J (coeff M) (affine x b)) x := by
  rw [h.mixed_angularTerm]
  exact curl_bothEntry h (.of_forall fun _ ↦ (smooth_affine x a).contDiffAt)
    (.of_forall fun _ ↦ (smooth_affine x b).contDiffAt)

private theorem both_swap (h : Regular M x) (w f : Param → Param) (i j : Param) :
    bothEntry M w f i j x = bothEntry M f w i j x := by
  have ht := h.smooth.self_of_nhds.isSymmSndFDerivAt (by simp)
  simp only [bothEntry, ht (ver (w x)) (ver (f x))]
  ring

theorem Regular.curl_J_symm (h : Regular M x) {w f : Param → Param}
    (hw : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ w y) (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) :
    contraction w (J (coeff M) f) x = contraction f (J (coeff M) w) x := by
  have eq : traceCurl (bothEntry M w f) x = traceCurl (bothEntry M f w) x :=
    trace_congr fun i j ↦ h.near.mono fun _ h' ↦ both_swap h' w f i j
  rw [curl_bothEntry h hw hf, curl_bothEntry h hf hw] at eq
  linarith

/-- Symmetry holds before either field is replaced by an affine representative. -/
theorem Adapted.L_J_symm (h : Adapted M x) {w f : Param → Param}
    (hw : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ w y) (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) :
    L (coeff M x) (J (coeff M) f) x (jet w x) =
      L (coeff M x) (J (coeff M) w) x (jet f x) := by
  rw [L_jet _ h.B_invertible h.B_symmetric hw.self_of_nhds (h.smooth_J hf.self_of_nhds),
    L_jet _ h.B_invertible h.B_symmetric hf.self_of_nhds (h.smooth_J hw.self_of_nhds),
    h.curl_J_symm hw hf, crossG_comm]

end Hopf.Ambient.Normal
