module

public import Hopf.Analysis
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A smooth cutoff in an arbitrarily small latitude tube
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Normal

@[expose] public def latitudeCutoff (δ : ℝ) (z : ℝ × ℝ) : ℝ :=
  Real.smoothTransition (2 - 2 * (z.1^2 + z.2^2) / δ^2)

public theorem smooth_latitudeCutoff (δ : ℝ) : ContDiff ℝ ∞ (latitudeCutoff δ) := by
  unfold latitudeCutoff
  fun_prop

public theorem latitudeCutoff_near (δ : ℝ) : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), latitudeCutoff δ z = 1 := by
  have h : Continuous (fun z : ℝ × ℝ ↦ 2 - 2 * (z.1^2 + z.2^2) / δ^2) := by
    fun_prop
  have h₀ : (1 : ℝ) < 2 - 2 * ((0 : ℝ × ℝ).1^2 + (0 : ℝ × ℝ).2^2) / δ^2 := by norm_num
  filter_upwards [(h.tendsto 0).eventually (lt_mem_nhds h₀)] with z hz
  exact Real.smoothTransition.one_of_one_le hz.le

public theorem latitudeCutoff_outside {δ : ℝ} (hd : 0 < δ) (z : ℝ × ℝ)
    (hz : δ^2 ≤ z.1^2 + z.2^2) :
    latitudeCutoff δ z = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  rw [sub_nonpos, le_div_iff₀ (sq_pos_of_pos hd)]
  exact mul_le_mul_of_nonneg_left hz (by norm_num)

end Hopf.Ambient.Normal
