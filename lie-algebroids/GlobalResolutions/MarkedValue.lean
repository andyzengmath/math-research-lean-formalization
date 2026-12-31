module

public import GlobalResolutions.BarDifferential
public import GlobalResolutions.FormSamples
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

/-!
# A zero-form evaluated at one marked time

The time curve is Lipschitz for every choice of heights. Its velocity
suffices to evaluate the relative differential, even when the joint
derivative in time and heights is unavailable.
-/

open Set Filter
open scoped ContDiff NNReal Topology

noncomputable section

namespace GlobalResolutions.Kernel.Bar.IgusaTime

variable {E A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {d : ℕ} {z : Times d} {s : ℝ}

def value (g : Form E A (d + 1) 0) (x : E) (z : Times d) (s : ℝ) : A :=
  g (x, theta (s, z)) ![]

theorem value_start (g : Form E A (d + 1) 0) (x : E) (hz : z ∈ cube d) :
    value g x z 0 = g (x, 1) ![] := by
  rw [value, theta_start hz]

theorem value_end (g : Form E A (d + 1) 0) (x : E) (hz : z ∈ cube d) :
    value g x z 1 = g (x, 0) ![] := by
  rw [value, theta_end hz]

theorem lipschitzWith_path (z : Times d) :
    LipschitzWith ((d : ℝ≥0) + 1) (fun s : ℝ => theta (s, z)) := by
  simpa only [mul_one, Function.comp_def] using
    (lipschitz_theta d).comp (LipschitzWith.prodMk_right z)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} {x : E} {g : Form E A (d + 1) 0}

private theorem contDiffOn_coefficient (hg : SmoothForm P g) (hx : x ∈ P) :
    ContDiffOn ℝ ∞ (fun y => g (x, y) ![]) (ordered (d + 1)) := by
  have h : ContDiffOn ℝ ∞ (fun y => g (x, y)) (ordered (d + 1)) :=
    fun _ hy => hg.contDiffWithinAt hx hy
  exact (ContinuousAlternatingMap.apply ℝ (Times (d + 1)) A
    (![] : Fin 0 → Times (d + 1))).contDiff.comp_contDiffOn h

/-- The time Lipschitz bound can be chosen independently of the heights. -/
theorem lipschitzOnWith_value_uniform (hg : SmoothForm P g) (hx : x ∈ P) :
    ∃ K : ℝ≥0, ∀ z ∈ cube d, LipschitzOnWith K (value g x z) (Icc 0 1) := by
  obtain ⟨K, hK⟩ := (contDiffOn_coefficient hg hx).exists_lipschitzOnWith
    (by simp) (convex_ordered _) (isCompact_ordered _)
  refine ⟨K * ((d : ℝ≥0) + 1), fun z hz => ?_⟩
  exact hK.comp (lipschitzWith_path z).lipschitzOnWith fun _ hs => theta_mem_ordered hs hz

theorem lipschitzOnWith_value (hg : SmoothForm P g) (hx : x ∈ P) (hz : z ∈ cube d) :
    ∃ K : ℝ≥0, LipschitzOnWith K (value g x z) (Icc 0 1) := by
  obtain ⟨K, hK⟩ := lipschitzOnWith_value_uniform hg hx
  exact ⟨K, hK z hz⟩

/-- The curve stays in the ordered simplex locally, including when it runs along a face. -/
theorem hasDerivAt_value_of_path (hg : SmoothForm P g) (hx : x ∈ P) (hz : z ∈ cube d)
    (hs : s ∈ Ioo (0 : ℝ) 1) {v : Times (d + 1)}
    (h : HasDerivAt (fun t : ℝ => theta (t, z)) v s) :
    HasDerivAt (value g x z) (exteriorDerivative g (x, theta (s, z)) (fun _ => v)) s := by
  have ht := theta_mem_ordered (Ioo_subset_Icc_self hs) hz
  have hd := ((contDiffOn_coefficient hg hx _ ht).differentiableWithinAt
    (by simp)).hasFDerivWithinAt
  rw [exteriorDerivative_zero_form _ _ ht]
  refine hd.comp_hasDerivAt s h ?_
  filter_upwards [Icc_mem_nhds hs.1 hs.2] with t ht'
  exact theta_mem_ordered ht' hz

/-- At a joint differentiability point, insert the positive unit time vector. -/
theorem hasDerivAt_value (hg : SmoothForm P g) (hx : x ∈ P) (hz : z ∈ cube d)
    (hs : s ∈ Ioo (0 : ℝ) 1) (h : DifferentiableAt ℝ theta (s, z)) :
    HasDerivAt (value g x z)
      (exteriorDerivative g (x, theta (s, z)) (fun _ => fderiv ℝ theta (s, z) (1, 0))) s := by
  have hp : HasDerivAt (fun t : ℝ => (t, z)) (1, 0) s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const s z)
  exact hasDerivAt_value_of_path hg hx hz hs (h.hasFDerivAt.comp_hasDerivAt
    (f := fun t : ℝ => (t, z)) s hp)

end GlobalResolutions.Kernel.Bar.IgusaTime
