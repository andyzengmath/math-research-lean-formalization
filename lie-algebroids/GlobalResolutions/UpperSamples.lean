module

public import GlobalResolutions.UpperPath
public import GlobalResolutions.UpperChart
public import GlobalResolutions.UpperProduct
public import GlobalResolutions.HeightSample
import GlobalResolutions.IgusaTangents

@[expose] public section

/-!
# Samples of the restricted path on an upper face

The substituted path on the full face is differentiable almost
everywhere. On the two smaller domains the identities with front
and back samples hold as equalities of germs away from the ends of
the time and height intervals.
-/

open Set MeasureTheory Filter GlobalResolutions.Kernel.Stokes GlobalResolutions.Kernel.Upper
open scoped Topology

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

/-- Differentiate the height sample as a function of its retained variables. -/
theorem ae_heightSample {m : ℕ} (N : ℕ) (j : Fin (m + 1)) (c : ℝ) :
    ∀ᵐ w ∂measure N m, ∀ i : Fin N, DifferentiableAt ℝ (heightSample theta j c i) w := by
  have : (volume : Measure (Times N × Times m)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  refine ae_restrict_of_ae (ae_all_iff.mpr fun i => ?_)
  let p := sampleTimeL (m + 1) i (heightFace N j c 0)
  let L := (sampleTimeL (m + 1) i).comp (heightTangent N j)
  have he : heightSample theta j c i = fun w => theta (p + L w) := by
    funext w
    simp only [heightSample, p, L, ContinuousLinearMap.comp_apply, ← map_add, ← heightFace_affine]
    rfl
  rw [he]
  filter_upwards [smoothTheta_tangent volume p L] with w hw
  obtain ⟨_, _, hd⟩ := hw.exists
  exact hd.differentiableAt

variable {l r a b : ℕ} {w : (Times l × Times a) × (Times r × Times b)}

theorem heightSample_front (i : Fin l) (hz : w.1.2 ∈ cube a) (hy : w.2.2 ∈ cube b)
    (ht : 0 ≤ w.1.1 i) :
    heightSample theta (heightIndex a b) 1 (i.castAdd r) (chart l r a b (seam a b) w) =
      (frontFace a b).map (slotPath a i w.1) := by
  simp only [heightSample, sampleTime, heightFace, chart_apply, Fin.append_left, Function.comp_apply]
  exact theta_front hz hy ht

theorem heightSample_back (i : Fin r) (hz : w.1.2 ∈ cube a) (hy : w.2.2 ∈ cube b)
    (ht : w.2.1 i ≤ 1) :
    heightSample theta (heightIndex a b) 1 (i.natAdd l) (chart l r a b (seam a b) w) =
      (backFace a b).map (slotPath b i w.2) := by
  simp only [heightSample, sampleTime, heightFace, chart_apply, Fin.append_right, Function.comp_apply]
  exact theta_back hz hy ht

private theorem near_cube {d : ℕ} {x : Times d} (hx : ∀ i, x i ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ y in 𝓝 x, y ∈ cube d := by
  have h : ∀ᶠ y in 𝓝 x, ∀ i, y i ∈ Ioo (0 : ℝ) 1 :=
    eventually_all.mpr fun i => (continuous_apply i).continuousAt (isOpen_Ioo.mem_nhds (hx i))
  exact h.mono fun _ hy i _ => Ioo_subset_Icc_self (hy i)

private theorem near_box {n d : ℕ} {x : Times n × Times d}
    (hx : (∀ i, x.1 i ∈ Ioo (0 : ℝ) 1) ∧ (∀ i, x.2 i ∈ Ioo (0 : ℝ) 1)) :
    ∀ᶠ y in 𝓝 x, y.1 ∈ cube n ∧ y.2 ∈ cube d :=
  (continuous_fst.continuousAt.eventually (near_cube hx.1)).and
    (continuous_snd.continuousAt.eventually (near_cube hx.2))

/-- Both sample comparisons hold on a neighborhood in the ambient product.
The ordering inequalities need only hold at the initial tuple. -/
theorem ae_upper_germs (l r a b : ℕ) :
    ∀ᵐ w ∂(measure l a).prod (measure r b),
      (∀ i : Fin l, heightSample theta (heightIndex a b) 1 (i.castAdd r) ∘
        chart l r a b (seam a b) =ᶠ[𝓝 w] fun v => (frontFace a b).map (slotPath a i v.1)) ∧
      (∀ i : Fin r, heightSample theta (heightIndex a b) 1 (i.natAdd l) ∘
        chart l r a b (seam a b) =ᶠ[𝓝 w] fun v => (backFace a b).map (slotPath b i v.2)) := by
  filter_upwards [ae_interior l r a b] with w hw
  have h := (continuous_fst.continuousAt (x := w)).eventually (near_box hw.1) |>.and
    (continuous_snd.continuousAt.eventually (near_box hw.2))
  constructor
  · exact fun i => h.mono fun _ hv => heightSample_front i hv.1.2 hv.2.2 (hv.1.1 i (mem_univ _)).1
  · exact fun i => h.mono fun _ hv => heightSample_back i hv.1.2 hv.2.2 (hv.2.1 i (mem_univ _)).2

end GlobalResolutions.Kernel.TimeShuffle.Raw
