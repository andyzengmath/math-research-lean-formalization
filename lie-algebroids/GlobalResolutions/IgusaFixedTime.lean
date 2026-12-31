module

public import GlobalResolutions.IgusaRight
public import GlobalResolutions.MarkedValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# The time integral at a fixed height

For each height the one-variable path has a right derivative everywhere
and an ordinary derivative almost everywhere. The right derivative
supplies the fundamental theorem across every switching time.
-/

open Filter Set MeasureTheory
open scoped Topology NNReal

namespace GlobalResolutions.Kernel.Bar.IgusaTime

variable {d : ℕ}

/-- The exceptional times may depend on the height. -/
theorem ae_deriv_path (z : Times d) :
    ∀ᵐ s ∂volume, DifferentiableAt ℝ (fun t : ℝ => theta (t, z)) s := by
  have h (i : Fin (d + 1)) : AffinePieces volume (fun t : ℝ => theta (t, z) i) := by
    refine AffinePieces.sup' (Finset.Ici i) Finset.nonempty_Ici
      (f := fun j t => Igusa.coordinate (t, z) j) fun j _ => ?_
    refine (AffinePieces.const volume (Igusa.heights z j)).min
      ((AffinePieces.const volume 0).max ?_)
    simpa only [Igusa.ramp, sub_eq_add_neg, neg_apply, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul] using
      AffinePieces.affine volume ((d : ℝ) + 1 - j.val)
        (-(((d : ℝ) + 1) • ContinuousLinearMap.id ℝ ℝ))
  obtain ⟨_, hp⟩ := AffinePieces.ae_fderiv_pi (fun t => theta (t, z)) h
  exact hp.mono fun _ ht => ht.1

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- Integrate any almost-everywhere representative of the derivative.
Only the right derivative is used at the switching points. -/
private theorem integral_right [CompleteSpace A] {F G : ℝ → A} {K : ℝ≥0}
    (hF : LipschitzOnWith K F (Icc 0 1))
    (hr : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableWithinAt ℝ F (Ioi t) t)
    (hG : ∀ᵐ t ∂volume, t ∈ Ioo (0 : ℝ) 1 → HasDerivAt F (G t) t)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntegrableOn G (Icc a b) ∧ (∫ s in Icc a b, G s) = F b - F a := by
  have hI : ∀ᵐ t ∂volume.restrict (Icc a b), t ∈ Ioo (0 : ℝ) 1 := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_of_forall_mem measurableSet_Ioo (fun _ ht => Ioo_subset_Ioo ha hb ht)
  have hd : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt F (G t) t := by
    filter_upwards [hI, ae_restrict_of_ae hG] with t ht hg
    exact hg ht
  have hK : IntegrableOn (fun _ : ℝ => (K : ℝ)) (Icc a b) :=
    integrableOn_const measure_Icc_lt_top.ne
  have hi : IntegrableOn (deriv F) (Icc a b) :=
    hK.mono' (aestronglyMeasurable_deriv F _) (hI.mono fun _ ht =>
      norm_deriv_le_of_lipschitzOn (Icc_mem_nhds ht.1 ht.2) hF)
  have hg := hi.congr_fun_ae (hd.mono fun _ ht => ht.deriv)
  let D (s : ℝ) := derivWithin F (Ioi s) s
  have he : G =ᵐ[volume.restrict (Icc a b)] D :=
    hd.mono fun s h => (h.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi s)).symm
  refine ⟨hg, ?_⟩
  rw [integral_congr_ae he, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
    (hF.continuousOn.mono (Icc_subset_Icc ha hb))
    (fun t ht => (hr t (Ioo_subset_Ioo ha hb ht)).hasDerivWithinAt)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hg.congr_fun_ae he))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} {x : E} {g : Form E A (d + 1) 0} {z : Times d}

theorem differentiableWithinAt_value_right (hg : SmoothForm P g) (hx : x ∈ P)
    (hz : z ∈ cube d) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
    DifferentiableWithinAt ℝ (value g x z) (Ioi s) s := by
  have ht := theta_mem_ordered (Ioo_subset_Icc_self hs) hz
  have hc := ((hg.contDiffWithinAt hx ht).differentiableWithinAt
    (by simp)).continuousAlternatingMap_apply_const ![]
  have hp := (Igusa.hasDerivWithinAt_right z s).differentiableWithinAt
  apply DifferentiableWithinAt.mono_of_mem_nhdsWithin _ (inter_mem_nhdsWithin (Ioi s)
    (Icc_mem_nhds hs.1 hs.2))
  exact hc.comp s (hp.mono inter_subset_left) (fun _ ht => theta_mem_ordered ht.2 hz)

variable [CompleteSpace A]

theorem integral_value_of_deriv (hg : SmoothForm P g) (hx : x ∈ P) (hz : z ∈ cube d)
    {G : ℝ → A} (hG : ∀ᵐ t ∂volume, t ∈ Ioo (0 : ℝ) 1 → HasDerivAt (value g x z) (G t) t)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntegrableOn G (Icc a b) ∧ (∫ s in Icc a b, G s) = value g x z b - value g x z a := by
  obtain ⟨_, hl⟩ := lipschitzOnWith_value hg hx hz
  exact integral_right hl (differentiableWithinAt_value_right hg hx hz) hG ha hab hb

/-- At a prescribed height use the derivative of the time curve. -/
theorem integral_path (hg : SmoothForm P g) (hx : x ∈ P) (hz : z ∈ cube d)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    let G := fun s => exteriorDerivative g (x, theta (s, z))
      (fun _ => deriv (fun t : ℝ => theta (t, z)) s)
    IntegrableOn G (Icc a b) ∧ (∫ s in Icc a b, G s) = value g x z b - value g x z a := by
  refine integral_value_of_deriv hg hx hz ?_ ha hab hb
  filter_upwards [ae_deriv_path z] with s hs
  exact fun ht => hasDerivAt_value_of_path hg hx hz ht hs.hasDerivAt

end GlobalResolutions.Kernel.Bar.IgusaTime
