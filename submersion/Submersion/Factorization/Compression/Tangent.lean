module

public import Submersion.Factorization.Compression.Orientation
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.DSlope

/-!
# Extending the direction line through simple zeros

At a simple zero the divided difference is continuous and nonzero.
It defines the same line away from the zero and the derivative line
at the zero itself.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Compression

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {v : ℝ → H} {I : Set ℝ} {x : ℝ}

def active (v : ℝ → H) (I : Set ℝ) := {x ∈ I | v x ≠ 0 ∨ deriv v x ≠ 0}

def line (v : ℝ → H) (x : ℝ) : H := by
  classical
  exact if v x = 0 then deriv v x else v x

theorem active_open (o : IsOpen I) (s : ContDiffOn ℝ 1 v I) : IsOpen (active v I) := by
  have d := (s.deriv_of_isOpen o (show (0 : WithTop ℕ∞) + 1 ≤ 1 by simp)).continuousOn
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨h, nz⟩
  have near := o.mem_nhds h
  rcases nz with a | b
  · filter_upwards [near, (s.continuousOn.continuousAt near).eventually_ne a] with t ht nt
    exact ⟨ht, Or.inl nt⟩
  filter_upwards [near, (d.continuousAt near).eventually_ne b] with t ht nt
  exact ⟨ht, Or.inr nt⟩

theorem representative (o : IsOpen I) (s : ContDiffOn ℝ 1 v I) (h : x ∈ active v I) :
    ∃ w, ContinuousOn w I ∧ w x ≠ 0 ∧
      ∀ t, w t ≠ 0 → ∃ r : ℝ, r ≠ 0 ∧ line v t = r • w t := by
  classical
  by_cases z : v x = 0
  · have d := (s.differentiableOn one_ne_zero).differentiableAt (o.mem_nhds h.1)
    refine ⟨dslope v x, (continuousOn_dslope (o.mem_nhds h.1)).mpr ⟨s.continuousOn,d⟩,
      by rw [dslope_same]; exact h.2.resolve_left (not_not.mpr z), ?_⟩
    intro t nt
    by_cases same : t = x
    · subst t
      exact ⟨1, one_ne_zero, by simp [line,z]⟩
    have e : v t = (t-x) • dslope v x t := by rw [sub_smul_dslope, z, sub_zero]
    have nz : v t ≠ 0 := e.trans_ne (smul_ne_zero (sub_ne_zero.mpr same) nt)
    exact ⟨t-x, sub_ne_zero.mpr same, by simpa [line,nz] using e⟩
  exact ⟨v, s.continuousOn, z, fun t ht ↦ ⟨1, one_ne_zero, by simp [line,ht]⟩⟩

theorem local_direction (o : IsOpen I) (s : ContDiffOn ℝ 1 v I) (h : x ∈ active v I) :
    ∃ U u, x ∈ U ∧ Direction (line v) U u := by
  obtain ⟨w,c,nz,sp⟩ := representative o s h
  have near := o.mem_nhds h.1
  obtain ⟨a,b,hx,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem near ((c.continuousAt near).eventually_ne nz))
  have cw := c.mono (sub.trans inter_subset_left)
  have ne (y) (hy : y ∈ Ioo a b) := norm_ne_zero_iff.mpr (sub hy).2
  let u (t) := ‖w t‖⁻¹ • w t
  refine ⟨Ioo a b, u, hx, isOpen_Ioo, ordConnected_Ioo,
    (cw.norm.inv₀ ne).smul cw, ?_, ?_⟩
  · intro t ht
    unfold u
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (ne t ht)]
  intro t ht
  obtain ⟨r,nr,e⟩ := sp t (sub ht).2
  refine ⟨r*‖w t‖, mul_ne_zero nr (ne t ht), ?_⟩
  unfold u
  rw [e, mul_smul, smul_inv_smul₀ (ne t ht)]

end Submersion.Factorization.Compression
