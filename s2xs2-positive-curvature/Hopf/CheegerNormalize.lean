import Hopf.CheegerSlice
import Hopf.FrameRebase

/-!
# A unique normalized frame for each nearby plane

Restrict the two fixed covectors of L to the moving generators and invert the resulting
two-by-two matrix. The normalized columns are smooth throughout the open set where its
determinant is nonzero. The choice works for either orientation.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric

open Deformation

def minor (L : Probe) (q : Columns) : ℝ :=
  (L q.2.1).1 * (L q.2.2).2 - (L q.2.1).2 * (L q.2.2).1

def normalize (L : Probe) (q : Columns) : Columns :=
  let D := minor L q
  let A := L q.2.1
  let B := L q.2.2
  (q.1, (B.2/D) • q.2.1 + (-A.2/D) • q.2.2,
    (-B.1/D) • q.2.1 + (A.1/D) • q.2.2)

variable {L : Probe} {z x y : Frame ℝ} {q : Columns}

theorem minor_smooth (L : Probe) : ContDiff ℝ ∞ (minor L) := by
  unfold minor
  fun_prop

theorem normalize_smooth (h : minor L q ≠ 0) : ContDiffAt ℝ ∞ (normalize L) q := by
  have hd := (minor_smooth L).contDiffAt (x := q)
  unfold normalize
  fun_prop (disch := assumption)

theorem calibrated_minor (h : calibrates L z) : minor L (columns z) = 1 := by
  simp [minor, columns, h.1, h.2]

theorem calibrated_rows (h : calibrates L z) : rows L (columns z) = (1,0,0,1) := by
  rw [rows_apply]
  simp [columns, h.1, h.2]

theorem rows_identity : rows L q = (1,0,0,1) ↔ L q.2.1 = (1,0) ∧ L q.2.2 = (0,1) := by
  simp only [rows_apply, Prod.ext_iff, and_assoc]

theorem normalize_fixed (h : rows L q = (1,0,0,1)) : normalize L q = q := by
  obtain ⟨e, f⟩ := rows_identity.mp h
  simp [normalize, minor, e, f]

theorem normalize_rows (h : minor L q ≠ 0) :
    rows L (normalize L q) = (1,0,0,1) := by
  rw [rows_identity]
  simp only [normalize, map_add, map_smul, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> field_simp <;> unfold minor <;> ring

theorem rows_independent (h : rows L q = (1,0,0,1)) : Independent q.2.1 q.2.2 := by
  obtain ⟨hu,hv⟩ := rows_identity.mp h
  intro a b e
  change a • q.2.1 + b • q.2.2 = 0 at e
  simpa [hu, hv, Prod.ext_iff] using congrArg L e

private theorem tangent_linear {p u v : E} (hu : tangentAt p u) (hv : tangentAt p v)
    (a b : ℝ) : tangentAt p (a • u + b • v) := by
  change tangentAt p (add6 (scale6 a u) (scale6 b v))
  simp [tangentAt, add6, scale6, dot_add_right, dot_scale_right, hu.1, hu.2, hv.1, hv.2]

def normalizedFrame (x : Frame ℝ) (h : minor L (columns x) ≠ 0) : Frame ℝ where
  p := x.p
  u := (normalize L (columns x)).2.1
  v := (normalize L (columns x)).2.2
  hp := x.hp
  hu := tangent_linear x.hu x.hv _ _
  hv := tangent_linear x.hu x.hv _ _
  independent := rows_independent (normalize_rows h)

theorem normalized_calibrates (h : minor L (columns x) ≠ 0) :
    calibrates L (normalizedFrame x h) :=
  rows_identity.mp (normalize_rows h)

theorem normalized_same (h : minor L (columns x) ≠ 0) :
    SamePlane (normalizedFrame x h) x := by
  let D := minor L (columns x)
  refine ⟨rfl,(L x.v).2/D,-(L x.u).2/D,-(L x.v).1/D,(L x.u).1/D,?_,rfl,rfl⟩
  have hd : D ≠ 0 := h
  have e : (L x.v).2/D * ((L x.u).1/D) - -(L x.u).2/D * (-(L x.v).1/D) = 1/D := by
    field_simp
    simp only [D, minor, columns]
    ring
  exact e ▸ one_div_ne_zero hd

theorem calibrated_unique (hx : calibrates L x) (hy : calibrates L y) (h : SamePlane x y) :
    x = y := by
  obtain ⟨hp, a,b,c,d,_,hu,hv⟩ := h
  have h₁ := congrArg L hu
  have h₂ := congrArg L hv
  simp [map_add, map_smul, hx.1, hx.2, hy.1, hy.2, Prod.ext_iff] at h₁ h₂
  apply Frame.ext hp
  · rw [hu, ← h₁.1, ← h₁.2, one_smul, zero_smul, add_zero]
  · rw [hv, ← h₂.1, ← h₂.2, zero_smul, one_smul, zero_add]

theorem minor_change (L : Probe) (h : SamePlane x y) :
    minor L (columns x) ≠ 0 ↔ minor L (columns y) ≠ 0 := by
  obtain ⟨_,a,b,c,d,hn,hu,hv⟩ := h
  have e : minor L (columns x) = (a*d-b*c) * minor L (columns y) := by
    simp [minor, columns, hu, hv, smul_eq_mul]
    ring
  rw [e, mul_ne_zero_iff, and_iff_right hn]

end Hopf.Ambient.Cheeger.Parametric
