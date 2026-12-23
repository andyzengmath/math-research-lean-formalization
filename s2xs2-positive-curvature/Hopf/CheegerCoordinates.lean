import Hopf.CheegerPlanes
import Hopf.CheegerRegular

/-!
# Coordinates on the bundle of unoriented tangent planes

A plane consists of a unit pair and a two-dimensional tangent subspace.
A fixed probe normalizes the generators on the domain where its restriction is
invertible. Each change of coordinates extends to a smooth ambient map.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric

def representative (P : Plane) : Frame ℝ := (plane_surjective P).choose

theorem plane_rep (P : Plane) : plane (representative P) = P :=
  (plane_surjective P).choose_spec

def domain (L : Probe) : Set Plane :=
  {P | minor L (columns (representative P)) ≠ 0}

def coordinates (L : Probe) (P : Plane) : Columns :=
  normalize L (columns (representative P))

variable {L M : Probe} {P : Plane} {x : Frame ℝ}

theorem plane_domain (L : Probe) (x : Frame ℝ) :
    plane x ∈ domain L ↔ minor L (columns x) ≠ 0 :=
  minor_change L (plane_eq_iff.mp (plane_rep _))

theorem center_domain (h : calibrates L x) : plane x ∈ domain L :=
  (plane_domain L x).mpr (by rw [calibrated_minor h]; norm_num)

theorem domain_cover (P : Plane) : ∃ L, P ∈ domain L := by
  obtain ⟨x, rfl⟩ := plane_surjective P
  obtain ⟨L, h⟩ := exists_probe x
  exact ⟨L, center_domain h⟩

theorem coordinates_frame (h : plane x ∈ domain L) :
    coordinates L (plane x) = normalize L (columns x) := by
  have hm := (plane_domain _ _).mp h
  have e := calibrated_unique (normalized_calibrates (x := representative (plane x)) h)
    (normalized_calibrates hm) (plane_eq_iff.mp (by
      rw [plane_eq_iff.mpr (normalized_same h), plane_rep, plane_eq_iff.mpr (normalized_same hm)]))
  exact congrArg columns e

theorem coordinates_center (h : calibrates L x) : coordinates L (plane x) = columns x := by
  rw [coordinates_frame (center_domain h), normalize_fixed (calibrated_rows h)]

theorem coordinates_spec (h : P ∈ domain L) :
    ∃ x : Frame ℝ, plane x = P ∧ calibrates L x ∧ columns x = coordinates L P := by
  obtain ⟨x, rfl⟩ := plane_surjective P
  have hm := (plane_domain L x).mp h
  exact ⟨_, plane_eq_iff.mpr (normalized_same hm), normalized_calibrates hm,
    (coordinates_frame h).symm⟩

theorem coordinates_mem (h : P ∈ domain L) : coordinates L P ∈ slice L := by
  obtain ⟨x, _, hc, hx⟩ := coordinates_spec h
  rw [← hx, mem_slice]
  exact hc

theorem coordinates_recover (h : P ∈ domain L) :
    plane (inSlice (coordinates_mem h)) = P := by
  obtain ⟨x, rfl, hc, _⟩ := coordinates_spec h
  exact congrArg plane (Frame.ext (congrArg Prod.fst (coordinates_center hc))
    (congrArg (fun q ↦ q.2.1) (coordinates_center hc))
    (congrArg (fun q ↦ q.2.2) (coordinates_center hc)))

theorem coordinates_inj (L : Probe) : Set.InjOn (coordinates L) (domain L) := by
  intro P hp Q hq e
  rw [← coordinates_recover hp, ← coordinates_recover hq]
  exact congrArg plane (Frame.ext (congrArg Prod.fst e) (congrArg (fun q ↦ q.2.1) e)
    (congrArg (fun q ↦ q.2.2) e))

theorem transition (h : P ∈ domain L) (k : P ∈ domain M) :
    minor M (coordinates L P) ≠ 0 ∧ normalize M (coordinates L P) = coordinates M P ∧
      ContDiffAt ℝ ∞ (normalize M) (coordinates L P) := by
  obtain ⟨x, rfl, hc, _⟩ := coordinates_spec h
  rw [coordinates_center hc]
  have hm := (plane_domain M x).mp k
  exact ⟨hm, (coordinates_frame k).symm, normalize_smooth hm⟩

def curvature (t : ℝ) (P : Plane) : ℝ := F t (representative P)

theorem curvature_plane {t : ℝ} (ht : 0 ≤ t) (x : Frame ℝ) :
    curvature t (plane x) = F t x :=
  same_plane ht (plane_eq_iff.mp (plane_rep _))

theorem plane_nonneg {t : ℝ} (ht : 0 < t) (P : Plane) : 0 ≤ curvature t P :=
  curvature_nonneg ht _

theorem plane_zero_iff {t : ℝ} (ht : 0 < t) (P : Plane) : curvature t P = 0 ↔ Flat P := by
  obtain ⟨x,rfl⟩ := plane_surjective P
  rw [curvature_plane ht.le, curvature_zero_iff ht, flat_iff]

theorem coordinates_flat {t : ℝ} (ht : 0 < t) (h : P ∈ domain L) :
    coordinates L P ∈ flatSlice t L ↔ Flat P := by
  obtain ⟨x, rfl, hc, _⟩ := coordinates_spec h
  rw [coordinates_center hc, flat_iff]
  constructor
  · rintro ⟨y, e, _, hy⟩
    have eq : y = x := Frame.ext (congrArg Prod.fst e) (congrArg (fun q ↦ q.2.1) e)
      (congrArg (fun q ↦ q.2.2) e)
    subst y
    exact (curvature_zero_iff ht _).mp hy
  · exact fun hx ↦ ⟨x, rfl, hc, (curvature_zero_iff ht _).mpr hx⟩

end Hopf.Ambient.Cheeger.Parametric
