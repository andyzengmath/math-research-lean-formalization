module

public import Submersion.Factorization.Bony.Normalize
public import Submersion.Factorization.Bony.Detection

/-!
# Charts and admissible centers at the same scale

Endpoints for gluing must carry a value comparable to the mass
of the entire chart. The lower bound is uniform over the active set.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Bony

open Submersion.Interval Interval.Assembly Interval.Local Interval.Windows

variable {n M s : ℕ} {f ρ σ : ℝ → ℝ} {δ b x : ℝ}

structure Input (f : ℝ → ℝ) (s : ℕ) : Prop where
  smooth : ContDiff ℝ ∞ f
  sign : ∀ t, 0 ≤ f t
  narrow : ∀ t, f t ≠ 0 → t ∈ Icc (-1:ℝ) 1
  unit : JetBound norm f core s 1

def ample (f σ : ℝ → ℝ) (M : ℕ) (c : ℝ) (z : ℝ) := c * σ z ^ M ≤ √(f z)

structure Cover (f σ : ℝ → ℝ) (n M : ℕ) (A c : ℝ) : Prop where
  gauge : Gauge σ
  off : ∀ x ∈ large, σ x = 0 → f x = 0
  chart : ∀ x ∈ active σ, ∃ F, ∀ y, dist y x < 16*σ x → LiftAt f n M A (σ x) F y
  dense : ∀ x ∈ active σ, ∃ z ∈ active σ, ample f σ M c z ∧ dist x z ≤ σ x/4

theorem small_gauge (sc : Scale f (M*2) ρ) (d : δ ∈ Ioo (0:ℝ) 1) :
    Gauge (fun t ↦ δ/256*ρ t) := by
  have low := d.1
  constructor
  · intro t ht
    have l := (sc.range t (large_sub ht)).1
    positivity
  · intro t ht
    exact (mul_le_of_le_one_right (by positivity) (sc.range t (large_sub ht)).2).trans
      (by linarith [d.2])
  · intro y hy z hz
    have e := sc.lip y (large_sub hy) z (large_sub hz)
    have t := mul_le_mul_of_nonneg_left (show ρ z - ρ y ≤ dist y z by linarith) low.le
    nlinarith only [t, mul_le_mul_of_nonneg_right d.2.le (dist_nonneg (x := y) (y := z)),
      dist_nonneg (x := y) (y := z)]

theorem positive_center (h : Input f s) (sc : Scale f (M*2) ρ) (d : δ ∈ Ioo (0:ℝ) 1)
    (e : σ = fun t ↦ δ/256*ρ t) (hx : x ∈ active σ) (pb : 0 < b)
    {t : ℝ} (ht : t ∈ box (δ/128)) (high : b ≤ ‖normalized (M*2) x (ρ x) f t‖) :
    ∃ z ∈ active σ, ample f σ M √(b * cap 1 (M*2)) z ∧ dist x z ≤ σ x/4 := by
  have g : Gauge σ := e.symm ▸ small_gauge sc d
  have pos := hx.2
  have dp := d.1
  have p : 0 < ρ x := pos_of_mul_pos_right (show 0 < δ/256*ρ x by
    simpa only [e] using pos) (by positivity)
  let z := x + ρ x/8*t
  have near : dist x z ≤ σ x/4 := by
    rw [e, dist_comm, Real.dist_eq, show z-x = ρ x/8*t by unfold z; ring,
      abs_mul, abs_of_pos (by positivity : 0 < ρ x/8)]
    nlinarith only [mul_le_mul_of_nonneg_left (abs_lt.mpr ht).le p.le]
  have pa := mass_pos 1 (M*2) p
  change b ≤ ‖(mass 1 (M*2) (ρ x))⁻¹ • f z‖ at high
  rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr pa.le) (h.sign _)),
    le_inv_mul_iff₀ pa] at high
  have hz : z ∈ large := by
    have hz' := h.narrow z (mul_pos pa pb |>.trans_le high).ne'
    constructor <;> linarith [hz'.1, hz'.2]
  have pz : 0 < σ z := by linarith only [near, pos, g.lip z hz x hx.1, dist_comm x z]
  have le : σ z ≤ ρ x := by
    have scale : σ x ≤ ρ x/2 := by rw [e]; nlinarith [d.2]
    linarith only [g.lip x hx.1 z hz, near, scale, pos]
  refine ⟨z, ⟨hz, pz⟩, ?_, near⟩
  have c := cap_pos 1 (M*2)
  have sq : b * cap 1 (M*2) * (σ z^M)^2 ≤ f z := by
    refine le_trans ?_ high
    rw [mass, pow_mul, mul_right_comm (cap 1 (M*2)), mul_comm (cap 1 (M*2)) b]
    gcongr
  simpa only [ample, Real.sqrt_mul (by positivity : 0 ≤ b * cap 1 (M*2)),
    Real.sqrt_sq (pow_nonneg pz.le M)] using Real.sqrt_le_sqrt sq

theorem cover_exists (n M : ℕ) (pm : 0 < M) (le : n ≤ M) :
    ∃ s : ℕ, ∀ f, Input f s →
      ∃ σ A c, 0 ≤ A ∧ 0 < c ∧ Cover f σ n M A c := by
  have cp := cap_pos 1 (M*2)
  have pc : 0 < (8^(M*2) * cap 1 (M*2))⁻¹ := by positivity
  obtain ⟨s, δ, d, K, k, solve⟩ := finite_type n (M*2) pc
  have pd := d.1
  obtain ⟨b, pb, find⟩ := signal pc
    (show δ/128 ∈ Ioo (0:ℝ) 1 from ⟨by positivity, by linarith [d.2]⟩) (M*2)
  refine ⟨max s (M*2+1), ?_⟩
  intro f h
  have unit : JetBound norm f core (M*2) 1 :=
    ⟨zero_le_one, fun x hx i hi ↦ h.unit.2 x hx i (by omega)⟩
  obtain ⟨ρ, sc⟩ := scale_exists (by omega : 0 < M*2) h.smooth.contDiffOn unit
  let σ (t) := δ/256*ρ t
  have pos (x) (hx : x ∈ active σ) : 0 < ρ x :=
    pos_of_mul_pos_right (show 0 < δ/256*ρ x from hx.2) (by positivity)
  have bd (x) (hx : x ∈ active σ) :=
    normalized_bound sc hx.1 (pos x hx) h.smooth h.unit
  have det (x) (hx : x ∈ active σ) := normalized_detect sc hx.1 (pos x hx) h.smooth
  refine ⟨σ, chartCost M K δ, √(b * cap 1 (M*2)), by unfold chartCost; positivity,
    by positivity, small_gauge sc d, ?_, ?_, ?_⟩
  · intro x hx zero
    have e : ρ x = 0 := by simpa [σ, pd.ne'] using zero
    simpa using (sc.zero_iff (large_sub hx)).mp e 0 (by omega)
  · intro x hx
    have sign (t) (_ : t ∈ box 1) : 0 ≤ normalized (M*2) x (ρ x) f t :=
      mul_nonneg (inv_nonneg.mpr (mass_pos _ _ (pos _ hx)).le) (h.sign _)
    exact return_chart (pos x hx) d k le
      (solve _ ((bd _ hx).lower (le_max_left _ _)) sign (det _ hx))
  · intro x hx
    obtain ⟨t, ht, high⟩ := find _ ((bd _ hx).lower (le_max_right _ _)) (det _ hx)
    exact positive_center h sc d rfl hx pb ht high

end Submersion.Factorization.Bony
