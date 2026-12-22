module

public import Submersion.Division.Cutoffs
public import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Gluing the smooth distance cutoffs at all scales

On the window t/12 < d < t use t + 7t fₜ. Consecutive scales
have ratio eight. The two formulas are equal to the same
constant on their overlap.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

namespace Submersion.Division.Distance

def length (n : ℤ) := (8:ℝ)^n

theorem positive (n : ℤ) : 0 < length n := by unfold length; positivity

theorem next (n : ℤ) : length (n+1) = length n * 8 := by
  rw [length, length, zpow_add₀ (by norm_num : (8:ℝ) ≠ 0), zpow_one]

def Fits (n : ℤ) (t : ℝ) := length n / 12 < t ∧ t < length n

theorem choose_length (t : ℝ) : ∃ n, 0 < t → Fits n t := by
  by_cases p : 0 < t
  · obtain ⟨n,h,k⟩ := exists_mem_Ico_zpow p (by norm_num : (1:ℝ) < 8)
    refine ⟨n+1, fun _ ↦ ⟨?_,k⟩⟩
    change length n ≤ t at h
    rw [next]
    linarith
  exact ⟨0, fun h ↦ (p h).elim⟩

def index (t : ℝ) := (choose_length t).choose

theorem fits {t : ℝ} (p : 0 < t) : Fits (index t) t :=
  (choose_length t).choose_spec p

theorem adjacent {t : ℝ} {n m : ℤ} (a : Fits n t) (b : Fits m t) (lt : n < m) :
    m = n+1 := by
  by_contra bad
  have le : length (n+1+1) ≤ length m :=
    zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 8) (by omega)
  rw [next, next] at le
  linarith [a.2, b.1, positive n]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} (D : Cutoffs C)

def piece (n : ℤ) (x : E) := (7 * length n) • D.f (length n) x + length n

theorem smooth_piece (n : ℤ) : ContDiff ℝ ∞ (piece D n) :=
  ((D.smooth _ (positive n)).const_smul (7 * length n)).add contDiff_const

theorem match_next {x : E} {n : ℤ} (a : Fits n (infDist x C))
    (b : Fits (n+1) (infDist x C)) : piece D n x = piece D (n+1) x := by
  have le := b.1
  rw [next] at le
  have h : length n / 2 ≤ infDist x C := by linarith [positive n]
  have k : infDist x C ≤ length (n+1) / 8 := by rw [next]; linarith [a.2]
  rw [piece, piece, D.high _ (positive n) _ h, D.low _ (positive (n+1)) _ k,
    smul_zero, zero_add, smul_eq_mul, mul_one, next]
  ring

theorem compatible {x : E} {n m : ℤ} (a : Fits n (infDist x C)) (b : Fits m (infDist x C)) :
    piece D n x = piece D m x := by
  rcases lt_trichotomy n m with h | rfl | h
  · obtain rfl := adjacent a b h
    exact match_next D a b
  · rfl
  obtain rfl := adjacent b a h
  exact (match_next D b a).symm

def delta (x : E) :=
  if 0 < infDist x C then piece D (index (infDist x C)) x else 0

theorem formula {x : E} {n : ℤ} (a : Fits n (infDist x C)) :
    delta D =ᶠ[𝓝 x] piece D n := by
  have c := (continuous_infDist_pt C).continuousAt (x := x)
  filter_upwards [c.eventually (lt_mem_nhds a.1), c.eventually (gt_mem_nhds a.2)] with y l r
  have p : 0 < infDist y C := lt_trans (by have := positive n; positivity) l
  rw [delta, ite_eq_left p]
  exact compatible D (fits p) ⟨l,r⟩

end Submersion.Division.Distance
