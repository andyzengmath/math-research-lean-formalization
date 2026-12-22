module

public import Submersion.Factorization.Compatibility.Radial
public import Submersion.Factorization.Compatibility.Acceleration

/-!
# Automatic rank-one and radial first-jet compatibility

The five scalar estimates and the product estimate hold to every
power on the right of zero. Only the matrix curve has endpoint
hypotheses.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Compatibility

open Lift Asymptotics

variable {p q : ℕ} {δ : ℝ} {F : Fin p → Fin q → ℝ → ℝ}
  {n : Fin p → ℝ → ℝ} {m : Fin q → ℝ → ℝ} {h : ℝ → ℝ}

def Fast (f : ℝ → ℝ) : Prop :=
  ∀ N : ℕ, f =O[𝓝[>] (0:ℝ)] (fun t ↦ t^N)

theorem Fast.bound {f g : ℝ → ℝ} (v : Fast g) (p : 0 < δ)
    (b : ∀ x ∈ Ioo 0 δ, 0 ≤ f x ∧ f x ≤ g x) : Fast f := by
  intro N
  apply IsBigO.trans _ (v N)
  apply IsBigO.of_bound 1
  filter_upwards [Ioo_mem_nhdsGT p] with t ht
  obtain ⟨pos, le⟩ := b t ht
  rw [one_mul, Real.norm_of_nonneg pos, Real.norm_of_nonneg (pos.trans le)]
  exact le

theorem cost_fast (c : RankOneCurve δ F) (k : ℕ) : Fast (cost F k) := by
  intro N
  apply IsBigO.of_bound (√(count p q))
  have a : ∀ᶠ x in 𝓝 (0:ℝ), ∀ i j, ‖iteratedDeriv k (F i j) x‖ ≤ ‖x‖^N :=
    eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦
      rapid_jet isOpen_Ioo ⟨neg_lt_zero.mpr c.pos, c.pos⟩ (c.smooth i j) (c.flat i j) k N
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds a] with x hx
  rw [Real.norm_of_nonneg (cost_nonneg _ _ _), norm_pow]
  have nn : 0 ≤ count p q := by unfold Lift.count; positivity
  have le : cost F k x ^ 2 ≤ count p q * (‖x‖^N)^2 :=
    mag_le (fun i j ↦ by simpa [Real.norm_eq_abs] using hx i j)
  simpa only [Real.sqrt_mul nn, Real.sqrt_sq (by positivity : 0 ≤ ‖x‖^N)]
    using Real.le_sqrt_of_sq_le le

theorem automatic_rank_one (c : RankOneCurve δ F) (d : Form F δ h n m) :
    Fast (fun x ↦ |deriv h x|) ∧ Fast (fun x ↦ h x * speed n x) ∧
      Fast (fun x ↦ h x * speed m x) ∧ Fast (fun x ↦ h x * speed n x * speed m x) := by
  refine ⟨(cost_fast c 1).bound c.pos fun _ hx ↦ ⟨abs_nonneg _, (d.first_bound hx).1⟩,
    (cost_fast c 1).bound c.pos fun x hx ↦ ⟨mul_nonneg (d.pos x hx).le (speed_nonneg _ _),
      (d.first_bound hx).2.1⟩,
    (cost_fast c 1).bound c.pos fun x hx ↦ ⟨mul_nonneg (d.pos x hx).le (speed_nonneg _ _),
      (d.first_bound hx).2.2⟩, (cost_fast c 2).bound c.pos ?_⟩
  intro x hx
  have pos := mul_nonneg (mul_nonneg (d.pos x hx).le (speed_nonneg n x)) (speed_nonneg m x)
  exact ⟨pos, by linarith only [pos, d.mixed_bound hx]⟩

theorem automatic_radial (c : RankOneCurve δ F) (d : Form F δ h n m) :
    (∀ x ∈ Ioo 0 δ, |deriv h x| * min (gauge n x) (gauge m x) ≤
      cost F 1 x + cost F 2 x + 1/6 * cost F 3 x) ∧
    Fast (fun x ↦ h x * gauge n x * gauge m x) ∧
    Fast (fun x ↦ |deriv h x| * min (gauge n x) (gauge m x)) := by
  have a : Fast (fun x ↦ cost F 0 x + cost F 1 x + cost F 2 x) :=
    fun N ↦ ((cost_fast c 0 N).add (cost_fast c 1 N)).add (cost_fast c 2 N)
  have b : Fast (fun x ↦ cost F 1 x + cost F 2 x + 1/6 * cost F 3 x) :=
    fun N ↦ ((cost_fast c 1 N).add (cost_fast c 2 N)).add
      ((cost_fast c 3 N).const_mul_left (1/6:ℝ))
  refine ⟨fun _ hx ↦ d.radial_bound hx, a.bound c.pos ?_, b.bound c.pos ?_⟩
  · intro x hx
    have := d.pos x hx
    exact ⟨by unfold gauge; positivity, d.product_bound hx⟩
  · exact fun x hx ↦ ⟨by unfold gauge; positivity, d.radial_bound hx⟩

end Submersion.Factorization.Compatibility
