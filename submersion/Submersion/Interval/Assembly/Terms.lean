module

public import Submersion.Interval.Assembly.Bounds
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Powers of the distance for a family of finite-order factors

One spare derivative in each inner family member absorbs its individual
bound. Only the first member needs a uniform low-order bound.
-/

@[expose] public section

noncomputable section

open Set Filter Function Topology Metric
open scoped ContDiff

namespace Submersion.Interval.Assembly

open Factorization

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {D : Gaps} {R : Radii} {m n k : ℕ} {f : ℝ → V}

structure Controlled (D : Gaps) (p : ℕ) (f : ℝ → V) : Prop where
  finite : ContDiff ℝ p f
  vanish : ∀ x ∈ D.zeros, ∀ j ≤ p, iteratedDeriv j f x = 0
  smooth : ∀ x ∉ D.zeros, ContDiffAt ℝ ∞ f x

theorem Controlled.top (h : Controlled D n f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖iteratedDeriv n f x‖ ≤ B := by
  obtain ⟨C, c⟩ := D.bounded.exists_bound_of_continuousOn
    (h.finite.continuous_iteratedDeriv n le_rfl).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ D.zeros
  · rw [h.vanish x hx n le_rfl, norm_zero]
    exact le_max_right _ _
  · exact (c _ (subset_closure hx)).trans (le_max_left _ _)

theorem Controlled.power (h : Controlled D n f) {a : ℕ} (ha : a ≤ n)
    {B : ℝ} (p : 0 ≤ B) (bd : ∀ t, ‖iteratedDeriv a f t‖ ≤ B)
    (x : ℝ) (j : ℕ) (hj : j ≤ a) :
    ‖iteratedDeriv j f x‖ * D.distance x ^ j ≤ 2^a * B * D.distance x ^ a := by
  have est (k i : ℕ) (hi : i+k = a) (t y : ℝ) (hy : y ∈ D.zeros) :
      ‖iteratedDeriv i f t‖ ≤ B * ‖t-y‖ ^ k := by
    induction k generalizing i t with
    | zero => simpa [show i = a by omega] using bd t
    | succ k ih =>
      have d := h.finite.differentiable_iteratedDeriv i (by exact_mod_cast (by omega : i < n))
      have b (z) (hz : z ∈ closedBall y ‖t-y‖) :
          ‖deriv (iteratedDeriv i f) z‖ ≤ B * ‖t-y‖ ^ k := by
        rw [← iteratedDeriv_succ]
        rw [mem_closedBall, dist_eq_norm] at hz
        exact (ih (i+1) (by omega) z).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hz k) p)
      have e := (convex_closedBall y ‖t-y‖).norm_image_sub_le_of_norm_deriv_le
        (fun z _ ↦ d z) b (mem_closedBall_self (norm_nonneg _))
        (show t ∈ closedBall y ‖t-y‖ by rw [mem_closedBall, dist_eq_norm])
      rwa [h.vanish y hy i (by omega), sub_zero, mul_assoc, ← pow_succ] at e
  obtain ⟨y, hy, le⟩ := D.near x
  have e := (est (a-j) j (by omega) x y hy).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) le _) p)
  refine (mul_le_mul_of_nonneg_right e (pow_nonneg (D.nonneg _) _)).trans ?_
  rw [mul_pow, mul_assoc, mul_assoc, ← pow_add, Nat.sub_add_cancel hj,
    ← mul_assoc, mul_comm B]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)) p) (pow_nonneg (D.nonneg _) _)

def term (D : Gaps) (R : Radii) (k : ℕ) (f : ℝ → V) (t : ℝ) :=
  (D.shells R).cutoff k t • f t

theorem term_zero {x : ℝ} (hx : x ∉ tsupport ((D.shells R).cutoff k)) :
    term D R k f =ᶠ[𝓝 x] (fun _ ↦ 0) := by
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with t ht
  change (D.shells R).cutoff k t • f t = 0
  rw [show (D.shells R).cutoff k t = 0 from ht, zero_smul]

theorem term_smooth (h : Controlled D n f) (R : Radii) (k : ℕ) :
    ContDiff ℝ ∞ (term D R k f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport ((D.shells R).cutoff k)
  · exact (D.smooth_cutoff R k x hx).smul (h.smooth x (D.outside R hx))
  · exact contDiffAt_const.congr_of_eventuallyEq (term_zero hx)

theorem term_compact (D : Gaps) (R : Radii) (k : ℕ) (f : ℝ → V) :
    HasCompactSupport (term D R k f) := by
  have p := R.pos k
  refine HasCompactSupport.of_support_subset_isCompact
    (D.compact_level (show 0 < 5 * R.r k / 8 by positivity)) ?_
  intro x hx
  apply D.lower R k
  by_contra off
  exact hx ((term_zero off).eq_of_nhds)

def CutBound (N : ℕ) (A : ℝ) : Prop :=
  ∀ (D : Gaps) (R : Radii) k, ∀ x ∉ D.zeros, ∀ j ≤ N,
    ‖iteratedDeriv j ((D.shells R).cutoff k) x‖ * D.distance x ^ j ≤ A

theorem term_bound {N j a : ℕ} {A B : ℝ} (cut : CutBound N A) (hj : j ≤ N)
    (h : Controlled D n f) (ha : a ≤ n) (ja : j ≤ a) (p : 0 ≤ B)
    (bd : ∀ t, ‖iteratedDeriv a f t‖ ≤ B)
    {x : ℝ} (hx : x ∈ tsupport ((D.shells R).cutoff k)) :
    ‖iteratedDeriv j (term D R k f) x‖ ≤ 2^j * A * (2^a*B) * D.distance x ^ (a-j) := by
  have off := D.outside R hx
  have pos := D.pos off
  have s := (D.smooth_cutoff R k x hx).of_le (show (j : WithTop ℕ∞) ≤ ∞ by simp)
  have t := (h.smooth x off).of_le (show (j : WithTop ℕ∞) ≤ ∞ by simp)
  apply le_of_mul_le_mul_right _ (pow_pos pos j)
  rw [mul_assoc _ (D.distance x ^ (a-j)), ← pow_add, Nat.sub_add_cancel ja, mul_assoc]
  exact weighted_smul pos s t (fun i hi ↦ cut D R k x off i (hi.trans hj))
    (fun i hi ↦ h.power ha p bd x i (hi.trans ja))

/-- Choose all radii after the higher members are given. -/
def Fits (D : Gaps) (R : Radii) (m : ℕ) (F : ℕ → ℝ → V) (ε : ℝ) : Prop :=
  ∀ k > 0, ∃ B : ℝ, 0 ≤ B ∧ (∀ t, ‖iteratedDeriv (m+k+1) (F k) t‖ ≤ B) ∧
    ∀ x ∈ tsupport ((D.shells R).cutoff k), 2^(m+k+1) * B * D.distance x ≤ ε

variable {F : ℕ → ℝ → V} {ε : ℝ}

theorem select_radii (h : ∀ k, Controlled D (m+k+1) (F k)) (p : 0 < ε) :
    ∃ R, Fits D R m F ε := by
  choose B pos bd using fun k ↦ (h k).top
  let C (k) := 2^(m+k+1) * B k
  have cp (k) : 0 ≤ C k := mul_nonneg (by positivity) (pos k)
  obtain ⟨R, sub⟩ := Radii.subordinate (fun k ↦ ε / (1 + C k))
    (fun k ↦ div_pos p (add_pos_of_pos_of_nonneg one_pos (cp k)))
  refine ⟨R, ?_⟩
  rintro (_ | k) hk
  · omega
  refine ⟨B _, pos _, bd _, fun x hx ↦ ?_⟩
  have le := (show D.distance x ≤ R.r k from D.outer R k hx).trans (sub k)
  have e := (le_div_iff₀ (add_pos_of_pos_of_nonneg one_pos (cp _))).mp le
  change C (k+1) * D.distance x ≤ ε
  linarith [D.nonneg x]

theorem inner_bound {N j : ℕ} {A : ℝ} (cut : CutBound N A) (pa : 0 ≤ A)
    (hj : j ≤ N) (h : ∀ k, Controlled D (m+k+1) (F k)) (fit : Fits D R m F ε)
    (pe : 0 ≤ ε) (hk : 0 < k) (ord : j ≤ m+k) (x : ℝ) :
    ‖iteratedDeriv j (term D R k (F k)) x‖ ≤ 2^N * A * ε * (1/2)^(m+k-j) := by
  obtain ⟨B, p, bd, small⟩ := fit k hk
  by_cases hx : x ∈ tsupport ((D.shells R).cutoff k)
  · have hd : D.distance x ≤ 1/2 := by
      cases k with
      | zero => omega
      | succ k => exact (show D.distance x ≤ R.r k from D.outer R k hx).trans (R.small k)
    have e := term_bound cut hj (h k) le_rfl (by omega) p bd hx
    rw [show m+k+1-j = m+k-j+1 by omega, pow_succ'] at e
    refine e.trans ?_
    have dp := D.nonneg x
    have cap := small x hx
    have upper := pow_le_pow_left₀ dp hd (m+k-j)
    have e0 := mul_nonneg (mul_nonneg (by positivity : 0 ≤ (2:ℝ)^(m+k+1)) p) dp
    have step := mul_le_mul
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj) pa) cap
      e0 (by positivity)
    exact (show _ = 2^j * A * (2^(m+k+1)*B*D.distance x) * D.distance x ^ (m+k-j) by
      ring).trans_le (mul_le_mul step upper (by positivity) (by positivity))
  · rw [(term_zero hx).iteratedDeriv_eq]
    simp only [iteratedDeriv_const, ite_self, norm_zero]
    positivity

end Submersion.Interval.Assembly
