module

public import Submersion.Factorization.GramJets.Elimination

/-!
# Local smooth Gram correction with uniform error at each rank

Near a given matrix use one pivot order for both inputs. The input row
matrix may have larger rank than the target. The correction preserves
the number of columns and fixes every exact factor.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.GramJets

open Submersion.Interval

def correctionCost : ℕ → ℝ
  | 0 => 1
  | k+1 => 3*correctionCost k + 6

theorem correctionCost_pos (k : ℕ) : 0 < correctionCost k := by
  induction k with
  | zero => exact zero_lt_one
  | succ k ih => rw [correctionCost]; positivity

variable {p n k : ℕ}

abbrev Corrector (p n : ℕ) := Mat p p → Mat p n → Mat p n

structure Chart (k : ℕ) (U : Set (Mat p p)) (T : Corrector p n) : Prop where
  smooth : ∀ A ∈ U, ∀ Q, gram Q ∈ U → ContDiffAt ℝ ∞ (Function.uncurry T) (A,Q)
  exact_factor : ∀ A ∈ U, PSD A → rank A ≤ k → ∀ Q, gram Q ∈ U →
    gram (T A Q) = A ∧ (∀ v, Normal Q v → Normal (T A Q) v) ∧
      ∀ d, 0 ≤ d → Error d A (gram Q) → ∀ i j, |T A Q i j - Q i j| ≤ correctionCost k * d

variable {U : Set (Mat p p)} {T : Corrector p n} {A : Mat p p} {Q : Mat p n}

theorem Chart.fixes (c : Chart k U T) (h : A ∈ U) (ps : PSD A)
    (rk : rank A ≤ k) (e : gram Q = A) : T A Q = Q := by
  have b := (c.exact_factor A h ps rk Q (by rwa [e])).2.2 0 le_rfl
    (by intro i j; simp [e])
  funext i j
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using b i j))

theorem Chart.compose (c : Chart k U T) {f : ℝ → Mat p p} {g : ℝ → Mat p n} {t : ℝ}
    (h : f t ∈ U) (l : gram (g t) ∈ U) (sf : ContDiffAt ℝ ∞ f t)
    (sg : ContDiffAt ℝ ∞ g t) : ContDiffAt ℝ ∞ (fun x ↦ T (f x) (g x)) t :=
  (c.smooth (f t) h (g t) l).comp (g := Function.uncurry T) t (sf.prodMk sg)

theorem zero_chart (p n : ℕ) : Chart 0 univ (fun _ _ ↦ (0 : Mat p n)) := by
  refine ⟨fun _ _ _ _ ↦ contDiffAt_const, ?_⟩
  intro A _ _ rk Q _
  obtain rfl := zero_of_rank_zero (Nat.eq_zero_of_le_zero rk)
  refine ⟨by funext i j; simp [gram], fun v _ i ↦ by simp, ?_⟩
  intro d hd e i j
  have le := (gram_entry Q i j).trans ((le_abs_self _).trans
    (show |gram Q i i| ≤ d^2 by simpa using e i i))
  rw [Pi.zero_apply, Pi.zero_apply, zero_sub, abs_neg, correctionCost, one_mul]
  exact le_of_sq_le_sq (by rwa [sq_abs]) hd

def domain (l : Fin p) (U : Set (Mat p p)) :=
  {B | Good l B ∧ residual B l ∈ U}

def correct (l : Fin p) (T : Corrector p n) : Corrector p n :=
  fun A Q ↦ rebuild A Q (T (residual A l) (shrink Q l)) l

theorem Chart.extend (c : Chart k U T) (l : Fin p) :
    Chart (k+1) (domain l U) (correct l T) := by
  constructor
  · rintro A ⟨a, h⟩ Q ⟨b, e⟩
    have f := c.smooth _ h (shrink Q l) (by rwa [gram_shrink b.1])
    have fst : ContDiffAt ℝ ∞ (@Prod.fst (Mat p p) (Mat p n)) (A,Q) := contDiffAt_fst
    have snd : ContDiffAt ℝ ∞ (@Prod.snd (Mat p p) (Mat p n)) (A,Q) := contDiffAt_snd
    exact rebuild_smooth fst a.1 snd b.1
      (f.comp (g := Function.uncurry T) (A,Q)
        ((residual_smooth fst a.1).prodMk (shrink_smooth snd b.1)))
  rintro A ⟨a, h⟩ ps rk Q ⟨b, e⟩
  have low : rank (residual A l) ≤ k := by
    rw [← rank_drop ps a.1] at rk
    omega
  obtain ⟨eq, normal, bound⟩ := c.exact_factor _ h (residual_positive ps a.1) low
    (shrink Q l) (by rwa [gram_shrink b.1])
  refine ⟨gram_rebuild b.1 (normal _ (shrink_normal b.1)) eq,
    fun v hv ↦ hv.rebuild_of (normal _ (hv.shrink_of l)) _ _, ?_⟩
  intro d hd err
  exact rebuild_le a b hd err (bound (3*d) (by positivity)
    (by rw [gram_shrink b.1]; exact err.residual_le a b))

theorem correction (n : ℕ) (ps : PSD A) (rk : rank A = k) :
    ∃ U ∈ 𝓝 A, ∃ T : Corrector p n, Chart k U T := by
  induction k generalizing A with
  | zero => exact ⟨_, univ_mem, _, zero_chart p n⟩
  | succ k ih =>
    obtain ⟨l, pos, bound⟩ := pivot_exists ps (by omega)
    obtain ⟨U, u, T, c⟩ := ih (residual_positive ps pos) (by
      have := rank_drop ps pos
      omega)
    refine ⟨domain l U, ?_, _, c.extend l⟩
    have s : ContinuousAt (fun B ↦ residual B l) A :=
      (residual_smooth (f := id) contDiffAt_id pos).continuousAt
    exact (good_near ⟨pos, bound⟩).and (s u)

end Submersion.Factorization.GramJets
