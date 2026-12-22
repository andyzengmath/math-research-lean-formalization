module

public import Submersion.PowerIdeal.Centers
public import Submersion.Relations
public import Mathlib.Tactic.FinCases

/-!
# The four smooth generators and their common zero set

The transition annuli use the same fourth linear form as the central
polynomial region. This prevents additional zeros when the first entry
is interpolated with the constant one.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

namespace Submersion.PowerIdeal

def eta (n : ℕ) : ContDiffBump (center n) := ⟨2, 5/2, by norm_num, by norm_num⟩

def coord (p : Space) (i : Fin 3) (x : Space) := x i - p i

theorem coord_smooth (p : Space) (i : Fin 3) : ContDiff ℝ ∞ (coord p i) :=
  (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.sub (contDiff_const (c := p i))

def form (n : ℕ) (x : Space) : Fin 4 → ℝ :=
  Fin.snoc (fun i ↦ coord (center n) i x) (∑ i, coord (center n) i x)

theorem form_coord (n : ℕ) (x : Space) (i : Fin 3) :
    form n x i.castSucc = coord (center n) i x := Fin.snoc_castSucc ..

theorem form_last (n : ℕ) (x : Space) :
    form n x 3 = ∑ i, coord (center n) i x := Fin.snoc_last ..

theorem form_smooth (n : ℕ) (i : Fin 4) : ContDiff ℝ ∞ (fun x ↦ form n x i) := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · change ContDiff ℝ ∞ (fun x ↦ form n x 3)
    simp only [form_last]
    exact ContDiff.sum fun j _ ↦ coord_smooth _ j
  · simp only [form_coord]
    exact coord_smooth _ j

def background (i : Fin 4) : ℝ := if i = 0 then 1 else 0

def component (i : Fin 4) (n : ℕ) (x : Space) :=
  eta n x * (form n x i ^ order n - background i)

theorem component_supported (i : Fin 4) : Supported (component i) := by
  intro n x h
  have out : (eta n).rOut ≤ dist x (center n) :=
    (by norm_num [eta] : (eta n).rOut ≤ 3).trans h
  rw [component, (eta n).zero_of_le_dist out, zero_mul]

def row (i : Fin 4) : Ring :=
  ⟨fun x ↦ background i + ∑' n, component i n x, by
    apply (show ContDiff ℝ ∞ (fun _ : Space ↦ background i) from contDiff_const).add
    apply (component_supported i).smooth
    exact fun n ↦ (eta n).contDiff.mul (((form_smooth n i).pow _).sub contDiff_const)⟩

def ideal := rowIdeal row

theorem smooth_row (i : Fin 4) : ContDiff ℝ ∞ (row i).val := (row i).property

theorem transition {n : ℕ} {x : Space} (h : dist x (center n) < 5) (i : Fin 4) :
    (row i).val x = background i + eta n x * (form n x i ^ order n - background i) := by
  change background i + ∑' j, component i j x = _
  rw [(component_supported i).single h]
  rfl

theorem normal {n : ℕ} {x : Space} (h : dist x (center n) < 2) (i : Fin 4) :
    (row i).val x = form n x i ^ order n := by
  rw [transition (n := n) (by linarith), (eta n).one_of_mem_closedBall h.le, one_mul]
  ring

theorem normal_coord {n : ℕ} {x : Space} (h : dist x (center n) < 2) (i : Fin 3) :
    (row i.castSucc).val x = (x i - center n i) ^ order n := by
  rw [normal h, form_coord]
  rfl

theorem row_center (n : ℕ) (i : Fin 4) : (row i).val (center n) = 0 := by
  rw [normal (n := n) (by simp)]
  have zero : form n (center n) i = 0 := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · change form n (center n) 3 = 0
      simp [form_last, coord]
    · simp [form_coord, coord]
  rw [zero, zero_pow (by unfold order; omega)]

theorem common_zero (x : Space) : (∀ i, (row i).val x = 0) ↔ x ∈ centers := by
  constructor
  · intro z
    by_cases near : ∃ n, dist x (center n) < 3
    · obtain ⟨n, hn⟩ := near
      have eq (i) := (transition (n := n) (x := x) (by linarith) i).symm.trans (z i)
      have ne : eta n x ≠ 0 := by
        intro h
        simpa [h, background] using eq 0
      have kill (i) (hi : i ≠ 0) : form n x i = 0 := by
        have e := eq i
        simp only [background, hi, ite_false, zero_add, sub_zero] at e
        exact (pow_eq_zero_iff (by unfold order; omega : order n ≠ 0)).mp
          ((mul_eq_zero.mp e).resolve_left ne)
      have h1 : x 1 - center n 1 = 0 := by
        rw [← coord, ← form_coord]
        exact kill _ (by decide)
      have h2 : x 2 - center n 2 = 0 := by
        rw [← coord, ← form_coord]
        exact kill _ (by decide)
      have sum := kill 3 (by decide)
      rw [form_last, Fin.sum_univ_three] at sum
      simp only [coord, h1, h2, add_zero] at sum
      refine ⟨n, PiLp.ext fun i ↦ ?_⟩
      fin_cases i
      · exact (sub_eq_zero.mp sum).symm
      · exact (sub_eq_zero.mp h1).symm
      · exact (sub_eq_zero.mp h2).symm
    · push Not at near
      have e := z 0
      change background 0 + ∑' n, component 0 n x = 0 at e
      rw [(component_supported 0).outside near, add_zero] at e
      exact (one_ne_zero e).elim
  · rintro ⟨n, rfl⟩
    exact row_center n

def energy (x : Space) : ℝ := ∑ i, (row i).val x ^ 2

theorem energy_smooth : ContDiff ℝ ∞ energy :=
  ContDiff.sum fun i _ ↦ (smooth_row i).pow _

theorem energy_pos {x : Space} (h : x ∉ centers) : 0 < energy x := by
  have ne := mt (common_zero x).mp h
  push Not at ne
  obtain ⟨i, hi⟩ := ne
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩

end Submersion.PowerIdeal
