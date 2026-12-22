module

public import Submersion.Interval.Local.Residual

/-!
# Bounds for the prepared residual operator and its reconstruction

All products use only pointwise jet estimates. No inverse of the
monic polynomial occurs in the estimates or in the image calculation.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Local

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {d n m s k r : ℕ}
  {a b B K : ℝ} {i : Fin (d+1)} {w : H} {X : ℝ → Rows H (d+1)}
  {h u v : ℝ → ℝ} {I : Set ℝ}

theorem Bound.congr {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f g : ℝ → V}
    (b : Bound I s f B) (op : IsOpen I) (e : ∀ t ∈ I, g t = f t) : Bound I s g B := by
  have eq (x) (hx : x ∈ I) : g =ᶠ[𝓝 x] f := (op.eventually_mem hx).mono e
  refine ⟨fun x hx ↦ (b.smooth x hx).congr_of_eventuallyEq (eq x hx), b.jets.1, ?_⟩
  intro x hx j hj
  rw [(eq x hx).iteratedDeriv_eq]
  exact b.jets.2 x hx j hj

theorem tail_bound (i : Fin (d+1)) (b : Bound I s X 1) :
    Bound I s (fun t ↦ tail i (X t)) 1 :=
  Bound.pi zero_le_one fun j ↦ b.coord (i.succAbove j)

def rowCost (s : ℕ) (B : ℝ) := 2^s * B * 1

def residualCost (s : ℕ) (B : ℝ) := 2^s * rowCost s B * 1 + 2^s * 1 * rowCost s B

theorem residual_nonneg (s : ℕ) (p : 0 ≤ B) : 0 ≤ residualCost s B := by
  unfold residualCost rowCost
  positivity

theorem Prepared.scalar (P : Prepared (fun x ↦ X x i w) a k s B h u v)
    (b : Bound (box (4*a)) m X 1) (hw : ‖w‖ ≤ 1) {j : ℕ} (js : j ≤ s) (jm : j ≤ m) :
    Bound (box (4*a)) j h (rowCost j B) :=
  (((P.unit.lower js).smul (((b.lower jm).coord i).eval hw))).congr isOpen_Ioo P.toMonic

theorem Prepared.estimate (P : Prepared (fun x ↦ X x i w) a k s B h u v)
    (b : Bound (box (4*a)) s X 1) (hw : ‖w‖ ≤ 1) :
    Bound (box (4*a)) s (fun t ↦ residual i w (X t) (u t) (h t)) (residualCost s B) := by
  have hh := P.scalar b hw le_rfl le_rfl
  have y := P.unit.smul (b.coord i)
  refine Bound.pi (residual_nonneg _ P.unit.jets.1) fun j ↦ ?_
  have z := b.coord (i.succAbove j)
  exact (hh.smul z).sub ((z.eval hw).smul y)

theorem Prepared.rank (P : Prepared (fun x ↦ X x i w) a k s B h u v)
    (b : Bound (box (4*a)) s X 1) (hw : ‖w‖ ≤ 1)
    (rk : ∀ x ∈ box (4*a), rowRank (X x) ≤ r+1) (x : ℝ) (hx : x ∈ box (4*a)) :
    rowRank (residual i w (X x) (u x) (h x)) ≤ r := by
  have c := ((P.estimate b hw).smooth x hx).continuousAt
  apply (rank_closed d r).mem_of_tendsto (c.continuousWithinAt (s := {x}ᶜ))
  filter_upwards [P.split.near x, eventually_nhdsWithin_of_eventually_nhds
    (isOpen_Ioo.eventually_mem hx)] with t ht mem
  have ne : X t i w ≠ 0 := by
    intro e
    exact ht (by rw [P.toMonic t mem, e, mul_zero])
  exact Nat.le_of_lt_succ ((rank_drop i w (X t) ne _
    (residual_lift i w (X t) (P.toMonic t mem))).trans_le (rk t mem))

theorem columns_bound (i : Fin (d+1)) (b : Bound I s X 1) (hw : ‖w‖ ≤ 1)
    {D : ℝ → Mat d n} (bd : Bound I s D K) :
    Bound I s (fun t ↦ columns i w (X t) (D t)) (max 1 K) := by
  have p := zero_le_one.trans (le_max_left (1:ℝ) K)
  refine Bound.pi p fun j ↦ Bound.pi p ?_
  rw [Fin.forall_fin_succ]
  simp only [columns, Fin.cons_zero, Fin.cons_succ]
  exact ⟨((b.coord _).eval hw).weaken (le_max_left _ _),
    fun l ↦ ((bd.coord j).coord l).weaken (le_max_right _ _)⟩

theorem rows_bound (i : Fin (d+1)) (b : Bound I s X 1) (bu : Bound I s u B)
    {L : ℝ → Rows H n} (bl : Bound I s L K) :
    Bound I s (fun t ↦ rows i (X t) (u t) (L t)) (max (rowCost s B) K) := by
  refine Bound.pi (bl.jets.1.trans (le_max_right _ _)) ?_
  rw [Fin.forall_fin_succ]
  simp only [rows, Fin.cons_zero, Fin.cons_succ]
  exact ⟨(bu.smul (b.coord i)).weaken (le_max_left _ _),
    fun j ↦ (bl.coord j).weaken (le_max_right _ _)⟩

theorem recover_bound (i : Fin (d+1)) (bv : Bound I m v B)
    {A : ℝ → Mat (n+1) (n+1)} {C : ℝ → Mat d (n+1)}
    (ba : Bound I m A K) (bc : Bound I m C K) :
    Bound I m (fun t ↦ recover i (v t) (A t) (C t)) (max (2^m*B*K) K) := by
  refine Bound.pi (bc.jets.1.trans (le_max_right _ _)) ?_
  rw [Fin.forall_iff_succAbove i]
  simp only [recover, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  exact ⟨(bv.smul (ba.coord 0)).weaken (le_max_left _ _),
    fun j ↦ (bc.coord j).weaken (le_max_right _ _)⟩

end Submersion.Interval.Local
