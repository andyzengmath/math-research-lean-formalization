module

public import GlobalResolutions.FunctionIntegral

@[expose] public section

/-!
# Traces on the shortened time simplex

Number the gaps from zero. At a mark in gap k the two samples use
entries k and k+1 of the time list padded by its endpoints. The
direction assignment already belongs to the shorter word.
-/

open MeasureTheory
open GlobalResolutions.Kernel.Twist GlobalResolutions.Kernel.TimeShuffle

noncomputable section

namespace GlobalResolutions.Kernel.Bar.FunctionWord

open scoped Classical

variable {n d : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

def neighbor (p : ℕ) (t : Times n) : ℝ :=
  match p with
  | 0 => 1
  | j + 1 => if h : j < n then t ⟨j, h⟩ else 0

theorem neighbor_upper (i : Fin (n + 1)) (t : Times n) :
    neighbor i.val t = OrderedSlice.upper i t := by
  cases i using Fin.cases with
  | zero => simp [neighbor, OrderedSlice.upper]
  | succ j => simp [neighbor, OrderedSlice.upper, j.isLt]

theorem neighbor_lower (i : Fin (n + 1)) (t : Times n) :
    neighbor (i.val + 1) t = OrderedSlice.lower i t := rfl

def interpose (u : Fin n → A) (k : ℕ) (b : A) : A :=
  ((List.ofFn u).take k).prod * b * ((List.ofFn u).drop k).prod

def shortTrace {q : Fin n → ℕ} (f : ∀ b, Raw.Coefficient E A d (q b))
    (k p : ℕ) (g : Form E A (d + 1) 0) (x : E) (w : Times n × Times d) : A :=
  ∑ e : Raw.Assignment q d, Raw.shuffleWeight 0 e •
    interpose (fun j => Raw.block f e j x w) k (IgusaTime.value g x w.2 (neighbor p w.1))

def traceFin (v : Fin n → Letter E A d) (k p : ℕ) (g : Form E A (d + 1) 0) (x : E) : A :=
  ∫ w, shortTrace (q := fun i => (v i).2.1.val) (fun i => (v i).2.2 (v i).2.1)
    k p g x w ∂measure n d

def wall (v : List (Letter E A d)) := traceFin v.get

theorem wall_ofFn (v : Fin n → Letter E A d) : wall (List.ofFn v) = traceFin v :=
  on_ofFn (fun u => traceFin u) v

/-- Membership in the smooth family is independent of the total degree. -/
def regular [NormedAddCommGroup E] [NormedSpace ℝ E] (P : Set E) (v : List (Letter E A d)) :=
  ∀ a ∈ v, SmoothForms P a.2.2

section Exterior

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace A]
    {P : Set E} {x : E} (w : List (Letter E A d)) (hw : regular P w) (hx : x ∈ P)
    (g : Form E A (d + 1) 0)

include hx hw

theorem wall_first : wall w 0 0 g x = g (x, 0) ![] * raw w x := by
  let T := ContinuousLinearMap.mul ℝ A (g (x, 0) ![])
  have h := top_zero_integrable w.get (fun j => hw _ (List.get_mem _ _)) hx
  rw [wall, traceFin]
  refine Eq.trans ?_ (T.integral_comp_comm h)
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem ((measurable_ordered _).prod (measurable_cube _))]
    with y hy
  rw [shortTrace, Raw.topValue, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_smul]
  simp only [interpose, neighbor, List.take_zero, List.prod_nil, one_mul,
    List.drop_zero, IgusaTime.value_end _ _ hy.2]
  rfl

theorem wall_last :
    wall w w.length (w.length + 1) g x = raw w x * g (x, 1) ![] := by
  let T := (ContinuousLinearMap.mul ℝ A).flip (g (x, 1) ![])
  have h := top_zero_integrable w.get (fun j => hw _ (List.get_mem _ _)) hx
  rw [wall, traceFin]
  refine Eq.trans ?_ (T.integral_comp_comm h)
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem ((measurable_ordered _).prod (measurable_cube _))]
    with y hy
  rw [shortTrace, Raw.topValue, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_smul]
  simp only [interpose, neighbor, lt_self_iff_false, ↓reduceDIte, IgusaTime.value_start _ _ hy.2,
    List.take_of_length_le (le_of_eq List.length_ofFn),
    List.drop_eq_nil_of_le (le_of_eq List.length_ofFn), List.prod_nil, mul_one]
  rfl

end Exterior

end GlobalResolutions.Kernel.Bar.FunctionWord
