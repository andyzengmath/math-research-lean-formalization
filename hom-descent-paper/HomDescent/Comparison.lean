module

public import HomDescent.Limit
public import HomDescent.Products

/-!
# Smoothing an inverse system

Proposition 4.2. At each coordinate we split the homotopy series at the
first step which reaches that coordinate. The remaining sum factors through
the single evaluation at `j`. In particular we never put an operator norm
on the inverse limit.
-/

@[expose] public section

noncomputable section
namespace HomDescent.Tower.Lifts

variable {T : Tower} (a : T.Lifts) (t : T.Smoothing) (j : ℕ)

/-- The lift to a single coordinate, corrected by the convergent error series. -/
def coordinate (r : ℕ) : T.X j →L[ℂ] T.X (j + r) :=
  a.product t j r - (T.C (j + r)).d.comp (a.tail t j r) - (a.tail t j r).comp (T.C j).d

theorem coordinate_apply (r) (x : T.X j) :
    a.coordinate t j r x = a.product t j r x -
      (T.C (j + r)).d (a.tail t j r x) - a.tail t j r ((T.C j).d x) := rfl

theorem coordinate_compat (r) (x : T.X j) :
    T.ρ (j + r) (a.coordinate t j (r + 1) x) = a.coordinate t j r x := by
  rw [coordinate_apply, coordinate_apply, map_sub, map_sub]
  erw [← T.down_chain (Nat.le_succ (j + r))]
  rw [sub_eq_iff_eq_add.mp (a.telescoping t j r x), a.tail_rec t j r x,
    a.tail_rec t j r ((T.C j).d x), map_add]
  abel

theorem coordinate_chain (r) (x : T.X j) :
    (T.C (j + r)).d (a.coordinate t j r x) = a.coordinate t j r ((T.C j).d x) := by
  simp only [coordinate_apply, map_sub, Cochain.square, a.product_chain, map_zero, sub_zero]

theorem coordinate_grade (r i) (x : T.X j) (hx : x ∈ (T.C j).grade i) :
    a.coordinate t j r x ∈ (T.C (j + r)).grade i := by
  rw [coordinate_apply]
  refine Submodule.sub_mem _ (Submodule.sub_mem _ (a.product_grade t j r i x hx) ?_) ?_
  · simpa using (T.C (j + r)).d_grade _ _ (a.tail_grade t j r i x hx)
  · simpa using a.tail_grade t j r _ _ ((T.C j).d_grade i x hx)

/-- The comparison inverse on the full tower, including the levels below `j`. -/
def inverse : T.X j →L[ℂ] T.limit :=
  T.assembleFrom j (a.coordinate t j) (a.coordinate_compat t j)

theorem eval_inverse (r) (x : T.X j) :
    T.eval (j + r) (a.inverse t j x) = a.coordinate t j r x :=
  T.eval_from j _ _ r x

theorem inverse_chain (x : T.X j) :
    T.limitC.d (a.inverse t j x) = a.inverse t j ((T.C j).d x) := by
  apply T.ext_from j
  intro r
  rw [T.eval_d, eval_inverse, eval_inverse, coordinate_chain]

theorem level_homotopy (x : T.X j) :
    x - T.eval j (a.inverse t j x) = (T.C j).d (a.tail t j 0 x) +
      a.tail t j 0 ((T.C j).d x) := by
  change x - T.eval (j + 0) (a.inverse t j x) = _
  rw [eval_inverse, coordinate_apply, product_zero]
  change x - (x - (T.C j).d (a.tail t j 0 x) - a.tail t j 0 ((T.C j).d x)) = _
  abel

/-- One step on the inverse limit, acting at all levels with one parameter. -/
def up (e : t.Param) : T.limit →L[ℂ] T.limit :=
  T.assemble (fun n ↦ (T.ρ n).comp ((a.step t e n).comp (T.eval n))) fun n x ↦ by
    simp only [ContinuousLinearMap.comp_apply, a.step_compat, T.eval_step]

def correction (e : t.Param) : T.limit →L[ℂ] T.limit :=
  T.assemble (fun n ↦ (a.z t e n).comp (T.eval n)) fun n x ↦ by
    simp only [ContinuousLinearMap.comp_apply, a.z_compat, T.eval_step]

theorem eval_up (e : t.Param) (r) (x : T.limit) :
    T.eval r (a.up t e x) = T.ρ r (a.step t e r (T.eval r x)) := rfl

theorem eval_up_next (e : t.Param) (r) (x : T.limit) :
    T.eval (r + 1) (a.up t e x) = a.step t e r (T.eval r x) := by
  rw [eval_up, step_compat, T.eval_step]

theorem eval_correction (e : t.Param) (r) (x : T.limit) :
    T.eval r (a.correction t e x) = a.z t e r (T.eval r x) := rfl

theorem up_chain (e : t.Param) (x : T.limit) :
    T.limitC.d (a.up t e x) = a.up t e (T.limitC.d x) := by
  apply T.ext_limit
  intro r
  rw [T.eval_d, eval_up, eval_up, T.eval_d, T.down_chain, a.step_chain]

theorem up_homotopy (e : t.Param) (x : T.limit) :
    x - a.up t e x = T.limitC.d (a.correction t e x) + a.correction t e (T.limitC.d x) := by
  apply T.ext_limit
  intro r
  rw [map_sub, eval_up, map_add, T.eval_d, eval_correction, eval_correction, T.eval_d,
    a.step_homotopy]

/-- Finite products on the inverse limit use the parameters selected on `X j`. -/
def iterate : ℕ → T.limit →L[ℂ] T.limit
  | 0 => ContinuousLinearMap.id ℂ _
  | n + 1 => (a.up t (a.parameter t j n)).comp (iterate n)

def partialH : ℕ → T.limit →L[ℂ] T.limit
  | 0 => 0
  | n + 1 => partialH n + (a.correction t (a.parameter t j n)).comp (a.iterate t j n)

theorem iterate_succ (n) (x : T.limit) :
    a.iterate t j (n + 1) x = a.up t (a.parameter t j n) (a.iterate t j n x) := by
  rw [iterate]
  rfl

theorem partialH_succ (n) (x : T.limit) :
    a.partialH t j (n + 1) x =
      a.partialH t j n x + a.correction t (a.parameter t j n) (a.iterate t j n x) := by
  rw [partialH]
  rfl

theorem diagonal (n) (x : T.limit) :
    T.eval (j + n) (a.iterate t j n x) = a.product t j n (T.eval j x) := by
  induction n with
  | zero =>
    rw [iterate, product_zero]
    rfl
  | succ n ih =>
    rw [iterate_succ, product_succ]
    exact (a.eval_up_next t (a.parameter t j n) (j + n) _).trans
      (congrArg (a.step t (a.parameter t j n) (j + n)) ih)

theorem iterate_chain (n) (x : T.limit) :
    T.limitC.d (a.iterate t j n x) = a.iterate t j n (T.limitC.d x) := by
  induction n with
  | zero =>
    rw [iterate]
    rfl
  | succ n ih => rw [iterate_succ, iterate_succ, a.up_chain, ih]

theorem iterate_grade (n i) (x : T.limit) (hx : x ∈ T.limitC.grade i) :
    a.iterate t j n x ∈ T.limitC.grade i := by
  induction n with
  | zero =>
    rw [iterate]
    exact hx
  | succ n ih =>
    refine T.mem_limitGrade.mpr fun r ↦ ?_
    rw [iterate_succ, eval_up]
    have h := a.step_degree t (a.parameter t j n) r i _ (T.mem_limitGrade.mp ih r)
    simpa only [add_zero] using! T.down_degree (Nat.le_succ r) _ _ h

theorem partialH_grade (n) : HasDegree T.limitC T.limitC (a.partialH t j n) (-1) := by
  intro i x hx
  induction n with
  | zero =>
    rw [partialH]
    exact Submodule.zero_mem _
  | succ n ih =>
    rw [partialH_succ]
    refine Submodule.add_mem _ ih (T.mem_limitGrade.mpr fun r ↦ ?_)
    rw [eval_correction]
    exact a.z_degree t _ r i _ (T.mem_limitGrade.mp (a.iterate_grade t j n i x hx) r)

theorem finite_homotopy (n) (x : T.limit) :
    x - a.iterate t j n x =
      T.limitC.d (a.partialH t j n x) + a.partialH t j n (T.limitC.d x) := by
  induction n with
  | zero => simp only [iterate, partialH, ContinuousLinearMap.id_apply,
      zero_apply, sub_self, map_zero, zero_add]
  | succ n ih =>
    rw [iterate_succ, partialH_succ, partialH_succ, map_add]
    have h := a.up_homotopy t (a.parameter t j n) (a.iterate t j n x)
    rw [a.iterate_chain] at h
    rw [← sub_add_sub_cancel x (a.iterate t j n x), ih, h]
    abel

/-- Split the infinite homotopy into a finite prefix on the limit and a convergent
tail on the Banach space at the original comparison level. -/
def homCoordinate (r : ℕ) : T.limit →L[ℂ] T.X (j + r) :=
  (T.eval (j + r)).comp (a.partialH t j r) + (a.tail t j r).comp (T.eval j)

theorem homCoordinate_apply (r) (x : T.limit) :
    a.homCoordinate t j r x =
      T.eval (j + r) (a.partialH t j r x) + a.tail t j r (T.eval j x) := rfl

theorem homCoordinate_compat (r) (x : T.limit) :
    T.ρ (j + r) (a.homCoordinate t j (r + 1) x) = a.homCoordinate t j r x := by
  rw [homCoordinate_apply, homCoordinate_apply, map_add]
  erw [T.eval_step (j + r)]
  rw [partialH_succ, map_add, eval_correction, diagonal, a.tail_rec t j r]
  exact add_assoc (T.eval (j + r) (a.partialH t j r x)) (a.error t j r (T.eval j x)) _

def limitH : T.limit →L[ℂ] T.limit :=
  T.assembleFrom j (a.homCoordinate t j) (a.homCoordinate_compat t j)

theorem eval_limitH (r) (x : T.limit) :
    T.eval (j + r) (a.limitH t j x) =
      T.eval (j + r) (a.partialH t j r x) + a.tail t j r (T.eval j x) :=
  T.eval_from j _ _ r x

theorem limit_homotopy (x : T.limit) :
    x - a.inverse t j (T.eval j x) = T.limitC.d (a.limitH t j x) + a.limitH t j (T.limitC.d x) := by
  apply T.ext_from j
  intro r
  have h := congrArg (T.eval (j + r)) (a.finite_homotopy t j r x)
  rw [map_sub, diagonal, map_add, T.eval_d] at h
  rw [map_sub, eval_inverse, coordinate_apply, map_add, T.eval_d, eval_limitH, eval_limitH,
    map_add, T.eval_d, sub_eq_iff_eq_add.mp h]
  abel

/-- Proposition 4.2. Evaluation at any level is a continuous chain homotopy equivalence. -/
def comparison : Comparison T.limitC (T.C j) (T.eval j) where
  inv := a.inverse t j
  left := a.limitH t j
  right := a.tail t j 0
  proj_degree := T.eval_degree j
  inv_degree := by
    intro i x hx
    rw [add_zero]
    refine T.grade_from j fun r ↦ ?_
    rw [eval_inverse]
    exact a.coordinate_grade t j r i x hx
  left_degree := by
    intro i x hx
    refine T.grade_from j fun r ↦ ?_
    rw [eval_limitH]
    exact Submodule.add_mem _ (T.mem_limitGrade.mp (a.partialH_grade t j r i x hx) _)
      (a.tail_grade t j r i _ (T.mem_limitGrade.mp hx j))
  right_degree := a.tail_grade t j 0
  proj_chain x := (T.eval_d j x).symm
  inv_chain := a.inverse_chain t j
  left_homotopy := a.limit_homotopy t j
  right_homotopy := a.level_homotopy t j

end HomDescent.Tower.Lifts
