module

public import HomDescent.Tower

/-!
# The inverse limit with its coordinate topology

We use the subspace of the product cut out by the adjacent equations. A map into
the limit is continuous as soon as each coordinate is continuous.
-/

@[expose] public section

noncomputable section
namespace HomDescent.Tower

variable (T : Tower)

/-- Compatible sequences. No surjectivity or injectivity assumption enters here. -/
def limit : Submodule ℂ (∀ n, T.X n) where
  carrier := {x | ∀ n, T.ρ n (x (n + 1)) = x n}
  add_mem' := by
    intro x y hx hy n
    exact (map_add (T.ρ n) _ _).trans (congrArg₂ (· + ·) (hx n) (hy n))
  zero_mem' := fun n ↦ map_zero (T.ρ n)
  smul_mem' := by
    intro c x hx n
    exact (map_smul (T.ρ n) c _).trans (congrArg (c • ·) (hx n))

/-- Coordinate projection with its induced topology. -/
def eval (n : ℕ) : T.limit →L[ℂ] T.X n :=
  (ContinuousLinearMap.proj n).comp T.limit.subtypeL

@[simp]
theorem eval_apply (n) (x : T.limit) : T.eval n x = x.val n := rfl

theorem ext_limit {x y : T.limit} (h : ∀ n, T.eval n x = T.eval n y) : x = y :=
  Subtype.ext (funext h)

theorem eval_step (n) (x : T.limit) : T.ρ n (T.eval (n + 1) x) = T.eval n x :=
  x.property n

theorem down_eval {m n} (h : n ≤ m) (x : T.limit) :
    T.down h (T.eval m x) = T.eval n x := by
  induction m, h using Nat.le_induction with
  | base => exact T.down_self _ _
  | succ m h ih =>
    rw [← T.down_comp h (Nat.le_succ m), T.eval_step, ih]

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

/-- Assemble maps whose values agree under the adjacent transitions. -/
def assemble (f : ∀ r, E →L[ℂ] T.X r)
    (hf : ∀ n x, T.ρ n (f (n + 1) x) = f n x) : E →L[ℂ] T.limit :=
  (ContinuousLinearMap.pi f).codRestrict T.limit fun x n ↦ hf n x

theorem eval_assemble (f : ∀ r, E →L[ℂ] T.X r)
    (hf : ∀ n x, T.ρ n (f (n + 1) x) = f n x) (r) (x : E) :
    T.eval r (T.assemble f hf x) = f r x := rfl

/-- A tuple has degree `i` when all its coordinates do. -/
def limitGrade (i : ℤ) : Submodule ℂ T.limit :=
  ⨅ n, ((T.C n).grade i).comap (T.eval n).toLinearMap

theorem mem_limitGrade {i} {x : T.limit} :
    x ∈ T.limitGrade i ↔ ∀ n, T.eval n x ∈ (T.C n).grade i := by
  simp only [limitGrade, Submodule.mem_iInf, Submodule.mem_comap,
    ContinuousLinearMap.coe_coe]

/-- The differential on compatible tuples. -/
def limitD : T.limit →L[ℂ] T.limit :=
  T.assemble (fun n ↦ (T.C n).d.comp (T.eval n)) fun n x ↦ by
    change T.ρ n ((T.C (n + 1)).d (T.eval (n + 1) x)) = (T.C n).d (T.eval n x)
    rw [← T.down_chain, T.eval_step]

/-- The inverse limit as a cochain space. -/
def limitC : Cochain T.limit where
  grade := T.limitGrade
  closed i := by
    have e : (T.limitGrade i : Set T.limit) =
        ⋂ n, T.eval n ⁻¹' ((T.C n).grade i : Set (T.X n)) := by
      ext x
      simp only [Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe, mem_limitGrade]
    rw [e]
    exact isClosed_iInter fun n ↦ ((T.C n).closed i).preimage (T.eval n).continuous
  d := T.limitD
  square x := T.ext_limit fun n ↦ (T.C n).square (T.eval n x)
  d_grade i x hx := T.mem_limitGrade.mpr fun n ↦
    (T.C n).d_grade i (T.eval n x) (T.mem_limitGrade.mp hx n)

theorem eval_d (r) (x : T.limit) : T.eval r (T.limitC.d x) = (T.C r).d (T.eval r x) := rfl

theorem eval_degree (r) : HasDegree T.limitC (T.C r) (T.eval r) 0 := by
  intro i x hx
  rw [add_zero]
  exact T.mem_limitGrade.mp hx r

/-- Project a compatible tail by any number of levels within the tail. -/
theorem tail_down (j : ℕ) (f : ∀ r, E →L[ℂ] T.X (j + r))
    (hf : ∀ n x, T.ρ (j + n) (f (n + 1) x) = f n x)
    {m n} (h : n ≤ m) (x : E) :
    T.down (Nat.add_le_add_left h j) (f m x) = f n x := by
  induction m, h using Nat.le_induction with
  | base => exact T.down_self _ _
  | succ m h ih =>
    rw [← T.down_comp (Nat.add_le_add_left h j) (Nat.le_succ (j + m)), hf, ih]

/-- A tail starting at the comparison level determines the full tuple. -/
def assembleFrom (j : ℕ) (f : ∀ r, E →L[ℂ] T.X (j + r))
    (hf : ∀ n x, T.ρ (j + n) (f (n + 1) x) = f n x) : E →L[ℂ] T.limit :=
  T.assemble (fun r ↦ (T.down (Nat.le_add_left r j)).comp (f r)) fun r x ↦ by
    simp only [ContinuousLinearMap.comp_apply, ρ]
    rw [T.down_comp, ← hf r, T.down_comp]

theorem eval_from (j : ℕ) (f : ∀ r, E →L[ℂ] T.X (j + r))
    (hf : ∀ n x, T.ρ (j + n) (f (n + 1) x) = f n x) (r) (x : E) :
    T.eval (j + r) (T.assembleFrom j f hf x) = f r x :=
  T.tail_down j f hf (Nat.le_add_left r j) x

theorem ext_from (j : ℕ) {x y : T.limit} (h : ∀ r, T.eval (j + r) x = T.eval (j + r) y) :
    x = y := by
  apply T.ext_limit
  intro r
  rw [← T.down_eval (Nat.le_add_left r j) x, h, T.down_eval]

theorem grade_from (j : ℕ) {x : T.limit} {i : ℤ}
    (h : ∀ r, T.eval (j + r) x ∈ (T.C (j + r)).grade i) :
    x ∈ T.limitC.grade i := by
  refine T.mem_limitGrade.mpr fun r ↦ ?_
  simpa only [add_zero, T.down_eval] using
    T.down_degree (Nat.le_add_left r j) i _ (h r)

end HomDescent.Tower
