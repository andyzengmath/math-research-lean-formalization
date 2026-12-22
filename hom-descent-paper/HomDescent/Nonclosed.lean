module

public import HomDescent.Comparison
public import HomDescent.Normalize

/-!
# A nonclosed lift with zero transitions

The first two levels give Example 8.2. Repeating its formulas one degree
higher at each step gives a tower to which the full comparison applies.
-/

@[expose] public section

noncomputable section
open Filter
namespace HomDescent.Examples.Nonclosed

abbrev E := ℂ × ℂ

def piece (i k : ℤ) : Submodule ℂ ℂ := if i = k then ⊤ else ⊥

private theorem mem_piece (i k : ℤ) (x : ℂ) :
    x ∈ piece i k ↔ (i ≠ k → x = 0) := by
  by_cases h : i = k <;> simp [piece, h]

theorem piece_closed (i k : ℤ) : IsClosed (piece i k : Set ℂ) := by
  unfold piece
  split
  · rw [Submodule.top_coe]
    exact isClosed_univ
  · rw [Submodule.bot_coe]
    exact isClosed_singleton

/-- At level zero, the subtraction takes place in the integers and gives degree `-1`. -/
def grade (n : ℕ) (i : ℤ) : Submodule ℂ E :=
  (piece i ((n : ℤ) - 1)).prod (piece i n)

theorem mem_grade {n : ℕ} {i : ℤ} {z : E} :
    z ∈ grade n i ↔ (i ≠ (n : ℤ) - 1 → z.1 = 0) ∧ (i ≠ (n : ℤ) → z.2 = 0) :=
  and_congr (mem_piece _ _ _) (mem_piece _ _ _)

def d : E →L[ℂ] E := (0 : E →L[ℂ] ℂ).prod (ContinuousLinearMap.fst ℂ ℂ ℂ)

def s : E →L[ℂ] E := (ContinuousLinearMap.snd ℂ ℂ ℂ).prod 0

def cochain (n : ℕ) : Cochain E where
  grade := grade n
  closed i := (piece_closed i ((n : ℤ) - 1)).prod (piece_closed i n)
  d := d
  square _ := rfl
  d_grade := by
    intro i z hz
    have h := (mem_grade.mp hz).1
    exact mem_grade.mpr ⟨fun _ ↦ rfl, fun hi ↦ h (by omega)⟩

theorem contraction (z : E) : z = d (s z) + s (d z) :=
  Prod.ext (zero_add z.1).symm (add_zero z.2).symm

def transition (n m : ℕ) : E →L[ℂ] E :=
  if n = m then ContinuousLinearMap.id ℂ E else 0

abbrev tower : Tower where
  X _ := E
  C := cochain
  down {m n} _ := transition n m
  down_self n x := by simp [transition]
  down_comp := by
    intro k m n h h' x
    by_cases hnm : n = m
    · subst n
      simp [transition]
    · have hnk : n ≠ k := by omega
      simp [transition, hnm, hnk]
  contract := by
    intro m n _ x
    by_cases h : n = m
    · simp [transition, h]
    · rw [transition, ite_eq_right h, zero_apply, norm_zero]
      exact norm_nonneg x
  down_chain := by
    intro m n _ x
    by_cases h : n = m
    · subst n
      simp [transition]
    · simp [transition, h]
  down_degree := by
    intro m n _ i x hx
    by_cases h : n = m
    · subst n
      rw [transition, ite_eq_left rfl, ContinuousLinearMap.id_apply, add_zero]
      exact hx
    · rw [transition, ite_eq_right h, zero_apply]
      exact Submodule.zero_mem _

theorem adjacent_zero (n : ℕ) : tower.ρ n = 0 := by
  change transition n (n + 1) = 0
  exact ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_self n))

/-- The lift is the identity on the common degree `n`, from the second coordinate to the first. -/
def G (n : ℕ) : tower.X n →L[ℂ] tower.X (n + 1) := s

theorem s_degree (n : ℕ) : HasDegree (tower.C n) (tower.C n) s (-1) := by
  intro i x hx
  change x ∈ grade n i at hx
  change s x ∈ grade n (i + -1)
  have h := (mem_grade.mp hx).2
  exact mem_grade.mpr ⟨fun hi ↦ h (by omega), fun _ ↦ rfl⟩

theorem G_degree (n : ℕ) : HasDegree (tower.C n) (tower.C (n + 1)) (G n) 0 := by
  intro i x hx
  change x ∈ grade n i at hx
  change s x ∈ grade (n + 1) (i + 0)
  have h := (mem_grade.mp hx).2
  exact mem_grade.mpr ⟨fun hi ↦ h (by omega), fun _ ↦ rfl⟩

theorem G_compat (n : ℕ) (x : tower.X (n + 1)) :
    tower.ρ (n + 1) (G (n + 1) x) = G n (tower.ρ n x) := by
  simp only [adjacent_zero, zero_apply, map_zero]

theorem first_homotopy (n : ℕ) (x : tower.X n) :
    x - tower.ρ n (G n x) = (tower.C n).d (s x) + s ((tower.C n).d x) := by
  rw [adjacent_zero, zero_apply, sub_zero]
  exact contraction x

theorem second_homotopy (n : ℕ) (x : tower.X (n + 1)) :
    x - G n (tower.ρ n x) = (tower.C (n + 1)).d (s x) + s ((tower.C (n + 1)).d x) := by
  rw [← G_compat, first_homotopy]

theorem defect_apply (n : ℕ) (x : E) :
    tower.chainDefect n (G n) x = (-x.1, x.2) :=
  Prod.ext (zero_sub x.1) (sub_zero x.2)

theorem nonclosed (n : ℕ) : tower.chainDefect n (G n) ≠ 0 := by
  intro h
  have he : tower.chainDefect n (G n) ((0, 1) : E) = 0 := by rw [h]; rfl
  rw [defect_apply] at he
  exact (one_ne_zero : (1 : ℂ) ≠ 0) (congrArg Prod.snd he)

/-- Use the general correction with the given nonclosed lift. -/
def corrected : tower.Lifts :=
  Tower.Lifts.correct (T := tower) (fun _ ↦ s) G s_degree G_degree
    (fun _ _ ↦ by simp only [adjacent_zero, zero_apply, map_zero]) G_compat first_homotopy

theorem corrected_zero (n : ℕ) : corrected.K n = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  change G n x - s (tower.chainDefect n (G n) x) = (0 : E)
  rw [defect_apply]
  exact sub_self (G n x)

/-- The smoothing error vanishes after the single level loss. -/
def smoothing : tower.Smoothing where
  Param := ℕ
  along := atTop
  live := inferInstance
  t _ _ := 0
  degree := by
    intro _ n i x _
    rw [zero_apply]
    exact Submodule.zero_mem _
  compat := by
    intro _ n x
    simp only [zero_apply, map_zero]
  small := by
    intro n
    simp only [adjacent_zero, ContinuousLinearMap.zero_comp, sub_zero, norm_zero]
    exact tendsto_const_nhds

/-- The comparison is the one constructed from the corrected lifts, at any level. -/
def comparison (j : ℕ) : Comparison tower.limitC (tower.C j) (tower.eval j) :=
  corrected.comparison smoothing j

theorem limit_zero (x : tower.limit) : x = 0 := by
  apply tower.ext_limit
  intro n
  rw [map_zero, ← tower.eval_step n x, adjacent_zero, zero_apply]

theorem inverse_zero (j : ℕ) : (comparison j).inv = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  exact limit_zero ((comparison j).inv x)

/-- Only the initial error term survives in the completed homotopy series. -/
theorem comparison_right (j : ℕ) : (comparison j).right = s := by
  apply ContinuousLinearMap.ext
  intro x
  change corrected.tail smoothing j 0 x = s x
  have hs (n : ℕ) : corrected.s n = s := rfl
  rw [Tower.Lifts.tail_rec, adjacent_zero, zero_apply, add_zero, Tower.Lifts.error,
    ContinuousLinearMap.comp_apply, Tower.Lifts.product_zero, Tower.Lifts.z_apply,
    adjacent_zero, zero_apply, sub_zero, hs, add_zero]

end HomDescent.Examples.Nonclosed
