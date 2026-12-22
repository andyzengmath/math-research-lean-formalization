module

public import GlobalResolutions.TwistDegrees
public import GlobalResolutions.TwistUnit

@[expose] public section

/-!
# Twisted kernel on vertices

The scalar kernel in simplex dimension zero evaluates exactly a unary
function. Reading the surviving slot of the block word gives the object
differential in arity zero and the zero-form part of the morphism in
arity one.
-/

open scoped ContDiff

noncomputable section

namespace GlobalResolutions.Kernel.Twist

variable {k : ℕ} {E A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- Vertex contribution of a fixed tuple of block lengths. -/
def vertexTerm (m : Fin k → ℤ) (g : Input k → E → A) (j : Fin (k + 1) → ℕ) (x : E) : A :=
  if h : (blocks j).length = 1 then
    (-1 : ℝ) ^ chi j m • g (input j ⟨0, by omega⟩) x
  else 0

/-- For an object the only surviving block is the one-letter word in A₀. -/
theorem vertexTerm_object (m : Fin 0 → ℤ) (g : Input 0 → E → A) (j : Fin 1 → ℕ) :
    vertexTerm m g j = if j = 1 then g (.inl 0) else 0 := by
  have unary : (blocks j).length = 1 ↔ j = 1 := by
    rw [length_blocks, Fin.sum_univ_one, zero_add]
    constructor
    · intro h
      funext i
      rw [Fin.eq_zero i]
      exact h
    · exact fun h => congrFun h 0
  funext x
  by_cases hj : j = 1
  · subst j
    have hχ : chi (k := 0) 1 m = 0 := by simp [chi]
    rw [vertexTerm, dite_eq_left (unary.mpr rfl), ite_eq_left rfl, hχ, zpow_zero, one_smul]
    rfl
  · rw [vertexTerm, dite_eq_right (mt unary.mp hj), ite_eq_right hj]
    rfl

/-- With one morphism the two surrounding blocks must both be empty,
so χ vanishes for every degree of the morphism. -/
theorem vertexTerm_unary (m : Fin 1 → ℤ) (g : Input 1 → E → A) (j : Fin 2 → ℕ) :
    vertexTerm m g j = if j = 0 then g (.inr 0) else 0 := by
  have unary : (blocks j).length = 1 ↔ j = 0 := by
    rw [length_blocks, show (1 + ∑ i, j i = 1) ↔ (∑ i, j i) = 0 by omega,
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
    simp [funext_iff]
  funext x
  by_cases hj : j = 0
  · subst j
    have hχ : chi (k := 1) 0 m = 0 := by simp [chi]
    rw [vertexTerm, dite_eq_left (unary.mpr rfl), ite_eq_left rfl, hχ, zpow_zero, one_smul]
    rfl
  · rw [vertexTerm, dite_eq_right (mt unary.mp hj), ite_eq_right hj]
    rfl

/-- At least two morphisms force every word to have length at least two. -/
theorem vertexTerm_higher (m : Fin k → ℤ) (g : Input k → E → A) (hk : 2 ≤ k) :
    vertexTerm m g = 0 := by
  funext j x
  have h : (blocks j).length ≠ 1 := by
    rw [length_blocks]
    omega
  rw [vertexTerm, dite_eq_right h]
  rfl

theorem hasSum_vertex_object (m : Fin 0 → ℤ) (g : Input 0 → E → A) (x : E) :
    HasSum (fun j => vertexTerm m g j x) (g (.inl 0) x) := by
  simp only [vertexTerm_object, ite_apply, Pi.zero_apply]
  exact hasSum_ite_eq _ _

theorem hasSum_vertex_unary (m : Fin 1 → ℤ) (g : Input 1 → E → A) (x : E) :
    HasSum (fun j => vertexTerm m g j x) (g (.inr 0) x) := by
  simp only [vertexTerm_unary, ite_apply, Pi.zero_apply]
  exact hasSum_ite_eq _ _

theorem hasSum_vertex_higher (m : Fin k → ℤ) (g : Input k → E → A) (hk : 2 ≤ k) (x : E) :
    HasSum (fun j => vertexTerm m g j x) 0 := by
  rw [vertexTerm_higher m g hk]
  exact hasSum_zero

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}

theorem normal_vertex_object (m : Fin 0 → ℤ) (g : Input 0 → E → A)
    (h : ContDiffOn ℝ ∞ (g (.inl 0)) P) :
    Normal P (vertexTerm m g) (g (.inl 0)) := by
  refine Normal.single 1 _ h ?_ ?_
  · rw [vertexTerm_object, ite_eq_left rfl]
  · intro j hj
    rw [vertexTerm_object, ite_eq_right hj]

theorem normal_vertex_unary (m : Fin 1 → ℤ) (g : Input 1 → E → A)
    (h : ContDiffOn ℝ ∞ (g (.inr 0)) P) :
    Normal P (vertexTerm m g) (g (.inr 0)) := by
  refine Normal.single 0 _ h ?_ ?_
  · rw [vertexTerm_unary, ite_eq_left rfl]
  · intro j hj
    rw [vertexTerm_unary, ite_eq_right hj]

theorem normal_vertex_higher (m : Fin k → ℤ) (g : Input k → E → A) (hk : 2 ≤ k) :
    Normal P (vertexTerm m g) 0 := by
  rw [vertexTerm_higher m g hk]
  exact Normal.zero

end GlobalResolutions.Kernel.Twist
