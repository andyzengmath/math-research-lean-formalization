module

public import HomDescent.ScaleBlocks
public import HomDescent.ShiftedAlgebra

/-!
# Lifted products on the coefficient completions

A product can be taken at a level as soon as both input seminorms
control the output seminorm. Construct it directly there by bilinear
extension. The transition and projection formulas follow on the two
dense coefficient images and then on all pairs of vectors.
-/

@[expose] public section

noncomputable section
namespace HomDescent

/-- Closed predicates on two completions may be tested on their smooth images. -/
theorem DenseReading.induction₂ {A B : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] (P : DenseReading A) (Q : DenseReading B)
    {p : P.E → Q.E → Prop} (x : P.E) (y : Q.E)
    (closed : IsClosed {z : P.E × Q.E | p z.1 z.2})
    (h : ∀ a b, p (P.read a) (Q.read b)) : p x y := by
  refine P.dense.induction_on x (closed.preimage (.prodMk_left y)) fun a ↦ ?_
  exact Q.dense.induction_on y (closed.preimage (.prodMk_right (P.read a))) (h a)

namespace FormScale

variable {A : Type*} [Ring A] [Algebra ℂ A] [TopologicalSpace A]
  {D : Curved.Coefficients A} {b N : ℕ} (F : FormScale D b N)

/-- Place a coefficient in the q-th axis, first restricting it if necessary. -/
def insert (n q r : ℕ) (h : F.index n q ≤ r) : (F.fiber q r).E →L[ℂ] F.V n :=
  (F.fiber q r).extend ((F.read n).comp (F.part q).toLinearMap) ⟨1, fun x ↦ by
    change ‖F.read n (F.part q x)‖ ≤ _
    rw [one_mul, F.norm_read_grade n (F.mem q x), F.fiber_norm]
    exact F.mono q h _⟩

theorem insert_read (n q r : ℕ) (h : F.index n q ≤ r) (a : A) :
    F.insert n q r h ((F.fiber q r).read a) = F.read n (F.part q a) := by
  unfold insert
  rw [DenseReading.extend_read]
  rfl

theorem insert_grade (n q r : ℕ) (h : F.index n q ≤ r) (x : (F.fiber q r).E) :
    F.insert n q r h x ∈ F.grade n q := by
  refine (F.fiber q r).dense.induction_on x
    ((F.grade_closed n q).preimage (F.insert n q r h).continuous) fun a ↦ ?_
  rw [F.insert_read]
  exact F.grade_read n _ _ (F.mem q a)

theorem insert_entry (n : ℕ) (i : Fin (N + 1)) (x : (F.fiber i.val (F.index n i.val)).E) :
    F.insert n i.val _ le_rfl x = Pi.single i x := by
  refine (F.fiber i.val (F.index n i.val)).dense.induction_on x
    (isClosed_eq (F.insert n i.val _ le_rfl).continuous
      (ContinuousLinearMap.single ℂ
        (fun j : Fin (N + 1) ↦ (F.fiber j.val (F.index n j.val)).E) i).continuous) fun a ↦ ?_
  funext j
  rw [F.insert_read, F.read_part]
  by_cases hj : j = i
  · subst j
    rw [ite_eq_left rfl, Pi.single_eq_same, F.read_apply]
  · rw [ite_eq_right (fun h ↦ hj (Fin.ext h)), Pi.single_eq_of_ne hj]

def productMap (n i j : ℕ) : A →ₗ[ℂ] A →ₗ[ℂ] F.V n :=
  ((((LinearMap.mul ℂ A).comp (F.part i).toLinearMap).flip.comp
    (F.part j).toLinearMap).flip).compr₂ (F.read n)

namespace AlgebraBounds

variable {F} (B : F.AlgebraBounds)
  (n i j r s : ℕ)
  (available : i + j ≤ N → F.index n (i + j) ≤ r ∧ F.index n (i + j) ≤ s)

include B available in
theorem projected_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x y, ‖F.productMap n i j x y‖ ≤
      M * ‖(F.fiber i r).read x‖ * ‖(F.fiber j s).read y‖ := by
  obtain ⟨M, hM, h⟩ := B.piece_bound n i j r s available
  refine ⟨M, hM, fun x y ↦ ?_⟩
  rw [F.fiber_norm, F.fiber_norm]
  exact h _ _ (F.mem i x) (F.mem j y)

/-- The genuine bilinear map into the higher level, in the indicated order. -/
def lifted : (F.fiber i r).E →L[ℂ] (F.fiber j s).E →L[ℂ] F.V n :=
  (F.fiber i r).bilinear (F.fiber j s) (F.productMap n i j)
    (B.projected_bound n i j r s available)

theorem lifted_read (a c : A) :
    B.lifted n i j r s available ((F.fiber i r).read a) ((F.fiber j s).read c) =
      F.read n (F.part i a * F.part j c) :=
  (F.fiber i r).bilinear_read (F.fiber j s) (F.productMap n i j)
    (B.projected_bound n i j r s available) a c

theorem lifted_grade (x : (F.fiber i r).E) (y : (F.fiber j s).E) :
    B.lifted n i j r s available x y ∈ F.grade n (↑(i + j) : ℤ) := by
  refine (F.fiber i r).induction₂ (F.fiber j s)
    (p := fun a c ↦ B.lifted n i j r s available a c ∈ F.grade n (↑(i + j) : ℤ)) x y
    ((F.grade_closed _ _).preimage
      (((B.lifted n i j r s available).continuous.comp continuous_fst).clm_apply
        continuous_snd)) fun a c ↦ ?_
  rw [B.lifted_read, Nat.cast_add]
  exact F.grade_read n _ _ (D.mul_grade (F.mem i a) (F.mem j c))

theorem lifted_zero (h : N < i + j) (x : (F.fiber i r).E) (y : (F.fiber j s).E) :
    B.lifted n i j r s available x y = 0 := by
  have z := B.lifted_grade n i j r s available x y
  rw [F.grade_outside _ _ (Or.inr (by omega)), Submodule.mem_bot] at z
  exact z

/-- Restricting a lifted product and restricting both inputs agree for every
common change of indices. -/
theorem lifted_compat {n' r' s' : ℕ} (hn : n' ≤ n) (hr : r' ≤ r) (hs : s' ≤ s)
    (lower : i + j ≤ N → F.index n' (i + j) ≤ r' ∧ F.index n' (i + j) ≤ s')
    (x : (F.fiber i r).E) (y : (F.fiber j s).E) :
    F.down hn (B.lifted n i j r s available x y) =
      B.lifted n' i j r' s' lower (F.restrict i hr x) (F.restrict j hs y) := by
  refine (F.fiber i r).induction₂ (F.fiber j s)
    (p := fun a c ↦ F.down hn (B.lifted n i j r s available a c) =
      B.lifted n' i j r' s' lower (F.restrict i hr a) (F.restrict j hs c)) x y ?_ fun a c ↦ ?_
  · exact isClosed_eq
      ((F.down hn).continuous.comp
        (((B.lifted n i j r s available).continuous.comp continuous_fst).clm_apply
          continuous_snd))
      (((B.lifted n' i j r' s' lower).continuous.comp
        ((F.restrict i hr).continuous.comp continuous_fst)).clm_apply
          ((F.restrict j hs).continuous.comp continuous_snd))
  · rw [B.lifted_read, F.down_read, F.restrict_read, F.restrict_read, B.lifted_read]

/-- Projecting to a level admitting both factors gives its ordinary product. -/
theorem lifted_drop {m : ℕ} (hm : m ≤ n) (hr : F.index m i ≤ r) (hs : F.index m j ≤ s)
    (x : (F.fiber i r).E) (y : (F.fiber j s).E) :
    F.down hm (B.lifted n i j r s available x y) =
      B.mul m (F.insert m i r hr x) (F.insert m j s hs y) := by
  refine (F.fiber i r).induction₂ (F.fiber j s)
    (p := fun a c ↦ F.down hm (B.lifted n i j r s available a c) =
      B.mul m (F.insert m i r hr a) (F.insert m j s hs c)) x y ?_ fun a c ↦ ?_
  · exact isClosed_eq
      ((F.down hm).continuous.comp
        (((B.lifted n i j r s available).continuous.comp continuous_fst).clm_apply
          continuous_snd))
      (((B.mul m).continuous.comp ((F.insert m i r hr).continuous.comp continuous_fst)).clm_apply
        ((F.insert m j s hs).continuous.comp continuous_snd))
  · rw [B.lifted_read, F.down_read, F.insert_read, F.insert_read, B.mul_read]

end AlgebraBounds
end FormScale
end HomDescent
