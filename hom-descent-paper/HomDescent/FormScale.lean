module

public import HomDescent.DenseReading
public import HomDescent.Double
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Topology.DenseEmbedding

/-!
# Shifted completions of the homogeneous coefficients

The projections split the finite grading on the smooth algebra. A seminorm
on a single grade is evaluated after that projection. This also realizes its
completion by a map on the total algebra, even with a nontrivial kernel.
-/

@[expose] public section

noncomputable section
namespace HomDescent

universe u
variable {A : Type u} [Ring A] [Algebra ℂ A] [TopologicalSpace A]

/-- Defining seminorms on the graded pieces, pulled back to the smooth algebra.
Only their values on the corresponding homogeneous subspaces are used. -/
structure FormScale (D : Curved.Coefficients A) (b N : ℕ) where
  part : ℕ → A →L[ℂ] A
  mem : ∀ (q : ℕ) x, part q x ∈ D.grade q
  pure : ∀ (q : ℕ) i a, a ∈ D.grade i → part q a = if (q : ℤ) = i then a else 0
  outside : ∀ i, i < 0 ∨ (N : ℤ) < i → D.grade i = ⊥
  p : ℕ → ℕ → Seminorm ℂ A
  mono : ∀ q, Monotone (p q)
  cont : ∀ q r, Continuous (p q r)

namespace FormScale

variable {D : Curved.Coefficients A} {b N : ℕ} (F : FormScale D b N)

/-- The unshifted completion of the degree-q seminorm quotient at index r. -/
def fiber (q r : ℕ) : DenseReading A :=
  DenseReading.ofSeminorm ((F.p q r).comp (F.part q).toLinearMap)

theorem fiber_norm (q r : ℕ) (a : A) :
    ‖(F.fiber q r).read a‖ = F.p q r (F.part q a) :=
  DenseReading.norm_read _ _

theorem fiber_part (q r k : ℕ) (a : A) :
    (F.fiber q r).read (F.part k a) = if q = k then (F.fiber q r).read a else 0 := by
  split
  · rename_i e
    subst k
    rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero, F.fiber_norm, map_sub,
      F.pure _ _ _ (F.mem q a), ite_eq_left rfl, sub_self, map_zero]
  · rename_i h
    rw [← norm_eq_zero, F.fiber_norm, F.pure _ _ _ (F.mem k a), ite_eq_right (by omega), map_zero]

theorem fiber_read_grade {i : ℤ} {a : A} (ha : a ∈ D.grade i) (q r : ℕ)
    (hi : (q : ℤ) ≠ i) : (F.fiber q r).read a = 0 := by
  rw [← norm_eq_zero, F.fiber_norm, F.pure _ _ _ ha, ite_eq_right hi, map_zero]

theorem sum_parts (a : A) : ∑ i : Fin (N + 1), F.part i.val a = a := by
  have ha : a ∈ ⨆ i, D.grade i := by rw [D.spans]; exact Submodule.mem_top
  refine Submodule.iSup_induction D.grade
    (motive := fun x ↦ ∑ i : Fin (N + 1), F.part i.val x = x) ha ?_ ?_ ?_
  · intro k x hx
    by_cases hk : k < 0 ∨ (N : ℤ) < k
    · rw [F.outside k hk, Submodule.mem_bot] at hx
      simp only [hx, map_zero, Finset.sum_const_zero]
    let i : Fin (N + 1) := ⟨k.toNat, by omega⟩
    have hi : (i.val : ℤ) = k := Int.toNat_of_nonneg (by omega)
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _), F.pure _ _ _ hx, ite_eq_left hi]
    intro j _ hj
    rw [F.pure _ _ _ hx, ite_eq_right (by intro h; apply hj; exact Fin.ext (by omega))]
  · simp only [map_zero, Finset.sum_const_zero]
  · intro x y hx hy
    simp only [map_add, Finset.sum_add_distrib, hx, hy]

/-- Relative level n corresponds to absolute level b + N + n. -/
def index (_ : FormScale D b N) (n q : ℕ) := b + (N - q) + n

theorem base_le (n q) : b ≤ F.index n q := by unfold index; omega

theorem index_eq (n q) (h : q ≤ N) : F.index n q = b + N + n - q := by
  unfold index
  omega

theorem gain (n q k) (h : q + k ≤ N) :
    F.index (n + k) (q + k) = F.index n q := by
  unfold index
  omega

/-- The finite product of separated completions with the maximum norm. -/
abbrev V (n : ℕ) := (i : Fin (N + 1)) → (F.fiber i.val (F.index n i.val)).E

def read (n : ℕ) : A →ₗ[ℂ] F.V n :=
  LinearMap.pi fun i : Fin (N + 1) ↦ (F.fiber i.val (F.index n i.val)).read

theorem read_apply (n : ℕ) (x : A) (i : Fin (N + 1)) :
    F.read n x i = (F.fiber i.val (F.index n i.val)).read x := rfl

theorem read_part (n k : ℕ) (x : A) (i : Fin (N + 1)) :
    F.read n (F.part k x) i = if i.val = k then F.read n x i else 0 :=
  F.fiber_part _ _ _ _

/-- Elements approximating different coordinates can be chosen independently. -/
theorem dense (n : ℕ) : DenseRange (F.read n) := by
  let maps := fun i : Fin (N + 1) ↦ ⇑(F.fiber i.val (F.index n i.val)).read
  have hd : DenseRange (Pi.map maps) :=
    DenseRange.piMap fun i ↦ (F.fiber i.val (F.index n i.val)).dense
  exact Dense.mono (by
    rintro _ ⟨x, rfl⟩
    refine ⟨∑ i, F.part i.val (x i), ?_⟩
    funext j
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · rw [F.read_part, ite_eq_left rfl]
      rfl
    · intro i _ hij
      rw [F.read_part, ite_eq_right (fun h ↦ hij (Fin.ext h.symm))]) hd

def total (n : ℕ) : DenseReading A where
  E := F.V n
  read := F.read n
  dense := F.dense n

variable [IsTopologicalAddGroup A] in
/-- The smooth projection is continuous for the original topology. -/
def proj (n : ℕ) : A →L[ℂ] F.V n := by
  refine ⟨F.read n, continuous_pi fun i ↦ continuous_iff_continuousAt.mpr fun x ↦ ?_⟩
  change ContinuousAt (F.fiber i.val (F.index n i.val)).read x
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  simp only [dist_eq_norm, ← map_sub, F.fiber_norm]
  let q := i.val
  have hc : Continuous fun a ↦ F.p q (F.index n q) (F.part q (a - x)) :=
    (F.cont q _).comp ((F.part q).continuous.comp (continuous_id.sub continuous_const))
  exact hc.tendsto' x 0 (by simp)

theorem norm_read_grade (n : ℕ) {q : ℕ} {a : A} (ha : a ∈ D.grade q) :
    ‖F.read n a‖ = F.p q (F.index n q) a := by
  by_cases h : q ≤ N
  · let i : Fin (N + 1) := ⟨q, by omega⟩
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg (apply_nonneg _ _)).mpr fun j ↦ ?_
      rw [F.read_apply, F.fiber_norm, F.pure _ _ _ ha]
      by_cases eq : j.val = q
      · rw [eq, ite_eq_left rfl]
      · rw [ite_eq_right (by omega), map_zero]
        exact apply_nonneg _ _
    · have he := norm_le_pi_norm (F.read n a) i
      rw [F.read_apply, F.fiber_norm, F.pure _ _ _ ha, ite_eq_left rfl] at he
      exact he
  · rw [F.outside _ (Or.inr (by omega)), Submodule.mem_bot] at ha
    rw [ha, map_zero, norm_zero, map_zero]

theorem part_le (n q : ℕ) (x : A) : ‖F.read n (F.part q x)‖ ≤ ‖F.read n x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
  rw [F.read_part]
  split
  · exact norm_le_pi_norm _ _
  · rw [norm_zero]
    exact norm_nonneg _

theorem norm_mono {m n : ℕ} (h : n ≤ m) (x : A) : ‖F.read n x‖ ≤ ‖F.read m x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
  apply le_trans _ (norm_le_pi_norm (F.read m x) i)
  rw [F.read_apply, F.read_apply, F.fiber_norm, F.fiber_norm]
  exact F.mono _ (Nat.add_le_add_left h _) _

end FormScale
end HomDescent
