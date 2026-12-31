module

public import GlobalResolutions.ScalarSliceProduct
public import GlobalResolutions.ScalarSliceCommute
public import GlobalResolutions.BarConstantForm
public import GlobalResolutions.BarCutExponent
public import GlobalResolutions.BalancedModule

@[expose] public section

/-!
# The graded commutative real algebra

The unit is the constant zero-form with value one. Associativity on
inhomogeneous forms follows by decomposition of the first two inputs.
-/

noncomputable section

namespace GlobalResolutions.Kernel.Bar.ScalarSlice

variable {E : Type*} {p : ℕ} {x : E}

theorem smooth_constant (x : E) (p : ℕ) (c : ℝ) :
    SmoothSliceAt (constantForm E p c) x := by
  intro d t _
  refine ⟨Set.univ, fun z => constantForm E p c d (x, z), isOpen_univ, Set.mem_univ t, ?_,
    fun _ _ => rfl⟩
  cases d using Fin.cases with
  | zero => exact contDiffOn_const
  | succ d => exact contDiffOn_const

theorem pure_constant (x : E) (p : ℕ) (c : ℝ) :
    PureAt x 0 (constantForm E p c) := by
  intro d hd t ht
  exact constantForm_zeroFormAt c x d (by rintro rfl; simp at hd) t ht

instance instOne : One (Space x p) := ⟨ofForm (smooth_constant x p 1)⟩

theorem one_mem (x : E) (p : ℕ) : (1 : Space x p) ∈ part x p 0 :=
  (ofForm_mem (smooth_constant x p 1)).mpr (pure_constant x p 1)

theorem distribute_left (a b c : Space x p) : a * (b + c) = a * b + a * c :=
  map_add (multiply x p a) _ _

theorem distribute_right (a b c : Space x p) : (a + b) * c = a * c + b * c :=
  map_add ((multiply x p).flip c) _ _

theorem associative (a b c : Space x p) : a * b * c = a * (b * c) := by
  induction a using (grade x p).induction with
  | add a b ha hb => rw [distribute_right, distribute_right, ha, hb, distribute_right]
  | hom i a ha =>
    induction b using (grade x p).induction with
    | add b d hb hd =>
      rw [distribute_left, distribute_right, hb, hd, distribute_right, distribute_left]
    | hom j b hb =>
      obtain ⟨U, hu, rfl⟩ := exists_rep a
      obtain ⟨V, hv, rfl⟩ := exists_rep b
      obtain ⟨W, hw, rfl⟩ := exists_rep c
      have hi := (ofForm_mem hu).mp ha
      have hj := (ofForm_mem hv).mp hb
      rw [mul_ofForm hu hv hi, mul_ofForm _ hw (pure_product hi hj),
        mul_ofForm hv hw hj, mul_ofForm hu _ hi]
      exact ofForm_congr (Projected.product_assoc i j U V W).symm

instance instRing : Ring (Space x p) where
  mul_assoc := associative
  zero_mul a := map_zero ((multiply x p).flip a)
  mul_zero a := map_zero (multiply x p a)
  left_distrib := distribute_left
  right_distrib := distribute_right
  one_mul a := by
    obtain ⟨U, hu, rfl⟩ := exists_rep a
    change ofForm (smooth_constant x p 1) * _ = _
    rw [mul_ofForm _ hu (pure_constant x p 1)]
    refine ofForm_congr ?_
    funext d y
    exact ContinuousAlternatingMap.ext fun v => (constantForm_product _ _ d y v).trans (one_mul _)
  mul_one a := by
    induction a using (grade x p).induction with
    | add a b ha hb => rw [distribute_right, ha, hb]
    | hom i a ha =>
      obtain ⟨U, hu, rfl⟩ := exists_rep a
      change _ * ofForm (smooth_constant x p 1) = _
      rw [mul_ofForm hu _ ((ofForm_mem hu).mp ha)]
      refine ofForm_congr ?_
      funext d y
      exact ContinuousAlternatingMap.ext fun v =>
        (product_constantForm _ _ d y v i).trans (mul_one _)

instance instAlgebra : Algebra ℝ (Space x p) :=
  Algebra.ofModule (fun r a b => map_smul ((multiply x p).flip b) r a)
    (fun r a b => map_smul (multiply x p a) r b)

def ringGrade (x : E) (p : ℕ) : Balanced.RingGrade (Space x p) where
  grade := grade x p
  one_mem := one_mem x p
  mul_mem := mul_mem

theorem gradedComm (x : E) (p : ℕ) : (ringGrade x p).GradedComm := by
  intro i j a b ha hb
  obtain ⟨U, hu, rfl⟩ := exists_rep a
  obtain ⟨V, hv, rfl⟩ := exists_rep b
  have hi := (ofForm_mem hu).mp ha
  have hj := (ofForm_mem hv).mp hb
  rw [mul_ofForm hu hv hi, mul_ofForm hv hu hj, koszul_smul_real, ← ofForm_smul]
  exact (ofForm_eq_iff _ _).mpr (product_comm hi hj)

end GlobalResolutions.Kernel.Bar.ScalarSlice
