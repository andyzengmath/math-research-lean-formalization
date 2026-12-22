module

public import GlobalResolutions.BarChangeCases
public import GlobalResolutions.BarOperation

@[expose] public section

/-!
# Normalized signs of the six input changes

The bare suspension weight of each morphism is its source rank times its
suspended degree. Replacing a fragment by a single morphism changes the
rank of each morphism to its left by one minus the number consumed.
Include the common minus sign of the input sum after unsuspending.
-/

namespace GlobalResolutions.Kernel.Bar.Change

variable {k b : ℕ} (m : Fin k → ℤ)

private def lower (a : ℕ) : ℤ :=
  ∑ i : Fin k with i.val < a, (i.val : ℤ) * (m i - 1)

private def upper (a : ℕ) : ℤ :=
  ∑ i : Fin k with a ≤ i.val, (i.val : ℤ) * (m i - 1)

private theorem split_weights (a : ℕ) : bare m = lower m a + upper m a := by
  symm
  simpa [lower, upper, bare, not_lt] using
    Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k => i.val < a)
      (fun i => (i.val : ℤ) * (m i - 1))

private theorem upper_step (a : Fin k) :
    upper m a.val = (a.val : ℤ) * (m a - 1) + upper m (1 + a.val) := by
  have h : (Finset.univ.filter fun i : Fin k => a.val ≤ i.val) =
      insert a (Finset.univ.filter fun i => 1 + a.val ≤ i.val) := by
    ext i
    simp [Fin.ext_iff]
    omega
  unfold upper
  rw [h, Finset.sum_insert (by simp)]

/-- Morphisms to the right of the marked slot keep their old ranks. -/
private theorem lower_degrees (c : Change k b) (v : ℤ) :
    lower (c.degrees m v) c.2.val = lower m c.2.val := by
  have ht := c.1.total
  have ha : c.arity = c.1.remaining + 1 := rfl
  unfold lower
  refine Finset.sum_bij (fun i hi => ⟨i.val, by
    have := (Finset.mem_filter.mp hi).2
    omega⟩) ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  · intro i _ j _ h
    exact Fin.ext (congrArg (@Fin.val k) h)
  · intro i hi
    have h := (Finset.mem_filter.mp hi).2
    exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
  · intro i hi
    have h := (Finset.mem_filter.mp hi).2
    have hn : i ≠ c.2 := by omega
    simp [degrees, Pattern.degrees, Pattern.replace, origin, hn, oldMorphism, h, inputDegree]

/-- Morphisms to the left of the marked slot shift by one minus the number consumed. -/
private theorem upper_degrees (c : Change k b) (v : ℤ) :
    upper (c.degrees m v) (1 + c.2.val) =
      upper m (c.1.flags.count true + c.2.val) +
        (1 - (c.1.flags.count true : ℤ)) * c.before m := by
  have ht := c.1.total
  have ha : c.arity = c.1.remaining + 1 := rfl
  unfold upper before beforeDegree
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_bij (fun i hi => ⟨i.val - 1 + c.1.flags.count true, by
    have := (Finset.mem_filter.mp hi).2
    omega⟩) ?_ ?_ ?_ ?_
  · intro i hi
    have := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
  · intro i hi j hj h
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    have he := congrArg Fin.val h
    dsimp only at he
    omega
  · intro i hi
    have h := (Finset.mem_filter.mp hi).2
    refine ⟨⟨i.val - c.1.flags.count true + 1, by omega⟩, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
    · apply Fin.ext
      dsimp only
      omega
  · intro i hi
    have h := (Finset.mem_filter.mp hi).2
    have hn : i ≠ c.2 := by omega
    have hl : ¬ i.val < c.2.val := by omega
    rw [← add_mul]
    simp only [degrees, Pattern.degrees, Pattern.replace, origin, dite_eq_right hn, oldMorphism,
      ite_eq_right hl, Option.elim_some, inputDegree, Sum.elim_inr]
    congr 1
    omega

private theorem bare_degrees (c : Change k b) (v : ℤ) :
    bare (c.degrees m v) =
      lower m c.2.val + ((c.2.val : ℤ) * (v - 1) +
        (upper m (c.1.flags.count true + c.2.val) +
          (1 - (c.1.flags.count true : ℤ)) * c.before m)) := by
  have he : c.degrees m v c.2 = v := c.1.replace_at c.2 (inputDegree m) v
  rw [split_weights _ c.2.val, lower_degrees, upper_step _ c.2, he, upper_degrees]

private theorem bare_struct (a : Fin (k + 1)) :
    bare ((dStruct a).degrees m 2) = bare m + beforeDegree m a.val + a.val := by
  rw [bare_degrees, split_weights m a.val]
  change lower m a.val + ((a.val : ℤ) * (2 - 1) +
    (upper m (0 + a.val) + (1 - 0) * beforeDegree m (0 + a.val))) = _
  rw [Nat.zero_add]
  ring

private theorem bare_map (a : Fin k) :
    bare ((dMap a).degrees m (m a + 1)) = bare m + a.val := by
  rw [bare_degrees, split_weights m a.val, upper_step m a]
  change lower m a.val + ((a.val : ℤ) * (m a + 1 - 1) +
    (upper m (1 + a.val) + (1 - 1) * beforeDegree m (1 + a.val))) = _
  ring

private theorem bare_mapPair (a : Fin (k - 1)) :
    let i : Fin k := ⟨a.val, by omega⟩
    let j : Fin k := ⟨a.val + 1, by omega⟩
    bare ((mapPair (k := k) a).degrees m (m j + m i)) =
      bare m - beforeDegree m (2 + a.val) + a.val - (m j - 1) := by
  intro i j
  have h₁ : 1 + i.val = j.val := Nat.add_comm 1 a.val
  have h₂ : 1 + j.val = 2 + a.val := by dsimp [j]; omega
  rw [bare_degrees, split_weights m i.val, upper_step m i, h₁, upper_step m j, h₂]
  change lower m a.val + ((a.val : ℤ) * (m j + m i - 1) +
    (upper m (2 + a.val) + (1 - 2) * beforeDegree m (2 + a.val))) = _
  dsimp [i, j]
  ring

private theorem minus_sign {i j : ℤ} (h : (i + 1) % 2 = j % 2) :
    -((-1 : ℝ) ^ i) = (-1 : ℝ) ^ j := by
  have e : (-1 : ℝ) ^ (i + 1) = -((-1 : ℝ) ^ i) := by
    rw [zpow_add₀ (by simp : (-1 : ℝ) ≠ 0), zpow_one, mul_neg_one]
  rw [← e]
  simp only [neg_one_zpow_eq_ite, Int.even_iff, h]

private theorem unary_sign (c : Change k 0) :
    Operation.unary.sign m c =
      bare m + c.before m + 1 + bare (c.degrees m (inputDegree m (c.operand 0) + 1)) := rfl

private theorem binary_sign (c : Change k 1) :
    Operation.binary.sign m c =
      bare m + c.before m + inputDegree m (c.operand 0) +
        bare (c.degrees m (inputDegree m (c.operand 0) + inputDegree m (c.operand 1))) := rfl

/-- Normalized exponent for a differential in a structure block. -/
theorem dStruct_sign (a : Fin (k + 1)) :
    -((-1 : ℝ) ^ Operation.unary.sign m (dStruct a)) = (-1 : ℝ) ^ (a.val : ℤ) := by
  apply minus_sign
  simp only [unary_sign, dStruct_operand, inputDegree, Sum.elim_inl]
  rw [show (1 : ℤ) + 1 = 2 from rfl, bare_struct]
  change (bare m + beforeDegree m (0 + a.val) + 1 + _ + 1) % 2 = _
  rw [Nat.zero_add]
  omega

/-- A structure pair and the differential at that object have the same sign. -/
theorem structPair_sign (a : Fin (k + 1)) :
    -((-1 : ℝ) ^ Operation.binary.sign m (structPair a)) = (-1 : ℝ) ^ (a.val : ℤ) := by
  have h := dStruct_sign m a
  simp only [unary_sign, binary_sign, dStruct_operand, structPair_operand_zero,
    structPair_operand_one, inputDegree, Sum.elim_inl] at h ⊢
  exact h

/-- The differential of a morphism sees the suspended prefix above its target. -/
theorem dMap_sign (a : Fin k) :
    -((-1 : ℝ) ^ Operation.unary.sign m (dMap a)) =
      (-1 : ℝ) ^ (beforeDegree m (1 + a.val) + a.val) := by
  apply minus_sign
  simp only [unary_sign, dMap_operand, inputDegree, Sum.elim_inr]
  rw [bare_map]
  change (bare m + beforeDegree m (1 + a.val) + 1 + _ + 1) % 2 = _
  omega

/-- A target structure form multiplying on the left keeps the differential sign. -/
theorem leftStruct_sign (a : Fin k) :
    -((-1 : ℝ) ^ Operation.binary.sign m (leftStruct a)) =
      (-1 : ℝ) ^ (beforeDegree m (1 + a.val) + a.val) := by
  have h := dMap_sign m a
  simp only [unary_sign, binary_sign, dMap_operand, leftStruct_operand_zero,
    leftStruct_operand_one, inputDegree, Sum.elim_inl, Sum.elim_inr] at h ⊢
  rw [add_comm (1 : ℤ) (m a)]
  exact h

/-- The source term includes the right multiplication sign in the Hom differential. -/
theorem rightStruct_sign (a : Fin k) :
    -((-1 : ℝ) ^ Operation.binary.sign m (rightStruct a)) =
      (-1 : ℝ) ^ (beforeDegree m (1 + a.val) + a.val + 1 + m a) := by
  apply minus_sign
  simp only [binary_sign,
    rightStruct_operand_zero, rightStruct_operand_one, inputDegree, Sum.elim_inl, Sum.elim_inr]
  change (bare m + beforeDegree m (1 + a.val) + m a +
    bare ((dMap a).degrees m (m a + 1)) + 1) % 2 = _
  rw [bare_map]
  omega

/-- Composing adjacent morphisms leaves only the rank of the new morphism. -/
theorem mapPair_sign (a : Fin (k - 1)) :
    -((-1 : ℝ) ^ Operation.binary.sign m (mapPair (k := k) a)) = (-1 : ℝ) ^ (a.val : ℤ) := by
  apply minus_sign
  simp only [binary_sign,
    mapPair_operand_zero, mapPair_operand_one, inputDegree, Sum.elim_inr]
  rw [bare_mapPair m a]
  change (bare m + beforeDegree m (2 + a.val) + _ + _ + 1) % 2 = _
  omega

end GlobalResolutions.Kernel.Bar.Change
