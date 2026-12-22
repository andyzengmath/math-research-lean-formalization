module

public import GlobalResolutions.BarChange

@[expose] public section

/-!
# Structure and morphism cases for a bar operation

At a fixed rank in the chain of objects a differential acts either on a
structure form or on a morphism. A merger has four possible patterns.
The rank counts the morphisms strictly to the right in the original word.
-/

namespace GlobalResolutions.Kernel.Bar.Change

variable {k : ℕ}

/-- Differentiate the structure form at object a. -/
def dStruct (a : Fin (k + 1)) : Change k 0 :=
  ⟨⟨![false], by simp⟩, a⟩

/-- Differentiate the morphism with source a. -/
def dMap (a : Fin k) : Change k 0 :=
  ⟨⟨![true], a.pos⟩, a.cast (Nat.sub_add_cancel a.pos).symm⟩

/-- Multiply two adjacent structure forms at a. -/
def structPair (a : Fin (k + 1)) : Change k 1 :=
  ⟨⟨![false, false], by simp⟩, a⟩

/-- Multiply a morphism by the target structure form on its left. -/
def leftStruct (a : Fin k) : Change k 1 :=
  ⟨⟨![false, true], a.pos⟩, a.cast (Nat.sub_add_cancel a.pos).symm⟩

/-- Multiply a morphism by the source structure form on its right. -/
def rightStruct (a : Fin k) : Change k 1 :=
  ⟨⟨![true, false], a.pos⟩, a.cast (Nat.sub_add_cancel a.pos).symm⟩

/-- Compose the two consecutive morphisms starting at a. -/
def mapPair (a : Fin (k - 1)) : Change k 1 :=
  ⟨⟨![true, true], Nat.lt_of_sub_pos a.pos⟩,
    ⟨a.val, by change a.val < k - 2 + 1; omega⟩⟩

@[simp] theorem dStruct_operand (a : Fin (k + 1)) : (dStruct a).operand 0 = .inl a :=
  congrArg Sum.inl (Fin.ext (Nat.zero_add _))

@[simp] theorem dMap_operand (a : Fin k) : (dMap a).operand 0 = .inr a :=
  congrArg Sum.inr (Fin.ext (Nat.zero_add _))

@[simp] theorem structPair_operand_zero (a : Fin (k + 1)) :
    (structPair a).operand 0 = .inl a :=
  congrArg Sum.inl (Fin.ext (Nat.zero_add _))

@[simp] theorem structPair_operand_one (a : Fin (k + 1)) :
    (structPair a).operand 1 = .inl a :=
  congrArg Sum.inl (Fin.ext (Nat.zero_add _))

@[simp] theorem leftStruct_operand_zero (a : Fin k) :
    (leftStruct a).operand 0 = .inl a.succ :=
  congrArg Sum.inl (Fin.ext (Nat.add_comm 1 a.val))

@[simp] theorem leftStruct_operand_one (a : Fin k) :
    (leftStruct a).operand 1 = .inr a :=
  congrArg Sum.inr (Fin.ext (Nat.zero_add _))

@[simp] theorem rightStruct_operand_zero (a : Fin k) :
    (rightStruct a).operand 0 = .inr a :=
  congrArg Sum.inr (Fin.ext (Nat.zero_add _))

@[simp] theorem rightStruct_operand_one (a : Fin k) :
    (rightStruct a).operand 1 = .inl a.castSucc :=
  congrArg Sum.inl (Fin.ext (Nat.zero_add _))

@[simp] theorem mapPair_operand_zero (a : Fin (k - 1)) :
    (mapPair (k := k) a).operand 0 = .inr ⟨a.val + 1, by omega⟩ :=
  congrArg Sum.inr (Fin.ext (Nat.add_comm 1 a.val))

@[simp] theorem mapPair_operand_one (a : Fin (k - 1)) :
    (mapPair (k := k) a).operand 1 = .inr ⟨a.val, by omega⟩ :=
  congrArg Sum.inr (Fin.ext (Nat.zero_add _))

/-- A pattern and the rank of the replacement specify a change uniquely. -/
private theorem ext {n : ℕ} {u v : Change k n} (hf : ∀ i, u.1.val i = v.1.val i)
    (hr : u.2.val = v.2.val) : u = v := by
  rcases u with ⟨s, a⟩
  rcases v with ⟨t, b⟩
  obtain rfl : s = t := Subtype.ext (funext hf)
  obtain rfl : a = b := Fin.ext hr
  rfl

private def unary (k : ℕ) : Fin (k + 1) ⊕ Fin k → Change k 0 :=
  Sum.elim dStruct dMap

private theorem unary_bijective (k : ℕ) : Function.Bijective (unary k) := by
  constructor
  · intro a b h
    have h₀ := congrArg (fun c => c.1.val 0) h
    have hr := congrArg (fun c => c.2.val) h
    rcases a with a | a <;> rcases b with b | b <;>
      simp [unary, dStruct, dMap] at h₀ hr ⊢ <;> exact Fin.ext hr
  · intro c
    have ht := c.1.total
    have hr := c.2.isLt
    cases h₀ : c.1.val 0 <;> simp [Pattern.flags, List.ofFn_succ, h₀] at ht
    · refine ⟨.inl ⟨c.2.val, by omega⟩, ext ?_ rfl⟩
      simp [Fin.forall_fin_one, unary, dStruct, h₀]
    · refine ⟨.inr ⟨c.2.val, by omega⟩, ext ?_ rfl⟩
      simp [Fin.forall_fin_one, unary, dMap, h₀]

private def binary (k : ℕ) :
    ((Fin (k + 1) ⊕ Fin k) ⊕ Fin k) ⊕ Fin (k - 1) → Change k 1 :=
  Sum.elim (Sum.elim (Sum.elim structPair leftStruct) rightStruct) mapPair

private theorem binary_bijective (k : ℕ) : Function.Bijective (binary k) := by
  constructor
  · intro a b h
    have h₀ := congrArg (fun c => c.1.val 0) h
    have h₁ := congrArg (fun c => c.1.val 1) h
    have hr := congrArg (fun c => c.2.val) h
    rcases a with ((a | a) | a) | a <;> rcases b with ((b | b) | b) | b <;>
      simp [binary, structPair, leftStruct, rightStruct, mapPair] at h₀ h₁ hr ⊢ <;>
      exact Fin.ext hr
  · intro c
    have ht := c.1.total
    have hr := c.2.isLt
    cases h₀ : c.1.val 0 <;> cases h₁ : c.1.val 1 <;>
      simp [Pattern.flags, List.ofFn_succ, h₀, h₁] at ht
    · refine ⟨.inl (.inl (.inl ⟨c.2.val, by omega⟩)), ext ?_ rfl⟩
      simp [Fin.forall_fin_two, binary, structPair, h₀, h₁]
    · refine ⟨.inl (.inl (.inr ⟨c.2.val, by omega⟩)), ext ?_ rfl⟩
      simp [Fin.forall_fin_two, binary, leftStruct, h₀, h₁]
    · refine ⟨.inl (.inr ⟨c.2.val, by omega⟩), ext ?_ rfl⟩
      simp [Fin.forall_fin_two, binary, rightStruct, h₀, h₁]
    · refine ⟨.inr ⟨c.2.val, by omega⟩, ext ?_ rfl⟩
      simp [Fin.forall_fin_two, binary, mapPair, h₀, h₁]

variable {V : Type*} [AddCommMonoid V]

/-- Each object and each morphism contributes one differential. -/
theorem sum_unary (F : Change k 0 → V) :
    ∑ c, F c = (∑ a, F (dStruct a)) + ∑ a, F (dMap a) := by
  rw [← Equiv.sum_comp (Equiv.ofBijective _ (unary_bijective k)) F, Fintype.sum_sum_type]
  rfl

/-- Separate the squared structure terms, the two neighbors of each morphism,
and the adjacent morphism products. For arities zero and one the last sum is empty. -/
theorem sum_binary (F : Change k 1 → V) :
    ∑ c, F c = (∑ a, F (structPair a)) + (∑ a, F (leftStruct a)) +
      (∑ a, F (rightStruct a)) + ∑ a, F (mapPair a) := by
  rw [← Equiv.sum_comp (Equiv.ofBijective _ (binary_bijective k)) F,
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rfl

end GlobalResolutions.Kernel.Bar.Change
