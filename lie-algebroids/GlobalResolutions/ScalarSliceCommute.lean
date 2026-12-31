module

public import GlobalResolutions.ScalarSlice
public import GlobalResolutions.ScalarSliceWedge

@[expose] public section

/-!
# Graded commutativity on a scalar slice
-/

noncomputable section

namespace GlobalResolutions.Kernel.Bar.ScalarSlice

variable {E : Type*} {p : ℕ} {x : E} {i j : ℤ} {U V : Forms E ℝ p}

private def reverseSplit (c : Fin (p + 1)) :
    Equiv.Perm {s : Fin (p + 1) × Fin (p + 1) // s.1.val + s.2.val = c.val} :=
  (Equiv.prodComm _ _).subtypeEquiv fun s => by
    change s.1.val + s.2.val = c.val ↔ s.2.val + s.1.val = c.val
    rw [Nat.add_comm]

/-- The two internal coefficient signs are both +1 on the supported degrees.
The scalar wedge supplies the remaining interchange sign. -/
theorem product_comm (hu : PureAt x i U) (hv : PureAt x j V) :
    Projected.EqOnSlice x (product i U V) ((-1 : ℝ) ^ (i * j) • product j V U) := by
  intro c t ht
  apply ContinuousAlternatingMap.ext
  intro v
  rw [Pi.smul_apply, Pi.smul_apply, smul_apply, product_eval, product_eval, Finset.smul_sum]
  conv_rhs => rw [← Equiv.sum_comp (reverseSplit c)]
  refine Finset.sum_congr rfl ?_
  rintro ⟨⟨a, b⟩, h⟩ _
  rw [show reverseSplit c ⟨(a, b), h⟩ = ⟨(b, a), (Nat.add_comm b.val a.val).trans h⟩ from rfl]
  by_cases ha : (a.val : ℤ) = i
  · by_cases hb : (b.val : ℤ) = j
    · subst i
      subst j
      simp only [sub_self, zero_mul, zpow_zero, one_smul, ← Nat.cast_mul, zpow_natCast]
      simpa only [Fin.cast_cast] using
        wedge_comm (U a) (V b) (x, t) (fun k => v (Fin.cast h k))
    · simp [wedge_apply, hv b hb t ht]
  · simp [wedge_apply, hu a ha t ht]

end GlobalResolutions.Kernel.Bar.ScalarSlice
