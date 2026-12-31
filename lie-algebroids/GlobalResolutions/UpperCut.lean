module

public import GlobalResolutions.UpperChange

@[expose] public section

/-!
# The integral over all cuts of a fixed word

The cut after k samples leaves N−k samples on the back. Similarly the
fixed height j leaves j free heights in front and m−j in back. Reindexing
by these two length equalities introduces no permutation of coordinates.
-/

open Set MeasureTheory

noncomputable section

namespace GlobalResolutions.Kernel.Upper

variable {N m l r a b : ℕ} {c : ℝ} {E : Type*} [NormedAddCommGroup E]

theorem split_length {n : ℕ} (k : Fin (n + 1)) : k.val + (n - k.val) = n :=
  Nat.add_sub_of_le (Fin.le_last k)

/-- Use the original numbers of time and height coordinates. -/
def chartOfEq (hn : l + r = N) (hm : a + b = m) (c : ℝ)
    (w : (Times l × Times a) × (Times r × Times b)) : Times N × Times m :=
  let v := chart l r a b c w
  (v.1 ∘ Fin.cast hn.symm, v.2 ∘ Fin.cast hm.symm)

theorem integrableOn_part_of_eq (hn : l + r = N) (hm : a + b = m)
    (hc : c ∈ Ioo (0 : ℝ) 1) (g : Times N × Times m → E) :
    IntegrableOn g (part N m l c) ↔
      Integrable (g ∘ chartOfEq hn hm c) ((measure l a).prod (measure r b)) := by
  subst N m
  exact integrableOn_part_iff l r a b hc g

variable [NormedSpace ℝ E]

theorem integral_part_of_eq (hn : l + r = N) (hm : a + b = m)
    (hc : c ∈ Ioo (0 : ℝ) 1) (g : Times N × Times m → E) :
    (∫ w in part N m l c, g w) =
      weight l r c • ∫ v, g (chartOfEq hn hm c v) ∂(measure l a).prod (measure r b) := by
  subst N m
  exact integral_part l r a b hc g

/-- Weighted product integral at the specified time cut and height. -/
def cutIntegral (g : Times N × Times m → E) (j : Fin (m + 1)) (c : ℝ)
    (k : Fin (N + 1)) : E :=
  weight k.val (N - k.val) c •
    ∫ v, g (chartOfEq (split_length k) (split_length j) c v)
      ∂(measure k.val j.val).prod (measure (N - k.val) (m - j.val))

theorem cutIntegral_eq (g : Times N × Times m → E) (j : Fin (m + 1))
    (hc : c ∈ Ioo (0 : ℝ) 1) (k : Fin (N + 1)) :
    cutIntegral g j c k = ∫ w in part N m k.val c, g w :=
  (integral_part_of_eq (split_length k) (split_length j) hc g).symm

/-- Split an integral over ordered times into N+1 ordinary product integrals. -/
theorem integral_eq_sum_cuts {g : Times N × Times m → E} (hg : Integrable g (measure N m))
    (j : Fin (m + 1)) (hc : c ∈ Ioo (0 : ℝ) 1) :
    (∫ w, g w ∂measure N m) = ∑ k : Fin (N + 1), cutIntegral g j c k := by
  rw [integral_parts c hg]
  exact Finset.sum_congr rfl fun k _ => (cutIntegral_eq g j hc k).symm

end GlobalResolutions.Kernel.Upper
