module

public import GlobalResolutions.BarLabels
public import GlobalResolutions.BarVanishing

@[expose] public section

/-!
# A morphism of pure form degree zero

In positive simplex dimension a zero-form has no argument for its
own time. All other choices at the marked position vanish on the
closed parameter slice. Both facts hold before summing the insertions.
-/

open MeasureTheory
open GlobalResolutions.Kernel.Twist

namespace GlobalResolutions.Kernel.Bar

open TimeShuffle

variable {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {x : E}
    {p q d k N : ℕ}

/-- At the given parameter the only possible component is a function.
It need not be constant or vanish. -/
def ZeroFormAt (g : Forms E A p) (x : E) : Prop :=
  ∀ a, a ≠ 0 → ∀ t ∈ ordered p, g a (x, t) = 0

theorem ZeroFormAt.pull {g : Forms E A p} (h : ZeroFormAt g x) (e : Face p q) :
    ZeroFormAt (e.pull g) x := by
  intro a ha t ht
  ext v
  have hne : a.castLE (Nat.succ_le_succ e.dim_le) ≠ 0 := by
    intro he
    have he' := congrArg Fin.val he
    exact ha (Fin.ext he')
  rw [e.pull_apply, h _ hne _ (e.mapsTo_ordered ht)]
  rfl

/-- For any assignment and any word containing the marked letter, the
actual top coefficient is zero almost everywhere on the integration domain. -/
theorem topValue_zeroForm_ae {I : Type*} (f : Components I E A d) (l : Fin N → I)
    (i : Fin N) (h : ZeroFormAt (f (l i)) x) (a : Fin N → Fin (d + 2)) (b : ℕ) :
    ∀ᵐ t ∂measure N d, Raw.topValue (q := fun j => (a j).val)
      (fun j => f (l j) (a j)) b x t = 0 := by
  by_cases hi : a i = 0
  · exact (Raw.topValue_ae_zero (q := fun j => (a j).val) (fun j => f (l j) (a j))
      i (congrArg Fin.val hi) b).mono fun _ ht => ht x
  filter_upwards [ae_sampleTime_mem d i] with t ht
  refine Finset.sum_eq_zero fun e _ => ?_
  have hz : Raw.blockProduct (q := fun j => (a j).val)
      (fun j => f (l j) (a j)) e x t = 0 := by
    apply List.prod_eq_zero
    refine List.mem_ofFn.mpr ⟨i, ?_⟩
    have hu : f (l i) (a i) (x, slotPath d i t) = 0 :=
      h (a i) hi _ (theta_mem_ordered ht.1 ht.2)
    simp only [Raw.block, hu, zero_apply]
  rw [hz, smul_zero]

theorem rawTerm_zeroForm {I : Type*} (f : Components I E A d) (l : Fin N → I)
    (i : Fin N) (h : ZeroFormAt (f (l i)) x) (m : Fin N → ℤ) (χ : ℤ)
    (a : Fin N → Fin (d + 2)) : rawTerm f l m χ a x = 0 := by
  rw [rawTerm, integral_eq_zero_of_ae (topValue_zeroForm_ae f l i h a _), smul_zero, smul_zero]

variable (m : Fin k → ℤ) {f : Input k → Forms E A p}
    (i : Fin k) (h : ZeroFormAt (f (.inr i)) x) (hp : 0 < p)

include h hp

/-- This includes every insertion count, including the bare word. -/
theorem expanded_zeroForm (z : ExpansionIndex p k) : expanded m f z x = 0 := by
  cases p with
  | zero => omega
  | succ d =>
    obtain ⟨r, hr, _⟩ := unique_input z.1 i
    rw [expanded_succ, contribution]
    split
    · exact rawTerm_zeroForm f _ r (by rwa [hr]) _ _ _
    · rfl

theorem word_zeroForm (j : Counts k) : word m f j x = 0 := by
  rw [word_eq_sum]
  exact Finset.sum_eq_zero fun a _ => expanded_zeroForm m i h hp ⟨j, a⟩

theorem hasSum_zeroForm : HasSum (fun j => word m f j x) 0 := by
  simp_rw [word_zeroForm m i h hp]
  exact hasSum_zero

theorem series_zeroForm : series m f x = 0 :=
  (hasSum_zeroForm m i h hp).tsum_eq

end GlobalResolutions.Kernel.Bar
