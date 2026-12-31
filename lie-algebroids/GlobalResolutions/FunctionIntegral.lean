module

public import GlobalResolutions.FunctionLetters
public import GlobalResolutions.BarMarkedTime
public import GlobalResolutions.TwistIntegrable

@[expose] public section

/-!
# The homogeneous integral and an inserted function

The evaluation on an ordered list uses the shuffle inversions alone.
All signs depending only on the degrees will be applied to the integral.
An inserted function uses two consecutive entries of the time list
padded by one on the left and zero on the right.
-/

open MeasureTheory
open GlobalResolutions.Kernel.Twist GlobalResolutions.Kernel.TimeShuffle

noncomputable section

namespace GlobalResolutions.Kernel.Bar.FunctionWord

variable {k n d : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- A list stores the same data as its indexed table, including length zero. -/
theorem on_ofFn {B C : Type*} (h : ∀ {m : ℕ}, (Fin m → B) → C) (v : Fin n → B) :
    h (List.ofFn v).get = h v := by
  have step (l : List B) (e : l.length = n) :
      h l.get = h (fun j => l.get (Fin.cast e.symm j)) := by
    subst n
    rfl
  rw [step _ List.length_ofFn]
  simp only [List.get_ofFn, Fin.cast_cast, Fin.cast_refl, id_eq]

def rawFin (v : Fin n → Letter E A d) (x : E) : A :=
  ∫ w, Raw.topValue (q := fun j => (v j).2.1.val)
    (fun j => (v j).2.2 (v j).2.1) 0 x w ∂measure n d

def raw (w : List (Letter E A d)) : E → A := rawFin w.get

theorem raw_ofFn (v : Fin n → Letter E A d) : raw (List.ofFn v) = rawFin v :=
  on_ofFn (fun u => rawFin u) v

theorem weight_factor {q : Fin n → ℕ} (b : ℕ) (e : Raw.Assignment q d) :
    Raw.shuffleWeight b e = (-1 : ℝ) ^ b * Raw.shuffleWeight 0 e := by
  unfold Raw.shuffleWeight
  split <;> simp [pow_add]

theorem top_factor {q : Fin n → ℕ} (f : ∀ j, Raw.Coefficient E A d (q j))
    (b : ℕ) (x : E) (w : Times n × Times d) :
    Raw.topValue f b x w = (-1 : ℝ) ^ b • Raw.topValue f 0 x w := by
  classical
  rw [Raw.topValue, Raw.topValue, Finset.smul_sum]
  exact Finset.sum_congr rfl fun e _ => by rw [weight_factor b, mul_smul]

theorem top_zero_integrable [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {x : E}
    (v : Fin n → Letter E A d) (hv : ∀ i, SmoothForms P (v i).2.2) (hx : x ∈ P) :
    Integrable (Raw.topValue (q := fun j => (v j).2.1.val)
      (fun j => (v j).2.2 (v j).2.1) 0 x) (measure n d) := by
  let b := ∑ i, (v i).2.1.val
  let F : Components (Fin n) E A d := fun i => (v i).2.2
  have hf : LocalCoefficients (r := fun a : Fin n × Fin (d + 1) => a.2.val)
      P (positiveForm F) := fun a => hv a.1 a.2.succ
  have h := rawTerm_integrable F hf id (fun j => (v j).2.1) hx
  have hh := h.smul ((-1 : ℝ) ^ b)
  refine hh.congr (Filter.Eventually.of_forall fun w => ?_)
  change (-1 : ℝ) ^ b • Raw.topValue (q := fun j => (v j).2.1.val)
    (fun j => (v j).2.2 (v j).2.1) b x w = _
  rw [top_factor, smul_smul, ← mul_pow]
  simp only [neg_mul_neg, one_mul, one_pow, one_smul]

end GlobalResolutions.Kernel.Bar.FunctionWord
