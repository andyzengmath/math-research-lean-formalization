module

public import GlobalResolutions.BarFaces
public import GlobalResolutions.BarProductGrading

@[expose] public section

/-!
# Matrix shifts on simplex faces

The affine pullback keeps the external parameter and the form degree
fixed. In dimension zero the only component carries the total degree.
-/

open GlobalResolutions.Kernel.Twist.Grading
open scoped Matrix.Norms.Operator

namespace GlobalResolutions.Kernel.Bar

variable {E n : Type*} [Fintype n] {p q k : ℕ}
    {obj : n → Fin (k + 1)} {grade : n → ℤ} {s m : ℤ} {x : E}

theorem HasShift.pull {f : Forms E (Matrix n n ℝ) p}
    (hf : HasShift obj grade s m f x) (e : Face p q) :
    HasShift obj grade s m (e.pull f) x := by
  intro a z hz v
  rw [Face.pull_apply]
  exact hf _ _ (e.mapsTo_ordered hz) _

theorem HasShift.at_zero {f : Forms E (Matrix n n ℝ) 0} (hf : HasShift obj grade s m f x) :
    f 0 (x, 0) ![] ∈ shift obj grade s m := by
  have hz : (0 : Times 0) ∈ ordered 0 := ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  simpa only [Fin.val_zero, Nat.cast_zero, sub_zero] using hf 0 0 hz ![]

end GlobalResolutions.Kernel.Bar
