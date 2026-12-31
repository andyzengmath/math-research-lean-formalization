module

public import GlobalResolutions.BarConstantForm
public import GlobalResolutions.BarExtension
public import GlobalResolutions.BarParameters
public import GlobalResolutions.ImageFrame

@[expose] public section

/-!
# Frame matrices as relative zero-forms

Jointly smooth coefficient functions give smooth relative forms.
For graded matrix blocks this supplies the input to the image-frame comparison.
-/

open Set
open scoped Matrix.Norms.Operator

noncomputable section

namespace GlobalResolutions.Kernel.Bar.ProjectiveFrame

variable {E F R : Type*} {p q : ℕ}

section Coefficients

variable [NormedAddCommGroup R] [NormedSpace ℝ R]

/-- Place a coefficient function in ordinary degree zero. -/
def asForm (u : E × Times p → R) : Forms E R p :=
  Fin.cases (motive := fun d => Form E R p d.val)
    (fun z => ContinuousAlternatingMap.constOfIsEmpty ℝ (Times p) (Fin 0) (u z))
    (fun _ => 0)

@[simp↓]
theorem asForm_zero (u : E × Times p → R) (z : E × Times p) (v : Fin 0 → Times p) :
    asForm u 0 z v = u z := rfl

theorem asForm_of_ne (u : E × Times p → R) {d : Fin (p + 1)} (hd : d ≠ 0) :
    asForm u d = 0 := by
  cases d using Fin.cases with
  | zero => contradiction
  | succ => rfl

theorem asForm_injective : Function.Injective (asForm (E := E) (R := R) (p := p)) := by
  intro u v h
  funext z
  exact congrArg (fun f : Forms E R p => f 0 z ![]) h

theorem pull_asForm (e : Face p q) (u : E × Times p → R) :
    e.pull (asForm u) = asForm (fun z => u (z.1, e.map z.2)) := by
  funext d z
  cases d using Fin.cases with
  | zero =>
    ext v
    rfl
  | succ i =>
    have hn : i.succ.castLE (Nat.succ_le_succ e.dim_le) ≠ 0 :=
      fun h => Nat.succ_ne_zero i.val (congrArg Fin.val h)
    ext v
    rw [Face.pull, Face.pullForm, asForm_of_ne u hn]
    rfl

theorem smoothForms_asForm [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    {u : E × Times p → R} (hu : Extends (S ×ˢ ordered p) u) :
    SmoothForms S (asForm u) := by
  intro d
  cases d using Fin.cases with
  | zero =>
    intro z hz
    obtain ⟨U, g, ho, hs, hg, he⟩ := hu
    let e := ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (Times p) R (Fin 0)
    exact ⟨U, e ∘ g, ho, hs hz, e.contDiff.comp_contDiffOn hg,
      fun _ h => congrArg e (he h.1)⟩
  | succ => exact smoothForm_zero

end Coefficients

section Algebra

variable [NormedRing R] [NormedAlgebra ℝ R]

theorem asForm_const (a : R) :
    asForm (fun _ : E × Times p => a) = constantForm E p a := rfl

theorem asForm_zeroFormAt (u : E × Times p → R) (x : E) : ZeroFormAt (asForm u) x :=
  fun _ hd _ _ => congrFun (asForm_of_ne u hd) _

theorem changeParameter_asForm (g : F → E) (u : E × Times p → R) :
    changeParameter g (asForm u) = asForm (fun z => u (g z.1, z.2)) := by
  funext d z
  cases d using Fin.cases <;> rfl

end Algebra

/-- A smooth graded matrix family gives a degree-zero block function on each slice. -/
theorem blockFunction_asForm [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : Type*} [Fintype n] [DecidableEq n] {k l : ℕ} {S : Set E} {x : E}
    {obj : n → Fin (l + 1)} {grade : n → ℤ} {path coord : Fin (k + 1) → Fin (l + 1)}
    {u : Fin (k + 1) → E × Times p → Matrix n n ℝ}
    (hu : ∀ j, Extends (S ×ˢ ordered p) (u j)) (hx : x ∈ S)
    (hsupp : ∀ j z, z ∈ S ×ˢ ordered p → ∀ r c, u j z r c ≠ 0 →
      obj r = path j ∧ obj c = coord j ∧ grade r - grade c = 0) :
    FrameChange.BlockFunction obj grade path coord (fun j => asForm (u j)) x :=
  ⟨fun j => (smoothForms_asForm (hu j)).slice hx, fun j => asForm_zeroFormAt (u j) x,
    fun j t ht => hsupp j (x, t) ⟨hx, ht⟩⟩

end GlobalResolutions.Kernel.Bar.ProjectiveFrame
