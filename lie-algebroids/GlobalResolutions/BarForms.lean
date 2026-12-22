module

public import GlobalResolutions.TwistSmooth

@[expose] public section

/-!
# Relative forms before applying the bar operations

The differential and the ordered product act on all input components.
A zero-form may contribute after either operation, even though a zero-form
slot alone would kill an integral in positive simplex dimension.
-/

open Set
open scoped ContDiff

namespace GlobalResolutions.Kernel.Bar

/-- An alternating field of form degree a on a p-simplex with external variable in E. -/
abbrev Form (E A : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A] (p a : ℕ) :=
  E × Times p → Times p [⋀^Fin a]→L[ℝ] A

/-- All ordinary form degrees at one input. -/
abbrev Forms (E A : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A] (p : ℕ) :=
  (a : Fin (p + 1)) → Form E A p a.val

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p a : ℕ} {P : Set E}

section Coefficients

variable [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- Local ambient extensions are joint in the parameter and the simplex variables. -/
def SmoothForm (P : Set E) (f : Form E A p a) : Prop :=
  ∀ y ∈ P ×ˢ ordered p, ∃ (U : Set (E × Times p)) (g : Form E A p a),
    IsOpen U ∧ y ∈ U ∧ ContDiffOn ℝ ∞ g U ∧ EqOn f g ((P ×ˢ ordered p) ∩ U)

/-- The smoothness hypothesis includes degree zero. -/
def SmoothForms (P : Set E) (f : Forms E A p) : Prop :=
  ∀ a, SmoothForm P (f a)

variable {f g : Form E A p a}

theorem smoothForm_zero : SmoothForm P (0 : Form E A p a) :=
  fun _ _ => ⟨univ, 0, isOpen_univ, mem_univ _, contDiffOn_const, fun _ _ => rfl⟩

theorem SmoothForm.add (hf : SmoothForm P f) (hg : SmoothForm P g) : SmoothForm P (f + g) := by
  intro y hy
  obtain ⟨U, u, hU, hyU, hu, eu⟩ := hf y hy
  obtain ⟨V, v, hV, hyV, hv, ev⟩ := hg y hy
  refine ⟨U ∩ V, u + v, hU.inter hV, ⟨hyU, hyV⟩,
    (hu.mono inter_subset_left).add (hv.mono inter_subset_right), ?_⟩
  intro z hz
  exact congrArg₂ (· + ·) (eu ⟨hz.1, hz.2.1⟩) (ev ⟨hz.1, hz.2.2⟩)

theorem SmoothForm.smul (hf : SmoothForm P f) (c : ℝ) : SmoothForm P (c • f) := by
  intro y hy
  obtain ⟨U, u, hU, hyU, hu, eu⟩ := hf y hy
  exact ⟨U, c • u, hU, hyU, contDiffOn_const.smul hu,
    fun _ hz => congrArg (c • ·) (eu hz)⟩

theorem smoothForm_sum {I : Type*} (s : Finset I) (v : I → Form E A p a)
    (h : ∀ i ∈ s, SmoothForm P (v i)) : SmoothForm P (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact smoothForm_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem smoothForms_zero : SmoothForms P (0 : Forms E A p) :=
  fun _ => smoothForm_zero

end Coefficients

/-- The ordinary positive-dimensional kernel only needs the positive part. -/
theorem smooth_positive {I : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {f : I → Forms E A (p + 1)} (hf : ∀ i, SmoothForms P (f i)) :
    Twist.SmoothPositive P f :=
  fun i => hf i.1 i.2.succ

end GlobalResolutions.Kernel.Bar
