module

public import GlobalResolutions.ScalarFamilyEvaluation
public import GlobalResolutions.FrameZeroForm

@[expose] public section

/-!
# Functions in the scalar family algebra

Degree zero consists exactly of jointly locally extendible scalar
functions on the product domain. Their derivative differentiates
only along the closed simplex.
-/

open Set

noncomputable section

namespace GlobalResolutions.Kernel.Bar.ScalarFamily

open ProjectiveFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {p : ℕ}
    {u v : E × Times p → ℝ}

theorem smooth_component_zero {U : Forms E ℝ p} (hu : SmoothForms P U) :
    SmoothParameter (fun z => U 0 z ![]) (P ×ˢ ordered p) univ := by
  have h : SmoothParameter (U 0) (P ×ˢ ordered p) univ := ⟨mapsTo_univ _ _, hu 0⟩
  let e := ContinuousAlternatingMap.apply ℝ (Times p) ℝ (![] : Fin 0 → Times p)
  exact (SmoothParameter.of_contDiff (mapsTo_univ e univ) e.contDiff).comp h

theorem smooth_asForm_iff :
    SmoothForms P (asForm u) ↔ SmoothParameter u (P ×ˢ ordered p) univ := by
  refine ⟨fun h => smooth_component_zero h, fun h k => ?_⟩
  cases k using Fin.cases with
  | zero =>
    let e := ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (Times p) ℝ (Fin 0)
    exact ((SmoothParameter.of_contDiff (mapsTo_univ e univ) e.contDiff).comp h).smooth
  | succ k => exact smoothForm_zero

def ofFunction (hu : SmoothParameter u (P ×ˢ ordered p) univ) : Space P p :=
  ofForm (smooth_asForm_iff.mpr hu)

theorem ofFunction_mem (hu : SmoothParameter u (P ×ˢ ordered p) univ) :
    ofFunction hu ∈ part P p 0 := by
  rw [ofFunction, ofForm_mem]
  intro x _ k hk
  exact asForm_zeroFormAt u x k (by rintro rfl; simp at hk)

theorem point_ofFunction (hu : SmoothParameter u (P ×ˢ ordered p) univ)
    (x : P) (t : ordered p) :
    (point x t).hom (ofFunction hu) = u (x.val, t.val) := rfl

theorem ofFunction_eq_iff (hu : SmoothParameter u (P ×ˢ ordered p) univ)
    (hv : SmoothParameter v (P ×ˢ ordered p) univ) :
    ofFunction hu = ofFunction hv ↔ EqOn u v (P ×ˢ ordered p) := by
  constructor
  · rintro h ⟨x, t⟩ ⟨hx, ht⟩
    exact congrArg (point ⟨x, hx⟩ ⟨t, ht⟩).hom h
  · intro h
    rw [ofFunction, ofFunction, ofForm_eq_iff]
    intro x hx k t ht
    cases k using Fin.cases with
    | zero =>
      apply ContinuousAlternatingMap.ext
      intro w
      exact h (x := (x, t)) ⟨hx, ht⟩
    | succ k => rfl

theorem mem_zero_iff (a : Space P p) :
    a ∈ part P p 0 ↔
      ∃ (u : E × Times p → ℝ) (hu : SmoothParameter u (P ×ˢ ordered p) univ),
        ofFunction hu = a := by
  constructor
  · obtain ⟨U, hu, rfl⟩ := exists_rep a
    intro h
    refine ⟨_, smooth_component_zero hu, ?_⟩
    rw [ofFunction, ofForm_eq_iff]
    intro x hx k t ht
    cases k using Fin.cases with
    | zero =>
      apply ContinuousAlternatingMap.ext
      intro w
      have hw : w = ![] := Subsingleton.elim (α := Fin 0 → Times p) _ _
      rw [hw]
      rfl
    | succ k => exact ((ofForm_mem hu).mp h x hx k.succ (by simp; omega) t ht).symm
  · rintro ⟨u, hu, rfl⟩
    exact ofFunction_mem hu

theorem d_ofFunction {f : E × Times (p + 1) → ℝ}
    (hf : SmoothParameter f (P ×ˢ ordered (p + 1)) univ)
    (x : P) (t : ordered (p + 1)) (w : Fin 1 → Times (p + 1)) :
    ScalarSlice.eval 1 t (atParam x (p + 1) (d P (p + 1) (ofFunction hf))) w =
      fderivWithin ℝ (fun s => f (x.val, s)) (ordered (p + 1)) t.val (w 0) := by
  rw [ofFunction, d_ofForm, atParam_ofForm, ScalarSlice.eval_ofForm]
  change exteriorDerivative (asForm f 0) (x.val, t.val) w = _
  erw [exteriorDerivative_zero_form _ _ t.property]
  rfl

theorem d_parameter {f : E → ℝ}
    (hf : SmoothParameter (fun z : E × Times p => f z.1) (P ×ˢ ordered p) univ) :
    d P p (ofFunction hf) = 0 := by
  rw [ofFunction, d_ofForm, ← ofForm_zero P p, ofForm_eq_iff]
  intro x _ k t _
  have h := changeParameter_differential (fun _ : E => x)
    (asForm (fun z : E × Times p => f z.1))
  rw [changeParameter_asForm] at h
  dsimp only at h
  rw [asForm_const, differential_constantForm] at h
  exact congrFun (congrFun h.symm k) (x, t)

end GlobalResolutions.Kernel.Bar.ScalarFamily
